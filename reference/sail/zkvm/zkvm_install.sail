// Machine initialisation: puts a validated image (zkvm_loader.sail) and the private input into
// machine state.

// [GUA2][GUA6][GUA9] an access to a guard region traps, and every trap ends the run with a fault
// Trap vector installed by zkvm_reset. It lies in the null page, which the loader never maps,
// so no guest instruction executes there: PC reaches it only through a trap, or through a jump
// to it, whose fetch would fault anyway.
let zkvm_trap_vector : xlenbits = zkvm_null_page.base

// The memory attributes of a region. Only read-write regions are main memory. Misaligned loads
// and stores never fault (Zicclsm).
function zkvm_pma_region(r : zkvm_region) -> PMA_Region = {
  let (readable, writable, executable) : (bool, bool, bool) = match r.perm {
    ZKVM_PERM_R  => (true, false, false),
    ZKVM_PERM_RW => (true, true, false),
    ZKVM_PERM_X  => (false, false, true),
    ZKVM_PERM_RX => (true, false, true),
  };
  let is_main : bool = r.perm == ZKVM_PERM_RW;
  struct {
    base = r.base,
    size = r.size,
    attributes = struct {
      mem_type = if is_main then MainMemory else IOMemory,
      cacheable = true,
      coherent = is_main,
      executable = executable,
      readable = readable,
      writable = writable,
      read_idempotent = true,
      write_idempotent = true,
      misaligned_exceptions = struct { load_store = None(), vector = None(), amo = AccessFault },
      atomic_support = AMONone,
      reservability = RsrvNone,
      supports_cbo_zero = false,
      supports_pte_read = false,
      supports_pte_write = false,
    },
    include_in_device_tree = false,
  }
}

val zkvm_pma_regions : list(zkvm_region) -> list(PMA_Region)
function zkvm_pma_regions(rs) =
  match rs {
    [||] => [||],
    r :: rest => zkvm_pma_region(r) :: zkvm_pma_regions(rest),
  }

// Place the bytes [off, off + n) of `b` in memory from address `a` on, bypassing permissions
// (the loader, not the guest, writes them); bytes outside `b` are written as zero.
val zkvm_write_bytes : forall 'len, 'len >= 0. (xlenbits, vector('len, bits(8)), int, int) -> unit
function zkvm_write_bytes(a, b, off, n) = {
  var p = a;
  foreach (k from 0 to n - 1) {
    let i = off + k;
    let byte : bits(8) = if 0 <= i & i < length(b) then b[i] else zeros();
    let _ : bool = write_ram(Write_plain, Physaddr(zero_extend(p)), 1, byte, default_meta);
    p = p + 1
  }
}

// [ELF11][ELF12][ELF28][ELF29][ELF30][LIB11] placed at p_vaddr (p_paddr is ignored); the zeros start
// after the file bytes, so they never overwrite them
// Each PT_LOAD segment: its p_filesz file bytes at p_vaddr, then zeros up to p_memsz.
val zkvm_write_segments : forall 'len, 'len >= 0. (vector('len, bits(8)), list(zkvm_phdr)) -> unit
function zkvm_write_segments(b, phs) =
  match phs {
    [||] => (),
    ph :: rest => {
      if zkvm_is_load(ph) then {
        zkvm_write_bytes(to_bits_truncate(ph.vaddr), b, ph.offset, ph.filesz);
        zkvm_write_bytes(to_bits_truncate(ph.vaddr + ph.filesz), b, length(b), ph.memsz - ph.filesz)
      };
      zkvm_write_segments(b, rest)
    },
  }

// Section-independent binding: the whole slot lies within one file-backed
// executable segment and the file contains the four reference ABI words.
val zkvm_slot_at : forall 'len, 'len >= 0.
  (vector('len, bits(8)), int, zkvm_library_fn, list(zkvm_phdr)) -> bool
function zkvm_slot_at(b, addr, f, phs) =
  match phs {
    [||] => false,
    ph :: rest =>
      if zkvm_is_load(ph) & zkvm_is_exec(ph) & ph.vaddr <= addr &
         addr + zkvm_slot_size <= ph.vaddr + ph.filesz then {
        let off = ph.offset + (addr - ph.vaddr);
        zkvm_rd(b, off, 4) == zkvm_abi_marker &
        zkvm_rd(b, off + 4, 4) == zkvm_slot_marker(f) &
        zkvm_rd(b, off + 8, 4) == zkvm_slot_fallback(f) &
        zkvm_rd(b, off + 12, 4) == zkvm_nop_word
      } else zkvm_slot_at(b, addr, f, rest),
  }

val zkvm_bindings : forall 'len, 'len >= 0.
  (vector('len, bits(8)), zkvm_range, list(zkvm_phdr), list(zkvm_library_fn)) -> list(zkvm_host_binding)
function zkvm_bindings(b, r, phs, fs) =
  match fs {
    [||] => [||],
    f :: rest => {
      let addr = unsigned(r.base) + f.slot * zkvm_slot_size;
      let tail = zkvm_bindings(b, r, phs, rest);
      if emod_int(addr, 4) == 0 & addr + zkvm_slot_size <= zkvm_range_end(r) &
         zkvm_slot_at(b, addr, f, phs) then
        struct { addr = to_bits_truncate(addr), func = f } :: tail
      else tail
    },
  }


// Reset values for the control registers sail-riscv reads before its own reset writes them: a
// zkVM has no interrupts, no delegation, no PMP and no vector unit, and its counters start at
// zero. mtvec is the zkVM's trap vector. Every other register without a Sail initialiser stays
// unset, so a read of it makes the run stuck instead of returning an arbitrary value.
function zkvm_reset() -> unit = {
  mtvec = Mk_Mtvec(zkvm_trap_vector);
  stvec = Mk_Mtvec(zeros());
  medeleg = Mk_Medeleg(zeros());
  mideleg = Mk_Minterrupts(zeros());
  mie = Mk_Minterrupts(zeros());
  mip = Mk_Minterrupts(zeros());
  mcountinhibit = Mk_Counterin(zeros());
  minstret = zeros();
  minstretcfg = Mk_CountSmcntrpmf(zeros());
  pmpcfg_n = vector_init(Mk_Pmpcfg_ent(zeros()));
  vtype = Mk_Vtype(zeros());
  vcsr = Mk_Vcsr(zeros());
}

// Install a validated program: the memory profile, the memory map, the PC at the entry point,
// sail-riscv's reset, the segment contents (file bytes, then zeros up to p_memsz), the
// reference ABI bindings. No other register state is
// standardized; x1..x31 are set by the caller.
val zkvm_install : forall 'len, 'len >= 0.
  (zkvm_memory_profile, zkvm_image, vector('len, bits(8))) -> unit
function zkvm_install(profile, img, b) = {
  zkvm_profile = profile;
  pma_regions = zkvm_pma_regions(img.regions);
  set_pc_reset_address(to_bits_truncate(img.elf.entry));
  zkvm_reset();
  // This model's profile validator checks the dynamic map. Sail's platform
  // configuration validator requires every PMA interval to be page-aligned.
  reset();
  zkvm_write_segments(b, img.elf.phdrs);
  zkvm_host_table = match profile.memory {
    [||] => [||],
    first :: _ => zkvm_bindings(b, first, img.elf.phdrs, zkvm_library),
  }
}

// [IO6][IO7]
// Place the private input at the start of the profile's input region and record its size for
// read_input; false if it does not fit.
val zkvm_provide_input : forall 'len, 'len >= 0. vector('len, bits(8)) -> bool
function zkvm_provide_input(input) = {
  let n = length(input);
  if n > unsigned(zkvm_profile.input.size) then return false;
  zkvm_write_bytes(zkvm_profile.input.base, input, 0, n);
  zkvm_input_size = to_bits_truncate(n);
  true
}
