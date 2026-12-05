// One step of the zkVM: a host function if the PC is at a bound library symbol, otherwise one
// instruction through sail-riscv's try_step. Expressed without modifying sail-riscv.

// Decode only the RV64IM scalar accesses whose alignment and permissions
// the reference needs to observe. The pinned Sail step still executes them.
function zkvm_data_access() -> option((xlenbits, word_width, bool)) =
  if PC[1 .. 0] != 0b00 then None()
  else match vmem_read_addr(Virtaddr(PC), 4, InstructionFetch(), false, false, false) {
    Err(_) => None(),
    Ok(word) => match ext_decode(word) {
      LOAD(imm, rs1, _, _, width) => Some(X(rs1) + sign_extend(imm), width, true),
      STORE(imm, _, rs1, width) => Some(X(rs1) + sign_extend(imm), width, false),
      _ => None(),
    },
  }

// The pinned Sail model selects one PMA interval covering an access. A load
// crossing a seam can still read every byte even when permissions differ.
// Add a temporary read-only interval for that one checked load. Keep it after
// the existing map, so it cannot override an instruction fetch or other PMA.
function zkvm_readable_pma(addr : int, n : int) -> bool = {
  if addr + n > 18446744073709551616 then return false;
  foreach (i from addr to addr + n - 1) {
    let a : bits(64) = to_bits_truncate(i);
    match matching_pma_region_bits_range(pma_regions, a, 0x0000000000000001) {
      Some(r) => if not(r.attributes.readable) then return false,
      None() => return false,
    }
  };
  true
}

function zkvm_seam_load(addr : xlenbits, width : word_width) -> option(PMA_Region) = {
  let size : bits(64) = to_bits_truncate(width);
  match matching_pma_region_bits_range(pma_regions, zero_extend(addr), size) {
    Some(_) => None(),
    None() => if zkvm_readable_pma(unsigned(addr), width) then
      Some(zkvm_pma_region(struct { base = zero_extend(addr), size = size, perm = ZKVM_PERM_R }))
      else None(),
  }
}

val zkvm_append_pma : (list(PMA_Region), PMA_Region) -> list(PMA_Region)
function zkvm_append_pma(regions, last) =
  match regions {
    [||] => [|last|],
    r :: rest => r :: zkvm_append_pma(rest, last),
  }

// One instruction: count a misaligned data access, execute, and end the run with a fault if
// the instruction trapped (standards/standard-termination-semantics: every trap is abnormal
// termination).
function zkvm_instruction_step() -> unit = {
  // [TGT7][TGT8]
  let seam : option(PMA_Region) = match zkvm_data_access() {
    Some(addr, width, is_load) => {
      if not(is_aligned_addr(Virtaddr(addr), width)) then
        zkvm_misaligned_accesses = zkvm_misaligned_accesses + 1;
      if is_load then zkvm_seam_load(addr, width) else None()
    },
    None() => None(),
  };
  match seam {
    Some(region) => {
      let original = pma_regions;
      pma_regions = zkvm_append_pma(original, region);
      let _ : bool = try_step(0, true);
      pma_regions = original
    },
    None() => { let _ : bool = try_step(0, true); () },
  };
  // [TER4][IAM1][IAM2][IAM3][TGT3] Every trap ends the run here; nothing resumes it. That
  // includes ecall (there is no environment) and an instruction-address-misaligned exception (a
  // jump to a target that is not 4-byte aligned: no C extension, IALIGN=32), which sail-riscv
  // raises whether or not Zicclsm is supported.
  if PC == zkvm_trap_vector then zkvm_halt_with(ZKVM_Fault())
}

// One step. The run must not have halted already.
function zkvm_step() -> unit = {
  match zkvm_halt {
    None() => (),
    Some(_) => assert(false, "zkvm_step: the run has already halted"),
  };
  match zkvm_host_at(PC) {
    Some(f) => {
      if PC[1 .. 0] != 0b00 then zkvm_instruction_step()
      else match vmem_read_addr(Virtaddr(PC), 4, InstructionFetch(), false, false, false) {
        Ok(_) => zkvm_host_call(f),
        Err(_) => zkvm_instruction_step(),
      }
    },
    None() => zkvm_instruction_step(),
  }
}
