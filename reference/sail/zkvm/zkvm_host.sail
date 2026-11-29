// Host functions: the functions of the zkVM static library (standards/io-interface,
// standards/accelerated-memory-operations, standards/c-interface-accelerators,
// standards/static-library-and-linker-script): which functions exist, their symbols, when they
// are invoked, and how guest calls reach the pure accelerator kernel.

// What the machine does when a library function is called.
enum zkvm_host_kind = {
  ZKVM_REF_EXIT,
  ZKVM_READ_INPUT,
  ZKVM_WRITE_OUTPUT,
  ZKVM_MEMCPY,
  ZKVM_MEMMOVE,
  ZKVM_MEMSET,
  ZKVM_MEMCMP,
  ZKVM_ACCELERATOR,
}

// A function of the static library: its symbol, what calling it does, and whether the library
// must export it (static-library-and-linker-script; the memory operations are optional).
struct zkvm_library_fn = {
  slot     : int,
  symbol   : string,
  kind     : zkvm_host_kind,
  required : bool,
}

// The zkVM static library: every function, once, with its C prototype. Everything else about the
// library (bindings, required and optional exports, the test stub library) is derived from it.
let zkvm_library : list(zkvm_library_fn) = [|
  // [LIB2]
  // Native _start calls this private, non-returning termination primitive.
  struct { slot = 0, symbol = "__zkvm_ref_exit", kind = ZKVM_REF_EXIT, required = false },
  // [IO1][LIB3] the I/O interface (standards/io-interface)
  // void read_input(const uint8_t** buf_ptr, size_t* buf_size);
  struct { slot = 1, symbol = "read_input", kind = ZKVM_READ_INPUT, required = true },
  // void write_output(const uint8_t* output, size_t size);
  struct { slot = 2, symbol = "write_output", kind = ZKVM_WRITE_OUTPUT, required = true },
  // [MEM1] the accelerated memory operations, optional (standards/accelerated-memory-operations)
  // void *memcpy(void *dest, const void *src, size_t n)
  struct { slot = 3, symbol = "memcpy", kind = ZKVM_MEMCPY, required = false },
  // void *memmove(void *dest, const void *src, size_t n)
  struct { slot = 4, symbol = "memmove", kind = ZKVM_MEMMOVE, required = false },
  // void *memset(void *dest, int c, size_t n)
  struct { slot = 5, symbol = "memset", kind = ZKVM_MEMSET, required = false },
  // int   memcmp(const void *lhs, const void *rhs, size_t n)
  struct { slot = 6, symbol = "memcmp", kind = ZKVM_MEMCMP, required = false },
  // [ACC1][LIB4] every function of zkvm_accelerators.h (standards/c-interface-accelerators)
  // zkvm_status zkvm_keccak256(const uint8_t* data, size_t len, zkvm_keccak256_hash* output);
  struct { slot = 7, symbol = "zkvm_keccak256", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_secp256k1_verify(const zkvm_secp256k1_hash* msg, const zkvm_secp256k1_signature* sig, const zkvm_secp256k1_pubkey* pubkey, bool* verified);
  struct { slot = 8, symbol = "zkvm_secp256k1_verify", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_secp256k1_ecrecover(const zkvm_secp256k1_hash* msg, const zkvm_secp256k1_signature* sig, uint8_t recid, zkvm_secp256k1_pubkey* output);
  struct { slot = 9, symbol = "zkvm_secp256k1_ecrecover", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_sha256(const uint8_t* data, size_t len, zkvm_sha256_hash* output);
  struct { slot = 10, symbol = "zkvm_sha256", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_ripemd160(const uint8_t* data, size_t len, zkvm_ripemd160_hash* output);
  struct { slot = 11, symbol = "zkvm_ripemd160", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_modexp(const uint8_t* base, size_t base_len, const uint8_t* exp, size_t exp_len, const uint8_t* modulus, size_t mod_len, uint8_t* output);
  struct { slot = 12, symbol = "zkvm_modexp", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_bn254_g1_add(const zkvm_bn254_g1_point* p1, const zkvm_bn254_g1_point* p2, zkvm_bn254_g1_point* result);
  struct { slot = 13, symbol = "zkvm_bn254_g1_add", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_bn254_g1_mul(const zkvm_bn254_g1_point* point, const zkvm_bn254_scalar* scalar, zkvm_bn254_g1_point* result);
  struct { slot = 14, symbol = "zkvm_bn254_g1_mul", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_bn254_pairing(const zkvm_bn254_pairing_pair* pairs, size_t num_pairs, bool* verified);
  struct { slot = 15, symbol = "zkvm_bn254_pairing", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_blake2f(uint32_t rounds, zkvm_blake2f_state* h, const zkvm_blake2f_message* m, const zkvm_blake2f_offset* t, uint8_t f);
  struct { slot = 16, symbol = "zkvm_blake2f", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_kzg_point_eval(const zkvm_kzg_commitment* commitment, const zkvm_kzg_field_element* z, const zkvm_kzg_field_element* y, const zkvm_kzg_proof* proof, bool* verified);
  struct { slot = 17, symbol = "zkvm_kzg_point_eval", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_bls12_g1_add(const zkvm_bls12_381_g1_point* p1, const zkvm_bls12_381_g1_point* p2, zkvm_bls12_381_g1_point* result);
  struct { slot = 18, symbol = "zkvm_bls12_g1_add", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_bls12_g1_msm(const zkvm_bls12_381_g1_msm_pair* pairs, size_t num_pairs, zkvm_bls12_381_g1_point* result);
  struct { slot = 19, symbol = "zkvm_bls12_g1_msm", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_bls12_g2_add(const zkvm_bls12_381_g2_point* p1, const zkvm_bls12_381_g2_point* p2, zkvm_bls12_381_g2_point* result);
  struct { slot = 20, symbol = "zkvm_bls12_g2_add", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_bls12_g2_msm(const zkvm_bls12_381_g2_msm_pair* pairs, size_t num_pairs, zkvm_bls12_381_g2_point* result);
  struct { slot = 21, symbol = "zkvm_bls12_g2_msm", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_bls12_pairing(const zkvm_bls12_381_pairing_pair* pairs, size_t num_pairs, bool* verified);
  struct { slot = 22, symbol = "zkvm_bls12_pairing", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_bls12_map_fp_to_g1(const zkvm_bls12_381_fp* field_element, zkvm_bls12_381_g1_point* result);
  struct { slot = 23, symbol = "zkvm_bls12_map_fp_to_g1", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_bls12_map_fp2_to_g2(const zkvm_bls12_381_fp2* field_element, zkvm_bls12_381_g2_point* result);
  struct { slot = 24, symbol = "zkvm_bls12_map_fp2_to_g2", kind = ZKVM_ACCELERATOR, required = true },
  // zkvm_status zkvm_secp256r1_verify(const zkvm_secp256r1_hash* msg, const zkvm_secp256r1_signature* sig, const zkvm_secp256r1_pubkey* pubkey, bool* verified);
  struct { slot = 25, symbol = "zkvm_secp256r1_verify", kind = ZKVM_ACCELERATOR, required = true }
|]

// The first two words are numerical markers encoded as ADDI x0,x0,imm.
let zkvm_slot_size : int = 16
let zkvm_abi_marker : int = 1512046611
let zkvm_nop_word : int = 19

function zkvm_slot_marker(f : zkvm_library_fn) -> int =
  f.slot * 1048576 + zkvm_nop_word

function zkvm_slot_fallback(f : zkvm_library_fn) -> int =
  if f.kind == ZKVM_REF_EXIT then 1048691 else 32871

// A host-function symbol bound to its address.
struct zkvm_host_binding = {
  addr : xlenbits,
  func : zkvm_library_fn,
}

// Installed by the loader.
// Binding of each host-function symbol the ELF defines.
register zkvm_host_table : list(zkvm_host_binding) = [||]
// First host function bound to `pc` in `table`.
val zkvm_host_lookup : (list(zkvm_host_binding), xlenbits) -> option(zkvm_library_fn)
function zkvm_host_lookup(table, pc) =
  match table {
    [||] => None(),
    b :: rest => if b.addr == pc then Some(b.func) else zkvm_host_lookup(rest, pc),
  }

// A static-library call is the PC reaching a bound symbol address; zkvm_step then performs the
// host function instead of fetching.
function zkvm_host_at(pc : xlenbits) -> option(zkvm_library_fn) = zkvm_host_lookup(zkvm_host_table, pc)

// Checked byte access for host functions: a data load or store with the guest's
// permissions; None()/false when the access would trap.
function zkvm_load_byte(addr : xlenbits) -> option(bits(8)) =
  match vmem_read_addr(Virtaddr(addr), 1, Load(Data), false, false, false) {
    Ok(b) => Some(b),
    Err(_) => None(),
  }

function zkvm_store_byte(addr : xlenbits, b : bits(8)) -> bool =
  match vmem_write_addr(Virtaddr(addr), 1, b, Store(Data), false, false, false) {
    Ok(_) => true,
    Err(_) => false,
  }

// ---------------------------------------------------------------------------------------------
// Semantics of the host functions.
//
// Calling convention (RISC-V psABI): arguments in a0..a2 (x10..x12), result in a0, return
// address in ra (x1). Integer register convention:
// https://github.com/riscv-non-isa/riscv-elf-psabi-doc/blob/56561cb3e7330fe99a98fd27457229707b2786ae/riscv-cc.adoc?plain=1#L9-L27
// Integer calling convention:
// https://github.com/riscv-non-isa/riscv-elf-psabi-doc/blob/56561cb3e7330fe99a98fd27457229707b2786ae/riscv-cc.adoc?plain=1#L176-L180
//
// Lengths are full 64-bit register values. Check mathematical endpoints before
// any address increment, then access the bytes with the guest's permissions.

// Continue at the return address.
function zkvm_ret() -> unit = {
  set_next_pc(rX(Regno(1)));
  tick_pc()
}

// Store `v` little-endian at `a` (a pointer or size_t is xlen bits); false at the first failing
// store.
function zkvm_store_xlen(a : xlenbits, v : xlenbits) -> bool = {
  foreach (i from 0 to xlen_bytes - 1) {
    if not(zkvm_store_byte(a + i, v[8 * i + 7 .. 8 * i])) then return false
  };
  true
}

function zkvm_no_wrap(a : xlenbits, n : int) -> bool =
  n >= 0 & unsigned(a) + n <= 18446744073709551616

function zkvm_writable(a : xlenbits, n : int) -> bool = {
  if not(zkvm_no_wrap(a, n)) then return false;
  foreach (i from 0 to n - 1) {
    match matching_pma_region_bits_range(pma_regions, zero_extend(a + i), 0x0000000000000001) {
      Some(r) => if not(r.attributes.writable) then return false,
      None() => return false,
    }
  };
  true
}

// [MEM3]
// The `n` bytes at `a` are all readable.
function zkvm_readable(a : xlenbits, n : int) -> bool = {
  if not(zkvm_no_wrap(a, n)) then return false;
  var p = a;
  foreach (i from 1 to n) {
    match zkvm_load_byte(p) { Some(_) => (), None() => return false };
    p = p + 1
  };
  true
}

// Used only after the whole input has passed zkvm_readable in this call.
function zkvm_snapshot_byte(addr : xlenbits) -> bits(8) =
  match zkvm_load_byte(addr) {
    Some(byte) => byte,
    None() => { assert(false, "reference byte changed during a host call"); zeros() },
  }

// [TER12][LIB6][LIB7][LIB8][LIB10] The native reference CRT enters at _start,
// with its final tail-call carrying main's C int return value in a0.
function zkvm_ref_exit() -> unit = zkvm_exit(rX(Regno(10))[31 .. 0])

// [IO2][IO3][IO5]
// read_input(buf_ptr, buf_size): *buf_ptr := input address, *buf_size := input size.
function zkvm_read_input() -> unit = {
  let ptr = rX(Regno(10));
  let size = rX(Regno(11));
  if not(zkvm_writable(ptr, xlen_bytes) & zkvm_writable(size, xlen_bytes)) then zkvm_host_fault()
  else if not(zkvm_store_xlen(ptr, zkvm_profile.input.base)) then zkvm_host_fault()
  else if not(zkvm_store_xlen(size, zkvm_input_size)) then zkvm_host_fault()
  else zkvm_ret()
}

// [IO8][IO9][IO11]
// write_output(output, size): append the `size` bytes at `output` to the public output; if any
// of them is unreadable, fault without appending anything.
function zkvm_write_output() -> unit = {
  let a = rX(Regno(10));
  let n = unsigned(rX(Regno(11)));
  if not(zkvm_readable(a, n)) then zkvm_host_fault() else {
    foreach (i from 0 to n - 1) zkvm_output_rev = zkvm_snapshot_byte(a + i) :: zkvm_output_rev;
    zkvm_ret()
  }
}

// [MEM3][MEM4]
// memcpy(dest, src, n): for each i < n in increasing order, copy byte src + i to dest + i.
// Returns dest (a0 unchanged).
function zkvm_memcpy() -> unit = {
  let dest = rX(Regno(10));
  let src = rX(Regno(11));
  let n = unsigned(rX(Regno(12)));
  if not(zkvm_no_wrap(src, n) & zkvm_no_wrap(dest, n)) then { zkvm_host_fault(); return () };
  foreach (i from 0 to n - 1) {
    match zkvm_load_byte(src + i) {
      None() => { zkvm_host_fault(); return () },
      Some(b) => if not(zkvm_store_byte(dest + i, b)) then { zkvm_host_fault(); return () },
    }
  };
  zkvm_ret()
}

// [MEM3][MEM5]
// memmove(dest, src, n): as if all n source bytes were first copied to a temporary buffer, so the
// regions may overlap. Faults before storing anything if a source byte is unreadable; otherwise
// copies in the direction that reads each source byte before it is overwritten. Returns dest.
function zkvm_memmove() -> unit = {
  let dest = rX(Regno(10));
  let src = rX(Regno(11));
  let n = unsigned(rX(Regno(12)));
  if not(zkvm_no_wrap(dest, n) & zkvm_readable(src, n)) then { zkvm_host_fault(); return () };
  // Byte src + i is overwritten by an earlier forward store exactly when 0 < dest - src < n.
  let d = unsigned(dest - src);
  if d == 0 | d >= n then {
    foreach (i from 0 to n - 1) {
      match zkvm_load_byte(src + i) {
        None() => { zkvm_host_fault(); return () },
        Some(b) => if not(zkvm_store_byte(dest + i, b)) then { zkvm_host_fault(); return () },
      }
    }
  } else {
    foreach (i from n - 1 downto 0) {
      match zkvm_load_byte(src + i) {
        None() => { zkvm_host_fault(); return () },
        Some(b) => if not(zkvm_store_byte(dest + i, b)) then { zkvm_host_fault(); return () },
      }
    }
  };
  zkvm_ret()
}

// [MEM3][MEM6]
// memset(dest, c, n): store c & 0xff at dest + i for each i < n. Returns dest.
function zkvm_memset() -> unit = {
  let dest = rX(Regno(10));
  let c = rX(Regno(11))[7 .. 0];
  let n = unsigned(rX(Regno(12)));
  if not(zkvm_no_wrap(dest, n)) then { zkvm_host_fault(); return () };
  foreach (i from 0 to n - 1) {
    if not(zkvm_store_byte(dest + i, c)) then { zkvm_host_fault(); return () }
  };
  zkvm_ret()
}

// [MEM3][MEM7]
// memcmp(lhs, rhs, n): compare unsigned bytes in increasing order up to the first difference;
// a0 := -1, 1 or 0.
function zkvm_memcmp() -> unit = {
  let lhs = rX(Regno(10));
  let rhs = rX(Regno(11));
  let n = unsigned(rX(Regno(12)));
  if not(zkvm_no_wrap(lhs, n) & zkvm_no_wrap(rhs, n)) then { zkvm_host_fault(); return () };
  foreach (i from 0 to n - 1) {
    match (zkvm_load_byte(lhs + i), zkvm_load_byte(rhs + i)) {
      (Some(x), Some(y)) =>
        if x != y then {
          wX(Regno(10), if unsigned(x) < unsigned(y) then ones() else zero_extend(0b1));
          zkvm_ret();
          return ()
        },
      _ => { zkvm_host_fault(); return () },
    }
  };
  wX(Regno(10), zeros());
  zkvm_ret()
}

// Pure kernel interface shared by the generated Lean and C executables.
val zkvm_accel_kernel = pure {c: "zkvm_c_accel_kernel", lean: "zkvmAccelKernel"} :
  (bits(8), list(bits(8))) -> list(bits(8))

struct zkvm_accel_slice = {
  pointer : xlenbits,
  length : int,
}

function zkvm_slice(pointer : xlenbits, n : int) -> zkvm_accel_slice =
  struct { pointer = pointer, length = n }

// Transient byte snapshot. Restore the saved value before the host call can
// return or report a guest fault.
register zkvm_accel_input_rev : list(bits(8)) = [||]

val zkvm_accel_collect : list(zkvm_accel_slice) -> bool
function zkvm_accel_collect(slices) =
  match slices {
    [||] => true,
    part :: rest => {
      if part.pointer == zeros() | not(zkvm_readable(part.pointer, part.length)) then false
      else {
        foreach (i from 0 to part.length - 1)
          zkvm_accel_input_rev = zkvm_snapshot_byte(part.pointer + i) :: zkvm_accel_input_rev;
        zkvm_accel_collect(rest)
      }
    },
  }

val zkvm_reverse_bytes : (list(bits(8)), list(bits(8))) -> list(bits(8))
function zkvm_reverse_bytes(xs, ys) =
  match xs {
    [||] => ys,
    b :: rest => zkvm_reverse_bytes(rest, b :: ys),
  }

function zkvm_push_scalar(v : xlenbits, n : range(0, 8), reversed : list(bits(8))) -> list(bits(8)) = {
  let value : bits(64) = zero_extend(v);
  var result = reversed;
  foreach (i from 0 to n - 1) result = value[8 * i + 7 .. 8 * i] :: result;
  result
}

val zkvm_accel_output_length : (list(bits(8)), int) -> bool
function zkvm_accel_output_length(bytes, n) =
  match bytes {
    [||] => n == 0,
    _ :: rest => n > 0 & zkvm_accel_output_length(rest, n - 1),
  }

val zkvm_accel_write : (xlenbits, list(bits(8))) -> bool
function zkvm_accel_write(dest, bytes) =
  match bytes {
    [||] => true,
    b :: rest => if zkvm_store_byte(dest, b) then zkvm_accel_write(dest + 1, rest) else false,
  }

function zkvm_accel_return(ok : bool) -> unit = {
  wX(Regno(10), if ok then zeros() else ones());
  zkvm_ret()
}

// Validate the destination before taking the input snapshot or performing any store.
// Malformed encodings return EFAIL with the destination untouched.
function zkvm_accel_in(slot : int, slices : list(zkvm_accel_slice), prefix_rev : list(bits(8)),
                       suffix : option(bits(8)), dest : xlenbits, n : int) -> unit = {
  if dest == zeros() | not(zkvm_writable(dest, n)) then { zkvm_host_fault(); return () };
  let saved = zkvm_accel_input_rev;
  zkvm_accel_input_rev = prefix_rev;
  let complete = zkvm_accel_collect(slices);
  let reversed = zkvm_accel_input_rev;
  zkvm_accel_input_rev = saved;
  if not(complete) then zkvm_host_fault() else {
    let bytes = zkvm_reverse_bytes(reversed, match suffix { None() => [||], Some(b) => [|b|] });
    let id : bits(8) = to_bits_truncate(slot);
    match zkvm_accel_kernel(id, bytes) {
      0x00 :: output =>
        if zkvm_accel_output_length(output, n) then {
          if zkvm_accel_write(dest, output) then zkvm_accel_return(true) else zkvm_host_fault()
        } else assert(false, "reference accelerator output length"),
      0x01 :: [||] => zkvm_accel_return(false),
      _ => assert(false, "reference accelerator bridge protocol"),
    }
  }
}

function zkvm_accel_simple(slot : int, slices : list(zkvm_accel_slice), dest : xlenbits, n : int) -> unit =
  zkvm_accel_in(slot, slices, [||], None(), dest, n)

// [ACC1] Read only the registers used by this prototype.
function zkvm_accelerator(slot : int) -> unit = {
  let a = rX(Regno(10));
  let b = rX(Regno(11));
  let c = rX(Regno(12));
  match slot {
    n if n == 7 | n == 10 | n == 11 =>
      zkvm_accel_simple(slot, [|zkvm_slice(a, unsigned(b))|], c, 32),
    n if n == 8 | n == 25 =>
      zkvm_accel_simple(slot, [|zkvm_slice(a, 32), zkvm_slice(b, 64), zkvm_slice(c, 64)|],
                                rX(Regno(13)), 1),
    9 => zkvm_accel_in(slot, [|zkvm_slice(a, 32), zkvm_slice(b, 64)|], [||], Some(c[7 .. 0]),
                       rX(Regno(13)), 64),
    12 => if base_E_enabled then assert(false, "reference ABI requires the full integer register file") else {
      let d = rX(Regno(13));
      let e = rX(Regno(14));
      let f = rX(Regno(15));
      let header = zkvm_push_scalar(f, 8, zkvm_push_scalar(d, 8, zkvm_push_scalar(b, 8, [||])));
      zkvm_accel_in(slot, [|zkvm_slice(a, unsigned(b)), zkvm_slice(c, unsigned(d)),
                           zkvm_slice(e, unsigned(f))|], header, None(), rX(Regno(16)), unsigned(f))
    },
    13 => zkvm_accel_simple(slot, [|zkvm_slice(a, 64), zkvm_slice(b, 64)|], c, 64),
    14 => zkvm_accel_simple(slot, [|zkvm_slice(a, 64), zkvm_slice(b, 32)|], c, 64),
    15 => zkvm_accel_simple(slot, [|zkvm_slice(a, unsigned(b) * 192)|], c, 1),
    16 => zkvm_accel_in(slot, [|zkvm_slice(b, 64), zkvm_slice(c, 128), zkvm_slice(rX(Regno(13)), 16)|],
                       zkvm_push_scalar(a, 4, [||]), Some(rX(Regno(14))[7 .. 0]), b, 64),
    17 => zkvm_accel_simple(slot, [|zkvm_slice(a, 48), zkvm_slice(b, 32), zkvm_slice(c, 32),
                                  zkvm_slice(rX(Regno(13)), 48)|], rX(Regno(14)), 1),
    18 => zkvm_accel_simple(slot, [|zkvm_slice(a, 96), zkvm_slice(b, 96)|], c, 96),
    19 => zkvm_accel_simple(slot, [|zkvm_slice(a, unsigned(b) * 128)|], c, 96),
    20 => zkvm_accel_simple(slot, [|zkvm_slice(a, 192), zkvm_slice(b, 192)|], c, 192),
    21 => zkvm_accel_simple(slot, [|zkvm_slice(a, unsigned(b) * 224)|], c, 192),
    22 => zkvm_accel_simple(slot, [|zkvm_slice(a, unsigned(b) * 288)|], c, 1),
    23 => zkvm_accel_simple(slot, [|zkvm_slice(a, 48)|], b, 96),
    24 => zkvm_accel_simple(slot, [|zkvm_slice(a, 96)|], b, 192),
    _ => assert(false, "unknown reference accelerator slot"),
  }
}

// Perform library function `f`.
function zkvm_host_call(f : zkvm_library_fn) -> unit =
  match f.kind {
    ZKVM_REF_EXIT     => zkvm_ref_exit(),
    ZKVM_READ_INPUT   => zkvm_read_input(),
    ZKVM_WRITE_OUTPUT => zkvm_write_output(),
    ZKVM_MEMCPY       => zkvm_memcpy(),
    ZKVM_MEMMOVE      => zkvm_memmove(),
    ZKVM_MEMSET       => zkvm_memset(),
    ZKVM_MEMCMP       => zkvm_memcmp(),
    ZKVM_ACCELERATOR  => zkvm_accelerator(f.slot),
  }
