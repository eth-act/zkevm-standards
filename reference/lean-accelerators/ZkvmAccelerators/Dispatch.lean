import ZkvmAccelerators.Blake2f
import ZkvmAccelerators.BlsMap
import ZkvmAccelerators.Ecdsa
import ZkvmAccelerators.Keccak256
import ZkvmAccelerators.Kzg
import ZkvmAccelerators.Ripemd160
import ZkvmAccelerators.Sha256

namespace ZkvmAccelerators

inductive Op where
  | keccak256 | secp256k1Verify | secp256k1Recover | sha256 | ripemd160 | modExp
  | bn254G1Add | bn254G1Mul | bn254Pairing | blake2f | kzgPointEval
  | blsG1Add | blsG1Msm | blsG2Add | blsG2Msm | blsPairing | blsMapG1 | blsMapG2
  | secp256r1Verify
  deriving BEq, Repr

/-- Entries in stable reference-slot order, beginning at slot 7. -/
def Op.ofSlot (slot : UInt8) : Option Op :=
  let operations : Array Op := #[
    .keccak256, .secp256k1Verify, .secp256k1Recover, .sha256, .ripemd160, .modExp,
    .bn254G1Add, .bn254G1Mul, .bn254Pairing, .blake2f, .kzgPointEval, .blsG1Add,
    .blsG1Msm, .blsG2Add, .blsG2Msm, .blsPairing, .blsMapG1, .blsMapG2, .secp256r1Verify]
  if slot < 7 then none else operations[slot.toNat - 7]?

inductive AccelError where
  | malformed
  deriving BEq, Repr

private def boolBytes (value : Bool) : ByteArray := ByteArray.empty.push (if value then 1 else 0)

private def expOperands (bytes : ByteArray) : Option (ByteArray × ByteArray × ByteArray) := do
  if bytes.size < 24 then return ← none
  let base := decodeLE (bytes.extract 0 8)
  let expt := decodeLE (bytes.extract 8 16)
  let modulus := decodeLE (bytes.extract 16 24)
  let b := 24 + base
  let e := b + expt
  if e + modulus != bytes.size then return ← none
  return (bytes.extract 24 b, bytes.extract b e, bytes.extract e (e + modulus))

private def sized (n : Nat) (bytes : ByteArray) (eval : Unit → Option ByteArray) :
    Option ByteArray :=
  if bytes.size == n then eval () else none

/-- Byte-level kernel. Fixed-width operands are concatenated in declaration
order; modexp prefixes the buffers with three little-endian u64 lengths;
BLAKE2f prefixes the numerical rounds as a little-endian u32. Output is only
the destination bytes, with one byte for boolean results. -/
def apply (op : Op) (bytes : ByteArray) : Except AccelError ByteArray :=
  let part := bytes.extract
  let run : Option ByteArray := match op with
    | .keccak256 => some (keccak256 bytes)
    | .secp256k1Verify => sized 160 bytes fun _ =>
        boolBytes <$> secp256k1Verify (part 0 32) (part 32 96) (part 96 160)
    | .secp256k1Recover => sized 97 bytes fun _ =>
        secp256k1Recover (part 0 32) (part 32 96) bytes[96]!
    | .sha256 => some (sha256 bytes)
    | .ripemd160 => some (ripemd160 bytes)
    | .modExp => expOperands bytes |>.map fun (b, e, m) => modExp b e m
    | .bn254G1Add => sized 128 bytes fun _ => bn254G1Add (part 0 64) (part 64 128)
    | .bn254G1Mul => sized 96 bytes fun _ => bn254G1Mul (part 0 64) (part 64 96)
    | .bn254Pairing => boolBytes <$> bn254Pairing bytes
    | .blake2f => sized 213 bytes fun _ =>
        blake2f (decodeLE (part 0 4)).toUInt32 (part 4 68) (part 68 196) (part 196 212) bytes[212]!
    | .kzgPointEval => sized 160 bytes fun _ =>
        boolBytes <$> kzgPointEval (part 0 48) (part 48 80) (part 80 112) (part 112 160)
    | .blsG1Add => sized 192 bytes fun _ => blsG1Add (part 0 96) (part 96 192)
    | .blsG1Msm => blsG1Msm bytes
    | .blsG2Add => sized 384 bytes fun _ => blsG2Add (part 0 192) (part 192 384)
    | .blsG2Msm => blsG2Msm bytes
    | .blsPairing => boolBytes <$> blsPairing bytes
    | .blsMapG1 => blsMapFpToG1 bytes
    | .blsMapG2 => blsMapFp2ToG2 bytes
    | .secp256r1Verify => sized 160 bytes fun _ =>
        boolBytes <$> secp256r1Verify (part 0 32) (part 32 96) (part 96 160)
  match run with
  | some result => .ok result
  | none => .error .malformed

/-- Shared representation for Sail's Lean and C adapters. A leading status
byte distinguishes valid empty output and false from malformed input. -/
@[export zkvm_lean_accel_kernel]
def applySlot (slot : UInt8) (input : ByteArray) : ByteArray :=
  match (Op.ofSlot slot).map (fun op => apply op input) with
  | some (.ok output) => (ByteArray.empty.push 0) ++ output
  | _ => ByteArray.empty.push 1

end ZkvmAccelerators
