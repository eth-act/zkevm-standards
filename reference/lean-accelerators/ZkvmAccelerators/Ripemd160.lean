import ZkvmAccelerators.Integer

namespace ZkvmAccelerators

private def leftWords : Array Nat := #[
  0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,
  7,4,13,1,10,6,15,3,12,0,9,5,2,14,11,8,
  3,10,14,4,9,15,8,1,2,7,0,6,13,11,5,12,
  1,9,11,10,0,8,12,4,13,3,7,15,14,5,6,2,
  4,0,5,9,7,12,2,10,14,1,3,8,11,6,15,13]

private def rightWords : Array Nat := #[
  5,14,7,0,9,2,11,4,13,6,15,8,1,10,3,12,
  6,11,3,7,0,13,5,10,14,15,8,12,4,9,1,2,
  15,5,1,3,7,14,6,9,11,8,12,2,10,0,4,13,
  8,6,4,1,3,11,15,0,5,12,2,13,9,7,10,14,
  12,15,10,4,1,5,8,7,6,2,13,14,0,3,9,11]

private def leftShifts : Array UInt32 := #[
  11,14,15,12,5,8,7,9,11,13,14,15,6,7,9,8,
  7,6,8,13,11,9,7,15,7,12,15,9,11,7,13,12,
  11,13,6,7,14,9,13,15,14,8,13,6,5,12,7,5,
  11,12,14,15,14,15,9,8,9,14,5,6,8,6,5,12,
  9,15,5,11,6,8,13,12,5,12,13,14,11,8,5,6]

private def rightShifts : Array UInt32 := #[
  8,9,9,11,13,15,15,5,7,7,8,11,14,14,12,6,
  9,13,15,7,12,8,9,11,7,7,12,7,6,15,13,11,
  9,7,15,11,8,6,6,14,12,13,5,14,13,13,7,5,
  15,5,8,11,14,14,6,14,6,9,12,9,12,5,15,8,
  8,5,12,9,12,5,14,6,8,13,6,5,15,13,11,11]

private def leftConstants : Array UInt32 :=
  #[0, 0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xa953fd4e]
private def rightConstants : Array UInt32 :=
  #[0x50a28be6, 0x5c4dd124, 0x6d703ef3, 0x7a6d76e9, 0]

private def combine (stage : Nat) (x y z : UInt32) : UInt32 :=
  match stage with
  | 0 => x ^^^ y ^^^ z
  | 1 => (x &&& y) ||| ((~~~x) &&& z)
  | 2 => (x ||| (~~~y)) ^^^ z
  | 3 => (x &&& z) ||| (y &&& (~~~z))
  | _ => x ^^^ (y ||| (~~~z))

private def rotateLeft (word distance : UInt32) : UInt32 :=
  (word <<< distance) ||| (word >>> (32 - distance))

private structure Line where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32

private def step (v : Line) (stage : Nat) (word constant distance : UInt32) : Line :=
  let next := rotateLeft (v.a + combine stage v.b v.c v.d + word + constant) distance + v.e
  ⟨v.e, next, v.b, rotateLeft v.c 10, v.d⟩

private def block (h : Line) (words : Array UInt32) : Line := Id.run do
  let mut left := h
  let mut right := h
  for j in [0:80] do
    let stage := j / 16
    left := step left stage words[leftWords[j]!]! leftConstants[stage]! leftShifts[j]!
    right := step right (4 - stage) words[rightWords[j]!]! rightConstants[stage]! rightShifts[j]!
  return ⟨h.b + left.c + right.d, h.c + left.d + right.e, h.d + left.e + right.a,
          h.e + left.a + right.b, h.a + left.b + right.c⟩

/-- RIPEMD-160 with the 12 leading zero bytes specified by the accelerator ABI. -/
def ripemd160 (input : ByteArray) : ByteArray := Id.run do
  let zeros := (119 - input.size % 64) % 64
  let bytes := input.push 0x80 ++ ⟨Array.replicate zeros 0⟩ ++ encodeLE 8 (input.size * 8)
  let mut h : Line := ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0⟩
  for i in [0:bytes.size / 64] do
    let words := (Array.range 16).map fun j =>
      let offset := 64 * i + 4 * j
      (decodeLE (bytes.extract offset (offset + 4))).toUInt32
    h := block h words
  return #[h.a, h.b, h.c, h.d, h.e].foldl
    (fun bytes word => bytes ++ encodeLE 4 word.toNat) ⟨Array.replicate 12 0⟩

end ZkvmAccelerators
