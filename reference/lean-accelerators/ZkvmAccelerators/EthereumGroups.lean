import ZkvmAccelerators.Curve

namespace ZkvmAccelerators

def bn254Prime : Nat :=
  21888242871839275222246405745257275088696311157297823662689037894645226208583

def bn254G1 : Curve Nat := ⟨primeField bn254Prime, 0, 3⟩
def decodeBn254G1 := decodeAffine bn254G1 32 (decodePrime bn254Prime 32)
def encodeBn254G1 := @encodeAffine Nat 32 (encodeBE 32)

def bn254G1Add (left right : ByteArray) : Option ByteArray := do
  return encodeBn254G1 (bn254G1.add (← decodeBn254G1 left) (← decodeBn254G1 right))

def bn254G1Mul (point scalar : ByteArray) : Option ByteArray := do
  if scalar.size != 32 then none else
    return encodeBn254G1 (bn254G1.mul (decodeBE scalar) (← decodeBn254G1 point))

def blsPrime : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
def blsOrder : Nat :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

def blsG1 : Curve Nat := ⟨primeField blsPrime, 0, 4⟩
def blsG2 : Curve Fp2 := ⟨quadraticField blsPrime, ⟨0, 0⟩, ⟨4, 4⟩⟩

def decodeBlsFp2 (bytes : ByteArray) : Option Fp2 := do
  if bytes.size != 96 then none else
    return ⟨← decodePrime blsPrime 48 (bytes.extract 0 48),
             ← decodePrime blsPrime 48 (bytes.extract 48 96)⟩

def encodeBlsFp2 (value : Fp2) : ByteArray :=
  encodeBE 48 value.real ++ encodeBE 48 value.imag

def decodeBlsG1 := decodeAffine blsG1 48 (decodePrime blsPrime 48)
def decodeBlsG2 := decodeAffine blsG2 96 decodeBlsFp2
def encodeBlsG1 := @encodeAffine Nat 48 (encodeBE 48)
def encodeBlsG2 := @encodeAffine Fp2 96 encodeBlsFp2

def blsG1Add (left right : ByteArray) : Option ByteArray := do
  return encodeBlsG1 (blsG1.add (← decodeBlsG1 left) (← decodeBlsG1 right))

def blsG2Add (left right : ByteArray) : Option ByteArray := do
  return encodeBlsG2 (blsG2.add (← decodeBlsG2 left) (← decodeBlsG2 right))

private def msm [BEq F] (curve : Curve F) (width : Nat)
    (decode : ByteArray → Option (Point F)) (pairs : ByteArray) : Option (Point F) := do
  let stride := width + 32
  if pairs.size == 0 || pairs.size % stride != 0 then return ← none
  let mut sum := Point.infinity
  for i in [0:pairs.size / stride] do
    let start := i * stride
    let point ← decode (pairs.extract start (start + width))
    if !(curve.inSubgroup blsOrder point) then return ← none
    let scalar := decodeBE (pairs.extract (start + width) (start + stride))
    sum := curve.add sum (curve.mul (scalar % blsOrder) point)
  return sum

def blsG1Msm (pairs : ByteArray) : Option ByteArray :=
  encodeBlsG1 <$> msm blsG1 96 decodeBlsG1 pairs

def blsG2Msm (pairs : ByteArray) : Option ByteArray :=
  encodeBlsG2 <$> msm blsG2 192 decodeBlsG2 pairs

end ZkvmAccelerators
