namespace ZkvmAccelerators

/-- Interpret the entire byte sequence as an unsigned big-endian integer. -/
def decodeBE (bytes : ByteArray) : Nat :=
  bytes.data.foldl (fun value byte => value * 256 + byte.toNat) 0

/-- Encode the low `width` bytes in big-endian order, including leading zeros. -/
def encodeBE (width value : Nat) : ByteArray := Id.run do
  let mut remaining := value
  let mut result := ByteArray.mk (Array.replicate width 0)
  for i in [0:width] do
    result := result.set! (width - i - 1) remaining.toUInt8
    remaining := remaining / 256
  return result

def decodeLE (bytes : ByteArray) : Nat :=
  bytes.data.foldr (fun byte value => value * 256 + byte.toNat) 0

def encodeLE (width value : Nat) : ByteArray := Id.run do
  let mut remaining := value
  let mut result := ByteArray.empty
  for _ in [0:width] do
    result := result.push remaining.toUInt8
    remaining := remaining / 256
  return result

/-- Square-and-multiply over a natural exponent. The modulus-zero case is
defined by the C ABI separately from mathematical modular exponentiation. -/
def powMod (base exponent modulus : Nat) : Nat :=
  if exponent = 0 then 1 % modulus
  else
    let half := powMod base (exponent / 2) modulus
    let square := (half * half) % modulus
    if exponent % 2 = 0 then square else (square * base) % modulus
termination_by exponent
decreasing_by omega

def modExp (base exponent modulus : ByteArray) : ByteArray :=
  let divisor := decodeBE modulus
  let result := if divisor = 0 then 0 else powMod (decodeBE base % divisor) (decodeBE exponent) divisor
  encodeBE modulus.size result

end ZkvmAccelerators
