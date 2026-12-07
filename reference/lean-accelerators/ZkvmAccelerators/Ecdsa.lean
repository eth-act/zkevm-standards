import ZkvmAccelerators.Curve

namespace ZkvmAccelerators

private structure Parameters where
  prime : Nat
  order : Nat
  a : Nat
  b : Nat
  generator : Point Nat

private def Parameters.curve (p : Parameters) : Curve Nat :=
  ⟨primeField p.prime, p.a, p.b⟩

private def k1 : Parameters :=
  ⟨0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f,
   0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141,
   0, 7,
   .affine 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
           0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8⟩

private def r1Prime : Nat :=
  0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

private def r1 : Parameters :=
  ⟨r1Prime, 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551,
   r1Prime - 3, 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b,
   .affine 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
           0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5⟩

private def signature (order : Nat) (bytes : ByteArray) : Option (Nat × Nat) := do
  if bytes.size != 64 then none else
    let r ← decodePrime order 32 (bytes.extract 0 32)
    let s ← decodePrime order 32 (bytes.extract 32 64)
    if r == 0 || s == 0 then none else some (r, s)

private def verify (params : Parameters) (hash sig publicKey : ByteArray) : Option Bool := do
  if hash.size != 32 then none else
    let (r, s) ← signature params.order sig
    let c := params.curve
    let key ← decodeAffine c 32 (decodePrime params.prime 32) publicKey
    match key with
    | .infinity => none
    | .affine .. =>
      let scalars := primeField params.order
      let weight := scalars.inv s
      let p := c.mul (scalars.mul (decodeBE hash) weight) params.generator
      let q := c.mul (scalars.mul r weight) key
      match c.add p q with
      | .infinity => some false
      | .affine x _ => some (x % params.order == r)

def secp256k1Verify := verify k1
def secp256r1Verify := verify r1

/-- Ethereum recovery IDs provide the parity of the candidate point with x = r. -/
def secp256k1Recover (hash sig : ByteArray) (recid : UInt8) : Option ByteArray := do
  if hash.size != 32 || recid > 1 then none else
    let (r, s) ← signature k1.order sig
    let c := k1.curve
    let rhs := c.rhs r
    let root := powMod rhs ((k1.prime + 1) / 4) k1.prime
    if (root * root) % k1.prime != rhs then return ← none
    let y := if root % 2 == recid.toNat then root else k1.prime - root
    let candidate := Point.affine r y
    let scalars := primeField k1.order
    let invR := scalars.inv r
    let negativeZ := scalars.sub 0 (decodeBE hash % k1.order)
    let p := c.mul (scalars.mul s invR) candidate
    let q := c.mul (scalars.mul negativeZ invR) k1.generator
    match c.add p q with
    | .infinity => none
    | key@(.affine ..) => some (encodeAffine 32 (encodeBE 32) key)

end ZkvmAccelerators
