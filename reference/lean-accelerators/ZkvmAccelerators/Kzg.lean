import ZkvmAccelerators.Pairing
import ZkvmAccelerators.BlsField

namespace ZkvmAccelerators

private def negative (x : Nat) : Nat := (primeField blsPrime).sub 0 x
private def isLarge (x : Nat) : Bool := x > blsPrime / 2

private def decodeG1Compressed (bytes : ByteArray) : Option (Point Nat) := do
  if bytes.size != 48 then return ← none
  let flags := bytes[0]! >>> 5
  let payload := bytes.set! 0 (bytes[0]! &&& 31)
  if flags == 6 && decodeBE payload == 0 then return .infinity
  if flags != 4 && flags != 5 then return ← none
  let x ← decodePrime blsPrime 48 payload
  let root ← blsSqrtFp (blsG1.rhs x)
  let y := if isLarge root == (flags == 5) then root else negative root
  let point := Point.affine x y
  if isLarge y == (flags == 5) && blsG1.inSubgroup blsOrder point then some point else none

private def decodeSetupG2 (bytes : ByteArray) : Option (Point Fp2) := do
  if bytes.size != 96 then return ← none
  let flags := bytes[0]! >>> 5
  if flags != 4 && flags != 5 then return ← none
  let imag ← decodePrime blsPrime 48 ((bytes.extract 0 48).set! 0 (bytes[0]! &&& 31))
  let real ← decodePrime blsPrime 48 (bytes.extract 48 96)
  let x := Fp2.mk real imag
  let root ← blsSqrtFp2 (blsG2.rhs x)
  let largest := isLarge (if root.imag == 0 then root.real else root.imag)
  let y := if largest == (flags == 5) then root else ⟨negative root.real, negative root.imag⟩
  let point := Point.affine x y
  if blsG2.inSubgroup blsOrder point then some point else none

private def g1 : Point Nat :=
  .affine 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
          0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1

-- G2 monomial entries 0 and 1, lines 4099 and 4100 of the Ethereum setup.
-- c-kzg-4844 673d93cdb5b61072f288f08c147c180cf378cb9b src/trusted_setup.txt
-- SHA-256 d39b9f2d047cc9dca2de58f264b6a09448ccd34db967881a6713eacacf0f26b7.
private def g2 : Option (Point Fp2) :=
  decodeSetupG2 (encodeBE 96 0x93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8)

private def tauG2 : Option (Point Fp2) :=
  decodeSetupG2 (encodeBE 96 0xb5bfd7dd8cdeb128843bc287230af38926187075cbfbefa81009a2ce615ac53d2914e5870cb452d2afaaab24f3499f72185cbfee53492714734429b7b38608e23926c911cceceac9a36851477ba4c60b087041de621000edc98edada20c1def2)

/-- Verify e(C - y·G1, G2) = e(proof, [τ]G2 - z·G2). -/
def kzgPointEval (commitment z y proof : ByteArray) : Option Bool := do
  let c ← decodeG1Compressed commitment
  let proof ← decodeG1Compressed proof
  let z ← decodePrime blsOrder 32 z
  let y ← decodePrime blsOrder 32 y
  let generator ← g2
  let tau ← tauG2
  let cMinusY := blsG1.add c (blsG1.mul ((blsOrder - y) % blsOrder) g1)
  let zMinusTau := blsG2.add (blsG2.mul z generator) (blsG2.mul (blsOrder - 1) tau)
  return pairingProduct blsPairingParameters #[(cMinusY, generator), (proof, zMinusTau)]

end ZkvmAccelerators
