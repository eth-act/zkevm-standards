import ZkvmAccelerators.EthereumGroups

namespace ZkvmAccelerators

/-- The two twists use Fp2[w]/(w⁶ − ξ), with different twist embeddings. -/
structure PairingParameters where
  prime : Nat
  order : Nat
  g1 : Curve Nat
  xi : Fp2
  multiplyTwist : Bool

private abbrev Fp12 := Array Fp2
private def fp12Zero : Fp12 := Array.replicate 6 ⟨0, 0⟩

private def monomial (power : Nat) (value : Fp2) : Fp12 :=
  fp12Zero.set! power value

private def liftFp (value : Nat) : Fp12 := monomial 0 ⟨value, 0⟩

private def multiply (p : PairingParameters) (x y : Fp12) : Fp12 := Id.run do
  let field := quadraticField p.prime
  let mut result := fp12Zero
  for i in [0:6] do
    for j in [0:6] do
      let index := (i + j) % 6
      let product := field.mul x[i]! y[j]!
      let coefficient := if i + j < 6 then product else field.mul product p.xi
      result := result.set! index (field.add result[index]! coefficient)
  return result

private def fp12Power (p : PairingParameters) (x : Fp12) (n : Nat) : Fp12 :=
  if n = 0 then liftFp 1
  else
    let half := fp12Power p x (n / 2)
    let square := multiply p half half
    if n % 2 = 0 then square else multiply p square x
termination_by n
decreasing_by omega

private def fp12Sub (p : PairingParameters) (x y : Fp12) : Fp12 :=
  let f := quadraticField p.prime
  (Array.range 6).map fun i => f.sub x[i]! y[i]!

private def scale (p : PairingParameters) (factor : Nat) (x : Fp12) : Fp12 :=
  let f := quadraticField p.prime
  x.map (f.mul ⟨factor,0⟩)

private def untwist (p : PairingParameters) (x y : Fp2) : Fp12 × Fp12 :=
  if p.multiplyTwist then (monomial 2 x, monomial 3 y)
  else
    let f := quadraticField p.prime
    let inverse := f.inv p.xi
    (monomial 4 (f.mul x inverse), monomial 3 (f.mul y inverse))

private structure MillerValue where
  point : Point Nat
  numerator : Fp12
  denominator : Fp12

/-- Multiply by the chord (or tangent) divided by the vertical line through
the sum. Keep numerator and denominator separate through the loop. -/
private def addLine (p : PairingParameters) (qx qy : Fp12)
    (left right : MillerValue) : MillerValue :=
  let n := multiply p left.numerator right.numerator
  let d := multiply p left.denominator right.denominator
  match left.point, right.point with
  | .infinity, other | other, .infinity => ⟨other, n, d⟩
  | .affine x₁ y₁, .affine x₂ y₂ =>
    let f := p.g1.field
    let dx := fp12Sub p qx (liftFp x₁)
    if x₁ == x₂ && f.add y₁ y₂ == 0 then
      ⟨.infinity, multiply p n dx, d⟩
    else
      let slope := if x₁ == x₂ then
        f.mul (f.add (f.mul 3 (f.mul x₁ x₁)) p.g1.a) (f.inv (f.add y₁ y₁))
        else f.mul (f.sub y₂ y₁) (f.inv (f.sub x₂ x₁))
      let x := f.sub (f.sub (f.mul slope slope) x₁) x₂
      let y := f.sub (f.mul slope (f.sub x₁ x)) y₁
      let line := fp12Sub p (fp12Sub p qy (liftFp y₁)) (scale p slope dx)
      let vertical := fp12Sub p qx (liftFp x)
      ⟨.affine x y, multiply p n line, multiply p d vertical⟩

private def miller (p : PairingParameters) (qx qy : Fp12) (point : Point Nat)
    (scalar : Nat) : MillerValue :=
  if scalar = 0 then ⟨.infinity, liftFp 1, liftFp 1⟩
  else
    let half := miller p qx qy point (scalar / 2)
    let doubled := addLine p qx qy half half
    if scalar % 2 = 0 then doubled else
      addLine p qx qy doubled ⟨point, liftFp 1, liftFp 1⟩
termination_by scalar
decreasing_by omega

/-- Check the product of reduced Tate pairings on admitted subgroup elements.
The two final powers compare the numerator and denominator without inversion. -/
def pairingProduct (p : PairingParameters) (pairs : Array (Point Nat × Point Fp2)) : Bool := Id.run do
  let mut numerator := liftFp 1
  let mut denominator := liftFp 1
  for (g1, g2) in pairs do
    match g1, g2 with
    | .affine .., .affine x y =>
      let (qx, qy) := untwist p x y
      let value := miller p qx qy g1 p.order
      numerator := multiply p numerator value.numerator
      denominator := multiply p denominator value.denominator
    | _, _ => pure ()
  if numerator == fp12Zero || denominator == fp12Zero then return false
  let exponent := (p.prime ^ 12 - 1) / p.order
  return numerator == denominator || fp12Power p numerator exponent == fp12Power p denominator exponent

private def bn254Order : Nat :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

private def bn254G2 : Curve Fp2 :=
  let field := quadraticField bn254Prime
  ⟨field, ⟨0,0⟩, field.mul ⟨3,0⟩ (field.inv ⟨9,1⟩)⟩

private def decodeBn254Fp2 (bytes : ByteArray) : Option Fp2 := do
  if bytes.size != 64 then none else
    return ⟨← decodePrime bn254Prime 32 (bytes.extract 32 64),
             ← decodePrime bn254Prime 32 (bytes.extract 0 32)⟩

private def bn254PairingParameters : PairingParameters :=
  ⟨bn254Prime, bn254Order, bn254G1, ⟨9,1⟩, true⟩

def blsPairingParameters : PairingParameters :=
  ⟨blsPrime, blsOrder, blsG1, ⟨1,1⟩, false⟩

private def decodePairs (params : PairingParameters) (g2 : Curve Fp2)
    (g1Width g2Width : Nat) (decodeG1 : ByteArray → Option (Point Nat))
    (decodeG2 : ByteArray → Option (Point Fp2)) (requireG1 : Bool)
    (bytes : ByteArray) : Option (Array (Point Nat × Point Fp2)) := do
  let width := g1Width + g2Width
  if bytes.size % width != 0 then return ← none
  let mut points := #[]
  for i in [0:bytes.size / width] do
    let start := i * width
    let a ← decodeG1 (bytes.extract start (start + g1Width))
    let b ← decodeG2 (bytes.extract (start + g1Width) (start + width))
    if requireG1 && !(params.g1.inSubgroup params.order a) then return ← none
    if !(g2.inSubgroup params.order b) then return ← none
    points := points.push (a,b)
  return points

def bn254Pairing (bytes : ByteArray) : Option Bool :=
  let decodeG2 := decodeAffine bn254G2 64 decodeBn254Fp2
  pairingProduct bn254PairingParameters <$>
    decodePairs bn254PairingParameters bn254G2 64 128 decodeBn254G1 decodeG2 false bytes

def blsPairing (bytes : ByteArray) : Option Bool :=
  if bytes.size == 0 then none else
    pairingProduct blsPairingParameters <$>
      decodePairs blsPairingParameters blsG2 96 192 decodeBlsG1 decodeBlsG2 true bytes

end ZkvmAccelerators
