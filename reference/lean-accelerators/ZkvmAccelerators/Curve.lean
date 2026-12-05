import ZkvmAccelerators.Integer

namespace ZkvmAccelerators

/-- Arithmetic used by short Weierstrass curves, over a prime or quadratic field. -/
structure FieldOps (F : Type) where
  fromNat : Nat → F
  add : F → F → F
  sub : F → F → F
  mul : F → F → F
  inv : F → F

def primeField (p : Nat) : FieldOps Nat where
  fromNat n := n % p
  add x y := (x + y) % p
  sub x y := (x + p - y) % p
  mul x y := (x * y) % p
  inv x := powMod x (p - 2) p

/-- The components encode a + b·i, for i² = −1. -/
structure Fp2 where
  real : Nat
  imag : Nat
  deriving BEq, DecidableEq, Inhabited, Repr

def quadraticField (p : Nat) : FieldOps Fp2 :=
  let f := primeField p
  { fromNat := fun n => ⟨f.fromNat n, 0⟩
    add := fun x y => ⟨f.add x.real y.real, f.add x.imag y.imag⟩
    sub := fun x y => ⟨f.sub x.real y.real, f.sub x.imag y.imag⟩
    mul := fun x y => ⟨f.sub (f.mul x.real y.real) (f.mul x.imag y.imag),
                       f.add (f.mul x.real y.imag) (f.mul x.imag y.real)⟩
    inv := fun x =>
      let norm := f.add (f.mul x.real x.real) (f.mul x.imag x.imag)
      let inverse := f.inv norm
      ⟨f.mul x.real inverse, f.mul (f.sub 0 x.imag) inverse⟩ }

inductive Point (F : Type) where
  | infinity
  | affine (x y : F)
  deriving BEq, Repr

structure Curve (F : Type) where
  field : FieldOps F
  a : F
  b : F

def Curve.rhs (c : Curve F) (x : F) : F :=
  let f := c.field
  f.add (f.mul (f.mul x x) x) (f.add (f.mul c.a x) c.b)

def Curve.contains [BEq F] (c : Curve F) : Point F → Bool
  | .infinity => true
  | .affine x y => c.field.mul y y == c.rhs x

def Curve.add [BEq F] (c : Curve F) : Point F → Point F → Point F
  | .infinity, other | other, .infinity => other
  | .affine x₁ y₁, .affine x₂ y₂ =>
    let f := c.field
    let zero := f.fromNat 0
    if x₁ == x₂ && f.add y₁ y₂ == zero then .infinity else
      let slope :=
        if x₁ == x₂ then
          f.mul (f.add (f.mul (f.fromNat 3) (f.mul x₁ x₁)) c.a) (f.inv (f.add y₁ y₁))
        else
          f.mul (f.sub y₂ y₁) (f.inv (f.sub x₂ x₁))
      let x := f.sub (f.sub (f.mul slope slope) x₁) x₂
      let y := f.sub (f.mul slope (f.sub x₁ x)) y₁
      .affine x y

def Curve.mul [BEq F] (c : Curve F) (scalar : Nat) (point : Point F) : Point F :=
  if scalar = 0 then .infinity
  else
    let half := c.mul (scalar / 2) point
    let doubled := c.add half half
    if scalar % 2 = 0 then doubled else c.add doubled point
termination_by scalar
decreasing_by omega

def Curve.inSubgroup [BEq F] (c : Curve F) (order : Nat) (point : Point F) : Bool :=
  match c.mul order point with
  | .infinity => true
  | .affine .. => false

def decodePrime (p width : Nat) (bytes : ByteArray) : Option Nat :=
  let n := decodeBE bytes
  if bytes.size == width && n < p then some n else none

def decodeAffine [BEq F] (curve : Curve F) (width : Nat)
    (decode : ByteArray → Option F) (bytes : ByteArray) : Option (Point F) := do
  if bytes.size != 2 * width then none else
    let x ← decode (bytes.extract 0 width)
    let y ← decode (bytes.extract width (2 * width))
    let zero := curve.field.fromNat 0
    let point := if x == zero && y == zero then .infinity else .affine x y
    if curve.contains point then some point else none

def encodeAffine (width : Nat) (encode : F → ByteArray) : Point F → ByteArray
  | .infinity => ⟨Array.replicate (2 * width) 0⟩
  | .affine x y => encode x ++ encode y

end ZkvmAccelerators
