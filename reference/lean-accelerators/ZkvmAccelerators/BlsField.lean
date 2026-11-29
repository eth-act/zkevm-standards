import ZkvmAccelerators.EthereumGroups

namespace ZkvmAccelerators

def blsSqrtFp (x : Nat) : Option Nat :=
  let root := powMod x ((blsPrime + 1) / 4) blsPrime
  if (root * root) % blsPrime == x then some root else none

def blsSqrtFp2 (x : Fp2) : Option Fp2 := do
  let f := primeField blsPrime
  if x.imag == 0 then
    match blsSqrtFp x.real with
    | some root => return ⟨root, 0⟩
    | none => return ⟨0, ← blsSqrtFp (f.sub 0 x.real)⟩
  else
    let norm ← blsSqrtFp (f.add (f.mul x.real x.real) (f.mul x.imag x.imag))
    let half := (blsPrime + 1) / 2
    let real ← (blsSqrtFp (f.mul (f.add x.real norm) half)).orElse
      (fun _ => blsSqrtFp (f.mul (f.sub x.real norm) half))
    let root := Fp2.mk real (f.mul x.imag (f.inv (f.add real real)))
    let extension := quadraticField blsPrime
    if extension.mul root root == x then some root else none

end ZkvmAccelerators
