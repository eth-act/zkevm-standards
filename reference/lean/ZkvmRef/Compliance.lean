/-
Statements of compliance with the merged zkvm-standards, relative to the reference machine:
what a zkVM (`Compliant` and its parts) and a vendor static library (`StaticLibraryConforms`,
`ImplementsHost`) must satisfy. Definitions only; nothing here is proved. Statements about the
reference loader itself are in ZkvmRef/LoaderSpec.lean.
-/
import ZkvmRef.Loader
import ZkvmRef.Machine
import ZkvmRef.Run
import ZkvmRef.StaticLibrary

open LeanRV64DExecutable.Functions

namespace ZkvmRef

/-- The sign of the C `int` returned in `a0`, independently of the upper register bits. -/
def cIntSign (a0 : BitVec 64) : Ordering :=
  compare (a0.truncate 32).toInt 0

/-- `memcpy` has no C behavior to refine when the argument intervals share a byte.
The endpoints are mathematical; zero-length intervals contain no bytes. -/
def MemoryCallDefined (f : zkvm_library_fn) (s : MState) : Prop :=
  match f.kind with
  | .ZKVM_MEMCPY =>
    let dest := (xreg s 10).toNat
    let src := (xreg s 11).toNat
    let n := (xreg s 12).toNat
    ¬ ∃ a, InRange dest n a ∧ InRange src n a
  | _ => True

/-- A pointer return must match exactly; `memcmp` specifies only its C `int` sign. -/
def HostReturnMatches (f : zkvm_library_fn) (actual reference : BitVec 64) : Prop :=
  match f.kind with
  | .ZKVM_MEMCMP => cIntSign actual = cIntSign reference
  | _ => actual = reference

/-- The library code at `entry` implements host function `f`: for a defined call, running
the code natively returns to `ra` with matching callee-saved registers, result, public output
and memory outside the stack reserve, and faults whenever the host function faults.

Meaningful for functions that return to `ra` and are implementable in RV64IM: the memory
operations. The I/O functions additionally need a vendor I/O mechanism, which this machine does
not have. Not for `_start` (it does not return) or accelerators (unspecified semantics). [MEM3] -/
def ImplementsHost (f : zkvm_library_fn) (entry : Nat) : Prop :=
  ∀ s s', AtEntry s entry → MemoryCallDefined f s → runM (zkvm_host_call f) s = .ok ((), s') →
    (haltOf s' = none →
      ∃ t, CallReturns (native s) t ∧ CalleeSaved s t ∧ HostReturnMatches f (xreg t 10) (xreg s' 10) ∧
        outputRev t = outputRev s' ∧
        ∀ x, ¬ InRange ((xreg s 2).toNat - stackReserve) stackReserve x →
          t.mem.get? x = s'.mem.get? x) ∧
    (haltOf s' = some (.ZKVM_Fault ()) → ∃ n, (run n (native s)).outcome = .fault)

end ZkvmRef
