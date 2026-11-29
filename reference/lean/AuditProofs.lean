import Lean
import ZkvmRef.Proofs

open Lean Elab Command

private def approvedAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

elab "#audit_proof " theoremName:ident : command => do
  let name := theoremName.getId
  let some (.thmInfo _) := (← getEnv).find? name
    | throwError "{name} is not a compiled theorem"
  let axioms ← collectAxioms name
  logInfo m!"{name}: {axioms.toList}"
  for axiomName in axioms do
    unless approvedAxioms.contains axiomName do
      throwError "{name} depends on unapproved axiom {axiomName}"

#audit_proof ZkvmRef.run_terminal_stable
#audit_proof ZkvmRef.run_terminal_unique
#audit_proof ZkvmRef.guest_loads_iff_validate_ok
#audit_proof ZkvmRef.never_stuck_excludes_model_error
