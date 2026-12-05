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
#audit_proof ZkvmRef.not_terminal_out_of_fuel
#audit_proof ZkvmRef.not_terminal_stuck
#audit_proof ZkvmRef.memory_return_updates_pc_only
#audit_proof ZkvmRef.memcpy_empty_only_returns
#audit_proof ZkvmRef.memmove_empty_only_returns
#audit_proof ZkvmRef.memset_empty_only_returns
#audit_proof ZkvmRef.memcmp_empty_sets_zero_return
#audit_proof ZkvmRef.memmove_forward_source_fresh
#audit_proof ZkvmRef.memmove_backward_source_fresh
#audit_proof ZkvmRef.memmove_forward_choice
#audit_proof ZkvmRef.memset_exact
#audit_proof ZkvmRef.memcpy_exact
#audit_proof ZkvmRef.memmove_exact
#audit_proof ZkvmRef.memcmp_exact
#audit_proof ZkvmRef.read_input_writes_disjoint_cells
#audit_proof ZkvmRef.write_output_appends_exactly
#audit_proof ZkvmRef.write_output_empty_only_returns
#audit_proof ZkvmRef.write_output_twice_appends_in_order
#audit_proof ZkvmRef.io_result_object_cells_separate
#audit_proof ZkvmRef.read_input_twice_preserves_first
#audit_proof ZkvmRef.provide_input_records_fitting_size
#audit_proof ZkvmRef.native_exit_classifies_c_int
#audit_proof ZkvmRef.native_first_halt_is_sticky
