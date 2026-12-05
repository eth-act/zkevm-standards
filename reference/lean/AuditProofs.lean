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
#audit_proof ZkvmRef.branch_uses_target_only_when_taken
#audit_proof ZkvmRef.jump_to_halfword_traps
#audit_proof ZkvmRef.jump_to_word_retires
#audit_proof ZkvmRef.jalr_clears_bit_zero
#audit_proof ZkvmRef.jalr_halfword_traps
#audit_proof ZkvmRef.jal_halfword_traps
#audit_proof ZkvmRef.fetch_misaligned
#audit_proof ZkvmRef.hart_active_fetch_failure
#audit_proof ZkvmRef.try_step_fetch_failure
#audit_proof ZkvmRef.machine_exception_handler
#audit_proof ZkvmRef.run_hart_active_base
#audit_proof ZkvmRef.try_step_delivers_machine_trap
#audit_proof ZkvmRef.try_step_retires_base
#audit_proof ZkvmRef.misaligned_fetch_delivers_terminal_fault
#audit_proof ZkvmRef.aligned_fetch_exception_is_terminal
#audit_proof ZkvmRef.native_control_halfword_fault
#audit_proof ZkvmRef.native_control_continues
#audit_proof ZkvmRef.misaligned_pc_skips_scalar_counter
#audit_proof ZkvmRef.instruction_wrapper_halts_on_trap_vector
#audit_proof ZkvmRef.misaligned_pc_trap_is_terminal
#audit_proof ZkvmRef.scalar_counter_ignores_failed_fetch
#audit_proof ZkvmRef.scalar_counter_uses_load_address
#audit_proof ZkvmRef.scalar_counter_uses_store_address
#audit_proof ZkvmRef.rv64im_reset_misa
#audit_proof ZkvmRef.rv64_target_feature_checks
#audit_proof ZkvmRef.native_target_reset_registers
#audit_proof ZkvmRef.native_machine_landing_pad_disabled
#audit_proof ZkvmRef.native_machine_retirement_enabled
#audit_proof ZkvmRef.native_machine_no_pending_interrupt
#audit_proof ZkvmRef.native_word_fetch_from_halfwords
#audit_proof ZkvmRef.native_rw_region_scalar_permissions
#audit_proof ZkvmRef.native_target_boundary_of_checked_halfwords
