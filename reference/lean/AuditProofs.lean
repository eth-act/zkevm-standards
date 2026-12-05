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
#audit_proof ZkvmRef.elf_read_is_byte_fold
#audit_proof ZkvmRef.elf_word_unsigned
#audit_proof ZkvmRef.elf_read_depends_only_on_field_bytes
#audit_proof ZkvmRef.elf_program_header_fields
#audit_proof ZkvmRef.elf_program_header_in_file
#audit_proof ZkvmRef.admitted_load_payload_in_file
#audit_proof ZkvmRef.entry_in_exec_iff
#audit_proof ZkvmRef.elf_segment_check_iff
#audit_proof ZkvmRef.elf_overlap_check_iff
#audit_proof ZkvmRef.elf_sorted_loads_canonical
#audit_proof ZkvmRef.elf_validation_iff
#audit_proof ZkvmRef.validated_elf_fields
#audit_proof ZkvmRef.validated_load_headers
#audit_proof ZkvmRef.elf_load_permutation
#audit_proof ZkvmRef.elf_admission_ignores_other_bytes
#audit_proof ZkvmRef.loader_byte_write_exact
#audit_proof ZkvmRef.loader_byte_loop_refines
#audit_proof ZkvmRef.segment_loading_refines
#audit_proof ZkvmRef.installer_segment_phase
#audit_proof ZkvmRef.native_reset_installs_entry
#audit_proof ZkvmRef.loaded_pc_and_pma
#audit_proof ZkvmRef.loaded_pc_at_entry_and_wx
#audit_proof ZkvmRef.installed_load_byte
#audit_proof ZkvmRef.segment_loading_permutation
#audit_proof ZkvmRef.installed_observations_permutation
#audit_proof ZkvmRef.installed_segments_loaded
#audit_proof ZkvmRef.image_pma_respects_wx
#audit_proof ZkvmRef.span_in_space_iff
#audit_proof ZkvmRef.validated_profile_bounds
#audit_proof ZkvmRef.profile_ranges_within
#audit_proof ZkvmRef.checked_segment_span
#audit_proof ZkvmRef.segment_write_footprint_iff
#audit_proof ZkvmRef.checked_installer_nonwrap
#audit_proof ZkvmRef.checked_installer_disjoint
#audit_proof ZkvmRef.validated_installer_footprints
#audit_proof ZkvmRef.pma_range_subset_iff
#audit_proof ZkvmRef.physical_guard_access_faults
#audit_proof ZkvmRef.physical_fault_short_circuits
#audit_proof ZkvmRef.memory_fault_reports_trap
#audit_proof ZkvmRef.installed_permission_exact
#audit_proof ZkvmRef.installed_wx
#audit_proof ZkvmRef.coalesced_pages_exact
#audit_proof ZkvmRef.installed_checked_layout
#audit_proof ZkvmRef.unpaint_pages_exact
#audit_proof ZkvmRef.validated_has_checked_layout
#audit_proof ZkvmRef.scalar_split_covers_byte
#audit_proof ZkvmRef.split_guard_subaccess_denied
#audit_proof ZkvmRef.try_step_memory_trap_commits_pc
#audit_proof ZkvmRef.delivered_instruction_trap_is_terminal
#audit_proof ZkvmRef.scalar_guard_cut_exists
#audit_proof ZkvmRef.scalar_load_contiguous
#audit_proof ZkvmRef.scalar_store_contiguous
#audit_proof ZkvmRef.scalar_load_guard
#audit_proof ZkvmRef.scalar_store_guard
#audit_proof ZkvmRef.scalar_guard_load_is_terminal
#audit_proof ZkvmRef.scalar_guard_store_is_terminal
#audit_proof ZkvmRef.native_validation_layout
#audit_proof ZkvmRef.native_required_bindings
#audit_proof ZkvmRef.native_entry_resolves_start
#audit_proof ZkvmRef.native_start_calls_main
#audit_proof ZkvmRef.native_start_halts_on_return
