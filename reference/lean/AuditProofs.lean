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
#audit_proof ZkvmRef.exit_hook_selects_c_int
#audit_proof ZkvmRef.guest_loads_iff_validate_ok
#audit_proof ZkvmRef.never_stuck_excludes_model_error
#audit_proof ZkvmRef.intervals_overlap_iff
#audit_proof ZkvmRef.range_endpoint_exact
#audit_proof ZkvmRef.range_inside_iff
#audit_proof ZkvmRef.range_overlaps_iff
#audit_proof ZkvmRef.overlaps_any_iff
#audit_proof ZkvmRef.loadable_memory_iff
#audit_proof ZkvmRef.unpaint_removes_interval
#audit_proof ZkvmRef.type1_accepted_implies_success_statement
#audit_proof ZkvmRef.type2_accepted_implies_matching_code
#audit_proof ZkvmRef.failure_code_never_success
#audit_proof ZkvmRef.halts_from_unique
#audit_proof ZkvmRef.profile_accepts_well_formed
#audit_proof ZkvmRef.entry_in_exec_iff
#audit_proof ZkvmRef.exit_matches_c_int
#audit_proof ZkvmRef.private_exit_hook_halts
#audit_proof ZkvmRef.step_after_halt_has_no_successor
#audit_proof ZkvmRef.unpaint_preserves_attributes_outside
#audit_proof ZkvmRef.unpaint_attributes_iff
#audit_proof ZkvmRef.load_headers_iff
#audit_proof ZkvmRef.checked_segment_ends_in_file
#audit_proof ZkvmRef.pma_region_permissions
#audit_proof ZkvmRef.host_range_no_wrap
#audit_proof ZkvmRef.host_rejects_wrapping_range
#audit_proof ZkvmRef.accumulator_bytes_in_order
#audit_proof ZkvmRef.accelerator_output_length_exact
#audit_proof ZkvmRef.empty_accelerator_output_leaves_state
#audit_proof ZkvmRef.temporary_pma_has_lowest_priority
#audit_proof ZkvmRef.misaligned_pc_skips_data_access_decode
#audit_proof ZkvmRef.jump_to_halfword_traps
#audit_proof ZkvmRef.jalr_halfword_traps
#audit_proof ZkvmRef.read_register_value
#audit_proof ZkvmRef.empty_host_range_checks
#audit_proof ZkvmRef.write_output_empty_only_returns
#audit_proof ZkvmRef.host_return_updates_pc_only
#audit_proof ZkvmRef.host_lookup_follows_first_address
#audit_proof ZkvmRef.reference_stub_dispatch_refines
#audit_proof ZkvmRef.misaligned_stub_uses_instruction_step
#audit_proof ZkvmRef.insert_interval_membership
#audit_proof ZkvmRef.insert_interval_preserves_order
#audit_proof ZkvmRef.paint_attributes_iff
#audit_proof ZkvmRef.unpaint_keeps_subintervals
#audit_proof ZkvmRef.unpaint_preserves_ordered_disjoint
#audit_proof ZkvmRef.loader_byte_write_exact
#audit_proof ZkvmRef.loader_disjoint_byte_writes_commute
#audit_proof ZkvmRef.loader_byte_loop_refines
#audit_proof ZkvmRef.provide_input_exact
#audit_proof ZkvmRef.oversized_input_leaves_state
#audit_proof ZkvmRef.segment_loading_refines
#audit_proof ZkvmRef.concrete_model_init_returns
#audit_proof ZkvmRef.gpr_write_returns
#audit_proof ZkvmRef.initial_returns
#audit_proof ZkvmRef.gpr_write_preserves_reset_controls
#audit_proof ZkvmRef.model_init_seeds_reset_controls
#audit_proof ZkvmRef.initial_has_reset_controls
#audit_proof ZkvmRef.reset_pmp_preserves_other_registers_and_memory
#audit_proof ZkvmRef.write_register_state
#audit_proof ZkvmRef.read_register_state
#audit_proof ZkvmRef.installer_returns_from_initialized_controls
#audit_proof ZkvmRef.validated_image_boots
#audit_proof ZkvmRef.elf_integer_read_nonnegative
#audit_proof ZkvmRef.parsed_file_fields_are_unsigned
#audit_proof ZkvmRef.validated_sizes_fit_segment_memory
#audit_proof ZkvmRef.accepted_elf_boots
#audit_proof ZkvmRef.elf_read_is_byte_fold
#audit_proof ZkvmRef.elf_read_depends_only_on_field_bytes
#audit_proof ZkvmRef.elf_program_header_depends_only_on_field_bytes
#audit_proof ZkvmRef.validation_depends_only_on_elf_and_program_header_fields
#audit_proof ZkvmRef.segment_loading_depends_only_on_loaded_file_bytes
#audit_proof ZkvmRef.library_slot_depends_only_on_loaded_file_bytes
#audit_proof ZkvmRef.library_bindings_depend_only_on_loaded_file_bytes
#audit_proof ZkvmRef.installation_depends_only_on_loaded_file_bytes
#audit_proof ZkvmRef.equal_validated_programs_boot_identically
#audit_proof ZkvmRef.elf_section_metadata_does_not_change_boot
#audit_proof ZkvmRef.sail_run_lift
#audit_proof ZkvmRef.sail_run_lift_bind
#audit_proof ZkvmRef.memcpy_empty_only_returns
#audit_proof ZkvmRef.memmove_empty_only_returns
#audit_proof ZkvmRef.memset_empty_only_returns
#audit_proof ZkvmRef.memcmp_empty_sets_zero_return
#audit_proof ZkvmRef.halt_with_updates_halt_only
#audit_proof ZkvmRef.halt_with_cannot_overwrite
#audit_proof ZkvmRef.host_fault_is_terminal
#audit_proof ZkvmRef.failed_stub_fetch_uses_instruction_step
#audit_proof ZkvmRef.pma_range_subset_iff
#audit_proof ZkvmRef.pma_has_no_matching_region_at_gap
#audit_proof ZkvmRef.pma_missing_region_faults
#audit_proof ZkvmRef.physical_access_gap_faults
#audit_proof ZkvmRef.coalescing_preserves_byte_permissions
#audit_proof ZkvmRef.guard_overlap_iff
#audit_proof ZkvmRef.coalesced_map_preserves_guard
#audit_proof ZkvmRef.pma_regions_follow_coalesced_map
#audit_proof ZkvmRef.guard_byte_has_no_pma_match
#audit_proof ZkvmRef.validated_sizes_and_guard_map
