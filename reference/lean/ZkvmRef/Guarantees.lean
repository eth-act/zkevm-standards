import ZkvmRef.Proofs
import ZkvmRef.ProofAudit

/-!
# What the native reference model guarantees

These are theorems about the executable Lean model generated from Sail. To transfer a
conclusion to another implementation, prove a correspondence for the relevant operations
and show that the premises hold; see `ZkvmRef.Compliance`. These results do not prove that
arbitrary guests terminate, that unspecified memory reads have a defined value, or that a
vendor VM, prover, or verifier implements the model.
-/

/-! ## 1. Admit an ELF and know its installed bytes
On a bounded profile, the generic ELF validator accepts exactly the files satisfying the
independent byte-level admission predicate and the profile's page-layout checks. This does not
cover the native host-symbol check. After successful native validation and installation,
every nonempty load segment contains its file payload followed by the required zero fill.
The installed PC is the ELF entry and no region is writable and executable.
-/
#audit_proof ZkvmRef.elf_validation_iff
#audit_proof ZkvmRef.installed_segments_loaded
#audit_proof ZkvmRef.loaded_pc_at_entry_and_wx

/-! ## 2. Compare two completed runs
For the same initial state, two budgets that reach guest termination agree on the outcome,
output, and full final machine state. Budget exhaustion and a stuck model are not guest
termination, so this lets a client reuse a finite terminal-run witness without fixing a budget.
-/
#audit_proof ZkvmRef.run_terminal_unique

/-! ## 3. Predict a terminal fault from a checked instruction state
With the checked fetch, decode, and machine controls in the theorem, a taken branch or jump to
a halfword (not word) boundary faults without incrementing the misaligned-data-access counter.
JALR uses the target after clearing bit zero. Under their separate checked-state premises,
a scalar load or store with a permitted prefix and a guard-denied chunk reaches a guest fault,
not model stuckness or fuel exhaustion. This does not promise rollback of a store's prefix.
-/
#audit_proof ZkvmRef.native_control_halfword_fault
#audit_proof ZkvmRef.scalar_guard_load_is_terminal
#audit_proof ZkvmRef.scalar_guard_store_is_terminal

/-! ## 4. Reason about a defined memory call
With the stated ABI, bounds, permissions, and initialized source bytes, `memmove` copies from
the original source snapshot even when the objects overlap, without changing unrelated bytes.
-/
#audit_proof ZkvmRef.memmove_exact

/-! ## 5. Compose legal I/O calls
With installed input metadata and four disjoint, writable result cells, two `read_input` calls
write the same base and size to both pairs, leaving other bytes unchanged. Two `write_output`
calls on initialized, readable slices append their exact bytes in call order without writing RAM.
-/
#audit_proof ZkvmRef.read_input_twice_preserves_first
#audit_proof ZkvmRef.write_output_twice_appends_in_order
