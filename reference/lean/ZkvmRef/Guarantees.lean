import ZkvmRef.Proofs
import ZkvmRef.ProofAudit

/-! # Reference machine guarantees

These are properties of the executable Sail reference model. The proofs live in their
owning modules; the audit here checks that each named theorem is compiled and depends
only on the approved axioms.

## An accepted ELF can boot without section metadata

An accepted ELF boots from any permitted initial register assignment when the private
input fits the profile. For the same profile, input and registers, changing section data
or the file length leaves boot unchanged if the checked header fields and required load
bytes agree and the required headers, table and payloads still fit both files.
-/

#audit_proof ZkvmRef.accepted_elf_boots
#audit_proof ZkvmRef.elf_surplus_bytes_do_not_change_boot

/-! ## Boot installs guard gaps and never maps writable executable memory

For an accepted ELF and fitting input, no installed physical memory attributes (PMA)
region grants both write and execute access. If the profile is well formed and its
address-space end is below 2^64, a nonwrapping access that touches even one byte of
the null guard or configured stack guard has no matching region in the actual boot map.
-/

#audit_proof ZkvmRef.accepted_elf_boot_guards_unmapped
#audit_proof ZkvmRef.accepted_elf_boot_respects_wx

/-! ## Reached terminal results do not depend on extra fuel

Once the guest reaches a terminal result, more fuel cannot change the outcome, output
or final state. Two terminating witnesses for the same profile, ELF, bound input and
initial registers therefore agree. Neither result proves that the guest terminates.
-/

#audit_proof ZkvmRef.run_terminal_stable
#audit_proof ZkvmRef.halts_from_unique

/-! ## The checked linked CRT exits with the saved result of `main`

`Crt.certify` checks the pinned linked CRT (GCC 14.2.0, GNU ld 2.44), including its
instructions, entry, `sp`/`gp` setup and zeroed CRT BSS. Callbacks must return within
the chosen bound, preserve their checked ABI frames and not reenter the CRT or private
exit. The certified path calls each listed slot once: preinit and init in forward order,
then `main`, then registered destructors and fini in reverse order.
The private exit uses the low 32 bits of the saved result of `main`, not a finalizer's
`a0`. This is a result for a checked binary and run, not arbitrary compiler output
or a proof that arbitrary callbacks return.
-/

#audit_proof ZkvmRef.Crt.linked_crt_sequence

/-! ## How to verify a client against the model

Use `HaltsFrom` for an observation on a particular input and initial register state,
or `Halts` to require the same observation for every permitted register assignment.
To establish `NeverStuck` on admitted inputs, prove an invariant at boot, show steps
preserve it, and show that a running state satisfying it can step. This excludes
model errors along those prefixes, not guest faults or exhaustion of a fuel budget.

Transport to a vendor requires a separate argument for the relevant `Compliance.lean`
predicate, such as `ExecutionConforms`, `Type1Sound` or `Type2Sound`. The verifier
predicates assert that some input explains an accepted statement; accepting a proof
does not by itself identify a particular private input. This module does not establish
vendor compliance or verifier soundness.
-/

#audit_proof ZkvmRef.never_stuck_excludes_model_error
