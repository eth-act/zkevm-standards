import ZkvmRef.LoaderSpec

open LeanRV64DExecutable.Functions

namespace ZkvmRef

private theorem exec_flag_iff (ph : zkvm_phdr) :
    zkvm_is_exec ph = true ↔ ph.flags.getLsbD 0 = true := by
  have mask : ZKVM_PF_X = 1#32 := rfl
  have zero : (zeros : BitVec 32) = 0#32 := rfl
  simp [zkvm_is_exec, mask, zero, ← BitVec.toNat_inj, BitVec.getLsbD]

/-- Entry containment in the actual compiled search is byte-exact. The
independent predicate talks about the ELF permission bit. -/
theorem entry_in_exec_iff (entry : Int) (headers : List zkvm_phdr) :
    zkvm_entry_in_exec entry headers = true ↔ ∃ ph ∈ headers,
      ph.flags.getLsbD 0 = true ∧ ph.vaddr ≤ entry ∧ entry < ph.vaddr + ph.memsz := by
  induction headers with
  | nil => simp [zkvm_entry_in_exec]
  | cons header rest ih =>
    simp only [zkvm_entry_in_exec, Bool.or_eq_true, Bool.and_eq_true, exec_flag_iff,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (head | ⟨ph, mem, tail⟩)
      · exact ⟨header, Or.inl rfl, head⟩
      · exact ⟨ph, Or.inr mem, tail⟩
    · rintro ⟨ph, eq | mem, contains⟩
      · exact Or.inl (eq ▸ contains)
      · exact Or.inr ⟨ph, mem, contains⟩

end ZkvmRef
