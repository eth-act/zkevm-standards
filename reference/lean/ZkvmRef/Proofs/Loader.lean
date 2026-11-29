import ZkvmRef.LoaderSpec

open Sail LeanRV64DExecutable.Functions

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


/-- Only loadable entries may contribute bytes to the ELF memory image. -/
theorem load_headers_iff (header : zkvm_phdr) (headers : List zkvm_phdr) :
    header ∈ zkvm_loads headers ↔ header ∈ headers ∧ header.ptype = 1 := by
  induction headers with
  | nil => simp [zkvm_loads]
  | cons h hs ih =>
    simp only [zkvm_loads, zkvm_is_load, beq_iff_eq, show ZKVM_PT_LOAD = 1 from rfl]
    split
    · rename_i isLoad
      simp only [List.mem_cons, ih]
      grind
    · rename_i other
      simp only [List.mem_cons, ih]
      grind

/-- Successful segment checks bound all file slices by the input size, without
performing endpoint arithmetic in fixed-width registers. Offset and size
nonnegativity are a separate property of parsing the unsigned ELF fields. -/
theorem checked_segment_ends_in_file (p : MemoryProfile) (length : Int)
    (headers : List zkvm_phdr) (checked : zkvm_check_segments p length headers = none) :
    ∀ h ∈ headers, h.filesz ≤ h.memsz ∧ h.offset + h.filesz ≤ length := by
  induction headers with
  | nil => simp
  | cons h hs ih =>
    simp only [zkvm_check_segments] at checked
    split at checked
    · contradiction
    · rename_i hasSize
      split at checked
      · contradiction
      · rename_i inFile
        simp only [List.forall_mem_cons]
        refine ⟨⟨by simpa using hasSize, by simpa using inFile⟩, ?_⟩
        split at checked <;> try contradiction
        split at checked <;> try contradiction
        split at checked <;> try contradiction
        split at checked <;> try contradiction
        all_goals split at checked <;> first | contradiction | exact ih checked

/-- The generated single-byte physical write used by the loader is total and
changes precisely that byte in the pinned Sail state. -/
theorem loader_byte_write_exact (state : MState) (address : BitVec 64) (data : BitVec 8) :
    (write_ram .Write_plain (.Physaddr address) 1 data default_meta).run state =
      .ok true {state with mem := state.mem.insert address.toNat data} := by
  show (write_ram .Write_plain (.Physaddr address) 1 data default_meta).run state =
      .ok true {state with mem := state.mem.insert address.toNat data}
  simp [write_ram, ConcurrencyInterfaceV1.sail_mem_write, PreSail.ConcurrencyInterfaceV1.sail_mem_write,
    PreSail.writeBytes, PreSail.writeByte]
  rfl

theorem loader_disjoint_byte_writes_commute (state : MState) (a b : BitVec 64)
    (x y : BitVec 8) (different : a ≠ b) :
    (do
      let _ ← write_ram .Write_plain (.Physaddr a) 1 x default_meta
      write_ram .Write_plain (.Physaddr b) 1 y default_meta : SailM Bool).run state =
    (do
      let _ ← write_ram .Write_plain (.Physaddr b) 1 y default_meta
      write_ram .Write_plain (.Physaddr a) 1 x default_meta : SailM Bool).run state := by
  simp only [EStateM.run_bind, loader_byte_write_exact]
  have keys : a.toNat ≠ b.toNat := fun same => different (BitVec.toNat_inj.mp same)
  have sameMemory : (state.mem.insert a.toNat x).insert b.toNat y =
      (state.mem.insert b.toNat y).insert a.toNat x := by
    apply Std.ExtHashMap.ext_getElem?
    intro byte
    simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq]
    by_cases atA : a.toNat = byte <;> by_cases atB : b.toNat = byte <;> simp_all
  rw [sameMemory]

end ZkvmRef
