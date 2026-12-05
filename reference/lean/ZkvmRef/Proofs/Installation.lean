import ZkvmRef.Proofs.ElfParsing

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

private theorem file_writes_agree {length₁ length₂ : Nat}
    (first : Vector (BitVec 8) length₁) (second : Vector (BitVec 8) length₂)
    (firstOffset secondOffset : Int) (indices : List Nat) (initial : BitVec 64 × ByteMemory)
    (same : ∀ i ∈ indices, sourceByte first (firstOffset + (i : Int)) = sourceByte second (secondOffset + (i : Int))) :
    List.foldl (writeAtOffset first firstOffset) initial indices =
      List.foldl (writeAtOffset second secondOffset) initial indices := by
  induction indices generalizing initial with
  | nil => rfl
  | cons index tail ih =>
    simp only [List.foldl_cons, writeAtOffset, same index (List.mem_cons_self ..)]
    apply ih
    intro i present
    exact same i (List.mem_cons_of_mem index present)

private theorem segment_updates_agree {length₁ length₂ : Nat}
    (first : Vector (BitVec 8) length₁) (second : Vector (BitVec 8) length₂)
    (segments : List zkvm_phdr) (memory : ByteMemory)
    (same : SegmentFileBytesMatch first second segments) :
    List.foldl (segmentFileWrites first) memory segments =
      List.foldl (segmentFileWrites second) memory segments := by
  induction segments generalizing memory with
  | nil => rfl
  | cons header rest ih =>
    have tails : SegmentFileBytesMatch first second rest :=
      fun segment member type => same segment (List.mem_cons_of_mem header member) type
    by_cases loaded : header.ptype = 1
    · have sameFile : List.foldl (writeAtOffset first header.offset)
          (to_bits_truncate header.vaddr, memory) (List.range' 0 header.filesz.toNat) =
        List.foldl (writeAtOffset second header.offset)
          (to_bits_truncate header.vaddr, memory) (List.range' 0 header.filesz.toNat) := by
        apply file_writes_agree
        intro i present
        have within : i < header.filesz.toNat := by
          simpa [List.mem_range'] using present
        exact same header (List.mem_cons_self ..) loaded i (by omega) (by omega)
      simp only [List.foldl_cons, segmentFileWrites, if_pos loaded, sameFile]
      have sameBss : ∀ initial : BitVec 64 × ByteMemory,
          List.foldl (writeAtOffset first length₁) initial (List.range' 0 (header.memsz - header.filesz).toNat) =
          List.foldl (writeAtOffset second length₂) initial (List.range' 0 (header.memsz - header.filesz).toNat) := by
        intro initial
        apply file_writes_agree
        intro i present
        have firstPast : ¬ (length₁ : Int) + i < length₁ := by omega
        have secondPast : ¬ (length₂ : Int) + i < length₂ := by omega
        simp [sourceByte, firstPast, secondPast]
      rw [sameBss]
      exact ih _ tails
    · simpa only [List.foldl_cons, segmentFileWrites, if_neg loaded] using ih memory tails

/-- The generated loader writes identical machine memory when the program
header list and all loaded file bytes agree. Unmapped file bytes are outside
this equality's premise. -/
theorem segment_loading_depends_only_on_loaded_file_bytes {length₁ length₂ : Nat}
    (state : MState) (first : Vector (BitVec 8) length₁) (second : Vector (BitVec 8) length₂)
    (segments : List zkvm_phdr)
    (sizes : ∀ header ∈ segments, header.ptype = 1 → 0 ≤ header.filesz ∧ header.filesz ≤ header.memsz)
    (same : SegmentFileBytesMatch first second segments) :
    (zkvm_write_segments first segments).run state = (zkvm_write_segments second segments).run state := by
  rw [segment_loading_refines _ _ _ sizes, segment_loading_refines _ _ _ sizes,
    segment_updates_agree first second segments state.mem same]

theorem library_slot_depends_only_on_loaded_file_bytes {length₁ length₂ : Nat}
    (first : Vector (BitVec 8) length₁) (second : Vector (BitVec 8) length₂) (segments : List zkvm_phdr)
    (address : Int) (function : zkvm_library_fn) (same : SegmentFileBytesMatch first second segments) :
    zkvm_slot_at first address function segments = zkvm_slot_at second address function segments := by
  induction segments with
  | nil => rfl
  | cons header rest ih =>
    have tails : SegmentFileBytesMatch first second rest :=
      fun segment member type => same segment (List.mem_cons_of_mem header member) type
    have lengthSlot : zkvm_slot_size = 16 := rfl
    simp only [zkvm_slot_at, lengthSlot, Bool.and_eq_true, decide_eq_true_eq]
    by_cases inSegment : zkvm_is_load header = true ∧ zkvm_is_exec header = true ∧
        header.vaddr ≤ address ∧ address + 16 ≤ header.vaddr + header.filesz
    · simp only [if_pos inSegment]
      obtain ⟨load, _, lower, upper⟩ := inSegment
      have loadVal : header.ptype = 1 := by
        simpa [zkvm_is_load, show ZKVM_PT_LOAD = 1 from rfl] using load
      have word (position : Int) (lo : 0 ≤ position) (hi : position + 4 ≤ 16) :
          zkvm_rd first (header.offset + (address - header.vaddr) + position) 4 =
          zkvm_rd second (header.offset + (address - header.vaddr) + position) 4 := by
        apply elf_read_depends_only_on_field_bytes
        intro i natural inWord
        simpa only [Int.add_assoc] using same header (List.mem_cons_self ..) loadVal
          (address - header.vaddr + position + i) (by omega) (by omega)
      have head := word 0 (by decide) (by decide)
      simp only [Int.add_zero] at head
      simp only [head, word 4 (by decide) (by decide), word 8 (by decide) (by decide), word 12 (by decide) (by decide)]
    · simpa only [if_neg inSegment] using ih tails

theorem library_bindings_depend_only_on_loaded_file_bytes {length₁ length₂ : Nat}
    (first : Vector (BitVec 8) length₁) (second : Vector (BitVec 8) length₂) (segments : List zkvm_phdr)
    (range : zkvm_range) (functions : List zkvm_library_fn) (same : SegmentFileBytesMatch first second segments) :
    zkvm_bindings first range segments functions = zkvm_bindings second range segments functions := by
  induction functions with
  | nil => rfl
  | cons _ _ ih =>
    simp only [zkvm_bindings, ih, library_slot_depends_only_on_loaded_file_bytes first second segments _ _ same]

/-- Apart from the validated image, installation consults only the segment bytes
that will be loaded, including any reference host-call markers. -/
theorem installation_depends_only_on_loaded_file_bytes {length₁ length₂ : Nat}
    (profile : MemoryProfile) (image : Image)
    (first : Vector (BitVec 8) length₁) (second : Vector (BitVec 8) length₂)
    (sizes : ∀ header ∈ image.elf.phdrs, header.ptype = 1 → 0 ≤ header.filesz ∧ header.filesz ≤ header.memsz)
    (same : SegmentFileBytesMatch first second image.elf.phdrs) :
    zkvm_install profile image first = zkvm_install profile image second := by
  have contents : zkvm_write_segments first image.elf.phdrs = zkvm_write_segments second image.elf.phdrs := by
    funext state
    exact segment_loading_depends_only_on_loaded_file_bytes state first second image.elf.phdrs sizes same
  simp only [zkvm_install, contents,
    library_bindings_depend_only_on_loaded_file_bytes first second image.elf.phdrs _ _ same]

end ZkvmRef
