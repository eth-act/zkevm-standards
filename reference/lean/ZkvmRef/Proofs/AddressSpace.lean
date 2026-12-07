import ZkvmRef.Loader

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

/-- The mathematical extent, independently of any XLEN conversion. -/
def SpanWithin (space : zkvm_address_space) (base size : Int) : Prop :=
  0 ≤ size ∧ (space.base.toNat : Int) ≤ base ∧ base + size ≤ space.limit

theorem span_in_space_iff (space : zkvm_address_space) (base size : Int) :
    zkvm_span_in_space space base size = true ↔ SpanWithin space base size := by
  simp [zkvm_span_in_space, SpanWithin, Sail.BitVec.toNatInt]

private theorem range_in_space_iff (space : zkvm_address_space) (r : zkvm_range) :
    zkvm_range_in_space space r = true ↔
      r.size = 0#64 ∨ SpanWithin space r.base.toNat r.size.toNat := by
  have zero : (zeros : BitVec 64) = 0#64 := rfl
  simp [zkvm_range_in_space, zero, Sail.BitVec.toNatInt, span_in_space_iff]

private theorem memory_in_space_iff (space : zkvm_address_space) (rs : List zkvm_range) :
    zkvm_memory_in_space space rs = true ↔
      ∀ r ∈ rs, r.size = 0#64 ∨ SpanWithin space r.base.toNat r.size.toNat := by
  induction rs with
  | nil => simp [zkvm_memory_in_space]
  | cons r rs ih => simp [zkvm_memory_in_space, range_in_space_iff, ih]

/-- The native symbol check can reject a valid ELF layout, but cannot change
the entry, program headers, or regions that the generic validator admitted. -/
theorem native_validation_layout {n : Nat} (p : MemoryProfile) (file : Vector (BitVec 8) n)
    (img : Image) (accepted : zkvm_validate p file = .Ok img) :
    ∃ core, zkvm_validate_elf p file = .Ok core ∧
      core.elf.entry = img.elf.entry ∧ core.elf.phdrs = img.elf.phdrs ∧ core.regions = img.regions := by
  unfold zkvm_validate at accepted
  cases generic : zkvm_validate_elf p file with
  | Err message => simp [generic] at accepted
  | Ok core =>
    simp only [generic] at accepted
    cases missing : zkvm_first_missing (zkvm_parse_symbols file) zkvm_required_symbols with
    | some name => simp [missing] at accepted
    | none =>
      simp only [missing, Sail.Result.Ok.injEq] at accepted
      cases accepted
      exact ⟨core, rfl, rfl, rfl, rfl⟩

/-- A successful validation has checked the declared space and all mapped profile ranges. -/
theorem validated_profile_bounds {n : Nat} (p : MemoryProfile) (file : Vector (BitVec 8) n)
    (img : Image) (accepted : zkvm_validate p file = .Ok img) :
    zkvm_profile_bounds_valid p = true := by
  obtain ⟨core, layout, _, _, _⟩ := native_validation_layout p file img accepted
  cases valid : zkvm_profile_bounds_valid p with
  | false => simp [zkvm_validate_elf, ExceptM.run, valid, LeanRV64DExecutable.Functions.not] at layout
  | true => rfl

/-- Nonempty input, stack and loadable RAM ranges all fit inside the same declared space. -/
theorem profile_ranges_within (p : MemoryProfile) (valid : zkvm_profile_bounds_valid p = true) :
    (p.address_space.base.toNat : Int) < p.address_space.limit ∧
    p.address_space.limit ≤ (2 : Int) ^ 64 ∧
    ∀ r ∈ p.input :: p.stack :: p.memory,
      r.size = 0#64 ∨ SpanWithin p.address_space r.base.toNat r.size.toNat := by
  simpa [zkvm_profile_bounds_valid, zkvm_space_valid, zkvm_address_limit, Sail.BitVec.toNatInt,
    range_in_space_iff, memory_in_space_iff, and_assoc] using valid

/-- A checked segment has its complete mathematical extent within the declared address space. -/
theorem checked_segment_span (p : MemoryProfile) (size : Int) (headers : List zkvm_phdr)
    (checked : zkvm_check_segments p size headers = none) (h : zkvm_phdr) (mem : h ∈ headers) :
    h.filesz ≤ h.memsz ∧ SpanWithin p.address_space h.vaddr h.memsz := by
  induction headers with
  | nil => simp at mem
  | cons a rest ih =>
    simp only [zkvm_check_segments] at checked
    split at checked
    · contradiction
    rename_i sizes
    split at checked
    · contradiction
    split at checked
    · contradiction
    split at checked
    · contradiction
    rename_i inSpace
    split at checked
    · contradiction
    cases mode : p.exec_perm <;> simp only [mode] at checked
    all_goals
      split at checked
      · contradiction
      rcases List.mem_cons.mp mem with rfl | inRest
      · exact ⟨by simpa using sizes, (span_in_space_iff _ _ _).mp (by
          cases fit : zkvm_span_in_space p.address_space h.vaddr h.memsz <;>
            simp_all [LeanRV64DExecutable.Functions.not])⟩
      · exact ih checked inRest

-- The cursor of zkvm_write_bytes starts at the given XLEN address and advances one byte per
-- iteration. It may show zero *after* a final write at 2^64 - 1; that cursor is not used.
private def installCursor (base : BitVec 64) : Nat → BitVec 64
  | 0 => base
  | n + 1 => installCursor base n + 1

private theorem truncate_addr (base : Int) :
    to_bits_truncate (l := 64) base = BitVec.ofInt 64 base := by
  apply BitVec.eq_of_toNat_eq
  simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    BitVec.toNat_ofInt]
  change (base % (2^65 : Int)).toNat % (2^64 : Int).toNat = (base % (2^64 : Int)).toNat
  rw [← Int.toNat_emod (Int.emod_nonneg _ (by decide : (2^65 : Int) ≠ 0))
    (by decide : 0 ≤ (2^64 : Int)), Int.emod_emod_of_dvd _ (by decide)]

private theorem cursor_eq (base : Int) (i : Nat) :
    installCursor (to_bits_truncate base) i = BitVec.ofInt 64 (base + i) := by
  induction i with
  | zero => simp [installCursor, truncate_addr]
  | succ i ih =>
    rw [installCursor, ih, Int.natCast_succ, ← Int.add_assoc, BitVec.ofInt_add (base + i) 1]
    rfl

private theorem unsigned_cursor_exact (base : Int) (i : Nat) (lo : 0 ≤ base + i)
    (hi : base + i < (2 : Int) ^ 64) :
    (installCursor (to_bits_truncate base) i).toNat = (base + i).toNat := by
  rw [cursor_eq, BitVec.toNat_ofInt, Int.emod_eq_of_lt lo (by simpa using hi)]

/-- The addresses written by the installer: the file loop followed by the zero-fill loop. -/
def SegmentWritesAt (h : zkvm_phdr) (address : Int) : Prop :=
  (∃ i : Nat, (i : Int) < h.filesz ∧
    ((installCursor (to_bits_truncate h.vaddr) i).toNat : Int) = address) ∨
  (∃ i : Nat, (i : Int) < h.memsz - h.filesz ∧
    ((installCursor (to_bits_truncate (h.vaddr + h.filesz)) i).toNat : Int) = address)

/-- Both installer loops write only their exact, disjoint portions of the half-open segment.
The converted XLEN address equals the mathematical byte address, even at the last RV64 byte. -/
theorem segment_write_footprint_iff (space : zkvm_address_space) (h : zkvm_phdr)
    (spaceTop : space.limit ≤ (2 : Int) ^ 64)
    (fits : SpanWithin space h.vaddr h.memsz) (fileSize : 0 ≤ h.filesz ∧ h.filesz ≤ h.memsz)
    (address : Int) : SegmentWritesAt h address ↔ h.vaddr ≤ address ∧ address < h.vaddr + h.memsz := by
  have hlo : 0 ≤ h.vaddr := Int.le_trans (Int.natCast_nonneg _) fits.2.1
  have hhi : h.vaddr + h.memsz ≤ (2 : Int) ^ 64 := Int.le_trans fits.2.2 spaceTop
  have exactAddr (base : Int) (i : Nat) (lo : 0 ≤ base + i) (hi : base + i < (2 : Int) ^ 64) :
      ((installCursor (to_bits_truncate base) i).toNat : Int) = base + i := by
    rw [unsigned_cursor_exact base i lo hi, Int.toNat_of_nonneg lo]
  constructor
  · rintro (⟨i, within, eq⟩ | ⟨i, within, eq⟩)
    · rw [exactAddr h.vaddr i (by omega) (by omega)] at eq
      omega
    · rw [exactAddr (h.vaddr + h.filesz) i (by omega) (by omega)] at eq
      omega
  · intro ⟨lower, upper⟩
    by_cases inFile : address < h.vaddr + h.filesz
    · have lo : 0 ≤ address - h.vaddr := by omega
      have index : ((address - h.vaddr).toNat : Int) = address - h.vaddr := Int.toNat_of_nonneg lo
      exact Or.inl ⟨(address - h.vaddr).toNat, by omega, by
        rw [exactAddr h.vaddr _ (by omega) (by omega)]; omega⟩
    · have lo : 0 ≤ address - (h.vaddr + h.filesz) := by omega
      have index : ((address - (h.vaddr + h.filesz)).toNat : Int) = address - (h.vaddr + h.filesz) :=
        Int.toNat_of_nonneg lo
      exact Or.inr ⟨(address - (h.vaddr + h.filesz)).toNat, by omega, by
        rw [exactAddr (h.vaddr + h.filesz) _ (by omega) (by omega)]; omega⟩

/-- The successful profile and segment checks bound every byte that either loop writes. -/
theorem checked_installer_nonwrap (p : MemoryProfile) (size : Int) (headers : List zkvm_phdr)
    (profileOK : zkvm_profile_bounds_valid p = true)
    (segmentsOK : zkvm_check_segments p size headers = none)
    (h : zkvm_phdr) (mem : h ∈ headers) (fileSize : 0 ≤ h.filesz) (address : Int)
    (write : SegmentWritesAt h address) :
    (p.address_space.base.toNat : Int) ≤ address ∧ address < p.address_space.limit := by
  have ⟨fitsFile, fitsSpace⟩ := checked_segment_span p size headers segmentsOK h mem
  have top := (profile_ranges_within p profileOK).2.1
  have inside := (segment_write_footprint_iff p.address_space h top fitsSpace
    ⟨fileSize, fitsFile⟩ address).mp write
  exact ⟨Int.le_trans fitsSpace.2.1 inside.1, Int.lt_of_lt_of_le inside.2 fitsSpace.2.2⟩

/-- Byte-level installer footprints preserve the checked disjointness of distinct load spans. -/
theorem checked_installer_disjoint (p : MemoryProfile) (size : Int) (headers : List zkvm_phdr)
    (profileOK : zkvm_profile_bounds_valid p = true)
    (segmentsOK : zkvm_check_segments p size headers = none)
    (fileSizes : ∀ h ∈ headers, 0 ≤ h.filesz)
    (separated : headers.Pairwise fun a b =>
      a.memsz = 0 ∨ b.memsz = 0 ∨ a.vaddr + a.memsz ≤ b.vaddr ∨ b.vaddr + b.memsz ≤ a.vaddr) :
    headers.Pairwise fun a b => ∀ address, ¬ (SegmentWritesAt a address ∧ SegmentWritesAt b address) := by
  have top := (profile_ranges_within p profileOK).2.1
  apply List.Pairwise.imp_of_mem _ separated
  intro a b ha hb apart address ⟨writeA, writeB⟩
  obtain ⟨fileA, rangeA⟩ := checked_segment_span p size headers segmentsOK a ha
  obtain ⟨fileB, rangeB⟩ := checked_segment_span p size headers segmentsOK b hb
  have inA := (segment_write_footprint_iff p.address_space a top rangeA
    ⟨fileSizes a ha, fileA⟩ address).mp writeA
  have inB := (segment_write_footprint_iff p.address_space b top rangeB
    ⟨fileSizes b hb, fileB⟩ address).mp writeB
  omega

end ZkvmRef
