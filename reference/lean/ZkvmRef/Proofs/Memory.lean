import ZkvmRef.ProtectionSpec

open LeanRV64DExecutable.Functions

namespace ZkvmRef

/-- The Sail overlap test finds exactly the common bytes of two half-open ranges. -/
theorem intervals_overlap_iff (lo hi a b : Int) :
    zkvm_overlaps lo hi a b = true ↔ ∃ address, lo ≤ address ∧ address < hi ∧ a ≤ address ∧ address < b := by
  simp only [zkvm_overlaps, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro bounds
    exact ⟨max lo a, by omega⟩
  · rintro ⟨address, bounds⟩
    omega

/-- The generated range check uses mathematical endpoints, including a
one-past-the-end address outside the RV64 bit-vector representation. -/
theorem range_endpoint_exact (region : zkvm_range) :
    zkvm_range_end region = (region.base.toNat : Int) + (region.size.toNat : Int) := by
  rfl

theorem range_inside_iff (region space : zkvm_range) :
    zkvm_range_in_space region space = true ↔ InAddressSpace region space := by
  have zero : (zeros : BitVec 64) = 0 := rfl
  simp [zkvm_range_in_space, zero, InAddressSpace, range_endpoint_exact, Sail.BitVec.toNatInt,
    AddressEnd]

theorem range_overlaps_iff (left right : zkvm_range) :
    zkvm_range_overlaps left right = true ↔ ∃ byte, RangeHasByte left byte ∧ RangeHasByte right byte := by
  simp [zkvm_range_overlaps, intervals_overlap_iff, range_endpoint_exact, Sail.BitVec.toNatInt,
    RangeHasByte, AddressEnd, and_assoc]

theorem overlaps_any_iff (left : zkvm_range) (rights : List zkvm_range) :
    zkvm_range_overlaps_any left rights = true ↔ ∃ right ∈ rights, ¬ SeparateRanges left right := by
  induction rights with
  | nil => simp [zkvm_range_overlaps_any]
  | cons right rights ih =>
    simp [zkvm_range_overlaps_any, ih, range_overlaps_iff, SeparateRanges]

theorem loadable_memory_iff (space : zkvm_range) (regions : List zkvm_range) :
    zkvm_memory_ok regions space = true ↔ LoadableMemoryWellFormed space regions := by
  have zero : (zeros : BitVec 64) = 0 := rfl
  induction regions with
  | nil => simp [zkvm_memory_ok, LoadableMemoryWellFormed]
  | cons region regions ih =>
    have clear : LeanRV64DExecutable.Functions.not (zkvm_range_overlaps_any region regions) = true ↔
        ∀ right ∈ regions, SeparateRanges region right := by
      change (!(zkvm_range_overlaps_any region regions)) = true ↔ _
      classical
      by_cases overlap : zkvm_range_overlaps_any region regions = true
      · obtain ⟨right, member, existsOverlap⟩ := (overlaps_any_iff _ _).mp overlap
        simp only [overlap, Bool.not_true, Bool.false_eq_true, false_iff]
        exact fun separated => existsOverlap (separated right member)
      · have absent : zkvm_range_overlaps_any region regions = false := by
          cases h : zkvm_range_overlaps_any region regions <;> simp_all
        simp only [absent, Bool.not_false, true_iff]
        intro right member
        exact Classical.byContradiction fun existsOverlap =>
          overlap ((overlaps_any_iff _ _).mpr ⟨right, member, existsOverlap⟩)
    simp only [zkvm_memory_ok, zero, Bool.and_eq_true, bne_iff_ne,
      range_inside_iff, clear, ih, LoadableMemoryWellFormed, List.forall_mem_cons, List.pairwise_cons]
    constructor
    · rintro ⟨nonzero, bounds, separated, elements, pairwise⟩
      exact ⟨⟨⟨nonzero, bounds⟩, elements⟩, separated, pairwise⟩
    · rintro ⟨⟨⟨nonzero, bounds⟩, elements⟩, separated, pairwise⟩
      exact ⟨nonzero, bounds, separated, elements, pairwise⟩


/-- The compiled split operation removes every byte of the carved range from
an input ordered by interval start. The early-exit branch uses that order. -/
theorem unpaint_removes_interval (regions : List zkvm_interval) (lo hi addr : Int)
    (ordered : regions.Pairwise (fun a b => a.lo ≤ b.lo))
    (inside : lo ≤ addr ∧ addr < hi) :
    ¬ ∃ r ∈ zkvm_unpaint regions lo hi, r.lo ≤ addr ∧ addr < r.hi := by
  induction regions with
  | nil => simp [zkvm_unpaint]
  | cons r rest ih =>
    obtain ⟨orderedHead, orderedRest⟩ := List.pairwise_cons.mp ordered
    have noRemainder := ih orderedRest
    simp only [zkvm_unpaint]
    split
    · rename_i headAfter
      have start : hi ≤ r.lo := by simpa using headAfter
      rintro ⟨q, member, atByte⟩
      rcases List.mem_cons.mp member with eq | member
      · subst q
        omega
      · have later := orderedHead q member
        omega
    · split
      · rename_i headBefore
        have stop : r.hi ≤ lo := by simpa using headBefore
        rintro ⟨q, member, atByte⟩
        rcases List.mem_cons.mp member with eq | member
        · subst q
          omega
        · exact noRemainder ⟨q, member, atByte⟩
      · have cutLeft : ¬ (r.lo ≤ addr ∧ addr < lo) := by omega
        have cutRight : ¬ (hi ≤ addr ∧ addr < r.hi) := by omega
        split
        · split <;> simp_all [List.mem_cons]
        · split <;> simp_all [List.mem_cons]

end ZkvmRef
