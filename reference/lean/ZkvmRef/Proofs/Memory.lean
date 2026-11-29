import ZkvmRef.ProtectionSpec

open LeanRV64DExecutable.Functions Sail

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

private theorem hasAttributes_cons (r : zkvm_interval) (rs : List zkvm_interval)
    (addr : Int) (perm : zkvm_perm) (owner : zkvm_owner) :
    IntervalAttributesAt (r :: rs) addr perm owner ↔
      (r.lo ≤ addr ∧ addr < r.hi ∧ r.perm = perm ∧ r.owner = owner) ∨
      IntervalAttributesAt rs addr perm owner := by
  simp [IntervalAttributesAt, List.mem_cons, or_and_right, exists_or]

/-- Carving a range preserves permission and origin at every byte outside it. -/
theorem unpaint_preserves_attributes_outside (rs : List zkvm_interval)
    (lo hi addr : Int) (perm : zkvm_perm) (owner : zkvm_owner)
    (outside : addr < lo ∨ hi ≤ addr) :
    IntervalAttributesAt (zkvm_unpaint rs lo hi) addr perm owner ↔ IntervalAttributesAt rs addr perm owner := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    cases r with
    | mk begin stop originalPerm originalOwner =>
      simp only [zkvm_unpaint]
      split
      · rfl
      · split
        · simp only [hasAttributes_cons, ih]
        · split <;> split <;> simp only [hasAttributes_cons, ih]
          all_goals
            by_cases equalPerm : originalPerm = perm <;>
              by_cases equalOwner : originalOwner = owner <;>
              simp_all only [decide_eq_true_eq, Int.not_le, Int.not_lt, and_true, and_false,
                false_or] <;>
              by_cases tail : IntervalAttributesAt rest addr perm owner <;>
              simp only [tail, or_true, or_false, false_iff] <;>
              first | omega | (constructor <;> intro witness <;> omega)

theorem unpaint_attributes_iff (rs : List zkvm_interval) (lo hi addr : Int)
    (perm : zkvm_perm) (owner : zkvm_owner)
    (ordered : rs.Pairwise (fun a b => a.lo ≤ b.lo)) :
    IntervalAttributesAt (zkvm_unpaint rs lo hi) addr perm owner ↔
      (addr < lo ∨ hi ≤ addr) ∧ IntervalAttributesAt rs addr perm owner := by
  by_cases outside : addr < lo ∨ hi ≤ addr
  · simpa only [outside, true_and] using
      unpaint_preserves_attributes_outside rs lo hi addr perm owner outside
  · have inside : lo ≤ addr ∧ addr < hi := by omega
    have removed := unpaint_removes_interval rs lo hi addr ordered inside
    constructor
    · rintro ⟨r, membership, lower, upper, _⟩
      exact (removed ⟨r, membership, lower, upper⟩).elim
    · exact fun result => (outside result.1).elim

private theorem no_overlap (a b : zkvm_range) (h : SeparateRanges a b) :
    zkvm_range_overlaps a b = false := by
  cases observed : zkvm_range_overlaps a b
  · rfl
  · exact False.elim (h ((range_overlaps_iff _ _).mp observed))

/-- A profile meeting the independent range contract clears the compiled
profile checker, including the zero-sized and reserved-stack cases. -/
theorem profile_accepts_well_formed (p : MemoryProfile) (well : ProfileWellFormed p) :
    zkvm_profile_error p = none := by
  rcases well with ⟨nonempty, limit, memory, memOK, input, stack, nullInput, nullStack, separate, guard⟩
  have ranges := (loadable_memory_iff _ _).mpr memOK
  have inputBounds := (range_inside_iff _ _).mpr input
  have stackBounds := (range_inside_iff _ _).mpr stack
  have inputClear : zkvm_range_overlaps p.input zkvm_null_page = false := no_overlap _ _ nullInput
  have stackClear : zkvm_range_overlaps p.stack zkvm_null_page = false := no_overlap _ _ nullStack
  have apart := no_overlap _ _ separate
  have endOK : ¬ 18446744073709551616 < zkvm_range_end p.address_space := by
    rw [range_endpoint_exact]
    exact Int.not_lt.mpr limit
  have noEmpty : p.address_space.size ≠ 0#64 := nonempty
  have z : (zeros : BitVec 64) = 0#64 := rfl
  cases mem : p.memory with
  | nil => exact (memory mem).elim
  | cons region regions =>
    rw [mem] at ranges
    by_cases stackEmpty : p.stack.size = 0#64
    · simp [zkvm_profile_error, z, noEmpty, endOK, mem, ranges, inputBounds, stackBounds,
            inputClear, stackClear, apart, stackEmpty, LeanRV64DExecutable.Functions.not] <;> rfl
    · obtain ⟨guardSize, guardBounds, guardSeparate⟩ := guard stackEmpty
      have guardStart : ¬ Sail.BitVec.toNatInt p.stack.base < Sail.BitVec.toNatInt zkvm_page_size := by
        change ¬ (p.stack.base.toNat : Int) < 4096
        omega
      have guardInside : zkvm_range_in_space (zkvm_stack_guard p) p.address_space = true :=
        (range_inside_iff _ _).mpr guardBounds
      have guardClear : zkvm_range_overlaps p.input (zkvm_stack_guard p) = false :=
        no_overlap _ _ guardSeparate
      simp [zkvm_profile_error, z, noEmpty, endOK, mem, ranges, inputBounds, stackBounds,
            inputClear, stackClear, apart, stackEmpty, guardStart, guardInside, guardClear,
            LeanRV64DExecutable.Functions.not] <;> rfl


/-- Only the canonical ELF X and RX regions grant execution. No region grants
both write and execute, and the PMA conversion preserves both endpoints. -/
theorem pma_region_permissions (r : zkvm_region) :
    let region := zkvm_pma_region r
    region.base = r.base ∧ region.size = r.size ∧
      (region.attributes.readable = true ↔ r.perm ≠ .ZKVM_PERM_X) ∧
      (region.attributes.writable = true ↔ r.perm = .ZKVM_PERM_RW) ∧
      (region.attributes.executable = true ↔ r.perm = .ZKVM_PERM_X ∨ r.perm = .ZKVM_PERM_RX) := by
  cases r with
  | mk base size perm => cases perm <;> simp [zkvm_pma_region]

theorem host_range_no_wrap (a : BitVec 64) (n : Int) :
    zkvm_no_wrap a n = true ↔ 0 ≤ n ∧ (a.toNat : Int) + n ≤ 18446744073709551616 := by
  simp [zkvm_no_wrap, Sail.BitVec.toNatInt]

theorem host_rejects_wrapping_range (state : MState) (a : BitVec 64) (n : Int)
    (wraps : (a.toNat : Int) + n > 18446744073709551616) :
    (zkvm_readable a n).run state = .ok false state ∧
      (zkvm_writable a n).run state = .ok false state := by
  have rejected : zkvm_no_wrap a n = false := by
    cases h : zkvm_no_wrap a n
    · rfl
    · have within := ((host_range_no_wrap a n).mp h).2
      omega
  constructor
  · simp [zkvm_readable, rejected, LeanRV64DExecutable.Functions.not]
    rfl
  · simp [zkvm_writable, rejected, LeanRV64DExecutable.Functions.not]
    rfl

theorem insert_interval_membership (added item : zkvm_interval) (regions : List zkvm_interval) :
    item ∈ zkvm_insert_interval added regions ↔ item = added ∨ item ∈ regions := by
  induction regions with
  | nil => simp [zkvm_insert_interval]
  | cons head rest ih =>
    simp only [zkvm_insert_interval]
    split
    · simp
    · simp only [List.mem_cons, ih]
      grind

theorem insert_interval_preserves_order (added : zkvm_interval) (regions : List zkvm_interval)
    (ordered : regions.Pairwise (fun a b => a.lo ≤ b.lo)) :
    (zkvm_insert_interval added regions).Pairwise (fun a b => a.lo ≤ b.lo) := by
  induction regions with
  | nil => simp [zkvm_insert_interval]
  | cons head rest ih =>
    obtain ⟨beforeRest, restOrdered⟩ := List.pairwise_cons.mp ordered
    simp only [zkvm_insert_interval]
    split
    · rename_i first
      have atHead : added.lo ≤ head.lo := by simpa using first
      apply List.pairwise_cons.mpr
      refine ⟨?_, ordered⟩
      intro r membership
      rcases List.mem_cons.mp membership with eq | inRest
      · simpa [eq] using atHead
      · exact Int.le_trans atHead (beforeRest r inRest)
    · rename_i afterHead
      have atHead : head.lo ≤ added.lo := by
        have later : ¬ added.lo ≤ head.lo := by simpa using afterHead
        omega
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih restOrdered⟩
      intro r membership
      rcases (insert_interval_membership added r rest).mp membership with eq | inRest
      · simpa [eq] using atHead
      · exact beforeRest r inRest

/-- Painting updates exactly the selected bytes and their permission and origin,
with the existing per-byte labels preserved everywhere else. -/
theorem paint_attributes_iff (regions : List zkvm_interval) (lo hi addr : Int)
    (paintedPerm : zkvm_perm) (paintedOwner : zkvm_owner) (perm : zkvm_perm) (owner : zkvm_owner)
    (ordered : regions.Pairwise (fun a b => a.lo ≤ b.lo)) :
    IntervalAttributesAt (zkvm_paint regions lo hi paintedPerm paintedOwner) addr perm owner ↔
      (lo ≤ addr ∧ addr < hi ∧ paintedPerm = perm ∧ paintedOwner = owner) ∨
      ((addr < lo ∨ hi ≤ addr) ∧ IntervalAttributesAt regions addr perm owner) := by
  by_cases same : lo = hi
  · subst hi
    have outside : addr < lo ∨ lo ≤ addr := by omega
    have empty : ¬ (lo ≤ addr ∧ addr < lo ∧ paintedPerm = perm ∧ paintedOwner = owner) := by omega
    simp [zkvm_paint, outside, empty]
  · have unequal : (lo == hi) = false := beq_eq_false_iff_ne.mpr same
    simp only [zkvm_paint, unequal, Bool.false_eq_true, if_false]
    let added : zkvm_interval := ⟨lo, hi, paintedPerm, paintedOwner⟩
    change IntervalAttributesAt (zkvm_insert_interval added (zkvm_unpaint regions lo hi)) addr perm owner ↔ _
    have inserted :
        IntervalAttributesAt (zkvm_insert_interval added (zkvm_unpaint regions lo hi)) addr perm owner ↔
        (lo ≤ addr ∧ addr < hi ∧ paintedPerm = perm ∧ paintedOwner = owner) ∨
        IntervalAttributesAt (zkvm_unpaint regions lo hi) addr perm owner := by
      simp only [IntervalAttributesAt, insert_interval_membership]
      constructor
      · rintro ⟨r, eq | member, point⟩
        · subst r
          exact Or.inl point
        · exact Or.inr ⟨r, member, point⟩
      · rintro (point | ⟨r, member, point⟩)
        · exact ⟨added, Or.inl rfl, point⟩
        · exact ⟨r, Or.inr member, point⟩
    rw [inserted, unpaint_attributes_iff _ _ _ _ _ _ ordered]

theorem unpaint_keeps_subintervals (regions : List zkvm_interval) (lo hi : Int) :
    ∀ r ∈ zkvm_unpaint regions lo hi, ∃ original ∈ regions,
      original.lo ≤ r.lo ∧ r.hi ≤ original.hi ∧
      r.perm = original.perm ∧ r.owner = original.owner := by
  induction regions with
  | nil => simp [zkvm_unpaint]
  | cons head rest ih =>
    have tail : ∀ r ∈ zkvm_unpaint rest lo hi, ∃ original ∈ head :: rest,
        original.lo ≤ r.lo ∧ r.hi ≤ original.hi ∧
        r.perm = original.perm ∧ r.owner = original.owner := by
      intro r present
      obtain ⟨original, member, attrs⟩ := ih r present
      exact ⟨original, List.mem_cons_of_mem head member, attrs⟩
    simp only [zkvm_unpaint]
    split
    · intro item member
      exact ⟨item, member, by simp⟩
    · rename_i beginsBefore
      have headLo : head.lo < hi := by simpa using beginsBefore
      split
      · intro r membership
        rcases List.mem_cons.mp membership with eq | inRest
        · subst r
          exact ⟨head, by simp, by simp⟩
        · exact tail r inRest
      · rename_i endsAfter
        have headHi : lo < head.hi := by simpa using endsAfter
        have left : ∃ original ∈ head :: rest,
            original.lo ≤ head.lo ∧ lo ≤ original.hi ∧
            head.perm = original.perm ∧ head.owner = original.owner :=
          ⟨head, by simp, Int.le_refl _, Int.le_of_lt headHi, rfl, rfl⟩
        have right : ∃ original ∈ head :: rest,
            original.lo ≤ hi ∧ head.hi ≤ original.hi ∧
            head.perm = original.perm ∧ head.owner = original.owner :=
          ⟨head, by simp, Int.le_of_lt headLo, Int.le_refl _, rfl, rfl⟩
        split <;> split <;> intro r membership
        · rcases List.mem_cons.mp membership with eq | next
          · subst r
            exact left
          · rcases List.mem_cons.mp next with eq | inRest
            · subst r
              exact right
            · exact tail r inRest
        · rcases List.mem_cons.mp membership with eq | inRest
          · subst r
            exact left
          · exact tail r inRest
        · rcases List.mem_cons.mp membership with eq | inRest
          · subst r
            exact right
          · exact tail r inRest
        · exact tail r membership

theorem unpaint_preserves_ordered_disjoint (regions : List zkvm_interval) (lo hi : Int)
    (range : lo ≤ hi) (apart : regions.Pairwise (fun a b => a.hi ≤ b.lo)) :
    (zkvm_unpaint regions lo hi).Pairwise (fun a b => a.hi ≤ b.lo) := by
  induction regions with
  | nil => simp [zkvm_unpaint]
  | cons head rest ih =>
    obtain ⟨beforeAll, tailApart⟩ := List.pairwise_cons.mp apart
    have orderedTail := ih tailApart
    have boundTail : ∀ r ∈ zkvm_unpaint rest lo hi, head.hi ≤ r.lo := by
      intro r member
      obtain ⟨q, original, bounds, _⟩ := unpaint_keeps_subintervals rest lo hi r member
      exact Int.le_trans (beforeAll q original) bounds
    simp only [zkvm_unpaint]
    split
    · exact apart
    · split
      · exact List.pairwise_cons.mpr ⟨boundTail, orderedTail⟩
      · rename_i endsAfter
        have headHi : lo < head.hi := by simpa using endsAfter
        have leftBeforeTail (r) (member : r ∈ zkvm_unpaint rest lo hi) : lo ≤ r.lo :=
          Int.le_trans (Int.le_of_lt headHi) (boundTail r member)
        have rightOrdered : ({head with lo := hi} :: zkvm_unpaint rest lo hi).Pairwise
            (fun a b => a.hi ≤ b.lo) :=
          List.pairwise_cons.mpr ⟨boundTail, orderedTail⟩
        split <;> split
        · refine List.pairwise_cons.mpr ⟨?_, rightOrdered⟩
          intro r member
          rcases List.mem_cons.mp member with eq | later
          · subst r
            exact range
          · exact leftBeforeTail r later
        · exact List.pairwise_cons.mpr ⟨leftBeforeTail, orderedTail⟩
        · exact rightOrdered
        · exact orderedTail

end ZkvmRef
