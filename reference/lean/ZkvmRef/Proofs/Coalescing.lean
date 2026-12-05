import ZkvmRef.Proofs.Memory
import ZkvmRef.Proofs.PhysicalAccess
import ZkvmRef.Proofs.Boot

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

/-- Both interval endpoints fit in the address representation and the interval has a byte. -/
def ProperInterval (lo hi : Int) : Prop := 0 ≤ lo ∧ lo < hi ∧ hi < 2 ^ 64

def regionEnd (r : zkvm_region) : Int := (r.base.toNat : Int) + r.size.toNat

def RegionHasPermission (regions : List zkvm_region) (addr : Int) (perm : zkvm_perm) : Prop :=
  ∃ r ∈ regions, (r.base.toNat : Int) ≤ addr ∧ addr < regionEnd r ∧ r.perm = perm

def IntervalHasPermission (regions : List zkvm_interval) (addr : Int) (perm : zkvm_perm) : Prop :=
  ∃ r ∈ regions, r.lo ≤ addr ∧ addr < r.hi ∧ r.perm = perm

private theorem truncate_exact (value : Int) (bounds : 0 ≤ value ∧ value < 2 ^ 64) :
    ((to_bits_truncate (l := 64) value).toNat : Int) = value := by
  have encoded : (value.toNat : Int) = value := Int.toNat_of_nonneg bounds.1
  have nonnegative : max value 0 = value := by omega
  rw [← encoded]
  simp [to_bits_truncate, get_slice_int, BitVec.extractLsb', nonnegative]
  omega

private def packRegion (lo hi : Int) (perm : zkvm_perm) : zkvm_region :=
  ⟨to_bits_truncate lo, to_bits_truncate (hi - lo), perm⟩

private theorem packed_region_base_end (lo hi : Int) (perm : zkvm_perm)
    (bounds : ProperInterval lo hi) :
    ((packRegion lo hi perm).base.toNat : Int) = lo ∧ regionEnd (packRegion lo hi perm) = hi := by
  obtain ⟨nonnegative, increasing, below⟩ := bounds
  have begin := truncate_exact lo (by omega)
  have length := truncate_exact (hi - lo) (by omega)
  exact ⟨begin, by
    change ((to_bits_truncate (l := 64) lo).toNat : Int) +
      ((to_bits_truncate (l := 64) (hi - lo)).toNat : Int) = hi
    rw [begin, length]
    omega⟩

private theorem regionPermission_cons (r : zkvm_region) (rs : List zkvm_region)
    (addr : Int) (perm : zkvm_perm) :
    RegionHasPermission (r :: rs) addr perm ↔
      ((r.base.toNat : Int) ≤ addr ∧ addr < regionEnd r ∧ r.perm = perm) ∨
      RegionHasPermission rs addr perm := by
  simp [RegionHasPermission, List.mem_cons, or_and_right, exists_or]

private theorem intervalPermission_cons (r : zkvm_interval) (rs : List zkvm_interval)
    (addr : Int) (perm : zkvm_perm) :
    IntervalHasPermission (r :: rs) addr perm ↔
      (r.lo ≤ addr ∧ addr < r.hi ∧ r.perm = perm) ∨ IntervalHasPermission rs addr perm := by
  simp [IntervalHasPermission, List.mem_cons, or_and_right, exists_or]

private theorem packed_cons (lo hi : Int) (perm : zkvm_perm) (regions : List zkvm_region)
    (bounds : ProperInterval lo hi) (tail : ∀ r ∈ regions, ProperInterval r.base.toNat (regionEnd r))
    (addr : Int) (access : zkvm_perm) :
    (∀ r ∈ packRegion lo hi perm :: regions, ProperInterval r.base.toNat (regionEnd r)) ∧
      (RegionHasPermission (packRegion lo hi perm :: regions) addr access ↔
        (lo ≤ addr ∧ addr < hi ∧ perm = access) ∨ RegionHasPermission regions addr access) := by
  obtain ⟨first, last⟩ := packed_region_base_end lo hi perm bounds
  rw [List.forall_mem_cons, regionPermission_cons, first, last]
  exact ⟨⟨bounds, tail⟩, Iff.rfl⟩

private theorem permission_beq (left right : zkvm_perm) :
    (left == right) = true ↔ left = right := by
  cases left <;> cases right <;> constructor <;> intro equal
  all_goals first | rfl | cases equal

/-- The compiled coalescer preserves permission at every byte and emits
nonempty regions within the physical address domain. -/
theorem coalescing_preserves_byte_permissions (regions : List zkvm_interval)
    (bounds : ∀ r ∈ regions, ProperInterval r.lo r.hi) :
    (∀ r ∈ zkvm_regions_of regions, ProperInterval r.base.toNat (regionEnd r)) ∧
      ∀ addr perm, RegionHasPermission (zkvm_regions_of regions) addr perm ↔
        IntervalHasPermission regions addr perm := by
  induction regions with
  | nil => simp [zkvm_regions_of, RegionHasPermission, IntervalHasPermission]
  | cons r rest ih =>
    obtain ⟨firstBound, restBounds⟩ := List.forall_mem_cons.mp bounds
    obtain ⟨tailBounds, tailPrecise⟩ := ih restBounds
    cases tailResult : zkvm_regions_of rest with
    | nil =>
      rw [tailResult] at tailPrecise
      have emitted : zkvm_regions_of (r :: rest) = [packRegion r.lo r.hi r.perm] := by
        simp [zkvm_regions_of, tailResult, packRegion]
      rw [emitted]
      constructor
      · exact (packed_cons _ _ _ [] firstBound (by simp) 0 r.perm).1
      · intro addr access
        rw [intervalPermission_cons, ← tailPrecise]
        exact (packed_cons _ _ _ [] firstBound (by simp) addr access).2
    | cons next others =>
      rw [tailResult] at tailBounds tailPrecise
      have nextBound := tailBounds next List.mem_cons_self
      have othersBounds := fun query member => tailBounds query (List.mem_cons_of_mem next member)
      by_cases seam : next.perm = r.perm ∧ (next.base.toNat : Int) = r.hi
      · have bounded : ProperInterval r.lo (regionEnd next) := by
          obtain ⟨rNonnegative, rNonempty, _⟩ := firstBound
          obtain ⟨nextNonnegative, nextNonempty, nextFits⟩ := nextBound
          have adjacent := seam.2
          exact ⟨rNonnegative, by omega, nextFits⟩
        have emitted : zkvm_regions_of (r :: rest) =
              packRegion r.lo (regionEnd next) r.perm :: others := by
          have length : r.hi - r.lo + next.size.toNat = regionEnd next - r.lo := by
            have adjacent := seam.2
            unfold regionEnd
            omega
          simp [zkvm_regions_of, tailResult, packRegion, Sail.BitVec.toNatInt, permission_beq, seam.1, seam.2, length]
        rw [emitted]
        constructor
        · exact (packed_cons _ _ _ others bounded othersBounds 0 r.perm).1
        · intro addr access
          rw [(packed_cons _ _ _ others bounded othersBounds addr access).2, intervalPermission_cons,
            ← tailPrecise, regionPermission_cons, seam.1, seam.2]
          by_cases matchPerm : r.perm = access
          · obtain ⟨_, left, _⟩ := firstBound
            obtain ⟨_, right, _⟩ := nextBound
            have adjacent := seam.2
            have split : (r.lo ≤ addr ∧ addr < regionEnd next) ↔
                (r.lo ≤ addr ∧ addr < r.hi) ∨ (r.hi ≤ addr ∧ addr < regionEnd next) := by omega
            simp [matchPerm, split, or_assoc]
          · simp [matchPerm]
      · have emitted : zkvm_regions_of (r :: rest) =
              packRegion r.lo r.hi r.perm :: next :: others := by
          simp [zkvm_regions_of, tailResult, packRegion, Sail.BitVec.toNatInt, permission_beq, seam]
        rw [emitted]
        constructor
        · exact (packed_cons _ _ _ (next :: others) firstBound tailBounds 0 r.perm).1
        · intro addr access
          rw [intervalPermission_cons, ← tailPrecise]
          exact (packed_cons _ _ _ (next :: others) firstBound tailBounds addr access).2

theorem guard_overlap_iff (regions : List zkvm_interval) (guard : zkvm_range) :
    zkvm_maps_into regions guard = true ↔
      ∃ r ∈ regions, ∃ addr, r.lo ≤ addr ∧ addr < r.hi ∧
        (guard.base.toNat : Int) ≤ addr ∧ addr < zkvm_range_end guard := by
  induction regions with
  | nil => simp [zkvm_maps_into]
  | cons r rest ih =>
    simp [zkvm_maps_into, Bool.or_eq_true, intervals_overlap_iff, Sail.BitVec.toNatInt,
      ih, List.mem_cons, or_and_right, exists_or]

/-- Coalescing adjacent equal-permission ranges cannot fill a byte of a guard
that passed the validator's interval check. -/
theorem coalesced_map_preserves_guard (intervals : List zkvm_interval) (guard : zkvm_range)
    (well : ∀ r ∈ intervals, ProperInterval r.lo r.hi)
    (clear : zkvm_maps_into intervals guard = false)
    (address : Int) (within : (guard.base.toNat : Int) ≤ address ∧ address < zkvm_range_end guard)
    (region : zkvm_region) (member : region ∈ zkvm_regions_of intervals) :
    address < (region.base.toNat : Int) ∨ regionEnd region ≤ address := by
  obtain ⟨_, precise⟩ := coalescing_preserves_byte_permissions intervals well
  by_cases left : address < (region.base.toNat : Int)
  · exact Or.inl left
  · by_cases right : regionEnd region ≤ address
    · exact Or.inr right
    · have mapped : RegionHasPermission (zkvm_regions_of intervals) address region.perm :=
        ⟨region, member, by omega, by omega, rfl⟩
      obtain ⟨original, seen, lower, upper, _⟩ := (precise _ _).mp mapped
      have overlaps := (guard_overlap_iff intervals guard).mpr
        ⟨original, seen, address, lower, upper, within⟩
      simp [clear] at overlaps

theorem pma_regions_follow_coalesced_map (regions : List zkvm_region) :
    zkvm_pma_regions regions = regions.map zkvm_pma_region := by
  induction regions with
  | nil => rfl
  | cons region rest ih => simp [zkvm_pma_regions, ih]

/-- If an access contains a byte of a guard that cleared the interval check,
the actual Sail matcher finds no region in the coalesced physical map. -/
theorem guard_byte_has_no_pma_match (intervals : List zkvm_interval) (guard : zkvm_range)
    (well : ∀ r ∈ intervals, ProperInterval r.lo r.hi)
    (clear : zkvm_maps_into intervals guard = false)
    (address : Nat) (within : (guard.base.toNat : Int) ≤ address ∧ (address : Int) < zkvm_range_end guard)
    (base size : BitVec 64) (valid : base.toNat + size.toNat < 2 ^ 64)
    (overlap : base.toNat ≤ address ∧ address < base.toNat + size.toNat) :
    matching_pma_region_bits_range (zkvm_pma_regions (zkvm_regions_of intervals)) base size = none := by
  rw [pma_regions_follow_coalesced_map]
  apply pma_has_no_matching_region_at_gap _ _ _ address valid overlap
  intro region seen
  obtain ⟨r, member, rfl⟩ := List.mem_map.mp seen
  obtain ⟨start, length, _⟩ := pma_region_permissions r
  obtain ⟨bounds, _⟩ := coalescing_preserves_byte_permissions intervals well
  have outside := coalesced_map_preserves_guard intervals guard well clear address within r member
  have hi := (bounds r member).2.2
  rw [start, length]
  unfold regionEnd at outside hi
  omega

/-- The actual boot map has no matching physical region for any nonwrapping
access touching the null guard or a configured stack guard. -/
theorem accepted_elf_boot_guards_unmapped (profile : MemoryProfile) (elf input : ByteArray)
    (gprs : Gprs) (image : Image) (well : ProfileWellFormed profile)
    (limit : AddressEnd profile.address_space < 2 ^ 64)
    (accepted : zkvm_validate profile (byteVector elf) = .Ok image)
    (fits : input.size ≤ profile.input.size.toNat) :
    ∃ final, boot profile elf input gprs = .ok final ∧
      ∃ physicalMap, final.regs.get? Register.pma_regions = some physicalMap ∧
        ∀ (guard : zkvm_range) (address : Nat) (base size : BitVec 64),
          (guard = zkvm_null_page ∨
            (profile.stack.size ≠ (zeros : BitVec 64) ∧ guard = zkvm_stack_guard profile)) →
          RangeHasByte guard address →
          base.toNat + size.toNat < 2 ^ 64 →
          (base.toNat ≤ address ∧ address < base.toNat + size.toNat) →
          matching_pma_region_bits_range physicalMap base size = none := by
  obtain ⟨sizes, intervals, regions, bounded, nullClear, stackClear⟩ :=
    validated_sizes_and_guard_map profile (byteVector elf) image accepted
  have valid : validate profile elf = .ok image := by simp [validate, accepted]
  obtain ⟨final, booted, mapped⟩ := validated_image_boots profile elf input gprs image valid sizes fits
  refine ⟨final, booted, zkvm_pma_regions image.regions, mapped, ?_⟩
  intro guard address base size kind inside noWrap overlap
  have clear : zkvm_maps_into intervals guard = false := by
    rcases kind with eq | ⟨stack, eq⟩
    · simpa only [eq] using nullClear
    · simpa only [eq] using stackClear stack
  have proper : ∀ region ∈ intervals, ProperInterval region.lo region.hi := by
    intro region member
    obtain ⟨start, ordered, stop⟩ := bounded well region member
    exact ⟨start, ordered, by omega⟩
  rw [regions]
  apply guard_byte_has_no_pma_match intervals guard proper clear address
  · simpa only [range_endpoint_exact, AddressEnd] using inside
  · exact noWrap
  · exact overlap

/-- No compiled PMA region can give both write and execute access. -/
theorem coalesced_pma_regions_preserve_wx (regions : List zkvm_region) :
    ∀ region ∈ zkvm_pma_regions regions,
      ¬ (region.attributes.writable = true ∧ region.attributes.executable = true) := by
  intro region member
  rw [pma_regions_follow_coalesced_map] at member
  obtain ⟨source, _, rfl⟩ := List.mem_map.mp member
  obtain ⟨_, _, _, writable, executable⟩ := pma_region_permissions source
  rintro ⟨write, execute⟩
  have written := writable.mp write
  have executed := executable.mp execute
  simp [written] at executed

/-- Every accepted ELF with fitting input boots with W^X in its actual PMA map. -/
theorem accepted_elf_boot_respects_wx (profile : MemoryProfile) (elf input : ByteArray)
    (gprs : Gprs) (image : Image)
    (accepted : zkvm_validate profile (byteVector elf) = .Ok image)
    (fits : input.size ≤ profile.input.size.toNat) :
    ∃ final, boot profile elf input gprs = .ok final ∧ WXRespected final := by
  have valid : validate profile elf = .ok image := by simp [validate, accepted]
  have sizes := validated_sizes_fit_segment_memory profile (byteVector elf) image accepted
  obtain ⟨final, booted, mapped⟩ := validated_image_boots profile elf input gprs image valid sizes fits
  refine ⟨final, booted, ?_⟩
  simpa [WXRespected, pmaRegions, regOr, mapped] using coalesced_pma_regions_preserve_wx image.regions

end ZkvmRef
