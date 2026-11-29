import ZkvmRef.Proofs.Memory

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

def IntervalsWithin (limit : Int) (regions : List zkvm_interval) : Prop :=
  ∀ r ∈ regions, 0 ≤ r.lo ∧ r.lo < r.hi ∧ r.hi ≤ limit

theorem unpaint_keeps_intervals_within (regions : List zkvm_interval) (lo hi limit : Int)
    (bounds : IntervalsWithin limit regions) :
    IntervalsWithin limit (zkvm_unpaint regions lo hi) := by
  induction regions with
  | nil => simp [zkvm_unpaint, IntervalsWithin]
  | cons head rest ih =>
    obtain ⟨headWithin, restWithin⟩ := List.forall_mem_cons.mp bounds
    have tail := ih restWithin
    unfold IntervalsWithin
    simp only [zkvm_unpaint]
    split
    · exact bounds
    · rename_i headBeginsBefore
      have headBegins : head.lo < hi := by simpa using headBeginsBefore
      split
      · exact List.forall_mem_cons.mpr ⟨headWithin, tail⟩
      · rename_i headEndsAfter
        have headEnds : lo < head.hi := by simpa using headEndsAfter
        obtain ⟨nonnegative, _, endBound⟩ := headWithin
        simp only [decide_eq_true_eq]
        by_cases left : head.lo < lo <;> by_cases right : hi < head.hi
        · simp only [if_pos left, if_pos right, List.forall_mem_cons]
          exact ⟨⟨nonnegative, left, by omega⟩, ⟨by omega, right, endBound⟩, tail⟩
        · simp only [if_pos left, if_neg right, List.forall_mem_cons]
          exact ⟨⟨nonnegative, left, by omega⟩, tail⟩
        · simp only [if_neg left, if_pos right, List.forall_mem_cons]
          exact ⟨⟨by omega, right, endBound⟩, tail⟩
        · simpa only [if_neg left, if_neg right] using tail

theorem paint_keeps_intervals_within (regions : List zkvm_interval) (lo hi limit : Int)
    (perm : zkvm_perm) (owner : zkvm_owner)
    (bounds : IntervalsWithin limit regions)
    (painted : lo = hi ∨ 0 ≤ lo ∧ lo < hi ∧ hi ≤ limit) :
    IntervalsWithin limit (zkvm_paint regions lo hi perm owner) := by
  by_cases empty : lo = hi
  · simpa [zkvm_paint, empty] using bounds
  · obtain ⟨nonnegative, increasing, endBound⟩ := painted.resolve_left empty
    intro region member
    simp only [zkvm_paint, beq_iff_eq, if_neg empty, insert_interval_membership] at member
    rcases member with same | previous
    · subst region
      exact ⟨nonnegative, increasing, endBound⟩
    · exact unpaint_keeps_intervals_within regions lo hi limit bounds region previous

theorem paint_all_keeps_intervals_within (regions : List zkvm_interval) (ranges : List zkvm_range)
    (limit : Int) (bounds : IntervalsWithin limit regions)
    (fit : ∀ r ∈ ranges, (r.base.toNat : Int) = AddressEnd r ∨ AddressEnd r ≤ limit) :
    IntervalsWithin limit (zkvm_paint_all regions ranges) := by
  induction ranges generalizing regions with
  | nil => simpa [zkvm_paint_all] using bounds
  | cons r rest ih =>
    have rangeFit := fit r List.mem_cons_self
    simp only [zkvm_paint_all, Sail.BitVec.toNatInt, range_endpoint_exact]
    apply ih
    · apply paint_keeps_intervals_within
      · exact bounds
      · simp only [AddressEnd] at rangeFit
        change (r.base.toNat : Int) = (r.base.toNat : Int) + r.size.toNat ∨
          0 ≤ (r.base.toNat : Int) ∧ (r.base.toNat : Int) < (r.base.toNat : Int) + r.size.toNat ∧
          (r.base.toNat : Int) + r.size.toNat ≤ limit
        have length : 0 ≤ (r.size.toNat : Int) := by omega
        have start : 0 ≤ (r.base.toNat : Int) := by omega
        omega
    · intro other member
      exact fit other (List.mem_cons_of_mem r member)

theorem covered_ram_fits_bounds (regions : List zkvm_interval) (lo hi limit : Int)
    (ordered : lo < hi) (bounds : IntervalsWithin limit regions)
    (covered : zkvm_ram_covers regions lo hi = true) :
    0 ≤ lo ∧ hi ≤ limit := by
  induction regions generalizing lo with
  | nil =>
    simp [zkvm_ram_covers, show ¬ hi ≤ lo by omega] at covered
  | cons head rest ih =>
    obtain ⟨headWithin, restWithin⟩ := List.forall_mem_cons.mp bounds
    simp [zkvm_ram_covers, show ¬ hi ≤ lo by omega] at covered
    by_cases skipped : head.hi ≤ lo
    · simp [skipped] at covered
      exact ih lo ordered restWithin covered
    · simp [skipped] at covered
      obtain ⟨start, _, tail⟩ := covered
      have loNonnegative : 0 ≤ lo := by omega
      by_cases reaches : hi ≤ head.hi
      · exact ⟨loNonnegative, by omega⟩
      · have tailBounds := ih head.hi (by omega) restWithin tail
        exact ⟨loNonnegative, tailBounds.2⟩

theorem paint_segments_keeps_intervals_within (regions : List zkvm_interval)
    (segments : List zkvm_phdr) (mapped : List zkvm_interval) (limit : Int)
    (bounds : IntervalsWithin limit regions)
    (nonnegative : ∀ r ∈ segments, 0 ≤ r.memsz)
    (accepted : zkvm_paint_segments regions segments = .Ok mapped) :
    IntervalsWithin limit mapped := by
  induction segments generalizing regions with
  | nil =>
    simp only [zkvm_paint_segments] at accepted
    cases accepted
    exact bounds
  | cons segment rest ih =>
    let stop := segment.vaddr + segment.memsz
    have length := nonnegative segment List.mem_cons_self
    have restNonnegative := fun h member => nonnegative h (List.mem_cons_of_mem segment member)
    cases covered : zkvm_ram_covers regions segment.vaddr stop
    · simp [zkvm_paint_segments, stop, covered, LeanRV64DExecutable.Functions.not] at accepted
    · have painted : segment.vaddr = stop ∨ 0 ≤ segment.vaddr ∧ segment.vaddr < stop ∧ stop ≤ limit := by
        by_cases empty : segment.vaddr = stop
        · exact Or.inl empty
        · have nonempty : segment.vaddr < stop := by dsimp [stop] at *; omega
          have fitted := covered_ram_fits_bounds regions segment.vaddr stop limit nonempty bounds covered
          exact Or.inr ⟨fitted.1, nonempty, fitted.2⟩
      have nextBounds := paint_keeps_intervals_within regions segment.vaddr stop limit
        (zkvm_seg_perm segment.flags) (.ZKVM_SEGMENT) bounds painted
      simp [zkvm_paint_segments, stop, covered, LeanRV64DExecutable.Functions.not] at accepted
      exact ih _ nextBounds restNonnegative accepted

/-- The interval map before painting the checked ELF segments. -/
def profileIntervals (p : MemoryProfile) : List zkvm_interval :=
  let ram := zkvm_paint_all [] p.memory
  let withoutNull := zkvm_unpaint ram (Sail.BitVec.toNatInt zkvm_null_page.base) (zkvm_range_end zkvm_null_page)
  let withStack :=
    if p.stack.size != (zeros : BitVec 64) then
      let guard := zkvm_stack_guard p
      zkvm_paint (zkvm_unpaint withoutNull (Sail.BitVec.toNatInt guard.base) (zkvm_range_end guard))
        (Sail.BitVec.toNatInt p.stack.base) (zkvm_range_end p.stack) .ZKVM_PERM_RW .ZKVM_STACK
    else withoutNull
  zkvm_paint withStack (Sail.BitVec.toNatInt p.input.base) (zkvm_range_end p.input) .ZKVM_PERM_R .ZKVM_INPUT

private theorem in_space_can_paint (r space : zkvm_range) (inside : InAddressSpace r space) :
    (r.base.toNat : Int) = AddressEnd r ∨
      0 ≤ (r.base.toNat : Int) ∧ (r.base.toNat : Int) < AddressEnd r ∧
      AddressEnd r ≤ AddressEnd space := by
  rcases inside with empty | ⟨_, endBound⟩
  · simp [AddressEnd, empty]
  · have length : 0 ≤ (r.size.toNat : Int) := by omega
    have start : 0 ≤ (r.base.toNat : Int) := by omega
    unfold AddressEnd at *
    omega

theorem bounded_profile_intervals (profile : MemoryProfile) (well : ProfileWellFormed profile) :
    IntervalsWithin (AddressEnd profile.address_space) (profileIntervals profile) := by
  obtain ⟨_, _, _, validMemory, validInput, validStack, _⟩ := well
  have ramFits : IntervalsWithin (AddressEnd profile.address_space) (zkvm_paint_all [] profile.memory) := by
    apply paint_all_keeps_intervals_within
    · simp [IntervalsWithin]
    · intro r member
      have precise := in_space_can_paint r profile.address_space (validMemory.1 r member).2
      exact precise.imp id (·.2.2)
  have nullGuard := unpaint_keeps_intervals_within _ (Sail.BitVec.toNatInt zkvm_null_page.base)
    (zkvm_range_end zkvm_null_page) _ ramFits
  unfold profileIntervals
  dsimp only
  apply paint_keeps_intervals_within
  · split
    · apply paint_keeps_intervals_within
      · exact unpaint_keeps_intervals_within _ _ _ _ nullGuard
      · simpa only [Sail.BitVec.toNatInt, range_endpoint_exact, AddressEnd] using
          in_space_can_paint profile.stack profile.address_space validStack
    · exact nullGuard
  · simpa only [Sail.BitVec.toNatInt, range_endpoint_exact, AddressEnd] using
      in_space_can_paint profile.input profile.address_space validInput

end ZkvmRef
