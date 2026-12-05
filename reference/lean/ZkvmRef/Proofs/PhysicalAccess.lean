import ZkvmRef.Proofs.Run

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

private theorem rotated_range_compare {n : Nat} (x y : BitVec n) :
    zopz0zIzJ_u x y = true ↔ x.toNat ≤ y.toNat := by
  simp [zopz0zIzJ_u, Sail.BitVec.toNatInt]

/-- The pinned Sail matcher computes ordinary containment for nonwrapping ranges. -/
theorem pma_range_subset_iff (a n b size : BitVec 64)
    (accessBound : a.toNat + n.toNat < 2 ^ 64)
    (regionBound : b.toNat + size.toNat < 2 ^ 64) :
    range_subset a n b size = true ↔
       b.toNat ≤ a.toNat ∧ a.toNat + n.toNat ≤ b.toNat + size.toNat := by
  have aEnd : (a + n).toNat = a.toNat + n.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt accessBound]
  have bEnd : b + size - b = size := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [range_subset, bEnd, Bool.and_eq_true, rotated_range_compare]
  by_cases order : b.toNat ≤ a.toNat
  · have aBegin : (a - b).toNat = a.toNat - b.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr order)
    have orderedEnd : b ≤ a + n := by
      apply BitVec.le_def.mpr
      rw [aEnd]
      omega
    rw [aBegin, BitVec.toNat_sub_of_le orderedEnd, aEnd]
    omega
  · have aRotated : (a - b).toNat = 2 ^ 64 - b.toNat + a.toNat := by
      rw [BitVec.toNat_sub, Nat.mod_eq_of_lt]
      have bFits := b.isLt
      omega
    rw [aRotated]
    omega

/-- A single unmapped byte prevents a PMA match for the entire range. -/
theorem pma_has_no_matching_region_at_gap (regions : List PMA_Region) (base size : BitVec 64)
    (unmapped : Nat)
    (bounds : base.toNat + size.toNat < 2 ^ 64)
    (inside : base.toNat ≤ unmapped ∧ unmapped < base.toNat + size.toNat)
    (outside : ∀ r ∈ regions, r.base.toNat + r.size.toNat < 2 ^ 64 ∧
      (unmapped < r.base.toNat ∨ r.base.toNat + r.size.toNat ≤ unmapped)) :
    matching_pma_region_bits_range regions base size = none := by
  induction regions with
  | nil => rfl
  | cons region rest ih =>
    have head := outside region List.mem_cons_self
    have rejected : range_subset base size region.base region.size = false := by
      cases found : range_subset base size region.base region.size
      · rfl
      · have contains := (pma_range_subset_iff _ _ _ _ bounds head.1).mp found
        omega
    simp only [matching_pma_region_bits_range, rejected, Bool.false_eq_true, if_false]
    exact ih (fun r member => outside r (List.mem_cons_of_mem region member))

theorem pma_missing_region_faults (state : MState) (regions : List PMA_Region)
    (address : physaddr) (width : Nat) (access : MemoryAccessType mem_payload)
    (pbmt : page_based_mem_type) (reserved : Bool) (fault : ExceptionType)
    (stored : state.regs.get? Register.pma_regions = some regions)
    (absent : matching_pma_region regions address width = none)
    (kind : (accessFaultFromAccessType access).run state = .ok fault state) :
    (pmaCheck address width access pbmt reserved).run state = .ok (some fault) state := by
  simp [pmaCheck, SailME.run, PreSail.PreSailME.run, EStateM.run_bind, sail_run_lift,
    read_register_value (r := Register.pma_regions) state regions stored, absent, kind,
    SailME.throw, PreSail.PreSailME.throw, ExceptT.run_bind]
  rfl

private theorem pma_width_exact (width : Nat) (bounded : width < 2 ^ 64) :
    (to_bits width : BitVec 64).toNat = width := by
  simp [to_bits, Sail.get_slice_int, BitVec.extractLsb']
  omega

/-- The actual physical access check denies scalar reads, writes and fetches
when any requested byte is unmapped after the PMP check. -/
theorem physical_access_gap_faults (state checked : MState) (regions : List PMA_Region)
    (address : physaddr) (width gap : Nat) (access : MemoryAccessType mem_payload)
    (privilege : Privilege) (priorFault : Option ExceptionType)
    (scalar : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ())
    (pmp : (pmpCheck address width access privilege).run state = .ok priorFault checked)
    (stored : checked.regs.get? Register.pma_regions = some regions)
    (inside : (bits_of_physaddr address).toNat ≤ gap ∧
      gap < (bits_of_physaddr address).toNat + width)
    (bounded : (bits_of_physaddr address).toNat + width < 2 ^ 64)
    (outside : ∀ r ∈ regions, r.base.toNat + r.size.toNat < 2 ^ 64 ∧
      (gap < r.base.toNat ∨ r.base.toNat + r.size.toNat ≤ gap)) :
    ∃ fault, (phys_access_check access .PBMT_PMA privilege address width false).run state =
      .ok (some fault) checked := by
  unfold phys_access_check
  rw [EStateM.run_bind, pmp]
  cases priorFault with
  | some reason => exact ⟨reason, rfl⟩
  | none =>
    have base : (zero_extend (bits_of_physaddr address) : BitVec 64).toNat =
        (bits_of_physaddr address).toNat := by
      simp [zero_extend, Sail.BitVec.zeroExtend, BitVec.zeroExtend]
    have size := pma_width_exact width (by omega)
    have missing : matching_pma_region regions address width = none := by
      unfold matching_pma_region
      apply pma_has_no_matching_region_at_gap _ _ _ gap
      · rwa [base, size]
      · rwa [base, size]
      · exact outside
    obtain rfl | rfl | rfl := scalar
    · exact ⟨_, pma_missing_region_faults checked regions address width _ _ _ _ stored missing rfl⟩
    · exact ⟨_, pma_missing_region_faults checked regions address width _ _ _ _ stored missing rfl⟩
    · exact ⟨_, pma_missing_region_faults checked regions address width _ _ _ _ stored missing rfl⟩

end ZkvmRef
