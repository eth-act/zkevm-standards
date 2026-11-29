import ZkvmRef.Loader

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

end ZkvmRef
