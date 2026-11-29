import ZkvmRef.ProtectionSpec

open LeanRV64DExecutable.Functions

namespace ZkvmRef

theorem accumulator_bytes_in_order (reversed suffix : List (BitVec 8)) :
    zkvm_reverse_bytes reversed suffix = reversed.reverse ++ suffix := by
  induction reversed generalizing suffix with
  | nil => rfl
  | cons first rest ih =>
    simpa [zkvm_reverse_bytes, List.reverse_cons, List.append_assoc] using ih (first :: suffix)

theorem accelerator_output_length_exact (output : List (BitVec 8)) (n : Int) :
    zkvm_accel_output_length output n = true ↔ n = (output.length : Int) := by
  induction output generalizing n with
  | nil => simp [zkvm_accel_output_length]
  | cons b rest ih =>
    simp only [zkvm_accel_output_length, Bool.and_eq_true, decide_eq_true_eq, ih, List.length_cons]
    omega

theorem empty_accelerator_output_leaves_state (state : MState) (dest : BitVec 64) :
    (zkvm_accel_write dest []).run state = .ok true state := by
  rfl

end ZkvmRef
