import ZkvmRef.Proofs.IO

open Sail LeanRV64DExecutable.Functions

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

private theorem snapshot_register_restored (state : MState) (old interim : List (BitVec 8))
    (saved : state.regs.get? Register.zkvm_accel_input_rev = some old) :
    (state.regs.insert Register.zkvm_accel_input_rev interim).insert Register.zkvm_accel_input_rev old
      = state.regs := by
  apply Std.ExtDHashMap.ext_get?
  intro key
  by_cases same : key = Register.zkvm_accel_input_rev
  · subst key
    rw [Std.ExtDHashMap.get?_insert_self, saved]
  · simp [Std.ExtDHashMap.get?_insert, beq_iff_eq, Ne.symm same]

/-- Once the checked snapshot has been collected without other state changes,
the actual Sail call restores it and skips every destination store on EFAIL. -/
theorem accelerator_invalid_encoding_skips_stores (state : MState)
    (slot count : Int) (slices : List zkvm_accel_slice) (prefixBytes snapshot old : List (BitVec 8))
    (suffix : Option (BitVec 8)) (dest : BitVec 64)
    (pointer : dest ≠ 0)
    (writable : (zkvm_writable dest count).run state = .ok true state)
    (saved : state.regs.get? Register.zkvm_accel_input_rev = some old)
    (collection : (zkvm_accel_collect slices).run
        {state with regs := state.regs.insert Register.zkvm_accel_input_rev prefixBytes} =
      .ok true {state with regs := state.regs.insert Register.zkvm_accel_input_rev snapshot})
    (rejected : zkvmAccelKernel (to_bits_truncate slot)
      (zkvm_reverse_bytes snapshot (match suffix with | none => [] | some byte => [byte])) = [1#8]) :
    (zkvm_accel_in slot slices prefixBytes suffix dest count).run state = (zkvm_accel_return false).run state := by
  have zero : (zeros : BitVec 64) = 0 := rfl
  have nonNull : (dest == (zeros : BitVec 64)) = false := by
    cases result : dest == (zeros : BitVec 64)
    · rfl
    · exact False.elim (pointer (beq_iff_eq.mp result |>.trans zero))
  let snapshotState := {state with regs := state.regs.insert Register.zkvm_accel_input_rev snapshot}
  have captured : snapshotState.regs.get? Register.zkvm_accel_input_rev = some snapshot :=
    Std.ExtDHashMap.get?_insert_self
  have observed := read_register_value (r := Register.zkvm_accel_input_rev) snapshotState snapshot captured
  dsimp [snapshotState] at observed
  have equalRegs := snapshot_register_restored state old snapshot saved
  simp [zkvm_accel_in, EStateM.run_bind, writable, nonNull, LeanRV64DExecutable.Functions.not,
    read_register_value (r := Register.zkvm_accel_input_rev) state old saved,
    write_register_state, collection, observed, equalRegs]
  cases suffix <;> simp only at rejected ⊢
  all_goals rw [rejected]
  all_goals rfl

/-- The generated EFAIL return updates x10 and the return PC, preserving memory. -/
theorem accelerator_failed_return_updates_abi_only (state : MState) (target : BitVec 64)
    (returnArg : (rX (.Regno 1)).run {state with regs := state.regs.insert Register.x10 (ones : BitVec 64)}
      = .ok target {state with regs := state.regs.insert Register.x10 (ones : BitVec 64)}) :
    (zkvm_accel_return false).run state =
      .ok () {state with regs := ((state.regs.insert Register.x10 (ones : BitVec 64)).insert
        Register.nextPC target).insert Register.PC target} := by
  have writeStatus : (wX (.Regno 10) (ones : BitVec 64)).run state =
      .ok () {state with regs := state.regs.insert Register.x10 (ones : BitVec 64)} := rfl
  unfold zkvm_accel_return
  simp only [Bool.false_eq_true, if_false, EStateM.run_bind, writeStatus]
  exact host_return_updates_pc_only _ target returnArg

/-- The shared Lean and C kernel protocol distinguishes an error from a
successful empty result. -/
theorem accelerator_bridge_has_canonical_status (slot : BitVec 8) (input : List (BitVec 8)) :
    (∃ output, zkvmAccelKernel slot input = 0#8 :: output) ∨ zkvmAccelKernel slot input = [1#8] := by
  unfold zkvmAccelKernel ZkvmAccelerators.applySlot
  dsimp only
  split
  · rename_i output accepted
    exact Or.inl ⟨output.data.toList.map (fun byte => BitVec.ofNat 8 byte.toNat), by
      simp⟩
  · exact Or.inr rfl

end ZkvmRef
