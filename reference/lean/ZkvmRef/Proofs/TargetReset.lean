import ZkvmRef.Run

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

private def putMisa (s : MState) (value : BitVec 64) : MState :=
  {s with regs := s.regs.insert Register.misa value}

private theorem readMisa (s : MState) (value : BitVec 64)
    (stored : s.regs.get? Register.misa = some value) :
    (Sail.readReg Register.misa).run s = .ok value s := by
  unfold Sail.readReg PreSail.readReg
  rw [EStateM.run_bind, show (get : SailM MState).run s = .ok s s from rfl]
  simp only [stored]
  rfl

private theorem readPutMisa (s : MState) (value : BitVec 64) :
    (Sail.readReg Register.misa).run (putMisa s value) = .ok value (putMisa s value) :=
  readMisa _ _ (by simp [putMisa, Std.ExtDHashMap.get?_insert_self])

private theorem writeMisa (s : MState) (value : BitVec 64) :
    (Sail.writeReg Register.misa value).run s = .ok () (putMisa s value) := rfl


private theorem observeMisa (s : MState) (word : BitVec 64)
    (bits : _get_Misa_I word = 1#1 ∧ _get_Misa_M word = 1#1 ∧ _get_Misa_C word = 0#1) :
    ∃ t word', (pure () : SailM Unit).run (putMisa s word) = .ok () t ∧
      t.regs.get? Register.misa = some word' ∧
      _get_Misa_I word' = 1#1 ∧ _get_Misa_M word' = 1#1 ∧ _get_Misa_C word' = 0#1 :=
  ⟨putMisa s word, word, rfl, by simp [putMisa, Std.ExtDHashMap.get?_insert_self], bits⟩
/-- The feature reset called by `init_model` installs base I and M, not C.
The argument is any prior value of the register needed by the reset routine. -/
theorem rv64im_reset_misa (s : MState) (old : BitVec 64)
    (stored : s.regs.get? Register.misa = some old) :
    ∃ t word, (reset_misa ()).run s = .ok () t ∧ t.regs.get? Register.misa = some word ∧
      _get_Misa_I word = 1#1 ∧ _get_Misa_M word = 1#1 ∧ _get_Misa_C word = 0#1 := by
  simp only [reset_misa, EStateM.run_bind, readMisa s old stored, writeMisa,
    hartSupports, LeanRV64DExecutable.Functions.base_E_enabled, bool_to_bit,
    Bool.false_and, Bool.false_eq_true, if_false,
    show (pure () : SailM Unit).run _ = .ok () _ from rfl]
  repeat (rw [readPutMisa]; dsimp only)
  have callback (t : MState) (word : BitVec 64) :
      (csr_name_write_callback "misa" word).run t = .ok () t := by rfl
  rw [callback]
  apply observeMisa
  have oneBit (a b : BitVec 1) (h : a.getLsbD 0 = b.getLsbD 0) : a = b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    have : i = 0 := by omega
    simpa [this] using h
  refine ⟨oneBit _ _ ?_, oneBit _ _ ?_, oneBit _ _ ?_⟩ <;>
    simp [_get_Misa_I, _get_Misa_M, _get_Misa_C, _get_Misa_E, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', bool_bit_forwards]

/-- These state-dependent feature queries reduce to the RV64 configuration
used by both the control-flow target check and the fetch path. With Zca off,
those paths require a four-byte instruction address (IALIGN=32). -/
theorem rv64_target_feature_checks (s : MState) (misaValue : BitVec 64)
    (stored : s.regs.get? Register.misa = some misaValue) :
    LeanRV64DExecutable.Functions.xlen = 64 ∧ (currentlyEnabled .Ext_Zca).run s = .ok false s ∧
      (currentlyEnabled .Ext_Zicclsm).run s = .ok true s := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [currentlyEnabled, currentlyEnabled]
    simp only [hartSupports, EStateM.run_bind, readMisa s misaValue stored, Bool.false_and]
    rfl
  · rw [currentlyEnabled]
    rw [hartSupports]
    rfl

end ZkvmRef
