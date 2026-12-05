import ZkvmRef.Run

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

private theorem stored_read {r : Register} (s : MState) (value : RegisterType r)
    (stored : s.regs.get? r = some value) : (Sail.readReg r).run s = .ok value s := by
  unfold Sail.readReg PreSail.readReg
  rw [EStateM.run_bind, show (get : SailM MState).run s = .ok s s from rfl]
  simp only [stored]
  rfl

/-- The exit observed by the native `_start` return hook classifies only the
low 32 bits of the return register, leaving all other machine state intact. -/
theorem native_exit_classifies_c_int (s : MState) (a0 : BitVec 64)
    (running : s.regs.get? Register.zkvm_halt = some none)
    (started : s.regs.get? Register.zkvm_started = some true)
    (returned : s.regs.get? Register.x10 = some a0) :
    let code := a0.truncate 32
    let outcome := if code = 0 then zkvm_outcome.ZKVM_Success () else .ZKVM_Failure code
    (zkvm_start ()).run s = .ok () {s with regs := s.regs.insert Register.zkvm_halt (some outcome)} := by
  intro code outcome
  have readReturn : (rX (.Regno 10)).run s = .ok a0 s := by
    change ((Sail.readReg Register.x10 >>= fun x => pure (regval_from_reg x)).run s) = _
    rw [EStateM.run_bind, stored_read s a0 returned]
    rfl
  have lowBits : Sail.BitVec.extractLsb a0 31 0 = code := by
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', code, BitVec.toNat_setWidth]
  have zero : (zeros : BitVec 32) = 0 := rfl
  have exit : zkvm_exit code = zkvm_halt_with outcome := by simp [zkvm_exit, outcome, zero]
  simp only [zkvm_start, EStateM.run_bind, stored_read (r := Register.zkvm_started) s true started,
    if_true, readReturn, lowBits, exit, zkvm_halt_with, stored_read (r := Register.zkvm_halt) s none running]
  rfl

/-- The generated halt action refuses to overwrite a terminal record and does
not change even the error state on an attempted second halt. -/
theorem native_first_halt_is_sticky (s : MState) (first later : zkvm_outcome)
    (halted : s.regs.get? Register.zkvm_halt = some (some first)) :
    ∃ diagnostic, (zkvm_halt_with later).run s = .error diagnostic s := by
  simp only [zkvm_halt_with, EStateM.run_bind, stored_read (r := Register.zkvm_halt) s (some first) halted]
  exact ⟨_, rfl⟩

end ZkvmRef
