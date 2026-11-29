import ZkvmRef.Run

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

theorem sail_run_lift {ε α : Type} (state : MState) (action : SailM α) :
    (liftM action : ExceptT ε SailM α).run.run state =
      match action.run state with
      | .ok a s => .ok (.ok a) s
      | .error error s => .error error s := by
  change (action >>= fun value => pure (Except.ok value)).run state = _
  rw [EStateM.run_bind]
  cases action.run state <;> rfl

theorem sail_run_lift_bind {ε α β : Type} (state : MState) (action : SailM α)
    (next : α → ExceptT ε SailM β) :
    ((liftM action >>= next).run).run state =
      match action.run state with
      | .ok a s => (next a).run.run s
      | .error error s => .error error s := by
  change ((liftM action : ExceptT ε SailM α).run >>= ExceptT.bindCont next).run state = _
  rw [EStateM.run_bind, sail_run_lift]
  cases action.run state <;> rfl

/-- The generated exit hook interprets only the low 32 bits of the ABI register. -/
theorem exit_hook_selects_c_int (a0 : BitVec 64) :
    zkvm_exit (a0.truncate 32) =
      zkvm_halt_with (if a0.truncate 32 = 0 then .ZKVM_Success () else .ZKVM_Failure (a0.truncate 32)) := by
  have zero : (zeros : BitVec 32) = 0 := rfl
  simp [zkvm_exit, zero]

theorem read_register_value {r : Register} (state : MState) (value : RegisterType r)
    (stored : state.regs.get? r = some value) :
    (Sail.readReg r).run state = .ok value state := by
  unfold Sail.readReg PreSail.readReg
  rw [EStateM.run_bind]
  rw [show (get : SailM MState).run state = .ok state state from rfl]
  simp only [stored]
  rfl

theorem exit_matches_c_int (state : MState) (a0 : BitVec 64)
    (running : state.regs.get? Register.zkvm_halt = some none) :
    let code := a0.truncate 32
    let halted := if code = 0 then zkvm_outcome.ZKVM_Success () else zkvm_outcome.ZKVM_Failure code
    runM (zkvm_exit code) state =
      .ok ((), {state with regs := state.regs.insert Register.zkvm_halt (some halted)}) := by
  intro code halted
  rw [exit_hook_selects_c_int]
  unfold zkvm_halt_with runM
  rw [EStateM.run_bind, read_register_value (r := Register.zkvm_halt) state none running]
  rfl


theorem private_exit_hook_halts (state : MState) (a0 : BitVec 64)
    (readArg : (rX (regno.Regno 10)).run state = .ok a0 state)
    (running : state.regs.get? Register.zkvm_halt = some none) :
    let code := a0.truncate 32
    let halted := if code = 0 then zkvm_outcome.ZKVM_Success () else zkvm_outcome.ZKVM_Failure code
    runM (zkvm_ref_exit ()) state =
      .ok ((), {state with regs := state.regs.insert Register.zkvm_halt (some halted)}) := by
  intro code halted
  unfold zkvm_ref_exit runM
  rw [EStateM.run_bind, readArg]
  exact exit_matches_c_int state a0 running

theorem step_after_halt_has_no_successor (state : MState) (halt : zkvm_outcome)
    (finished : state.regs.get? Register.zkvm_halt = some (some halt)) :
    ∃ reason, step state = .error reason := by
  unfold step runM zkvm_step
  rw [EStateM.run_bind, read_register_value (r := Register.zkvm_halt) state (some halt) finished]
  exact ⟨_, rfl⟩

private theorem runFinal_of_halt (fuel : Nat) (s : MState) (o : zkvm_outcome)
    (h : haltOf s = some o) :
    runFinal fuel s = (⟨.ofHalt o, output s⟩, s) := by
  cases fuel <;> simp only [runFinal, h]

private theorem runFinal_of_step (fuel : Nat) (s t : MState)
    (h : haltOf s = none) (hs : step s = .ok t) :
    runFinal (fuel + 1) s = runFinal fuel t := by
  simp only [runFinal, h, hs]

/-- A reached guest terminal result, including its final machine state and public
output, persists for any additional budget. A stuck computation and a fuel
bound are distinct from the guest terminal outcomes in this premise. -/
theorem run_terminal_stable (fuel extra : Nat) (s : MState)
    (terminal : Terminal (runFinal fuel s).1.outcome) :
    runFinal (fuel + extra) s = runFinal fuel s := by
  induction fuel generalizing s with
  | zero =>
    cases h : haltOf s with
    | none => simp [runFinal, h, Terminal] at terminal
    | some o => rw [runFinal_of_halt _ _ _ h, runFinal_of_halt _ _ _ h]
  | succ n ih =>
    cases h : haltOf s with
    | some o => rw [runFinal_of_halt _ _ _ h, runFinal_of_halt _ _ _ h]
    | none =>
      cases hs : step s with
      | error msg => simp [runFinal, h, hs, Terminal] at terminal
      | ok t =>
        rw [runFinal_of_step n s t h hs] at terminal ⊢
        have budget : n + 1 + extra = (n + extra) + 1 := by omega
        rw [budget, runFinal_of_step (n + extra) s t h hs]
        exact ih t terminal

/-- Two sufficient budgets for the same initialized machine produce a single
terminal result, including output. This imposes no termination premise on
unrelated inputs or initial register states. -/
theorem run_terminal_unique (fuel₁ fuel₂ : Nat) (s : MState)
    (h₁ : Terminal (runFinal fuel₁ s).1.outcome)
    (h₂ : Terminal (runFinal fuel₂ s).1.outcome) :
    runFinal fuel₁ s = runFinal fuel₂ s := by
  rcases Nat.le_total fuel₁ fuel₂ with h | h
  · have e : fuel₁ + (fuel₂ - fuel₁) = fuel₂ := by omega
    rw [← e, run_terminal_stable _ _ _ h₁]
  · have e : fuel₂ + (fuel₁ - fuel₂) = fuel₁ := by omega
    rw [← e, run_terminal_stable _ _ _ h₂]

theorem write_register_state (state : MState) (r : Register) (value : RegisterType r) :
    (Sail.writeReg r value).run state = .ok () {state with regs := state.regs.insert r value} := rfl

theorem read_register_state (state : MState) (r : Register) :
    (Sail.readReg r).run state =
      match state.regs.get? r with
      | some value => .ok value state
      | none => .error .Unreachable state := by
  unfold Sail.readReg PreSail.readReg
  rw [EStateM.run_bind]
  rw [show (get : SailM MState).run state = .ok state state from rfl]
  dsimp only
  cases stored : state.regs.get? r <;> rfl

end ZkvmRef
