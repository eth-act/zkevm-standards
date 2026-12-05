import ZkvmRef.Run

open LeanRV64DExecutable.Functions

namespace ZkvmRef

/-- Exhausting the Lean step budget is not guest termination. -/
theorem not_terminal_out_of_fuel : ¬ Terminal .leanOutOfFuel := id

/-- A model error is not guest termination, whatever diagnostic it carries. -/
theorem not_terminal_stuck (msg : String) : ¬ Terminal (.stuck msg) := id

private theorem runFinal_of_halt (fuel : Nat) (s : MState) (o : zkvm_outcome)
    (h : haltOf s = some o) :
    runFinal fuel s = (⟨.ofHalt o, output s⟩, s) := by
  cases fuel <;> simp only [runFinal, h]

private theorem runFinal_of_step (fuel : Nat) (s t : MState)
    (h : haltOf s = none) (hs : step s = .ok t) :
    runFinal (fuel + 1) s = runFinal fuel t := by
  simp only [runFinal, h, hs]

/-- A reached guest terminal result, including its final machine state and public
output, persists for any additional budget. -/
theorem run_terminal_stable (fuel extra : Nat) (s : MState)
    (terminal : Terminal (runFinal fuel s).1.outcome) :
    runFinal (fuel + extra) s = runFinal fuel s := by
  induction fuel generalizing s with
  | zero =>
    cases h : haltOf s with
    | none => exact (not_terminal_out_of_fuel (by simpa only [runFinal, h] using terminal)).elim
    | some o => rw [runFinal_of_halt _ _ _ h, runFinal_of_halt _ _ _ h]
  | succ n ih =>
    cases h : haltOf s with
    | some o => rw [runFinal_of_halt _ _ _ h, runFinal_of_halt _ _ _ h]
    | none =>
      cases hs : step s with
      | error msg => exact (not_terminal_stuck msg (by simpa only [runFinal, h, hs] using terminal)).elim
      | ok t =>
        rw [runFinal_of_step n s t h hs] at terminal ⊢
        have budget : n + 1 + extra = (n + extra) + 1 := by omega
        rw [budget, runFinal_of_step (n + extra) s t h hs]
        exact ih t terminal

/-- Any two budgets that reach guest termination from the same state produce
exactly the same terminal state and observation. -/
theorem run_terminal_unique (fuel₁ fuel₂ : Nat) (s : MState)
    (h₁ : Terminal (runFinal fuel₁ s).1.outcome)
    (h₂ : Terminal (runFinal fuel₂ s).1.outcome) :
    runFinal fuel₁ s = runFinal fuel₂ s := by
  rcases Nat.le_total fuel₁ fuel₂ with h | h
  · have e : fuel₁ + (fuel₂ - fuel₁) = fuel₂ := by omega
    rw [← e, run_terminal_stable _ _ _ h₁]
  · have e : fuel₂ + (fuel₁ - fuel₂) = fuel₁ := by omega
    rw [← e, run_terminal_stable _ _ _ h₂]

end ZkvmRef
