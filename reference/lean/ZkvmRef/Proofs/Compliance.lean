import ZkvmRef.Compliance
import ZkvmRef.Proofs.Run

namespace ZkvmRef

theorem type1_accepted_implies_success_statement
    (z : ZkVM) (p : MemoryProfile) (sound : Type1Sound z p)
    (elf : ByteArray) (prog : z.Program) (out : List UInt8) (proof : z.Proof)
    (loaded : z.setup elf = some prog) (accepted : z.verify1 prog out proof = true) :
    ∃ input, Halts p elf input ⟨.success, out⟩ :=
  sound elf prog out proof loaded accepted

theorem failure_code_never_success (z : ZkVM) (code : UInt32) (outcome : Outcome)
    (nonzero : code ≠ 0) (matching : CodeMatches z code outcome) : outcome ≠ .success := by
  rintro rfl
  exact nonzero matching

theorem type2_accepted_implies_matching_code
    (z : ZkVM) (p : MemoryProfile) (sound : Type2Sound z p)
    (elf : ByteArray) (prog : z.Program) (out : List UInt8) (code : UInt32) (proof : z.Proof)
    (loaded : z.setup elf = some prog) (accepted : z.verify2 prog out code proof = true) :
    ∃ input obs, Halts p elf input obs ∧ obs.output = out ∧ (obs.outcome = .success ↔ code = 0)
      ∧ CodeMatches z code obs.outcome := by
  obtain ⟨input, obs, halts, output, matching⟩ := sound elf prog out code proof loaded accepted
  refine ⟨input, obs, halts, output, ?_, matching⟩
  constructor
  · intro success
    simpa [CodeMatches, success] using matching
  · rintro rfl
    cases h : obs.outcome <;> simp_all [CodeMatches]

/-- Observations from two terminating runs with the same bound input and
initial registers coincide, independently of the fuel of either witness. -/
theorem halts_from_unique (p : MemoryProfile) (elf input : ByteArray) (gprs : Gprs)
    (first second : Observation) (h₁ : HaltsFrom p elf input gprs first)
    (h₂ : HaltsFrom p elf input gprs second) : first = second := by
  obtain ⟨s, n, boot₁, run₁, term₁⟩ := h₁
  obtain ⟨t, m, boot₂, run₂, term₂⟩ := h₂
  have same : s = t := Except.ok.inj (boot₁.symm.trans boot₂)
  subst t
  rw [← run₁, ← run₂]
  have terminal₁ : Terminal (runFinal n s).1.outcome := by
    change Terminal (run n s).outcome
    rw [run₁]
    exact term₁
  have terminal₂ : Terminal (runFinal m s).1.outcome := by
    change Terminal (run m s).outcome
    rw [run₂]
    exact term₂
  exact congrArg Prod.fst (run_terminal_unique n m s terminal₁ terminal₂)

theorem guest_loads_iff_validate_ok (p : MemoryProfile) (elf : ByteArray) :
    GuestLoads p elf ↔ ∃ img, validate p elf = .ok img := by
  cases h : validate p elf <;> simp [GuestLoads, h, Except.isOk, Except.toBool]

/-- A preserved invariant with progress on running states rules out stuck at
every finite prefix of each admitted boot. -/
theorem never_stuck_excludes_model_error
    (p : MemoryProfile) (elf : ByteArray) (admitted : ByteArray → Gprs → Prop)
    (inv : MState → Prop)
    (initialInv : ∀ input gprs, admitted input gprs →
      ∃ s, boot p elf input gprs = .ok s ∧ inv s)
    (preserve : ∀ s t, inv s → step s = .ok t → inv t)
    (progress : ∀ s, inv s → haltOf s = none → ∃ t, step s = .ok t) :
    NeverStuck p elf admitted := by
  have reachable : ∀ n s t, inv s → stepN n s = some t → inv t := by
    intro n
    induction n with
    | zero =>
      intro s t hs ht
      have eq : s = t := Option.some.inj ht
      exact eq ▸ hs
    | succ n ih =>
      intro s t hs ht
      cases hstep : step s with
      | error msg => simp [stepN, hstep] at ht
      | ok next =>
        have hn : stepN n next = some t := by simpa [stepN, hstep] using ht
        exact ih next t (preserve s next hs hstep) hn
  intro input gprs hadmitted
  obtain ⟨s, hboot, hs⟩ := initialInv input gprs hadmitted
  exact ⟨s, hboot, fun n t ht alive => progress t (reachable n s t hs ht) alive⟩

end ZkvmRef
