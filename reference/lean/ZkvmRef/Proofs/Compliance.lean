import ZkvmRef.Compliance

namespace ZkvmRef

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
