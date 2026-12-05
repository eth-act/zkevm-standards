import ZkvmRef.Machine

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

-- A frame concerns successful runs. In particular, proving the config check
-- read-only does not require reducing its recursive PMA predicate or asserting
-- that every PMA layout passes that predicate.
private def Ensures (P : MState → Prop) (m : SailM α) (Q : MState → Prop) : Prop :=
  ∀ s a t, P s → m.run s = .ok a t → Q t

private abbrev Keeps (P : MState → Prop) (m : SailM α) := Ensures P m P

private theorem ensures_bind {P R Q : MState → Prop} {first : SailM α} {next : α → SailM β}
    (pre : Ensures P first R) (post : ∀ a, Ensures R (next a) Q) :
    Ensures P (first >>= next) Q := by
  intro s b t hs h
  rw [EStateM.run_bind] at h
  cases hfirst : first.run s with
  | ok a mid => exact post a mid b t (pre s a mid hs hfirst) (by simpa only [hfirst] using h)
  | error e mid => simp only [hfirst] at h; cases h

private theorem keep_bind {P Q : MState → Prop} {first : SailM α} {next : α → SailM β}
    (pre : Keeps P first) (post : ∀ a, Ensures P (next a) Q) :
    Ensures P (first >>= next) Q :=
  ensures_bind pre post

private theorem keep_pure (P : MState → Prop) (a : α) : Keeps P (pure a : SailM α) := by
  intro s b t hs h
  cases h
  exact hs

private theorem keep_error (P : MState → Prop) (e : Sail.Error exception) : Keeps P (throw e : SailM α) := by
  intro s a t hs h
  contradiction

private theorem read_run (s : MState) (r : Register) :
    (Sail.readReg r).run s =
      match s.regs.get? r with
      | some value => .ok value s
      | none => .error .Unreachable s := by
  unfold Sail.readReg PreSail.readReg
  rw [EStateM.run_bind, show (get : SailM MState).run s = .ok s s from rfl]
  dsimp only
  cases s.regs.get? r <;> rfl

private theorem keep_read (P : MState → Prop) (r : Register) : Keeps P (Sail.readReg r) := by
  intro s a t hs h
  rw [read_run] at h
  split at h <;> cases h
  exact hs

private theorem keep_if {P Q : MState → Prop} {p : Prop} [Decidable p] {a b : SailM α}
    (yes : Ensures P a Q) (no : Ensures P b Q) : Ensures P (if p then a else b) Q := by
  split <;> assumption

private theorem keep_assert (P : MState → Prop) (p : Bool) (message : String) : Keeps P (assert p message) := by
  cases p
  · exact keep_error P _
  · exact keep_pure P ()

private def ResetAddress (entry : BitVec 64) (map : List PMA_Region) (s : MState) : Prop :=
  s.regs.get? Register.pc_reset_address = some entry ∧ s.regs.get? Register.pma_regions = some map

private def EntryMapped (entry : BitVec 64) (map : List PMA_Region) (s : MState) : Prop :=
  ResetAddress entry map s ∧ s.regs.get? Register.PC = some entry

private theorem keep_write_before {entry map} (r : Register) (v : RegisterType r)
    (address : r ≠ Register.pc_reset_address) (pma : r ≠ Register.pma_regions) :
    Keeps (ResetAddress entry map) (Sail.writeReg r v) := by
  intro s _ t hs h
  cases h
  simpa [ResetAddress, Std.ExtDHashMap.get?_insert, beq_iff_eq, address, pma] using hs

private theorem keep_write_after {entry map} (r : Register) (v : RegisterType r)
    (address : r ≠ Register.pc_reset_address) (pma : r ≠ Register.pma_regions) (pc : r ≠ Register.PC) :
    Keeps (EntryMapped entry map) (Sail.writeReg r v) := by
  intro s _ t hs h
  cases h
  simpa [EntryMapped, ResetAddress, Std.ExtDHashMap.get?_insert, beq_iff_eq, address, pma, pc] using hs

-- The results of these pure queries are immaterial to the state frame.
attribute [local irreducible] check_pma_regions matching_pma_region_bits_range

private theorem keep_pma_lookup (P : MState → Prop) (name : String) (typ : Option MemoryRegionType)
    (base size : BitVec 64) : Keeps P (within_configured_pma_memory name typ base size) := by
  unfold within_configured_pma_memory
  refine keep_bind (keep_read P _) (fun regions => ?_)
  split
  · exact keep_pure P false
  · split <;> apply keep_pure
  · exact keep_pure P true

private theorem keep_checked_bits (P : MState → Prop) (n : Int) (l : Nat) :
    Keeps P (to_bits_checked (l := l) n) := by
  unfold to_bits_checked
  exact keep_bind (keep_assert P _ _) (fun _ => keep_pure P _)

private theorem keep_check_mem_layout (P : MState → Prop) : Keeps P (check_mem_layout ()) := by
  unfold check_mem_layout
  repeat' first | with_reducible apply keep_pure | with_reducible apply keep_read |
    with_reducible apply keep_checked_bits | with_reducible apply keep_pma_lookup |
    with_reducible apply keep_bind | with_reducible apply keep_if | intro

private theorem keep_config_valid (P : MState → Prop) : Keeps P (config_is_valid ()) := by
  have mmu : check_mmu_config () = pure true := rfl
  have mmio : check_mmio_devices () = pure true := rfl
  simp only [config_is_valid, mmu, mmio, pure_bind]
  exact keep_bind (keep_check_mem_layout P) (fun _ => keep_pure P _)

private theorem keep_range_loop (P : MState → Prop) (range : IntRange) (step : range.step = 1)
    (body : (i : Int) → i ∈ range → α → SailM (ForInStep α))
    (keeps : ∀ i member a, Keeps P (body i member a))
    (a : α) (i : Int) (aligned : (i - range.start) % range.step = 0) :
    Keeps P (IntRange.forIn'.loop range body a i aligned) := by
  rw [IntRange.forIn'.loop]
  split
  · rename_i member
    refine keep_bind (keeps i member a) (fun result => ?_)
    cases result with
    | done => exact keep_pure P _
    | yield => exact keep_range_loop P range step body keeps _ _ _
  · exact keep_pure P _
termination_by (range.stop - i + 1).toNat
decreasing_by
  have inBounds : i ∈ range := by assumption
  simp [Membership.mem, step] at inBounds ⊢
  omega

private theorem keep_range (P : MState → Prop) (range : IntRange) (step : range.step = 1)
    (a : α) (body : Int → α → SailM (ForInStep α))
    (keeps : ∀ i v, Keeps P (body i v)) :
    Keeps P (forIn range a body) := by
  change Keeps P (IntRange.forIn' range a (fun i _ v => body i v))
  rw [IntRange.forIn']
  exact keep_range_loop P range step _ (fun i _ => keeps i) _ _ _

private theorem keep_reset_pmp (entry : BitVec 64) (map : List PMA_Region) :
    Keeps (EntryMapped entry map) (reset_pmp ()) := by
  unfold reset_pmp
  apply keep_bind
  · refine keep_range _ _ ?_ _ _ ?_
    · rfl
    · intro i u
      cases u
      repeat' first
        | with_reducible apply keep_pure
        | with_reducible apply keep_read
        | with_reducible apply keep_bind
        | with_reducible apply keep_write_after
        | decide
        | intro
  · exact fun _ => keep_pure _ _

private theorem reset_pc_bind {entry map} {next : SailM α}
    (post : Keeps (EntryMapped entry map) next) :
    Ensures (ResetAddress entry map) (do
      Sail.writeReg Register.PC (← Sail.readReg Register.pc_reset_address)
      next) (EntryMapped entry map) := by
  intro s a t hs h
  rw [EStateM.run_bind, read_run, hs.1] at h
  change next.run {s with regs := s.regs.insert Register.PC entry} = .ok a t at h
  exact post _ _ _ ⟨by simpa [ResetAddress, Std.ExtDHashMap.get?_insert, beq_iff_eq] using hs,
    Std.ExtDHashMap.get?_insert_self ..⟩ h

private theorem keep_mstatus_callback (P : MState → Prop) (v : BitVec 64) :
    Keeps P (long_csr_write_callback "mstatus" "mstatush" v) :=
  keep_pure P ()

private theorem keep_misa_callback (P : MState → Prop) (v : BitVec 64) :
    Keeps P (csr_name_write_callback "misa" v) :=
  keep_pure P ()

private theorem keep_mcause_callback (P : MState → Prop) (v : BitVec 64) :
    Keeps P (csr_name_write_callback "mcause" v) :=
  keep_pure P ()

local macro "reset_frame_step" : tactic => `(tactic|
  first
    | with_reducible apply keep_pure
    | with_reducible apply keep_read
    | with_reducible apply keep_mstatus_callback
    | with_reducible apply keep_misa_callback
    | with_reducible apply keep_mcause_callback
    | with_reducible apply keep_bind
    | with_reducible apply keep_if
    | with_reducible apply keep_write_before
    | with_reducible apply keep_write_after
    | decide
    | with_reducible intro)

private theorem keep_reset_tvecs (entry : BitVec 64) (map : List PMA_Region) :
    Keeps (ResetAddress entry map) (reset_tvecs ()) := by
  unfold reset_tvecs
  repeat' reset_frame_step

private theorem keep_reset_misa (entry : BitVec 64) (map : List PMA_Region) :
    Keeps (ResetAddress entry map) (reset_misa ()) := by
  have noFloat : (hartSupports .Ext_F && hartSupports .Ext_Zfinx) = false := by simp only [hartSupports]; rfl
  simp only [reset_misa, noFloat, Bool.false_eq_true, if_false]
  repeat' reset_frame_step

private theorem keep_reset_stateen (entry : BitVec 64) (map : List PMA_Region) :
    Keeps (EntryMapped entry map) (reset_stateen ()) := by
  unfold reset_stateen
  repeat' reset_frame_step

private theorem reset_sys_entry (entry : BitVec 64) (map : List PMA_Region) :
    Ensures (ResetAddress entry map) (reset_sys ()) (EntryMapped entry map) := by
  have noCfi : hartSupports .Ext_Zicfilp = false := by simp only [hartSupports]
  simp only [reset_sys, cancel_reservation, pure_bind, noCfi, Bool.false_eq_true, if_false]
  repeat' first
    | with_reducible apply reset_pc_bind
    | with_reducible apply keep_reset_tvecs
    | with_reducible apply keep_reset_misa
    | with_reducible apply keep_reset_stateen
    | with_reducible apply keep_reset_pmp
    | reset_frame_step

private theorem reset_entry (entry : BitVec 64) (map : List PMA_Region) :
    Ensures (ResetAddress entry map) (reset ()) (EntryMapped entry map) := by
  simp only [reset, reset_vmem, reset_TLB, reset_elp]
  refine keep_bind (keep_write_before _ _ (by decide) (by decide)) fun _ => ?_
  refine ensures_bind (reset_sys_entry entry map) fun _ => ?_
  repeat' reset_frame_step

private theorem init_model_entry (entry : BitVec 64) (map : List PMA_Region) :
    Ensures (ResetAddress entry map) (init_model "") (EntryMapped entry map) := by
  unfold init_model
  exact keep_bind (keep_config_valid _) fun _ =>
    keep_bind (keep_assert _ _ _) fun _ => reset_entry entry map

private theorem zkvm_reset_keeps_address (entry : BitVec 64) (map : List PMA_Region) :
    Keeps (ResetAddress entry map) (zkvm_reset ()) := by
  unfold zkvm_reset
  repeat' reset_frame_step

/-- The native reset reads the configured reset address into `PC` and preserves
    the PMA list. Neither the old PC nor a successful config-check result is
    assumed separately: the latter is part of the actual reset computation. -/
theorem native_reset_installs_entry (entry : BitVec 64) (regions : List PMA_Region)
    (s t : MState) (address : s.regs.get? Register.pc_reset_address = some entry)
    (mapped : s.regs.get? Register.pma_regions = some regions)
    (ran : (do zkvm_reset (); init_model "" : SailM Unit).run s = .ok () t) :
    t.regs.get? Register.PC = some entry ∧ t.regs.get? Register.pma_regions = some regions := by
  have frame := keep_bind (zkvm_reset_keeps_address entry regions) fun _ => init_model_entry entry regions
  have installed := frame s () t ⟨address, mapped⟩ ran
  exact ⟨installed.2, installed.1.2⟩

end ZkvmRef
