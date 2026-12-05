import ZkvmRef.Compliance

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

private theorem lift_run {ε α : Type} (state : MState) (action : SailM α) :
    (liftM action : ExceptT ε SailM α).run.run state =
      match action.run state with
      | .ok value next => .ok (.ok value) next
      | .error error next => .error error next := by
  change (action >>= fun value => pure (Except.ok value)).run state = _
  rw [EStateM.run_bind]
  cases action.run state <;> rfl

private theorem lift_bind_run {ε α β : Type} (state : MState) (action : SailM α)
    (next : α → ExceptT ε SailM β) :
    ((liftM action >>= next).run).run state =
      match action.run state with
      | .ok value s => (next value).run.run s
      | .error error s => .error error s := by
  change ((liftM action : ExceptT ε SailM α).run >>= ExceptT.bindCont next).run state = _
  rw [EStateM.run_bind, lift_run]
  cases action.run state <;> rfl

private theorem empty_range {m : Type → Type} [Monad m] {α : Type}
    (range : IntRange) (empty : range.start ∉ range) (initial : α)
    (step : Int → α → m (ForInStep α)) :
    forIn range initial step = pure initial := by
  change IntRange.forIn' range initial (fun i _ acc => step i acc) = _
  rw [IntRange.forIn', IntRange.forIn'.loop]
  simp only [dif_neg empty]

private theorem empty_range_up {m : Type → Type} [Monad m] {α : Type} (start stop : Int)
    (empty : stop < start) (initial : α) (step : Int → α → m (ForInStep α)) :
    forIn ({start := start, stop := stop} : IntRange) initial step = pure initial := by
  apply empty_range
  simp [Membership.mem]
  omega

private theorem read_reg_run {r : Register} (s : MState) (value : RegisterType r)
    (stored : s.regs.get? r = some value) :
    (Sail.readReg r).run s = .ok value s := by
  unfold Sail.readReg PreSail.readReg
  rw [EStateM.run_bind]
  rw [show (get : SailM MState).run s = .ok s s from rfl]
  simp only [stored]
  rfl

/-- The C return convention updates only the two PC registers. -/
theorem memory_return_updates_pc_only (s : MState) (ra : BitVec 64)
    (returnArg : (rX (.Regno 1)).run s = .ok ra s) :
    (zkvm_ret ()).run s =
      .ok () {s with regs := (s.regs.insert Register.nextPC ra).insert Register.PC ra} := by
  let next := {s with regs := s.regs.insert Register.nextPC ra}
  let final := {next with regs := next.regs.insert Register.PC ra}
  have setNext : (set_next_pc ra).run s = .ok () next := rfl
  have nextValue : next.regs.get? Register.nextPC = some ra :=
    Std.ExtDHashMap.get?_insert_self
  have pcValue : final.regs.get? Register.PC = some ra :=
    Std.ExtDHashMap.get?_insert_self
  have setPC : (Sail.writeReg Register.PC ra).run next = .ok () final := rfl
  unfold zkvm_ret tick_pc
  simp only [EStateM.run_bind, returnArg, setNext,
    read_reg_run (r := Register.nextPC) next ra nextValue, setPC,
    read_reg_run (r := Register.PC) final ra pcValue]
  rfl

/-- The generated copy makes no reads or writes for `n = 0`, and leaves `a0` alone. -/
theorem memcpy_empty_only_returns (s : MState) (dest src : BitVec 64)
    (a0 : (rX (.Regno 10)).run s = .ok dest s)
    (a1 : (rX (.Regno 11)).run s = .ok src s)
    (a2 : (rX (.Regno 12)).run s = .ok 0#64 s) :
    (zkvm_memcpy ()).run s = (zkvm_ret ()).run s := by
  have zero : Sail.BitVec.toNatInt (0#64) = 0 := rfl
  simp (disch := omega) [zkvm_memcpy, SailME.run, PreSail.PreSailME.run, EStateM.run_bind,
    lift_bind_run, a0, a1, a2, zero, empty_range_up]
  rw [lift_run]
  cases (zkvm_ret ()).run s <;> rfl

private theorem readable_empty (s : MState) (src : BitVec 64) :
    (zkvm_readable src 0).run s = .ok true s := by
  simp (disch := omega) only [zkvm_readable, empty_range_up]
  rfl

/-- The generated move precheck and copy loop are empty for `n = 0`. -/
theorem memmove_empty_only_returns (s : MState) (dest src : BitVec 64)
    (a0 : (rX (.Regno 10)).run s = .ok dest s)
    (a1 : (rX (.Regno 11)).run s = .ok src s)
    (a2 : (rX (.Regno 12)).run s = .ok 0#64 s) :
    (zkvm_memmove ()).run s = (zkvm_ret ()).run s := by
  have zero : Sail.BitVec.toNatInt (0#64) = 0 := rfl
  have forward : 0 ≤ Sail.BitVec.toNatInt (dest - src) := Int.natCast_nonneg _
  simp (disch := omega) [zkvm_memmove, SailME.run, PreSail.PreSailME.run, EStateM.run_bind,
    lift_bind_run, a0, a1, a2, zero, forward, readable_empty,
    LeanRV64DExecutable.Functions.not, empty_range_up]
  all_goals rw [lift_run]
  all_goals cases (zkvm_ret ()).run s <;> rfl

/-- The generated fill is empty for `n = 0`, and leaves `a0` alone. -/
theorem memset_empty_only_returns (s : MState) (dest value : BitVec 64)
    (a0 : (rX (.Regno 10)).run s = .ok dest s)
    (a1 : (rX (.Regno 11)).run s = .ok value s)
    (a2 : (rX (.Regno 12)).run s = .ok 0#64 s) :
    (zkvm_memset ()).run s = (zkvm_ret ()).run s := by
  have zero : Sail.BitVec.toNatInt (0#64) = 0 := rfl
  simp (disch := omega) [zkvm_memset, SailME.run, PreSail.PreSailME.run, EStateM.run_bind,
    lift_bind_run, a0, a1, a2, zero, empty_range_up]
  rw [lift_run]
  cases (zkvm_ret ()).run s <;> rfl

/-- Zero-byte comparison returns C `int` zero without making any memory access. -/
theorem memcmp_empty_sets_zero_return (s : MState) (lhs rhs : BitVec 64)
    (a0 : (rX (.Regno 10)).run s = .ok lhs s)
    (a1 : (rX (.Regno 11)).run s = .ok rhs s)
    (a2 : (rX (.Regno 12)).run s = .ok 0#64 s) :
    (zkvm_memcmp ()).run s =
      (zkvm_ret ()).run {s with regs := s.regs.insert Register.x10 0#64} := by
  have zero : Sail.BitVec.toNatInt (0#64) = 0 := rfl
  have written : (wX (.Regno 10) (zeros : BitVec 64)).run s =
      .ok () {s with regs := s.regs.insert Register.x10 0#64} := rfl
  simp (disch := omega) [zkvm_memcmp, SailME.run, PreSail.PreSailME.run, EStateM.run_bind,
    lift_bind_run, a0, a1, a2, zero, empty_range_up, written]
  rw [lift_run]
  cases (zkvm_ret ()).run {s with regs := s.regs.insert Register.x10 0#64} <;> rfl

/-- In a forward move no earlier destination store can cover a later source read. -/
theorem memmove_forward_source_fresh (dest src n earlier next : Nat)
    (direction : dest ≤ src ∨ src + n ≤ dest) (before : earlier < next) (inside : next < n) :
    dest + earlier ≠ src + next := by
  omega

/-- In a backward move the earlier iterations have larger offsets, and cannot cover the next read. -/
theorem memmove_backward_source_fresh (dest src earlier next : Nat)
    (direction : src < dest) (before : next < earlier) :
    dest + earlier ≠ src + next := by
  omega

private theorem run_byte_loop {ε α : Type} (range : IntRange)
    (body : Int → α → ExceptT ε SailM (ForInStep α)) (invariant : Int → α → MState → Prop)
    (step : ∀ i value s, i ∈ range → invariant i value s →
      ∃ value' s', (body i value).run.run s = .ok (.ok (.yield value')) s' ∧
        invariant (i + range.step) value' s')
    (count : Nat) (i : Int) (value : α) (s : MState)
    (aligned : (i - range.start) % range.step = 0)
    (visits : ∀ j : Nat, j < count → (i + (j : Int) * range.step) ∈ range)
    (outside : (i + (count : Int) * range.step) ∉ range)
    (start : invariant i value s) :
    ∃ value' s',
      (IntRange.forIn'.loop range (fun offset _ acc => body offset acc) value i aligned).run.run s =
        .ok (.ok value') s' ∧
      invariant (i + (count : Int) * range.step) value' s' := by
  induction count generalizing i value s with
  | zero =>
    have done : i ∉ range := by simpa using outside
    refine ⟨value, s, ?_, by simpa using start⟩
    rw [IntRange.forIn'.loop]
    simp only [dif_neg done]
    rfl
  | succ count ih =>
    have member : i ∈ range := by simpa using visits 0 (Nat.zero_lt_succ _)
    obtain ⟨value', s', runStep, invStep⟩ := step i value s member start
    have advance (j : Nat) :
        i + range.step + (j : Int) * range.step = i + ((j + 1 : Nat) : Int) * range.step := by
      simp [Int.add_mul, Int.add_assoc, Int.add_comm]
    have nextVisits (j : Nat) (bound : j < count) :=
      (advance j).symm ▸ visits (j + 1) (by omega)
    have nextOutside := (advance count).symm ▸ outside
    rw [IntRange.forIn'.loop]
    simp only [dif_pos member, ExceptT.run_bind, EStateM.run_bind, runStep]
    obtain ⟨result, final, runRest, invRest⟩ :=
      ih (i + range.step) value' s' (by simp [Int.add_comm i, Int.add_sub_assoc, aligned])
        nextVisits nextOutside invStep
    exact ⟨result, final, runRest, advance count ▸ invRest⟩

private theorem run_bytes_up {ε α : Type} (n : Nat)
    (body : Int → α → ExceptT ε SailM (ForInStep α)) (invariant : Int → α → MState → Prop)
    (step : ∀ i value s, 0 ≤ i → i < (n : Int) → invariant i value s →
      ∃ value' s', (body i value).run.run s = .ok (.ok (.yield value')) s' ∧ invariant (i + 1) value' s')
    (value : α) (s : MState) (start : invariant 0 value s) :
    ∃ value' s',
      (forIn ({stop := (n : Int) - 1} : IntRange) value body).run.run s = .ok (.ok value') s' ∧
      invariant n value' s' := by
  let range : IntRange := {stop := (n : Int) - 1}
  have member (i : Int) : i ∈ range ↔ 0 ≤ i ∧ i < (n : Int) := by
    simp [range, Membership.mem]
    omega
  have transition i value s (inside : i ∈ range) (valid : invariant i value s) :=
    step i value s ((member i).mp inside).1 ((member i).mp inside).2 valid
  change ∃ value' s', (IntRange.forIn' range value (fun i _ acc => body i acc)).run.run s =
    .ok (.ok value') s' ∧ invariant n value' s'
  rw [IntRange.forIn']
  obtain ⟨value', s', run, last⟩ :=
    run_byte_loop range body invariant transition n 0 value s
      (by simp [range]) (by intro j lt; simp [range, member, lt])
      (by simp [range, member]) start
  exact ⟨value', s', run, by simpa [range] using last⟩

private theorem run_bytes_down {ε α : Type} (n : Nat)
    (body : Int → α → ExceptT ε SailM (ForInStep α)) (invariant : Int → α → MState → Prop)
    (step : ∀ i value s, 0 ≤ i → i < (n : Int) → invariant i value s →
      ∃ value' s', (body i value).run.run s = .ok (.ok (.yield value')) s' ∧ invariant (i - 1) value' s')
    (value : α) (s : MState) (start : invariant ((n : Int) - 1) value s) :
    ∃ value' s',
      (forIn ({start := (n : Int) - 1, stop := 0, step := -1} : IntRange) value body).run.run s =
        .ok (.ok value') s' ∧ invariant (-1) value' s' := by
  let range : IntRange := {start := (n : Int) - 1, stop := 0, step := -1}
  have member (i : Int) : i ∈ range ↔ 0 ≤ i ∧ i < (n : Int) := by
    simp [range, Membership.mem]
    omega
  have transition i value s (inside : i ∈ range) (valid : invariant i value s) :
      ∃ value' s', (body i value).run.run s = .ok (.ok (.yield value')) s' ∧
        invariant (i + range.step) value' s' :=
    step i value s ((member i).mp inside).1 ((member i).mp inside).2 valid
  change ∃ value' s', (IntRange.forIn' range value (fun i _ acc => body i acc)).run.run s =
    .ok (.ok value') s' ∧ invariant (-1) value' s'
  rw [IntRange.forIn']
  have endpoint : (n : Int) - 1 + (n : Int) * range.step = -1 := by simp [range]; omega
  obtain ⟨value', s', run, last⟩ :=
    run_byte_loop range body invariant transition n ((n : Int) - 1) value s
      (by simp [range]) (by intro j lt; simp [member, range]; omega)
      (by simp [endpoint, member]) start
  exact ⟨value', s', run, endpoint ▸ last⟩

private theorem byte_address (base : BitVec 64) (i : Int) (nonnegative : 0 ≤ i)
    (bounded : base.toNat + i.toNat < 2 ^ 64) :
    (Sail.BitVec.addInt base i).toNat = base.toNat + i.toNat := by
  have small : i < ↑(2 ^ 64 : Nat) := by omega
  simp only [Sail.BitVec.addInt, BitVec.toNat_add, BitVec.toNat_ofInt,
    Int.emod_eq_of_lt nonnegative small, Nat.mod_eq_of_lt bounded]

/-- Byte-level primitive premise: with the same machine configuration, this address
supports a checked store that replaces exactly its byte. -/
def HostWritableByte (s : MState) (address : BitVec 64) : Prop :=
  ∀ mem byte, (zkvm_store_byte address byte).run {s with mem} =
    .ok true {s with mem := mem.insert address.toNat byte}

/-- Byte-level primitive premise: with the same machine configuration, an initialized
byte at this address can be read unchanged by the checked load. -/
def HostReadableByte (s : MState) (address : BitVec 64) : Prop :=
  ∀ (mem : Std.ExtHashMap Nat (BitVec 8)) byte, mem.get? address.toNat = some byte →
    (zkvm_load_byte address).run {s with mem} = .ok (some byte) {s with mem}

/-- The updated slice of the destination contains the given image;
all other bytes and all nonmemory state are unchanged. -/
def MemorySlice (s current : MState) (dest lo hi : Nat) (image : Nat → BitVec 8) : Prop :=
  ∃ mem, current = {s with mem} ∧ ∀ a,
    mem.get? a = if dest + lo ≤ a ∧ a < dest + hi then some (image (a - dest)) else s.mem.get? a

/-- The updated slice begins at the destination pointer. -/
abbrev MemoryPrefix (s current : MState) (dest count : Nat) (image : Nat → BitVec 8) : Prop :=
  MemorySlice s current dest 0 count image

private theorem memory_prefix_empty (s : MState) (dest : Nat) (image : Nat → BitVec 8) :
    MemoryPrefix s s dest 0 image :=
  ⟨s.mem, rfl, fun a => (if_neg (by omega)).symm⟩

private theorem memory_prefix_insert {s : MState} {mem : Std.ExtHashMap Nat (BitVec 8)}
    {dest i : Nat} {image : Nat → BitVec 8}
    (written : MemoryPrefix s {s with mem} dest i image) :
    MemoryPrefix s {s with mem := mem.insert (dest + i) (image i)} dest (i + 1) image := by
  obtain ⟨old, same, bytes⟩ := written
  have eq : mem = old := congrArg (·.mem) same
  subst old
  refine ⟨_, rfl, fun a => ?_⟩
  change (mem.insert (dest + i) (image i))[a]? = _
  rw [Std.ExtHashMap.getElem?_insert]
  by_cases hit : dest + i = a
  · subst a
    simp (disch := omega)
  · have noHit : (dest + i == a) = false := beq_eq_false_iff_ne.mpr hit
    rw [if_neg (by simp [noHit])]
    have sameRange : (dest ≤ a ∧ a < dest + (i + 1)) ↔ (dest ≤ a ∧ a < dest + i) := by omega
    simpa only [Nat.add_zero, sameRange] using bytes a

private theorem memory_suffix_insert {s : MState} {mem : Std.ExtHashMap Nat (BitVec 8)}
    {dest i n : Nat} {image : Nat → BitVec 8} (inside : i < n)
    (written : MemorySlice s {s with mem} dest (i + 1) n image) :
    MemorySlice s {s with mem := mem.insert (dest + i) (image i)} dest i n image := by
  obtain ⟨old, same, bytes⟩ := written
  have eq : mem = old := congrArg (·.mem) same
  subst old
  refine ⟨_, rfl, fun a => ?_⟩
  change (mem.insert (dest + i) (image i))[a]? = _
  rw [Std.ExtHashMap.getElem?_insert]
  by_cases hit : dest + i = a
  · subst a
    simp (disch := omega) [inside]
  · have noHit : (dest + i == a) = false := beq_eq_false_iff_ne.mpr hit
    rw [if_neg (by simp [noHit])]
    have sameRange : (dest + i ≤ a ∧ a < dest + n) ↔ (dest + (i + 1) ≤ a ∧ a < dest + n) := by omega
    simpa only [sameRange] using bytes a

/-- On a nonwrapping, writable range the actual host fill returns through `ra`,
with only the requested bytes and the two PC registers changed. -/
theorem memset_exact (s : MState) (dest value : BitVec 64) (n : Nat) (ra : BitVec 64)
    (a0 : (rX (.Regno 10)).run s = .ok dest s)
    (a1 : (rX (.Regno 11)).run s = .ok value s)
    (a2 : (rX (.Regno 12)).run s = .ok (BitVec.ofNat 64 n) s)
    (returnArg : s.regs.get? Register.x1 = some ra)
    (size : n < 2 ^ 64) (bounded : dest.toNat + n ≤ 2 ^ 64)
    (writable : ∀ i : Nat, i < n → HostWritableByte s (Sail.BitVec.addInt dest i)) :
    ∃ updated,
      (zkvm_memset ()).run s =
        .ok () {updated with regs := (updated.regs.insert Register.nextPC ra).insert Register.PC ra} ∧
      MemoryPrefix s updated dest.toNat n (fun _ => value.truncate 8) := by
  let byte := value.truncate 8
  let body (i : Int) (_ : Unit) : SailME Unit (ForInStep Unit) := do
    let ok ← liftM (zkvm_store_byte (Sail.BitVec.addInt dest i) byte)
    if LeanRV64DExecutable.Functions.not ok then
      let fault ← liftM (zkvm_host_fault ())
      let aborted ← SailME.throw fault
      pure (.yield aborted)
    else pure (.yield ())
  let inv (i : Int) (_ : Unit) (current : MState) :=
    MemoryPrefix s current dest.toNat i.toNat (fun _ => byte)
  have step (i : Int) (acc : Unit) (current : MState)
      (nonnegative : 0 ≤ i) (inside : i < (n : Int)) (valid : inv i acc current) :
      ∃ acc' next, (ExceptT.run (body i acc)).run current = .ok (.ok (.yield acc')) next ∧
        inv (i + 1) acc' next := by
    obtain ⟨mem, rfl, bytes⟩ := valid
    have index : (i.toNat : Int) = i := Int.toNat_of_nonneg nonnegative
    have access := writable i.toNat (by omega) mem byte
    rw [index, byte_address dest i nonnegative (by omega)] at access
    refine ⟨(), {s with mem := mem.insert (dest.toNat + i.toNat) byte}, ?_, ?_⟩
    · simp [body, lift_bind_run, access, LeanRV64DExecutable.Functions.not]
    · have advance : (i + 1).toNat = i.toNat + 1 := by omega
      have prior : MemoryPrefix s {s with mem} dest.toNat i.toNat (fun _ => byte) :=
        ⟨mem, rfl, bytes⟩
      simpa only [inv, advance] using memory_prefix_insert
        (s := s) (mem := mem) (dest := dest.toNat) (i := i.toNat) (image := fun _ => byte) prior
  obtain ⟨⟨⟩, updated, loopRun, exactBytes⟩ :=
    run_bytes_up n body inv step () s (memory_prefix_empty s dest.toNat _)
  have count : Sail.BitVec.toNatInt (BitVec.ofNat 64 n) = (n : Int) := by
    simp [Sail.BitVec.toNatInt, Nat.mod_eq_of_lt size]
  have returnRead : (rX (.Regno 1)).run updated = .ok ra updated := by
    obtain ⟨mem, rfl, _⟩ := exactBytes
    unfold rX
    simp only [EStateM.run_bind, read_reg_run (r := Register.x1) {s with mem} ra returnArg]
    rfl
  refine ⟨updated, ?_, by simpa [inv, byte] using exactBytes⟩
  unfold zkvm_memset SailME.run PreSail.PreSailME.run
  simp only [pure_bind, EStateM.run_bind, lift_bind_run, a0, a1, a2, count]
  have lowByte : Sail.BitVec.extractLsb value 7 0 = byte := by
    change BitVec.extractLsb 7 0 value = value.truncate 8
    bv_decide
  rw [lowByte]
  rw [ExceptT.run_bind, EStateM.run_bind, loopRun]
  simp only [lift_run, memory_return_updates_pc_only updated ra returnRead]
  rfl

private abbrev copyByte (dest src : BitVec 64) (i : Int) (_ : Unit) : SailME Unit (ForInStep Unit) := do
  match ← liftM (zkvm_load_byte (Sail.BitVec.addInt src i)) with
  | none =>
    let fault ← liftM (zkvm_host_fault ())
    let aborted ← SailME.throw fault
    pure (.yield aborted)
  | some byte =>
    let store : SailME Unit Unit := do
      let ok ← liftM (zkvm_store_byte (Sail.BitVec.addInt dest i) byte)
      if LeanRV64DExecutable.Functions.not ok then
        let fault ← liftM (zkvm_host_fault ())
        SailME.throw fault
      else pure ()
    let result ← store
    pure (.yield result)

private theorem copy_byte_run (s : MState) (mem : Std.ExtHashMap Nat (BitVec 8))
    (dest src : BitVec 64) (i : Int) (byte : BitVec 8)
    (readable : HostReadableByte s (Sail.BitVec.addInt src i))
    (source : mem.get? (Sail.BitVec.addInt src i).toNat = some byte)
    (writable : HostWritableByte s (Sail.BitVec.addInt dest i)) :
    (ExceptT.run (copyByte dest src i ())).run {s with mem} =
      .ok (.ok (.yield ())) {s with mem := mem.insert (Sail.BitVec.addInt dest i).toNat byte} := by
  simp [copyByte, lift_bind_run, readable mem byte source, writable mem byte,
    LeanRV64DExecutable.Functions.not]

private theorem copy_forward (s : MState) (dest src : BitVec 64) (n : Nat) (image : Nat → BitVec 8)
    (destBound : dest.toNat + n ≤ 2 ^ 64) (srcBound : src.toNat + n ≤ 2 ^ 64)
    (source : ∀ i : Nat, i < n → s.mem.get? (src.toNat + i) = some (image i))
    (readable : ∀ i : Nat, i < n → HostReadableByte s (Sail.BitVec.addInt src i))
    (writable : ∀ i : Nat, i < n → HostWritableByte s (Sail.BitVec.addInt dest i))
    (fresh : ∀ i : Nat, i < n → ¬ InRange dest.toNat i (src.toNat + i)) :
    ∃ updated,
      (ExceptT.run (forIn ({stop := (n : Int) - 1} : IntRange) () (copyByte dest src))).run s =
        .ok (.ok ()) updated ∧ MemoryPrefix s updated dest.toNat n image := by
  let inv (i : Int) (_ : Unit) (current : MState) := MemoryPrefix s current dest.toNat i.toNat image
  have step (i : Int) (acc : Unit) (current : MState)
      (nonnegative : 0 ≤ i) (inside : i < ↑n) (valid : inv i acc current) :
      ∃ acc' next, (ExceptT.run (copyByte dest src i acc)).run current = .ok (.ok (.yield acc')) next ∧
        inv (i + 1) acc' next := by
    cases acc
    obtain ⟨mem, rfl, bytes⟩ := valid
    have index : (i.toNat : Int) = i := Int.toNat_of_nonneg nonnegative
    have bound : i.toNat < n := by omega
    have unchanged := bytes (src.toNat + i.toNat)
    have clear : ¬ (dest.toNat ≤ src.toNat + i.toNat ∧ src.toNat + i.toNat < dest.toNat + i.toNat) :=
      fresh i.toNat bound
    rw [Nat.add_zero, if_neg clear, source _ bound] at unchanged
    have readPerm := readable i.toNat bound
    have writePerm := writable i.toNat bound
    rw [index] at readPerm writePerm
    have accesses := copy_byte_run s mem dest src i (image i.toNat) readPerm (by
      rw [byte_address src i nonnegative (by omega)]
      exact unchanged) writePerm
    rw [byte_address dest i nonnegative (by omega)] at accesses
    refine ⟨(), _, accesses, ?_⟩
    have advance : (i + 1).toNat = i.toNat + 1 := by omega
    have prior : MemoryPrefix s {s with mem} dest.toNat i.toNat image := ⟨mem, rfl, bytes⟩
    simpa only [inv, advance] using memory_prefix_insert
      (s := s) (mem := mem) (dest := dest.toNat) (i := i.toNat) (image := image) prior
  obtain ⟨⟨⟩, updated, loopRun, exactBytes⟩ :=
    run_bytes_up n (copyByte dest src) inv step () s (memory_prefix_empty s dest.toNat image)
  exact ⟨updated, loopRun, by simpa [inv] using exactBytes⟩

/-- For disjoint, initialized, nonwrapping ranges the generated `memcpy` copies
the original source image, returns the destination, and preserves the frame. -/
theorem memcpy_exact (s : MState) (dest src : BitVec 64) (n : Nat) (ra : BitVec 64)
    (image : Nat → BitVec 8)
    (a0 : (rX (.Regno 10)).run s = .ok dest s)
    (a1 : (rX (.Regno 11)).run s = .ok src s)
    (a2 : (rX (.Regno 12)).run s = .ok (BitVec.ofNat 64 n) s)
    (returnArg : s.regs.get? Register.x1 = some ra)
    (size : n < 2 ^ 64) (destBound : dest.toNat + n ≤ 2 ^ 64) (srcBound : src.toNat + n ≤ 2 ^ 64)
    (apart : ¬ ∃ address, InRange dest.toNat n address ∧ InRange src.toNat n address)
    (source : ∀ i : Nat, i < n → s.mem.get? (src.toNat + i) = some (image i))
    (readable : ∀ i : Nat, i < n → HostReadableByte s (Sail.BitVec.addInt src i))
    (writable : ∀ i : Nat, i < n → HostWritableByte s (Sail.BitVec.addInt dest i)) :
    ∃ updated,
      (zkvm_memcpy ()).run s =
        .ok () {updated with regs := (updated.regs.insert Register.nextPC ra).insert Register.PC ra} ∧
      MemoryPrefix s updated dest.toNat n image := by
  obtain ⟨updated, loopRun, exactBytes⟩ :=
    copy_forward s dest src n image destBound srcBound source readable writable (by
      intro i inside written
      apply apart
      simp only [InRange] at written ⊢
      exact ⟨src.toNat + i, by omega⟩)
  have count : Sail.BitVec.toNatInt (BitVec.ofNat 64 n) = (n : Int) := by
    simp [Sail.BitVec.toNatInt, Nat.mod_eq_of_lt size]
  have returnRead : (rX (.Regno 1)).run updated = .ok ra updated := by
    obtain ⟨mem, rfl, _⟩ := exactBytes
    unfold rX
    simp only [EStateM.run_bind, read_reg_run (r := Register.x1) {s with mem} ra returnArg]
    rfl
  refine ⟨updated, ?_, exactBytes⟩
  unfold zkvm_memcpy SailME.run PreSail.PreSailME.run
  simp only [pure_bind, EStateM.run_bind, lift_bind_run, a0, a1, a2, count]
  rw [ExceptT.run_bind, EStateM.run_bind]
  erw [loopRun]
  simp only [lift_run, memory_return_updates_pc_only updated ra returnRead]
  rfl

private theorem copy_backward (s : MState) (dest src : BitVec 64) (n : Nat) (image : Nat → BitVec 8)
    (destBound : dest.toNat + n ≤ 2 ^ 64)
    (source : ∀ i : Nat, i < n → s.mem.get? (src.toNat + i) = some (image i))
    (readable : ∀ i : Nat, i < n → HostReadableByte s (Sail.BitVec.addInt src i))
    (writable : ∀ i : Nat, i < n → HostWritableByte s (Sail.BitVec.addInt dest i))
    (direction : src.toNat < dest.toNat) :
    ∃ updated,
      (ExceptT.run (forIn ({start := (n : Int) - 1, stop := 0, step := -1} : IntRange)
        () (copyByte dest src))).run s = .ok (.ok ()) updated ∧ MemoryPrefix s updated dest.toNat n image := by
  let inv (i : Int) (_ : Unit) (current : MState) :=
    MemorySlice s current dest.toNat (i + 1).toNat n image
  have step (i : Int) (acc : Unit) (current : MState)
      (nonnegative : 0 ≤ i) (inside : i < ↑n) (valid : inv i acc current) :
      ∃ acc' next, (ExceptT.run (copyByte dest src i acc)).run current = .ok (.ok (.yield acc')) next ∧
        inv (i - 1) acc' next := by
    cases acc
    obtain ⟨mem, rfl, bytes⟩ := valid
    have index : (i.toNat : Int) = i := Int.toNat_of_nonneg nonnegative
    have bound : i.toNat < n := by omega
    have advance : (i + 1).toNat = i.toNat + 1 := by omega
    have unchanged := bytes (src.toNat + i.toNat)
    have clear : ¬ (dest.toNat + (i + 1).toNat ≤ src.toNat + i.toNat ∧
        src.toNat + i.toNat < dest.toNat + n) := by
      intro covered
      let earlier := src.toNat + i.toNat - dest.toNat
      apply memmove_backward_source_fresh dest.toNat src.toNat earlier i.toNat direction (by
        dsimp [earlier]
        omega)
      dsimp [earlier]
      omega
    rw [if_neg clear, source _ bound] at unchanged
    have readPerm := readable i.toNat bound
    have writePerm := writable i.toNat bound
    rw [index] at readPerm writePerm
    have accesses := copy_byte_run s mem dest src i (image i.toNat) readPerm (by
      rw [byte_address src i nonnegative (by omega)]
      exact unchanged) writePerm
    rw [byte_address dest i nonnegative (by omega)] at accesses
    refine ⟨(), _, accesses, ?_⟩
    have prior : MemorySlice s {s with mem} dest.toNat (i.toNat + 1) n image :=
      ⟨mem, rfl, by simpa only [advance] using bytes⟩
    simpa [inv] using memory_suffix_insert (s := s) (mem := mem)
      (dest := dest.toNat) (i := i.toNat) (n := n) (image := image) bound prior
  have start : inv ((n : Int) - 1) () s := by
    simp only [inv, Int.sub_add_cancel, Int.toNat_natCast]
    exact ⟨s.mem, rfl, fun a => (if_neg (by omega)).symm⟩
  obtain ⟨⟨⟩, updated, loopRun, exactBytes⟩ := run_bytes_down n (copyByte dest src) inv step () s start
  exact ⟨updated, loopRun, exactBytes⟩

private theorem readable_initialized_range (s : MState) (src : BitVec 64) (n : Nat)
    (image : Nat → BitVec 8) (bounded : src.toNat + n ≤ 2 ^ 64)
    (source : ∀ i : Nat, i < n → s.mem.get? (src.toNat + i) = some (image i))
    (readable : ∀ i : Nat, i < n → HostReadableByte s (Sail.BitVec.addInt src i)) :
    (zkvm_readable src n).run s = .ok true s := by
  let range : IntRange := {start := 1, stop := n}
  let body (_ : Int) (addr : BitVec 64) : SailME Bool (ForInStep (BitVec 64)) := do
    let b ← liftM (zkvm_load_byte addr)
    match b with
    | some _ => pure (.yield (Sail.BitVec.addInt addr 1))
    | none =>
      SailME.throw false
      pure (.yield (Sail.BitVec.addInt addr 1))
  let inv (i : Int) (addr : BitVec 64) (state : MState) :=
    addr = Sail.BitVec.addInt src (i - 1) ∧ state = s
  have member (i : Int) : i ∈ range ↔ 1 ≤ i ∧ i ≤ (n : Int) := by simp [range, Membership.mem]
  have step (i : Int) (addr : BitVec 64) (state : MState) (inside : i ∈ range)
      (valid : inv i addr state) :
      ∃ addr' state', (ExceptT.run (body i addr)).run state = .ok (.ok (.yield addr')) state' ∧
        inv (i + range.step) addr' state' := by
    obtain ⟨eqAddr, eqState⟩ := valid
    subst addr
    subst state
    obtain ⟨first, last⟩ := (member i).mp inside
    let j := (i - 1).toNat
    have jEq : (j : Int) = i - 1 := by dsimp [j]; omega
    have lt : j < n := by omega
    have perm := readable j lt
    rw [jEq] at perm
    have accessible := perm s.mem (image j) (by
      rw [byte_address src (i - 1) (by omega) (by omega)]
      exact source j lt)
    have run : (zkvm_load_byte (Sail.BitVec.addInt src (i - 1))).run s = .ok (some (image j)) s := by
      cases s
      exact accessible
    let next := Sail.BitVec.addInt (Sail.BitVec.addInt src (i - 1)) 1
    refine ⟨next, s, ?_, ?_⟩
    · simp [body, lift_bind_run, run, next]
    · refine ⟨?_, rfl⟩
      have index : i + range.step - 1 = i - 1 + 1 := by simp [range]
      change next = Sail.BitVec.addInt src (i + range.step - 1)
      rw [index]
      simp only [next, Sail.BitVec.addInt, BitVec.ofInt_add, BitVec.add_assoc]
  obtain ⟨last, final, loopRun, exactState⟩ :=
    run_byte_loop range body inv step n 1 src s (by simp [range])
      (by intro j lt; simp [member, range]; omega) (by simp [member, range]; omega)
      (by simp [inv, Sail.BitVec.addInt])
  have result : (ExceptT.run (forIn range src body)).run s = .ok (.ok last) s := by
    change (ExceptT.run (IntRange.forIn' range src (fun i _ addr => body i addr))).run s = _
    rw [IntRange.forIn', loopRun, exactState.2]
  unfold zkvm_readable SailME.run PreSail.PreSailME.run
  simp only [bind_pure, pure_bind, EStateM.run_bind, ExceptT.run_bind]
  erw [result]
  rfl

/-- The generated modular subtraction selects forward order exactly when the
destination lies at/below the source or starts after the source interval. -/
theorem memmove_forward_choice (dest src : BitVec 64) (n : Nat)
    (bounded : src.toNat + n ≤ 2 ^ 64) :
    ((dest - src).toNat = 0 ∨ n ≤ (dest - src).toNat) ↔
      (dest.toNat ≤ src.toNat ∨ src.toNat + n ≤ dest.toNat) := by
  have d := dest.isLt
  have b := src.isLt
  rw [BitVec.toNat_sub]
  change ((18446744073709551616 - src.toNat + dest.toNat) % 18446744073709551616 = 0 ∨ _) ↔ _
  omega

/-- The actual host move copies the initial byte image even on overlapping
objects, including identity, and returns with the destination and frame preserved. -/
theorem memmove_exact (s : MState) (dest src : BitVec 64) (n : Nat) (ra : BitVec 64)
    (image : Nat → BitVec 8)
    (a0 : (rX (.Regno 10)).run s = .ok dest s)
    (a1 : (rX (.Regno 11)).run s = .ok src s)
    (a2 : (rX (.Regno 12)).run s = .ok (BitVec.ofNat 64 n) s)
    (returnArg : s.regs.get? Register.x1 = some ra)
    (size : n < 2 ^ 64) (destBound : dest.toNat + n ≤ 2 ^ 64) (srcBound : src.toNat + n ≤ 2 ^ 64)
    (source : ∀ i : Nat, i < n → s.mem.get? (src.toNat + i) = some (image i))
    (readable : ∀ i : Nat, i < n → HostReadableByte s (Sail.BitVec.addInt src i))
    (writable : ∀ i : Nat, i < n → HostWritableByte s (Sail.BitVec.addInt dest i)) :
    ∃ updated,
      (zkvm_memmove ()).run s =
        .ok () {updated with regs := (updated.regs.insert Register.nextPC ra).insert Register.PC ra} ∧
      MemoryPrefix s updated dest.toNat n image := by
  have count : Sail.BitVec.toNatInt (BitVec.ofNat 64 n) = (n : Int) := by
    simp [Sail.BitVec.toNatInt, Nat.mod_eq_of_lt size]
  have readableRange := readable_initialized_range s src n image srcBound source readable
  have returnRead (updated) (exactBytes : MemoryPrefix s updated dest.toNat n image) :
      (rX (.Regno 1)).run updated = .ok ra updated := by
    obtain ⟨mem, rfl, _⟩ := exactBytes
    unfold rX
    simp only [EStateM.run_bind, read_reg_run (r := Register.x1) {s with mem} ra returnArg]
    rfl
  let d := Sail.BitVec.toNatInt (dest - src)
  have choice : ((d == 0) || decide ((n : Int) ≤ d)) = true ↔
      (dest.toNat ≤ src.toNat ∨ src.toNat + n ≤ dest.toNat) := by
    simp only [d, Sail.BitVec.toNatInt, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    change ((↑((dest - src).toNat) : Int) = 0 ∨ (↑n : Int) ≤ ↑((dest - src).toNat)) ↔ _
    exact (by have h := memmove_forward_choice dest src n srcBound; omega)
  by_cases forward : ((d == 0) || decide ((n : Int) ≤ d)) = true
  · have direction := choice.mp forward
    obtain ⟨updated, loopRun, exactBytes⟩ :=
      copy_forward s dest src n image destBound srcBound source readable writable (by
        intro i inside covered
        unfold InRange at covered
        let earlier := src.toNat + i - dest.toNat
        apply memmove_forward_source_fresh dest.toNat src.toNat n earlier i direction (by
          dsimp [earlier]
          omega) inside
        dsimp [earlier]
        omega)
    refine ⟨updated, ?_, exactBytes⟩
    unfold zkvm_memmove SailME.run PreSail.PreSailME.run
    simp only [pure_bind, bind_pure, EStateM.run_bind, lift_bind_run, a0, a1, a2, count, readableRange,
      LeanRV64DExecutable.Functions.not, Bool.not_true, Bool.false_eq_true, if_false, if_pos, forward, d]
    simp only [ExceptT.run_bind, EStateM.run_bind]
    erw [loopRun]
    simp only [lift_run, memory_return_updates_pc_only updated ra (returnRead updated exactBytes)]
    rfl
  · have direction : src.toNat < dest.toNat := by
      have noForward := mt choice.mpr forward
      omega
    obtain ⟨updated, loopRun, exactBytes⟩ :=
      copy_backward s dest src n image destBound source readable writable direction
    refine ⟨updated, ?_, exactBytes⟩
    unfold zkvm_memmove SailME.run PreSail.PreSailME.run
    simp only [pure_bind, bind_pure, EStateM.run_bind, lift_bind_run, a0, a1, a2, count, readableRange,
      LeanRV64DExecutable.Functions.not, Bool.not_true, Bool.false_eq_true, if_false, forward, d]
    simp only [ExceptT.run_bind, EStateM.run_bind]
    erw [loopRun]
    simp only [lift_run, memory_return_updates_pc_only updated ra (returnRead updated exactBytes)]
    rfl

private theorem run_bytes_until {ε : Type} (n k : Nat) (different : k < n)
    (body : Int → Unit → ExceptT ε SailM (ForInStep Unit)) (s final : MState) (stop : ε)
    (before : ∀ i : Nat, i < k → (body i ()).run.run s = .ok (.ok (.yield ())) s)
    (atStop : (body k ()).run.run s = .ok (.error stop) final) :
    (ExceptT.run (forIn ({stop := (n : Int) - 1} : IntRange) () body)).run s =
      .ok (.error stop) final := by
  let range : IntRange := {stop := (n : Int) - 1}
  have member (i : Nat) (bound : i < n) : (i : Int) ∈ range := by
    simp [range, Membership.mem]
    omega
  have advance (i left : Nat) (remaining : i + left = k)
      (aligned : ((i : Int) - range.start) % range.step = 0) :
      (IntRange.forIn'.loop range (fun j _ acc => body j acc) () i aligned).run.run s =
        .ok (.error stop) final := by
    induction left generalizing i with
    | zero =>
      have endAt : i = k := by omega
      subst i
      rw [IntRange.forIn'.loop]
      simp [member k different, ExceptT.run_bind, EStateM.run_bind, atStop]
    | succ left ih =>
      rw [IntRange.forIn'.loop]
      simp only [dif_pos (member i (by omega)), ExceptT.run_bind, EStateM.run_bind, before i (by omega)]
      exact ih (i + 1) (by omega) (by simp [range])
  change (IntRange.forIn' range () (fun i _ acc => body i acc)).run.run s = _
  rw [IntRange.forIn']
  exact advance 0 k (by omega) (by simp [range])

private abbrev byteComparisonValue (x y : BitVec 8) : BitVec 64 :=
  if decide (Sail.BitVec.toNatInt x < Sail.BitVec.toNatInt y) then
    ones
  else zero_extend (m := 64) 1#1

private theorem byte_comparison_sign (x y : BitVec 8) (differs : x ≠ y) :
    cIntSign (byteComparisonValue x y) = compare x.toNat y.toNat := by
  rw [Nat.compare_eq_ite_lt]
  by_cases less : x.toNat < y.toNat
  · simp [byteComparisonValue, Sail.BitVec.toNatInt, less]
    rfl
  · have greater : y.toNat < x.toNat := by
      have ne := mt BitVec.eq_of_toNat_eq differs
      omega
    simp [byteComparisonValue, Sail.BitVec.toNatInt, less, greater]
    rfl

private abbrev compareByte (lhs rhs : BitVec 64) (i : Int) (_ : Unit) : SailME Unit (ForInStep Unit) := do
  let x ← liftM (zkvm_load_byte (Sail.BitVec.addInt lhs i))
  let y ← liftM (zkvm_load_byte (Sail.BitVec.addInt rhs i))
  match (x, y) with
  | (some x, some y) =>
    let comparison : SailME Unit Unit :=
      if x != y then (do
        let result ← liftM ((wX (.Regno 10) (byteComparisonValue x y)) >>= fun _ => zkvm_ret ())
        SailME.throw result)
      else pure ()
    let result ← comparison
    pure (.yield result)
  | _ =>
    let failed ← liftM (zkvm_host_fault ())
    let result ← SailME.throw failed
    pure (.yield result)

private theorem memcmp_return (s : MState) (ra code : BitVec 64)
    (returnArg : s.regs.get? Register.x1 = some ra) :
    ((wX (.Regno 10) code) >>= fun _ => zkvm_ret ()).run s = .ok ()
      {s with regs := ((s.regs.insert Register.x10 code).insert Register.nextPC ra).insert Register.PC ra} := by
  let result := {s with regs := s.regs.insert Register.x10 code}
  have written : (wX (.Regno 10) code).run s = .ok () result := rfl
  have found : result.regs.get? Register.x1 = some ra := by
    simp only [result, Std.ExtDHashMap.get?_insert, show (Register.x10 == Register.x1) = false from rfl,
      Bool.false_eq_true, dite_false, returnArg]
  have readRa : (rX (.Regno 1)).run result = .ok ra result := by
    unfold rX
    simp only [EStateM.run_bind, read_reg_run (r := Register.x1) result ra found]
    rfl
  simp only [EStateM.run_bind, written, memory_return_updates_pc_only result ra readRa]
  rfl

private theorem read_initial_byte (s : MState) (address : BitVec 64) (byte : BitVec 8)
    (readable : HostReadableByte s address) (initialized : s.mem.get? address.toNat = some byte) :
    (zkvm_load_byte address).run s = .ok (some byte) s := by
  have h := readable s.mem byte initialized
  cases s
  exact h

private theorem equal_or_first_difference (left right : Nat → BitVec 8) (n : Nat) :
    (∀ i : Nat, i < n → left i = right i) ∨
      ∃ i : Nat, i < n ∧ left i ≠ right i ∧ ∀ j : Nat, j < i → left j = right j := by
  induction n with
  | zero => exact Or.inl (by omega)
  | succ k ih =>
    rcases ih with allEqual | ⟨i, lt, different, before⟩
    · by_cases eq : left k = right k
      · refine Or.inl (fun i lt => ?_)
        by_cases before : i < k
        · exact allEqual i before
        · have same : i = k := by omega
          simpa [same] using eq
      · exact Or.inr ⟨k, Nat.lt_succ_self k, eq, allEqual⟩
    · exact Or.inr ⟨i, by omega, different, before⟩

/-- Every defined comparison returns with no memory writes. The C `int` sign is
zero for equal bytes, otherwise it is decided by the first differing unsigned bytes. -/
theorem memcmp_exact (s : MState) (lhs rhs : BitVec 64) (n : Nat) (ra : BitVec 64)
    (left right : Nat → BitVec 8)
    (a0 : (rX (.Regno 10)).run s = .ok lhs s)
    (a1 : (rX (.Regno 11)).run s = .ok rhs s)
    (a2 : (rX (.Regno 12)).run s = .ok (BitVec.ofNat 64 n) s)
    (returnArg : s.regs.get? Register.x1 = some ra)
    (size : n < 2 ^ 64) (lhsBound : lhs.toNat + n ≤ 2 ^ 64) (rhsBound : rhs.toNat + n ≤ 2 ^ 64)
    (leftBytes : ∀ i : Nat, i < n → s.mem.get? (lhs.toNat + i) = some (left i))
    (rightBytes : ∀ i : Nat, i < n → s.mem.get? (rhs.toNat + i) = some (right i))
    (readLeft : ∀ i : Nat, i < n → HostReadableByte s (Sail.BitVec.addInt lhs i))
    (readRight : ∀ i : Nat, i < n → HostReadableByte s (Sail.BitVec.addInt rhs i)) :
    ∃ code,
      (zkvm_memcmp ()).run s = .ok ()
        {s with regs := ((s.regs.insert Register.x10 code).insert Register.nextPC ra).insert Register.PC ra} ∧
      ((cIntSign code = .eq ∧ ∀ i : Nat, i < n → left i = right i) ∨
        ∃ i : Nat, i < n ∧ left i ≠ right i ∧ (∀ j : Nat, j < i → left j = right j) ∧
          cIntSign code = compare (left i).toNat (right i).toNat) := by
  have count : Sail.BitVec.toNatInt (BitVec.ofNat 64 n) = (n : Int) := by
    simp [Sail.BitVec.toNatInt, Nat.mod_eq_of_lt size]
  have loadLeft (i : Nat) (lt : i < n) :
      (zkvm_load_byte (Sail.BitVec.addInt lhs i)).run s = .ok (some (left i)) s := by
    apply read_initial_byte s _ _ (readLeft i lt)
    rw [byte_address lhs i (by omega) (by simp; omega)]
    simpa using leftBytes i lt
  have loadRight (i : Nat) (lt : i < n) :
      (zkvm_load_byte (Sail.BitVec.addInt rhs i)).run s = .ok (some (right i)) s := by
    apply read_initial_byte s _ _ (readRight i lt)
    rw [byte_address rhs i (by omega) (by simp; omega)]
    simpa using rightBytes i lt
  have equalStep (i : Nat) (lt : i < n) (eq : left i = right i) :
      (ExceptT.run (compareByte lhs rhs i ())).run s = .ok (.ok (.yield ())) s := by
    simp [compareByte, lift_bind_run, loadLeft i lt, loadRight i lt, eq]
  rcases equal_or_first_difference left right n with allEqual | ⟨i, lt, different, before⟩
  · let inv (_ : Int) (_ : Unit) (current : MState) := current = s
    obtain ⟨⟨⟩, final, loopRun, exactState⟩ := run_bytes_up n (compareByte lhs rhs) inv (by
      intro atIndex acc current nonnegative within equality
      cases acc
      change current = s at equality
      subst current
      have index : (atIndex.toNat : Int) = atIndex := Int.toNat_of_nonneg nonnegative
      have bound : atIndex.toNat < n := by omega
      have step := equalStep atIndex.toNat bound (allEqual _ bound)
      exact ⟨(), s, index ▸ step, rfl⟩) () s rfl
    change final = s at exactState
    subst final
    refine ⟨0#64, ?_, Or.inl ⟨rfl, allEqual⟩⟩
    unfold zkvm_memcmp SailME.run PreSail.PreSailME.run
    simp only [pure_bind, EStateM.run_bind, lift_bind_run, a0, a1, a2, count]
    rw [ExceptT.run_bind, EStateM.run_bind]
    erw [loopRun]
    rw [show (liftM (wX (.Regno 10) (zeros : BitVec 64)) >>= fun _ => liftM (zkvm_ret ()) : SailME Unit Unit) =
        liftM (((wX (.Regno 10) (zeros : BitVec 64)) >>= fun _ => zkvm_ret ()) : SailM Unit) from
      (LawfulMonadLift.monadLift_bind _ _).symm]
    simp only [lift_run]
    erw [memcmp_return s ra 0#64 returnArg]
    rfl
  · let code := byteComparisonValue (left i) (right i)
    let final := {s with regs := ((s.regs.insert Register.x10 code).insert Register.nextPC ra).insert Register.PC ra}
    have atStop : (ExceptT.run (compareByte lhs rhs i ())).run s = .ok (.error (.inr ())) final := by
      have differs : (left i != right i) = true := bne_iff_ne.mpr different
      simp only [compareByte, lift_bind_run, loadLeft i lt, loadRight i lt, differs, if_true]
      rw [ExceptT.run_bind, EStateM.run_bind, lift_bind_run]
      erw [memcmp_return s ra code returnArg]
      rfl
    have loopRun := run_bytes_until n i lt (compareByte lhs rhs) s final _
      (fun j jlt => equalStep j (by omega) (before j jlt)) atStop
    refine ⟨code, ?_, Or.inr ⟨i, lt, different, before, byte_comparison_sign _ _ different⟩⟩
    unfold zkvm_memcmp SailME.run PreSail.PreSailME.run
    simp only [pure_bind, EStateM.run_bind, lift_bind_run, a0, a1, a2, count]
    rw [ExceptT.run_bind, EStateM.run_bind]
    erw [loopRun]
    rfl

/-- A nonzero negative C `int` need not match the reference's `-1`, even when
its zero-extended register image would appear positive as an XLEN value. -/
example : HostReturnMatches ⟨"memcmp", .ZKVM_MEMCMP, false⟩ 0x00000000ffffff80#64 0xffffffffffffffff#64 := rfl

/-- Nonzero upper bits must not turn a zero C `int` result into a nonzero result. -/
example : HostReturnMatches ⟨"memcmp", .ZKVM_MEMCMP, false⟩ 0x0000000100000000#64 0#64 := rfl

end ZkvmRef
