import ZkvmRef.Machine

open LeanRV64DExecutable.Functions Sail

namespace ZkvmRef

private theorem forIn_up {m : Type → Type} [Monad m] {σ α : Type}
    (ok : {β : Type} → m β → σ → β → σ → Prop)
    (pureOk : ∀ {β} (s : σ) (v : β), ok (pure v) s v s)
    (bindOk : ∀ {β γ} (f : m β) (g : β → m γ) (s t u : σ) (b : β) (c : γ),
      ok f s b t → ok (g b) t c u → ok (f >>= g) s c u)
    (start : Int) (count : Nat) (step : Int → α → m (ForInStep α))
    (value : Nat → α) (after : Nat → σ)
    (advance : ∀ i, i < count →
      ok (step (start + (i : Int)) (value i)) (after i) (.yield (value (i + 1))) (after (i + 1))) :
    ok (forIn ([start:start + (count : Int) - 1:1]i : IntRange) (value 0) step)
      (after 0) (value count) (after count) := by
  let range := ([start:start + (count : Int) - 1:1]i : IntRange)
  change ok (IntRange.forIn' range (value 0) (fun i _ v => step i v)) _ _ _
  unfold IntRange.forIn'
  let rec next (i : Nat) (bounds : i ≤ count) :
      ∀ hs, ok (IntRange.forIn'.loop range (fun j _ v => step j v) (value i)
        (start + (i : Int)) hs) (after i) (value count) (after count) := by
    intro hs
    rw [IntRange.forIn'.loop]
    by_cases h : i = count
    · subst i
      have outside : start + (count : Int) ∉ range := by
        simp [range, Membership.mem]
        omega
      simp only [dif_neg outside]
      exact pureOk _ _
    · have hlt : i < count := by omega
      have inside : start + (i : Int) ∈ range := by
        simp [range, Membership.mem]
        omega
      simp only [dif_pos inside]
      apply bindOk _ _ _ _ _ _ _ (advance i hlt)
      simpa only [range, Int.natCast_add, Int.natCast_one, Int.add_assoc] using
        next (i + 1) (by omega) (by simp [range])
  termination_by count - i
  decreasing_by omega
  simpa only [Int.natCast_zero, Int.add_zero] using
    next 0 (Nat.zero_le count) (by simp [range])

private theorem forIn_sail {α : Type} (start : Int) (count : Nat)
    (step : Int → α → SailM (ForInStep α)) (value : Nat → α) (after : Nat → MState)
    (advance : ∀ i, i < count →
      (step (start + (i : Int)) (value i)).run (after i) = .ok (.yield (value (i + 1))) (after (i + 1))) :
    (forIn ([start:start + (count : Int) - 1:1]i : IntRange) (value 0) step).run (after 0) =
      .ok (value count) (after count) := by
  refine forIn_up (fun f s a t => f.run s = .ok a t) (fun _ _ => rfl) ?_ start count step value after advance
  intro β γ f g s t u b c action next
  simpa only [EStateM.run_bind, action] using next

private theorem lifted_bind {ε α β : Type} (state : MState) (action : SailM α)
    (next : α → SailME ε β) :
    (ExceptT.run (liftM action >>= next)).run state =
      match action.run state with
      | .ok a s => (ExceptT.run (next a)).run s
      | .error error s => .error error s := by
  change (((action >>= fun value => pure (Except.ok value)) : SailM (Except _ α)) >>=
    ExceptT.bindCont next).run state = _
  rw [EStateM.run_bind, EStateM.run_bind]
  cases action.run state <;> rfl

private theorem except_bind_ok {ε α β : Type} (f : SailME ε α) (g : α → SailME ε β)
    (s t u : MState) (a : α) (b : β)
    (action : (ExceptT.run f).run s = .ok (.ok a) t)
    (next : (ExceptT.run (g a)).run t = .ok (.ok b) u) :
    (ExceptT.run (f >>= g)).run s = .ok (.ok b) u := by
  change ((ExceptT.run f) >>= ExceptT.bindCont g).run s = _
  rw [EStateM.run_bind, action]
  exact next

private theorem forIn_sailExcept {ε α : Type} (start : Int) (count : Nat)
    (step : Int → α → SailME ε (ForInStep α)) (value : Nat → α) (after : Nat → MState)
    (advance : ∀ i, i < count → (ExceptT.run (step (start + (i : Int)) (value i))).run
      (after i) = .ok (.ok (.yield (value (i + 1)))) (after (i + 1))) :
    (ExceptT.run (forIn ([start:start + (count : Int) - 1:1]i : IntRange) (value 0) step)).run
      (after 0) = .ok (.ok (value count)) (after count) :=
  forIn_up (fun f s a t => (ExceptT.run f).run s = .ok (.ok a) t)
    (fun _ _ => rfl) except_bind_ok start count step value after advance

private theorem readReg_ok {r : Register} (s : MState) (value : RegisterType r)
    (stored : s.regs.get? r = some value) :
    (Sail.readReg r).run s = .ok value s := by
  unfold Sail.readReg PreSail.readReg
  simp only [EStateM.run_bind, show (get : SailM MState).run s = .ok s s from rfl, stored]
  rfl

/-- The native host-call return changes just the two PC registers. -/
def ioReturned (s : MState) (ra : BitVec 64) : MState :=
  {s with regs := (s.regs.insert Register.nextPC ra).insert Register.PC ra}

/-- Register equality outside the I/O ABI, return routing and public output. -/
def IoSameControls (s t : MState) : Prop :=
  ∀ r, r ≠ Register.x1 → r ≠ Register.x10 → r ≠ Register.x11 →
    r ≠ Register.PC → r ≠ Register.nextPC → r ≠ Register.zkvm_output_rev →
    s.regs.get? r = t.regs.get? r

private theorem sameControls_of_regs {s t : MState} (regs : s.regs = t.regs) :
    IoSameControls s t := by simp [IoSameControls, regs]

private theorem sameControls_trans {s t u : MState} (left : IoSameControls s t)
    (right : IoSameControls t u) : IoSameControls s u :=
  fun r h1 h10 h11 pc next out =>
    (left r h1 h10 h11 pc next out).trans (right r h1 h10 h11 pc next out)

private theorem sameControls_return (s : MState) (ra : BitVec 64) :
    IoSameControls s (ioReturned s ra) := by
  intro r _ _ _ pc next _
  simp [ioReturned, Std.ExtDHashMap.get?_insert, Ne.symm pc, Ne.symm next]

private theorem host_ret (s : MState) (ra : BitVec 64)
    (returnAddress : s.regs.get? Register.x1 = some ra) :
    (zkvm_ret ()).run s = .ok () (ioReturned s ra) := by
  let next := {s with regs := s.regs.insert Register.nextPC ra}
  have readRa : (rX (.Regno 1)).run s = .ok ra s := by
    simp only [rX, EStateM.run_bind, readReg_ok (r := Register.x1) s ra returnAddress]
    rfl
  have setNext : (set_next_pc ra).run s = .ok () next := rfl
  have readNext : (Sail.readReg Register.nextPC).run next = .ok ra next :=
    readReg_ok (r := Register.nextPC) next ra Std.ExtDHashMap.get?_insert_self
  have setPc : (Sail.writeReg Register.PC ra).run next = .ok () (ioReturned s ra) := rfl
  have readPc : (Sail.readReg Register.PC).run (ioReturned s ra) = .ok ra (ioReturned s ra) :=
    readReg_ok (r := Register.PC) (ioReturned s ra) ra Std.ExtDHashMap.get?_insert_self
  unfold zkvm_ret tick_pc
  simp only [EStateM.run_bind, readRa, setNext, readNext, setPc, readPc]
  rfl

private def byteOfWord (v : BitVec 64) (i : Nat) : BitVec 8 :=
  BitVec.extractLsb' (8 * i) 8 v

private def wordPrefix (s : MState) (base : Nat) (value : BitVec 64) : Nat → MState
  | 0 => s
  | i + 1 =>
    let before := wordPrefix s base value i
    {before with mem := before.mem.insert (base + i) (byteOfWord value i)}

@[simp] private theorem wordPrefix_regs (s : MState) (base : Nat) (value : BitVec 64) (n : Nat) :
    (wordPrefix s base value n).regs = s.regs := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem wordPrefix_byte (s : MState) (base : Nat) (value : BitVec 64)
    (n address : Nat) : (wordPrefix s base value n).mem[address]? =
      if base ≤ address ∧ address < base + n then some (byteOfWord value (address - base))
      else s.mem[address]? := by
  induction n with
  | zero => simp [wordPrefix]; omega
  | succ n ih =>
    simp only [wordPrefix, Std.ExtHashMap.getElem?_insert, beq_iff_eq, ih]
    split
    · rename_i h
      have offset : address - base = n := by omega
      simp [offset, show base ≤ address ∧ address < base + (n + 1) by omega]
    · rename_i h
      have bounds : (base ≤ address ∧ address < base + n) ↔
          (base ≤ address ∧ address < base + (n + 1)) := by omega
      simp only [bounds]

/-- The byte-store interface for a legal RAM result cell. Permission and
translation are independent of previous byte contents and caller routing. -/
def IoWritableCell (s : MState) (a : BitVec 64) : Prop :=
  a.toNat + 8 ≤ 2 ^ 64 ∧
  ∀ before, IoSameControls s before → ∀ i : Nat, i < 8 → ∀ value,
    (zkvm_store_byte (Sail.BitVec.addInt a (i : Int)) value).run before =
      .ok true {before with mem := before.mem.insert (a.toNat + i) value}

private theorem cell_preserved {s t : MState} {a : BitVec 64}
    (cell : IoWritableCell s a) (controls : IoSameControls s t) : IoWritableCell t a :=
  ⟨cell.1, fun before same => cell.2 before (sameControls_trans controls same)⟩

private theorem store_word (s : MState) (a v : BitVec 64) (cell : IoWritableCell s a) :
    (zkvm_store_xlen a v).run s = .ok true (wordPrefix s a.toNat v 8) := by
  let step (j : Int) (_ : Unit) : SailME Bool (ForInStep Unit) := do
    let b := BitVec.setWidth 8 (Sail.BitVec.extractLsb v (8 * j + 7).toNat (8 * j).toNat)
    if LeanRV64DExecutable.Functions.not (← zkvm_store_byte (Sail.BitVec.addInt a j) b)
    then
      let y ← SailME.throw false
      pure PUnit.unit
      pure (.yield y)
    else
      let y ← pure ()
      pure PUnit.unit
      pure (.yield y)
  have loop := forIn_sailExcept 0 8 step (fun _ => ()) (wordPrefix s a.toNat v)
      (by
        intro i hi
        have store := cell.2 (wordPrefix s a.toNat v i)
          (sameControls_of_regs (wordPrefix_regs s a.toNat v i).symm) i hi (byteOfWord v i)
        have high : (8 * (i : Int) + 7).toNat = 8 * i + 7 := by omega
        have low : (8 * (i : Int)).toNat = 8 * i := by omega
        have byte : BitVec.setWidth 8 (Sail.BitVec.extractLsb v
            (8 * (i : Int) + 7).toNat (8 * (i : Int)).toNat) = byteOfWord v i := by
          rw [high, low]
          apply BitVec.eq_of_toNat_eq
          simp [Sail.BitVec.extractLsb, BitVec.extractLsb, byteOfWord]
        simp only [step, Int.zero_add, lifted_bind]
        rw [byte]
        rw [store]
        simp only [LeanRV64DExecutable.Functions.not, Bool.not_true, Bool.false_eq_true, if_false]
        rw [wordPrefix]
        rfl)
  change (SailME.run (do
    let result ← forIn ([0:7:1]i : IntRange) () step
    pure result
    pure true)).run s = _
  simp only [SailME.run, PreSail.PreSailME.run, EStateM.run_bind, ExceptT.run_bind]
  have loop' : (ExceptT.run (forIn ([0:7:1]i : IntRange) () step)).run s =
      .ok (.ok ()) (wordPrefix s a.toNat v 8) := loop
  rw [loop']
  rfl

set_option maxHeartbeats 800000 in
/-- The two result cells can be anywhere in writable RAM. They are separated
by their mathematical byte intervals, not by comparing just their pointers.
This is a legal C call contract, not an alias check in the Sail hook. -/
theorem read_input_writes_disjoint_cells (s : MState) (p n ra size : BitVec 64)
    (profile : zkvm_memory_profile)
    (a0 : s.regs.get? Register.x10 = some p)
    (a1 : s.regs.get? Register.x11 = some n)
    (returnAddress : s.regs.get? Register.x1 = some ra)
    (installed : s.regs.get? Register.zkvm_profile = some profile)
    (inputSize : s.regs.get? Register.zkvm_input_size = some size)
    (pointerCell : IoWritableCell s p) (sizeCell : IoWritableCell s n)
    (separate : p.toNat + 8 ≤ n.toNat ∨ n.toNat + 8 ≤ p.toNat) :
    ∃ t, (zkvm_read_input ()).run s = .ok () t ∧ t.regs = (ioReturned s ra).regs ∧
      ∀ a : Nat, t.mem[a]? =
        if p.toNat ≤ a ∧ a < p.toNat + 8 then some (byteOfWord profile.input.base (a - p.toNat))
        else if n.toNat ≤ a ∧ a < n.toNat + 8 then some (byteOfWord size (a - n.toNat))
        else s.mem[a]? := by
  let first := wordPrefix s p.toNat profile.input.base 8
  let second := wordPrefix first n.toNat size 8
  have firstRegs : first.regs = s.regs := wordPrefix_regs ..
  have secondRegs : second.regs = s.regs := (wordPrefix_regs ..).trans firstRegs
  have sizeCell' : IoWritableCell first n := cell_preserved sizeCell (sameControls_of_regs firstRegs.symm)
  refine ⟨ioReturned second ra, ?_, ?_, ?_⟩
  · have readP : (rX (.Regno 10)).run s = .ok p s := by
      simp only [rX, EStateM.run_bind, readReg_ok (r := Register.x10) s p a0]
      rfl
    have slotN : first.regs.get? Register.x11 = some n := by rwa [firstRegs]
    have readN : (rX (.Regno 11)).run first = .ok n first := by
      simp only [rX, EStateM.run_bind, readReg_ok (r := Register.x11) first n slotN]
      rfl
    have readProfile := readReg_ok (r := Register.zkvm_profile) s profile installed
    have loadedSize : first.regs.get? Register.zkvm_input_size = some size := by rwa [firstRegs]
    have readSize := readReg_ok (r := Register.zkvm_input_size) first size loadedSize
    have storeP : (zkvm_store_xlen p profile.input.base).run s = .ok true first :=
      store_word s p profile.input.base pointerCell
    have storeN : (zkvm_store_xlen n size).run first = .ok true second :=
      store_word first n size sizeCell'
    have savedRa : second.regs.get? Register.x1 = some ra := by rwa [secondRegs]
    have ret := host_ret second ra savedRa
    simp only [zkvm_read_input, EStateM.run_bind, readP, readProfile, storeP, readN, readSize,
      storeN, LeanRV64DExecutable.Functions.not, Bool.not_true, Bool.false_eq_true, if_false, ret]
  · simp only [ioReturned, secondRegs]
  · intro a
    change (wordPrefix first n.toNat size 8).mem[a]? = _
    rw [wordPrefix_byte]
    change (if _ then _ else (wordPrefix s p.toNat profile.input.base 8).mem[a]?) = _
    rw [wordPrefix_byte]
    by_cases inPointer : p.toNat ≤ a ∧ a < p.toNat + 8
    · have outsideSize : ¬ (n.toNat ≤ a ∧ a < n.toNat + 8) := by omega
      simp [inPointer, outsideSize]
    · simp [inPointer]

private def ioSetOutput (s : MState) (out : List (BitVec 8)) : MState :=
  {s with regs := s.regs.insert Register.zkvm_output_rev out}

private theorem ioSetOutput_same (s : MState) (out : List (BitVec 8))
    (stored : s.regs.get? Register.zkvm_output_rev = some out) :
    ioSetOutput s out = s := by
  have regs : (s.regs.insert Register.zkvm_output_rev out) = s.regs := by
    apply Std.ExtDHashMap.ext_get?
    intro r
    by_cases h : r = Register.zkvm_output_rev
    · subst r
      rw [Std.ExtDHashMap.get?_insert_self, stored]
    · simp [Std.ExtDHashMap.get?_insert, Ne.symm h]
  cases s
  unfold ioSetOutput
  simp only [regs]

/-- Every byte the call reads is initialized RAM and is accessible through the
native checked byte load. Call routing and public output do not change those accesses. -/
def IoReadableSlice (s : MState) (base : BitVec 64) (size : Nat) (bytes : Nat → BitVec 8) : Prop :=
  base.toNat + size ≤ 2 ^ 64 ∧
  ∀ i, i < size → s.mem[base.toNat + i]? = some (bytes i) ∧
    ∀ t, IoSameControls s t → t.mem = s.mem →
      (zkvm_load_byte (Sail.BitVec.addInt base (i : Int))).run t = .ok (some (bytes i)) t

private theorem sameControls_output (s : MState) (out : List (BitVec 8)) :
    IoSameControls s (ioSetOutput s out) := by
  intro r _ _ _ _ _ other
  simp [ioSetOutput, Std.ExtDHashMap.get?_insert, Ne.symm other]

private theorem slice_preserved {s t : MState} {p : BitVec 64} {size : Nat}
    {bytes : Nat → BitVec 8} (slice : IoReadableSlice s p size bytes)
    (controls : IoSameControls s t) (mem : t.mem = s.mem) : IoReadableSlice t p size bytes := by
  refine ⟨slice.1, fun i hi => ⟨?_, ?_⟩⟩
  · rw [mem]
    exact (slice.2 i hi).1
  · intro before same sameMem
    exact (slice.2 i hi).2 before (sameControls_trans controls same) (sameMem.trans mem)

private theorem addInt_zero (a : BitVec 64) : Sail.BitVec.addInt a 0 = a := by
  simp [Sail.BitVec.addInt]

private theorem addInt_advance (a : BitVec 64) (i : Nat) :
    Sail.BitVec.addInt (Sail.BitVec.addInt a (i : Int)) 1 = Sail.BitVec.addInt a ((i + 1 : Nat) : Int) := by
  simp [Sail.BitVec.addInt, Int.natCast_add, BitVec.ofInt_add, BitVec.add_assoc]

private theorem readable_slice (s : MState) (a : BitVec 64) (count : Nat) (bytes : Nat → BitVec 8)
    (loads : ∀ i, i < count →
      (zkvm_load_byte (Sail.BitVec.addInt a (i : Int))).run s = .ok (some (bytes i)) s) :
    (zkvm_readable a (count : Int)).run s = .ok true s := by
  let step (_ : Int) (p : BitVec 64) : SailME Bool (ForInStep (BitVec 64)) := do
    match (← zkvm_load_byte p) with
    | some _ => pure ()
    | none => SailME.throw false
    let next := Sail.BitVec.addInt p 1
    pure PUnit.unit
    pure (.yield next)
  let pos := fun i : Nat => Sail.BitVec.addInt a (i : Int)
  have loop := forIn_sailExcept 1 count step pos (fun _ => s) (by
    intro i hi
    simp only [step, pos, lifted_bind]
    rw [loads i hi]
    simp only [addInt_advance]
    rfl)
  have loop' : (ExceptT.run (forIn ([1:(count : Int):1]i : IntRange) a step)).run s =
      .ok (.ok (pos count)) s := by
    simpa [pos, addInt_zero, show (1 : Int) + ↑count - 1 = ↑count by omega] using loop
  change (SailME.run (do
    let next ← (do
      let endPtr ← forIn ([1:(count : Int):1]i : IntRange) a step
      pure endPtr)
    pure true)).run s = _
  simp only [SailME.run, PreSail.PreSailME.run, EStateM.run_bind, ExceptT.run_bind]
  rw [loop']
  rfl

private def reversedPrefix (bytes : Nat → BitVec 8) (n : Nat) (old : List (BitVec 8)) :
    List (BitVec 8) := ((List.range n).map bytes).reverse ++ old

private theorem reversedPrefix_succ (bytes : Nat → BitVec 8) (n : Nat) (old : List (BitVec 8)) :
    reversedPrefix bytes (n + 1) old = bytes n :: reversedPrefix bytes n old := by
  simp [reversedPrefix, List.range_succ, List.reverse_append]

private def appendStep (_ : Int) (p : BitVec 64) : SailM (ForInStep (BitVec 64)) := do
  match (← zkvm_load_byte p) with
  | some b => Sail.writeReg Register.zkvm_output_rev (b :: (← Sail.readReg Register.zkvm_output_rev))
  | none => pure ()
  let next ← pure (Sail.BitVec.addInt p 1)
  pure PUnit.unit
  pure (.yield next)

private theorem append_slice (s : MState) (a : BitVec 64) (count : Nat)
    (bytes : Nat → BitVec 8) (old : List (BitVec 8))
    (stored : s.regs.get? Register.zkvm_output_rev = some old)
    (slice : IoReadableSlice s a count bytes) :
    (forIn ([1:(count : Int):1]i : IntRange) a appendStep).run s =
      .ok (Sail.BitVec.addInt a (count : Int)) (ioSetOutput s (reversedPrefix bytes count old)) := by
  let pos := fun i : Nat => Sail.BitVec.addInt a (i : Int)
  let after := fun i => ioSetOutput s (reversedPrefix bytes i old)
  have loop := forIn_sail 1 count appendStep pos after (by
    intro i hi
    have loaded := (slice.2 i hi).2 (after i) (sameControls_output s _) rfl
    have readOut := readReg_ok (r := Register.zkvm_output_rev) (after i)
      (reversedPrefix bytes i old) Std.ExtDHashMap.get?_insert_self
    have writeOut : (Sail.writeReg Register.zkvm_output_rev
        (bytes i :: reversedPrefix bytes i old)).run (after i) = .ok () (after (i + 1)) := by
      have regs : ((s.regs.insert Register.zkvm_output_rev (reversedPrefix bytes i old)).insert
          Register.zkvm_output_rev (bytes i :: reversedPrefix bytes i old)) =
          s.regs.insert Register.zkvm_output_rev (bytes i :: reversedPrefix bytes i old) := by
        apply Std.ExtDHashMap.ext_get?
        intro r
        by_cases same : r = Register.zkvm_output_rev
        · subst r
          simp only [Std.ExtDHashMap.get?_insert_self]
        · simp [Std.ExtDHashMap.get?_insert, Ne.symm same]
      simp only [after, reversedPrefix_succ, ioSetOutput]
      change EStateM.Result.ok () {s with regs := _} = EStateM.Result.ok () _
      rw [regs]
    have loadOut : (zkvm_load_byte (pos i)).run (after i) = .ok (some (bytes i)) (after i) := loaded
    simp only [appendStep, EStateM.run_bind, loadOut, readOut, writeOut, pos, addInt_advance]
    rfl)
  simpa only [pos, after, reversedPrefix, List.range_zero, List.map_nil, List.reverse_nil,
    List.nil_append, Int.natCast_zero, addInt_zero, ioSetOutput_same s old stored,
    show (1 : Int) + ↑count - 1 = ↑count by omega] using loop


/-- On an initialized readable slice, the generated output hook appends every
byte in address order and performs only the ABI return and output update. -/
theorem write_output_appends_exactly (s : MState) (p size ra : BitVec 64)
    (a0 : s.regs.get? Register.x10 = some p)
    (a1 : s.regs.get? Register.x11 = some size)
    (returnAddress : s.regs.get? Register.x1 = some ra)
    (old : List (BitVec 8)) (stored : s.regs.get? Register.zkvm_output_rev = some old)
    (bytes : Nat → BitVec 8) (slice : IoReadableSlice s p size.toNat bytes) :
    (zkvm_write_output ()).run s =
      .ok () (ioReturned (ioSetOutput s (reversedPrefix bytes size.toNat old)) ra) := by
  have readP : (rX (.Regno 10)).run s = .ok p s := by
    simp only [rX, EStateM.run_bind, readReg_ok (r := Register.x10) s p a0]
    rfl
  have readN : (rX (.Regno 11)).run s = .ok size s := by
    simp only [rX, EStateM.run_bind, readReg_ok (r := Register.x11) s size a1]
    rfl
  have readable := readable_slice s p size.toNat bytes (by
    intro i hi
    exact (slice.2 i hi).2 s (sameControls_of_regs rfl) rfl)
  have written := append_slice s p size.toNat bytes old stored slice
  let final := ioSetOutput s (reversedPrefix bytes size.toNat old)
  have savedRa : final.regs.get? Register.x1 = some ra := by
    simpa [final, ioSetOutput, Std.ExtDHashMap.get?_insert] using returnAddress
  have ret := host_ret final ra savedRa
  have sizeNat : (pure (Sail.BitVec.toNatInt size) : SailM Int).run s = .ok (size.toNat : Int) s := rfl
  simp only [zkvm_write_output, EStateM.run_bind, readP, readN, sizeNat, readable,
    LeanRV64DExecutable.Functions.not, Bool.not_true, Bool.false_eq_true, if_false]
  have body : (do
    let endPtr ← forIn ([1:(size.toNat : Int):1]i : IntRange) p appendStep
    pure endPtr : SailM (BitVec 64)).run s = .ok (Sail.BitVec.addInt p (size.toNat : Int)) final := by
    simp only [EStateM.run_bind, written]
    rfl
  change ((do
    let endPtr ← (do
      let endPtr ← forIn ([1:(size.toNat : Int):1]i : IntRange) p appendStep
      pure endPtr : SailM (BitVec 64))
    zkvm_ret ()) : SailM Unit).run s = _
  simp only [EStateM.run_bind, body, ret]
  rfl

/-- In the zero-size case neither loop touches memory, even at a null pointer.
No value of an unspecified empty input buffer is needed. -/
theorem write_output_empty_only_returns (s : MState) (p ra : BitVec 64)
    (a0 : s.regs.get? Register.x10 = some p)
    (a1 : s.regs.get? Register.x11 = some (0#64))
    (returnAddress : s.regs.get? Register.x1 = some ra)
    (old : List (BitVec 8)) (stored : s.regs.get? Register.zkvm_output_rev = some old) :
    (zkvm_write_output ()).run s = .ok () (ioReturned s ra) := by
  have empty : IoReadableSlice s p 0 (fun _ => 0#8) :=
    ⟨by have bound := p.isLt; omega, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have zero : (0 : BitVec 64).toNat = 0 := rfl
  simpa only [reversedPrefix, zero, List.range_zero, List.map_nil, List.reverse_nil,
    List.nil_append, ioSetOutput_same s old stored] using
    write_output_appends_exactly s p 0 ra a0 a1 returnAddress old stored (fun _ => 0#8) empty

/-- The caller puts its two arguments and return address into the psABI registers. -/
def ioArgs (s : MState) (p n ra : BitVec 64) : MState :=
  {s with regs := ((s.regs.insert Register.x10 p).insert Register.x11 n).insert Register.x1 ra}

private theorem sameControls_args (s : MState) (p n ra : BitVec 64) :
    IoSameControls s (ioArgs s p n ra) := by
  intro r h1 h10 h11 _ _ _
  simp [ioArgs, Std.ExtDHashMap.get?_insert, Ne.symm h1, Ne.symm h10, Ne.symm h11]

private theorem args_set (s : MState) (p n ra : BitVec 64) :
    (ioArgs s p n ra).regs.get? Register.x10 = some p ∧
      (ioArgs s p n ra).regs.get? Register.x11 = some n ∧
      (ioArgs s p n ra).regs.get? Register.x1 = some ra := by
  simp [ioArgs, Std.ExtDHashMap.get?_insert]

private theorem args_output (s : MState) (p n ra : BitVec 64) :
    (ioArgs s p n ra).regs.get? Register.zkvm_output_rev = s.regs.get? Register.zkvm_output_rev := by
  simp [ioArgs, Std.ExtDHashMap.get?_insert]

private theorem return_output (s : MState) (ra : BitVec 64) :
    (ioReturned s ra).regs.get? Register.zkvm_output_rev = s.regs.get? Register.zkvm_output_rev := by
  simp [ioReturned, Std.ExtDHashMap.get?_insert]

/-- Two legal calls need no output-size sum in a `size_t`, and the second
slice retains its access and initialization premises after the first call. -/
theorem write_output_twice_appends_in_order (s : MState)
    (p q n m ra rb : BitVec 64) (old : List (BitVec 8))
    (stored : s.regs.get? Register.zkvm_output_rev = some old)
    (bytes more : Nat → BitVec 8)
    (first : IoReadableSlice s p n.toNat bytes) (second : IoReadableSlice s q m.toNat more) :
    ∃ (mid final : MState),
      (zkvm_write_output ()).run (ioArgs s p n ra) = .ok () mid ∧
      (zkvm_write_output ()).run (ioArgs mid q m rb) = .ok () final ∧
      final.mem = s.mem ∧
      (final.regs.get? Register.zkvm_halt = s.regs.get? Register.zkvm_halt) ∧
      (outputRev final).reverse =
        old.reverse ++ (List.range n.toNat).map bytes ++ (List.range m.toNat).map more := by
  let call1 := ioArgs s p n ra
  let out1 := reversedPrefix bytes n.toNat old
  let mid := ioReturned (ioSetOutput call1 out1) ra
  let call2 := ioArgs mid q m rb
  let out2 := reversedPrefix more m.toNat out1
  let final := ioReturned (ioSetOutput call2 out2) rb
  have abi1 := args_set s p n ra
  have abi2 := args_set mid q m rb
  have gotOut1 : call1.regs.get? Register.zkvm_output_rev = some old := by
    change (ioArgs s p n ra).regs.get? _ = _
    rwa [args_output]
  have gotOut2 : call2.regs.get? Register.zkvm_output_rev = some out1 := by
    change (ioArgs (ioReturned (ioSetOutput call1 out1) ra) q m rb).regs.get? _ = _
    rw [args_output, return_output]
    exact Std.ExtDHashMap.get?_insert_self
  have controls1 : IoSameControls s call1 := sameControls_args s p n ra
  have controls2 : IoSameControls s call2 := sameControls_trans controls1
    (sameControls_trans (sameControls_output call1 out1)
      (sameControls_trans (sameControls_return (ioSetOutput call1 out1) ra) (sameControls_args mid q m rb)))
  refine ⟨mid, final, ?_, ?_, rfl, ?_, ?_⟩
  · exact write_output_appends_exactly call1 p n ra abi1.1 abi1.2.1 abi1.2.2
      old gotOut1 bytes (slice_preserved first controls1 rfl)
  · exact write_output_appends_exactly call2 q m rb abi2.1 abi2.2.1 abi2.2.2
      out1 gotOut2 more (slice_preserved second controls2 rfl)
  · have controls := sameControls_trans controls2
      (sameControls_trans (sameControls_output call2 out2) (sameControls_return (ioSetOutput call2 out2) rb))
    exact (controls Register.zkvm_halt (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).symm
  · have storedFinal : final.regs.get? Register.zkvm_output_rev = some out2 := by
      change (ioReturned (ioSetOutput call2 out2) rb).regs.get? _ = _
      rw [return_output]
      exact Std.ExtDHashMap.get?_insert_self
    simp [outputRev, regOr, storedFinal, out2, out1, reversedPrefix, List.reverse_append]

/-- The fixture's RV64 structs have size 40 and result members at offsets 8
and 24. The disjoint storage intervals of the distinct live objects imply
separation of all four member cells. -/
theorem io_result_object_cells_separate (base other : Nat)
    (objects : base + 40 ≤ other ∨ other + 40 ≤ base) :
    base + 8 + 8 ≤ base + 24 ∧ other + 8 + 8 ≤ other + 24 ∧
      ∀ a, (InRange (base + 8) 8 a ∨ InRange (base + 24) 8 a) →
        ¬ InRange (other + 8) 8 a ∧ ¬ InRange (other + 24) 8 a := by
  refine ⟨by omega, by omega, ?_⟩
  unfold InRange
  intro a inside
  omega

set_option maxHeartbeats 800000 in
/-- Both calls observe the same installed input metadata. The first call
preserves the second call's RAM permissions, and the second leaves the first
call's cells untouched whenever the two C objects are separate. -/
theorem read_input_twice_preserves_first (s : MState) (p n q m ra rb size : BitVec 64)
    (profile : zkvm_memory_profile)
    (installed : s.regs.get? Register.zkvm_profile = some profile)
    (inputSize : s.regs.get? Register.zkvm_input_size = some size)
    (wp : IoWritableCell s p) (wn : IoWritableCell s n)
    (wq : IoWritableCell s q) (wm : IoWritableCell s m)
    (first : p.toNat + 8 ≤ n.toNat ∨ n.toNat + 8 ≤ p.toNat)
    (second : q.toNat + 8 ≤ m.toNat ∨ m.toNat + 8 ≤ q.toNat)
    (cross : ∀ a, (InRange p.toNat 8 a ∨ InRange n.toNat 8 a) →
      ¬ InRange q.toNat 8 a ∧ ¬ InRange m.toNat 8 a) :
    ∃ (mid final : MState),
      (zkvm_read_input ()).run (ioArgs s p n ra) = .ok () mid ∧
      (zkvm_read_input ()).run (ioArgs mid q m rb) = .ok () final ∧
      final.regs.get? Register.zkvm_output_rev = s.regs.get? Register.zkvm_output_rev ∧
      ∀ a : Nat, final.mem[a]? =
        if p.toNat ≤ a ∧ a < p.toNat + 8 then some (byteOfWord profile.input.base (a - p.toNat))
        else if n.toNat ≤ a ∧ a < n.toNat + 8 then some (byteOfWord size (a - n.toNat))
        else if q.toNat ≤ a ∧ a < q.toNat + 8 then some (byteOfWord profile.input.base (a - q.toNat))
        else if m.toNat ≤ a ∧ a < m.toNat + 8 then some (byteOfWord size (a - m.toNat))
        else s.mem[a]? := by
  let call1 := ioArgs s p n ra
  have abi1 := args_set s p n ra
  have controls1 : IoSameControls s call1 := sameControls_args s p n ra
  have profileFor (t : MState) (controls : IoSameControls s t) :
      t.regs.get? Register.zkvm_profile = some profile :=
    (controls Register.zkvm_profile (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).symm.trans installed
  have sizeFor (t : MState) (controls : IoSameControls s t) :
      t.regs.get? Register.zkvm_input_size = some size :=
    (controls Register.zkvm_input_size (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).symm.trans inputSize
  obtain ⟨mid, ran1, regs1, mem1⟩ := read_input_writes_disjoint_cells call1 p n ra size profile
    abi1.1 abi1.2.1 abi1.2.2 (profileFor call1 controls1) (sizeFor call1 controls1)
    (cell_preserved wp controls1) (cell_preserved wn controls1) first
  let call2 := ioArgs mid q m rb
  have abi2 := args_set mid q m rb
  have controls2 : IoSameControls s call2 := sameControls_trans controls1
    (sameControls_trans (sameControls_return call1 ra)
      (sameControls_trans (sameControls_of_regs regs1.symm) (sameControls_args mid q m rb)))
  obtain ⟨final, ran2, regs2, mem2⟩ := read_input_writes_disjoint_cells call2 q m rb size profile
    abi2.1 abi2.2.1 abi2.2.2 (profileFor call2 controls2) (sizeFor call2 controls2)
    (cell_preserved wq controls2) (cell_preserved wm controls2) second
  refine ⟨mid, final, ran1, ran2, ?_, ?_⟩
  · rw [regs2, return_output]
    change (ioArgs mid q m rb).regs.get? _ = _
    rw [args_output, regs1, return_output]
    exact args_output s p n ra
  · intro a
    have secondFrame : call2.mem[a]? = mid.mem[a]? := rfl
    specialize mem1 a
    rw [mem2 a, secondFrame, mem1]
    by_cases inP : InRange p.toNat 8 a
    · have h := cross a (.inl inP)
      simp only [InRange] at inP h
      simp [inP, h.1, h.2]
    · by_cases inN : InRange n.toNat 8 a
      · have h := cross a (.inr inN)
        simp only [InRange] at inP inN h
        simp [inP, inN, h.1, h.2]
      · simp only [InRange] at inP inN
        simp [inP, inN, call1, ioArgs]

/-- The native input installer reports success only for a fitting image and
leaves the exact byte count for all subsequent `read_input` calls. -/
theorem provide_input_records_fitting_size {len : Nat} (s t : MState)
    (input : Vector (BitVec 8) len) (profile : zkvm_memory_profile)
    (installed : s.regs.get? Register.zkvm_profile = some profile)
    (accepted : (zkvm_provide_input input).run s = .ok true t) :
    len ≤ profile.input.size.toNat ∧
      t.regs.get? Register.zkvm_input_size = some (BitVec.ofNat 64 len) := by
  have readProfile := readReg_ok (r := Register.zkvm_profile) s profile installed
  have verdict : (zkvm_provide_input input).run s = .ok true t := accepted
  simp only [zkvm_provide_input, EStateM.run_bind, readProfile, Sail.BitVec.toNatInt] at verdict
  split at verdict
  · simp at verdict
  · rename_i fits
    have bounded : len ≤ profile.input.size.toNat := by simpa using fits
    refine ⟨bounded, ?_⟩
    let count := to_bits_truncate (l := 64) (len : Int)
    have countNat : count = BitVec.ofNat 64 len := by
      apply BitVec.eq_of_toNat_eq
      simp [count, to_bits_truncate, get_slice_int,
        Nat.mod_mod_of_dvd _ (show 2 ^ 64 ∣ 2 ^ 65 by decide)]
    have inputLen : Vector.length input = len := rfl
    simp only [EStateM.run_bind, readProfile, inputLen] at verdict
    cases loaded : (zkvm_write_bytes profile.input.base input 0 (len : Int)).run s with
    | error err failed => simp [loaded] at verdict
    | ok _ _ =>
      simp only [loaded, EStateM.run_pure] at verdict
      cases verdict
      rw [← countNat]
      exact Std.ExtDHashMap.get?_insert_self

end ZkvmRef
