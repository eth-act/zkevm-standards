import ZkvmRef.Proofs.Runtime

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef.Crt

inductive Phase where
  | preinit | init | main | finalize | registered | fini
  deriving DecidableEq, BEq, Repr

/-- Words from the linked priority fixture (RV64IM, GCC 14.2.0, GNU ld 2.44).
The X and RX links have identical words and addresses. This is intentionally a
binary-specific certificate, not a claim about arbitrary compiler outputs. -/
private def crtWord (addr : Nat) : Option Nat :=
  let lookup (base : Nat) (words : Array Nat) :=
    if base ≤ addr && (addr - base) % 4 == 0 then words[(addr - base) / 4]? else none
  lookup 0x80001000 #[0x08100117, 0x00010113, 0x00002197, 0x7f818193, 0x3600006f] <|>
  lookup 0x800012a4 #[
    0x00003797, 0x56c7a783, 0x0c078063, 0xfff7879b, 0x02079793, 0xfe010113,
    0x0207d793, 0x00813823, 0x00179413, 0x00f40433, 0x00002717, 0xd4470713,
    0x00341413, 0x00913423, 0x01213023, 0x00113c23, 0x00050493, 0x00070913,
    0x00e40433, 0x00043683, 0x00040713, 0x06068263, 0x04048263, 0x01073603,
    0xfe840793, 0x02960c63, 0x00890e63, 0xfe843683, 0x00078713, 0x00078413,
    0xfe0692e3, 0xfe878413, 0xfcf916e3, 0x01813083, 0x01013403, 0x00813483,
    0x00013903, 0x02010113, 0x00008067, 0x00873503, 0x00073023, 0x000680e7,
    0x00040793, 0xfe878413, 0xf8f91ee3, 0xfd1ff06f, 0x00040793, 0xfe878413,
    0xf8f916e3, 0xfc1ff06f, 0x00008067] <|>
  lookup 0x80001370 #[
    0xfe010113, 0x00813823, 0x00913423, 0x00113c23, 0x01213023, 0x00001417,
    0xc7c40413, 0x00001497, 0xc7c48493, 0x00940a63, 0x00043783, 0x00840413,
    0x000780e7, 0xfe941ae3, 0x00001417, 0xc6040413, 0x00001497, 0xc6848493,
    0x00940a63, 0x00043783, 0x00840413, 0x000780e7, 0xfe941ae3, 0xda9ff0ef,
    0x00050913, 0x00001417, 0xc5440413, 0x00000513, 0x00001497, 0xc3848493,
    0xebdff0ef, 0x00940a63, 0xff843783, 0xff840413, 0x000780e7, 0xfe941ae3,
    0x00090513, 0xbfdfe0ef]

/-- On CRT text the generated active-hart execution retires the pinned word,
and no host slot shadows that instruction. `Path` separately requires the
generated zkVM wrapper edge. Guest bodies need no pinned instruction image. -/
def LinkedInstruction (s : MState) : Prop :=
  ∀ word, crtWord (pc s).toNat = some word →
    (∃ retired, (run_hart_active 0).run s =
      .ok (.Step_Execute (.Retire_Success (), BitVec.ofNat 32 word)) retired) ∧
      (hostTable s).any (fun binding => binding.addr == pc s) = false

private def stackTop : Nat := 0x88101000

inductive Event where
  | enter (body sp gp : Nat)
  | call (phase : Phase) (target : Nat)
  | mainReturned (value : BitVec 64)
  | restore (oldArg saved newArg : BitVec 64)
  deriving DecidableEq, BEq, Repr

/-- Observe calls made by the CRT, not calls internal to a guest callback. These
are the call-instruction PCs, rather than the symbol addresses of the callees. -/
def eventsAt (before after : MState) : List Event :=
  let target := (pc after).toNat
  match (pc before).toNat with
  | 0x80001010 => [.enter target (xreg after 2).toNat (xreg after 3).toNat]
  | 0x800013a0 => [.call .preinit target]
  | 0x800013c4 => [.call .init target]
  | 0x800013cc => [.call .main target]
  | 0x800013d0 => [.mainReturned (xreg before 10)]
  | 0x800013e8 => [.call .finalize target]
  | 0x80001348 => [.call .registered target]
  | 0x800013f8 => [.call .fini target]
  | 0x80001400 => [.restore (xreg before 10) (xreg before 18) (xreg after 10)]
  | _ => []

/-- An exact prefix of the generated step machine, labelled by its CRT
events. A stuck step never contributes an edge and no edge can leave a
halted state. -/
inductive Path : Nat → MState → List Event → MState → Prop where
  | nil : Path 0 s [] s
  | cons (live : haltOf s = none) (edge : step s = .ok t) (word : LinkedInstruction s)
      (rest : Path n t calls u) : Path (n + 1) s (eventsAt s t ++ calls) u

theorem Path.append (first : Path m s xs t) (rest : Path n t ys u) :
    Path (m + n) s (xs ++ ys) u := by
  induction first with
  | nil => simpa using rest
  | @cons s t k xs v live edge word _ ih =>
    simpa only [List.append_assoc, Nat.succ_add] using Path.cons live edge word (ih rest)

theorem Path.runFinal_eq (path : Path n s calls t) (fuel : Nat) :
    runFinal (n + fuel) s = runFinal fuel t := by
  induction path with
  | nil => simp
  | @cons s t k xs u live edge _ _ ih =>
    simpa only [Nat.succ_add, runFinal, live, edge] using ih

theorem Path.unique (first : Path n s xs t) (second : Path n s ys u) :
    xs = ys ∧ t = u := by
  induction first generalizing ys u with
  | nil => cases second; exact ⟨rfl, rfl⟩
  | @cons s t n xs v _ edge _ _ ih =>
    cases second with
    | @cons _ w _ _ _ _ other _ rest =>
      have same : t = w := Except.ok.inj (edge.symm.trans other)
      subst w
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

structure Chunk (s : MState) (calls : List Event) where
  last : MState
  steps : Nat
  path : Path steps s calls last

private def Chunk.empty (s : MState) : Chunk s [] := ⟨s, 0, .nil⟩

private def Chunk.join (head : Chunk s xs) (tail : Chunk head.last ys) : Chunk s (xs ++ ys) :=
  ⟨tail.last, head.steps + tail.steps, head.path.append tail.path⟩

private def Chunk.cast (part : Chunk s xs) (eq : xs = ys) : Chunk s ys := eq ▸ part

@[simp] private theorem Chunk.cast_last (part : Chunk s xs) (eq : xs = ys) :
    (part.cast eq).last = part.last := by cases eq; rfl

private def Chunk.silent (head : Chunk s []) (tail : Chunk head.last ys) : Chunk s ys :=
  (head.join tail).cast (List.nil_append _)

private def admit (condition : Bool) (message : String) : Except String Unit :=
  unless condition do throw message

private def checkedInstruction (s : MState) : Except String (PLift (LinkedInstruction s)) := do
  match linked : crtWord (pc s).toNat with
  | none => return ⟨fun _ h => by rw [linked] at h; contradiction⟩
  | some word =>
    match actual : (run_hart_active 0).run s with
    | .ok (.Step_Execute (.Retire_Success (), inst)) retired =>
      if exactWord : inst = BitVec.ofNat 32 word then
        if noShadow : (hostTable s).any (fun b => b.addr == pc s) = false then
          return ⟨fun w h => by
            have eq : word = w := Option.some.inj (linked.symm.trans h)
            subst w
            exact ⟨⟨retired, exactWord ▸ actual⟩, noShadow⟩⟩
        else throw s!"host slot shadows CRT instruction at {(pc s).toNat}"
      else throw s!"different linked CRT instruction at {(pc s).toNat}"
    | _ => throw s!"CRT instruction did not retire at {(pc s).toNat}"

private def stepOnce (s : MState) (calls : List Event) : Except String (Chunk s calls) := do
  if live : haltOf s = none then
    let ⟨word⟩ ← checkedInstruction s
    match edge : step s with
    | .error msg => throw msg
    | .ok t =>
      if same : eventsAt s t = calls then
        return ⟨t, 1, by
          simpa only [List.append_nil, same] using Path.cons live edge word (.nil : Path 0 t [] t)⟩
      else throw s!"unexpected transfer at {(pc s).toNat} to {(pc t).toNat}"
  else throw s!"premature halt at {(pc s).toNat}"

private def instr (s : MState) (addr : Nat) (calls : List Event := []) : Except String (Chunk s calls) := do
  admit ((pc s).toNat == addr) s!"expected CRT PC {addr}, got {(pc s).toNat}"
  admit (crtWord addr).isSome s!"PC {addr} has no linked CRT word"
  stepOnce s calls

private def block (s : MState) : List Nat → Except String (Chunk s [])
  | [] => .ok (.empty s)
  | addr :: rest => do
    let head ← instr s addr
    return head.silent (← block head.last rest)

private def words (base count : Nat) : List Nat := (List.range count).map (base + 4 * ·)

private def regBase : Nat := 0x80003010
private def countAddr : Nat := 0x80004810
private def exitAddr : Nat := 0x80000000

private def frameRegs : List (Fin 32) :=
  [2, 3, 4, 8, 9] ++ (List.finRange 10).map fun i => ⟨18 + i.val, by omega⟩

private def sameBytes (a b : MState) (base : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => a.mem.get? (base + n) == b.mem.get? (base + n) && sameBytes a b base n

private def sameReg (a b : MState) (reg : Fin 32) : Bool :=
  match (rX (.Regno reg.val)).run a, (rX (.Regno reg.val)).run b with
  | .ok x _, .ok y _ => x == y
  | _, _ => false

private def sameFrame (entry result : MState) : Bool :=
  let sp := (xreg entry 2).toNat
  stackTop - 64 ≤ sp && sp ≤ stackTop && sp % 16 == 0 &&
    frameRegs.all (sameReg entry result) && sameBytes entry result sp (stackTop - sp)

/-- A callback body can take any actual machine path back to the link PC. It
may change caller-saved GPRs, public output and its own memory; the caller
stack, sp/gp/tp and all saved GPRs must survive. No callback may enter the CRT
controller (including reentrant `__cxa_finalize`) or private exit. -/
private def returnFrom (entry : MState) (resume : Nat) (s : MState) (fuel : Nat) :
    Except String (Chunk s []) := do
  if (pc s).toNat == resume then
    admit (sameFrame entry s) s!"callback did not preserve the ABI frame at {resume}"
    return .empty s
  else
    match fuel with
    | 0 => throw s!"callback did not return to {resume} within its budget"
    | fuel + 1 =>
      admit ((crtWord (pc s).toNat).isNone && (pc s).toNat != exitAddr)
        s!"callback entered a CRT or exit instruction at {(pc s).toNat}"
      let chunk ← stepOnce s []
      return chunk.silent (← returnFrom entry resume chunk.last fuel)
termination_by structural fuel

private def call (s : MState) (atPC : Nat) (phase : Phase) (target fuel : Nat) :
    Except String (Chunk s [.call phase target]) := do
  let jump ← instr s atPC [.call phase target]
  admit ((xreg jump.last 1).toNat == atPC + 4 && target != atPC + 4)
    s!"wrong callback link at {atPC}"
  return (jump.join (← returnFrom jump.last (atPC + 4) jump.last fuel)).cast (List.append_nil _)

private def walkArray (phase : Phase) (descending : Bool) (loopPC fuel limit : Nat)
    (s : MState) (cursor : Nat) :
    (targets : List Nat) → Except String (Chunk s (targets.map (.call phase ·)))
  | [] => do
    admit (cursor == limit && (xreg s 8).toNat == limit)
      s!"CRT array did not finish at endpoint {limit}"
    return .empty s
  | target :: rest => do
    let addr := if descending then cursor - 8 else cursor
    let next := if descending then addr else cursor + 8
    admit ((xreg s 8).toNat == cursor && (xreg s 9).toNat == limit && readLE s addr 8 == some target)
      s!"CRT array cursor or linked slot changed at {addr}"
    let load ← block s [loopPC, loopPC + 4]
    admit ((xreg load.last 8).toNat == next && (xreg load.last 15).toNat == target)
      s!"CRT array read the wrong slot or advanced incorrectly at {addr}"
    let cb ← call load.last (loopPC + 8) phase target fuel
    let branch ← instr cb.last (loopPC + 12)
    let tail ← walkArray phase descending loopPC fuel limit branch.last next rest
    return load.silent (cb.join (branch.silent tail))

private structure Slot where
  addr : Nat
  target : Nat
  arg : Nat

private def Slot.calls (slots : List Slot) : List Event :=
  slots.filterMap fun slot => if slot.target == 0 then none else some (.call .registered slot.target)

private def required (value : Option α) (message : String) : Except String α :=
  value.elim (.error message) .ok

private def table (s : MState) (base width n : Nat) : Except String (List Nat) :=
  (List.range n).mapM fun i =>
    required (readLE s (base + i * width) width) s!"missing table entry {i} at {base}"

private def slots (s : MState) (count : Nat) : Except String (List Slot) :=
  (List.range count).mapM fun i => do
    let addr := regBase + i * 24
    return ⟨addr, ← required (readLE s addr 8) "unwritten destructor pointer",
      ← required (readLE s (addr + 8) 8) "unwritten destructor argument"⟩

/-- One scan per registration slot, descending by 24 bytes. Null entries do
not call anything. A nonnull slot is cleared before calling; destructor bodies
must leave the registration table and count alone during the finalization pass. -/
private def finalizeSlots (fuel count : Nat) (s : MState) :
    (entries : List Slot) → Except String (Chunk s (Slot.calls entries))
  | [] => .ok (.empty s)
  | slot :: rest => do
    admit ((xreg s 8).toNat == slot.addr && (xreg s 9).toNat == 0 &&
      (xreg s 18).toNat == regBase && readLE s slot.addr 8 == some slot.target)
      s!"CRT registration cursor or pointer changed at {slot.addr}"
    let head ← block s [0x800012f0, 0x800012f4, 0x800012f8]
    admit ((xreg head.last 13).toNat == slot.target) s!"CRT loaded the wrong registration at {slot.addr}"
    if empty : slot.target == 0 then
      let skip ← block head.last ([0x8000135c, 0x80001360, 0x80001364] ++
        if rest.isEmpty then [0x80001368] else [])
      let tail ← finalizeSlots fuel count skip.last rest
      return (head.silent (skip.silent tail)).cast (by
        simp only [Slot.calls, List.filterMap_cons, empty, if_true])
    else
      let clear ← block head.last [0x800012fc, 0x80001340, 0x80001344]
      admit ((xreg clear.last 10).toNat == slot.arg && readLE clear.last slot.addr 8 == some 0)
        s!"registration at {slot.addr} was not cleared before its call, or passed the wrong argument"
      let cb ← call clear.last 0x80001348 .registered slot.target fuel
      admit (sameBytes cb.last clear.last regBase (count * 24) &&
        readLE cb.last countAddr 4 == some count) "registered destructor changed the registration table"
      let branch ← block cb.last ([0x8000134c, 0x80001350, 0x80001354] ++
        if rest.isEmpty then [0x80001358] else [])
      let tail ← finalizeSlots fuel count branch.last rest
      return (head.silent (clear.silent (cb.join (branch.silent tail)))).cast (by
        simp only [Slot.calls, List.filterMap_cons, empty, Bool.false_eq_true, if_false]
        rfl)

private def finalization (s : MState) (fuel count : Nat) (entries : List Slot) :
    Except String (Chunk s (.call .finalize 0x800012a4 :: Slot.calls entries)) := do
  let jump ← instr s 0x800013e8 [.call .finalize 0x800012a4]
  admit ((xreg jump.last 1).toNat == 0x800013ec && xreg jump.last 10 == 0)
    "CRT did not call __cxa_finalize(0) with the linked return address"
  let test ← block jump.last (words 0x800012a4 3)
  let setup ← block test.last (if entries.isEmpty then [] else words 0x800012b0 16)
  let scan ← finalizeSlots fuel count setup.last entries
  let epilogue ← block scan.last (if entries.isEmpty then [0x8000136c] else words 0x80001328 6)
  admit ((pc epilogue.last).toNat == 0x800013ec && sameFrame jump.last epilogue.last)
    "__cxa_finalize did not restore the caller frame and return"
  return jump.join (test.silent (setup.silent ((scan.join epilogue).cast (List.append_nil _))))

private def cHalt (a0 : BitVec 64) : zkvm_outcome :=
  let code := a0.truncate 32
  if code = 0 then .ZKVM_Success () else .ZKVM_Failure code

/- Discharge the local premises of the generated private-exit theorem; do not
   accept a halt merely because its observed code matches the expected one. -/
private def exitChunk (s : MState) (code : BitVec 64) :
    Except String { exit : Chunk s [] // haltOf exit.last = some (cHalt code) } := do
  match live : s.regs.get? Register.zkvm_halt, loc : s.regs.get? Register.PC,
      bindings : s.regs.get? Register.zkvm_host_table with
  | some none, some addr, some table =>
    if atExit : addr = 0x80000000#64 then
      match found : table.find? (fun b => b.addr == addr),
          fetched : (vmem_read_addr (.Virtaddr addr) 4 (.InstructionFetch ()) false false false).run s with
      | some binding, .ok (.Ok word) t =>
        match kind : binding.func.kind, live' : t.regs.get? Register.zkvm_halt,
            arg : t.regs.get? Register.x10 with
        | .ZKVM_REF_EXIT, some none, some value =>
          if rightArg : value = code then
            admit (word == 0x5a200013#32) "private exit slot has the wrong linked marker"
            have aligned : Sail.BitVec.extractLsb addr 1 0 = 0#2 := by rw [atExit]; rfl
            have argRead : (rX (.Regno 10)).run t = .ok code t := by
              change (readReg Register.x10 >>= fun v => pure (regval_from_reg v)).run t = _
              rw [EStateM.run_bind, read_register_value t value arg, rightArg]
              rfl
            have matched : (table.find? (fun b => b.addr == addr)).map (·.func) = some binding.func := by
              rw [found]
              rfl
            let final := {t with regs := t.regs.insert Register.zkvm_halt (some (cHalt code))}
            have edge : step s = .ok final :=
              (private_exit_slot_step s t addr code table binding.func word live loc bindings
                matched aligned fetched kind live' argRead).1
            have src : pc s = addr := by
              unfold pc runM
              rw [read_register_value s addr loc]
            have noEvent : eventsAt s final = [] := by simp [eventsAt, src, atExit]
            have running : haltOf s = none := by simp [haltOf, regOr, live]
            have linked : LinkedInstruction s := by
              intro w hw
              rw [src, atExit] at hw
              have empty : crtWord (0x80000000#64).toNat = none := rfl
              rw [empty] at hw
              contradiction
            return ⟨⟨final, 1, by
              simpa only [List.append_nil, noEvent] using
                Path.cons running edge linked (.nil : Path 0 final [] final)⟩,
              by simp [final, haltOf, regOr, Std.ExtDHashMap.get?_insert_self]⟩
          else throw "restored a0 does not contain main's result"
        | _, _, _ => throw "private-exit hook or argument unavailable"
      | _, _ => throw "private-exit slot was not both bound and executable"
    else throw "restored result did not reach the linked private exit"
  | _, _, _ => throw "missing private-exit dispatch state"

/-- The schedule is independent of the dynamic call trace: its inputs are
the linked forward arrays, the nonnull registration slots in insertion
order, and the linked fini array in memory order. -/
def schedule (pre init registered fini : List Nat) (code oldArg : BitVec 64) : List Event :=
  [.enter 0x80001370 stackTop 0x80003800] ++
  pre.map (.call .preinit ·) ++ init.map (.call .init ·) ++
  [.call .main 0x80001174, .mainReturned code, .call .finalize 0x800012a4] ++
  registered.reverse.map (.call .registered ·) ++ fini.reverse.map (.call .fini ·) ++
  [.restore oldArg code code]

private def zeroBss (s : MState) : Bool :=
  (readMem s 0x80003008 4).any (·.data.all (· == 0)) &&
    (readMem s regBase (256 * 24 + 4)).any (·.data.all (· == 0))

structure Certificate (initial : MState) where
  private mk ::
  preinitialize : List Nat
  initializers : List Nat
  registered : List Nat
  fini : List Nat
  mainResult : BitVec 64
  exitArgBeforeRestore : BitVec 64
  final : MState
  steps : Nat
  initializedBss : zeroBss initial = true
  execution : Path steps initial
    (schedule preinitialize initializers registered fini mainResult exitArgBeforeRestore) final
  exited : haltOf final = some (cHalt mainResult)

/-- Linked CRT sequence soundness for arbitrary certified initial states and
returning callback bodies, not just for a recorded guest run. The path has
one call per listed array/nonnull registration slot, in the indicated order;
repeated addresses in distinct slots still denote distinct calls. In every
sufficient budget, the terminal result is the saved C `int` of `main`. -/
theorem linked_crt_sequence {entry : MState} (checked : Certificate entry) (extra : Nat) :
    runFinal (checked.steps + extra) entry =
      (⟨Outcome.ofHalt (cHalt checked.mainResult), output checked.final⟩, checked.final) ∧
      ∀ trace last, Path checked.steps entry trace last →
        trace = schedule checked.preinitialize checked.initializers checked.registered
          checked.fini checked.mainResult checked.exitArgBeforeRestore ∧ last = checked.final := by
  refine ⟨?_, fun _ _ alternate => alternate.unique checked.execution⟩
  rw [checked.execution.runFinal_eq extra]
  cases extra <;> simp only [runFinal, checked.exited]

private theorem calls_reverse (entries : List Slot) :
    Slot.calls entries.reverse =
      (entries.filterMap (fun entry => if entry.target == 0 then none else some entry.target)).reverse.map
        (.call .registered ·) := by
  simp [Slot.calls, List.filterMap_reverse, List.map_filterMap]
  congr 2
  funext entry
  split <;> rfl

/-- Check only local instructions/frames on the generated machine. The
callback bodies do not have prescribed instruction traces or return values.
The exit is checked against the authenticated host slot and `main`'s saved
argument. The caller chooses a per-callback bound; no observed event list or
expected guest exit code is supplied to the checker. -/
def certify (initial : MState) (fuel : Nat) : Except String (Certificate initial) := do
  let ⟨bss⟩ ←
    if h : zeroBss initial = true then pure (PLift.up h)
    else throw "CRT BSS was not initialized by the loader"
  let pre ← table initial 0x80002000 8 1
  let init ← table initial 0x80002008 8 2
  let fini ← table initial 0x80002018 8 2
  let entry ← block initial (words 0x80001000 4)
  let jump ← instr entry.last 0x80001010 [.enter 0x80001370 stackTop 0x80003800]
  let start := entry.silent jump
  let setupPre ← block start.last (words 0x80001370 10)
  let preRun ← walkArray .preinit false 0x80001398 fuel 0x80002008 setupPre.last 0x80002000 pre
  let setupInit ← block preRun.last (words 0x800013a8 5)
  let initRun ← walkArray .init false 0x800013bc fuel 0x80002018 setupInit.last 0x80002008 init
  let mainRun ← call initRun.last 0x800013cc .main 0x80001174 fuel
  let code := xreg mainRun.last 10
  let saveCode ← instr mainRun.last 0x800013d0 [.mainReturned code]
  let saveRest ← block saveCode.last (words 0x800013d4 5)
  let save := (saveCode.join saveRest).cast (List.append_nil _)
  admit (xreg save.last 18 == code) "CRT did not save main's result"
  let some count := readLE save.last countAddr 4 | throw "unwritten registration count"
  admit (count ≤ 256) "registration count exceeds table capacity"
  let regs ← slots save.last count
  let fin ← finalization save.last fuel count regs.reverse
  let setupFini ← instr fin.last 0x800013ec
  let finiRun ← walkArray .fini true 0x800013f0 fuel 0x80002018 setupFini.last 0x80002028 fini.reverse
  let previousArg := xreg finiRun.last 10
  admit (xreg finiRun.last 18 == code) "finalization destroyed main's saved result"
  let restore ← instr finiRun.last 0x80001400 [.restore previousArg code code]
  let exitJump ← instr restore.last 0x80001404
  let ⟨exited, halted⟩ ← exitChunk exitJump.last code
  let steps := start.join (setupPre.silent (preRun.join (setupInit.silent (initRun.join
    (mainRun.join (save.join (fin.join (setupFini.silent (finiRun.join
      (restore.join (exitJump.silent exited)))))))))))
  let registered := regs.filterMap (fun entry => if entry.target == 0 then none else some entry.target)
  let proof : Chunk initial (schedule pre init registered fini code previousArg) :=
    steps.cast (by simp [schedule, registered, calls_reverse, List.append_assoc])
  return ⟨pre, init, registered, fini, code, previousArg, proof.last, proof.steps, bss, proof.path, by
    simpa [proof, steps, Chunk.silent, Chunk.join] using halted⟩

end ZkvmRef.Crt
