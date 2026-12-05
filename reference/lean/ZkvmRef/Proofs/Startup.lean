import ZkvmRef.Compliance

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

private def startFn : zkvm_library_fn :=
  { symbol := "_start", kind := .ZKVM_START, required := true }

private theorem bindings_filterMap (syms : List zkvm_symbol) (fs : List zkvm_library_fn) :
    zkvm_bindings syms fs = fs.filterMap (fun f =>
      (zkvm_symbol_value syms f.symbol).map fun addr => { addr := addr, func := f }) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [zkvm_bindings]
    cases h : zkvm_symbol_value syms f.symbol <;> simp [h, ih]

/-- The native model binds each required function at the value found in a symbol table
satisfying `StaticLibraryConforms`. This checks the model's parsed-symbol binding, not ELF
symbol linkage or missing-accelerator rejection. [LIB2][LIB3][LIB4] -/
theorem native_required_bindings (elf : zkvm_elf) (conforms : StaticLibraryConforms elf)
    (f : zkvm_library_fn) (declared : f ∈ zkvm_library) (required : f.required = true) :
    ∃ addr, zkvm_symbol_value elf.symbols f.symbol = some addr ∧
      { addr := addr, func := f } ∈ zkvm_bindings elf.symbols zkvm_library := by
  have listed : f.symbol ∈ requiredExports := by
    apply List.mem_map.mpr
    exact ⟨f, List.mem_filter.mpr ⟨declared, required⟩, rfl⟩
  obtain ⟨addr, found⟩ := conforms.1 f.symbol (List.mem_append_left _ listed)
  refine ⟨addr, found, ?_⟩
  rw [bindings_filterMap]
  exact List.mem_filterMap.mpr ⟨f, declared, by simp [found]⟩

/-- The catalog binds `_start` first. Even if another symbol has the same value, dispatch at
an ELF's conforming entry resolves `_start`. [LIB5][LIB6] -/
theorem native_entry_resolves_start (elf : zkvm_elf) (conforms : StaticLibraryConforms elf) :
    zkvm_host_lookup (zkvm_bindings elf.symbols zkvm_library) (BitVec.ofInt 64 elf.entry) =
      some { symbol := "_start", kind := .ZKVM_START, required := true } := by
  have found : zkvm_symbol_value elf.symbols "_start" = some (BitVec.ofInt 64 elf.entry) :=
    conforms.2
  change zkvm_host_lookup (zkvm_bindings elf.symbols (startFn :: zkvm_library.tail))
    (BitVec.ofInt 64 elf.entry) = some startFn
  rw [zkvm_bindings]
  simp [startFn, found, zkvm_host_lookup]

private def put (s : MState) (r : Register) (v : RegisterType r) : MState :=
  { s with regs := s.regs.insert r v }

private theorem get_put (s : MState) (r : Register) (v : RegisterType r) :
    (put s r v).regs.get? r = some v := by
  simp [put, Std.ExtDHashMap.get?_insert_self]

private theorem get_put_other {r w : Register} (different : (w == r) = false)
    (s : MState) (v : RegisterType w) : (put s w v).regs.get? r = s.regs.get? r := by
  simp only [put, Std.ExtDHashMap.get?_insert, different, Bool.false_eq_true, dite_false]

private theorem read_stored {r : Register} (s : MState) (v : RegisterType r)
    (stored : s.regs.get? r = some v) : (Sail.readReg r).run s = .ok v s := by
  unfold Sail.readReg PreSail.readReg
  rw [EStateM.run_bind, show (get : SailM MState).run s = .ok s s from rfl]
  simp only [stored]
  rfl

private theorem read_put (s : MState) (r : Register) (v : RegisterType r) :
    (Sail.readReg r).run (put s r v) = .ok v (put s r v) :=
  read_stored _ _ (get_put s r v)

private theorem write_state (s : MState) (r : Register) (v : RegisterType r) :
    (Sail.writeReg r v).run s = .ok () (put s r v) := rfl

private theorem run_pure_unit (s : MState) (x : Unit) :
    (pure x : SailM Unit).run s = .ok x s := rfl

private theorem write_ra (s : MState) (v : BitVec 64) :
    (wX (.Regno 1) v).run s = .ok () (put s Register.x1 v) := rfl

private theorem write_sp (s : MState) (v : BitVec 64) :
    (wX (.Regno 2) v).run s = .ok () (put s Register.x2 v) := rfl

private theorem read_a0 (s : MState) (v : BitVec 64)
    (stored : s.regs.get? Register.x10 = some v) :
    (rX (.Regno 10)).run s = .ok v s := by
  change ((Sail.readReg Register.x10 >>= fun x => pure (regval_from_reg x)).run s) = _
  rw [EStateM.run_bind, read_stored s v stored]
  rfl

private def setGp (s : MState) (gp : Option (BitVec 64)) : MState :=
  match gp with
  | some v => put s Register.x3 v
  | none => s

private theorem write_gp (s : MState) (v : BitVec 64) :
    (wX (.Regno 3) v).run s = .ok () (put s Register.x3 v) := rfl

private theorem step_at_start (s : MState) (entry : BitVec 64) (table : List zkvm_host_binding)
    (running : s.regs.get? Register.zkvm_halt = some none)
    (atEntry : s.regs.get? Register.PC = some entry)
    (_aligned : Sail.BitVec.extractLsb entry 1 0 = 0#2)
    (storedTable : s.regs.get? Register.zkvm_host_table = some table)
    (lookup : zkvm_host_lookup table entry = some startFn) :
    step s = (·.2) <$> runM (zkvm_start ()) s := by
  have dispatched : (zkvm_host_at entry).run s = .ok (some startFn) s := by
    unfold zkvm_host_at
    rw [EStateM.run_bind, read_stored (r := Register.zkvm_host_table) s table storedTable]
    change EStateM.Result.ok (zkvm_host_lookup table entry) s = _
    rw [lookup]
  unfold step runM zkvm_step
  have readPc := read_stored (r := Register.PC) s entry atEntry
  simp only [EStateM.run_bind, read_stored (r := Register.zkvm_halt) s none running,
    readPc, run_pure_unit]
  -- The aligned entry also follows this path when the target layer checks alignment first.
  first
  | rw [dispatched] <;> rfl
  | have notMisaligned : (Sail.BitVec.extractLsb entry 1 0 != 0#2) = false := by simp [_aligned]
    simp only [notMisaligned, Bool.false_eq_true, if_false, EStateM.run_bind, readPc, dispatched]
    rfl

/-- The first `_start` dispatch changes precisely `sp`, optional `gp`, `ra`, the started flag,
and the current and next PC. It does not initialize argument registers, alter memory, or run
instructions linked at `_start`. [LIB6][LIB7][LIB8][LIB9][LIB10] -/
theorem native_start_calls_main (s : MState) (entry mainAddr : BitVec 64)
    (p : zkvm_memory_profile) (gp : Option (BitVec 64)) (table : List zkvm_host_binding)
    (running : s.regs.get? Register.zkvm_halt = some none)
    (atEntry : s.regs.get? Register.PC = some entry)
    (aligned : Sail.BitVec.extractLsb entry 1 0 = 0#2)
    (storedTable : s.regs.get? Register.zkvm_host_table = some table)
    (lookup : zkvm_host_lookup table entry =
      some { symbol := "_start", kind := .ZKVM_START, required := true })
    (fresh : s.regs.get? Register.zkvm_started = some false)
    (profile : s.regs.get? Register.zkvm_profile = some p)
    (storedGp : s.regs.get? Register.zkvm_gp = some gp)
    (storedMain : s.regs.get? Register.zkvm_main = some mainAddr) :
    let withSp := put s Register.x2 (p.stack.base + p.stack.size)
    let withRa := put (setGp withSp gp) Register.x1 entry
    let started := put withRa Register.zkvm_started true
    step s = .ok (put (put started Register.nextPC mainAddr) Register.PC mainAddr) := by
  intro withSp withRa started
  rw [step_at_start s entry table running atEntry aligned storedTable lookup]
  have gotGp : withSp.regs.get? Register.zkvm_gp = some gp := by
    simpa only [withSp, get_put_other (by rfl : (Register.x2 == Register.zkvm_gp) = false)]
      using storedGp
  have gotPc : (setGp withSp gp).regs.get? Register.PC = some entry := by
    cases gp <;>
      simpa only [setGp, withSp,
        get_put_other (by rfl : (Register.x2 == Register.PC) = false),
        get_put_other (by rfl : (Register.x3 == Register.PC) = false)] using atEntry
  have gotMain : started.regs.get? Register.zkvm_main = some mainAddr := by
    cases gp <;>
      simpa only [started, withRa, withSp, setGp,
        get_put_other (by rfl : (Register.zkvm_started == Register.zkvm_main) = false),
        get_put_other (by rfl : (Register.x1 == Register.zkvm_main) = false),
        get_put_other (by rfl : (Register.x2 == Register.zkvm_main) = false),
        get_put_other (by rfl : (Register.x3 == Register.zkvm_main) = false)] using storedMain
  unfold runM zkvm_start
  have freshRead := read_stored (r := Register.zkvm_started) s false fresh
  have profileRead := read_stored (r := Register.zkvm_profile) s p profile
  have gpRead := read_stored (r := Register.zkvm_gp) withSp gp gotGp
  have pcRead := read_stored (r := Register.PC) (setGp withSp gp) entry gotPc
  have mainRead := read_stored (r := Register.zkvm_main) started mainAddr gotMain
  have readNextPc (t : MState) (v : BitVec 64) := read_put t Register.nextPC v
  have readCurrentPc (t : MState) (v : BitVec 64) := read_put t Register.PC v
  cases gp <;>
    dsimp only [started, withRa, withSp, setGp] at gpRead pcRead mainRead <;>
    simp only [EStateM.run_bind, freshRead, Bool.false_eq_true, if_false,
      profileRead, write_sp, gpRead, run_pure_unit, write_gp, pcRead, write_ra, write_state,
      mainRead, set_next_pc, tick_pc, readNextPc, readCurrentPc] <;> rfl

/-- If execution of `main` returns to the bound `_start`, its second dispatch halts using
only the low 32 bits of `a0`, without a return jump or changes outside the halt register.
This does not assert that arbitrary callers or a guest CRT ever return here. [LIB8][TER12] -/
theorem native_start_halts_on_return (s : MState) (entry a0 : BitVec 64)
    (table : List zkvm_host_binding) (fuel : Nat)
    (running : s.regs.get? Register.zkvm_halt = some none)
    (atEntry : s.regs.get? Register.PC = some entry)
    (aligned : Sail.BitVec.extractLsb entry 1 0 = 0#2)
    (storedTable : s.regs.get? Register.zkvm_host_table = some table)
    (lookup : zkvm_host_lookup table entry =
      some { symbol := "_start", kind := .ZKVM_START, required := true })
    (started : s.regs.get? Register.zkvm_started = some true)
    (returned : s.regs.get? Register.x10 = some a0) :
    let code := a0.truncate 32
    let outcome := if code = 0 then zkvm_outcome.ZKVM_Success () else .ZKVM_Failure code
    let final := put s Register.zkvm_halt (some outcome)
    step s = .ok final ∧
      runFinal (fuel + 1) s = (⟨.ofHalt outcome, output s⟩, final) := by
  intro code outcome final
  have guestExit : step s = .ok final := by
    rw [step_at_start s entry table running atEntry aligned storedTable lookup]
    unfold runM zkvm_start
    simp only [EStateM.run_bind, read_stored (r := Register.zkvm_started) s true started,
      if_true, read_a0 s a0 returned]
    have lowBits : Sail.BitVec.extractLsb a0 31 0 = code := by
      apply BitVec.eq_of_toNat_eq
      simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', code, BitVec.toNat_setWidth]
    rw [lowBits]
    have zero : (zeros : BitVec 32) = 0 := rfl
    have exit : zkvm_exit code = zkvm_halt_with outcome := by
      simp [zkvm_exit, outcome, zero]
    rw [exit]
    simp only [zkvm_halt_with, EStateM.run_bind, read_stored (r := Register.zkvm_halt) s none running,
      write_state]
    rfl
  have hRunning : haltOf s = none := by simp only [haltOf, regOr, running]
  have hFinal : haltOf final = some outcome := by
    simp only [haltOf, regOr, final, get_put]
  have sameOutput : output final = output s := by
    simp only [output, outputRev, regOr, final,
      get_put_other (by rfl : (Register.zkvm_halt == Register.zkvm_output_rev) = false)]
  refine ⟨guestExit, ?_⟩
  rw [show runFinal (fuel + 1) s = runFinal fuel final by simp only [runFinal, hRunning, guestExit]]
  cases fuel <;> simp only [runFinal, hFinal, sameOutput]

end ZkvmRef
