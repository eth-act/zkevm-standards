import ZkvmRef.Proofs.Run

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

theorem host_lookup_follows_first_address (table : List zkvm_host_binding) (pc : BitVec 64) :
    zkvm_host_lookup table pc = (table.find? (fun entry => entry.addr == pc)).map (·.func) := by
  induction table with
  | nil => rfl
  | cons binding rest ih =>
    cases hit : (binding.addr == pc) <;> simp [zkvm_host_lookup, List.find?, ih, hit]

private theorem host_at_reads_table (state : MState) (pc : BitVec 64)
    (table : List zkvm_host_binding)
    (stored : state.regs.get? Register.zkvm_host_table = some table) :
    (zkvm_host_at pc).run state = .ok (zkvm_host_lookup table pc) state := by
  unfold zkvm_host_at
  rw [EStateM.run_bind, read_register_value (r := Register.zkvm_host_table) state table stored]
  rfl

theorem reference_stub_dispatch_refines (state fetched : MState) (pc : BitVec 64)
    (table : List zkvm_host_binding) (binding : zkvm_library_fn) (word : BitVec 32)
    (running : state.regs.get? Register.zkvm_halt = some none)
    (storedPc : state.regs.get? Register.PC = some pc)
    (storedTable : state.regs.get? Register.zkvm_host_table = some table)
    (found : (table.find? (fun entry => entry.addr == pc)).map (·.func) = some binding)
    (aligned : Sail.BitVec.extractLsb pc 1 0 = 0#2)
    (executable : (vmem_read_addr (.Virtaddr pc) 4 (.InstructionFetch ()) false false false).run state =
      .ok (.Ok word) fetched) :
    (zkvm_step ()).run state = (zkvm_host_call binding).run fetched := by
  have lookup : (zkvm_host_at pc).run state = .ok (some binding) state := by
    rw [host_at_reads_table state pc table storedTable, host_lookup_follows_first_address, found]
  have pureUnit : (pure () : SailM Unit).run state = .ok () state := rfl
  unfold zkvm_step
  simp only [EStateM.run_bind,
    read_register_value (r := Register.zkvm_halt) state none running, pureUnit,
    read_register_value (r := Register.PC) state pc storedPc, lookup, aligned,
    bne_iff_ne, ne_eq, not_true_eq_false, if_false, executable]

/-- When the pinned instruction fetch denies access, binding metadata cannot
authorize a host call. The normal instruction path receives the fetch state. -/
theorem failed_stub_fetch_uses_instruction_step (state fetched : MState) (pc : BitVec 64)
    (table : List zkvm_host_binding) (binding : zkvm_library_fn) (reason : ExecutionResult)
    (running : state.regs.get? Register.zkvm_halt = some none)
    (storedPc : state.regs.get? Register.PC = some pc)
    (storedTable : state.regs.get? Register.zkvm_host_table = some table)
    (found : (table.find? (fun entry => entry.addr == pc)).map (·.func) = some binding)
    (aligned : Sail.BitVec.extractLsb pc 1 0 = 0#2)
    (denied : (vmem_read_addr (.Virtaddr pc) 4 (.InstructionFetch ()) false false false).run state =
      .ok (.Err reason) fetched) :
    (zkvm_step ()).run state = (zkvm_instruction_step ()).run fetched := by
  have lookup : (zkvm_host_at pc).run state = .ok (some binding) state := by
    rw [host_at_reads_table state pc table storedTable, host_lookup_follows_first_address, found]
  have pureUnit : (pure () : SailM Unit).run state = .ok () state := rfl
  unfold zkvm_step
  simp only [EStateM.run_bind,
    read_register_value (r := Register.zkvm_halt) state none running, pureUnit,
    read_register_value (r := Register.PC) state pc storedPc, lookup, aligned,
    bne_iff_ne, ne_eq, not_true_eq_false, if_false, denied]

/-- Binding metadata cannot bypass the instruction alignment check. -/
theorem misaligned_stub_uses_instruction_step (state : MState) (pc : BitVec 64)
    (table : List zkvm_host_binding)
    (running : state.regs.get? Register.zkvm_halt = some none)
    (storedPc : state.regs.get? Register.PC = some pc)
    (storedTable : state.regs.get? Register.zkvm_host_table = some table)
    (misaligned : Sail.BitVec.extractLsb pc 1 0 ≠ 0#2) :
    (zkvm_step ()).run state = (zkvm_instruction_step ()).run state := by
  have pureUnit : (pure () : SailM Unit).run state = .ok () state := rfl
  unfold zkvm_step
  simp only [EStateM.run_bind, pureUnit,
    read_register_value (r := Register.zkvm_halt) state none running,
    read_register_value (r := Register.PC) state pc storedPc,
    host_at_reads_table state pc table storedTable, bne_iff_ne]
  cases zkvm_host_lookup table pc with
  | none => rfl
  | some binding => simp only [EStateM.run_bind,
      read_register_value (r := Register.PC) state pc storedPc, if_pos misaligned]

/-- The private exit is an actual zkVM step, not a RISC-V return or an
instruction executed at the guest's former `main` return address. Once
that step is reached, extra fuel cannot change the exit code or output. -/
theorem private_exit_slot_step (state fetched : MState) (pc a0 : BitVec 64)
    (table : List zkvm_host_binding) (binding : zkvm_library_fn) (word : BitVec 32)
    (running : state.regs.get? Register.zkvm_halt = some none)
    (storedPc : state.regs.get? Register.PC = some pc)
    (storedTable : state.regs.get? Register.zkvm_host_table = some table)
    (found : (table.find? (fun entry => entry.addr == pc)).map (·.func) = some binding)
    (aligned : Sail.BitVec.extractLsb pc 1 0 = 0#2)
    (executable : (vmem_read_addr (.Virtaddr pc) 4 (.InstructionFetch ()) false false false).run state =
      .ok (.Ok word) fetched)
    (kind : binding.kind = .ZKVM_REF_EXIT)
    (stillRunning : fetched.regs.get? Register.zkvm_halt = some none)
    (readArg : (rX (.Regno 10)).run fetched = .ok a0 fetched) :
    let code := a0.truncate 32
    let halted := if code = 0 then zkvm_outcome.ZKVM_Success () else zkvm_outcome.ZKVM_Failure code
    let final := {fetched with regs := fetched.regs.insert Register.zkvm_halt (some halted)}
    step state = .ok final ∧
      ∀ fuel, runFinal (fuel + 1) state = (⟨.ofHalt halted, output fetched⟩, final) := by
  intro code halted final
  have dispatch := reference_stub_dispatch_refines state fetched pc table binding word
    running storedPc storedTable found aligned executable
  have call : runM (zkvm_step ()) state = runM (zkvm_ref_exit ()) fetched := by
    unfold runM
    rw [dispatch]
    simp only [zkvm_host_call, kind]
  have exits : step state = .ok final := by
    unfold step
    rw [call, private_exit_hook_halts fetched a0 readArg stillRunning]
    rfl
  refine ⟨exits, fun fuel => ?_⟩
  have notHalted : haltOf state = none := by simp only [haltOf, regOr, running]
  have didHalt : haltOf final = some halted := by
    simp only [final, haltOf, regOr, Std.ExtDHashMap.get?_insert_self]
  have different : (Register.zkvm_halt == Register.zkvm_output_rev) = false := rfl
  have sameOutput : output final = output fetched := by
    simp only [output, outputRev, regOr, final, Std.ExtDHashMap.get?_insert,
      different, Bool.false_eq_true, dite_false]
  cases fuel <;> simp only [runFinal, notHalted, exits, didHalt, sameOutput]

private theorem saved_exit_move (state : MState) (code : BitVec 64)
    (saved : state.regs.get? Register.x18 = some code) :
    (execute_ITYPE 0 (.Regidx 18) (.Regidx 10) .ADDI).run state =
      .ok RETIRE_SUCCESS {state with regs := state.regs.insert Register.x10 code} := by
  have source : (rX_bits (.Regidx 18)).run state = .ok code state := by
    change (readReg Register.x18 >>= fun v => pure (regval_from_reg v)).run state = _
    rw [EStateM.run_bind, read_register_value state code saved]
    rfl
  have store : (wX_bits (.Regidx 10) code).run state =
      .ok () {state with regs := state.regs.insert Register.x10 code} := rfl
  have arg : code + sign_extend (m := 64) (0 : BitVec 12) = code := by
    rw [show (sign_extend (m := 64) (0 : BitVec 12)) = 0#64 from rfl, BitVec.add_zero]
  unfold execute_ITYPE
  simp only [EStateM.run_bind, source, EStateM.run_pure]
  rw [arg, store]

/-- In the linked priority fixture the restore word is `addi a0,s2,0`.
The decoder reads the landing-pad extension control before checking the
opcode. The move then overwrites `a0` irrespective of the finalizer's value. -/
theorem crt_restore_saved_exit (state : MState) (code : BitVec 64)
    (saved : state.regs.get? Register.x18 = some code)
    (landing : (currentlyEnabled .Ext_Zicfilp).run state = .ok false state) :
    (do execute (← encdec_backwards 0x00090513#32)).run state =
      .ok RETIRE_SUCCESS {state with regs := state.regs.insert Register.x10 code} := by
  have decoded : (encdec_backwards 0x00090513#32).run state =
      .ok (.ITYPE (0, .Regidx 18, .Regidx 10, .ADDI)) state := by
    unfold encdec_backwards
    rw [EStateM.run_bind, EStateM.run_bind, landing]
    rfl
  rw [EStateM.run_bind, decoded]
  exact saved_exit_move state code saved

end ZkvmRef
