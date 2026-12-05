import ZkvmRef.Proofs.Run

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

theorem temporary_pma_has_lowest_priority (regions : List PMA_Region) (extra : PMA_Region) :
    zkvm_append_pma regions extra = regions ++ [extra] := by
  induction regions with
  | nil => rfl
  | cons r rest ih => simp [zkvm_append_pma, ih]

theorem misaligned_pc_skips_data_access_decode (state : MState) (pc : BitVec 64)
    (pcInState : state.regs.get? Register.PC = some pc)
    (misaligned : Sail.BitVec.extractLsb pc 1 0 ≠ 0#2) :
    (zkvm_data_access ()).run state = .ok none state := by
  unfold zkvm_data_access
  rw [EStateM.run_bind, read_register_value (r := Register.PC) state pc pcInState]
  simp only [bne_iff_ne, if_pos misaligned]
  rfl

theorem jump_to_halfword_traps (state : MState) (target : BitVec 64)
    (even : Sail.BitVec.access target 0 = 0#1)
    (halfword : Sail.BitVec.access target 1 = 1#1)
    (uncompressed : (currentlyEnabled .Ext_Zca).run state = .ok false state) :
    (jump_to target).run state =
      (memory_exception (.Virtaddr target) (.E_Fetch_Addr_Align ())).run state := by
  have trueBit : bit_to_bool 1#1 = true := rfl
  simp [jump_to, ext_control_check_pc, even, halfword, Sail.assert, PreSail.assert,
    SailME.run, PreSail.PreSailME.run, EStateM.run_bind, trueBit,
    LeanRV64DExecutable.Functions.not]
  rw [sail_run_lift_bind, uncompressed]
  simp only [if_true, sail_run_lift]
  cases (memory_exception (.Virtaddr target) (.E_Fetch_Addr_Align ())).run state <;> rfl

private theorem clearing_bit_zero (target : BitVec 64) :
    Sail.BitVec.access (Sail.BitVec.update target 0 0#1) 0 = 0#1 := by
  simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', Sail.BitVec.access]

private theorem clearing_bit_zero_preserves_bit_one (target : BitVec 64) :
    Sail.BitVec.access (Sail.BitVec.update target 0 0#1) 1 = Sail.BitVec.access target 1 := by
  simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', Sail.BitVec.access]

/-- A JALR whose target remains halfword-aligned after bit-zero clearing
returns the pinned Sail alignment exception without writing the link register. -/
theorem jalr_halfword_traps (state : MState) (imm : BitVec 12) (rs1 rd : regidx)
    (base next pc : BitVec 64) (privilege : Privilege)
    (landingDisabled : (currentlyEnabled .Ext_Zicfilp).run state = .ok false state)
    (uncompressed : (currentlyEnabled .Ext_Zca).run state = .ok false state)
    (baseRead : (rX_bits rs1).run state = .ok base state)
    (nextStored : state.regs.get? Register.nextPC = some next)
    (pcStored : state.regs.get? Register.PC = some pc)
    (privilegeStored : state.regs.get? Register.cur_privilege = some privilege)
    (halfword : Sail.BitVec.access (base + sign_extend imm) 1 = 1#1) :
    let target := Sail.BitVec.update (base + sign_extend imm) 0 0#1
    (execute_JALR imm rs1 rd).run state =
      .ok (.Trap (privilege, make_sync_exception (.E_Fetch_Addr_Align ()) target, pc)) state := by
  intro target
  have elp : (update_elp_state rs1).run state = .ok () state := by
    unfold update_elp_state
    rw [EStateM.run_bind, landingDisabled]
    rfl
  have jmp := jump_to_halfword_traps state target (clearing_bit_zero _)
    ((clearing_bit_zero_preserves_bit_one _).trans halfword) uncompressed
  unfold execute_JALR get_next_pc
  simp only [EStateM.run_bind, elp, read_register_value (r := Register.nextPC) state next nextStored, baseRead]
  rw [show (pure (base + sign_extend imm) : SailM (BitVec 64)).run state =
    .ok (base + sign_extend imm) state from rfl]
  dsimp only
  rw [jmp]
  unfold memory_exception trap bits_of_virtaddr
  simp only [EStateM.run_bind,
    read_register_value (r := Register.cur_privilege) state privilege privilegeStored,
    read_register_value (r := Register.PC) state pc pcStored]
  rfl

private def recordTargetFault (s : MState) : MState :=
  {s with regs := s.regs.insert Register.zkvm_halt (some (.ZKVM_Fault ()))}

/-- Without a decoded scalar access, the cutover wrapper calls the original
ISA step on the same state (no counter or temporary PMA update). A delivered
trap at the configured PC records a fault and makes no other update. -/
theorem cutover_nonscalar_trap_records_fault (s trapped : MState) (retired : Bool)
    (noScalar : (zkvm_data_access ()).run s = .ok none s)
    (delivered : (try_step 0 true).run s = .ok retired trapped)
    (trapPc : trapped.regs.get? Register.PC = some zkvm_trap_vector)
    (ready : trapped.regs.get? Register.zkvm_halt = some none) :
    (zkvm_instruction_step ()).run s = .ok () (recordTargetFault trapped) := by
  have noSeam : (pure none : SailM (Option PMA_Region)).run s = .ok none s := rfl
  have noUpdate : (pure () : SailM Unit).run trapped = .ok () trapped := rfl
  simp only [zkvm_instruction_step, EStateM.run_bind, noScalar, noSeam, delivered, noUpdate,
    read_register_value (r := Register.PC) trapped _ trapPc, beq_self_eq_true, if_true,
    zkvm_halt_with, read_register_value (r := Register.zkvm_halt) trapped none ready]
  rfl

/-- The native instruction path of the cutover dispatcher contributes a guest
fault to `runFinal`, not a model exception or budget result. -/
theorem cutover_nonscalar_trap_is_terminal (s trapped : MState) (pc : BitVec 64)
    (retired : Bool) (fuel : Nat)
    (entry : s.regs.get? Register.PC = some pc)
    (running : s.regs.get? Register.zkvm_halt = some none)
    (nativeFetch : (zkvm_host_at pc).run s = .ok none s)
    (noScalar : (zkvm_data_access ()).run s = .ok none s)
    (delivered : (try_step 0 true).run s = .ok retired trapped)
    (trapPc : trapped.regs.get? Register.PC = some zkvm_trap_vector)
    (ready : trapped.regs.get? Register.zkvm_halt = some none) :
    (runFinal (fuel + 1) s).1.outcome = .fault := by
  have fault := cutover_nonscalar_trap_records_fault s trapped retired noScalar delivered trapPc ready
  have stepped : step s = .ok (recordTargetFault trapped) := by
    unfold step runM zkvm_step
    simp only [EStateM.run_bind, read_register_value (r := Register.zkvm_halt) s none running,
      show (pure () : SailM Unit).run s = .ok () s from rfl,
      read_register_value (r := Register.PC) s pc entry, nativeFetch, fault]
    rfl
  have before : haltOf s = none := by simp [haltOf, regOr, running]
  have after : haltOf (recordTargetFault trapped) = some (.ZKVM_Fault ()) := by
    simp [haltOf, regOr, recordTargetFault, Std.ExtDHashMap.get?_insert_self]
  simp only [runFinal, before, stepped]
  cases fuel <;> simp only [runFinal, after, Outcome.ofHalt]

end ZkvmRef
