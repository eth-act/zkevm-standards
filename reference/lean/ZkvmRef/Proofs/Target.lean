import ZkvmRef.Run

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

private theorem target_read_reg {r : Register} (state : MState) (value : RegisterType r)
    (stored : state.regs.get? r = some value) :
    (Sail.readReg r).run state = .ok value state := by
  unfold Sail.readReg PreSail.readReg
  rw [EStateM.run_bind, show (get : SailM MState).run state = .ok state state from rfl]
  simp only [stored]
  rfl

private theorem target_lift {ε α : Type} (state : MState) (action : SailM α) :
    (liftM action : ExceptT ε SailM α).run.run state =
      match action.run state with
      | .ok a s => .ok (.ok a) s
      | .error e s => .error e s := by
  change (action >>= fun a => pure (Except.ok a)).run state = _
  rw [EStateM.run_bind]
  cases action.run state <;> rfl

private theorem target_lift_bind {ε α β : Type} (state : MState) (action : SailM α)
    (next : α → ExceptT ε SailM β) :
    ((liftM action >>= next).run).run state =
      match action.run state with
      | .ok a s => (next a).run.run s
      | .error e s => .error e s := by
  change ((liftM action : ExceptT ε SailM α).run >>= ExceptT.bindCont next).run state = _
  rw [EStateM.run_bind, target_lift]
  cases action.run state <;> rfl

/-- The six RV64I conditions, interpreting signed and unsigned operands separately. -/
def branchTaken (op : bop) (a b : BitVec 64) : Bool :=
  match op with
  | .BEQ => decide (a = b)
  | .BNE => decide (a ≠ b)
  | .BLT => decide (a.toInt < b.toInt)
  | .BGE => decide (b.toInt ≤ a.toInt)
  | .BLTU => decide (a.toNat < b.toNat)
  | .BGEU => decide (b.toNat ≤ a.toNat)

/-- An untaken branch does not evaluate its target, even when that target would fault. -/
theorem branch_uses_target_only_when_taken (s : MState) (op : bop) (imm : BitVec 13)
    (rs1 rs2 : regidx) (a b pc : BitVec 64)
    (left : (rX_bits rs1).run s = .ok a s) (right : (rX_bits rs2).run s = .ok b s)
    (pcStored : s.regs.get? Register.PC = some pc) :
    (execute_BTYPE imm rs2 rs1 op).run s =
      if branchTaken op a b then (jump_to (pc + sign_extend imm)).run s
      else .ok (.Retire_Success ()) s := by
  have pcRead := target_read_reg (r := Register.PC) s pc pcStored
  cases op <;>
    simp [execute_BTYPE, EStateM.run_bind, left, right, branchTaken,
      zopz0zI_s, zopz0zKzJ_s, zopz0zI_u, zopz0zKzJ_u, BitVec.toNatInt,
      RETIRE_SUCCESS, beq_iff_eq, bne_iff_ne] <;>
    split <;> first | rfl | simp only [EStateM.run_bind, pcRead]

theorem jump_to_halfword_traps (s : MState) (target : BitVec 64)
    (even : BitVec.access target 0 = 0#1) (halfword : BitVec.access target 1 = 1#1)
    (uncompressed : (currentlyEnabled .Ext_Zca).run s = .ok false s) :
    (jump_to target).run s =
      (memory_exception (.Virtaddr target) (.E_Fetch_Addr_Align ())).run s := by
  have trueBit : bit_to_bool 1#1 = true := rfl
  simp [jump_to, ext_control_check_pc, even, halfword, Sail.assert, PreSail.assert,
    SailME.run, PreSail.PreSailME.run, EStateM.run_bind, trueBit,
    LeanRV64DExecutable.Functions.not]
  rw [target_lift_bind, uncompressed]
  simp only [if_true, target_lift]
  cases (memory_exception (.Virtaddr target) (.E_Fetch_Addr_Align ())).run s <;> rfl

theorem jump_to_word_retires (s : MState) (target : BitVec 64)
    (even : BitVec.access target 0 = 0#1) (word : BitVec.access target 1 = 0#1)
    (uncompressed : (currentlyEnabled .Ext_Zca).run s = .ok false s) :
    (jump_to target).run s =
      .ok (.Retire_Success ()) {s with regs := s.regs.insert Register.nextPC target} := by
  have falseBit : bit_to_bool 0#1 = false := rfl
  simp [jump_to, ext_control_check_pc, even, word, Sail.assert, PreSail.assert,
    SailME.run, PreSail.PreSailME.run, EStateM.run_bind, falseBit, set_next_pc, RETIRE_SUCCESS]
  rw [target_lift_bind, uncompressed]
  rfl

theorem jalr_clears_bit_zero (target : BitVec 64) :
    BitVec.access (BitVec.update target 0 0#1) 0 = 0#1 ∧
    BitVec.access (BitVec.update target 0 0#1) 1 = BitVec.access target 1 := by
  simp [BitVec.update, BitVec.updateSubrange', BitVec.access]

private theorem alignment_exception (s : MState) (target pc : BitVec 64) (privilege : Privilege)
    (pcStored : s.regs.get? Register.PC = some pc)
    (privilegeStored : s.regs.get? Register.cur_privilege = some privilege) :
    (memory_exception (.Virtaddr target) (.E_Fetch_Addr_Align ())).run s =
      .ok (.Trap (privilege, make_sync_exception (.E_Fetch_Addr_Align ()) target, pc)) s := by
  unfold memory_exception trap bits_of_virtaddr
  simp only [EStateM.run_bind, target_read_reg (r := Register.cur_privilege) s privilege privilegeStored,
    target_read_reg (r := Register.PC) s pc pcStored]
  rfl

/-- In particular, a pre-mask residue of 3 remains misaligned after clearing bit zero. -/
theorem jalr_halfword_traps (s : MState) (imm : BitVec 12) (rs1 rd : regidx)
    (base next pc : BitVec 64) (privilege : Privilege)
    (landingDisabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (uncompressed : (currentlyEnabled .Ext_Zca).run s = .ok false s)
    (baseRead : (rX_bits rs1).run s = .ok base s)
    (nextStored : s.regs.get? Register.nextPC = some next)
    (pcStored : s.regs.get? Register.PC = some pc)
    (privilegeStored : s.regs.get? Register.cur_privilege = some privilege)
    (halfword : BitVec.access (base + sign_extend imm) 1 = 1#1) :
    let target := BitVec.update (base + sign_extend imm) 0 0#1
    (execute_JALR imm rs1 rd).run s =
      .ok (.Trap (privilege, make_sync_exception (.E_Fetch_Addr_Align ()) target, pc)) s := by
  intro target
  have elp : (update_elp_state rs1).run s = .ok () s := by
    unfold update_elp_state
    rw [EStateM.run_bind, landingDisabled]
    rfl
  have mask := jalr_clears_bit_zero (base + sign_extend (m := 64) imm)
  have jump := jump_to_halfword_traps s target mask.1 (mask.2.trans halfword) uncompressed
  unfold execute_JALR get_next_pc
  simp only [EStateM.run_bind, elp, target_read_reg (r := Register.nextPC) s next nextStored, baseRead]
  rw [show (pure (base + sign_extend imm) : SailM (BitVec 64)).run s =
    .ok (base + sign_extend imm) s from rfl]
  dsimp only
  rw [jump, alignment_exception _ _ _ _ pcStored privilegeStored]
  rfl

/-- The JAL link register is not written on a bad target. -/
theorem jal_halfword_traps (s : MState) (imm : BitVec 21) (rd : regidx)
    (next pc : BitVec 64) (privilege : Privilege)
    (uncompressed : (currentlyEnabled .Ext_Zca).run s = .ok false s)
    (nextStored : s.regs.get? Register.nextPC = some next)
    (pcStored : s.regs.get? Register.PC = some pc)
    (privilegeStored : s.regs.get? Register.cur_privilege = some privilege)
    (even : BitVec.access (pc + sign_extend imm) 0 = 0#1)
    (halfword : BitVec.access (pc + sign_extend imm) 1 = 1#1) :
    (execute_JAL imm rd).run s =
      .ok (.Trap (privilege, make_sync_exception (.E_Fetch_Addr_Align ()) (pc + sign_extend imm), pc)) s := by
  unfold execute_JAL get_next_pc
  simp only [EStateM.run_bind, target_read_reg (r := Register.nextPC) s next nextStored,
    target_read_reg (r := Register.PC) s pc pcStored]
  rw [jump_to_halfword_traps s _ even halfword uncompressed,
    alignment_exception _ _ _ _ pcStored privilegeStored]
  rfl

/-- Fetch checks the low two PC bits before translation or reading instruction bytes. -/
theorem fetch_misaligned (s : MState) (pc : BitVec 64)
    (pcStored : s.regs.get? Register.PC = some pc)
    (uncompressed : (currentlyEnabled .Ext_Zca).run s = .ok false s)
    (misaligned : BitVec.access pc 0 ≠ 0#1 ∨ BitVec.access pc 1 ≠ 0#1) :
    (fetch ()).run s = .ok (.F_Error (.E_Fetch_Addr_Align (), pc)) s := by
  have pcRead := target_read_reg (r := Register.PC) s pc pcStored
  have fetchCheck : ext_fetch_check_pc pc pc = none := rfl
  have bad : ((BitVec.access pc 0 != 0#1) || (BitVec.access pc 1 != 0#1)) = true := by
    simpa only [Bool.or_eq_true, bne_iff_ne] using misaligned
  simp only [fetch, show get_config_rvfi () = false from rfl, Bool.false_eq_true, if_false,
    SailME.run, PreSail.PreSailME.run, EStateM.run_bind, target_lift_bind, pcRead, fetchCheck,
    pure_bind, uncompressed, LeanRV64DExecutable.Functions.not, Bool.not_false, Bool.and_true,
    bad, if_true]
  rfl

/-- The pinned active-hart path carries a standard fetch exception into `try_step`. -/
theorem hart_active_fetch_failure (s : MState) (priv : Privilege) (address : BitVec 64)
    (exception : ExceptionType)
    (privStored : s.regs.get? Register.cur_privilege = some priv)
    (noInterrupt : (dispatchInterrupt priv).run s = .ok none s)
    (badFetch : (fetch ()).run s = .ok (.F_Error (exception, address)) s) :
    (run_hart_active 0).run s = .ok (.Step_Fetch_Failure (.Virtaddr address, exception)) s := by
  simp only [run_hart_active, SailME.run, PreSail.PreSailME.run, EStateM.run_bind, target_lift_bind,
    target_read_reg (r := Register.cur_privilege) s priv privStored, noInterrupt, pure_bind, badFetch]
  rfl

private def beforeFetch (s : MState) (increment : Bool) : MState :=
  {s with regs := s.regs.insert Register.minstret_increment increment}

private def withPC (s : MState) (pc : BitVec 64) : MState :=
  {s with regs := s.regs.insert Register.PC pc}

private theorem tick_pc_value (s : MState) (next : BitVec 64)
    (nextStored : s.regs.get? Register.nextPC = some next) :
    (tick_pc ()).run s = .ok () (withPC s next) := by
  have pcStored : (withPC s next).regs.get? Register.PC = some next := by
    simp only [withPC, Std.ExtDHashMap.get?_insert_self]
  unfold tick_pc
  simp only [EStateM.run_bind, target_read_reg (r := Register.nextPC) s next nextStored,
    show (Sail.writeReg Register.PC next).run s = .ok () (withPC s next) from rfl,
    target_read_reg (r := Register.PC) (withPC s next) next pcStored]
  rfl

/-- `try_step` handles a failing fetch, then commits the trap PC without retiring
an instruction. The handler's vector is a control-state premise, not a guest verdict. -/
theorem try_step_fetch_failure (s fetched trapped : MState) (priv : Privilege)
    (increment : Bool) (faultAddress vector : BitVec 64) (err : ExceptionType)
    (privStored : s.regs.get? Register.cur_privilege = some priv)
    (counterPermission : (should_inc_minstret priv).run s = .ok increment s)
    (active : (beforeFetch s increment).regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (fetchStep : (run_hart_active 0).run (beforeFetch s increment) =
      .ok (.Step_Fetch_Failure (.Virtaddr faultAddress, err)) fetched)
    (handler : (handle_exception faultAddress err).run fetched = .ok () trapped)
    (stillActive : trapped.regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (trapVector : trapped.regs.get? Register.nextPC = some vector)
    (counterStored : (withPC trapped vector).regs.get? Register.minstret_increment = some increment) :
    (try_step 0 true).run s = .ok false (withPC trapped vector) := by
  simp only [try_step, EStateM.run_bind,
    target_read_reg (r := Register.cur_privilege) s priv privStored, counterPermission,
    show (Sail.writeReg Register.minstret_increment increment).run s =
      .ok () (beforeFetch s increment) from rfl,
    target_read_reg (r := Register.hart_state) _ _ active, fetchStep, bits_of_virtaddr, handler,
    target_read_reg (r := Register.hart_state) _ _ stillActive, tick_pc_value _ _ trapVector,
    target_read_reg (r := Register.minstret_increment) _ _ counterStored]
  rfl

private def counted (s : MState) (previous : BitVec 64) (misaligned : Bool) : MState :=
  if misaligned then
    {s with regs := s.regs.insert Register.zkvm_misaligned_accesses (BitVec.addInt previous 1)}
  else s

private def trapHalt (s : MState) : MState :=
  {s with regs := s.regs.insert Register.zkvm_halt (some (.ZKVM_Fault ()))}

theorem misaligned_pc_skips_scalar_counter (s : MState) (pc : BitVec 64)
    (pcStored : s.regs.get? Register.PC = some pc)
    (misaligned : Sail.BitVec.extractLsb pc 1 0 ≠ 0#2) :
    (zkvm_misaligned_data_access ()).run s = .ok false s := by
  have bad : (Sail.BitVec.extractLsb pc 1 0 != 0#2) = true := bne_iff_ne.mpr misaligned
  simp only [zkvm_misaligned_data_access, EStateM.run_bind,
    target_read_reg (r := Register.PC) s pc pcStored, bad, if_true]
  rfl

/-- The wrapper increments the scalar counter exactly once, before the ISA
step, iff its independent scalar check returns true. The trap-vector PC
then produces a fault record, not another call or another data access. -/
theorem instruction_wrapper_halts_on_trap_vector (s t : MState) (previous : BitVec 64)
    (recognized retired : Bool)
    (scalar : (zkvm_misaligned_data_access ()).run s = .ok recognized s)
    (stored : s.regs.get? Register.zkvm_misaligned_accesses = some previous)
    (isa : (try_step 0 true).run (counted s previous recognized) = .ok retired t)
    (trapPc : t.regs.get? Register.PC = some zkvm_trap_vector)
    (running : t.regs.get? Register.zkvm_halt = some none) :
    (zkvm_instruction_step ()).run s = .ok () (trapHalt t) := by
  have writeCounter :
      (Sail.writeReg Register.zkvm_misaligned_accesses (BitVec.addInt previous 1)).run s =
        .ok () (counted s previous true) := rfl
  cases recognized <;> simp only [counted, if_true, Bool.false_eq_true, if_false] at isa writeCounter <;>
    simp only [zkvm_instruction_step, EStateM.run_bind, scalar, if_true, Bool.false_eq_true, if_false,
      show (pure () : SailM Unit).run s = .ok () s from rfl,
      target_read_reg (r := Register.zkvm_misaligned_accesses) s previous stored,
      writeCounter, isa, target_read_reg (r := Register.PC) t _ trapPc, beq_self_eq_true,
      zkvm_halt_with, target_read_reg (r := Register.zkvm_halt) t none running] <;> rfl

/-- The initial misaligned-PC path cannot dispatch a host binding. A successful
ISA trap delivery to the configured vector is a terminal guest fault. -/
theorem misaligned_pc_trap_is_terminal (s t : MState) (pc : BitVec 64) (previous : BitVec 64)
    (fuel : Nat)
    (pcStored : s.regs.get? Register.PC = some pc)
    (badPc : Sail.BitVec.extractLsb pc 1 0 ≠ 0#2)
    (running : s.regs.get? Register.zkvm_halt = some none)
    (stored : s.regs.get? Register.zkvm_misaligned_accesses = some previous)
    (delivered : (try_step 0 true).run s = .ok false t)
    (trapPc : t.regs.get? Register.PC = some zkvm_trap_vector)
    (preHalt : t.regs.get? Register.zkvm_halt = some none) :
    (runFinal (fuel + 1) s).1.outcome = .fault := by
  have wrapped := instruction_wrapper_halts_on_trap_vector s t previous false false
    (misaligned_pc_skips_scalar_counter s pc pcStored badPc) stored delivered trapPc preHalt
  have bad : (Sail.BitVec.extractLsb pc 1 0 != 0#2) = true := bne_iff_ne.mpr badPc
  have stepped : step s = .ok (trapHalt t) := by
    unfold step runM zkvm_step
    simp only [EStateM.run_bind, target_read_reg (r := Register.zkvm_halt) s none running,
      show (pure () : SailM Unit).run s = .ok () s from rfl,
      target_read_reg (r := Register.PC) s pc pcStored, bad, if_true, wrapped]
    rfl
  have before : haltOf s = none := by simp [haltOf, regOr, running]
  have after : haltOf (trapHalt t) = some (.ZKVM_Fault ()) := by
    simp [haltOf, regOr, trapHalt, Std.ExtDHashMap.get?_insert_self]
  simp only [runFinal, before, stepped]
  cases fuel <;> simp only [runFinal, after, Outcome.ofHalt]

private def counterFetch (pc : BitVec 64) : SailM (Sail.Result (BitVec 32) ExecutionResult) :=
  vmem_read_addr (.Virtaddr pc) 4 (.InstructionFetch ()) false false false

theorem scalar_counter_ignores_failed_fetch (s t : MState) (pc : BitVec 64)
    (pcStored : s.regs.get? Register.PC = some pc)
    (aligned : Sail.BitVec.extractLsb pc 1 0 = 0#2)
    (err : ExecutionResult)
    (fetched : (counterFetch pc).run s = .ok (.Err err) t) :
    (zkvm_misaligned_data_access ()).run s = .ok false t := by
  have pcRead := target_read_reg (r := Register.PC) s pc pcStored
  simp only [zkvm_misaligned_data_access, EStateM.run_bind, pcRead, aligned, bne_self_eq_false,
    Bool.false_eq_true, if_false, counterFetch] at fetched ⊢
  rw [fetched]
  rfl

theorem scalar_counter_uses_load_address (s t u : MState) (pc base : BitVec 64)
    (word : BitVec 32) (imm : BitVec 12) (rs rd : regidx) (unsignedLoad : Bool) (width : Nat)
    (pcStored : s.regs.get? Register.PC = some pc)
    (aligned : Sail.BitVec.extractLsb pc 1 0 = 0#2)
    (fetched : (counterFetch pc).run s = .ok (.Ok word) t)
    (decoded : (ext_decode word).run t = .ok (.LOAD (imm, rs, rd, unsignedLoad, width)) u)
    (baseRead : (rX_bits rs).run u = .ok base u) :
    (zkvm_misaligned_data_access ()).run s =
      .ok (LeanRV64DExecutable.Functions.not (is_aligned_vaddr (.Virtaddr (base + sign_extend imm)) width)) u := by
  have pcRead := target_read_reg (r := Register.PC) s pc pcStored
  unfold counterFetch at fetched
  simp only [zkvm_misaligned_data_access, EStateM.run_bind, pcRead, aligned, bne_self_eq_false,
    Bool.false_eq_true, if_false, fetched, decoded, baseRead]
  rfl

theorem scalar_counter_uses_store_address (s t u : MState) (pc base : BitVec 64)
    (word : BitVec 32) (imm : BitVec 12) (rs value : regidx) (width : Nat)
    (pcStored : s.regs.get? Register.PC = some pc)
    (aligned : Sail.BitVec.extractLsb pc 1 0 = 0#2)
    (fetched : (counterFetch pc).run s = .ok (.Ok word) t)
    (decoded : (ext_decode word).run t = .ok (.STORE (imm, value, rs, width)) u)
    (baseRead : (rX_bits rs).run u = .ok base u) :
    (zkvm_misaligned_data_access ()).run s =
      .ok (LeanRV64DExecutable.Functions.not (is_aligned_vaddr (.Virtaddr (base + sign_extend imm)) width)) u := by
  have pcRead := target_read_reg (r := Register.PC) s pc pcStored
  unfold counterFetch at fetched
  simp only [zkvm_misaligned_data_access, EStateM.run_bind, pcRead, aligned, bne_self_eq_false,
    Bool.false_eq_true, if_false, fetched, decoded, baseRead]
  rfl

end ZkvmRef
