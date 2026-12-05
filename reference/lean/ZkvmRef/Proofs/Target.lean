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

/-- The native reset installs the direct trap vector and clears delegation. The
other machine CSRs must be present: the generated handler reads them before writing. -/
structure MachineTrapControls (s : MState) : Prop where
  machine : s.regs.get? Register.cur_privilege = some .Machine
  misa : ∃ v, s.regs.get? Register.misa = some v
  delegation : ∃ v, s.regs.get? Register.medeleg = some v
  status : ∃ v, s.regs.get? Register.mstatus = some v
  cause : ∃ v, s.regs.get? Register.mcause = some v
  vector : s.regs.get? Register.mtvec = some (Mk_Mtvec zkvm_trap_vector)

private def targetPut (s : MState) (r : Register) (v : RegisterType r) : MState :=
  {s with regs := s.regs.insert r v}

private theorem target_write_reg (s : MState) (r : Register) (v : RegisterType r) :
    (Sail.writeReg r v).run s = .ok () (targetPut s r v) := rfl

@[simp] private theorem target_get_put_self (s : MState) (r : Register) (v : RegisterType r) :
    (targetPut s r v).regs.get? r = some v := by
  simp [targetPut, Std.ExtDHashMap.get?_insert_self]

private theorem target_get_put_other (s : MState) (r q : Register) (v : RegisterType r)
    (different : r ≠ q) :
    (targetPut s r v).regs.get? q = s.regs.get? q := by
  simp [targetPut, Std.ExtDHashMap.get?_insert, different]

private theorem target_read_lookup (s : MState) (r : Register) :
    (Sail.readReg r).run s = match s.regs.get? r with
      | some v => .ok v s
      | none => .error .Unreachable s := by
  unfold Sail.readReg PreSail.readReg
  rw [EStateM.run_bind, show (get : SailM MState).run s = .ok s s from rfl]
  cases h : s.regs.get? r <;> simp only [h] <;> rfl

private theorem target_except_bind {ε α β : Type} (s : MState) (action : ExceptT ε SailM α)
    (next : α → ExceptT ε SailM β) :
    ((action >>= next).run).run s = match action.run.run s with
      | .ok (.ok a) t => (next a).run.run t
      | .ok (.error e) t => .ok (.error e) t
      | .error e t => .error e t := by
  change (action.run >>= ExceptT.bindCont next).run s = _
  rw [EStateM.run_bind]
  cases action.run.run s with
  | error => rfl
  | ok x _ => cases x <;> rfl

private theorem target_run_pure {α : Type} (s : MState) (x : α) :
    (pure x : SailM α).run s = .ok x s := rfl


private theorem trap_delegatee_machine (s : MState) (err : ExceptionType)
    (misa delegation : BitVec 64)
    (misaStored : s.regs.get? Register.misa = some misa)
    (delegationStored : s.regs.get? Register.medeleg = some delegation) :
    (exception_delegatee err .Machine).run s = .ok .Machine s := by
  have noSupervisor : (currentlyEnabled .Ext_S).run s = .ok false s := by
    rw [currentlyEnabled]
    simp only [hartSupports, EStateM.run_bind, target_read_reg _ _ misaStored, Bool.false_and]
    rw [currentlyEnabled] <;> try (intro h; cases h)
    rw [hartSupports]
    rfl
  unfold exception_delegatee
  simp only [EStateM.run_bind, target_read_reg _ _ delegationStored, target_run_pure,
    noSupervisor, Bool.false_and, Bool.false_eq_true, if_false]
  rfl

/-- Machine-origin synchronous traps use the *actual* generated delegation,
CSR writes and direct mtvec calculation, not a premise about the delivered PC. -/
theorem machine_exception_handler (s : MState) (exc : sync_exception) (pc : BitVec 64)
    (controls : MachineTrapControls s) :
    ∃ t, (exception_handler .Machine exc pc).run s = .ok zkvm_trap_vector t ∧
      t.regs.get? Register.hart_state = s.regs.get? Register.hart_state ∧
      t.regs.get? Register.zkvm_misaligned_accesses = s.regs.get? Register.zkvm_misaligned_accesses ∧
      t.regs.get? Register.zkvm_halt = s.regs.get? Register.zkvm_halt ∧
      t.regs.get? Register.minstret = s.regs.get? Register.minstret ∧
      t.regs.get? Register.minstret_increment = s.regs.get? Register.minstret_increment ∧ t.mem = s.mem := by
  obtain ⟨machine, ⟨misa, misaStored⟩, ⟨deleg, delegStored⟩, ⟨status, statusStored⟩,
    ⟨cause, causeStored⟩, vector⟩ := controls
  have mstatusCallback (t : MState) (v : BitVec 64) :
      (long_csr_write_callback "mstatus" "mstatush" v).run t = .ok () t := rfl
  have mcauseCallback (t : MState) (v : BitVec 64) :
      (csr_name_write_callback "mcause" v).run t = .ok () t := rfl
  have mtvalCallback (t : MState) (v : BitVec 64) :
      (csr_name_write_callback "mtval" v).run t = .ok () t := rfl
  have mepcCallback (t : MState) (v : BitVec 64) :
      (csr_name_write_callback "mepc" v).run t = .ok () t := rfl
  have direct (v : BitVec 64) :
      tvec_addr (Mk_Mtvec zkvm_trap_vector) v = some zkvm_trap_vector := rfl
  let c := TrapCause.Exception exc.trap
  let causeFirst := Sail.BitVec.updateSubrange cause 63 63 (bool_to_bit (trapCause_is_interrupt c))
  let cause' := Sail.BitVec.updateSubrange causeFirst 62 0 (zero_extend (m := 63) (trapCause_bits_forwards c))
  let statusFirst := Sail.BitVec.updateSubrange status 7 7 (_get_Mstatus_MIE status)
  let statusSecond := Sail.BitVec.updateSubrange statusFirst 3 3 0#1
  let status' := Sail.BitVec.updateSubrange statusSecond 12 11 (privLevel_to_bits .Machine)
  let post := targetPut (targetPut (targetPut (targetPut (targetPut
    (targetPut (targetPut (targetPut s Register.mcause causeFirst) Register.mcause cause')
      Register.mstatus statusFirst) Register.mstatus statusSecond)
      Register.mstatus status') Register.mtval (tval exc.excinfo)) Register.mepc pc)
      Register.cur_privilege .Machine
  refine ⟨post, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [exception_handler, trap_delegatee_machine _ _ _ _ misaStored delegStored,
      trap_handler, show get_config_print_exception () = false from rfl,
      show get_config_print_interrupt () = false from rfl,
      show hartSupports .Ext_Zicfilp = false by rw [hartSupports],
      Bool.false_or, Bool.false_eq_true, if_false, EStateM.run_bind, target_run_pure,
      target_write_reg, track_trap, prepare_trap_vector, target_read_reg _ _ causeStored]
    repeat first
      | rw [target_read_lookup _ Register.mcause]
      | rw [target_read_lookup _ Register.mstatus]
      | rw [target_read_lookup _ Register.cur_privilege]
      | rw [target_read_lookup _ Register.mtval]
      | rw [target_read_lookup _ Register.mepc]
      | rw [target_read_lookup _ Register.mtvec]
      | simp [targetPut, Std.ExtDHashMap.get?_insert, mstatusCallback, mcauseCallback,
          mtvalCallback, mepcCallback, direct, statusStored, machine, vector]
    rfl
  all_goals simp [post, target_get_put_other]

/-- Machine state immediately before the hart's fetch, after `try_step` has
recorded whether instruction retirement may increment `minstret`. -/
def preparedTargetStep (s : MState) (increment : Bool) : MState :=
  beforeFetch s increment

/-- Default successor of a fetched 32-bit instruction, before execution. -/
def targetFallthrough (s : MState) (pc : BitVec 64) : MState :=
  targetPut s Register.nextPC (BitVec.addInt pc 4)

/-- A standard 32-bit instruction is fetched, decoded and executed by the
active hart. Fetch and decode may produce intermediate states. -/
theorem run_hart_active_base (s fetched decoded executed : MState) (priv : Privilege)
    (pc : BitVec 64) (word : BitVec 32) (inst : instruction) (result : ExecutionResult)
    (privStored : s.regs.get? Register.cur_privilege = some priv)
    (noInterrupt : (dispatchInterrupt priv).run s = .ok none s)
    (fetchWord : (fetch ()).run s = .ok (.F_Base word) fetched)
    (decodeWord : (ext_decode word).run fetched = .ok inst decoded)
    (noLandingPad : decoded.regs.get? Register.elp = some (landing_pad_bits_backwards .NO_LP_EXPECTED))
    (pcStored : decoded.regs.get? Register.PC = some pc)
    (exec : (execute inst).run (targetFallthrough decoded pc) = .ok result executed)
    (noRedirect : ∀ i, result ≠ .ExecuteAs i) :
    (run_hart_active 0).run s = .ok (.Step_Execute (result, word)) executed := by
  have landing : (is_landing_pad_expected ()).run decoded = .ok false decoded := by
    simp only [is_landing_pad_expected, EStateM.run_bind, target_read_reg _ _ noLandingPad]
    rfl
  have wordWidth : zero_extend (m := 32) word = word := by
    simp [zero_extend, Sail.BitVec.zeroExtend]
  simp only [run_hart_active, SailME.run, PreSail.PreSailME.run, EStateM.run_bind,
    target_lift_bind, target_read_reg _ _ privStored, noInterrupt, pure_bind, fetchWord,
    ext_fetch_hook, show get_config_print_instr () = false from rfl, Bool.false_eq_true, if_false,
    decodeWord, landing, Bool.false_and, target_read_reg _ _ pcStored,
    show (Sail.writeReg Register.nextPC (BitVec.addInt pc 4)).run decoded =
      .ok () (targetFallthrough decoded pc) from rfl, wordWidth]
  have noChain : (ExceptT.run (do
      let r ← liftM (execute inst)
      match r with
      | .ExecuteAs i => liftM (execute i)
      | x => pure x : SailME Step ExecutionResult)).run (targetFallthrough decoded pc) =
        .ok (.ok result) executed := by
    rw [target_lift_bind, exec]
    cases result <;> first | rfl | exact False.elim (noRedirect _ rfl)
  rw [target_except_bind]
  erw [noChain]
  rfl

/-- Delivers a decoded instruction's machine trap through `try_step`, committing
the reset vector to PC without retiring or touching guest memory. -/
theorem try_step_delivers_machine_trap (s executed : MState) (increment : Bool)
    (exc : sync_exception) (pc : BitVec 64) (word : BitVec 32)
    (machine : s.regs.get? Register.cur_privilege = some .Machine)
    (counterPermission : (should_inc_minstret .Machine).run s = .ok increment s)
    (active : (preparedTargetStep s increment).regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (hart : (run_hart_active 0).run (preparedTargetStep s increment) =
      .ok (.Step_Execute (.Trap (.Machine, exc, pc), word)) executed)
    (flag : ∃ value, executed.regs.get? Register.minstret_increment = some value)
    (activeAfter : executed.regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (controls : MachineTrapControls executed) :
    ∃ t, (try_step 0 true).run s = .ok false t ∧
      t.regs.get? Register.PC = some zkvm_trap_vector ∧
      t.regs.get? Register.zkvm_misaligned_accesses = executed.regs.get? Register.zkvm_misaligned_accesses ∧
      t.regs.get? Register.zkvm_halt = executed.regs.get? Register.zkvm_halt ∧
      t.regs.get? Register.minstret = executed.regs.get? Register.minstret ∧ t.mem = executed.mem := by
  obtain ⟨trapped, handled, activeFrame, countFrame, haltFrame, retiredFrame, flagFrame, memFrame⟩ :=
    machine_exception_handler executed exc pc controls
  obtain ⟨value, stored⟩ := flag
  let next := targetPut trapped Register.nextPC zkvm_trap_vector
  have nextPc : next.regs.get? Register.nextPC = some zkvm_trap_vector := target_get_put_self ..
  have nextActive : next.regs.get? Register.hart_state = some (.HART_ACTIVE ()) := by
    simpa [next, target_get_put_other] using activeFrame.trans activeAfter
  have committed : withPC next zkvm_trap_vector = targetPut next Register.PC zkvm_trap_vector := rfl
  have committedFlag : (withPC next zkvm_trap_vector).regs.get? Register.minstret_increment = some value := by
    simpa [committed, next, target_get_put_other] using flagFrame.trans stored
  refine ⟨withPC next zkvm_trap_vector, ?_, ?_, ?_, ?_, ?_, memFrame⟩
  · simp only [try_step, EStateM.run_bind, target_read_reg _ _ machine, counterPermission,
      show (Sail.writeReg Register.minstret_increment increment).run s =
        .ok () (preparedTargetStep s increment) from rfl,
      target_read_reg _ _ active, hart, handled,
      show (set_next_pc zkvm_trap_vector).run trapped = .ok () next from rfl]
    rw [target_read_reg next _ nextActive]
    simp only [EStateM.run_bind, tick_pc_value next _ nextPc, target_read_reg _ _ committedFlag]
    rfl
  · exact target_get_put_self ..
  · simpa [committed, next, target_get_put_other] using countFrame
  · simpa [committed, next, target_get_put_other] using haltFrame
  · simpa [committed, next, target_get_put_other] using retiredFrame


private def retiredTarget (s : MState) (next old : BitVec 64) (increment : Bool) : MState :=
  let t := withPC s next
  if increment then targetPut t Register.minstret (BitVec.addInt old 1) else t

/-- Successful instructions commit nextPC and retire, without changing the
zkVM counter or halt register at this stage. -/
theorem try_step_retires_base (s executed : MState) (increment : Bool) (word : BitVec 32)
    (next old : BitVec 64)
    (machine : s.regs.get? Register.cur_privilege = some .Machine)
    (counterPermission : (should_inc_minstret .Machine).run s = .ok increment s)
    (active : (preparedTargetStep s increment).regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (hart : (run_hart_active 0).run (preparedTargetStep s increment) =
      .ok (.Step_Execute (.Retire_Success (), word)) executed)
    (activeAfter : executed.regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (pcStored : executed.regs.get? Register.nextPC = some next)
    (flag : executed.regs.get? Register.minstret_increment = some increment)
    (count : executed.regs.get? Register.minstret = some old) :
    ∃ t, (try_step 0 true).run s = .ok false t ∧
      t.regs.get? Register.PC = some next ∧
      t.regs.get? Register.zkvm_misaligned_accesses = executed.regs.get? Register.zkvm_misaligned_accesses ∧
      t.regs.get? Register.zkvm_halt = executed.regs.get? Register.zkvm_halt ∧
      t.regs.get? Register.minstret = some (if increment then BitVec.addInt old 1 else old) := by
  have flag' : (withPC executed next).regs.get? Register.minstret_increment = some increment := by
    change (targetPut executed Register.PC next).regs.get? _ = _
    simpa [target_get_put_other] using flag
  have count' : (withPC executed next).regs.get? Register.minstret = some old := by
    change (targetPut executed Register.PC next).regs.get? _ = _
    simpa [target_get_put_other] using count
  have checkActive :
      (Sail.assert (hart_is_active (.HART_ACTIVE ())) "postlude/step.sail:219.74-219.75").run
        executed = .ok () executed := rfl
  have base : withPC executed next = targetPut executed Register.PC next := rfl
  refine ⟨retiredTarget executed next old increment, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [try_step, EStateM.run_bind, target_read_reg _ _ machine, counterPermission,
      show (Sail.writeReg Register.minstret_increment increment).run s =
        .ok () (preparedTargetStep s increment) from rfl, target_read_reg _ _ active, hart,
      target_read_reg _ _ activeAfter, checkActive, tick_pc_value _ _ pcStored,
      target_read_reg _ _ flag', retiredTarget]
    cases increment <;> simp only [Bool.true_and, Bool.false_eq_true, if_true, if_false,
      EStateM.run_bind, target_read_reg _ _ count', target_write_reg] <;> rfl
  · cases increment <;> simp [retiredTarget, base, target_get_put_other]
  · cases increment <;> simp [retiredTarget, base, target_get_put_other]
  · cases increment <;> simp [retiredTarget, base, target_get_put_other]
  · cases increment <;> simp [retiredTarget, base, target_get_put_other, count]

private theorem target_run_dispatch (s t : MState) (pc : BitVec 64)
    (running : s.regs.get? Register.zkvm_halt = some none)
    (pcStored : s.regs.get? Register.PC = some pc)
    (dispatch : Sail.BitVec.extractLsb pc 1 0 ≠ 0#2 ∨ (zkvm_host_at pc).run s = .ok none s)
    (instr : (zkvm_instruction_step ()).run s = .ok () t) : step s = .ok t := by
  unfold step runM zkvm_step
  simp only [EStateM.run_bind, target_read_reg _ _ running, target_run_pure, target_read_reg _ _ pcStored]
  by_cases a : Sail.BitVec.extractLsb pc 1 0 = 0#2
  · have host := dispatch.resolve_left (not_not_intro a)
    simp only [a, bne_self_eq_false, Bool.false_eq_true, if_false, EStateM.run_bind,
      target_read_reg _ _ pcStored, host, instr]
    rfl
  · simp only [bne_iff_ne.mpr a, if_true, instr]
    rfl

private theorem target_run_fault (s t : MState) (pc previous : BitVec 64) (fuel : Nat)
    (running : s.regs.get? Register.zkvm_halt = some none)
    (stored : s.regs.get? Register.zkvm_misaligned_accesses = some previous)
    (pcStored : s.regs.get? Register.PC = some pc)
    (dispatch : Sail.BitVec.extractLsb pc 1 0 ≠ 0#2 ∨ (zkvm_host_at pc).run s = .ok none s)
    (precheck : (zkvm_misaligned_data_access ()).run s = .ok false s)
    (isa : (try_step 0 true).run s = .ok false t)
    (delivered : t.regs.get? Register.PC = some zkvm_trap_vector)
    (halt : t.regs.get? Register.zkvm_halt = some none)
    (unchanged : t.regs.get? Register.zkvm_misaligned_accesses = some previous) :
    (runFinal (fuel + 1) s).1.outcome = .fault ∧
      misalignedCount (runFinal (fuel + 1) s).2 = previous.toNat := by
  have wrapped := instruction_wrapper_halts_on_trap_vector s t previous false false
    precheck stored isa delivered halt
  have stepped := target_run_dispatch _ _ _ running pcStored dispatch wrapped
  have before : haltOf s = none := by simp [haltOf, regOr, running]
  have after : haltOf (trapHalt t) = some (.ZKVM_Fault ()) := by
    simp [haltOf, regOr, trapHalt, Std.ExtDHashMap.get?_insert_self]
  have count : misalignedCount (trapHalt t) = previous.toNat := by
    change misalignedCount (targetPut t Register.zkvm_halt (some (.ZKVM_Fault ()))) = _
    simp [misalignedCount, regOr, target_get_put_other, unchanged]
  simp only [runFinal, before, stepped]
  cases fuel <;> simp [runFinal, after, Outcome.ofHalt, count]

private theorem target_run_continues (s t : MState) (pc next previous : BitVec 64) (fuel : Nat)
    (running : s.regs.get? Register.zkvm_halt = some none)
    (pcStored : s.regs.get? Register.PC = some pc)
    (host : (zkvm_host_at pc).run s = .ok none s)
    (precheck : (zkvm_misaligned_data_access ()).run s = .ok false s)
    (isa : (try_step 0 true).run s = .ok false t)
    (committed : t.regs.get? Register.PC = some next)
    (notVector : next ≠ zkvm_trap_vector)
    (halt : t.regs.get? Register.zkvm_halt = some none)
    (unchanged : t.regs.get? Register.zkvm_misaligned_accesses = some previous) :
    step s = .ok t ∧ (runFinal (fuel + 1) s) = runFinal fuel t ∧
      haltOf t = none ∧ misalignedCount t = previous.toNat := by
  have skip : (next == zkvm_trap_vector) = false := beq_eq_false_iff_ne.mpr notVector
  have wrapped : (zkvm_instruction_step ()).run s = .ok () t := by
    simp only [zkvm_instruction_step, EStateM.run_bind, precheck, Bool.false_eq_true, if_false,
      target_run_pure, isa, target_read_reg _ _ committed, skip]
  have stepped := target_run_dispatch _ _ _ running pcStored (.inr host) wrapped
  refine ⟨stepped, ?_, ?_, ?_⟩
  · have before : haltOf s = none := by simp [haltOf, regOr, running]
    simp only [runFinal, before, stepped]
  · simp [haltOf, regOr, halt]
  · simp [misalignedCount, regOr, unchanged]

private theorem native_fetch_failure_fault (s : MState) (pc faultAddress previous : BitVec 64)
    (err : ExceptionType) (increment : Bool) (fuel : Nat)
    (pcStored : s.regs.get? Register.PC = some pc)
    (dispatch : Sail.BitVec.extractLsb pc 1 0 ≠ 0#2 ∨ (zkvm_host_at pc).run s = .ok none s)
    (precheck : (zkvm_misaligned_data_access ()).run s = .ok false s)
    (running : s.regs.get? Register.zkvm_halt = some none)
    (counter : s.regs.get? Register.zkvm_misaligned_accesses = some previous)
    (machine : s.regs.get? Register.cur_privilege = some .Machine)
    (permission : (should_inc_minstret .Machine).run s = .ok increment s)
    (active : s.regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (controls : MachineTrapControls (preparedTargetStep s increment))
    (noInterrupt : (dispatchInterrupt .Machine).run (preparedTargetStep s increment) =
      .ok none (preparedTargetStep s increment))
    (fetched : let pre := preparedTargetStep s increment
      (fetch ()).run pre = .ok (.F_Error (err, faultAddress)) pre) :
    (runFinal (fuel + 1) s).1.outcome = .fault ∧
      misalignedCount (runFinal (fuel + 1) s).2 = previous.toNat := by
  let pre := preparedTargetStep s increment
  have preDef : pre = targetPut s Register.minstret_increment increment := rfl
  have prePc : pre.regs.get? Register.PC = some pc := by
    simpa [preDef, target_get_put_other] using pcStored
  have preActive : pre.regs.get? Register.hart_state = some (.HART_ACTIVE ()) := by
    simpa [preDef, target_get_put_other] using active
  have hart := hart_active_fetch_failure pre .Machine faultAddress err controls.machine noInterrupt fetched
  obtain ⟨trapped, handled, activeFrame, countFrame, haltFrame, _, flagFrame, _⟩ :=
    machine_exception_handler pre (make_sync_exception err faultAddress) pc controls
  let next := targetPut trapped Register.nextPC zkvm_trap_vector
  have nextPc : next.regs.get? Register.nextPC = some zkvm_trap_vector := target_get_put_self ..
  have nextActive : next.regs.get? Register.hart_state = some (.HART_ACTIVE ()) := by
    simpa [next, target_get_put_other] using activeFrame.trans preActive
  have handler : (handle_exception faultAddress err).run pre = .ok () next := by
    simp only [handle_exception, EStateM.run_bind]
    rw [target_read_reg pre _ controls.machine]
    dsimp only
    rw [target_read_reg pre _ prePc]
    dsimp only
    rw [handled]
    rfl
  have committed : withPC next zkvm_trap_vector = targetPut next Register.PC zkvm_trap_vector := rfl
  have flag : (withPC next zkvm_trap_vector).regs.get? Register.minstret_increment = some increment := by
    simpa [committed, next, preDef, target_get_put_other] using flagFrame
  have isa := try_step_fetch_failure s pre next .Machine increment faultAddress zkvm_trap_vector err machine
    permission preActive hart handler nextActive nextPc flag
  exact target_run_fault _ _ _ _ _ running counter pcStored dispatch precheck isa (target_get_put_self ..)
    (by simpa [committed, next, preDef, target_get_put_other, running] using haltFrame)
    (by simpa [committed, next, preDef, target_get_put_other, counter] using countFrame)

private theorem bad_fetch_bits (pc : BitVec 64) (bad : Sail.BitVec.extractLsb pc 1 0 ≠ 0#2) :
    BitVec.access pc 0 ≠ 0#1 ∨ BitVec.access pc 1 ≠ 0#1 := by
  by_cases zero : BitVec.access pc 0 = 0#1
  · right
    intro one
    apply bad
    have low0 := congrArg (fun x : BitVec 1 => x.getLsbD 0) zero
    have low1 := congrArg (fun x : BitVec 1 => x.getLsbD 0) one
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have index : i = 0 ∨ i = 1 := by omega
    rcases index with rfl | rfl
    · simpa [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.access] using low0
    · simpa [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.access] using low1
  · exact .inl zero

/-- Misaligned fetch reaches the real machine trap, even when the bad PC
would have a host binding. No misaligned scalar access is counted. -/
theorem misaligned_fetch_delivers_terminal_fault (s : MState) (pc previous : BitVec 64)
    (increment : Bool) (fuel : Nat)
    (pcStored : s.regs.get? Register.PC = some pc)
    (wrapperBad : Sail.BitVec.extractLsb pc 1 0 ≠ 0#2)
    (running : s.regs.get? Register.zkvm_halt = some none)
    (counter : s.regs.get? Register.zkvm_misaligned_accesses = some previous)
    (machine : s.regs.get? Register.cur_privilege = some .Machine)
    (permission : (should_inc_minstret .Machine).run s = .ok increment s)
    (active : s.regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (controls : MachineTrapControls (preparedTargetStep s increment))
    (noInterrupt : (dispatchInterrupt .Machine).run (preparedTargetStep s increment) =
      .ok none (preparedTargetStep s increment))
    (uncompressed : (currentlyEnabled .Ext_Zca).run (preparedTargetStep s increment) =
      .ok false (preparedTargetStep s increment)) :
    (runFinal (fuel + 1) s).1.outcome = .fault ∧
      misalignedCount (runFinal (fuel + 1) s).2 = previous.toNat := by
  have prePc : (preparedTargetStep s increment).regs.get? Register.PC = some pc := by
    change (targetPut s Register.minstret_increment increment).regs.get? Register.PC = _
    simpa [target_get_put_other] using pcStored
  exact native_fetch_failure_fault s pc pc previous (.E_Fetch_Addr_Align ()) increment fuel pcStored
    (.inl wrapperBad) (misaligned_pc_skips_scalar_counter _ _ pcStored wrapperBad)
    running counter machine permission active controls noInterrupt
    (fetch_misaligned _ _ prePc uncompressed (bad_fetch_bits pc wrapperBad))

/-- An aligned, unbound PC with a failed scalar probe and an ordinary ISA fetch
exception also reaches the real trap vector; it is not counted as scalar work.
The fetch address can be the second halfword rather than the instruction PC. -/
theorem aligned_fetch_exception_is_terminal (s : MState) (pc faultAddress previous : BitVec 64)
    (err : ExceptionType) (probeErr : ExecutionResult) (increment : Bool) (fuel : Nat)
    (pcStored : s.regs.get? Register.PC = some pc)
    (aligned : Sail.BitVec.extractLsb pc 1 0 = 0#2)
    (unbound : (zkvm_host_at pc).run s = .ok none s)
    (probeFailure : (vmem_read_addr (.Virtaddr pc) 4 (.InstructionFetch ()) false false false).run s =
      .ok (.Err probeErr) s)
    (running : s.regs.get? Register.zkvm_halt = some none)
    (counter : s.regs.get? Register.zkvm_misaligned_accesses = some previous)
    (machine : s.regs.get? Register.cur_privilege = some .Machine)
    (permission : (should_inc_minstret .Machine).run s = .ok increment s)
    (active : s.regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (controls : MachineTrapControls (preparedTargetStep s increment))
    (noInterrupt : (dispatchInterrupt .Machine).run (preparedTargetStep s increment) =
      .ok none (preparedTargetStep s increment))
    (fetched : let pre := preparedTargetStep s increment
      (fetch ()).run pre = .ok (.F_Error (err, faultAddress)) pre) :
    (runFinal (fuel + 1) s).1.outcome = .fault ∧
      misalignedCount (runFinal (fuel + 1) s).2 = previous.toNat :=
  native_fetch_failure_fault s pc faultAddress previous err increment fuel pcStored (.inr unbound)
    (scalar_counter_ignores_failed_fetch _ _ _ pcStored aligned probeErr probeFailure)
    running counter machine permission active controls noInterrupt fetched

/-- RV64I control transfers whose target is checked by the native step, with
the constructor fields in architectural operand order. -/
inductive NativeTarget
  | branch (imm : BitVec 13) (rs1 rs2 : regidx) (condition : bop)
  | jal (imm : BitVec 21) (rd : regidx)
  | jalr (imm : BitVec 12) (rs1 rd : regidx)

def NativeTarget.instruction : NativeTarget → instruction
  | .branch imm rs1 rs2 op => .BTYPE (imm, rs2, rs1, op)
  | .jal imm rd => .JAL (imm, rd)
  | .jalr imm rs1 rd => .JALR (imm, rs1, rd)

/-- `none` is an untaken branch: its encoded target is not consulted. -/
def NativeTarget.destination (c : NativeTarget) (pc left right : BitVec 64) : Option (BitVec 64) :=
  match c with
  | .branch imm _ _ op => if branchTaken op left right then some (pc + sign_extend imm) else none
  | .jal imm _ => some (pc + sign_extend imm)
  | .jalr imm _ _ => some (BitVec.update (left + sign_extend imm) 0 0#1)

def NativeTarget.reads (c : NativeTarget) (s : MState) (left right : BitVec 64) : Prop :=
  match c with
  | .branch _ rs1 rs2 _ =>
    (rX_bits rs1).run s = .ok left s ∧ (rX_bits rs2).run s = .ok right s
  | .jal _ _ => True
  | .jalr _ rs1 _ => (rX_bits rs1).run s = .ok left s

private theorem control_counter_precheck (s : MState) (pc : BitVec 64) (word : BitVec 32)
    (c : NativeTarget) (stored : s.regs.get? Register.PC = some pc)
    (aligned : Sail.BitVec.extractLsb pc 1 0 = 0#2)
    (probe : (counterFetch pc).run s = .ok (.Ok word) s)
    (decode : (ext_decode word).run s = .ok c.instruction s) :
    (zkvm_misaligned_data_access ()).run s = .ok false s := by
  unfold counterFetch at probe
  simp only [zkvm_misaligned_data_access, EStateM.run_bind, target_read_reg _ _ stored,
    aligned, bne_self_eq_false, Bool.false_eq_true, if_false, probe, decode]
  cases c <;> rfl

private theorem control_exec_traps (s : MState) (c : NativeTarget)
    (pc next a b target : BitVec 64)
    (reads : c.reads s a b)
    (destination : c.destination pc a b = some target)
    (even : BitVec.access target 0 = 0#1)
    (half : BitVec.access target 1 = 1#1)
    (currentPc : s.regs.get? Register.PC = some pc)
    (nextPc : s.regs.get? Register.nextPC = some next)
    (machine : s.regs.get? Register.cur_privilege = some .Machine)
    (zcaOff : (currentlyEnabled .Ext_Zca).run s = .ok false s)
    (landingOff : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute c.instruction).run s =
      .ok (.Trap (.Machine, make_sync_exception (.E_Fetch_Addr_Align ()) target, pc)) s := by
  cases c with
  | branch imm rs1 rs2 op =>
    simp only [NativeTarget.reads] at reads
    simp only [NativeTarget.destination] at destination
    split at destination
    next taken =>
      have h := Option.some.inj destination
      subst target
      change (execute_BTYPE imm rs2 rs1 op).run s = _
      simp only [branch_uses_target_only_when_taken _ _ _ _ _ _ _ _ reads.1 reads.2 currentPc,
        taken, if_true, jump_to_halfword_traps _ _ even half zcaOff,
        alignment_exception _ _ _ _ currentPc machine]
    next => contradiction
  | jal imm rd =>
    have h := Option.some.inj destination
    subst target
    exact jal_halfword_traps _ _ _ _ _ _ zcaOff nextPc currentPc machine even half
  | jalr imm rs1 rd =>
    have h := Option.some.inj destination
    subst target
    have bitOne := (jalr_clears_bit_zero (a + sign_extend (m := 64) imm)).2
    exact jalr_halfword_traps _ _ _ _ _ _ _ _ landingOff zcaOff reads nextPc currentPc machine
      (bitOne.symm.trans half)

/-- Local fetch/control premises at a native instruction boundary. The two
fetches are the wrapper's scalar probe and the ISA fetch, respectively;
neither premise asserts a step or guest result. -/
structure NativeTargetBoundary (s : MState) (c : NativeTarget) (pc previous : BitVec 64)
    (increment : Bool) (word : BitVec 32) : Prop where
  machine : s.regs.get? Register.cur_privilege = some .Machine
  active : s.regs.get? Register.hart_state = some (.HART_ACTIVE ())
  running : s.regs.get? Register.zkvm_halt = some none
  count : s.regs.get? Register.zkvm_misaligned_accesses = some previous
  pcStored : s.regs.get? Register.PC = some pc
  aligned : Sail.BitVec.extractLsb pc 1 0 = 0#2
  unbound : (zkvm_host_at pc).run s = .ok none s
  permission : (should_inc_minstret .Machine).run s = .ok increment s
  landing : s.regs.get? Register.elp = some (landing_pad_bits_backwards .NO_LP_EXPECTED)
  probe : (vmem_read_addr (.Virtaddr pc) 4 (.InstructionFetch ()) false false false).run s =
    .ok (.Ok word) s
  probeDecode : (ext_decode word).run s = .ok c.instruction s
  noInterrupt : let pre := preparedTargetStep s increment
    (dispatchInterrupt .Machine).run pre = .ok none pre
  fetch : let pre := preparedTargetStep s increment
    (fetch ()).run pre = .ok (.F_Base word) pre
  decode : let pre := preparedTargetStep s increment
    (ext_decode word).run pre = .ok c.instruction pre

private theorem control_get_pre {r : Register} {s : MState} {v : RegisterType r}
    (different : Register.minstret_increment ≠ r) (stored : s.regs.get? r = some v)
    (increment : Bool) : (preparedTargetStep s increment).regs.get? r = some v := by
  change (targetPut s Register.minstret_increment increment).regs.get? r = _
  exact (target_get_put_other s Register.minstret_increment r increment different).trans stored

private theorem control_get_fallthrough {r : Register} {s : MState} {v : RegisterType r}
    (different : Register.nextPC ≠ r) (stored : s.regs.get? r = some v)
    (pc : BitVec 64) : (targetFallthrough s pc).regs.get? r = some v := by
  change (targetPut s Register.nextPC (BitVec.addInt pc 4)).regs.get? r = _
  exact (target_get_put_other s Register.nextPC r (BitVec.addInt pc 4) different).trans stored

/-- A taken halfword target, including JALR after clearing bit zero, reaches the
real native trap vector and halts without counting a misaligned data access.
`destination` selects the architectural branch condition, not an ISA result. -/
theorem native_control_halfword_fault (s : MState) (c : NativeTarget)
    (pc previous left right target : BitVec 64) (increment : Bool) (word : BitVec 32) (fuel : Nat)
    (boundary : NativeTargetBoundary s c pc previous increment word)
    (controls : MachineTrapControls (targetFallthrough (preparedTargetStep s increment) pc))
    (reads : c.reads (targetFallthrough (preparedTargetStep s increment) pc) left right)
    (destination : c.destination pc left right = some target)
    (even : BitVec.access target 0 = 0#1) (half : BitVec.access target 1 = 1#1)
    (zcaOff : let ready := targetFallthrough (preparedTargetStep s increment) pc
      (currentlyEnabled .Ext_Zca).run ready = .ok false ready)
    (landingOff : let ready := targetFallthrough (preparedTargetStep s increment) pc
      (currentlyEnabled .Ext_Zicfilp).run ready = .ok false ready) :
    (runFinal (fuel + 1) s).1.outcome = .fault ∧
      misalignedCount (runFinal (fuel + 1) s).2 = previous.toNat := by
  let pre := preparedTargetStep s increment
  let ready := targetFallthrough pre pc
  have prePc := control_get_pre (by decide) boundary.pcStored increment
  have preActive := control_get_pre (by decide) boundary.active increment
  have exec := control_exec_traps ready c pc (BitVec.addInt pc 4) left right target reads
    destination even half (control_get_fallthrough (by decide) prePc pc)
    (target_get_put_self ..) controls.machine zcaOff landingOff
  let exc := make_sync_exception (.E_Fetch_Addr_Align ()) target
  have atHart := run_hart_active_base pre pre pre ready .Machine pc word c.instruction
    (.Trap (.Machine, exc, pc)) (control_get_pre (by decide) boundary.machine increment)
    boundary.noInterrupt boundary.fetch boundary.decode
    (control_get_pre (by decide) boundary.landing increment) prePc exec (by intro i h; cases h)
  obtain ⟨after, stepped, delivered, countFrame, haltFrame, _, _⟩ :=
    try_step_delivers_machine_trap s ready increment exc pc word boundary.machine boundary.permission
      preActive atHart ⟨increment, control_get_fallthrough (by decide) (target_get_put_self ..) pc⟩
      (control_get_fallthrough (by decide) preActive pc) controls
  exact target_run_fault s after pc previous fuel boundary.running boundary.count boundary.pcStored
    (.inr boundary.unbound)
    (control_counter_precheck _ _ _ _ boundary.pcStored boundary.aligned boundary.probe boundary.probeDecode)
    stepped delivered
    (haltFrame.trans (control_get_fallthrough (by decide)
      (control_get_pre (by decide) boundary.running increment) pc))
    (countFrame.trans (control_get_fallthrough (by decide)
      (control_get_pre (by decide) boundary.count increment) pc))

private def TargetRegisterFrame (s t : MState) : Prop :=
  t.regs.get? Register.nextPC = s.regs.get? Register.nextPC ∧
  t.regs.get? Register.hart_state = s.regs.get? Register.hart_state ∧
  t.regs.get? Register.zkvm_misaligned_accesses = s.regs.get? Register.zkvm_misaligned_accesses ∧
  t.regs.get? Register.zkvm_halt = s.regs.get? Register.zkvm_halt ∧
  t.regs.get? Register.minstret_increment = s.regs.get? Register.minstret_increment ∧
  t.regs.get? Register.minstret = s.regs.get? Register.minstret

private theorem control_link_frame (s : MState) (rd : regidx) (link : BitVec 64) :
    ∃ t, (wX_bits rd link).run s = .ok () t ∧ TargetRegisterFrame s t := by
  have callback (r : Nat) (t : MState) :
      (xreg_write_callback (.Regidx (to_bits (l := 5) r)) link).run t = .ok () t := by
    rfl
  cases rd with
  | Regidx bits =>
    change ∃ t, (wX (.Regno (BitVec.toNatInt bits).toNat) link).run s = .ok () t ∧
      TargetRegisterFrame s t
    generalize (BitVec.toNatInt bits).toNat = n
    unfold wX
    dsimp only
    split <;> simp only [EStateM.run_bind, target_run_pure, target_write_reg] <;>
      try exact ⟨_, rfl, by simp [TargetRegisterFrame, target_get_put_other]⟩
    split <;> (first | rw [callback] | rw [target_run_pure]) <;>
      exact ⟨_, rfl, by simp [TargetRegisterFrame, target_get_put_other]⟩

private theorem control_exec_retires (s : MState) (c : NativeTarget)
    (pc link a b : BitVec 64)
    (reads : c.reads s a b)
    (word : ∀ t, c.destination pc a b = some t → BitVec.access t 0 = 0#1 ∧ BitVec.access t 1 = 0#1)
    (currentPc : s.regs.get? Register.PC = some pc)
    (nextPc : s.regs.get? Register.nextPC = some link)
    (zcaOff : (currentlyEnabled .Ext_Zca).run s = .ok false s)
    (landingOff : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    ∃ t, (execute c.instruction).run s = .ok (.Retire_Success ()) t ∧
      t.regs.get? Register.nextPC = some ((c.destination pc a b).getD link) ∧
      t.regs.get? Register.hart_state = s.regs.get? Register.hart_state ∧
      t.regs.get? Register.zkvm_misaligned_accesses = s.regs.get? Register.zkvm_misaligned_accesses ∧
      t.regs.get? Register.zkvm_halt = s.regs.get? Register.zkvm_halt ∧
      t.regs.get? Register.minstret_increment = s.regs.get? Register.minstret_increment ∧
      t.regs.get? Register.minstret = s.regs.get? Register.minstret := by
  cases c with
  | branch imm rs1 rs2 op =>
    obtain ⟨left, right⟩ := reads
    simp only [NativeTarget.instruction, execute, NativeTarget.destination] at word ⊢
    rw [branch_uses_target_only_when_taken _ _ _ _ _ _ _ _ left right currentPc]
    split
    next taken =>
      let target := pc + sign_extend (m := 64) imm
      have bits := word target (by rw [if_pos taken])
      erw [jump_to_word_retires s target bits.1 bits.2 zcaOff]
      refine ⟨targetPut s Register.nextPC target, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [target_get_put_other] <;> rfl
    next notTaken =>
      exact ⟨s, rfl, nextPc, rfl, rfl, rfl, rfl, rfl⟩
  | jal imm rd =>
    let target := pc + sign_extend (m := 64) imm
    have bits := word target rfl
    let jumped := targetPut s Register.nextPC target
    obtain ⟨t, wrote, frame⟩ := control_link_frame jumped rd link
    refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (execute_JAL imm rd).run s = _
      simp only [execute_JAL, get_next_pc, EStateM.run_bind, target_read_reg _ _ nextPc,
        target_read_reg _ _ currentPc]
      erw [jump_to_word_retires s target bits.1 bits.2 zcaOff]
      change (wX_bits rd link >>= fun _ => pure (ExecutionResult.Retire_Success ())).run jumped = _
      rw [EStateM.run_bind]
      erw [wrote]
      rfl
    all_goals
      obtain ⟨n, h, m, k, f, r⟩ := frame
      first | simpa [jumped, target_get_put_other] using n
            | simpa [jumped, target_get_put_other] using h
            | simpa [jumped, target_get_put_other] using m
            | simpa [jumped, target_get_put_other] using k
            | simpa [jumped, target_get_put_other] using f
            | simpa [jumped, target_get_put_other] using r
  | jalr imm rs1 rd =>
    let target := BitVec.update (a + sign_extend (m := 64) imm) 0 0#1
    have bits := word target rfl
    let jumped := targetPut s Register.nextPC target
    obtain ⟨t, wrote, frame⟩ := control_link_frame jumped rd link
    have elp : (update_elp_state rs1).run s = .ok () s := by
      unfold update_elp_state
      rw [EStateM.run_bind, landingOff]
      rfl
    refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (execute_JALR imm rs1 rd).run s = _
      have base : (rX_bits rs1).run s = .ok a s := reads
      simp only [execute_JALR, get_next_pc, EStateM.run_bind, elp,
        target_read_reg _ _ nextPc, base, target_run_pure]
      erw [jump_to_word_retires s target bits.1 bits.2 zcaOff]
      change (wX_bits rd link >>= fun _ => pure (ExecutionResult.Retire_Success ())).run jumped = _
      rw [EStateM.run_bind]
      erw [wrote]
      rfl
    all_goals
      obtain ⟨n, h, m, k, f, r⟩ := frame
      first | simpa [jumped, target_get_put_other] using n
            | simpa [jumped, target_get_put_other] using h
            | simpa [jumped, target_get_put_other] using m
            | simpa [jumped, target_get_put_other] using k
            | simpa [jumped, target_get_put_other] using f
            | simpa [jumped, target_get_put_other] using r

/-- Every untaken branch continues at PC+4; every taken aligned branch and
aligned JAL/JALR continues at its architectural target (distinct from the
reserved trap vector), with no scalar-access increment. -/
theorem native_control_continues (s : MState) (c : NativeTarget)
    (pc previous left right retired : BitVec 64) (increment : Bool) (word : BitVec 32)
    (fuel : Nat)
    (boundary : NativeTargetBoundary s c pc previous increment word)
    (retiredStored : s.regs.get? Register.minstret = some retired)
    (reads : c.reads (targetFallthrough (preparedTargetStep s increment) pc) left right)
    (alignedTarget : ∀ t, c.destination pc left right = some t →
      BitVec.access t 0 = 0#1 ∧ BitVec.access t 1 = 0#1)
    (notVector : (c.destination pc left right).getD (BitVec.addInt pc 4) ≠ zkvm_trap_vector)
    (zcaOff : let ready := targetFallthrough (preparedTargetStep s increment) pc
      (currentlyEnabled .Ext_Zca).run ready = .ok false ready)
    (landingOff : let ready := targetFallthrough (preparedTargetStep s increment) pc
      (currentlyEnabled .Ext_Zicfilp).run ready = .ok false ready) :
    ∃ t, step s = .ok t ∧ (runFinal (fuel + 1) s) = runFinal fuel t ∧ haltOf t = none ∧
      misalignedCount t = previous.toNat ∧
      t.regs.get? Register.PC = some ((c.destination pc left right).getD (BitVec.addInt pc 4)) := by
  let pre := preparedTargetStep s increment
  let ready := targetFallthrough pre pc
  have prePc := control_get_pre (by decide) boundary.pcStored increment
  have preActive := control_get_pre (by decide) boundary.active increment
  obtain ⟨executed, exec, next, activeFrame, countFrame, haltFrame, flagFrame, retiredFrame⟩ :=
    control_exec_retires ready c pc (BitVec.addInt pc 4) left right reads alignedTarget
      (control_get_fallthrough (by decide) prePc pc) (target_get_put_self ..) zcaOff landingOff
  have atHart := run_hart_active_base pre pre pre executed .Machine pc word c.instruction
    (.Retire_Success ()) (control_get_pre (by decide) boundary.machine increment)
    boundary.noInterrupt boundary.fetch boundary.decode
    (control_get_pre (by decide) boundary.landing increment) prePc exec (by intro i h; cases h)
  obtain ⟨after, stepped, delivered, countAfter, haltAfter, _⟩ :=
    try_step_retires_base s executed increment word _ retired boundary.machine boundary.permission
      preActive atHart (activeFrame.trans (control_get_fallthrough (by decide) preActive pc)) next
      (flagFrame.trans (control_get_fallthrough (by decide) (target_get_put_self ..) pc))
      (retiredFrame.trans (control_get_fallthrough (by decide)
        (control_get_pre (by decide) retiredStored increment) pc))
  obtain ⟨one, continued, running, count⟩ :=
    target_run_continues s after pc _ previous fuel boundary.running boundary.pcStored boundary.unbound
      (control_counter_precheck _ _ _ _ boundary.pcStored boundary.aligned boundary.probe boundary.probeDecode)
      stepped delivered notVector
      (haltAfter.trans (haltFrame.trans (control_get_fallthrough (by decide)
        (control_get_pre (by decide) boundary.running increment) pc)))
      (countAfter.trans (countFrame.trans (control_get_fallthrough (by decide)
        (control_get_pre (by decide) boundary.count increment) pc)))
  exact ⟨after, one, continued, running, count, delivered⟩


end ZkvmRef
