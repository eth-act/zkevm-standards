import ZkvmRef.Proofs.Target

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

private def putMisa (s : MState) (value : BitVec 64) : MState :=
  {s with regs := s.regs.insert Register.misa value}

private theorem readMisa (s : MState) (value : BitVec 64)
    (stored : s.regs.get? Register.misa = some value) :
    (Sail.readReg Register.misa).run s = .ok value s := by
  unfold Sail.readReg PreSail.readReg
  rw [EStateM.run_bind, show (get : SailM MState).run s = .ok s s from rfl]
  simp only [stored]
  rfl

private theorem readPutMisa (s : MState) (value : BitVec 64) :
    (Sail.readReg Register.misa).run (putMisa s value) = .ok value (putMisa s value) :=
  readMisa _ _ (by simp [putMisa, Std.ExtDHashMap.get?_insert_self])

private theorem writeMisa (s : MState) (value : BitVec 64) :
    (Sail.writeReg Register.misa value).run s = .ok () (putMisa s value) := rfl


private theorem observeMisa (s : MState) (word : BitVec 64)
    (bits : _get_Misa_I word = 1#1 ∧ _get_Misa_M word = 1#1 ∧ _get_Misa_C word = 0#1) :
    ∃ t word', (pure () : SailM Unit).run (putMisa s word) = .ok () t ∧
      t.regs.get? Register.misa = some word' ∧
      _get_Misa_I word' = 1#1 ∧ _get_Misa_M word' = 1#1 ∧ _get_Misa_C word' = 0#1 :=
  ⟨putMisa s word, word, rfl, by simp [putMisa, Std.ExtDHashMap.get?_insert_self], bits⟩
/-- The feature reset called by `init_model` installs base I and M, not C.
The argument is any prior value of the register needed by the reset routine. -/
theorem rv64im_reset_misa (s : MState) (old : BitVec 64)
    (stored : s.regs.get? Register.misa = some old) :
    ∃ t word, (reset_misa ()).run s = .ok () t ∧ t.regs.get? Register.misa = some word ∧
      _get_Misa_I word = 1#1 ∧ _get_Misa_M word = 1#1 ∧ _get_Misa_C word = 0#1 := by
  simp only [reset_misa, EStateM.run_bind, readMisa s old stored, writeMisa,
    hartSupports, LeanRV64DExecutable.Functions.base_E_enabled, bool_to_bit,
    Bool.false_and, Bool.false_eq_true, if_false,
    show (pure () : SailM Unit).run _ = .ok () _ from rfl]
  repeat (rw [readPutMisa]; dsimp only)
  have callback (t : MState) (word : BitVec 64) :
      (csr_name_write_callback "misa" word).run t = .ok () t := by rfl
  rw [callback]
  apply observeMisa
  have oneBit (a b : BitVec 1) (h : a.getLsbD 0 = b.getLsbD 0) : a = b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    have : i = 0 := by omega
    simpa [this] using h
  refine ⟨oneBit _ _ ?_, oneBit _ _ ?_, oneBit _ _ ?_⟩ <;>
    simp [_get_Misa_I, _get_Misa_M, _get_Misa_C, _get_Misa_E, Sail.BitVec.extractLsb,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', bool_bit_forwards]

/-- These state-dependent feature queries reduce to the RV64 configuration
used by both the control-flow target check and the fetch path. With Zca off,
those paths require a four-byte instruction address (IALIGN=32). -/
theorem rv64_target_feature_checks (s : MState) (misaValue : BitVec 64)
    (stored : s.regs.get? Register.misa = some misaValue) :
    LeanRV64DExecutable.Functions.xlen = 64 ∧ (currentlyEnabled .Ext_Zca).run s = .ok false s ∧
      (currentlyEnabled .Ext_Zicclsm).run s = .ok true s := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [currentlyEnabled, currentlyEnabled]
    simp only [hartSupports, EStateM.run_bind, readMisa s misaValue stored, Bool.false_and]
    rfl
  · rw [currentlyEnabled]
    rw [hartSupports]
    rfl

private def putResetReg (s : MState) (r : Register) (v : RegisterType r) : MState :=
  {s with regs := s.regs.insert r v}

private theorem writeResetReg (s : MState) (r : Register) (v : RegisterType r) :
    (Sail.writeReg r v).run s = .ok () (putResetReg s r v) := rfl

private theorem readTargetReg (s : MState) (r : Register) (v : RegisterType r)
    (stored : s.regs.get? r = some v) : (Sail.readReg r).run s = .ok v s := by
  unfold Sail.readReg PreSail.readReg
  rw [EStateM.run_bind, show (get : SailM MState).run s = .ok s s from rfl]
  simp only [stored]
  rfl

/-- The native installer's actual reset writes the direct trap vector, disables
delegation and interrupts, and initializes the retired-instruction controls. -/
theorem native_target_reset_registers (s : MState) :
    ∃ t, (zkvm_reset ()).run s = .ok () t ∧
      t.regs.get? Register.mtvec = some (Mk_Mtvec zkvm_trap_vector) ∧
      t.regs.get? Register.medeleg = some 0#64 ∧
      t.regs.get? Register.mideleg = some 0#64 ∧
      t.regs.get? Register.mie = some 0#64 ∧
      t.regs.get? Register.mip = some 0#64 ∧
      t.regs.get? Register.mcountinhibit = some 0#32 ∧
      t.regs.get? Register.minstretcfg = some 0#64 ∧
      t.regs.get? Register.minstret = some 0#64 := by
  simp only [zkvm_reset, EStateM.run_bind, writeResetReg]
  exact ⟨_, rfl, by simp [putResetReg, Std.ExtDHashMap.get?_insert],
    by simp [putResetReg, Std.ExtDHashMap.get?_insert, Mk_Medeleg, zeros],
    by simp [putResetReg, Std.ExtDHashMap.get?_insert, Mk_Minterrupts, zeros],
    by simp [putResetReg, Std.ExtDHashMap.get?_insert, Mk_Minterrupts, zeros],
    by simp [putResetReg, Std.ExtDHashMap.get?_insert, Mk_Minterrupts, zeros],
    by simp [putResetReg, Std.ExtDHashMap.get?_insert, Mk_Counterin, zeros],
    by simp [putResetReg, Std.ExtDHashMap.get?_insert, Mk_CountSmcntrpmf, zeros],
    by simp [putResetReg, Std.ExtDHashMap.get?_insert, zeros]⟩

/-- The generated query reads the machine security CSR even though Zicfilp is
disabled by the pinned build. Neither its stored value nor the register operands
select a landing-pad check. -/
theorem native_machine_landing_pad_disabled (s : MState) (security : BitVec 64)
    (machine : s.regs.get? Register.cur_privilege = some .Machine)
    (stored : s.regs.get? Register.mseccfg = some security) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  have zicsr : (currentlyEnabled .Ext_Zicsr).run s = .ok false s := by
    rw [currentlyEnabled] <;> try (intro h; cases h)
    rw [hartSupports]
    rfl
  have lpe : (get_xLPE .Machine).run s = .ok (bool_bit_backwards (_get_Seccfg_MLPE security)) s := by
    rw [get_xLPE, EStateM.run_bind, readTargetReg _ _ _ stored]
    rfl
  rw [currentlyEnabled]
  simp only [EStateM.run_bind, zicsr, readTargetReg _ _ _ machine, lpe, Bool.false_and]
  rfl

/-- The reset's `mcountinhibit` and `minstretcfg` let machine-mode instructions
retire; an exception is still not retired by `try_step`. -/
theorem native_machine_retirement_enabled (s : MState)
    (inhibit : s.regs.get? Register.mcountinhibit = some 0#32)
    (config : s.regs.get? Register.minstretcfg = some 0#64) :
    (should_inc_minstret .Machine).run s = .ok true s := by
  simp only [should_inc_minstret, EStateM.run_bind,
    readTargetReg _ _ _ inhibit, readTargetReg _ _ _ config]
  rfl

private theorem native_supervisor_disabled (s : MState) (misaValue : BitVec 64)
    (stored : s.regs.get? Register.misa = some misaValue) :
    (currentlyEnabled .Ext_S).run s = .ok false s := by
  have zicsr : (currentlyEnabled .Ext_Zicsr).run s = .ok false s := by
    rw [currentlyEnabled] <;> try (intro h; cases h)
    rw [hartSupports]
    rfl
  rw [currentlyEnabled]
  simp only [hartSupports, EStateM.run_bind, readMisa _ _ stored, zicsr, Bool.false_and]
  rfl

/-- In the reset's interrupt mask and delegation state, the actual active
machine-hart dispatch cannot observe an interrupt, even if a signal is asserted. -/
theorem native_machine_no_pending_interrupt (s : MState) (misaValue mipValue status : BitVec 64)
    (signal : BitVec 1)
    (misaStored : s.regs.get? Register.misa = some misaValue)
    (mipStored : s.regs.get? Register.mip = some mipValue)
    (mieStored : s.regs.get? Register.mie = some 0#64)
    (delegation : s.regs.get? Register.mideleg = some 0#64)
    (statusStored : s.regs.get? Register.mstatus = some status)
    (signalStored : s.regs.get? Register.sig_meip = some signal) :
    (dispatchInterrupt .Machine).run s = .ok none s := by
  have supervisor := native_supervisor_disabled _ _ misaStored
  let external := _update_Minterrupts_SEI (_update_Minterrupts_MEI 0#64 signal) 0#1
  have pending : (external_interrupts_pending ()).run s = .ok external s := by
    simp only [external_interrupts_pending, EStateM.run_bind, supervisor,
      readTargetReg _ _ _ signalStored, Bool.false_eq_true, if_false]
    rfl
  have readPending : (read_mip .IncludePlatformInterrupts).run s = .ok (mipValue ||| external) s := by
    simp only [read_mip, EStateM.run_bind, readTargetReg _ _ _ mipStored, pending]
    rfl
  have getPending : (getPendingSet .Machine).run s = .ok none s := by
    have pureStep {α : Type} (x : α) : (pure x : SailM α).run s = .ok x s := rfl
    simp only [getPendingSet, EStateM.run_bind, supervisor, Sail.assert, PreSail.assert,
      readTargetReg _ _ _ delegation, Bool.false_or, show zeros (n := 64) = 0#64 from rfl,
      beq_self_eq_true, if_true, pureStep]
    rw [readPending]
    repeat first
      | rw [readTargetReg _ _ _ mieStored]
      | rw [readTargetReg _ _ _ delegation]
      | rw [readTargetReg _ _ _ statusStored]
      | rw [pureStep]
      | dsimp only
    simp [BitVec.and_zero] <;> rfl
  rw [dispatchInterrupt, EStateM.run_bind, getPending]
  rfl

private theorem targetReset_lift_bind {ε α β : Type} (s : MState) (action : SailM α)
    (next : α → ExceptT ε SailM β) :
    ((liftM action >>= next).run).run s = match action.run s with
      | .ok a t => (next a).run.run t
      | .error e t => .error e t := by
  change (((action >>= fun a => pure (Except.ok a)) : SailM (Except ε α)) >>=
    ExceptT.bindCont next).run s = _
  simp only [EStateM.run_bind]
  cases action.run s <;> rfl

/-- Without Zca or Ziccif, an aligned 32-bit instruction is fetched by two
actual halfword reads, in little-endian order. Premises concern the checked
instruction-memory reads, not a decoded result or an ISA step. -/
theorem native_word_fetch_from_halfwords (s : MState) (pc misaValue : BitVec 64)
    (lo hi : BitVec 16)
    (pcStored : s.regs.get? Register.PC = some pc)
    (misaStored : s.regs.get? Register.misa = some misaValue)
    (bitZero : BitVec.access pc 0 = 0#1) (bitOne : BitVec.access pc 1 = 0#1)
    (base : Sail.BitVec.extractLsb lo 1 0 = 3#2)
    (firstHalf : (fetch_bytes pc pc 2).run s = .ok (.FetchBytes_Success lo) s)
    (secondHalf : (fetch_bytes pc (BitVec.addInt pc 2) 2).run s = .ok (.FetchBytes_Success hi) s) :
    (fetch ()).run s = .ok (.F_Base (hi ++ lo)) s := by
  have noZca := (rv64_target_feature_checks _ _ misaStored).2.1
  have noZiccif : (currentlyEnabled .Ext_Ziccif).run s = .ok false s := by
    rw [currentlyEnabled, hartSupports]
    rfl
  have noHook : ext_fetch_check_pc pc pc = none := rfl
  have notRvc : isRVC lo = false := by simp [isRVC, base, LeanRV64DExecutable.Functions.not]
  simp only [fetch, show get_config_rvfi () = false from rfl, Bool.false_eq_true, if_false,
    SailME.run, PreSail.PreSailME.run, EStateM.run_bind, targetReset_lift_bind,
    readTargetReg _ _ _ pcStored, noHook, pure_bind, bitZero, bitOne, noZca, noZiccif,
    bne_self_eq_false, Bool.false_and, Bool.false_or, Bool.and_false, firstHalf, notRvc, secondHalf]
  rfl

/-- The native installer maps RW regions as main memory and does not request
an alignment exception for scalar loads and stores in those regions.
This does not waive footprint, permission, or initialized-byte checks. -/
theorem native_rw_region_scalar_permissions (r : zkvm_region)
    (rw : r.perm = .ZKVM_PERM_RW) :
    (zkvm_pma_region r).attributes.mem_type = .MainMemory ∧
      (zkvm_pma_region r).attributes.readable = true ∧
      (zkvm_pma_region r).attributes.writable = true ∧
      (zkvm_pma_region r).attributes.executable = false ∧
      (zkvm_pma_region r).attributes.misaligned_exceptions.load_store = none := by
  simp [zkvm_pma_region, rw] <;> rfl

/-- Build the control-flow boundary from an aligned instruction's checked
halfword reads and the native register controls. The probe is independently a
four-byte read; the two halfword checks do not imply this access succeeds. -/
theorem native_target_boundary_of_checked_halfwords (s : MState) (c : NativeTarget)
    (pc previous misaValue mipValue status : BitVec 64) (signal : BitVec 1) (lo hi : BitVec 16)
    (machine : s.regs.get? Register.cur_privilege = some .Machine)
    (active : s.regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (running : s.regs.get? Register.zkvm_halt = some none)
    (count : s.regs.get? Register.zkvm_misaligned_accesses = some previous)
    (pcStored : s.regs.get? Register.PC = some pc)
    (bitZero : BitVec.access pc 0 = 0#1) (bitOne : BitVec.access pc 1 = 0#1)
    (unbound : (zkvm_host_at pc).run s = .ok none s)
    (landing : s.regs.get? Register.elp = some (landing_pad_bits_backwards .NO_LP_EXPECTED))
    (misaStored : s.regs.get? Register.misa = some misaValue)
    (mipStored : s.regs.get? Register.mip = some mipValue)
    (mieStored : s.regs.get? Register.mie = some 0#64)
    (delegation : s.regs.get? Register.mideleg = some 0#64)
    (statusStored : s.regs.get? Register.mstatus = some status)
    (signalStored : s.regs.get? Register.sig_meip = some signal)
    (inhibit : s.regs.get? Register.mcountinhibit = some 0#32)
    (config : s.regs.get? Register.minstretcfg = some 0#64)
    (base : Sail.BitVec.extractLsb lo 1 0 = 3#2)
    (firstHalf : let pre := preparedTargetStep s true
      (fetch_bytes pc pc 2).run pre = .ok (.FetchBytes_Success lo) pre)
    (secondHalf : let pre := preparedTargetStep s true
      (fetch_bytes pc (BitVec.addInt pc 2) 2).run pre = .ok (.FetchBytes_Success hi) pre)
    (probe : (vmem_read_addr (.Virtaddr pc) 4 (.InstructionFetch ()) false false false).run s =
      .ok (.Ok (hi ++ lo)) s)
    (probeDecode : (ext_decode (hi ++ lo)).run s = .ok c.instruction s)
    (decode : let pre := preparedTargetStep s true
      (ext_decode (hi ++ lo)).run pre = .ok c.instruction pre) :
    NativeTargetBoundary s c pc previous true (hi ++ lo) := by
  have frame {r : Register} {v : RegisterType r} (different : Register.minstret_increment ≠ r)
      (stored : s.regs.get? r = some v) : (preparedTargetStep s true).regs.get? r = some v := by
    change (putResetReg s Register.minstret_increment true).regs.get? r = _
    simpa [putResetReg, Std.ExtDHashMap.get?_insert, different] using stored
  have aligned : Sail.BitVec.extractLsb pc 1 0 = 0#2 := by
    have low0 := congrArg (fun x : BitVec 1 => x.getLsbD 0) bitZero
    have low1 := congrArg (fun x : BitVec 1 => x.getLsbD 0) bitOne
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have index : i = 0 ∨ i = 1 := by omega
    rcases index with rfl | rfl
    · simpa [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.access] using low0
    · simpa [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.access] using low1
  exact {
    machine, active, running, count, pcStored, aligned, unbound, landing, probe, probeDecode, decode
    permission := native_machine_retirement_enabled s inhibit config
    noInterrupt := native_machine_no_pending_interrupt _ _ _ _ _
      (frame (by decide) misaStored) (frame (by decide) mipStored)
      (frame (by decide) mieStored) (frame (by decide) delegation)
      (frame (by decide) statusStored) (frame (by decide) signalStored)
    fetch := native_word_fetch_from_halfwords _ pc _ lo hi
      (frame (by decide) pcStored) (frame (by decide) misaStored) bitZero bitOne base firstHalf secondHalf
  }

end ZkvmRef
