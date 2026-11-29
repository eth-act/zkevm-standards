import ZkvmRef.LoaderSpec
import ZkvmRef.Proofs.Run

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

private theorem exec_flag_iff (ph : zkvm_phdr) :
    zkvm_is_exec ph = true ↔ ph.flags.getLsbD 0 = true := by
  have mask : ZKVM_PF_X = 1#32 := rfl
  have zero : (zeros : BitVec 32) = 0#32 := rfl
  simp [zkvm_is_exec, mask, zero, ← BitVec.toNat_inj, BitVec.getLsbD]

/-- Entry containment in the actual compiled search is byte-exact. The
independent predicate talks about the ELF permission bit. -/
theorem entry_in_exec_iff (entry : Int) (headers : List zkvm_phdr) :
    zkvm_entry_in_exec entry headers = true ↔ ∃ ph ∈ headers,
      ph.flags.getLsbD 0 = true ∧ ph.vaddr ≤ entry ∧ entry < ph.vaddr + ph.memsz := by
  induction headers with
  | nil => simp [zkvm_entry_in_exec]
  | cons header rest ih =>
    simp only [zkvm_entry_in_exec, Bool.or_eq_true, Bool.and_eq_true, exec_flag_iff,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (head | ⟨ph, mem, tail⟩)
      · exact ⟨header, Or.inl rfl, head⟩
      · exact ⟨ph, Or.inr mem, tail⟩
    · rintro ⟨ph, eq | mem, contains⟩
      · exact Or.inl (eq ▸ contains)
      · exact Or.inr ⟨ph, mem, contains⟩


/-- Only loadable entries may contribute bytes to the ELF memory image. -/
theorem load_headers_iff (header : zkvm_phdr) (headers : List zkvm_phdr) :
    header ∈ zkvm_loads headers ↔ header ∈ headers ∧ header.ptype = 1 := by
  induction headers with
  | nil => simp [zkvm_loads]
  | cons h hs ih =>
    simp only [zkvm_loads, zkvm_is_load, beq_iff_eq, show ZKVM_PT_LOAD = 1 from rfl]
    split
    · rename_i isLoad
      simp only [List.mem_cons, ih]
      grind
    · rename_i other
      simp only [List.mem_cons, ih]
      grind

/-- Successful segment checks bound all file slices by the input size, without
performing endpoint arithmetic in fixed-width registers. Offset and size
nonnegativity are a separate property of parsing the unsigned ELF fields. -/
theorem checked_segment_ends_in_file (p : MemoryProfile) (length : Int)
    (headers : List zkvm_phdr) (checked : zkvm_check_segments p length headers = none) :
    ∀ h ∈ headers, h.filesz ≤ h.memsz ∧ h.offset + h.filesz ≤ length := by
  induction headers with
  | nil => simp
  | cons h hs ih =>
    simp only [zkvm_check_segments] at checked
    split at checked
    · contradiction
    · rename_i hasSize
      split at checked
      · contradiction
      · rename_i inFile
        simp only [List.forall_mem_cons]
        refine ⟨⟨by simpa using hasSize, by simpa using inFile⟩, ?_⟩
        split at checked <;> try contradiction
        split at checked <;> try contradiction
        split at checked <;> try contradiction
        split at checked <;> try contradiction
        all_goals split at checked <;> first | contradiction | exact ih checked

/-- The generated single-byte physical write used by the loader is total and
changes precisely that byte in the pinned Sail state. -/
theorem loader_byte_write_exact (state : MState) (address : BitVec 64) (data : BitVec 8) :
    (write_ram .Write_plain (.Physaddr address) 1 data default_meta).run state =
      .ok true {state with mem := state.mem.insert address.toNat data} := by
  show (write_ram .Write_plain (.Physaddr address) 1 data default_meta).run state =
      .ok true {state with mem := state.mem.insert address.toNat data}
  simp [write_ram, ConcurrencyInterfaceV1.sail_mem_write, PreSail.ConcurrencyInterfaceV1.sail_mem_write,
    PreSail.writeBytes, PreSail.writeByte]
  rfl

theorem loader_disjoint_byte_writes_commute (state : MState) (a b : BitVec 64)
    (x y : BitVec 8) (different : a ≠ b) :
    (do
      let _ ← write_ram .Write_plain (.Physaddr a) 1 x default_meta
      write_ram .Write_plain (.Physaddr b) 1 y default_meta : SailM Bool).run state =
    (do
      let _ ← write_ram .Write_plain (.Physaddr b) 1 y default_meta
      write_ram .Write_plain (.Physaddr a) 1 x default_meta : SailM Bool).run state := by
  simp only [EStateM.run_bind, loader_byte_write_exact]
  have keys : a.toNat ≠ b.toNat := fun same => different (BitVec.toNat_inj.mp same)
  have sameMemory : (state.mem.insert a.toNat x).insert b.toNat y =
      (state.mem.insert b.toNat y).insert a.toNat x := by
    apply Std.ExtHashMap.ext_getElem?
    intro byte
    simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq]
    by_cases atA : a.toNat = byte <;> by_cases atB : b.toNat = byte <;> simp_all
  rw [sameMemory]

private def loader_range (endExclusive : Nat) : IntRange :=
  { start := 0, stop := (endExclusive : Int) - 1 }

private theorem in_loader_range (limit cursor : Nat) :
    (cursor : Int) ∈ loader_range limit ↔ cursor < limit := by
  simp [loader_range, Membership.mem]
  omega

private theorem loader_range_loop_eq_list {m : Type → Type} [Monad m] {α : Type}
    (limit cursor : Nat) (state : α) (body : Int → α → m (ForInStep α))
    (remaining : Nat) (length : cursor + remaining = limit) :
    IntRange.forIn'.loop (loader_range limit) (fun i _ x => body i x) state (cursor : Int) (by simp [loader_range]) =
      forIn (List.range' cursor remaining) state (fun (i : Nat) x => body (i : Int) x) := by
  induction remaining generalizing cursor state with
  | zero =>
    have missing : ¬ (cursor : Int) ∈ loader_range limit := by
      rw [in_loader_range]
      omega
    rw [IntRange.forIn'.loop, dif_neg missing]
    rfl
  | succ rem ih =>
    have present : (cursor : Int) ∈ loader_range limit := by
      rw [in_loader_range]
      omega
    rw [IntRange.forIn'.loop, dif_pos present, List.range'_succ]
    rw [List.forIn_cons]
    congr 1
    funext step
    cases step with
    | done final => rfl
    | yield next =>
      exact ih (cursor + 1) next (by omega)

private theorem loader_range_eq_list {m : Type → Type} [Monad m] {α : Type}
    (length : Nat) (value : α) (body : Int → α → m (ForInStep α)) :
    forIn (loader_range length) value body =
      forIn (List.range' 0 length) value (fun (i : Nat) x => body (i : Int) x) := by
  change IntRange.forIn' (loader_range length) value (fun i _ x => body i x) = _
  rw [IntRange.forIn']
  exact loader_range_loop_eq_list length 0 value body length (by omega)

private def foreachByte {length : Nat} (file : Vector (BitVec 8) length) (offset : Int)
    (i : Nat) (address : BitVec 64) : SailM (ForInStep (BitVec 64)) := do
  let _ ← write_ram .Write_plain (.Physaddr address) 1 (sourceByte file (offset + i)) default_meta
  pure (.yield (Sail.BitVec.addInt address 1))

private theorem foldl_writes {length : Nat} (steps : List Nat)
    (state : MState) (address : BitVec 64) (file : Vector (BitVec 8) length) (offset : Int) :
    let expected := List.foldl (writeAtOffset file offset) (address, state.mem) steps
    (forIn steps address (foreachByte file offset)).run state =
      .ok expected.1 {state with mem := expected.2} := by
  induction steps generalizing state address with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons, List.forIn_cons, foreachByte, writeAtOffset, EStateM.run_bind,
      loader_byte_write_exact]
    have pureStep (tip : MState) :
        (pure (ForInStep.yield (Sail.BitVec.addInt address 1)) : SailM (ForInStep (BitVec 64))).run tip =
          .ok (.yield (Sail.BitVec.addInt address 1)) tip := rfl
    simp only [pureStep]
    exact ih _ _

/-- Every byte in the generated loader loop produces one ordered store. The
logical source is the input file extended with zero outside its file bounds. -/
theorem loader_byte_loop_refines {length : Nat} (state : MState) (address : BitVec 64)
    (file : Vector (BitVec 8) length) (offset : Int) (count : Nat) :
    let expected := List.foldl (writeAtOffset file offset) (address, state.mem) (List.range' 0 count)
    (zkvm_write_bytes address file offset (count : Int)).run state =
      .ok () {state with mem := expected.2} := by
  intro expected
  unfold zkvm_write_bytes
  change (do
    let _ ← (do
      let final ← forIn (loader_range count) address _
      pure final)
    pure () : SailM Unit).run state = _
  simp only [loader_range_eq_list]
  have stepMatches :
      (fun (i : Nat) (pos : BitVec 64) => do
        let byte : BitVec 8 :=
          if ((0 ≤b offset + (i : Int)) && (offset + (i : Int) <b (file.length : Int))) then
            file[offset + (i : Int)]!
          else zeros
        let _ ← write_ram .Write_plain (.Physaddr (zero_extend pos)) 1 byte default_meta
        let next ← pure (Sail.BitVec.addInt pos 1)
        pure ()
        pure (ForInStep.yield next)) = foreachByte file offset := by
    funext i pos
    simp [foreachByte, sourceByte, zero_extend]
    rfl
  simp only [pure_bind, bind_assoc] at stepMatches ⊢
  refine Eq.trans (b := (do
    let _ ← forIn (List.range' 0 count) address (foreachByte file offset)
    pure () : SailM Unit).run state) ?_ ?_
  · congr 2
    funext atState
    exact congrArg (fun body => (forIn (List.range' 0 count) address body : SailM (BitVec 64)).run atState) stepMatches
  · rw [EStateM.run_bind, foldl_writes]
    rfl

/-- The input installer copies only the supplied input and records its length.
The public output and the remainder of machine state are preserved. -/
theorem provide_input_exact {length : Nat} (state : MState) (profile : MemoryProfile)
    (input : Vector (BitVec 8) length)
    (installed : state.regs.get? Register.zkvm_profile = some profile)
    (fits : length ≤ profile.input.size.toNat) :
    let expected := List.foldl (writeAtOffset input 0) (profile.input.base, state.mem) (List.range' 0 length)
    (zkvm_provide_input input).run state =
      .ok true {state with
        mem := expected.2
        regs := state.regs.insert Register.zkvm_input_size (BitVec.ofNat 64 length)} := by
  intro expected
  have fitCheck : (length >b (Sail.BitVec.toNatInt profile.input.size).toNat) = false := by
    simp [Sail.BitVec.toNatInt, Nat.not_lt.mpr fits]
  have countEncoding : to_bits_truncate (l := 64) (length : Int) = BitVec.ofNat 64 length := by
    have fitsWidth : length < 2 ^ 64 := Nat.lt_of_le_of_lt fits profile.input.size.isLt
    have fitsExtended : length < 2 ^ 65 := by omega
    apply BitVec.toNat_inj.mp
    simp [to_bits_truncate, get_slice_int, BitVec.extractLsb', Nat.mod_eq_of_lt fitsWidth,
      Nat.mod_eq_of_lt fitsExtended]
  unfold zkvm_provide_input
  simp only [Vector.length, EStateM.run_bind,
    read_register_value (r := Register.zkvm_profile) state profile installed, fitCheck,
    Bool.false_eq_true, if_false, loader_byte_loop_refines, countEncoding]
  rfl

theorem oversized_input_leaves_state {length : Nat} (state : MState) (profile : MemoryProfile)
    (input : Vector (BitVec 8) length)
    (installed : state.regs.get? Register.zkvm_profile = some profile)
    (oversized : profile.input.size.toNat < length) :
    (zkvm_provide_input input).run state = .ok false state := by
  have limit : (length >b (Sail.BitVec.toNatInt profile.input.size).toNat) = true := by
    simpa [Sail.BitVec.toNatInt] using oversized
  unfold zkvm_provide_input
  simp only [Vector.length, EStateM.run_bind,
    read_register_value (r := Register.zkvm_profile) state profile installed, limit, if_true]
  rfl

/-- Loading the actual parsed segment list changes only the memory. It
processes the file slice and zero fill in that order for each PT_LOAD entry. -/
theorem segment_loading_refines {length : Nat} (state : MState) (file : Vector (BitVec 8) length)
    (segments : List zkvm_phdr)
    (bounds : ∀ segment ∈ segments, segment.ptype = 1 →
      0 ≤ segment.filesz ∧ segment.filesz ≤ segment.memsz) :
    (zkvm_write_segments file segments).run state =
      .ok () {state with mem := List.foldl (segmentFileWrites file) state.mem segments} := by
  induction segments generalizing state with
  | nil => cases state <;> rfl
  | cons header rest ih =>
    have restBounds : ∀ segment ∈ rest, segment.ptype = 1 →
        0 ≤ segment.filesz ∧ segment.filesz ≤ segment.memsz :=
      fun segment member => bounds segment (List.mem_cons_of_mem header member)
    by_cases load : header.ptype = 1
    · have valid := bounds header (List.mem_cons_self ..) load
      have fileLen : (header.filesz.toNat : Int) = header.filesz := Int.toNat_of_nonneg valid.1
      have bssLen : ((header.memsz - header.filesz).toNat : Int) = header.memsz - header.filesz :=
        Int.toNat_of_nonneg (by omega)
      simp only [zkvm_write_segments, zkvm_is_load, show ZKVM_PT_LOAD = 1 from rfl, load,
        beq_self_eq_true, if_true, List.foldl_cons, segmentFileWrites]
      let fileState := {state with mem :=
        (List.foldl (writeAtOffset file header.offset) (to_bits_truncate header.vaddr, state.mem)
          (List.range' 0 header.filesz.toNat)).2}
      let bssState := {fileState with mem :=
        (List.foldl (writeAtOffset file length)
          (to_bits_truncate (header.vaddr + header.filesz), fileState.mem)
          (List.range' 0 (header.memsz - header.filesz).toNat)).2}
      have copy : (zkvm_write_bytes (to_bits_truncate header.vaddr) file header.offset header.filesz).run state =
          .ok () fileState := by
        simpa only [fileLen, fileState] using
          loader_byte_loop_refines state (to_bits_truncate header.vaddr) file header.offset header.filesz.toNat
      have zero :
          (zkvm_write_bytes (to_bits_truncate (header.vaddr + header.filesz)) file length
            (header.memsz - header.filesz)).run fileState = .ok () bssState := by
        simpa only [bssLen, bssState] using
          loader_byte_loop_refines fileState (to_bits_truncate (header.vaddr + header.filesz)) file length
            (header.memsz - header.filesz).toNat
      simp only [Vector.length, EStateM.run_bind, copy, zero]
      exact ih bssState restBounds
    · have skip : zkvm_is_load header = false := by
        simp [zkvm_is_load, show ZKVM_PT_LOAD = 1 from rfl, load]
      simp [zkvm_write_segments, skip, List.foldl_cons, segmentFileWrites, load, ih _ restBounds]

def resetControls (state : MState) :=
  (state.regs.get? Register.misa, state.regs.get? Register.mstatus, state.regs.get? Register.mseccfg)

theorem gpr_write_preserves_reset_controls (state : MState) (word : BitVec 64) :
    ∀ register : Fin 32, ∃ final,
      (wX (.Regno register.val) word).run state = .ok () final ∧
      resetControls final = resetControls state := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  repeat' first
    | (refine ⟨_, rfl, ?_⟩; simp [resetControls, Std.ExtDHashMap.get?_insert, beq_iff_eq])
    | exact True.intro
    | constructor

private theorem write_register (state : MState) (r : Register) (value : RegisterType r) :
    (Sail.writeReg r value).run state = .ok () {state with regs := state.regs.insert r value} := rfl

private theorem read_reg_run (state : MState) (r : Register) :
    (Sail.readReg r).run state =
      match state.regs.get? r with
      | some value => .ok value state
      | none => .error .Unreachable state := by
  unfold Sail.readReg PreSail.readReg
  rw [EStateM.run_bind]
  rw [show (get : SailM MState).run state = .ok state state from rfl]
  dsimp only
  cases stored : state.regs.get? r <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem model_init_seeds_reset_controls : ∃ state,
    (sail_model_init ()).run (default : MState) = .ok () state ∧
    (resetControls state).1.isSome ∧ (resetControls state).2.1.isSome ∧ (resetControls state).2.2.isSome := by
  unfold sail_model_init
  simp [EStateM.run_bind, write_register,
    legalize_senvcfg, legalize_mseccfg, legalize_menvcfg,
    currentlyEnabled.eq_def, hartSupports.eq_def, LeanRV64DExecutable.Functions.not,
    Sail.assert, PreSail.assert, to_bits_checked, get_slice_int, initialize_registers, Sail.BitVec.toNatInt]
  repeat' (rw [read_reg_run]; simp [Std.ExtDHashMap.get?_insert, beq_iff_eq])
  simp [resetControls, Std.ExtDHashMap.get?_insert, beq_iff_eq]

private theorem gpr_loop_preserves_reset_controls (state : MState) (gprs : Gprs) (registers : List (Fin 31)) :
    ∃ final, (forIn registers () (fun (i : Fin 31) _ => do
      wX (.Regno (i.val + 1)) (gprs i)
      pure (ForInStep.yield ())) : SailM Unit).run state = .ok () final ∧ resetControls final = resetControls state := by
  induction registers generalizing state with
  | nil => exact ⟨state, rfl, rfl⟩
  | cons i rest ih =>
    obtain ⟨next, written, preserved⟩ := gpr_write_preserves_reset_controls state (gprs i)
      ⟨i.val + 1, by have within := i.isLt; omega⟩
    obtain ⟨final, done, after⟩ := ih next
    rw [List.forIn_cons]
    simp only [EStateM.run_bind, written]
    exact ⟨final, done, after.trans preserved⟩

/-- The pinned model initializes successfully for every permitted choice of guest GPRs. -/
theorem initial_has_reset_controls (gprs : Gprs) : ∃ state, initial gprs = .ok state ∧
    (resetControls state).1.isSome ∧ (resetControls state).2.1.isSome ∧ (resetControls state).2.2.isSome := by
  obtain ⟨initialized, started, seeds⟩ := model_init_seeds_reset_controls
  obtain ⟨state, registers, preserved⟩ := gpr_loop_preserves_reset_controls initialized gprs (List.finRange 31)
  refine ⟨state, ?_, ?_⟩
  · unfold initial runM
    simp only [EStateM.run_bind, started]
    rw [registers]
    rfl
  · simpa only [preserved] using seeds

theorem concrete_model_init_returns : ∃ state, (sail_model_init ()).run (default : MState) = .ok () state := by
  obtain ⟨state, initialized, _⟩ := model_init_seeds_reset_controls
  exact ⟨state, initialized⟩

theorem gpr_write_returns (state : MState) (number : Nat) (valid : number < 32) (word : BitVec 64) :
    ∃ final, (wX (.Regno number) word).run state = .ok () final := by
  obtain ⟨final, written, _⟩ := gpr_write_preserves_reset_controls state word ⟨number, valid⟩
  exact ⟨final, written⟩

theorem initial_returns (gprs : Gprs) : ∃ state, initial gprs = .ok state := by
  obtain ⟨state, initialized, _⟩ := initial_has_reset_controls gprs
  exact ⟨state, initialized⟩

private abbrev PmpConfiguration := RegisterType Register.pmpcfg_n

private def resetPmpEntry (previous : PmpConfiguration) (index : Nat) : PmpConfiguration :=
  vectorUpdate previous index
    (_update_Pmpcfg_ent_L
      (_update_Pmpcfg_ent_A previous[index]! (pmpAddrMatchType_encdec_forwards .OFF)) 0#1)

private def resetPmpBody (index : Nat) (_ : Unit) : SailM (ForInStep Unit) := do
  let current ← Sail.readReg Register.pmpcfg_n
  let prior ← Sail.readReg Register.pmpcfg_n
  let next ← Sail.writeReg Register.pmpcfg_n
    (vectorUpdate current (Int.ofNat index).toNat
      (_update_Pmpcfg_ent_L
        (_update_Pmpcfg_ent_A prior[(Int.ofNat index)]! (pmpAddrMatchType_encdec_forwards .OFF)) 0#1))
  pure (.yield next)

private theorem reset_pmp_body_total (state : MState) (index : Nat) (current : PmpConfiguration)
    (configured : state.regs.get? Register.pmpcfg_n = some current) :
    (resetPmpBody index ()).run state =
      .ok (.yield ()) {state with regs := state.regs.insert Register.pmpcfg_n (resetPmpEntry current index)} := by
  unfold resetPmpBody
  simp only [EStateM.run_bind, read_register_value (r := Register.pmpcfg_n) state current configured]
  rfl

private theorem reset_pmp_list_total (state : MState) (indices : List Nat) (current : PmpConfiguration)
    (configured : state.regs.get? Register.pmpcfg_n = some current) :
    ∃ after value, (forIn indices () resetPmpBody).run state = .ok () after ∧
      after.mem = state.mem ∧
      after.regs.get? Register.pmpcfg_n = some value ∧
      ∀ r : Register, r ≠ Register.pmpcfg_n → after.regs.get? r = state.regs.get? r := by
  induction indices generalizing state current with
  | nil => exact ⟨state, current, rfl, rfl, configured, fun _ _ => rfl⟩
  | cons index rest ih =>
    let next := {state with regs := state.regs.insert Register.pmpcfg_n (resetPmpEntry current index)}
    have nextPresent : next.regs.get? Register.pmpcfg_n = some (resetPmpEntry current index) :=
      Std.ExtDHashMap.get?_insert_self
    obtain ⟨after, value, updated, frame, check, outside⟩ := ih next _ nextPresent
    refine ⟨after, value, ?_, frame, check, ?_⟩
    · rw [List.forIn_cons, EStateM.run_bind, reset_pmp_body_total state index current configured]
      exact updated
    · intro r distinct
      rw [outside r distinct]
      simp [next, Std.ExtDHashMap.get?_insert, Ne.symm distinct]

theorem reset_pmp_preserves_other_registers_and_memory (state : MState) (current : PmpConfiguration)
    (configured : state.regs.get? Register.pmpcfg_n = some current) :
    ∃ after value, (reset_pmp ()).run state = .ok () after ∧
      after.mem = state.mem ∧
      after.regs.get? Register.pmpcfg_n = some value ∧
      ∀ r : Register, r ≠ Register.pmpcfg_n → after.regs.get? r = state.regs.get? r := by
  obtain ⟨after, value, loop, frame, pmp, outside⟩ :=
    reset_pmp_list_total state (List.range' 0 64) current configured
  refine ⟨after, value, ?_, frame, pmp, outside⟩
  unfold reset_pmp
  change (do
    let _ ← forIn (loader_range 64) () _
    pure () : SailM Unit).run state = _
  rw [loader_range_eq_list]
  simp only [pure_bind]
  change (do
    let _ ← forIn (List.range' 0 64) () resetPmpBody
    pure () : SailM Unit).run state = _
  rw [EStateM.run_bind, loop]
  rfl

end ZkvmRef
