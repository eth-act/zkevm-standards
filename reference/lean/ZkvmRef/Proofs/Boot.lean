import ZkvmRef.Proofs.ElfParsing
import Lean

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

open Lean Elab Tactic Meta in
elab "name_run_state " hypothesis:ident " as " name:ident : tactic => withMainContext do
  let field ← getFVarId hypothesis
  let some (_, lhs, _) := (← inferType (.fvar field)).eq?
    | throwError "expected a model-state equation"
  let some state := lhs.getAppArgs.back?
    | throwError "expected Sail run state"
  let goal ← (← getMainGoal).define name.getId (← inferType state) state
  let (_, remaining) ← goal.intro1P
  replaceMainGoal [remaining]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem installer_returns_from_initialized_controls {length : Nat}
    (state : MState) (profile : MemoryProfile) (image : Image) (file : Vector (BitVec 8) length)
    (misa : RegisterType Register.misa) (status : RegisterType Register.mstatus)
    (seccfg : RegisterType Register.mseccfg)
    (readMisa : state.regs.get? Register.misa = some misa)
    (readStatus : state.regs.get? Register.mstatus = some status)
    (readSecurity : state.regs.get? Register.mseccfg = some seccfg)
    (sizes : ∀ segment ∈ image.elf.phdrs, segment.ptype = 1 →
        0 ≤ segment.filesz ∧ segment.filesz ≤ segment.memsz) :
    ∃ final, (zkvm_install profile image file).run state = .ok () final ∧
      final.regs.get? Register.zkvm_profile = some profile ∧
      final.regs.get? Register.pma_regions = some (zkvm_pma_regions image.regions) ∧
      final.regs.get? Register.PC = some (to_bits_truncate image.elf.entry) ∧
      final.mem = List.foldl (segmentFileWrites file) state.mem image.elf.phdrs := by
  have statusTrace (value : BitVec 64) (candidate : MState) :
      (long_csr_write_callback "mstatus" "mstatush" value).run candidate = .ok () candidate := by rfl
  have isaTrace (value : BitVec 64) (candidate : MState) :
      (csr_name_write_callback "misa" value).run candidate = .ok () candidate := by rfl
  have causeTrace (value : BitVec 64) (candidate : MState) :
      (csr_name_write_callback "mcause" value).run candidate = .ok () candidate := by rfl
  simp [zkvm_install, EStateM.run_bind, write_register_state, set_pc_reset_address, zkvm_reset, reset,
    reset_sys, reset_misa, reset_tvecs, reset_elp, reset_vmem, reset_TLB, reset_stateen,
    cancel_reservation, hartSupports.eq_def, ext_reset,
    plat_mtvec_direct_mode_supported,
    plat_stvec_direct_mode_supported,
    statusTrace, isaTrace, causeTrace]
  repeat' (rw [read_register_state]; simp [Std.ExtDHashMap.get?_insert, beq_iff_eq,
    readMisa, readStatus])
  generalize resetRun : (reset_pmp ()).run _ = returned
  name_run_state resetRun as before
  have cfgReady : before.regs.get? Register.pmpcfg_n =
      some (vectorInit (Mk_Pmpcfg_ent zeros)) := by
    simp [before, Std.ExtDHashMap.get?_insert, beq_iff_eq]
  obtain ⟨after, _, succeeded, memory, _, preserved⟩ :=
    reset_pmp_preserves_other_registers_and_memory before _ cfgReady
  rw [succeeded] at resetRun
  subst returned
  simp only
  repeat' (rw [read_register_state]; simp [preserved, before, Std.ExtDHashMap.get?_insert, beq_iff_eq, readSecurity])
  rw [segment_loading_refines _ _ _ sizes]
  simp [before, memory, preserved, Std.ExtDHashMap.get?_insert, beq_iff_eq, trunc,
    Sail.BitVec.truncate]

/-- Once validation produces an admissible image and the input fits, the
actual loader can boot it from every allowed initial GPR assignment. -/
theorem validated_image_boots (profile : MemoryProfile) (elf input : ByteArray)
    (gprs : Gprs) (image : Image) (validated : validate profile elf = .ok image)
    (sizes : ∀ segment ∈ image.elf.phdrs, segment.ptype = 1 →
      0 ≤ segment.filesz ∧ segment.filesz ≤ segment.memsz)
    (fits : input.size ≤ profile.input.size.toNat) :
    ∃ final, boot profile elf input gprs = .ok final := by
  obtain ⟨starting, initialized, misa, status, security⟩ := initial_has_reset_controls gprs
  simp only [resetControls] at misa status security
  obtain ⟨misaValue, misaReady⟩ := Option.isSome_iff_exists.mp misa
  obtain ⟨statusValue, statusReady⟩ := Option.isSome_iff_exists.mp status
  obtain ⟨securityValue, securityReady⟩ := Option.isSome_iff_exists.mp security
  obtain ⟨loaded, installed, profileReady, _⟩ := installer_returns_from_initialized_controls
    starting profile image (byteVector elf) misaValue statusValue securityValue misaReady statusReady securityReady sizes
  have loadedResult : load profile elf starting = .ok loaded := by
    unfold load
    rw [validated]
    change install profile image elf starting = .ok loaded
    simp [install, runM, installed]
    rfl
  have inputReady := provide_input_exact loaded profile (byteVector input) profileReady fits
  have inputResult : ∃ ready, provideInput input loaded = .ok ready := by
    unfold provideInput runM
    rw [inputReady]
    exact ⟨_, rfl⟩
  obtain ⟨ready, finalInput⟩ := inputResult
  refine ⟨ready, ?_⟩
  unfold boot
  rw [initialized]
  change (load profile elf starting >>= provideInput input) = .ok ready
  rw [loadedResult]
  exact finalInput

/-- Every ELF accepted by the loader boots from each permitted register
assignment when the private input fits the chosen profile. -/
theorem accepted_elf_boots (profile : MemoryProfile) (elf input : ByteArray) (gprs : Gprs)
    (image : Image) (accepted : validate profile elf = .ok image)
    (fits : input.size ≤ profile.input.size.toNat) :
    ∃ final, boot profile elf input gprs = .ok final := by
  cases validated : zkvm_validate profile (byteVector elf) with
  | Err message => simp [validate, validated] at accepted
  | Ok returned =>
    have imageMatch : returned = image := by simpa [validate, validated] using accepted
    subst returned
    exact validated_image_boots profile elf input gprs image accepted
      (validated_sizes_fit_segment_memory profile (byteVector elf) image validated) fits

end ZkvmRef
