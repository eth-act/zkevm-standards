import ZkvmRef.Proofs.Installation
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
    ∃ final, boot profile elf input gprs = .ok final ∧
      final.regs.get? Register.pma_regions = some (zkvm_pma_regions image.regions) := by
  obtain ⟨starting, initialized, misa, status, security⟩ := initial_has_reset_controls gprs
  simp only [resetControls] at misa status security
  obtain ⟨misaValue, misaReady⟩ := Option.isSome_iff_exists.mp misa
  obtain ⟨statusValue, statusReady⟩ := Option.isSome_iff_exists.mp status
  obtain ⟨securityValue, securityReady⟩ := Option.isSome_iff_exists.mp security
  obtain ⟨loaded, installed, profileReady, mapped, _⟩ := installer_returns_from_initialized_controls
    starting profile image (byteVector elf) misaValue statusValue securityValue misaReady statusReady securityReady sizes
  have loadedResult : load profile elf starting = .ok loaded := by
    unfold load
    rw [validated]
    change install profile image elf starting = .ok loaded
    simp [install, runM, installed]
    rfl
  have inputReady := provide_input_exact loaded profile (byteVector input) profileReady fits
  have inputResult : ∃ ready, provideInput input loaded = .ok ready ∧
      ready.regs.get? Register.pma_regions = some (zkvm_pma_regions image.regions) := by
    unfold provideInput runM
    rw [inputReady]
    refine ⟨_, rfl, ?_⟩
    have different : (Register.zkvm_input_size == Register.pma_regions) = false := rfl
    simp only [Std.ExtDHashMap.get?_insert, different, Bool.false_eq_true, dite_false, mapped]
  obtain ⟨ready, finalInput, finalMap⟩ := inputResult
  refine ⟨ready, ?_, finalMap⟩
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
    obtain ⟨final, booted, _⟩ := validated_image_boots profile elf input gprs image accepted
      (validated_sizes_fit_segment_memory profile (byteVector elf) image validated) fits
    exact ⟨final, booted⟩

private theorem validate_accepted {profile : MemoryProfile} {file : ByteArray} {image : Image}
    (accepted : validate profile file = .ok image) :
    zkvm_validate profile (byteVector file) = .Ok image := by
  cases result : zkvm_validate profile (byteVector file) with
  | Err error => simp [validate, result] at accepted
  | Ok read =>
    have same : read = image := by simpa [validate, result] using accepted
    subst read
    rfl

/-- Equal validated images and loaded bytes produce the same boot state,
including the host bindings and initial private input. -/
theorem equal_validated_programs_boot_identically (profile : MemoryProfile) (first second input : ByteArray)
    (gprs : Gprs) (image : Image)
    (firstAccepted : validate profile first = .ok image)
    (secondAccepted : validate profile second = .ok image)
    (loadedBytes : SegmentFileBytesMatch (byteVector first) (byteVector second) image.elf.phdrs) :
    boot profile first input gprs = boot profile second input gprs := by
  have sizes := validated_sizes_fit_segment_memory profile (byteVector first) image (validate_accepted firstAccepted)
  have identical := installation_depends_only_on_loaded_file_bytes profile image
    (byteVector first) (byteVector second) sizes loadedBytes
  have loads : load profile first = load profile second := by
    funext initialState
    unfold load
    rw [firstAccepted, secondAccepted]
    change install profile image first initialState = install profile image second initialState
    simp [install, identical]
  simp only [boot, loads]

/-- Changes outside checked header fields and loaded program bytes leave a
same-size accepted ELF's boot state unchanged. -/
theorem elf_section_metadata_does_not_change_boot (profile : MemoryProfile) (first second input : ByteArray)
    (gprs : Gprs) (image : Image) (firstAccepted : validate profile first = .ok image)
    (sameLength : first.size = second.size)
    (headerBytes : ElfHeaderBytesMatch (byteVector first) (byteVector second))
    (tableBytes : ∀ index, 0 ≤ index → index < zkvm_rd (byteVector first) 56 2 →
        ∀ byte, 0 ≤ byte → byte < 48 →
        sourceByte (byteVector first) (zkvm_rd (byteVector first) 32 8 + index * 56 + byte) =
        sourceByte (byteVector second) (zkvm_rd (byteVector first) 32 8 + index * 56 + byte))
    (loadedBytes : SegmentFileBytesMatch (byteVector first) (byteVector second) image.elf.phdrs) :
    boot profile first input gprs = boot profile second input gprs := by
  have identical := validation_depends_only_on_elf_and_program_header_fields profile
    (byteVector first) (byteVector second) sameLength headerBytes tableBytes
  have secondAccepted : validate profile second = .ok image := by
    unfold validate at firstAccepted ⊢
    rw [← identical]
    exact firstAccepted
  exact equal_validated_programs_boot_identically profile first second input gprs image
    firstAccepted secondAccepted loadedBytes

/-- Trailing and section data need not be retained. The fixed header and
program-header table must fit both files, and each required load byte must
be present and identical. The file-backed slots then bind identically. -/
theorem elf_surplus_bytes_do_not_change_boot (profile : MemoryProfile) (first second input : ByteArray)
    (gprs : Gprs) (image : Image) (firstAccepted : validate profile first = .ok image)
    (firstHeader : 64 ≤ first.size) (secondHeader : 64 ≤ second.size)
    (headerBytes : ElfHeaderBytesMatch (byteVector first) (byteVector second))
    (tableBytes : ∀ index, 0 ≤ index → index < zkvm_rd (byteVector first) 56 2 →
        ∀ byte, 0 ≤ byte → byte < 48 →
        sourceByte (byteVector first) (zkvm_rd (byteVector first) 32 8 + index * 56 + byte) =
        sourceByte (byteVector second) (zkvm_rd (byteVector first) 32 8 + index * 56 + byte))
    (firstTable : zkvm_rd (byteVector first) 32 8 + zkvm_rd (byteVector first) 56 2 * 56 ≤ (first.size : Int))
    (secondTable : zkvm_rd (byteVector first) 32 8 + zkvm_rd (byteVector first) 56 2 * 56 ≤ (second.size : Int))
    (payloads : ∀ index, 0 ≤ index → index < zkvm_rd (byteVector first) 56 2 →
      let h := zkvm_parse_phdr (byteVector first) (zkvm_rd (byteVector first) 32 8 + index * 56)
      h.ptype = 1 → h.offset + h.filesz ≤ (first.size : Int) ∧ h.offset + h.filesz ≤ (second.size : Int))
    (loadedBytes : SegmentFileBytesMatch (byteVector first) (byteVector second) image.elf.phdrs) :
    boot profile first input gprs = boot profile second input gprs := by
  have identical := validation_ignores_surplus_file_bytes profile (byteVector first) (byteVector second)
    firstHeader secondHeader headerBytes tableBytes firstTable secondTable payloads
  have secondAccepted : validate profile second = .ok image := by
    unfold validate at firstAccepted ⊢
    rw [← identical]
    exact firstAccepted
  exact equal_validated_programs_boot_identically profile first second input gprs image
    firstAccepted secondAccepted loadedBytes

end ZkvmRef
