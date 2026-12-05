import ZkvmRef.LoaderSpec
import ZkvmRef.Proofs.ElfParsing
import ZkvmRef.Proofs.InstallReset

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

private abbrev ByteMemory := Std.ExtHashMap Nat (BitVec 8)

private def writeAtOffset {length : Nat} (file : Vector (BitVec 8) length) (offset : Int)
    (addressAndMemory : BitVec 64 × ByteMemory) (i : Nat) : BitVec 64 × ByteMemory :=
  let (address, mem) := addressAndMemory
  (Sail.BitVec.addInt address 1, mem.insert address.toNat (elfByte file (offset + i)))

private def segmentFileWrites {length : Nat} (file : Vector (BitVec 8) length)
    (previous : ByteMemory) (segment : zkvm_phdr) : ByteMemory :=
  if segment.ptype = 1 then
    let withFile := List.foldl (writeAtOffset file segment.offset)
      (to_bits_truncate segment.vaddr, previous) (List.range' 0 segment.filesz.toNat)
    let withBss := List.foldl (writeAtOffset file length)
      (to_bits_truncate (segment.vaddr + segment.filesz), withFile.2)
      (List.range' 0 (segment.memsz - segment.filesz).toNat)
    withBss.2
  else previous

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
  let _ ← write_ram .Write_plain (.Physaddr address) 1 (elfByte file (offset + i)) default_meta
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
    simp [foreachByte, elfByte, zero_extend]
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

private theorem file_writes_lookup {len : Nat} (file : Vector (BitVec 8) len) (off : Int)
    (memory : ByteMemory) (base start count query : Nat) (bounded : base + count ≤ 2 ^ 64) :
    (List.foldl (writeAtOffset file off) (BitVec.ofNat 64 base, memory)
      (List.range' start count)).2[query]? =
      if base ≤ query ∧ query < base + count then
        some (elfByte file (off + start + (query - base : Nat)))
      else memory[query]? := by
  induction count generalizing memory base start with
  | zero => simp; omega
  | succ count ih =>
    have baseIn : base < 2 ^ 64 := by omega
    rw [List.range'_succ, List.foldl_cons, writeAtOffset]
    have next : Sail.BitVec.addInt (BitVec.ofNat 64 base) 1 = BitVec.ofNat 64 (base + 1) :=
      (BitVec.ofNat_add base 1).symm
    rw [next, BitVec.toNat_ofNat, Nat.mod_eq_of_lt baseIn, ih _ _ _ (by omega)]
    by_cases inTail : base + 1 ≤ query ∧ query < base + 1 + count
    · have inside : base ≤ query ∧ query < base + (count + 1) := by omega
      rw [if_pos inTail, if_pos inside]
      congr 2 <;> omega
    · simp only [if_neg inTail, Std.ExtHashMap.getElem?_insert, beq_iff_eq]
      by_cases self : base = query
      · subst query
        simp
      · have outside : ¬ (base ≤ query ∧ query < base + (count + 1)) := by omega
        simp [self, outside]

private theorem truncated_address (a : Int) (nonnegative : 0 ≤ a) :
    (to_bits_truncate a : BitVec 64) = BitVec.ofNat 64 a.toNat := by
  apply BitVec.toNat_inj.mp
  have zeroTop : (0 : Int) ≤ ((2 ^ 65 : Nat) : Int) := by decide
  simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb',
    Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  rw [Int.toNat_emod nonnegative zeroTop, Int.toNat_natCast,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 64 ≤ 65))]

private def SegmentExtent (h : zkvm_phdr) : Prop :=
  0 ≤ h.vaddr ∧ 0 ≤ h.filesz ∧ h.filesz ≤ h.memsz ∧ h.vaddr + h.memsz ≤ (2 : Int) ^ 64

local instance (base len byte : Nat) : Decidable (InRange base len byte) :=
  inferInstanceAs (Decidable (base ≤ byte ∧ byte < base + len))

private def segmentValue {len : Nat} (file : Vector (BitVec 8) len) (h : zkvm_phdr) (q : Nat) :
    BitVec 8 :=
  let delta := q - h.vaddr.toNat
  if delta < h.filesz.toNat then elfByte file (h.offset + delta) else 0

private theorem segment_write_lookup {len : Nat} (file : Vector (BitVec 8) len)
    (memory : ByteMemory) (h : zkvm_phdr) (q : Nat) (extent : SegmentExtent h) :
    (segmentFileWrites file memory h)[q]? =
      if h.ptype = 1 ∧ InRange h.vaddr.toNat h.memsz.toNat q then
        some (segmentValue file h q)
      else memory[q]? := by
  obtain ⟨address, size, fits, top⟩ := extent
  by_cases load : h.ptype = 1
  · have fileBound : h.vaddr.toNat + h.filesz.toNat ≤ 2 ^ 64 := by omega
    have tailBase : (h.vaddr + h.filesz).toNat = h.vaddr.toNat + h.filesz.toNat := by omega
    have tailCount : (h.memsz - h.filesz).toNat = h.memsz.toNat - h.filesz.toNat := by omega
    have tailBound : h.vaddr.toNat + h.filesz.toNat + (h.memsz.toNat - h.filesz.toNat) ≤ 2 ^ 64 := by omega
    simp only [segmentFileWrites, load, if_true, true_and, truncated_address _ address,
      truncated_address (h.vaddr + h.filesz) (by omega), tailBase, tailCount,
      file_writes_lookup _ _ _ _ _ _ _ tailBound, file_writes_lookup _ _ _ _ _ _ _ fileBound]
    by_cases fileByte : h.vaddr.toNat ≤ q ∧ q < h.vaddr.toNat + h.filesz.toNat
    · have notTail : ¬(h.vaddr.toNat + h.filesz.toNat ≤ q ∧
          q < h.vaddr.toNat + h.filesz.toNat + (h.memsz.toNat - h.filesz.toNat)) := by omega
      have inMem : InRange h.vaddr.toNat h.memsz.toNat q := by unfold InRange; omega
      have delta : q - h.vaddr.toNat < h.filesz.toNat := by omega
      rw [if_neg notTail, if_pos fileByte, if_pos inMem, segmentValue, if_pos delta]
      simp
    · by_cases inMem : InRange h.vaddr.toNat h.memsz.toNat q
      · have tail : h.vaddr.toNat + h.filesz.toNat ≤ q ∧
            q < h.vaddr.toNat + h.filesz.toNat + (h.memsz.toNat - h.filesz.toNat) := by
          unfold InRange at inMem
          omega
        have delta : ¬ q - h.vaddr.toNat < h.filesz.toNat := by omega
        have past : ¬ (len : Int) + ↑(q - (h.vaddr.toNat + h.filesz.toNat)) < len := by omega
        rw [if_pos tail, if_pos inMem, segmentValue, if_neg delta]
        simp [elfByte, past]
      · have notTail : ¬ (h.vaddr.toNat + h.filesz.toNat ≤ q ∧
            q < h.vaddr.toNat + h.filesz.toNat + (h.memsz.toNat - h.filesz.toNat)) := by
          unfold InRange at inMem
          omega
        rw [if_neg notTail, if_neg fileByte, if_neg inMem]
  · simp [segmentFileWrites, load]

private theorem separated_bytes {a b : zkvm_phdr} (ha : SegmentExtent a) (hb : SegmentExtent b)
    (sep : ElfSeparated a b) {q : Nat}
    (inside : InRange a.vaddr.toNat a.memsz.toNat q) :
    ¬ InRange b.vaddr.toNat b.memsz.toNat q := by
  obtain ⟨aa, af, am, _⟩ := ha
  obtain ⟨ba, bf, bm, _⟩ := hb
  unfold ElfSeparated at sep
  unfold InRange at *
  omega


private theorem no_loaded_byte_preserved {len : Nat} (file : Vector (BitVec 8) len)
    (hs : List zkvm_phdr) (memory : ByteMemory) (q : Nat)
    (extents : ∀ h ∈ hs, h.ptype = 1 → SegmentExtent h)
    (outside : ∀ h ∈ hs, h.ptype = 1 → ¬ InRange h.vaddr.toNat h.memsz.toNat q) :
    (List.foldl (segmentFileWrites file) memory hs)[q]? = memory[q]? := by
  induction hs generalizing memory with
  | nil => rfl
  | cons h hs ih =>
    rw [List.foldl_cons, ih _ (fun h present => extents h (List.mem_cons_of_mem _ present))
      (fun h present => outside h (List.mem_cons_of_mem _ present))]
    by_cases load : h.ptype = 1
    · rw [segment_write_lookup _ _ _ _ (extents h List.mem_cons_self load)]
      simp [load, outside h List.mem_cons_self load]
    · simp [segmentFileWrites, load]

private theorem loaded_byte_exact {len : Nat} (file : Vector (BitVec 8) len)
    (hs : List zkvm_phdr) (memory : ByteMemory) (h : zkvm_phdr) (q : Nat)
    (extents : ∀ h ∈ hs, h.ptype = 1 → SegmentExtent h)
    (disjoint : (hs.filter (·.ptype == 1)).Pairwise ElfSeparated)
    (present : h ∈ hs) (load : h.ptype = 1) (inside : InRange h.vaddr.toNat h.memsz.toNat q) :
    (List.foldl (segmentFileWrites file) memory hs)[q]? = some (segmentValue file h q) := by
  induction hs generalizing memory with
  | nil => contradiction
  | cons first tail ih =>
    have tailExtents : ∀ h ∈ tail, h.ptype = 1 → SegmentExtent h :=
      fun h present => extents h (List.mem_cons_of_mem _ present)
    by_cases headLoad : first.ptype = 1
    · simp only [List.filter_cons, headLoad, beq_self_eq_true, if_true, List.pairwise_cons] at disjoint
      rcases List.mem_cons.mp present with rfl | inTail
      · rw [List.foldl_cons, no_loaded_byte_preserved file tail _ q tailExtents]
        · rw [segment_write_lookup _ _ _ _ (extents h List.mem_cons_self load)]
          simp [load, inside]
        · intro other otherIn type
          have inLoads : other ∈ tail.filter (·.ptype == 1) := List.mem_filter.mpr ⟨otherIn, by simp [type]⟩
          exact separated_bytes (extents h List.mem_cons_self load)
            (tailExtents other otherIn type) (disjoint.1 other inLoads) inside
      · exact ih _ tailExtents disjoint.2 inTail
    · simp [headLoad] at disjoint
      rcases List.mem_cons.mp present with rfl | inTail
      · contradiction
      · exact ih _ tailExtents disjoint inTail

private def imageSetup (profile : MemoryProfile) (img : Image) : SailM Unit := do
  Sail.writeReg Register.zkvm_profile profile
  Sail.writeReg Register.pma_regions (zkvm_pma_regions img.regions)
  set_pc_reset_address (to_bits_truncate img.elf.entry)
  zkvm_reset ()
  init_model ""

private theorem record_write (s : MState) (r : Register) (value : RegisterType r) :
    (Sail.writeReg r value).run s = .ok () {s with regs := s.regs.insert r value} := rfl

private theorem record_read (s : MState) (r : Register) :
    (Sail.readReg r).run s =
      match s.regs.get? r with
      | some value => .ok value s
      | none => .error .Unreachable s := by
  unfold Sail.readReg PreSail.readReg
  rw [EStateM.run_bind, show (get : SailM MState).run s = .ok s s from rfl]
  dsimp only
  cases s.regs.get? r <;> rfl

/-- Every successful call to the actual installer performs the segment writes
after the pinned reset and changes no further bytes during host-symbol binding. -/
theorem installer_segment_phase {len : Nat} (profile : MemoryProfile) (img : Image)
    (file : Vector (BitVec 8) len) (start final : MState)
    (sizes : ∀ h ∈ img.elf.phdrs, h.ptype = 1 → 0 ≤ h.filesz ∧ h.filesz ≤ h.memsz)
    (installed : (zkvm_install profile img file).run start = .ok () final) :
    ∃ resetState, (imageSetup profile img).run start = .ok () resetState ∧
      final.mem = List.foldl (segmentFileWrites file) resetState.mem img.elf.phdrs ∧
      final.regs.get? Register.PC = resetState.regs.get? Register.PC ∧
      final.regs.get? Register.pma_regions = resetState.regs.get? Register.pma_regions := by
  have phases : zkvm_install profile img file = (do
    imageSetup profile img
    zkvm_write_segments file img.elf.phdrs
    Sail.writeReg Register.zkvm_host_table (zkvm_bindings img.elf.symbols zkvm_library)
    Sail.writeReg Register.zkvm_main ((zkvm_symbol_value img.elf.symbols "main").getD zeros)
    Sail.writeReg Register.zkvm_gp (zkvm_symbol_value img.elf.symbols "__global_pointer$")
    Sail.writeReg Register.zkvm_started false : SailM Unit) := by
    simp only [zkvm_install, imageSetup, bind_assoc]
    cases zkvm_symbol_value img.elf.symbols "main" <;> rfl
  rw [phases, EStateM.run_bind] at installed
  cases setup : (imageSetup profile img).run start with
  | error reason stuck => simp [setup] at installed
  | ok result resetState =>
    cases result
    simp only [setup, EStateM.run_bind, segment_loading_refines _ _ _ sizes, record_write] at installed
    refine ⟨resetState, rfl, ?_⟩
    cases installed
    simp [Std.ExtDHashMap.get?_insert, beq_iff_eq]

private theorem validated_segment_extents {len : Nat} (p : MemoryProfile) (file : Vector (BitVec 8) len)
    (img : Image) (valid : zkvm_validate p file = .Ok img)
    (addressTop : p.address_space.base.toNat + p.address_space.size.toNat ≤ 2 ^ 64) :
    ∀ h ∈ img.elf.phdrs, h.ptype = 1 → SegmentExtent h := by
  intro h present load
  have admitted := (validated_elf_fields p file img valid).1
  have member : h ∈ elfLoadHeaders file := by
    rw [← validated_load_headers p file img valid]
    exact List.mem_filter.mpr ⟨present, by simp [load]⟩
  have signedSize := (admitted_load_payload_in_file p file admitted h member).2.1
  obtain ⟨size, _, _, base, ending, _, _⟩ := admitted.2.1 h member
  exact ⟨by omega, signedSize, size, by omega⟩

/-- In the actual installed machine, a byte in a load's half-open range is
the selected file byte or zero in its BSS tail, independent of prior memory. -/
theorem installed_load_byte {len : Nat} (p : MemoryProfile) (file : Vector (BitVec 8) len)
    (img : Image) (valid : zkvm_validate p file = .Ok img) (start final : MState)
    (addressTop : p.address_space.base.toNat + p.address_space.size.toNat ≤ 2 ^ 64)
    (installed : (zkvm_install p img file).run start = .ok () final)
    (h : zkvm_phdr) (present : h ∈ img.elf.phdrs) (load : h.ptype = 1)
    (offset : Nat) (inside : offset < h.memsz.toNat) :
    final.mem[h.vaddr.toNat + offset]? =
      some (if offset < h.filesz.toNat then elfByte file (h.offset + offset) else 0) := by
  have extents := validated_segment_extents p file img valid addressTop
  have sizes (h : zkvm_phdr) (member : h ∈ img.elf.phdrs) (type : h.ptype = 1) :=
    let e := extents h member type
    And.intro e.2.1 e.2.2.1
  have disjoint : (img.elf.phdrs.filter (·.ptype == 1)).Pairwise ElfSeparated := by
    rw [validated_load_headers p file img valid]
    exact (validated_elf_fields p file img valid).1.2.2.1
  obtain ⟨resetState, _, stored, _, _⟩ := installer_segment_phase p img file start final sizes installed
  rw [stored, loaded_byte_exact file _ resetState.mem h _ extents disjoint present load (by unfold InRange; omega)]
  simp [segmentValue]

/-- The writer's observation is independent of the order of disjoint loads,
including across files whose payload bytes at the load offsets agree. -/
theorem segment_loading_permutation {l₁ l₂ : Nat}
    (a : Vector (BitVec 8) l₁) (b : Vector (BitVec 8) l₂) (state : MState)
    (as bs : List zkvm_phdr) (permutation : as.Perm bs)
    (extent : ∀ h ∈ as, h.ptype = 1 →
      0 ≤ h.vaddr ∧ 0 ≤ h.filesz ∧ h.filesz ≤ h.memsz ∧ h.vaddr + h.memsz ≤ (2 : Int) ^ 64)
    (disjoint : (as.filter (·.ptype == 1)).Pairwise ElfSeparated)
    (payload : ∀ h ∈ as, h.ptype = 1 → ∀ i : Nat, i < h.filesz.toNat →
      elfByte a (h.offset + i) = elfByte b (h.offset + i)) :
    (zkvm_write_segments a as).run state = (zkvm_write_segments b bs).run state := by
  have otherExtent : ∀ h ∈ bs, h.ptype = 1 → SegmentExtent h :=
    fun h member => extent h (permutation.mem_iff.mpr member)
  have symmetric {x y : zkvm_phdr} (h : ElfSeparated x y) : ElfSeparated y x := by
    unfold ElfSeparated at *
    omega
  have otherDisjoint := disjoint.perm (permutation.filter (·.ptype == 1)) symmetric
  have sizes {hs : List zkvm_phdr} (ex : ∀ h ∈ hs, h.ptype = 1 → SegmentExtent h)
      (h : zkvm_phdr) (member : h ∈ hs) (type : h.ptype = 1) :=
    let e := ex h member type
    And.intro e.2.1 e.2.2.1
  rw [segment_loading_refines _ _ _ (sizes extent), segment_loading_refines _ _ _ (sizes otherExtent)]
  congr 2
  apply Std.ExtHashMap.ext_getElem?
  intro q
  by_cases loaded : ∃ h ∈ as, h.ptype = 1 ∧ InRange h.vaddr.toNat h.memsz.toNat q
  · obtain ⟨h, member, type, inside⟩ := loaded
    rw [loaded_byte_exact a as state.mem h q extent disjoint member type inside,
      loaded_byte_exact b bs state.mem h q otherExtent otherDisjoint (permutation.mem_iff.mp member)
        type inside]
    unfold segmentValue
    by_cases inFile : q - h.vaddr.toNat < h.filesz.toNat
    · simp [inFile, payload h member type _ inFile]
    · simp [inFile]
  · have outside (h : zkvm_phdr) (member : h ∈ as) (type : h.ptype = 1) :
        ¬ InRange h.vaddr.toNat h.memsz.toNat q :=
      fun inside => loaded ⟨h, member, type, inside⟩
    rw [no_loaded_byte_preserved a as _ q extent outside,
      no_loaded_byte_preserved b bs _ q otherExtent
        (fun h member => outside h (permutation.mem_iff.mpr member))]

/-- Preserving the entry, table checks and payload while reordering the disjoint
program headers preserves installed memory, PC, and PMA. Legacy symbol bindings
are intentionally not part of this observation. -/
theorem installed_observations_permutation {len : Nat} (p : MemoryProfile)
    (a b : Vector (BitVec 8) len) (img other : Image) (start final₁ final₂ : MState)
    (valid₁ : zkvm_validate p a = .Ok img) (valid₂ : zkvm_validate p b = .Ok other)
    (entry : elfWord a 24 8 = elfWord b 24 8) (perm : img.elf.phdrs.Perm other.elf.phdrs)
    (payload : ∀ h ∈ img.elf.phdrs, h.ptype = 1 → ∀ i : Nat, i < h.filesz.toNat →
      elfByte a (h.offset + i) = elfByte b (h.offset + i))
    (addressTop : p.address_space.base.toNat + p.address_space.size.toNat ≤ 2 ^ 64)
    (install₁ : (zkvm_install p img a).run start = .ok () final₁)
    (install₂ : (zkvm_install p other b).run start = .ok () final₂) :
    final₁.mem = final₂.mem ∧ pc final₁ = pc final₂ ∧ pmaRegions final₁ = pmaRegions final₂ := by
  have loadPerm : (elfLoadHeaders a).Perm (elfLoadHeaders b) := by
    rw [← validated_load_headers p a img valid₁, ← validated_load_headers p b other valid₂]
    exact perm.filter (·.ptype == 1)
  obtain ⟨returned, accepted, sameEntry, sameRegions⟩ :=
    elf_load_permutation p a b img valid₁ (validated_elf_fields p b other valid₂).1.1 entry loadPerm
  rw [valid₂] at accepted
  cases accepted
  have setup : imageSetup p img = imageSetup p other := by
    simp only [imageSetup, sameEntry, sameRegions]
  have ex₁ := validated_segment_extents p a img valid₁ addressTop
  have ex₂ := validated_segment_extents p b other valid₂ addressTop
  have sizes {hs : List zkvm_phdr} (ex : ∀ h ∈ hs, h.ptype = 1 → SegmentExtent h)
      (h : zkvm_phdr) (member : h ∈ hs) (type : h.ptype = 1) :=
    let e := ex h member type
    And.intro e.2.1 e.2.2.1
  obtain ⟨s₁, boot₁, memory₁, pc₁, regions₁⟩ := installer_segment_phase p img a start final₁ (sizes ex₁) install₁
  obtain ⟨s₂, boot₂, memory₂, pc₂, regions₂⟩ := installer_segment_phase p other b start final₂ (sizes ex₂) install₂
  rw [setup, boot₂] at boot₁
  cases boot₁
  have disjoint : (img.elf.phdrs.filter (·.ptype == 1)).Pairwise ElfSeparated := by
    rw [validated_load_headers p a img valid₁]
    exact (validated_elf_fields p a img valid₁).1.2.2.1
  have writes := segment_loading_permutation a b s₁ img.elf.phdrs other.elf.phdrs perm ex₁ disjoint payload
  rw [segment_loading_refines _ _ _ (sizes ex₁), segment_loading_refines _ _ _ (sizes ex₂)] at writes
  have stored := congrArg (fun s : MState => s.mem) (EStateM.Result.ok.inj writes).2
  refine ⟨memory₁.trans (stored.trans memory₂.symm), ?_, ?_⟩
  · unfold pc runM
    rw [record_read, record_read, pc₁, pc₂]
    cases s₁.regs.get? Register.PC <;> rfl
  · simp only [pmaRegions, regOr, regions₁, regions₂]

private theorem read_mem_matches (s : MState) (base : Nat) (expected : ByteArray)
    (same : ∀ i < expected.size, (s.mem[base + i]?).map (fun b => UInt8.ofNat b.toNat) =
      some expected.data[i]!) :
    readMem s base expected.size = some expected := by
  have fold (indices : List Nat) (init : ByteArray) (bounds : ∀ i ∈ indices, i < expected.size) :
      indices.foldlM (fun acc i => (s.mem.get? (base + i)).map (fun v =>
        acc.push (UInt8.ofNat v.toNat))) init =
        some ⟨indices.foldl (fun acc i => acc.push expected.data[i]!) init.data⟩ := by
    induction indices generalizing init with
    | nil => cases init; rfl
    | cons i rest ih =>
      have readHead : (s.mem.get? (base + i)).map (fun v => init.push (UInt8.ofNat v.toNat)) =
          some (init.push expected.data[i]!) := by
        simpa [Option.map_map, Function.comp_def] using
          congrArg (Option.map init.push) (same i (bounds i List.mem_cons_self))
      rw [List.foldlM_cons, readHead]
      exact ih _ (fun j present => bounds j (List.mem_cons_of_mem _ present))
  rw [readMem, fold _ _ (by simp), List.foldl_push_eq_append, ByteArray.data_empty, Array.empty_append]
  congr 1
  apply ByteArray.ext
  apply Array.ext
  · simp
  · intro i _ inside
    simp
    exact getElem!_pos expected.data i inside

/-- The `LoaderSpec` byte-array observation follows from validated disjoint
loads and successful installation. The profile top is a mathematical end. -/
theorem installed_segments_loaded (p : MemoryProfile) (bytes : ByteArray) (img : Image)
    (valid : validate p bytes = .ok img) (start final : MState)
    (addressTop : p.address_space.base.toNat + p.address_space.size.toNat ≤ 2 ^ 64)
    (installed : install p img bytes start = .ok final) :
    SegmentsLoaded bytes img final := by
  have accepted : zkvm_validate p (byteVector bytes) = .Ok img := by
    cases h : zkvm_validate p (byteVector bytes)
    · simpa [validate, h] using valid
    · simp [validate, h] at valid
  have installed' : (zkvm_install p img (byteVector bytes)).run start = .ok () final := by
    cases h : (zkvm_install p img (byteVector bytes)).run start with
    | ok value s =>
      cases value
      simp only [install, runM, h] at installed
      change Except.ok s = Except.ok final at installed
      cases installed
      rfl
    | error e s =>
      simp only [install, runM, h] at installed
      change Except.error e.print = Except.ok final at installed
      cases installed
  intro h present load _
  have load' : h.ptype = 1 := load
  have present' : h ∈ elfLoadHeaders (byteVector bytes) := by
    rw [← validated_load_headers p (byteVector bytes) img accepted]
    exact List.mem_filter.mpr ⟨present, by simp [load']⟩
  have admitted := (validated_elf_fields p (byteVector bytes) img accepted).1
  obtain ⟨nonnegative, fileSize, fileLimit⟩ :=
    admitted_load_payload_in_file p (byteVector bytes) admitted h present'
  have memSize := (admitted.2.1 h present').1
  have dataLimit : h.offset.toNat + h.filesz.toNat ≤ bytes.data.size := by
    rw [ByteArray.size_data]
    omega
  have segmentSize : (segmentBytes bytes h).size = h.memsz.toNat := by
    simp [segmentBytes, ← ByteArray.size_data, Nat.min_eq_left dataLimit]
    omega
  rw [← segmentSize]
  apply read_mem_matches
  intro i inside
  have readByte := installed_load_byte p (byteVector bytes) img accepted start final addressTop installed'
    h present load' i (by rwa [segmentSize] at inside)
  rw [readByte, Option.map_some]
  have isSize : (bytes.data.extract h.offset.toNat (h.offset.toNat + h.filesz.toNat)).size =
      h.filesz.toNat := by
    simp [Nat.min_eq_left (show h.offset.toNat + h.filesz.toNat ≤ bytes.size by
      simpa only [ByteArray.size_data] using dataLimit)]
  have idx : i < (segmentBytes bytes h).data.size := by rwa [ByteArray.size_data]
  rw [getElem!_pos (segmentBytes bytes h).data i idx]
  simp only [segmentBytes, ByteArray.data_append, ByteArray.data_extract]
  by_cases file : i < h.filesz.toNat
  · have inFile : h.offset + (i : Int) < (bytes.size : Int) := by omega
    have disk : h.offset.toNat + i < bytes.data.size := by omega
    have address : (h.offset + (i : Int)).toNat = h.offset.toNat + i := by omega
    rw [if_pos file, Array.getElem_append_left (by simpa only [isSize] using file)]
    have nonneg : 0 ≤ h.offset + (i : Int) := by omega
    have vecIndex : h.offset.toNat + i < (byteVector bytes).length := by
      simpa only [Vector.length, ByteArray.size_data] using disk
    have selected : (byteVector bytes)[h.offset.toNat + i]! =
        bytes.data[h.offset.toNat + i].toBitVec := by
      rw [getElem!_pos (byteVector bytes) (h.offset.toNat + i) vecIndex]
      simp [byteVector]
      rfl
    simp [elfByte, address, inFile, nonneg, selected, Array.getElem_extract]
    rfl
  · rw [if_neg file, Array.getElem_append_right (by simpa only [isSize] using Nat.le_of_not_gt file)]
    simp

/-- The generated PMA entries for an image cannot grant write and execute
access to the same entry, regardless of how its regions were obtained. -/
theorem image_pma_respects_wx (img : Image) (s : MState)
    (mapped : s.regs.get? Register.pma_regions = some (zkvm_pma_regions img.regions)) :
    WXRespected s := by
  have regions : ∀ r ∈ zkvm_pma_regions img.regions,
      ¬ (r.attributes.writable = true ∧ r.attributes.executable = true) := by
    induction img.regions with
    | nil => simp [zkvm_pma_regions]
    | cons h tail ih =>
      simp only [zkvm_pma_regions, List.forall_mem_cons]
      refine ⟨?_, ih⟩
      cases perm : h.perm <;> simp [zkvm_pma_region, perm]
  simpa only [WXRespected, pmaRegions, regOr, mapped] using regions

private theorem image_setup_entry_frame (p : MemoryProfile) (img : Image) (s t : MState)
    (ran : (imageSetup p img).run s = .ok () t) :
    t.regs.get? Register.PC = some (to_bits_truncate img.elf.entry) ∧
      t.regs.get? Register.pma_regions = some (zkvm_pma_regions img.regions) := by
  let entry : BitVec 64 := to_bits_truncate img.elf.entry
  let regions := zkvm_pma_regions img.regions
  let staged := {s with regs := ((s.regs.insert Register.zkvm_profile p).insert
    Register.pma_regions regions).insert Register.pc_reset_address (trunc (m := 64) entry)}
  change (do zkvm_reset (); init_model "" : SailM Unit).run staged = .ok () t at ran
  exact native_reset_installs_entry entry regions staged t
    (by simp [staged, Std.ExtDHashMap.get?_insert_self, trunc, Sail.BitVec.truncate])
    (by simp [staged, Std.ExtDHashMap.get?_insert]) ran

/-- Successful `load` installs the validated entry PC and the exact PMA list,
    for every starting state in which the installer succeeds. -/
theorem loaded_pc_and_pma (p : MemoryProfile) (bytes : ByteArray) (img : Image)
    (valid : validate p bytes = .ok img) (start final : MState)
    (loaded : load p bytes start = .ok final) :
    PcAtEntry img final ∧
      final.regs.get? Register.pma_regions = some (zkvm_pma_regions img.regions) := by
  have accepted : zkvm_validate p (byteVector bytes) = .Ok img := by
    cases h : zkvm_validate p (byteVector bytes)
    · simpa [validate, h] using valid
    · simp [validate, h] at valid
  have installed' : install p img bytes start = .ok final := by
    simpa [load, valid] using loaded
  have installed : (zkvm_install p img (byteVector bytes)).run start = .ok () final := by
    cases h : (zkvm_install p img (byteVector bytes)).run start with
    | ok value s =>
      cases value
      simp only [install, runM, h] at installed'
      change Except.ok s = Except.ok final at installed'
      cases installed'
      rfl
    | error e s =>
      simp only [install, runM, h] at installed'
      change Except.error e.print = Except.ok final at installed'
      cases installed'
  have fields := validated_elf_fields p (byteVector bytes) img accepted
  have sizes (h : zkvm_phdr) (member : h ∈ img.elf.phdrs) (load : h.ptype = 1) :
      0 ≤ h.filesz ∧ h.filesz ≤ h.memsz := by
    have present : h ∈ elfLoadHeaders (byteVector bytes) := by
      rw [← validated_load_headers p (byteVector bytes) img accepted]
      exact List.mem_filter.mpr ⟨member, by simp [load]⟩
    exact ⟨(admitted_load_payload_in_file p (byteVector bytes) fields.1 h present).2.1,
      (fields.1.2.1 h present).1⟩
  obtain ⟨resetState, ran, _, pcFrame, pmaFrame⟩ :=
    installer_segment_phase p img (byteVector bytes) start final sizes installed
  obtain ⟨entry, mapped⟩ := image_setup_entry_frame p img start resetState ran
  refine ⟨?_, pmaFrame.trans mapped⟩
  have nonnegative : 0 ≤ img.elf.entry := by
    rw [fields.2.1]
    exact elf_word_unsigned (byteVector bytes) 24 8
  unfold PcAtEntry pc runM
  rw [record_read, pcFrame, entry, truncated_address _ nonnegative]
  change BitVec.ofNat 64 img.elf.entry.toNat = BitVec.ofInt 64 img.elf.entry
  apply BitVec.toNat_inj.mp
  simp [Int.toNat_emod nonnegative]

/-- End-to-end entry and W^X: validation and successful installation suffice;
    no post-reset PC, register contents or PMA frame is assumed. -/
theorem loaded_pc_at_entry_and_wx (p : MemoryProfile) (bytes : ByteArray) (img : Image)
    (valid : validate p bytes = .ok img) (start final : MState)
    (loaded : load p bytes start = .ok final) :
    PcAtEntry img final ∧ WXRespected final :=
  let ⟨entry, mapped⟩ := loaded_pc_and_pma p bytes img valid start final loaded
  ⟨entry, image_pma_respects_wx img final mapped⟩

end ZkvmRef
