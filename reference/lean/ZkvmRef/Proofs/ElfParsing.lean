import ZkvmRef.Proofs.AddressSpace

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

/-- The selected file byte, zero outside the file. Admission separately requires
that all header and load payload spans fit; zero extension is not admission. -/
def elfByte {len : Nat} (file : Vector (BitVec 8) len) (off : Int) : BitVec 8 :=
  if 0 ≤ off ∧ off < len then file[off.toNat]! else 0

/-- Unsigned little-endian interpretation of the indicated bytes. -/
def elfWord {len : Nat} (file : Vector (BitVec 8) len) (off : Int) : Nat → Int
  | 0 => 0
  | n + 1 => elfWord file off n + 256 ^ n * (elfByte file (off + n)).toNat

private def down (top : Int) : IntRange := {start := top, stop := 0, step := -1}

private theorem word_loop {len : Nat} (file : Vector (BitVec 8) len) (off top : Int)
    (n : Nat) (within : (n : Int) - 1 ≤ top) (acc : Int) :
    (IntRange.forIn'.loop (m := Id) (down top)
      (fun i _ (v : Int) => pure (.yield (v * 256 + ((elfByte file (off + i)).toNat : Int))))
      acc ((n : Int) - 1) (by simp [down])).run = elfWord file off n + (256 : Int) ^ n * acc := by
  induction n generalizing acc with
  | zero =>
    rw [IntRange.forIn'.loop, dif_neg (by simp [down, Membership.mem])]
    simp [elfWord]
  | succ n ih =>
    have cursor : ((n + 1 : Nat) : Int) - 1 = n := by omega
    have present : (n : Int) ∈ down top := by
      simp [down, Membership.mem]
      omega
    rw [cursor, IntRange.forIn'.loop, dif_pos present]
    simp only [pure_bind]
    change (IntRange.forIn'.loop (m := Id) (down top) _
      (acc * 256 + ((elfByte file (off + n)).toNat : Int)) ((n : Int) - 1) _).run = _
    rw [ih (by omega)]
    simp only [elfWord, Int.pow_succ, Int.mul_add]
    ac_rfl

/-- The generated reader decodes the bytes in increasing powers of 256. -/
theorem elf_read_is_byte_fold {len : Nat} (file : Vector (BitVec 8) len) (off : Int) (n : Nat) :
    zkvm_rd file off n = elfWord file off n := by
  let step (i v : Int) : Id (ForInStep Int) :=
    pure (.yield (v * 256 + ((elfByte file (off + i)).toNat : Int)))
  calc
    zkvm_rd file off n = (forIn (down ((n : Int) - 1)) (0 : Int) step).run := by
      unfold zkvm_rd
      simp only [pure_bind, bind_pure]
      congr 2
      funext i v
      simp [step, elfByte, Sail.BitVec.toNatInt]
      split <;> first | rfl | simp
    _ = elfWord file off n := by
      change (IntRange.forIn' (m := Id) (down ((n : Int) - 1)) 0 (fun i _ v => step i v)).run = _
      unfold IntRange.forIn' step
      simpa only [down, Int.mul_zero, Int.add_zero] using word_loop file off ((n : Int) - 1) n (by omega) 0

@[simp] private theorem read_word1 {len : Nat} (file : Vector (BitVec 8) len) (off : Int) :
    zkvm_rd file off 1 = elfWord file off 1 :=
  elf_read_is_byte_fold file off 1

@[simp] private theorem read_word2 {len : Nat} (file : Vector (BitVec 8) len) (off : Int) :
    zkvm_rd file off 2 = elfWord file off 2 :=
  elf_read_is_byte_fold file off 2

@[simp] private theorem read_word4 {len : Nat} (file : Vector (BitVec 8) len) (off : Int) :
    zkvm_rd file off 4 = elfWord file off 4 :=
  elf_read_is_byte_fold file off 4

@[simp] private theorem read_word8 {len : Nat} (file : Vector (BitVec 8) len) (off : Int) :
    zkvm_rd file off 8 = elfWord file off 8 :=
  elf_read_is_byte_fold file off 8

theorem elf_word_unsigned {len : Nat} (file : Vector (BitVec 8) len) (off : Int) (n : Nat) :
    0 ≤ elfWord file off n := by
  induction n with
  | zero => simp [elfWord]
  | succ n ih =>
    exact Int.add_nonneg ih (Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.natCast_nonneg _))

/-- Unchanged field bytes give the same reading even when the file size changes. -/
theorem elf_read_depends_only_on_field_bytes {l₁ l₂ : Nat}
    (a : Vector (BitVec 8) l₁) (b : Vector (BitVec 8) l₂) (off : Int) (n : Nat)
    (same : ∀ i : Nat, i < n → elfByte a (off + i) = elfByte b (off + i)) :
    zkvm_rd a off n = zkvm_rd b off n := by
  rw [elf_read_is_byte_fold, elf_read_is_byte_fold]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [elfWord, same n (by omega), ih (fun i hi => same i (by omega))]

/-- ELF64 program-header fields, at their byte offsets, independent of the Sail parser. -/
def elfProgramHeader {len : Nat} (file : Vector (BitVec 8) len) (off : Int) : zkvm_phdr :=
  { ptype := elfWord file off 4
    flags := to_bits_truncate (elfWord file (off + 4) 4)
    offset := elfWord file (off + 8) 8
    vaddr := elfWord file (off + 16) 8
    paddr := elfWord file (off + 24) 8
    filesz := elfWord file (off + 32) 8
    memsz := elfWord file (off + 40) 8 }

theorem elf_program_header_fields {len : Nat} (file : Vector (BitVec 8) len) (off : Int) :
    zkvm_parse_phdr file off = elfProgramHeader file off := by
  simp [zkvm_parse_phdr, elfProgramHeader]

/-- The full program-header table consists of `n` fixed-width ELF64 records. -/
def elfProgramHeaders {len : Nat} (file : Vector (BitVec 8) len) (off : Int) (n : Nat) :
    List zkvm_phdr := (List.range n).map fun (i : Nat) => elfProgramHeader file (off + i * 56)

def elfLoadHeaders {len : Nat} (file : Vector (BitVec 8) len) : List zkvm_phdr :=
  (elfProgramHeaders file (elfWord file 32 8) (elfWord file 56 2).toNat).filter (·.ptype == 1)

/-- ELF64 header checks at fixed byte offsets, including the actual table extent. -/
def ElfHeaderFits {len : Nat} (file : Vector (BitVec 8) len) : Prop :=
  64 ≤ len ∧ elfWord file 0 4 = 1179403647 ∧ elfWord file 4 1 = 2 ∧
  elfWord file 5 1 = 1 ∧ elfWord file 18 2 = 243 ∧ elfWord file 16 2 = 2 ∧
  elfWord file 54 2 = 56 ∧ elfWord file 32 8 + elfWord file 56 2 * 56 ≤ len

/-- The validated file and memory extents are mathematical (not wrapping) ends. -/
def ElfSegmentFits (p : MemoryProfile) (len : Nat) (h : zkvm_phdr) : Prop :=
  h.filesz ≤ h.memsz ∧ h.offset + h.filesz ≤ len ∧ h.vaddr.emod 4 = 0 ∧
  SpanWithin p.address_space h.vaddr h.memsz ∧
  ¬ (h.flags.getLsbD 1 = true ∧ h.flags.getLsbD 0 = true) ∧
  (h.flags.getLsbD 0 = true → (h.flags.getLsbD 2 = true ↔ p.exec_perm = .ZKVM_EXEC_RX))

/-- Two nonempty load ranges are disjoint, or one range is empty. -/
def ElfSeparated (a b : zkvm_phdr) : Prop :=
  a.memsz = 0 ∨ b.memsz = 0 ∨ a.vaddr + a.memsz ≤ b.vaddr ∨ b.vaddr + b.memsz ≤ a.vaddr

/-- Admission is a predicate on bytes and profile, not a check of an alleged
successful result. The section table, ELF flags, `p_paddr`, and `p_align` impose
no conditions. A native reference host binding is not part of ELF admission. -/
def ElfAdmitted {len : Nat} (p : MemoryProfile) (file : Vector (BitVec 8) len) : Prop :=
  let loads := elfLoadHeaders file
  let entry := elfWord file 24 8
  ElfHeaderFits file ∧ (∀ h ∈ loads, ElfSegmentFits p len h) ∧
  loads.Pairwise ElfSeparated ∧ entry.emod 4 = 0 ∧
  (∃ h ∈ loads, h.flags.getLsbD 0 = true ∧ h.vaddr ≤ entry ∧ entry < h.vaddr + h.memsz) ∧
  (∀ boot ∈ p.boot_addr, entry = (boot.toNat : Int))

/-- A table admitted by the header constraints has no truncated record. -/
theorem elf_program_header_in_file {len : Nat} (file : Vector (BitVec 8) len)
    (valid : ElfHeaderFits file) (i : Nat) (index : i < (elfWord file 56 2).toNat) :
    0 ≤ elfWord file 32 8 + i * 56 ∧ elfWord file 32 8 + i * 56 + 56 ≤ len := by
  have off := elf_word_unsigned file 32 8
  have count := elf_word_unsigned file 56 2
  have bound := valid.2.2.2.2.2.2.2
  omega

/-- Unsigned payload offsets plus the admitted upper bound delimit a real slice. -/
theorem admitted_load_payload_in_file {len : Nat} (p : MemoryProfile) (file : Vector (BitVec 8) len)
    (valid : ElfAdmitted p file) (h : zkvm_phdr) (member : h ∈ elfLoadHeaders file) :
    0 ≤ h.offset ∧ 0 ≤ h.filesz ∧ h.offset + h.filesz ≤ len := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp member).1
  exact ⟨elf_word_unsigned .., elf_word_unsigned .., (valid.2.1 _ member).2.1⟩

private theorem run_parse_bind {ε α β : Type} (action : ExceptM ε α) (next : α → ExceptM ε β) :
    ExceptT.run (action >>= next) =
      match ExceptT.run action with
      | .ok value => ExceptT.run (next value)
      | .error message => .error message := rfl

private theorem run_parse_pure {ε α : Type} (a : α) :
    ExceptT.run (pure a : ExceptM ε α) = .ok a := rfl

private def parseHeaderStep {len : Nat} (file : Vector (BitVec 8) len) (off i : Int)
    (hs : List zkvm_phdr) : ExceptM (Sail.Result Image String) (ForInStep (List zkvm_phdr)) :=
  pure (.yield (zkvm_parse_phdr file (off + i * 56) :: hs))

private theorem parse_headers_loop {len : Nat} (file : Vector (BitVec 8) len) (off top : Int)
    (n : Nat) (within : (n : Int) - 1 ≤ top) (hs : List zkvm_phdr) :
    ExceptT.run (IntRange.forIn'.loop (down top) (fun i _ => parseHeaderStep file off i)
      hs ((n : Int) - 1) (by simp [down])) = .ok (elfProgramHeaders file off n ++ hs) := by
  induction n generalizing hs with
  | zero =>
    rw [IntRange.forIn'.loop, dif_neg (by simp [down, Membership.mem])]
    rfl
  | succ n ih =>
    have cursor : ((n + 1 : Nat) : Int) - 1 = n := by omega
    have present : (n : Int) ∈ down top := by
      simp [down, Membership.mem]
      omega
    rw [cursor, IntRange.forIn'.loop, dif_pos present, run_parse_bind]
    change ExceptT.run (IntRange.forIn'.loop (down top) (fun i _ => parseHeaderStep file off i)
      (zkvm_parse_phdr file (off + n * 56) :: hs) ((n : Int) - 1) _) = _
    rw [ih (by omega), elf_program_header_fields]
    simp [elfProgramHeaders, List.range_succ, List.append_assoc]

private theorem parse_headers_return {len : Nat} (file : Vector (BitVec 8) len) (off count : Int)
    (unsigned : 0 ≤ count) :
    ExceptT.run (forIn (down (count - 1)) [] (parseHeaderStep file off)) =
      .ok (elfProgramHeaders file off count.toNat) := by
  change ExceptT.run (IntRange.forIn' (down (count - 1)) [] (fun i _ => parseHeaderStep file off i)) = _
  unfold IntRange.forIn'
  simpa only [down, Int.toNat_of_nonneg unsigned, List.append_nil] using
    parse_headers_loop file off (count - 1) count.toNat (by omega) []

private theorem loads_eq_filter (hs : List zkvm_phdr) :
    zkvm_loads hs = hs.filter (·.ptype == 1) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp [zkvm_loads, zkvm_is_load, show ZKVM_PT_LOAD = 1 from rfl, ih, List.filter_cons]

private theorem exec_flag_iff (h : zkvm_phdr) :
    zkvm_is_exec h = true ↔ h.flags.getLsbD 0 = true := by
  have mask : ZKVM_PF_X = 1#32 := rfl
  have zero : (zeros : BitVec 32) = 0#32 := rfl
  simp [zkvm_is_exec, mask, zero, ← BitVec.toNat_inj, BitVec.getLsbD]

/-- The Sail entry search accepts exactly the executable half-open ranges. -/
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

private theorem mask_one_bit (flags : BitVec 32) (bit : Nat) (within : bit < 32) :
    flags &&& BitVec.twoPow 32 bit =
      if flags.getLsbD bit then BitVec.twoPow 32 bit else 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  by_cases same : bit = i
  · subst i
    rw [BitVec.getLsbD_and, BitVec.getLsbD_twoPow]
    have mask : ((bit < 32) && (bit = bit)) = true := by simp [within]
    rw [mask, Bool.and_true]
    cases flags.getLsbD bit
    · exact (BitVec.getLsbD_zero (w := 32) (i := bit)).symm
    · change true = (BitVec.twoPow 32 bit).getLsbD bit
      rw [BitVec.getLsbD_twoPow]
      exact mask.symm
  · cases flags.getLsbD bit <;> simp [BitVec.getLsbD_twoPow, same]

private theorem elf_w_flag (flags : BitVec 32) :
    ((flags &&& (2#32)) != 0#32) = flags.getLsbD 1 := by
  change ((flags &&& BitVec.twoPow 32 1) != 0#32) = _
  rw [mask_one_bit _ _ (by decide)]
  cases flags.getLsbD 1 <;> decide

private theorem elf_rx_flags (flags : BitVec 32) (execute : flags.getLsbD 0 = true) :
    (flags &&& (5#32) = 1#32 ↔ flags.getLsbD 2 = false) ∧
      (flags &&& (5#32) = 5#32 ↔ flags.getLsbD 2 = true) := by
  have pair : flags &&& (5#32) = if flags.getLsbD 2 then 5#32 else 1#32 := by
    change (flags &&& (BitVec.twoPow 32 0 ||| BitVec.twoPow 32 2)) = _
    rw [BitVec.and_or_distrib_left, mask_one_bit _ 0 (by decide), mask_one_bit _ 2 (by decide), execute]
    cases flags.getLsbD 2 <;> rfl
  rw [pair]
  cases flags.getLsbD 2 <;> decide

private theorem rejected_segment_test (bad : Prop) [Decidable bad] (message : String)
    (next : Option String) :
    (if bad then some message else next) = none ↔ ¬ bad ∧ next = none := by
  by_cases failed : bad <;> simp [failed]

/-- The checked file length and segment rules are precisely `ElfSegmentFits`;
the particular diagnostic for a bad segment is not part of this theorem. -/
theorem elf_segment_check_iff (p : MemoryProfile) (len : Nat) (hs : List zkvm_phdr) :
    zkvm_check_segments p len hs = none ↔ ∀ h ∈ hs, ElfSegmentFits p len h := by
  induction hs with
  | nil => simp [zkvm_check_segments]
  | cons h hs ih =>
    have x : ZKVM_PF_X = 1#32 := rfl
    have w : ZKVM_PF_W = 2#32 := rfl
    have r : ZKVM_PF_R = 4#32 := rfl
    have z : (zeros : BitVec 32) = 0#32 := rfl
    rw [List.forall_mem_cons, ← ih]
    have conditions :
        ElfSegmentFits p len h ↔
          ¬ (h.memsz < h.filesz) ∧ ¬ ((len : Int) < h.offset + h.filesz) ∧
          h.vaddr.emod 4 = 0 ∧
          (zkvm_span_in_space p.address_space h.vaddr h.memsz = true) ∧
          ¬ (h.flags.getLsbD 1 = true ∧ zkvm_is_exec h = true) ∧
          ¬ (zkvm_is_exec h = true ∧
            h.flags &&& (5#32) ≠ (match p.exec_perm with
              | .ZKVM_EXEC_X => 1#32 | .ZKVM_EXEC_RX => 5#32)) := by
      by_cases exec : zkvm_is_exec h = true
      · have hExec := (exec_flag_iff h).mp exec
        have rxFlags := elf_rx_flags h.flags hExec
        cases perm : p.exec_perm <;>
          simp [ElfSegmentFits, span_in_space_iff, exec, hExec, perm, rxFlags.1, rxFlags.2, Int.not_lt]
      · have noExec : h.flags.getLsbD 0 = false := by
          cases hf : h.flags.getLsbD 0
          · rfl
          · exact False.elim (exec ((exec_flag_iff h).mpr hf))
        simp only [ElfSegmentFits, span_in_space_iff, noExec, exec, Bool.false_eq_true, and_false,
          false_and, not_false_eq_true, false_implies, and_true, Int.not_lt]
    rw [conditions]
    simp only [zkvm_check_segments, w, z, elf_w_flag,
      x, r, show (1#32 ||| 4#32) = 5#32 from rfl, bne_iff_ne, decide_eq_true_eq,
      LeanRV64DExecutable.Functions.not, Bool.not_eq_true', Bool.and_eq_true]
    simp only [rejected_segment_test, Classical.not_not, and_assoc, Bool.not_eq_false]
    rfl

private theorem separated_symm {a b : zkvm_phdr} (h : ElfSeparated a b) : ElfSeparated b a := by
  unfold ElfSeparated at *
  omega

private theorem insert_phdr_perm (h : zkvm_phdr) (hs : List zkvm_phdr) :
    (zkvm_insert_phdr h hs).Perm (h :: hs) := by
  induction hs with
  | nil => simp [zkvm_insert_phdr]
  | cons a rest ih =>
    unfold zkvm_insert_phdr
    split
    · exact .refl _
    · exact (ih.cons a).trans (.swap h a rest)

private theorem sorted_nonempty_perm (hs : List zkvm_phdr) :
    (zkvm_sorted_nonempty hs).Perm (hs.filter (·.memsz != 0)) := by
  induction hs with
  | nil => simp [zkvm_sorted_nonempty]
  | cons a rest ih =>
    by_cases empty : a.memsz = 0
    · simpa [zkvm_sorted_nonempty, List.filter_cons, empty] using ih
    · simpa [zkvm_sorted_nonempty, List.filter_cons, empty] using
        (insert_phdr_perm a (zkvm_sorted_nonempty rest)).trans (ih.cons a)

private theorem insert_phdr_sorted (h : zkvm_phdr) (hs : List zkvm_phdr)
    (sorted : hs.Pairwise (·.vaddr ≤ ·.vaddr)) :
    (zkvm_insert_phdr h hs).Pairwise (·.vaddr ≤ ·.vaddr) := by
  induction hs with
  | nil => simp [zkvm_insert_phdr]
  | cons a rest ih =>
    obtain ⟨leTail, sortTail⟩ := List.pairwise_cons.mp sorted
    by_cases first : h.vaddr ≤ a.vaddr
    · simp only [zkvm_insert_phdr, decide_eq_true_eq, if_pos first, List.pairwise_cons]
      refine ⟨?_, leTail, sortTail⟩
      intro b member
      rcases List.mem_cons.mp member with rfl | inTail
      · exact first
      · exact Int.le_trans first (leTail b inTail)
    · simp only [zkvm_insert_phdr, decide_eq_true_eq, if_neg first, List.pairwise_cons]
      refine ⟨?_, ih sortTail⟩
      intro b member
      rcases List.mem_cons.mp ((insert_phdr_perm h rest).mem_iff.mp member) with rfl | inTail
      · omega
      · exact leTail b inTail

private theorem sorted_nonempty_sorted (hs : List zkvm_phdr) :
    (zkvm_sorted_nonempty hs).Pairwise (·.vaddr ≤ ·.vaddr) := by
  induction hs with
  | nil => simp [zkvm_sorted_nonempty]
  | cons a rest ih =>
    by_cases empty : a.memsz = 0 <;> simp [zkvm_sorted_nonempty, empty, ih, insert_phdr_sorted]

private theorem overlap_with_none (a : zkvm_phdr) (hs : List zkvm_phdr) :
    zkvm_first_overlap_with a hs = none ↔ ∀ b ∈ hs, a.vaddr + a.memsz ≤ b.vaddr := by
  induction hs with
  | nil => simp [zkvm_first_overlap_with]
  | cons b rest ih =>
    rw [List.forall_mem_cons]
    by_cases hit : b.vaddr < a.vaddr + a.memsz <;>
      simp [zkvm_first_overlap_with, hit, ih, show (a.vaddr + a.memsz ≤ b.vaddr ↔
        ¬ b.vaddr < a.vaddr + a.memsz) by omega]

private theorem first_overlap_none (hs : List zkvm_phdr) :
    zkvm_first_overlap hs = none ↔ hs.Pairwise (fun a b => a.vaddr + a.memsz ≤ b.vaddr) := by
  induction hs with
  | nil => simp [zkvm_first_overlap]
  | cons a rest ih =>
    simp only [zkvm_first_overlap, List.pairwise_cons]
    cases h : zkvm_first_overlap_with a rest with
    | none => exact ih.trans (Iff.symm (and_iff_right ((overlap_with_none a rest).mp h)))
    | some b =>
      have fail : ¬ ∀ b ∈ rest, a.vaddr + a.memsz ≤ b.vaddr := by
        rw [← overlap_with_none, h]
        simp
      simp [fail]

private theorem filtered_separated (hs : List zkvm_phdr) :
    (hs.filter (·.memsz != 0)).Pairwise ElfSeparated ↔ hs.Pairwise ElfSeparated := by
  rw [List.pairwise_filter]
  constructor
  · intro separated
    apply separated.imp
    intro a b both
    by_cases ha : a.memsz = 0
    · exact Or.inl ha
    by_cases hb : b.memsz = 0
    · exact Or.inr (Or.inl hb)
    exact both (by simp [ha]) (by simp [hb])
  · intro separated
    exact separated.imp fun h _ _ => h

/-- Non-empty PT_LOAD overlap is rejected independent of the program-header order. -/
theorem elf_overlap_check_iff (hs : List zkvm_phdr) (sizes : ∀ h ∈ hs, 0 ≤ h.memsz) :
    zkvm_first_overlap (zkvm_sorted_nonempty hs) = none ↔ hs.Pairwise ElfSeparated := by
  rw [first_overlap_none, ← filtered_separated,
    ← (sorted_nonempty_perm hs).pairwise_iff separated_symm]
  constructor
  · intro separated
    exact separated.imp fun h => Or.inr (Or.inr (Or.inl h))
  · intro separated
    have nonempty : ∀ h ∈ zkvm_sorted_nonempty hs, 0 < h.memsz := by
      intro h member
      have ⟨present, nonzero⟩ := List.mem_filter.mp ((sorted_nonempty_perm hs).mem_iff.mp member)
      have nonnegative := sizes h present
      simp at nonzero
      omega
    have combined := separated.and (sorted_nonempty_sorted hs)
    apply List.Pairwise.imp_of_mem _ combined
    intro a b ha hb h
    have asz := nonempty a ha
    have bsz := nonempty b hb
    unfold ElfSeparated at h
    omega

private theorem separated_members {hs : List zkvm_phdr} (sep : hs.Pairwise ElfSeparated)
    {a b : zkvm_phdr} (ha : a ∈ hs) (hb : b ∈ hs) (different : a ≠ b) : ElfSeparated a b := by
  induction hs with
  | nil => simp at ha
  | cons h hs ih =>
    obtain ⟨fromHead, tail⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact False.elim (different rfl)
      · exact fromHead b hb
    · rcases List.mem_cons.mp hb with hb | hb
      · subst b
        exact separated_symm (fromHead a ha)
      · exact ih tail ha hb

/-- The native painter sees a canonical address order, even when two disjoint
load ranges share a page. Empty loads never paint a page. -/
theorem elf_sorted_loads_canonical {as bs : List zkvm_phdr} (permutation : as.Perm bs)
    (sizes : ∀ h ∈ as, 0 ≤ h.memsz) (separated : as.Pairwise ElfSeparated) :
    zkvm_sorted_nonempty as = zkvm_sorted_nonempty bs := by
  have perm := (sorted_nonempty_perm as).trans
    ((permutation.filter (·.memsz != 0)).trans (sorted_nonempty_perm bs).symm)
  apply List.Perm.eq_of_pairwise _ (sorted_nonempty_sorted as) (sorted_nonempty_sorted bs) perm
  intro a b ha hb ab ba
  have ⟨aIn, aNonempty⟩ := List.mem_filter.mp ((sorted_nonempty_perm as).mem_iff.mp ha)
  have ⟨bIn, bNonempty⟩ := List.mem_filter.mp ((sorted_nonempty_perm as).mem_iff.mp (perm.mem_iff.mpr hb))
  apply Classical.byContradiction
  intro diff
  have sep := separated_members separated aIn bIn diff
  have aSize := sizes a aIn
  have bSize := sizes b bIn
  simp at aNonempty bNonempty
  unfold ElfSeparated at sep
  omega

private def elfProfilePages (p : MemoryProfile) : List zkvm_pages :=
  zkvm_paint
    (zkvm_paint_all
      (zkvm_paint [] (Sail.BitVec.toNatInt p.input.base) (Sail.BitVec.toNatInt p.input.size)
        .ZKVM_PERM_R .ZKVM_PAINT_INPUT)
      p.memory)
    (Sail.BitVec.toNatInt p.stack.base) (Sail.BitVec.toNatInt p.stack.size)
    .ZKVM_PERM_RW .ZKVM_PAINT_STACK

/-- Lay out the independently admitted loads and reject any mapping into the guards. -/
def elfLayoutRegions (p : MemoryProfile) (loads : List zkvm_phdr) :
    Sail.Result (List zkvm_region) String :=
  match zkvm_paint_segments (elfProfilePages p) (zkvm_sorted_nonempty loads) with
  | .Ok pages =>
    if zkvm_maps_into pages zkvm_null_page then .Err "null page is mapped"
    else if zkvm_maps_into pages (zkvm_stack_guard p) then .Err "stack guard page is mapped"
    else .Ok (zkvm_regions_of (zkvm_sort_pages pages))
  | .Err message => .Err message

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem validated_elf_shape {len : Nat} (p : MemoryProfile) (file : Vector (BitVec 8) len)
    (profileOK : zkvm_profile_bounds_valid p = true) :
    match zkvm_validate_elf p file with
    | .Ok img =>
      ElfAdmitted p file ∧ img.elf.entry = elfWord file 24 8 ∧
      img.elf.phdrs = elfProgramHeaders file (elfWord file 32 8) (elfWord file 56 2).toNat ∧
      elfLayoutRegions p (elfLoadHeaders file) = .Ok img.regions
    | .Err _ => ¬ (ElfAdmitted p file ∧ ∃ regions, elfLayoutRegions p (elfLoadHeaders file) = .Ok regions) := by
  have count := elf_word_unsigned file 56 2
  have readCount : 0 ≤ zkvm_rd file 56 2 := by simpa [elf_read_is_byte_fold] using count
  have parse := parse_headers_return file (zkvm_rd file 32 8) (zkvm_rd file 56 2) readCount
  unfold parseHeaderStep at parse
  simp only [down, read_word8, read_word2] at parse
  unfold zkvm_validate_elf ExceptM.run
  simp only [Vector.length, bind_pure, read_word1, read_word2, read_word4, read_word8,
    Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, profileOK,
    show LeanRV64DExecutable.Functions.not true = false from rfl, Bool.false_eq_true, if_false]
  by_cases magic : len < 64 ∨ elfWord file 0 4 ≠ 1179403647
  · simp [magic, ElfAdmitted, ElfHeaderFits]
    omega
  simp only [if_neg magic]
  obtain ⟨headerLen, elfMagic⟩ : 64 ≤ len ∧ elfWord file 0 4 = 1179403647 := by
    omega
  by_cases not64 : elfWord file 4 1 ≠ 2
  · simp [not64, ElfAdmitted, ElfHeaderFits]
  simp only [if_neg not64]
  by_cases notLittle : elfWord file 5 1 ≠ 1
  · simp [notLittle, ElfAdmitted, ElfHeaderFits]
  simp only [if_neg notLittle]
  by_cases notRiscv : elfWord file 18 2 ≠ 243
  · simp [notRiscv, ElfAdmitted, ElfHeaderFits]
  simp only [if_neg notRiscv]
  by_cases notExec : elfWord file 16 2 ≠ 2
  · simp [notExec, ElfAdmitted, ElfHeaderFits]
  simp only [if_neg notExec]
  by_cases table : elfWord file 54 2 ≠ 56 ∨ (len : Int) < elfWord file 32 8 + elfWord file 56 2 * 56
  · simp only [if_pos table]
    intro admitted
    have span := admitted.1.1.2.2.2.2.2.2
    omega
  simp only [if_neg table, run_parse_bind, pure_bind]
  rw [parse]
  have header : ElfHeaderFits file := by
    refine ⟨headerLen, elfMagic, Classical.not_not.mp not64, Classical.not_not.mp notLittle,
      Classical.not_not.mp notRiscv, Classical.not_not.mp notExec, ?_, ?_⟩ <;> omega
  have lengths : ∀ h ∈ elfLoadHeaders file, 0 ≤ h.memsz := by
    intro h member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp member).1
    exact elf_word_unsigned ..
  have loadList : zkvm_loads (elfProgramHeaders file (elfWord file 32 8) (elfWord file 56 2).toNat) =
      elfLoadHeaders file := loads_eq_filter _
  simp only [loadList]
  generalize hs : elfLoadHeaders file = loads at *
  have sizes := elf_segment_check_iff p len loads
  have separated := elf_overlap_check_iff loads lengths
  have entry := entry_in_exec_iff (elfWord file 24 8) loads
  cases segmentCheck : zkvm_check_segments p len loads with
  | some _ =>
    have invalid : ¬ ∀ h ∈ loads, ElfSegmentFits p len h := by simpa [segmentCheck] using sizes.symm
    intro ⟨admitted, _⟩
    exact invalid (hs ▸ admitted.2.1)
  | none =>
    have fits := sizes.mp segmentCheck
    cases overlap : zkvm_first_overlap (zkvm_sorted_nonempty loads) with
    | some _ =>
      have invalid : ¬ loads.Pairwise ElfSeparated := by simpa [overlap] using separated.symm
      intro ⟨admitted, _⟩
      exact invalid (hs ▸ admitted.2.2.1)
    | none =>
      have disjoint := separated.mp overlap
      by_cases aligned : (elfWord file 24 8).emod 4 = 0
      · simp only [aligned, ne_self_iff_false, if_false]
        cases entered : zkvm_entry_in_exec (elfWord file 24 8) loads
        · have invalid : ¬ ∃ h ∈ loads, h.flags.getLsbD 0 = true ∧
              h.vaddr ≤ elfWord file 24 8 ∧ elfWord file 24 8 < h.vaddr + h.memsz := by
            simpa [entered] using entry.symm
          simp only [LeanRV64DExecutable.Functions.not, Bool.not_false, if_true,
            run_parse_pure]
          intro ⟨admitted, _⟩
          exact invalid (hs ▸ admitted.2.2.2.2.1)
        · have inside := entry.mp entered
          simp only [LeanRV64DExecutable.Functions.not, Bool.not_true, Bool.false_eq_true, if_false]
          have accept (boot : ∀ address ∈ p.boot_addr, elfWord file 24 8 = (address.toNat : Int)) :
              ElfAdmitted p file := by
            simp only [ElfAdmitted, hs]
            exact ⟨header, fits, disjoint, aligned, inside, boot⟩
          cases fixed : p.boot_addr
          all_goals
            first
            | have boot : ∀ address ∈ p.boot_addr, elfWord file 24 8 = (address.toNat : Int) := by
                simp [fixed]
            | rename_i address
              dsimp only
              by_cases atBoot : elfWord file 24 8 = (address.toNat : Int)
              all_goals
                first
                | rw [if_neg (show ¬ elfWord file 24 8 ≠ Sail.BitVec.toNatInt address from (· atBoot))]
                  have boot : ∀ other ∈ p.boot_addr, elfWord file 24 8 = (other.toNat : Int) := by
                    simpa [fixed] using atBoot
                  try rw [pure_bind]
                | rw [if_pos (show elfWord file 24 8 ≠ Sail.BitVec.toNatInt address from atBoot)]
                  intro ⟨admitted, _⟩
                  exact atBoot (admitted.2.2.2.2.2 address (by simp [fixed]))
          all_goals
            cases paint : zkvm_paint_segments (elfProfilePages p) (zkvm_sorted_nonempty loads) with
            | Ok pages =>
              have painted := paint
              unfold elfProfilePages at painted
              rw [painted]
              simp only [pure_bind]
              by_cases null : zkvm_maps_into pages zkvm_null_page = true
              · simp only [null, if_true]
                intro ⟨_, regions, mapped⟩
                simp [elfLayoutRegions, paint, null] at mapped
              by_cases stack : zkvm_maps_into pages (zkvm_stack_guard p) = true
              · simp only [if_neg null, stack, if_true]
                intro ⟨_, regions, mapped⟩
                simp [elfLayoutRegions, paint, null, stack] at mapped
              simp only [if_neg null, if_neg stack]
              exact ⟨accept boot, rfl, rfl, by simp [elfLayoutRegions, paint, null, stack]⟩
            | Err diagnostic =>
              have rejected : elfLayoutRegions p loads = .Err diagnostic := by simp [elfLayoutRegions, paint]
              unfold elfProfilePages at paint
              rw [paint]
              intro ⟨_, regions, mapped⟩
              rw [rejected] at mapped
              contradiction
      · simp [aligned, ElfAdmitted]

/-- On a bounded profile, the generic validator accepts exactly the independently
admitted ELFs whose loadable pages fit the profile's native memory layout.
The native host-symbol check is not an ELF layout condition. -/
theorem elf_validation_iff {len : Nat} (p : MemoryProfile) (file : Vector (BitVec 8) len)
    (profileOK : zkvm_profile_bounds_valid p = true) :
    (∃ img, zkvm_validate_elf p file = .Ok img) ↔
      ElfAdmitted p file ∧ ∃ regions, elfLayoutRegions p (elfLoadHeaders file) = .Ok regions := by
  have shape := validated_elf_shape p file profileOK
  cases h : zkvm_validate_elf p file with
  | Ok img =>
    simp only [h] at shape
    exact ⟨fun _ => ⟨shape.1, _, shape.2.2.2⟩, fun _ => ⟨img, rfl⟩⟩
  | Err _ =>
    simp only [h] at shape
    refine ⟨?_, fun admitted => False.elim (shape admitted)⟩
    rintro ⟨_, impossible⟩
    cases impossible

/-- Successful native validation fixes the entry and the decoded program headers;
it need not fix section-dependent host bindings. -/
theorem validated_elf_fields {len : Nat} (p : MemoryProfile) (file : Vector (BitVec 8) len)
    (img : Image) (valid : zkvm_validate p file = .Ok img) :
    ElfAdmitted p file ∧ img.elf.entry = elfWord file 24 8 ∧
      img.elf.phdrs = elfProgramHeaders file (elfWord file 32 8) (elfWord file 56 2).toNat := by
  obtain ⟨core, layout, entry, headers, _⟩ := native_validation_layout p file img valid
  have shape := validated_elf_shape p file (validated_profile_bounds p file img valid)
  rw [layout] at shape
  exact ⟨shape.1, entry.symm.trans shape.2.1, headers.symm.trans shape.2.2.1⟩

/-- The real ELF validator cannot produce a memory map without passing the
two page-intersection checks on its pre-coalesced layout. -/
theorem validated_has_checked_layout {len : Nat} (p : MemoryProfile)
    (file : Vector (BitVec 8) len) (img : Image) (valid : zkvm_validate p file = .Ok img) :
    ∃ ps, img.regions = zkvm_regions_of (zkvm_sort_pages ps) ∧
      zkvm_maps_into ps zkvm_null_page = false ∧ zkvm_maps_into ps (zkvm_stack_guard p) = false := by
  obtain ⟨core, layout, _, _, regions⟩ := native_validation_layout p file img valid
  have shape := validated_elf_shape p file (validated_profile_bounds p file img valid)
  rw [layout] at shape
  have mapped := shape.2.2.2.trans (congrArg Sail.Result.Ok regions)
  unfold elfLayoutRegions at mapped
  cases paint : zkvm_paint_segments (elfProfilePages p) (zkvm_sorted_nonempty (elfLoadHeaders file)) with
  | Err message =>
    rw [paint] at mapped
    contradiction
  | Ok pages =>
    rw [paint] at mapped
    dsimp only at mapped
    by_cases null : zkvm_maps_into pages zkvm_null_page = true
    · rw [if_pos null] at mapped
      contradiction
    rw [if_neg null] at mapped
    by_cases stack : zkvm_maps_into pages (zkvm_stack_guard p) = true
    · rw [if_pos stack] at mapped
      contradiction
    rw [if_neg stack] at mapped
    exact ⟨pages, (Sail.Result.Ok.inj mapped).symm, by simpa using null, by simpa using stack⟩

/-- In a validated image, the program-header list's `PT_LOAD` entries are the
independently decoded load headers. -/
theorem validated_load_headers {len : Nat} (p : MemoryProfile) (file : Vector (BitVec 8) len)
    (img : Image) (valid : zkvm_validate p file = .Ok img) :
    img.elf.phdrs.filter (·.ptype == 1) = elfLoadHeaders file := by
  rw [(validated_elf_fields p file img valid).2.2]
  rfl

/-- Admission derives the exact nonwrapping footprint of every installer loop and
disjoint write addresses for every pair of loadable program headers. -/
theorem validated_installer_footprints {len : Nat} (p : MemoryProfile) (file : Vector (BitVec 8) len)
    (img : Image) (valid : zkvm_validate p file = .Ok img) :
    let loads := img.elf.phdrs.filter (·.ptype == 1)
    (∀ h ∈ loads, h.vaddr + h.memsz ≤ p.address_space.limit ∧
      ∀ address, SegmentWritesAt h address ↔ h.vaddr ≤ address ∧ address < h.vaddr + h.memsz) ∧
    loads.Pairwise (fun a b => ∀ address, ¬ (SegmentWritesAt a address ∧ SegmentWritesAt b address)) := by
  simp only [validated_load_headers p file img valid]
  have admitted := (validated_elf_fields p file img valid).1
  have profileOK := validated_profile_bounds p file img valid
  have top := (profile_ranges_within p profileOK).2.1
  have fileSizes h mem := (admitted_load_payload_in_file p file admitted h mem).2.1
  have checked := (elf_segment_check_iff p len _).mpr admitted.2.1
  refine ⟨?_, checked_installer_disjoint p len _ profileOK checked fileSizes admitted.2.2.1⟩
  intro h mem
  obtain ⟨fileFits, rangeFits⟩ := checked_segment_span p len _ checked h mem
  exact ⟨rangeFits.2.2, segment_write_footprint_iff p.address_space h top rangeFits
    ⟨fileSizes h mem, fileFits⟩⟩

/-- A permutation of load headers, with unchanged entry and header checks,
cannot change generic ELF admission or the validator's physical memory regions.
Native executable admission separately requires host bindings. -/
theorem elf_load_permutation {len : Nat} (p : MemoryProfile) (a b : Vector (BitVec 8) len)
    (img : Image) (valid : zkvm_validate_elf p a = .Ok img) (header : ElfHeaderFits b)
    (profileOK : zkvm_profile_bounds_valid p = true)
    (entry : elfWord a 24 8 = elfWord b 24 8)
    (permutation : (elfLoadHeaders a).Perm (elfLoadHeaders b)) :
    ∃ other, zkvm_validate_elf p b = .Ok other ∧ other.elf.entry = img.elf.entry ∧
      other.regions = img.regions := by
  have original := validated_elf_shape p a profileOK
  simp only [valid] at original
  obtain ⟨_, sizes, separated, aligned, inside, boot⟩ := original.1
  have admitted : ElfAdmitted p b := by
    rw [ElfAdmitted, ← entry]
    refine ⟨header, fun h present => sizes h (permutation.mem_iff.mpr present),
      separated.perm permutation separated_symm, aligned, ?_, boot⟩
    obtain ⟨h, present, props⟩ := inside
    exact ⟨h, permutation.mem_iff.mp present, props⟩
  have lengths : ∀ h ∈ elfLoadHeaders a, 0 ≤ h.memsz := by
    intro h present
    have nonnegative := (admitted_load_payload_in_file p a original.1 h present).2.1
    have fits := (sizes h present).1
    omega
  have sorted := elf_sorted_loads_canonical permutation lengths separated
  have layout : elfLayoutRegions p (elfLoadHeaders b) = .Ok img.regions := by
    simpa only [elfLayoutRegions, sorted] using original.2.2.2
  obtain ⟨other, accepted⟩ := (elf_validation_iff p b profileOK).mpr ⟨admitted, _, layout⟩
  have shape := validated_elf_shape p b profileOK
  simp only [accepted] at shape
  refine ⟨other, accepted, shape.2.1.trans (entry.symm.trans original.2.1.symm), ?_⟩
  simpa only [Sail.Result.Ok.injEq] using shape.2.2.2.symm.trans layout

/-- If both files contain the required header and payload spans, changing their
total size or bytes outside those fields does not affect their ELF admission. -/
theorem elf_admission_ignores_other_bytes {l₁ l₂ : Nat}
    (p : MemoryProfile) (a : Vector (BitVec 8) l₁) (b : Vector (BitVec 8) l₂)
    (words : ∀ (off : Int) (n : Nat), (off, n) ∈ ([(0, 4), (4, 1), (5, 1), (16, 2),
      (18, 2), (24, 8), (32, 8), (54, 2), (56, 2)] : List (Int × Nat)) →
      ∀ i : Nat, i < n → elfByte a (off + i) = elfByte b (off + i))
    (headers : ∀ i : Nat, i < (elfWord a 56 2).toNat →
      ∀ j : Nat, j < 48 → elfByte a (elfWord a 32 8 + i * 56 + j) =
        elfByte b (elfWord a 32 8 + i * 56 + j))
    (headerLength : 64 ≤ l₂)
    (tableLength : elfWord a 32 8 + elfWord a 56 2 * 56 ≤ l₂)
    (payloadLength : ∀ h ∈ elfLoadHeaders a, h.offset + h.filesz ≤ l₂)
    (admitted : ElfAdmitted p a) :
    ElfAdmitted p b := by
  have word (off : Int) (n : Nat) (member : (off, n) ∈ ([(0, 4), (4, 1), (5, 1), (16, 2),
      (18, 2), (24, 8), (32, 8), (54, 2), (56, 2)] : List (Int × Nat))) :
      elfWord a off n = elfWord b off n := by
    simpa only [elf_read_is_byte_fold] using elf_read_depends_only_on_field_bytes a b off n (words off n member)
  have phoff := word 32 8 (by decide)
  have phnum := word 56 2 (by decide)
  have entry := word 24 8 (by decide)
  have loads : elfLoadHeaders a = elfLoadHeaders b := by
    unfold elfLoadHeaders elfProgramHeaders
    rw [← phoff, ← phnum]
    congr 1
    apply List.map_congr_left
    intro i member
    have index := List.mem_range.mp member
    have field (off : Int) (n : Nat) (lo : 0 ≤ off) (hi : off + n ≤ 48) :
        elfWord a (elfWord a 32 8 + i * 56 + off) n =
          elfWord b (elfWord a 32 8 + i * 56 + off) n := by
      simpa only [elf_read_is_byte_fold] using
        elf_read_depends_only_on_field_bytes a b (elfWord a 32 8 + i * 56 + off) n (by
          intro j valid
          simpa only [Int.add_assoc, Int.natCast_add, Int.toNat_of_nonneg lo] using
            headers i index (off.toNat + j) (by omega))
    have t := field 0 4 (by decide) (by decide)
    simp only [Int.add_zero] at t
    simp only [elfProgramHeader, t, field 4 4 (by decide) (by decide),
      field 8 8 (by decide) (by decide), field 16 8 (by decide) (by decide),
      field 24 8 (by decide) (by decide), field 32 8 (by decide) (by decide),
      field 40 8 (by decide) (by decide)]
  obtain ⟨head, segment, disjoint, aligned, inside, boot⟩ := admitted
  refine ⟨?_, ?_, ?_⟩
  · unfold ElfHeaderFits at *
    rw [← word 0 4 (by decide), ← word 4 1 (by decide), ← word 5 1 (by decide),
      ← word 18 2 (by decide), ← word 16 2 (by decide), ← word 54 2 (by decide), ← phoff, ← phnum]
    grind
  · intro h member
    rw [← loads] at member
    have fits := segment h member
    have payload := payloadLength h member
    unfold ElfSegmentFits at *
    grind
  · rw [← loads, ← entry]
    exact ⟨disjoint, aligned, inside, boot⟩

end ZkvmRef
