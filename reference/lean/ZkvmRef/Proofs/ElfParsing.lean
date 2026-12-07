import ZkvmRef.Proofs.MapBounds
import ZkvmRef.Proofs.Loader

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

private def wordRange (high : Int) : IntRange :=
  {start := high, stop := 0, step := -1}

private theorem word_loop_preserves_nonnegative (high cursor : Int) (count : Nat)
    (remaining : (cursor + 1).toNat = count)
    (value : Int) (nonnegative : 0 ≤ value)
    (step : Int → Int → Int)
    (stepNonnegative : ∀ index acc, 0 ≤ acc → 0 ≤ step index acc) :
    0 ≤ (IntRange.forIn'.loop (m := Id) (wordRange high)
      (fun index _ acc => pure (.yield (step index acc))) value cursor (by simp [wordRange])).run := by
  induction count generalizing cursor value with
  | zero =>
    have absent : ¬ cursor ∈ wordRange high := by
      simp [wordRange, Membership.mem]
      omega
    rw [IntRange.forIn'.loop, dif_neg absent]
    exact nonnegative
  | succ count ih =>
    rw [IntRange.forIn'.loop]
    by_cases present : cursor ∈ wordRange high
    · rw [dif_pos present]
      have interval : 0 ≤ cursor ∧ cursor ≤ high := by
        simpa [wordRange, Membership.mem] using (show cursor ∈ wordRange high from present)
      exact ih (cursor + (wordRange high).step) (by
        simp [wordRange]
        omega) (step cursor value) (stepNonnegative cursor value nonnegative)
    · rw [dif_neg present]
      exact nonnegative

theorem elf_integer_read_nonnegative {length : Nat} (file : Vector (BitVec 8) length)
    (offset count : Int) : 0 ≤ zkvm_rd file offset count := by
  unfold zkvm_rd
  let next (index value : Int) :=
    if ((0 ≤b offset + index) && (offset + index <b (file.length : Int))) then
      value * 256 + Sail.BitVec.toNatInt (file[offset + index]!)
    else value * 256
  have stepNonnegative (index value : Int) (previous : 0 ≤ value) : 0 ≤ next index value := by
    unfold next
    split
    · simp [Sail.BitVec.toNatInt]
      omega
    · omega
  change 0 ≤ (do
    let answer ← forIn (wordRange (count - 1)) 0 (fun k value => pure (.yield (next k value)))
    pure answer : Id Int).run
  simp only [bind_pure]
  change 0 ≤ (IntRange.forIn' (wordRange (count - 1)) 0
    (fun k _ value => pure (.yield (next k value))) : Id Int).run
  unfold IntRange.forIn'
  exact word_loop_preserves_nonnegative (count - 1) (count - 1) _ rfl 0 (by decide) next stepNonnegative

theorem parsed_file_fields_are_unsigned {length : Nat} (file : Vector (BitVec 8) length) (offset : Int) :
    let header := zkvm_parse_phdr file offset
    0 ≤ header.offset ∧ 0 ≤ header.filesz ∧ 0 ≤ header.memsz ∧ 0 ≤ header.vaddr := by
  exact ⟨elf_integer_read_nonnegative .., elf_integer_read_nonnegative ..,
    elf_integer_read_nonnegative .., elf_integer_read_nonnegative ..⟩

private theorem run_parse_bind {ε α β : Type} (action : ExceptM ε α) (next : α → ExceptM ε β) :
    ExceptT.run (action >>= next) =
      match ExceptT.run action with
      | .ok value => ExceptT.run (next value)
      | .error message => .error message := by
  rfl

private theorem run_parse_pure {ε α : Type} (value : α) :
    ExceptT.run (pure value : ExceptM ε α) = .ok value := rfl

private def parse_headers_step {length : Nat} (file : Vector (BitVec 8) length)
    (base index : Int) (accumulator : List zkvm_phdr) :
    ExceptM (Sail.Result Image String) (ForInStep (List zkvm_phdr)) :=
  pure (.yield (zkvm_parse_phdr file (base + index * 56) :: accumulator))

private theorem parse_header_loop {length : Nat} (file : Vector (BitVec 8) length) (base high cursor : Int)
    (count : Nat) (remaining : (cursor + 1).toNat = count)
    (predicate : zkvm_phdr → Prop)
    (parsed : ∀ i ∈ wordRange high, predicate (zkvm_parse_phdr file (base + i * 56)))
    (accumulator : List zkvm_phdr)
    (known : ∀ header ∈ accumulator, predicate header) :
    ∃ headers, ExceptT.run (IntRange.forIn'.loop (wordRange high)
      (fun index _ => parse_headers_step file base index) accumulator cursor (by simp [wordRange])) =
      .ok headers ∧ ∀ header ∈ headers, predicate header := by
  induction count generalizing cursor accumulator with
  | zero =>
    have absent : ¬ cursor ∈ wordRange high := by
      simp [wordRange, Membership.mem]
      omega
    rw [IntRange.forIn'.loop, dif_neg absent]
    exact ⟨accumulator, rfl, known⟩
  | succ count ih =>
    rw [IntRange.forIn'.loop]
    by_cases present : cursor ∈ wordRange high
    · rw [dif_pos present]
      have headerSpec := parsed cursor present
      simp only [parse_headers_step, run_parse_bind, run_parse_pure]
      exact ih (cursor + (wordRange high).step) (by simp [wordRange]; omega) _
        (List.forall_mem_cons.mpr ⟨headerSpec, known⟩)
    · rw [dif_neg present]
      exact ⟨accumulator, rfl, known⟩

private theorem parse_headers_return {length : Nat} (file : Vector (BitVec 8) length) (base count : Int) :
    ∃ headers, ExceptT.run (forIn (wordRange (count - 1)) [] (parse_headers_step file base)) = .ok headers ∧
      ∀ header ∈ headers, 0 ≤ header.filesz := by
  change ∃ headers, ExceptT.run (IntRange.forIn' (wordRange (count - 1)) []
    (fun index _ => parse_headers_step file base index)) = .ok headers ∧ _
  unfold IntRange.forIn'
  exact parse_header_loop file base (count - 1) (count - 1) _ rfl
    (fun h => 0 ≤ h.filesz) (fun i _ => (parsed_file_fields_are_unsigned file (base + i * 56)).2.1)
    [] (by simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Successful validation checks the file length of each loadable header and
runs the guard checks on the intervals supplied to the coalescer. -/
theorem validated_sizes_and_guard_map {length : Nat} (profile : MemoryProfile)
    (file : Vector (BitVec 8) length) (image : Image)
    (accepted : zkvm_validate profile file = .Ok image) :
    (∀ header ∈ image.elf.phdrs, header.ptype = 1 → 0 ≤ header.filesz ∧ header.filesz ≤ header.memsz) ∧
      ∃ intervals : List zkvm_interval, image.regions = zkvm_regions_of intervals ∧
        (ProfileWellFormed profile → IntervalsWithin (AddressEnd profile.address_space) intervals) ∧
        zkvm_maps_into intervals zkvm_null_page = false ∧
        (profile.stack.size ≠ (zeros : BitVec 64) →
          zkvm_maps_into intervals (zkvm_stack_guard profile) = false) := by
  obtain ⟨headers, parsed, unsigned⟩ := parse_headers_return file (zkvm_rd file 32 8) (zkvm_rd file 56 2)
  unfold zkvm_validate ExceptM.run at accepted
  simp at accepted
  cases profileCheck : zkvm_profile_error profile
  case some diagnostic =>
    simp only [profileCheck] at accepted
    cases accepted
  case none =>
    simp only [profileCheck] at accepted
    by_cases badMagic : length < 64 ∨ zkvm_rd file 0 4 ≠ 1179403647
    · simp [Vector.length, badMagic] at accepted
    simp only [Vector.length, if_neg badMagic] at accepted
    by_cases not64 : zkvm_rd file 4 1 ≠ 2
    · simp [not64] at accepted
    simp only [if_pos (Classical.byContradiction not64)] at accepted
    by_cases wrongEndian : zkvm_rd file 5 1 ≠ 1
    · simp [wrongEndian] at accepted
    simp only [if_pos (Classical.byContradiction wrongEndian)] at accepted
    by_cases wrongMachine : zkvm_rd file 18 2 ≠ 243
    · simp [wrongMachine] at accepted
    simp only [if_pos (Classical.byContradiction wrongMachine)] at accepted
    by_cases notExecutable : zkvm_rd file 16 2 ≠ 2
    · simp [notExecutable] at accepted
    simp only [if_pos (Classical.byContradiction notExecutable)] at accepted
    by_cases badTable : zkvm_rd file 54 2 ≠ 56 ∨
        (length : Int) < zkvm_rd file 32 8 + zkvm_rd file 56 2 * 56
    · simp [badTable] at accepted
    simp only [if_neg badTable] at accepted
    simp only [wordRange] at parsed
    unfold parse_headers_step at parsed
    rw [run_parse_bind, parsed] at accepted
    simp at accepted
    have checked : zkvm_check_segments profile (length : Int) (zkvm_loads headers) = none := by
      cases status : zkvm_check_segments profile (length : Int) (zkvm_loads headers)
      · rfl
      · simp [status] at accepted
    simp [checked] at accepted
    have disjoint : zkvm_first_overlap (zkvm_sorted_nonempty (zkvm_loads headers)) = none := by
      cases status : zkvm_first_overlap (zkvm_sorted_nonempty (zkvm_loads headers))
      · rfl
      · simp [status] at accepted
    simp [disjoint] at accepted
    have aligned : (zkvm_rd file 24 8).emod 4 = 0 := by
      apply Classical.byContradiction
      intro invalid
      simp [invalid] at accepted
    simp [aligned] at accepted
    have contained : LeanRV64DExecutable.Functions.not
        (zkvm_entry_in_exec (zkvm_rd file 24 8) (zkvm_loads headers)) ≠ true := by
      intro invalid
      simp [invalid] at accepted
    simp [contained] at accepted
    cases bootAddress : profile.boot_addr
    case' neg.none => simp [bootAddress] at accepted
    case' neg.some entry =>
      have matchesEntry : zkvm_rd file 24 8 = Sail.BitVec.toNatInt entry := by
        apply Classical.byContradiction
        intro incompatible
        simp [bootAddress, incompatible] at accepted
      simp [bootAddress, matchesEntry] at accepted
    all_goals
      generalize paintRun : zkvm_paint_segments _ (zkvm_loads headers) = mapped at accepted
      cases mapped with
      | Err message => simp at accepted
      | Ok map =>
        simp at accepted
        by_cases nullMapped : zkvm_maps_into map zkvm_null_page = true
        · simp [nullMapped] at accepted
        simp [nullMapped] at accepted
        by_cases stackGuardMapped : profile.stack.size ≠ (zeros : BitVec 64) ∧
            zkvm_maps_into map (zkvm_stack_guard profile) = true
        · simp [stackGuardMapped] at accepted
        simp [stackGuardMapped] at accepted
        cases accepted
        constructor
        · intro header member load
          have inLoad := (load_headers_iff header headers).mpr ⟨member, load⟩
          exact ⟨unsigned header member, (checked_segment_ends_in_file _ _ _ checked header inLoad).1⟩
        · refine ⟨map, rfl, ?_, ?_, ?_⟩
          · intro well
            apply paint_segments_keeps_intervals_within (profileIntervals profile) (zkvm_loads headers)
            · exact bounded_profile_intervals profile well
            · intro segment member
              obtain ⟨inHeaders, _⟩ := (load_headers_iff segment headers).mp member
              have fileSize := unsigned segment inHeaders
              have within := (checked_segment_ends_in_file _ _ _ checked segment member).1
              omega
            · simpa [profileIntervals] using paintRun
          · cases status : zkvm_maps_into map zkvm_null_page <;> simp_all
          · intro hasStack
            cases status : zkvm_maps_into map (zkvm_stack_guard profile)
            · rfl
            · exact False.elim (stackGuardMapped ⟨hasStack, status⟩)

theorem validated_sizes_fit_segment_memory {length : Nat} (profile : MemoryProfile)
    (file : Vector (BitVec 8) length) (image : Image)
    (accepted : zkvm_validate profile file = .Ok image) :
    ∀ header ∈ image.elf.phdrs, header.ptype = 1 → 0 ≤ header.filesz ∧ header.filesz ≤ header.memsz :=
  (validated_sizes_and_guard_map profile file image accepted).1

private def accumulateWord {length : Nat} (file : Vector (BitVec 8) length)
    (offset index value : Int) : Int :=
  value * 256 + (sourceByte file (offset + index)).toNat

/-- The generated word read is the little-endian fold over the selected file bytes. -/
theorem elf_read_is_byte_fold {length : Nat} (file : Vector (BitVec 8) length)
    (offset count : Int) :
    zkvm_rd file offset count =
      (forIn (wordRange (count - 1)) 0
        (fun index value => pure (.yield (accumulateWord file offset index value))) : Id Int).run := by
  unfold zkvm_rd
  simp only [bind_pure]
  congr 2
  funext index value
  unfold accumulateWord sourceByte
  simp [Sail.BitVec.toNatInt]
  split <;> first | rfl | simp

private theorem word_loop_eq {length₁ length₂ : Nat}
    (first : Vector (BitVec 8) length₁) (second : Vector (BitVec 8) length₂)
    (offset high cursor value : Int) (count : Nat)
    (remaining : (cursor + 1).toNat = count)
    (equalBytes : ∀ index ∈ wordRange high, sourceByte first (offset + index) = sourceByte second (offset + index)) :
    (IntRange.forIn'.loop (m := Id) (wordRange high)
      (fun index _ value => pure (.yield (accumulateWord first offset index value))) value cursor (by simp [wordRange])).run =
    (IntRange.forIn'.loop (m := Id) (wordRange high)
      (fun index _ value => pure (.yield (accumulateWord second offset index value))) value cursor (by simp [wordRange])).run := by
  induction count generalizing cursor value with
  | zero =>
    have absent : ¬ cursor ∈ wordRange high := by
      simp [wordRange, Membership.mem]
      omega
    rw [IntRange.forIn'.loop, IntRange.forIn'.loop, dif_neg absent, dif_neg absent]
  | succ count ih =>
    rw [IntRange.forIn'.loop, IntRange.forIn'.loop]
    by_cases present : cursor ∈ wordRange high
    · simp only [dif_pos present]
      have interval : 0 ≤ cursor ∧ cursor ≤ high := by
        simpa [wordRange, Membership.mem] using present
      have same : accumulateWord first offset cursor value = accumulateWord second offset cursor value := by
        simp [accumulateWord, equalBytes cursor present]
      have nextCount : (cursor + (wordRange high).step + 1).toNat = count := by
        simp [wordRange]
        omega
      rw [same]
      exact ih _ _ nextCount
    · rw [dif_neg present, dif_neg present]

theorem elf_read_depends_only_on_field_bytes {length₁ length₂ : Nat}
    (first : Vector (BitVec 8) length₁) (second : Vector (BitVec 8) length₂)
    (offset count : Int)
    (same : ∀ i, 0 ≤ i → i < count → sourceByte first (offset + i) = sourceByte second (offset + i)) :
    zkvm_rd first offset count = zkvm_rd second offset count := by
  rw [elf_read_is_byte_fold, elf_read_is_byte_fold]
  change (IntRange.forIn' (wordRange (count - 1)) 0
    (fun index _ value => pure (.yield (accumulateWord first offset index value))) : Id Int).run =
      (IntRange.forIn' (wordRange (count - 1)) 0
        (fun index _ value => pure (.yield (accumulateWord second offset index value))) : Id Int).run
  unfold IntRange.forIn'
  apply word_loop_eq first second offset (count - 1) (count - 1) 0 _ rfl
  intro index member
  have range : 0 ≤ index ∧ index ≤ count - 1 := by
    simpa [wordRange, Membership.mem] using member
  exact same index range.1 (by omega)

/-- Program-header decoding uses only the field bytes that describe a loadable
image. The alignment field at the end of each header is outside those fields. -/
theorem elf_program_header_depends_only_on_field_bytes {length₁ length₂ : Nat}
    (first : Vector (BitVec 8) length₁) (second : Vector (BitVec 8) length₂)
    (base : Int)
    (same : ∀ i, 0 ≤ i → i < 48 → sourceByte first (base + i) = sourceByte second (base + i)) :
    zkvm_parse_phdr first base = zkvm_parse_phdr second base := by
  have readSame (start width : Int) (lo : 0 ≤ start) (hi : start + width ≤ 48) :
      zkvm_rd first (base + start) width = zkvm_rd second (base + start) width := by
    apply elf_read_depends_only_on_field_bytes
    intro index positive within
    simpa only [Int.add_assoc] using same (start + index) (by omega) (by omega)
  have typeSame : zkvm_rd first base 4 = zkvm_rd second base 4 := by
    simpa using readSame 0 4 (by decide) (by decide)
  simp only [zkvm_parse_phdr, typeSame,
    readSame 4 4 (by decide) (by decide), readSame 8 8 (by decide) (by decide),
    readSame 16 8 (by decide) (by decide), readSame 24 8 (by decide) (by decide),
    readSame 32 8 (by decide) (by decide), readSame 40 8 (by decide) (by decide)]

private theorem program_header_loop_eq {length₁ length₂ : Nat}
    (first : Vector (BitVec 8) length₁) (second : Vector (BitVec 8) length₂)
    (base count : Int)
    (tableBytes : ∀ index, 0 ≤ index → index < count → ∀ byte, 0 ≤ byte → byte < 48 →
      sourceByte first (base + index * 56 + byte) = sourceByte second (base + index * 56 + byte)) :
    forIn (wordRange (count - 1)) [] (parse_headers_step first base) =
      forIn (wordRange (count - 1)) [] (parse_headers_step second base) := by
  change IntRange.forIn' (wordRange (count - 1)) []
      (fun index _ => parse_headers_step first base index) =
    IntRange.forIn' (wordRange (count - 1)) []
      (fun index _ => parse_headers_step second base index)
  congr 1
  funext index member accumulator
  have range : 0 ≤ index ∧ index ≤ count - 1 := by
    simpa [wordRange, Membership.mem] using member
  have header := elf_program_header_depends_only_on_field_bytes first second (base + index * 56)
    (tableBytes index range.1 (by omega))
  simp [parse_headers_step, header]

/-- Equal checked header bytes and program-header fields give the same
validation result, independently of the remaining bytes of a same-size file. -/
theorem validation_depends_only_on_elf_and_program_header_fields {length₁ length₂ : Nat}
    (profile : MemoryProfile) (first : Vector (BitVec 8) length₁) (second : Vector (BitVec 8) length₂)
    (sameLength : length₁ = length₂)
    (headerBytes : ElfHeaderBytesMatch first second)
    (tableBytes : ∀ index, 0 ≤ index → index < zkvm_rd first 56 2 → ∀ byte, 0 ≤ byte → byte < 48 →
      sourceByte first (zkvm_rd first 32 8 + index * 56 + byte) =
      sourceByte second (zkvm_rd first 32 8 + index * 56 + byte)) :
    zkvm_validate profile first = zkvm_validate profile second := by
  subst length₂
  have field (start width : Int) (member : (start, width) ∈ ElfHeaderFieldWindows) :
      zkvm_rd first start width = zkvm_rd second start width :=
    elf_read_depends_only_on_field_bytes first second start width (headerBytes _ member)
  have parsed := program_header_loop_eq first second (zkvm_rd first 32 8) (zkvm_rd first 56 2) tableBytes
  simp only [wordRange] at parsed
  unfold parse_headers_step at parsed
  simp only [zkvm_validate, Vector.length, pure_bind,
    ← field 0 4 (by decide), ← field 4 1 (by decide), ← field 5 1 (by decide),
    ← field 16 2 (by decide), ← field 18 2 (by decide), ← field 24 8 (by decide),
    ← field 32 8 (by decide), ← field 54 2 (by decide), ← field 56 2 (by decide), parsed]

private theorem segment_checks_ignore_unused_file_bytes (profile : MemoryProfile)
    (firstLength secondLength : Int) (headers : List zkvm_phdr)
    (within : ∀ h ∈ headers, h.offset + h.filesz ≤ firstLength ∧ h.offset + h.filesz ≤ secondLength) :
    zkvm_check_segments profile firstLength headers = zkvm_check_segments profile secondLength headers := by
  induction headers with
  | nil => rfl
  | cons h hs ih =>
    obtain ⟨firstEnd, secondEnd⟩ := within h (by simp)
    have tail := ih (fun h member => within h (List.mem_cons_of_mem _ member))
    have firstOk : (h.offset + h.filesz >b firstLength) = false := by simpa using firstEnd
    have secondOk : (h.offset + h.filesz >b secondLength) = false := by simpa using secondEnd
    simp only [zkvm_check_segments, firstOk, secondOk, Bool.false_eq_true, if_false, tail]

private theorem run_parse_if {ε α : Type} (condition : Prop) [Decidable condition]
    (yes no : ExceptM ε α) :
    ExceptT.run (if condition then yes else no) =
      if condition then ExceptT.run yes else ExceptT.run no := by
  split <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Once both file lengths cover the fixed header, table and every load
extent, the parser's result is independent of surplus file bytes. -/
theorem validation_ignores_surplus_file_bytes {length₁ length₂ : Nat}
    (profile : MemoryProfile) (first : Vector (BitVec 8) length₁) (second : Vector (BitVec 8) length₂)
    (firstHeader : 64 ≤ length₁) (secondHeader : 64 ≤ length₂)
    (headerBytes : ElfHeaderBytesMatch first second)
    (tableBytes : ∀ index, 0 ≤ index → index < zkvm_rd first 56 2 → ∀ byte, 0 ≤ byte → byte < 48 →
      sourceByte first (zkvm_rd first 32 8 + index * 56 + byte) =
      sourceByte second (zkvm_rd first 32 8 + index * 56 + byte))
    (firstTable : zkvm_rd first 32 8 + zkvm_rd first 56 2 * 56 ≤ (length₁ : Int))
    (secondTable : zkvm_rd first 32 8 + zkvm_rd first 56 2 * 56 ≤ (length₂ : Int))
    (payloads : ∀ index, 0 ≤ index → index < zkvm_rd first 56 2 →
      let h := zkvm_parse_phdr first (zkvm_rd first 32 8 + index * 56)
      h.ptype = 1 → h.offset + h.filesz ≤ (length₁ : Int) ∧ h.offset + h.filesz ≤ (length₂ : Int)) :
    zkvm_validate profile first = zkvm_validate profile second := by
  have field (start width : Int) (member : (start, width) ∈ ElfHeaderFieldWindows) :
      zkvm_rd first start width = zkvm_rd second start width :=
    elf_read_depends_only_on_field_bytes first second start width (headerBytes _ member)
  let base := zkvm_rd first 32 8
  let count := zkvm_rd first 56 2
  have headerBounds (i : Int) (member : i ∈ wordRange (count - 1)) :
      let h := zkvm_parse_phdr first (base + i * 56)
      h.ptype = 1 → h.offset + h.filesz ≤ (length₁ : Int) ∧ h.offset + h.filesz ≤ (length₂ : Int) := by
    have interval : 0 ≤ i ∧ i ≤ count - 1 := by simpa [wordRange, Membership.mem] using member
    exact payloads i interval.1 (by change i < count; omega)
  obtain ⟨headers, parsed, bounds⟩ := parse_header_loop first base (count - 1) (count - 1)
    _ rfl (fun h => h.ptype = 1 → h.offset + h.filesz ≤ (length₁ : Int) ∧ h.offset + h.filesz ≤ (length₂ : Int))
    headerBounds [] (by simp)
  have checks := segment_checks_ignore_unused_file_bytes profile (length₁ : Int) (length₂ : Int)
    (zkvm_loads headers) (fun h member =>
      let load := (load_headers_iff h headers).mp member
      bounds h load.1 load.2)
  have parsing := program_header_loop_eq first second base count tableBytes
  have firstHeaderFits : (length₁ <b 64) = false := by simpa using firstHeader
  have secondHeaderFits : (length₂ <b 64) = false := by simpa using secondHeader
  have firstTableFits : (base + count * 56 >b (length₁ : Int)) = false := by simpa using firstTable
  have secondTableFits : (base + count * 56 >b (length₂ : Int)) = false := by simpa using secondTable
  change ExceptT.run (forIn (wordRange (count - 1)) [] (parse_headers_step first base)) = .ok headers at parsed
  have parsedSecond : ExceptT.run (forIn (wordRange (count - 1)) [] (parse_headers_step second base)) =
      .ok headers := by rw [← parsing, parsed]
  unfold parse_headers_step at parsed parsedSecond
  simp only [base, count, wordRange] at parsed parsedSecond firstTableFits secondTableFits
  simp only [zkvm_validate, ExceptM.run, Vector.length, pure_bind, bind_pure,
    ← field 0 4 (by decide), ← field 4 1 (by decide), ← field 5 1 (by decide),
    ← field 16 2 (by decide), ← field 18 2 (by decide), ← field 24 8 (by decide),
    ← field 32 8 (by decide), ← field 54 2 (by decide), ← field 56 2 (by decide),
    firstHeaderFits, secondHeaderFits, firstTableFits, secondTableFits]
  cases zkvm_profile_error profile
  · simp only [Bool.false_or, Bool.or_false, run_parse_if, run_parse_bind,
      parsed, parsedSecond, checks]
  · rfl

end ZkvmRef
