import ZkvmRef.LoaderSpec
import ZkvmRef.Run

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

private theorem unsigned_le {n : Nat} (x y : BitVec n) :
    zopz0zIzJ_u x y = true ↔ x.toNat ≤ y.toNat := by
  simp [zopz0zIzJ_u, Sail.BitVec.toNatInt]

private theorem toNat_sub_lt {n : Nat} (x y : BitVec n) (lt : x.toNat < y.toNat) :
    (x - y).toNat = 2 ^ n + x.toNat - y.toNat := by
  have fits := y.isLt
  rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
  omega

/-- In a nonwrapping, nonzero-base mapping, Sail's rotated range comparison is
exact for a positive-width access, even if its exclusive end is 2^64. -/
theorem pma_range_subset_iff (a n b size : BitVec 64) (positive : 0 < n.toNat)
    (accessBound : a.toNat + n.toNat ≤ 2 ^ 64) (notNull : 0 < b.toNat)
    (regionBound : b.toNat + size.toNat ≤ 2 ^ 64) :
    range_subset a n b size = true ↔
       b.toNat ≤ a.toNat ∧ a.toNat + n.toNat ≤ b.toNat + size.toNat := by
  have bEnd : b + size - b = size := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [range_subset, bEnd, Bool.and_eq_true, unsigned_le]
  have nFits := n.isLt
  by_cases top : a.toNat + n.toNat = 2 ^ 64
  · have aEnd : (a + n).toNat = 0 := by rw [BitVec.toNat_add, top, Nat.mod_self]
    rw [toNat_sub_lt (a + n) b (by omega), aEnd]
    by_cases ordered : b.toNat ≤ a.toNat
    · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr ordered)]
      omega
    · rw [toNat_sub_lt a b (by omega)]
      omega
  · have aEnd : (a + n).toNat = a.toNat + n.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    by_cases ordered : b.toNat ≤ a.toNat
    · have endOrdered : b ≤ a + n := BitVec.le_def.mpr (by omega)
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr ordered),
        BitVec.toNat_sub_of_le endOrdered, aEnd]
      omega
    · rw [toNat_sub_lt a b (by omega)]
      by_cases endOrdered : b.toNat ≤ (a + n).toNat
      · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr endOrdered), aEnd]
        omega
      · rw [toNat_sub_lt (a + n) b (by omega), aEnd]
        omega

private theorem no_pma_match_at_gap (regions : List PMA_Region) (base size : BitVec 64)
    (gap : Nat) (bounded : base.toNat + size.toNat ≤ 2 ^ 64)
    (inside : InRange base.toNat size.toNat gap)
    (outside : ∀ r ∈ regions, 0 < r.base.toNat ∧ r.base.toNat + r.size.toNat ≤ 2 ^ 64 ∧
      ¬ InRange r.base.toNat r.size.toNat gap) :
    matching_pma_region_bits_range regions base size = none := by
  induction regions with
  | nil => rfl
  | cons r rs ih =>
    have head := outside r List.mem_cons_self
    have rejected : range_subset base size r.base r.size = false := by
      cases found : range_subset base size r.base r.size
      · rfl
      · have ⟨first, last⟩ := (pma_range_subset_iff _ _ _ _ (by rcases inside with ⟨_, _⟩; omega)
            bounded head.1 head.2.1).mp found
        exact False.elim (head.2.2 (by rcases inside with ⟨_, _⟩; constructor <;> omega))
    simp only [matching_pma_region_bits_range, rejected, Bool.false_eq_true, if_false]
    exact ih (fun q member => outside q (List.mem_cons_of_mem _ member))

private theorem read_register {r : Register} (s : MState) (value : RegisterType r)
    (stored : s.regs.get? r = some value) :
    (Sail.readReg r).run s = .ok value s := by
  unfold Sail.readReg PreSail.readReg
  rw [EStateM.run_bind, show (get : SailM MState).run s = .ok s s from rfl]
  simp only [stored]
  rfl

private theorem lift_sail {ε α : Type} (s : MState) (action : SailM α) :
    (liftM action : ExceptT ε SailM α).run.run s =
      match action.run s with
      | .ok a t => .ok (.ok a) t
      | .error e t => .error e t := by
  change (action >>= fun a => pure (Except.ok a)).run s = _
  rw [EStateM.run_bind]
  cases action.run s <;> rfl

private theorem pma_missing_region_faults (s : MState) (address : physaddr) (width : Nat)
    (access : MemoryAccessType mem_payload) (fault : ExceptionType)
    (stored : s.regs.get? Register.pma_regions = some (pmaRegions s))
    (absent : matching_pma_region (pmaRegions s) address width = none)
    (kind : (accessFaultFromAccessType access).run s = .ok fault s) :
    (pmaCheck address width access .PBMT_PMA false).run s = .ok (some fault) s := by
  simp [pmaCheck, SailME.run, PreSail.PreSailME.run, EStateM.run_bind, lift_sail,
    read_register s _ stored, absent, kind, SailME.throw, PreSail.PreSailME.throw, ExceptT.run_bind]
  rfl

private theorem pma_width_exact (width : Nat) (bounded : width < 2 ^ 64) :
    (to_bits width : BitVec 64).toNat = width := by
  simp [to_bits, Sail.get_slice_int, BitVec.extractLsb']
  omega

/-- For the pinned PMP-disabled target, one guard byte in the footprint makes
Sail reject the entire physical access before any memory read or write. The
regions use mathematical endpoints, not wrapped 64-bit addresses. -/
theorem physical_guard_access_faults (s : MState) (p : MemoryProfile)
    (address : physaddr) (width byte : Nat) (access : MemoryAccessType mem_payload)
    (privilege : Privilege)
    (scalar : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ())
    (stored : s.regs.get? Register.pma_regions = some (pmaRegions s))
    (unmapped : GuardsUnmapped p s)
    (bounds : ∀ r ∈ pmaRegions s, 0 < r.size.toNat ∧ r.base.toNat + r.size.toNat ≤ 2 ^ 64)
    (inside : InRange (bits_of_physaddr address).toNat width byte)
    (bounded : (bits_of_physaddr address).toNat + width ≤ 2 ^ 64)
    (widthFit : width < 2 ^ 64)
    (guard : InRange zkvm_null_page.base.toNat zkvm_null_page.size.toNat byte ∨
      InRange (zkvm_stack_guard p).base.toNat (zkvm_stack_guard p).size.toNat byte) :
    ∃ fault, (phys_access_check access .PBMT_PMA privilege address width false).run s =
      .ok (some fault) s := by
  have missing : matching_pma_region (pmaRegions s) address width = none := by
    have start : (zero_extend (bits_of_physaddr address) : BitVec 64).toNat =
        (bits_of_physaddr address).toNat := by
      simp [zero_extend, Sail.BitVec.zeroExtend, BitVec.zeroExtend]
    have size := pma_width_exact width widthFit
    unfold matching_pma_region
    apply no_pma_match_at_gap _ _ _ byte
    · rwa [start, size]
    · rwa [start, size]
    · intro r member
      have ⟨positive, bounded⟩ := bounds r member
      refine ⟨?_, bounded, unmapped r member byte guard⟩
      by_cases zero : r.base.toNat = 0
      · exact False.elim (unmapped r member 0 (Or.inl (by unfold InRange; decide)) ⟨by omega, by omega⟩)
      · omega
  have pmp : (pmpCheck address width access privilege).run s = .ok none s := rfl
  unfold phys_access_check
  rw [EStateM.run_bind, pmp]
  obtain rfl | rfl | rfl := scalar
  · exact ⟨_, pma_missing_region_faults s address width _ _ stored missing rfl⟩
  · exact ⟨_, pma_missing_region_faults s address width _ _ stored missing rfl⟩
  · exact ⟨_, pma_missing_region_faults s address width _ _ stored missing rfl⟩

private theorem split_sizes (s : MState) (address : virtaddr) (width : Nat) (count chunk : Int)
    (positive : 0 < width)
    (part : (split_misaligned address width).run s = .ok (count, chunk) s) :
    0 < chunk ∧ count * chunk = width := by
  unfold split_misaligned at part
  simp only [sys_misaligned_byte_by_byte, Bool.false_eq_true, if_false] at part
  split at part
  · have eq : ((1 : Int), (width : Int)) = (count, chunk) := EStateM.Result.ok.inj part |>.1
    rcases Prod.mk.inj eq with ⟨rfl, rfl⟩
    simp [positive]
  · let block : Int := 2 ^i BitVec.countTrailingZeros (bits_of_virtaddr address)
    let blocks := Int.tdiv width block
    have blockPos : 0 < block := Int.pow_pos (by decide : (0 : Int) < 2)
    have nonnegative : 0 ≤ blocks := Int.tdiv_nonneg (Int.natCast_nonneg _) (Int.le_of_lt blockPos)
    let assertSize : SailM Unit :=
      PreSail.assert (width == (blocks * block).toNat) "sys/split_access_utils.sail:60.51-60.52"
    change (assertSize >>= fun _ => pure (blocks, block)).run s = _ at part
    by_cases exactSize : width = (blocks * block).toNat
    · have eq : (blocks, block) = (count, chunk) := by
        have success : assertSize.run s = .ok () s := by
          simp [assertSize, PreSail.assert, exactSize]
        simp only [EStateM.run_bind, success] at part
        exact (EStateM.Result.ok.inj part).1
      have castSize : (width : Int) = ((blocks * block).toNat : Int) :=
        congrArg (fun n : Nat => (n : Int)) exactSize
      rw [Int.toNat_of_nonneg (Int.mul_nonneg nonnegative (Int.le_of_lt blockPos))] at castSize
      rcases Prod.mk.inj eq with ⟨rfl, rfl⟩
      exact ⟨blockPos, castSize.symm⟩
    · have failure : assertSize.run s = .error (.Assertion "sys/split_access_utils.sail:60.51-60.52") s := by
        simp [assertSize, PreSail.assert, exactSize]
      simp only [EStateM.run_bind, failure] at part
      contradiction

/-- Every byte of a scalar footprint belongs to a subaccess from the actual
Sail splitter, including when the byte lies after the first subaccess. -/
theorem scalar_split_covers_byte (s : MState) (address : virtaddr) (width byte : Nat)
    (count chunk : Int)
    (part : (split_misaligned address width).run s = .ok (count, chunk) s)
    (inside : InRange (bits_of_virtaddr address).toNat width byte) :
    ∃ i < count.toNat,
      (i + 1) * chunk.toNat ≤ width ∧
      InRange ((bits_of_virtaddr address).toNat + i * chunk.toNat) chunk.toNat byte := by
  let base := (bits_of_virtaddr address).toNat
  change InRange base width byte at inside
  obtain ⟨first, last⟩ := inside
  have ⟨chunkPositive, total⟩ := split_sizes s address width count chunk (by omega) part
  have countNonnegative : 0 ≤ count := by
    by_cases negative : count < 0
    · have neg := Int.mul_neg_of_neg_of_pos negative chunkPositive
      omega
    · omega
  have size : count.toNat * chunk.toNat = width := by
    have eq : ((count.toNat * chunk.toNat : Nat) : Int) = width := by
      rw [Int.natCast_mul, Int.toNat_of_nonneg countNonnegative, Int.toNat_of_nonneg (by omega)]
      exact total
    exact_mod_cast eq
  have positive : 0 < chunk.toNat := by omega
  let i := (byte - base) / chunk.toNat
  have beforeLast : i < count.toNat :=
    (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
  have lower := Nat.div_mul_le_self (byte - base) chunk.toNat
  have upper := Nat.mod_lt (byte - base) positive
  have remainder := Nat.mod_add_div (byte - base) chunk.toNat
  rw [Nat.mul_comm chunk.toNat] at remainder
  have endWithin := Nat.mul_le_mul_right chunk.toNat beforeLast
  rw [size] at endWithin
  refine ⟨i, beforeLast, endWithin, ?_⟩
  change InRange (base + i * chunk.toNat) chunk.toNat byte
  unfold i InRange
  exact ⟨by omega, by omega⟩

/-- In the reference's bare physical address space, a guard byte in the original
scalar footprint is checked at its real split address and denies that subaccess. -/
theorem split_guard_subaccess_denied (s : MState) (p : MemoryProfile) (address : virtaddr)
    (width byte : Nat) (count chunk : Int) (access : MemoryAccessType mem_payload)
    (privilege : Privilege) (scalar : access = .Load .Data ∨ access = .Store .Data)
    (part : (split_misaligned address width).run s = .ok (count, chunk) s)
    (stored : s.regs.get? Register.pma_regions = some (pmaRegions s))
    (unmapped : GuardsUnmapped p s)
    (bounds : ∀ r ∈ pmaRegions s, 0 < r.size.toNat ∧ r.base.toNat + r.size.toNat ≤ 2 ^ 64)
    (inside : InRange (bits_of_virtaddr address).toNat width byte)
    (bounded : (bits_of_virtaddr address).toNat + width ≤ 2 ^ 64)
    (widthFit : width ≤ 8)
    (guard : InRange zkvm_null_page.base.toNat zkvm_null_page.size.toNat byte ∨
      InRange (zkvm_stack_guard p).base.toNat (zkvm_stack_guard p).size.toNat byte) :
    ∃ i < count.toNat, ∃ fault,
      (phys_access_check access .PBMT_PMA privilege
        (.Physaddr (Sail.BitVec.addInt (bits_of_virtaddr address) ((i : Int) * chunk)))
        chunk.toNat false).run s = .ok (some fault) s := by
  obtain ⟨i, index, ending, covered⟩ := scalar_split_covers_byte s address width byte count chunk part inside
  let base := (bits_of_virtaddr address).toNat
  have ending' : base + i * chunk.toNat + chunk.toNat ≤ 2 ^ 64 := by
    rw [Nat.add_mul, Nat.one_mul] at ending
    unfold base
    omega
  have startBound : base + i * chunk.toNat < 2 ^ 64 := by
    rcases covered with ⟨belowByte, hi⟩
    change byte < base + i * chunk.toNat + chunk.toNat at hi
    change base + i * chunk.toNat ≤ byte at belowByte
    omega
  have chunkCast : (chunk.toNat : Int) = chunk := by
    have sizePositive : 0 < chunk.toNat := by rcases covered with ⟨_, _⟩; omega
    exact Int.toNat_of_nonneg (by omega)
  have offsetExact : (BitVec.ofInt 64 ((i : Int) * chunk)).toNat = i * chunk.toNat := by
    have castOffset : ((i * chunk.toNat : Nat) : Int) = (i : Int) * chunk := by
      rw [Int.natCast_mul, chunkCast]
    rw [← castOffset, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
    rfl
  let subAddress : physaddr :=
    .Physaddr (Sail.BitVec.addInt (bits_of_virtaddr address) ((i : Int) * chunk))
  have start : (bits_of_physaddr subAddress).toNat = base + i * chunk.toNat := by
    change (Sail.BitVec.addInt (bits_of_virtaddr address) ((i : Int) * chunk)).toNat = _
    rw [Sail.BitVec.addInt, BitVec.toNat_add, offsetExact, Nat.mod_eq_of_lt startBound]
  have narrow : chunk.toNat < 2 ^ 64 := by
    rw [Nat.add_mul, Nat.one_mul] at ending
    omega
  exact ⟨i, index, physical_guard_access_faults s p subAddress chunk.toNat byte access privilege
    (scalar.elim Or.inl (fun h => Or.inr (Or.inl h))) stored unmapped bounds
    (by rw [start]; exact covered) (by rw [start]; exact ending') narrow guard⟩

/-- A physical access fault is propagated before either checked memory path
attempts to read or change a byte; the fault is not an RTS error. -/
theorem physical_fault_short_circuits (s t : MState) (address : physaddr) (width : Nat)
    (access : MemoryAccessType mem_payload) (pbmt : page_based_mem_type) (privilege : Privilege)
    (fault : ExceptionType) (aq rl : Bool)
    (checked : (phys_access_check access pbmt privilege address width false).run s = .ok (some fault) t) :
    (checked_mem_read access pbmt privilege address width aq rl false false).run s = .ok (.Err fault) t ∧
      ∀ value : BitVec (8 * width),
        (checked_mem_write address width value access pbmt privilege () aq rl false).run s =
          .ok (.Err fault) t := by
  constructor
  · rw [checked_mem_read, EStateM.run_bind, checked]
    rfl
  · intro value
    rw [checked_mem_write, EStateM.run_bind, checked]
    rfl

/-- The virtual-memory exception path carries the fault address into the ISA
trap, leaving the machine state intact until the trap handler runs. -/
theorem memory_fault_reports_trap (s : MState) (address : virtaddr) (fault : ExceptionType)
    (privilege : Privilege) (pc : BitVec 64)
    (privStored : s.regs.get? Register.cur_privilege = some privilege)
    (pcStored : s.regs.get? Register.PC = some pc) :
    (memory_exception address fault).run s =
      .ok (.Trap (privilege, make_sync_exception fault (bits_of_virtaddr address), pc)) s := by
  simp only [memory_exception, trap, EStateM.run_bind, read_register s _ privStored,
    read_register s _ pcStored]
  rfl

/-- ISA dispatch commits an execution trap's vector without retirement.
This is the decoded-instruction path (`Step_Execute`), not a fetch failure. -/
theorem try_step_memory_trap_commits_pc (s executed handled : MState)
    (privilege : Privilege) (exception : sync_exception) (pc : BitVec 64) (word : instbits)
    (increment : Bool)
    (privStored : s.regs.get? Register.cur_privilege = some privilege)
    (counterPermission : (should_inc_minstret privilege).run s = .ok increment s)
    (active : (s.regs.insert Register.minstret_increment increment).get? Register.hart_state =
      some (.HART_ACTIVE ()))
    (trapped : (run_hart_active 0).run
      {s with regs := s.regs.insert Register.minstret_increment increment} =
      .ok (.Step_Execute (.Trap (privilege, exception, pc), word)) executed)
    (handler : (exception_handler privilege exception pc).run executed = .ok zkvm_trap_vector handled)
    (activeAfter : handled.regs.get? Register.hart_state = some (.HART_ACTIVE ()))
    (counterAfter : handled.regs.get? Register.minstret_increment = some increment) :
    (try_step 0 true).run s = .ok false {handled with
      regs := (handled.regs.insert Register.nextPC zkvm_trap_vector).insert Register.PC zkvm_trap_vector} := by
  let pre := {s with regs := s.regs.insert Register.minstret_increment increment}
  let next := {handled with regs := handled.regs.insert Register.nextPC zkvm_trap_vector}
  let final := {next with regs := next.regs.insert Register.PC zkvm_trap_vector}
  have setCounter : (Sail.writeReg Register.minstret_increment increment).run s = .ok () pre := rfl
  have setNext : (set_next_pc zkvm_trap_vector).run handled = .ok () next := rfl
  have nextPc : next.regs.get? Register.nextPC = some zkvm_trap_vector := by
    simp [next, Std.ExtDHashMap.get?_insert_self]
  have finalPc : final.regs.get? Register.PC = some zkvm_trap_vector := by
    simp [final, Std.ExtDHashMap.get?_insert_self]
  have setPc : (Sail.writeReg Register.PC zkvm_trap_vector).run next = .ok () final := rfl
  have tick : (tick_pc ()).run next = .ok () final := by
    simp only [tick_pc, EStateM.run_bind, read_register _ _ nextPc, setPc, read_register _ _ finalPc]
    rfl
  have hart : next.regs.get? Register.hart_state = some (.HART_ACTIVE ()) := by
    simp [next, Std.ExtDHashMap.get?_insert, activeAfter]
  have count : final.regs.get? Register.minstret_increment = some increment := by
    simp [final, next, Std.ExtDHashMap.get?_insert, counterAfter]
  have ran : (run_hart_active 0).run pre =
      .ok (.Step_Execute (.Trap (privilege, exception, pc), word)) executed := trapped
  simp only [try_step, EStateM.run_bind, read_register _ _ privStored, counterPermission, setCounter,
    read_register (r := Register.hart_state) pre _ active, ran, handler, setNext,
    read_register _ _ hart, tick, read_register _ _ count]
  rfl

/-- Once a decoded instruction delivers a trap to the configured vector, a
non-host-dispatched step produces the terminal fault for every positive fuel
budget. The wrapper counts the scalar once, not once per subaccess. -/
theorem delivered_instruction_trap_is_terminal (s trapped : MState) (pc previous : BitVec 64)
    (recognized : Bool) (fuel : Nat)
    (pcStored : s.regs.get? Register.PC = some pc)
    (noHost : (zkvm_host_at pc).run s = .ok none s)
    (running : s.regs.get? Register.zkvm_halt = some none)
    (stored : s.regs.get? Register.zkvm_misaligned_accesses = some previous)
    (recognition : (zkvm_misaligned_data_access ()).run s = .ok recognized s)
    (delivered : (try_step 0 true).run (if recognized then
      {s with regs := s.regs.insert Register.zkvm_misaligned_accesses (BitVec.addInt previous 1)}
      else s) = .ok false trapped)
    (trapPc : trapped.regs.get? Register.PC = some zkvm_trap_vector)
    (preHalt : trapped.regs.get? Register.zkvm_halt = some none) :
    (runFinal (fuel + 1) s).1.outcome = .fault := by
  let final : MState :=
    {trapped with regs := trapped.regs.insert Register.zkvm_halt (some (.ZKVM_Fault ()))}
  have counterWrite :
      (Sail.writeReg Register.zkvm_misaligned_accesses (BitVec.addInt previous 1)).run s =
      .ok () {s with regs := s.regs.insert Register.zkvm_misaligned_accesses (BitVec.addInt previous 1)} := rfl
  have wrapped : (zkvm_instruction_step ()).run s = .ok () final := by
    cases recognized <;> simp only [Bool.false_eq_true, if_false, if_true] at delivered <;>
      simp only [zkvm_instruction_step, EStateM.run_bind, recognition, Bool.false_eq_true,
        if_false, if_true, show (pure () : SailM Unit).run s = .ok () s from rfl,
        read_register s _ stored, counterWrite, delivered, read_register trapped _ trapPc,
        beq_self_eq_true, zkvm_halt_with, read_register trapped _ preHalt] <;> rfl
  have stepped : step s = .ok final := by
    unfold step runM zkvm_step
    simp only [EStateM.run_bind, read_register s _ running,
      show (pure () : SailM Unit).run s = .ok () s from rfl,
      read_register s _ pcStored, noHost, wrapped]
    rfl
  have before : haltOf s = none := by simp [haltOf, regOr, running]
  have after : haltOf final = some (.ZKVM_Fault ()) := by
    simp [haltOf, regOr, final, Std.ExtDHashMap.get?_insert_self]
  simp only [runFinal, before, stepped]
  cases fuel <;> simp only [runFinal, after, Outcome.ofHalt]

/-- The permission triple installed by Sail is exactly the loader permission,
not an approximation based on whether the PMA region is main memory. -/
theorem installed_permission_exact (r : zkvm_region) :
    let attr := (zkvm_pma_region r).attributes
    (attr.readable, attr.writable, attr.executable) =
      match r.perm with
      | .ZKVM_PERM_R => (true, false, false)
      | .ZKVM_PERM_RW => (true, true, false)
      | .ZKVM_PERM_X => (false, false, true)
      | .ZKVM_PERM_RX => (true, false, true) := by
  cases r with | mk _ _ perm => cases perm <;> rfl

private theorem pma_regions_eq_map (rs : List zkvm_region) :
    zkvm_pma_regions rs = rs.map zkvm_pma_region := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [zkvm_pma_regions, ih]

/-- No region produced by the actual installer is both writable and executable. -/
theorem installed_wx (s : MState) (rs : List zkvm_region)
    (stored : s.regs.get? Register.pma_regions = some (zkvm_pma_regions rs)) : WXRespected s := by
  intro r member
  simp only [pmaRegions, regOr, stored, pma_regions_eq_map, List.mem_map] at member
  obtain ⟨q, _, rfl⟩ := member
  cases q with | mk _ _ perm => cases perm <;> simp [zkvm_pma_region]

private def pageBounded (p : zkvm_pages) : Prop :=
  0 < p.first ∧ p.first ≤ p.last ∧ (p.last + 1) * 4096 ≤ 2 ^ 64

private def regionBounded (r : zkvm_region) : Prop :=
  0 < r.base.toNat ∧ 0 < r.size.toNat ∧ r.base.toNat + r.size.toNat ≤ 2 ^ 64

private def regionContains (r : zkvm_region) (byte : Int) : Prop :=
  (r.base.toNat : Int) ≤ byte ∧ byte < (r.base.toNat : Int) + r.size.toNat

private def pageContains (p : zkvm_pages) (byte : Int) : Prop :=
  p.first ≤ byte / 4096 ∧ byte / 4096 ≤ p.last

private def encodePages (p : zkvm_pages) : zkvm_region :=
  { base := to_bits_truncate (p.first * zkvm_page)
    size := to_bits_truncate ((p.last - p.first + 1) * zkvm_page)
    perm := p.perm }

private theorem truncation_exact (x : Int) (lo : 0 ≤ x) (hi : x < 2 ^ 64) :
    ((to_bits_truncate x : BitVec 64).toNat : Int) = x := by
  simp [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb']
  omega

private theorem encode_page_endpoints (p : zkvm_pages) (valid : pageBounded p) :
    ((encodePages p).base.toNat : Int) = p.first * 4096 ∧
      ((encodePages p).size.toNat : Int) = (p.last - p.first + 1) * 4096 := by
  rcases valid with ⟨positive, ordered, bound⟩
  have start : ((encodePages p).base.toNat : Int) = p.first * 4096 := by
    change ((to_bits_truncate (p.first * 4096) : BitVec 64).toNat : Int) = _
    exact truncation_exact _ (by omega) (by omega)
  have size : ((encodePages p).size.toNat : Int) = (p.last - p.first + 1) * 4096 := by
    change ((to_bits_truncate ((p.last - p.first + 1) * 4096) : BitVec 64).toNat : Int) = _
    exact truncation_exact _ (by omega) (by omega)
  exact ⟨start, size⟩

private theorem encode_pages_exact (p : zkvm_pages) (valid : pageBounded p) :
    regionBounded (encodePages p) ∧
      ∀ byte, regionContains (encodePages p) byte ↔ pageContains p byte := by
  have ⟨start, size⟩ := encode_page_endpoints p valid
  rcases valid with ⟨positive, ordered, bound⟩
  constructor
  · unfold regionBounded
    omega
  · intro byte
    unfold regionContains pageContains
    rw [start, size]
    omega

private theorem permission_beq (a b : zkvm_perm) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

private def permissionAt (regions : List zkvm_region) (byte : Int) (perm : zkvm_perm) : Prop :=
  ∃ r ∈ regions, regionContains r byte ∧ r.perm = perm

private theorem permission_at_cons (r : zkvm_region) (rs : List zkvm_region)
    (byte : Int) (perm : zkvm_perm) :
    permissionAt (r :: rs) byte perm ↔
      (regionContains r byte ∧ r.perm = perm) ∨ permissionAt rs byte perm := by
  simp only [permissionAt, List.mem_cons]
  constructor
  · rintro ⟨q, rfl | member, has⟩
    · exact Or.inl has
    · exact Or.inr ⟨q, member, has⟩
  · rintro (has | ⟨q, member, has⟩)
    · exact ⟨r, Or.inl rfl, has⟩
    · exact ⟨q, Or.inr member, has⟩

private theorem adjacent_merge (a b : zkvm_region) (wfA : regionBounded a)
    (wfB : regionBounded b) (adjacent : b.base.toNat = a.base.toNat + a.size.toNat) :
    let merged := {a with size := a.size + b.size}
    regionBounded merged ∧ ∀ x, regionContains merged x ↔ regionContains a x ∨ regionContains b x := by
  rcases wfA with ⟨aPositive, aSize, aBound⟩
  rcases wfB with ⟨bPositive, bSize, bBound⟩
  have added : (a.size + b.size).toNat = a.size.toNat + b.size.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  simp only [regionBounded, regionContains, added]
  constructor
  · exact ⟨aPositive, by omega, by omega⟩
  · intro x
    omega

/-- Coalescing adjacent equal-permission runs preserves exactly the original
byte permissions, including the last byte below the exclusive address limit.
Distinct permissions are not coalesced. -/
theorem coalesced_pages_exact (ps : List zkvm_pages)
    (bounded : ∀ p ∈ ps, 0 < p.first ∧ p.first ≤ p.last ∧ (p.last + 1) * 4096 ≤ 2 ^ 64) :
    (∀ r ∈ zkvm_regions_of ps, 0 < r.base.toNat ∧ 0 < r.size.toNat ∧
        r.base.toNat + r.size.toNat ≤ 2 ^ 64) ∧
      ∀ (byte : Int) (perm : zkvm_perm),
        (∃ r ∈ zkvm_regions_of ps, ((r.base.toNat : Int) ≤ byte ∧
          byte < (r.base.toNat : Int) + r.size.toNat) ∧ r.perm = perm) ↔
        ∃ p ∈ ps, (p.first ≤ byte / 4096 ∧ byte / 4096 ≤ p.last) ∧ p.perm = perm := by
  change (∀ r ∈ zkvm_regions_of ps, regionBounded r) ∧
    ∀ byte perm, permissionAt (zkvm_regions_of ps) byte perm ↔
      ∃ p ∈ ps, pageContains p byte ∧ p.perm = perm
  induction ps with
  | nil => simp [zkvm_regions_of, permissionAt]
  | cons p rest ih =>
    have pBounds := bounded p List.mem_cons_self
    have ⟨headBounded, headExact⟩ := encode_pages_exact p pBounds
    have ⟨tailBounded, tailExact⟩ := ih (fun q mem => bounded q (List.mem_cons_of_mem _ mem))
    have consExact (byte : Int) (perm : zkvm_perm) :
        (∃ q ∈ p :: rest, pageContains q byte ∧ q.perm = perm) ↔
        (pageContains p byte ∧ p.perm = perm) ∨ permissionAt (zkvm_regions_of rest) byte perm := by
      rw [tailExact]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨q, rfl | mem, covered⟩
        · exact Or.inl covered
        · exact Or.inr ⟨q, mem, covered⟩
      · rintro (covered | ⟨q, mem, covered⟩)
        · exact ⟨p, Or.inl rfl, covered⟩
        · exact ⟨q, Or.inr mem, covered⟩
    unfold zkvm_regions_of
    cases restRegions : zkvm_regions_of rest with
    | nil =>
      refine ⟨?_, ?_⟩
      · simpa only [List.mem_singleton, forall_eq] using headBounded
      · intro byte perm
        rw [consExact, permission_at_cons]
        simp only [restRegions, permissionAt, List.not_mem_nil, false_and, exists_false, or_false]
        change (regionContains (encodePages p) byte ∧ p.perm = perm) ↔ _
        rw [headExact]
    | cons r rs =>
      dsimp only
      split
      · rename_i joined
        simp only [Bool.and_eq_true, permission_beq, beq_iff_eq, Sail.BitVec.toNatInt] at joined
        have adjacent := joined.2
        change (r.base.toNat : Int) = (p.last + 1) * 4096 at adjacent
        have ⟨start, size⟩ := encode_page_endpoints p pBounds
        have adj : r.base.toNat = (encodePages p).base.toNat + (encodePages p).size.toNat := by omega
        rw [restRegions] at tailBounded
        have ⟨mergedBounded, mergedExact⟩ :=
          adjacent_merge (encodePages p) r headBounded (tailBounded r List.mem_cons_self) adj
        refine ⟨?_, ?_⟩
        · intro q member
          rcases List.mem_cons.mp member with rfl | mem
          · exact mergedBounded
          · exact tailBounded _ (List.mem_cons_of_mem _ mem)
        · intro byte perm
          rw [consExact, permission_at_cons, restRegions, permission_at_cons]
          change ((regionContains {encodePages p with size := (encodePages p).size + r.size} byte ∧
                    p.perm = perm) ∨ permissionAt rs byte perm) ↔ _
          rw [mergedExact, ← headExact, joined.1]
          grind
      · rw [restRegions] at tailBounded
        refine ⟨?_, ?_⟩
        · intro q member
          rcases List.mem_cons.mp member with rfl | mem
          · exact headBounded
          · exact tailBounded _ mem
        · intro byte perm
          rw [consExact, permission_at_cons, restRegions]
          change ((regionContains (encodePages p) byte ∧ p.perm = perm) ∨ _) ↔ _
          rw [headExact]

private theorem insert_pages_membership (p q : zkvm_pages) (ps : List zkvm_pages) :
    q ∈ zkvm_insert_pages p ps ↔ q = p ∨ q ∈ ps := by
  induction ps with
  | nil => simp [zkvm_insert_pages]
  | cons r rs ih =>
    simp only [zkvm_insert_pages]
    split
    · exact List.mem_cons
    · simp only [List.mem_cons, ih]
      grind

private theorem sort_pages_membership (p : zkvm_pages) (ps : List zkvm_pages) :
    p ∈ zkvm_sort_pages ps ↔ p ∈ ps := by
  induction ps with
  | nil => rfl
  | cons r rs ih =>
    simp only [zkvm_sort_pages, insert_pages_membership, ih, List.mem_cons]

private theorem guard_check_excludes_byte (ps : List zkvm_pages) (guard : zkvm_range)
    (checked : zkvm_maps_into ps guard = false) (p : zkvm_pages) (has : p ∈ ps)
    (byte : Nat) (inside : InRange guard.base.toNat guard.size.toNat byte) :
    ¬ pageContains p byte := by
  induction ps with
  | nil => simp at has
  | cons q qs ih =>
    simp only [zkvm_maps_into, Bool.or_eq_false_iff] at checked
    rcases List.mem_cons.mp has with eq | mem
    · subst p
      intro covered
      rcases covered with ⟨first, last⟩
      rcases inside with ⟨lo, hi⟩
      have intersects : ((q.first ≤b ((Sail.BitVec.toNatInt guard.base +
          Sail.BitVec.toNatInt guard.size - 1) / zkvm_page)) &&
          ((Sail.BitVec.toNatInt guard.base / zkvm_page ≤b q.last) &&
          (Sail.BitVec.toNatInt guard.base / zkvm_page ≤b
            ((Sail.BitVec.toNatInt guard.base + Sail.BitVec.toNatInt guard.size - 1) / zkvm_page)))) =
          true := by
        simp only [zkvm_page, Sail.BitVec.toNatInt, Bool.and_eq_true, decide_eq_true_eq]
        change q.first ≤ (((guard.base.toNat : Int) + guard.size.toNat - 1) / 4096) ∧
          ((guard.base.toNat : Int) / 4096 ≤ q.last ∧
            (guard.base.toNat : Int) / 4096 ≤ ((guard.base.toNat : Int) + guard.size.toNat - 1) / 4096)
        constructor
        · omega
        · constructor <;> omega
      exact Bool.noConfusion (intersects.symm.trans checked.1)
    · exact ih checked.2 mem

/-- The native loader's successful guard checks exclude every guard byte from
the installed PMA regions, and the same map preserves W^X and its bounds.
The page spans are those admitted by the address-space layer. -/
theorem installed_checked_layout (s : MState) (p : MemoryProfile) (ps : List zkvm_pages)
    (bounded : ∀ q ∈ ps, 0 ≤ q.first ∧ q.first ≤ q.last ∧ (q.last + 1) * 4096 ≤ 2 ^ 64)
    (nullCheck : zkvm_maps_into ps zkvm_null_page = false)
    (stackCheck : zkvm_maps_into ps (zkvm_stack_guard p) = false)
    (stored : s.regs.get? Register.pma_regions =
      some (zkvm_pma_regions (zkvm_regions_of (zkvm_sort_pages ps)))) :
    GuardsUnmapped p s ∧ WXRespected s ∧
      (∀ r ∈ pmaRegions s, 0 < r.size.toNat ∧ r.base.toNat + r.size.toNat ≤ 2 ^ 64) := by
  have ⟨regionBounds, exactCoverage⟩ := coalesced_pages_exact (zkvm_sort_pages ps) (by
    intro q found
    have member := (sort_pages_membership q ps).mp found
    have ⟨nonnegative, ordered, bound⟩ := bounded q member
    have noNull := guard_check_excludes_byte ps _ nullCheck q member 0 (by unfold InRange; decide)
    unfold pageContains at noNull
    refine ⟨?_, ordered, bound⟩
    omega)
  have origins : ∀ r ∈ pmaRegions s,
      ∃ source ∈ zkvm_regions_of (zkvm_sort_pages ps), zkvm_pma_region source = r := by
    intro r found
    simpa only [pmaRegions, regOr, stored, pma_regions_eq_map, List.mem_map] using found
  refine ⟨?_, installed_wx s _ stored, ?_⟩
  · intro r found byte inGuard covered
    obtain ⟨source, member, rfl⟩ := origins r found
    have contains : regionContains source byte := by
      cases source with | mk _ _ perm =>
        cases perm <;> simp only [regionContains] <;> exact_mod_cast covered
    obtain ⟨page, pageMember, bytes, _⟩ :=
      (exactCoverage byte source.perm).mp ⟨source, member, contains, rfl⟩
    have hMem := (sort_pages_membership page ps).mp pageMember
    rcases inGuard with null | stack
    · exact guard_check_excludes_byte ps _ nullCheck page hMem byte null bytes
    · exact guard_check_excludes_byte ps _ stackCheck page hMem byte stack bytes
  · intro r found
    obtain ⟨source, member, rfl⟩ := origins r found
    have bounds := (regionBounds source member).2
    cases source with | mk _ _ perm => cases perm <;> exact bounds

private def coversPage (ps : List zkvm_pages) (page : Int) (perm : zkvm_perm) : Prop :=
  ∃ q ∈ ps, q.first ≤ page ∧ page ≤ q.last ∧ q.perm = perm

private theorem covers_page_cons (q : zkvm_pages) (qs : List zkvm_pages)
    (page : Int) (perm : zkvm_perm) :
    coversPage (q :: qs) page perm ↔
      (q.first ≤ page ∧ page ≤ q.last ∧ q.perm = perm) ∨ coversPage qs page perm := by
  simp only [coversPage, List.mem_cons]
  grind

/-- Carving a page interval removes exactly its pages, preserving the
permissions on both surviving sides of any trimmed run. -/
theorem unpaint_pages_exact (ps : List zkvm_pages) (first last page : Int)
    (perm : zkvm_perm) (ordered : first ≤ last) :
    (∃ q ∈ zkvm_unpaint ps first last, q.first ≤ page ∧ page ≤ q.last ∧ q.perm = perm) ↔
      (∃ q ∈ ps, q.first ≤ page ∧ page ≤ q.last ∧ q.perm = perm) ∧ (page < first ∨ last < page) := by
  change coversPage (zkvm_unpaint ps first last) page perm ↔
    coversPage ps page perm ∧ (page < first ∨ last < page)
  induction ps with
  | nil => simp [zkvm_unpaint, coversPage]
  | cons p rest ih =>
    by_cases keepLeft : p.first ≤ first - 1 <;> by_cases keepRight : last + 1 ≤ p.last <;>
      simp only [zkvm_unpaint, decide_eq_true_eq, keepLeft, keepRight, if_pos, covers_page_cons, ih] <;>
      (try split) <;> (try split) <;> (try dsimp only) <;>
      (try simp only [covers_page_cons, ih]) <;> grind

private theorem run_except_bind {ε α β : Type} (action : ExceptM ε α) (next : α → ExceptM ε β) :
    ExceptT.run (action >>= next) =
      match ExceptT.run action with
      | .ok value => ExceptT.run (next value)
      | .error message => .error message := rfl

private def descending (top : Int) : IntRange := { start := top, stop := 0, step := -1 }

private theorem descending_loop_ok {ε α : Type} (top : Int) (step : Int → α → α)
    (acc : α) (i : Int) (aligned : (i - (descending top).start) % (descending top).step = 0) :
    ∃ value, ExceptT.run (IntRange.forIn'.loop (m := ExceptM ε) (descending top)
      (fun j _ a => pure (.yield (step j a))) acc i aligned) = .ok value := by
  rw [IntRange.forIn'.loop]
  split
  · simp only [pure_bind]
    exact descending_loop_ok top step (step i acc) (i - 1) (by simp [descending])
  · exact ⟨acc, rfl⟩
termination_by (i + 1).toNat
decreasing_by simp_all [descending, Membership.mem]; omega

private theorem parsed_header_loop_ok {len : Nat} (file : Vector (BitVec 8) len) :
    ∃ headers, ExceptT.run (m := Id)
      (forIn (descending (zkvm_rd file 56 2 - 1)) ([] : List zkvm_phdr)
        (fun i hs => pure (.yield (zkvm_parse_phdr file (zkvm_rd file 32 8 + i * 56) :: hs)))
        : ExceptM (Sail.Result Image String) (List zkvm_phdr)) = .ok headers := by
  let step := fun i hs => zkvm_parse_phdr file (zkvm_rd file 32 8 + i * 56) :: hs
  change ∃ headers, ExceptT.run
    (IntRange.forIn' (m := ExceptM (Sail.Result Image String))
      (descending (zkvm_rd file 56 2 - 1)) [] (fun i _ hs => pure (.yield (step i hs)))) =
    Except.ok headers
  unfold IntRange.forIn'
  exact descending_loop_ok _ step [] _ _

/-- The real ELF validator cannot produce a memory map without passing the
two page-intersection checks on its pre-coalesced layout. -/
theorem validated_has_checked_layout {len : Nat} (p : MemoryProfile)
    (file : Vector (BitVec 8) len) (img : Image) (valid : zkvm_validate p file = .Ok img) :
    ∃ ps, img.regions = zkvm_regions_of (zkvm_sort_pages ps) ∧
      zkvm_maps_into ps zkvm_null_page = false ∧ zkvm_maps_into ps (zkvm_stack_guard p) = false := by
  obtain ⟨headers, parsed⟩ := parsed_header_loop_ok file
  unfold descending at parsed
  unfold zkvm_validate at valid
  by_cases magic : ((Vector.length file <b (64 : Nat)) || zkvm_rd file 0 4 != 1179403647) = true
  · rw [if_pos magic] at valid
    contradiction
  rw [if_neg magic] at valid
  by_cases badClass : (zkvm_rd file 4 1 != 2) = true
  · rw [if_pos badClass] at valid
    contradiction
  rw [if_neg badClass] at valid
  by_cases endian : (zkvm_rd file 5 1 != 1) = true
  · rw [if_pos endian] at valid
    contradiction
  rw [if_neg endian] at valid
  by_cases machine : (zkvm_rd file 18 2 != 243) = true
  · rw [if_pos machine] at valid
    contradiction
  rw [if_neg machine] at valid
  by_cases kind : (zkvm_rd file 16 2 != 2) = true
  · rw [if_pos kind] at valid
    contradiction
  rw [if_neg kind] at valid
  by_cases table : ((zkvm_rd file 54 2 != 56) ||
      (zkvm_rd file 32 8 + zkvm_rd file 56 2 * 56 >b (Vector.length file : Int))) = true
  · rw [if_pos table] at valid
    contradiction
  rw [if_neg table] at valid
  simp only [ExceptM.run, pure_bind, bind_pure, run_except_bind, parsed] at valid
  generalize hs : zkvm_loads headers = loads at valid
  cases segmentCheck : zkvm_check_segments p (Vector.length file) loads <;>
    rw [segmentCheck] at valid <;> try contradiction
  dsimp only at valid
  cases overlap : zkvm_first_overlap (zkvm_sorted_nonempty loads) <;>
    rw [overlap] at valid <;> try contradiction
  dsimp only at valid
  by_cases unaligned : ((zkvm_rd file 24 8).emod 4 != 0) = true
  · rw [if_pos unaligned] at valid
    contradiction
  rw [if_neg unaligned] at valid
  by_cases badEntry : LeanRV64DExecutable.Functions.not
      (zkvm_entry_in_exec (zkvm_rd file 24 8) loads) = true
  · rw [if_pos badEntry] at valid
    contradiction
  rw [if_neg badEntry] at valid
  cases fixed : p.boot_addr
  all_goals rw [fixed] at valid
  rotate_left
  rename_i address
  dsimp only at valid
  by_cases different : (zkvm_rd file 24 8 != Sail.BitVec.toNatInt address) = true
  · rw [if_pos different] at valid
    contradiction
  rw [if_neg different] at valid
  simp only [pure_bind] at valid
  all_goals
    try dsimp only at valid
    generalize paint : zkvm_paint_segments
      (zkvm_paint
        (zkvm_paint_all (zkvm_paint [] (Sail.BitVec.toNatInt p.input.base)
          (Sail.BitVec.toNatInt p.input.size) .ZKVM_PERM_R .ZKVM_PAINT_INPUT) p.memory)
        (Sail.BitVec.toNatInt p.stack.base) (Sail.BitVec.toNatInt p.stack.size)
        .ZKVM_PERM_RW .ZKVM_PAINT_STACK) loads = layout at valid
    cases layout with
    | Err msg => contradiction
    | Ok pages =>
      simp only [pure_bind] at valid
      by_cases null : zkvm_maps_into pages zkvm_null_page = true
      · rw [if_pos null] at valid
        contradiction
      rw [if_neg null] at valid
      by_cases stack : zkvm_maps_into pages (zkvm_stack_guard p) = true
      · rw [if_pos stack] at valid
        contradiction
      rw [if_neg stack] at valid
      cases valid
      exact ⟨pages, rfl, by simpa using null, by simpa using stack⟩

end ZkvmRef
