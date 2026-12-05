import ZkvmRef.LoaderSpec
import ZkvmRef.Proofs.Target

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
    (pcAligned : Sail.BitVec.extractLsb pc 1 0 = 0#2)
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
  have wrapped : (zkvm_instruction_step ()).run s = .ok () final :=
    instruction_wrapper_halts_on_trap_vector s trapped previous recognized false
      recognition stored delivered trapPc preHalt
  have aligned : (Sail.BitVec.extractLsb pc 1 0 != 0#2) = false := by simp [pcAligned]
  have stepped : step s = .ok final := by
    unfold step runM zkvm_step
    simp only [EStateM.run_bind, read_register s _ running,
      show (pure () : SailM Unit).run s = .ok () s from rfl,
      read_register s _ pcStored, aligned, Bool.false_eq_true, if_false, noHost, wrapped]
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

/- Ordinary scalar accesses in the native machine-mode, bare address space. -/

private abbrev scalarAccess (write : Bool) : MemoryAccessType mem_payload :=
  if write then .Store .Data else .Load .Data

private abbrev scalarAccessFault (write : Bool) : ExceptionType :=
  if write then .E_SAMO_Access_Fault () else .E_Load_Access_Fault ()

private theorem scalar_privilege_value (s : MState) (write : Bool) (status : BitVec 64)
    (mprv : _get_Mstatus_MPRV status = 0#1) :
    (effectivePrivilege (scalarAccess write) status .Machine).run s = .ok .Machine s := by
  cases write <;> simp [scalarAccess, effectivePrivilege, mprv] <;> rfl

private theorem scalar_bare (s : MState) :
    (translationMode .Machine).run s = .ok .Bare s := rfl

private theorem scalar_translation (s : MState) (write : Bool) (address : BitVec 64)
    (status : BitVec 64)
    (machine : s.regs.get? Register.cur_privilege = some .Machine)
    (stored : s.regs.get? Register.mstatus = some status)
    (mprv : _get_Mstatus_MPRV status = 0#1) :
    (translateAddr (.Virtaddr address) (scalarAccess write)).run s =
      .ok (.Ok (.Physaddr address, .PBMT_PMA, ())) s := by
  have shadow : (is_shadow_stack_access (scalarAccess write)).run s = .ok false s := by
    cases write <;> rfl
  simp only [translateAddr, SailME.run, PreSail.PreSailME.run, ExceptT.run_bind,
    EStateM.run_bind, lift_sail, read_register s _ stored, read_register s _ machine,
    scalar_privilege_value s write status mprv, scalar_bare, shadow, Bool.false_eq_true, if_false]
  rfl

private theorem scalar_alignment (s : MState) (write : Bool) :
    (plat_misaligned_exception (scalarAccess write) false).run s = .ok none s := by
  cases write <;> rfl

private theorem scalar_plain_read (s : MState) (status : BitVec 64)
    (address : physaddr) (width : Nat)
    (machine : s.regs.get? Register.cur_privilege = some .Machine)
    (stored : s.regs.get? Register.mstatus = some status)
    (mprv : _get_Mstatus_MPRV status = 0#1) :
    (mem_read (.Load .Data) .PBMT_PMA address width false false false).run s =
      match (checked_mem_read (.Load .Data) .PBMT_PMA .Machine address width
          false false false false).run s with
      | .ok (.Ok (v, _)) t => .ok (.Ok v) t
      | .ok (.Err e) t => .ok (.Err e) t
      | .error e t => .error e t := by
  have priv : (effectivePrivilege (.Load .Data) status .Machine).run s = .ok .Machine s :=
    scalar_privilege_value s false status mprv
  simp only [mem_read, mem_read_priv, mem_read_priv_meta, EStateM.run_bind, read_register s _ stored,
    read_register s _ machine, priv, Bool.false_or, Bool.false_and, Bool.false_eq_true, if_false]
  cases (checked_mem_read (.Load .Data) .PBMT_PMA .Machine address width false false false false).run s with
  | error => rfl
  | ok r t =>
    cases r with
    | Ok value => cases value; rfl
    | Err => rfl

private theorem scalar_plain_write_ea (s : MState) (status : BitVec 64)
    (address : physaddr) (width : Nat)
    (machine : s.regs.get? Register.cur_privilege = some .Machine)
    (stored : s.regs.get? Register.mstatus = some status)
    (mprv : _get_Mstatus_MPRV status = 0#1) :
    (mem_write_ea address width (.Store .Data) .PBMT_PMA false false false).run s =
      match (phys_access_check (.Store .Data) .PBMT_PMA .Machine address width false).run s with
      | .ok (some e) t => .ok (.Err e) t
      | .ok none t => .ok (.Ok ()) t
      | .error e t => .error e t := by
  have priv : (effectivePrivilege (.Store .Data) status .Machine).run s = .ok .Machine s :=
    scalar_privilege_value s true status mprv
  simp only [mem_write_ea, EStateM.run_bind, read_register s _ stored, read_register s _ machine, priv]
  cases (phys_access_check (.Store .Data) .PBMT_PMA .Machine address width false).run s with
  | error => rfl
  | ok r t => cases r <;> rfl

private theorem scalar_plain_write (s : MState) (status : BitVec 64)
    (address : physaddr) (width : Nat) (value : BitVec (8 * width))
    (machine : s.regs.get? Register.cur_privilege = some .Machine)
    (stored : s.regs.get? Register.mstatus = some status)
    (mprv : _get_Mstatus_MPRV status = 0#1) :
    (mem_write_value address width value (.Store .Data) .PBMT_PMA false false false).run s =
      (checked_mem_write address width value (.Store .Data) .PBMT_PMA .Machine () false false false).run s := by
  have priv : (effectivePrivilege (.Store .Data) status .Machine).run s = .ok .Machine s :=
    scalar_privilege_value s true status mprv
  simp only [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, EStateM.run_bind,
    read_register s _ stored, read_register s _ machine, priv, default_meta,
    Bool.false_or, Bool.false_and, Bool.false_eq_true, if_false]
  cases (checked_mem_write address width value (.Store .Data) .PBMT_PMA .Machine () false false false).run s <;> rfl

private theorem scalar_non_mmio (s : MState) (address : BitVec 64) (width : Nat)
    (htif : s.regs.get? Register.htif_tohost_base = some none) :
    (within_mmio_readable (.Physaddr address) width).run s = .ok false s ∧
      (within_mmio_writable (.Physaddr address) width).run s = .ok false s := by
  have none : (within_htif_writable (.Physaddr address) width).run s = .ok false s := by
    simp only [within_htif_writable, EStateM.run_bind, read_register s _ htif]
    rfl
  have clint : (within_clint (.Physaddr address) width).run s = .ok false s := rfl
  have sig : (within_sig (.Physaddr address) width).run s = .ok false s := rfl
  constructor <;> simp only [within_mmio_readable, within_mmio_writable, within_htif_readable,
    get_config_rvfi, Bool.false_eq_true, if_false, EStateM.run_bind, none, clint, sig] <;> rfl

private theorem scalar_pma_permitted (s : MState) (write : Bool) (address : physaddr)
    (width : Nat) (regions : List PMA_Region) (r : PMA_Region)
    (stored : s.regs.get? Register.pma_regions = some regions)
    (found : matching_pma_region regions address width = some r)
    (permission : (if write then r.attributes.writable else r.attributes.readable) = true)
    (aligned : is_aligned_paddr address width = true) :
    (phys_access_check (scalarAccess write) .PBMT_PMA .Machine address width false).run s =
      .ok none s := by
  rw [phys_access_check, EStateM.run_bind, show
    (pmpCheck address width (scalarAccess write) .Machine).run s = .ok none s from rfl]
  change (pmaCheck address width (scalarAccess write) .PBMT_PMA false).run s = _
  cases r
  cases write <;> simp only [Bool.false_eq_true, if_false, if_true] at permission
  all_goals
    simp [scalarAccess, pmaCheck, SailME.run, PreSail.PreSailME.run, ExceptT.run_bind,
      EStateM.run_bind, lift_sail, read_register s _ stored, found, override_PMA, PreSail.assert,
      permission, aligned, LeanRV64DExecutable.Functions.not]

/-- Every split subaccess must fit a single mapping, but different subaccesses
may use different adjacent mappings. Any covering PMA grants access. -/
def ScalarChunkPermitted (regions : List PMA_Region) (write : Bool)
    (address : BitVec 64) (width : Nat) : Prop :=
  let covers := fun r : PMA_Region => r.base.toNat ≤ address.toNat ∧
    address.toNat + width ≤ r.base.toNat + r.size.toNat
  (∃ r ∈ regions, covers r) ∧
  (∀ r ∈ regions, covers r → (if write then r.attributes.writable else r.attributes.readable) = true)

private theorem matching_scalar_chunk (regions : List PMA_Region) (write : Bool)
    (address : BitVec 64) (width : Nat)
    (positive : 0 < width) (narrow : width < 2 ^ 64) (bounded : address.toNat + width ≤ 2 ^ 64)
    (wellFormed : ∀ r ∈ regions, 0 < r.base.toNat ∧ r.base.toNat + r.size.toNat ≤ 2 ^ 64)
    (allowed : ScalarChunkPermitted regions write address width) :
    ∃ r, matching_pma_region regions (.Physaddr address) width = some r ∧
      (if write then r.attributes.writable else r.attributes.readable) = true := by
  have castWidth := pma_width_exact width narrow
  have castAddr : (zero_extend (m := 64) address).toNat = address.toNat := by
    simp [zero_extend, Sail.BitVec.zeroExtend, BitVec.zeroExtend]
  change ∃ r, matching_pma_region_bits_range regions (zero_extend (m := 64) address)
    (to_bits width) = some r ∧
    (if write then r.attributes.writable else r.attributes.readable) = true
  induction regions with
  | nil => simp [ScalarChunkPermitted] at allowed
  | cons r rs ih =>
    have ⟨base, ending⟩ := wellFormed r List.mem_cons_self
    have fit := pma_range_subset_iff (zero_extend (m := 64) address) (to_bits width) r.base r.size
      (by rwa [castWidth]) (by rwa [castAddr, castWidth]) base ending
    rw [castAddr, castWidth] at fit
    unfold ScalarChunkPermitted at allowed
    simp only [matching_pma_region_bits_range]
    split
    · rename_i yes
      exact ⟨r, rfl, allowed.2 r List.mem_cons_self (fit.mp yes)⟩
    · rename_i no
      apply ih (fun q mem => wellFormed q (List.mem_cons_of_mem _ mem))
      refine ⟨?_, fun q mem => allowed.2 q (List.mem_cons_of_mem _ mem)⟩
      obtain ⟨q, member, cover⟩ := allowed.1
      rcases List.mem_cons.mp member with rfl | rem
      · exact False.elim (no (fit.mpr cover))
      · exact ⟨q, rem, cover⟩

private theorem scalar_run_pure {α : Type} (a : α) (s : MState) :
    (pure a : SailM α).run s = .ok a s := rfl

private theorem scalar_run_except_pure {ε α : Type} (a : α) (s : MState) :
    (pure a : ExceptT ε SailM α).run.run s = .ok (.ok a) s := rfl


private theorem initialized_read_bytes (s : MState) (a width : Nat)
    (initialized : ∀ i < width, ∃ b, s.mem.get? (a + i) = some b) :
    ∃ data, (PreSail.readBytes width a : SailM _).run s = .ok (data, none) s := by
  have first {a : Nat} {b : BitVec 8} (stored : s.mem.get? a = some b) :
      (PreSail.readByte a : SailM _).run s = .ok b s := by
    simp only [PreSail.readByte, EStateM.run_bind, show (get : SailM MState).run s = .ok s s from rfl,
      stored]
    rfl
  induction width generalizing a with
  | zero => exact ⟨_, rfl⟩
  | succ n ih =>
    obtain ⟨b, found⟩ := initialized 0 (Nat.zero_lt_succ n)
    rw [Nat.add_zero] at found
    cases n with
    | zero =>
      refine ⟨b, ?_⟩
      simp only [PreSail.readBytes, EStateM.run_bind, first found]
      rfl
    | succ n =>
      obtain ⟨data, read⟩ := ih (a + 1) (fun i within => by
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using initialized (i + 1) (by omega))
      refine ⟨data.append b, ?_⟩
      rw [PreSail.readBytes]
      all_goals try omega
      simp only [EStateM.run_bind, first found, read]
      rfl

private theorem scalar_plain_ram_read (s : MState) (address : BitVec 64) (width : Nat)
    (initialized : ∀ i < width, ∃ b, s.mem.get? (address.toNat + i) = some b) :
    ∃ data, (read_ram .Read_plain (.Physaddr address) width false).run s = .ok (data, ()) s := by
  obtain ⟨data, read⟩ := initialized_read_bytes s address.toNat width initialized
  refine ⟨data, ?_⟩
  simp only [read_ram, PreSail.ConcurrencyInterfaceV1.sail_mem_read, EStateM.run_bind, scalar_run_pure]
  erw [read]
  rfl

private theorem scalar_write_bytes (s : MState) (xs : List (Nat × BitVec 8)) :
    (List.forM xs (fun (a, v) => (PreSail.writeByte a v : SailM PUnit))).run s =
      .ok PUnit.unit {s with mem := xs.foldl (fun mem (a, v) => mem.insert a v) s.mem} := by
  induction xs generalizing s with
  | nil => cases s; rfl
  | cons item rest ih =>
    rcases item with ⟨a, v⟩
    rw [List.forM, EStateM.run_bind]
    exact ih {s with mem := s.mem.insert a v}

private abbrev scalarStoreMem (s : MState) (address : BitVec 64) {width : Nat}
    (data : BitVec (8 * width)) :=
  (List.ofFn (fun (i : Fin width) => (address.toNat + i.val, data.extractLsb' (8 * i.val) 8))).foldl
    (fun mem (a, v) => (mem : Std.ExtHashMap Nat (BitVec 8)).insert a v) s.mem

private theorem scalar_plain_ram_write (s : MState) (address : BitVec 64) (width : Nat)
    (value : BitVec (8 * width)) :
    (write_ram .Write_plain (.Physaddr address) width value ()).run s =
      .ok true {s with mem := scalarStoreMem s address value} := by
  unfold write_ram
  have written : (PreSail.writeBytes address.toNat value : SailM Bool).run s =
      .ok true {s with mem := scalarStoreMem s address value} := by
    unfold PreSail.writeBytes
    rw [EStateM.run_bind, scalar_write_bytes]
    rfl
  simp only [PreSail.ConcurrencyInterfaceV1.sail_mem_write, EStateM.run_bind, scalar_run_pure]
  erw [written]
  rfl


/-- Register premises for an ordinary reference access. The pinned target
does not have PMP, CLINT or signature MMIO; HTIF is disabled in this state. -/
structure ScalarRamControls (s : MState) (regions : List PMA_Region) : Prop where
  machine : s.regs.get? Register.cur_privilege = some .Machine
  status : ∃ status, s.regs.get? Register.mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1
  htif : s.regs.get? Register.htif_tohost_base = some none
  pma : s.regs.get? Register.pma_regions = some regions
  bounds : ∀ r ∈ regions, 0 < r.base.toNat ∧ 0 < r.size.toNat ∧
    r.base.toNat + r.size.toNat ≤ 2 ^ 64

private theorem scalar_ram_read (s : MState) (regions : List PMA_Region)
    (address : BitVec 64) (width : Nat) (ctl : ScalarRamControls s regions)
    (positive : 0 < width) (narrow : width < 2 ^ 64) (ending : address.toNat + width ≤ 2 ^ 64)
    (aligned : is_aligned_paddr (.Physaddr address) width = true)
    (permitted : ScalarChunkPermitted regions false address width)
    (initialized : ∀ i < width, ∃ b, s.mem.get? (address.toNat + i) = some b) :
    ∃ data, (mem_read (.Load .Data) .PBMT_PMA (.Physaddr address) width false false false).run s =
      .ok (.Ok data) s := by
  obtain ⟨status, stored, mprv⟩ := ctl.status
  obtain ⟨r, found, readable⟩ := matching_scalar_chunk regions false address width positive narrow
    ending (fun r mem => ⟨(ctl.bounds r mem).1, (ctl.bounds r mem).2.2⟩) permitted
  have perm : (phys_access_check (.Load .Data) .PBMT_PMA .Machine (.Physaddr address) width
      false).run s = .ok none s :=
    scalar_pma_permitted s false _ width regions r ctl.pma found readable aligned
  obtain ⟨value, read⟩ := scalar_plain_ram_read s address width initialized
  refine ⟨value, ?_⟩
  rw [scalar_plain_read s status _ width ctl.machine stored mprv]
  simp only [checked_mem_read, EStateM.run_bind, perm, (scalar_non_mmio s address width ctl.htif).1,
    Bool.false_eq_true, if_false, show (read_kind_of_flags false false false).run s =
      .ok .Read_plain s from rfl, read]
  rfl

private theorem scalar_ram_write (s : MState) (regions : List PMA_Region)
    (address : BitVec 64) (width : Nat) (value : BitVec (8 * width))
    (ctl : ScalarRamControls s regions)
    (positive : 0 < width) (narrow : width < 2 ^ 64) (ending : address.toNat + width ≤ 2 ^ 64)
    (aligned : is_aligned_paddr (.Physaddr address) width = true)
    (permitted : ScalarChunkPermitted regions true address width) :
    (mem_write_ea (.Physaddr address) width (.Store .Data) .PBMT_PMA false false false).run s =
        .ok (.Ok ()) s ∧
    (mem_write_value (.Physaddr address) width value (.Store .Data) .PBMT_PMA false false false).run s =
        .ok (.Ok true) {s with mem := scalarStoreMem s address value} := by
  obtain ⟨status, stored, mprv⟩ := ctl.status
  obtain ⟨r, found, writable⟩ := matching_scalar_chunk regions true address width positive narrow
    ending (fun r mem => ⟨(ctl.bounds r mem).1, (ctl.bounds r mem).2.2⟩) permitted
  have perm : (phys_access_check (.Store .Data) .PBMT_PMA .Machine (.Physaddr address) width
      false).run s = .ok none s :=
    scalar_pma_permitted s true _ width regions r ctl.pma found writable aligned
  constructor
  · rw [scalar_plain_write_ea s status _ width ctl.machine stored mprv, perm]
  · rw [scalar_plain_write s status _ width value ctl.machine stored mprv]
    simp only [checked_mem_write, EStateM.run_bind, perm, (scalar_non_mmio s address width ctl.htif).2,
      Bool.false_eq_true, if_false, show (write_kind_of_flags false false false).run s =
        .ok .Write_plain s from rfl, scalar_plain_ram_write]
    rfl

private def ScalarLoopResult {ε α : Type} (inv : Nat → α → MState → Prop)
    (stop n : Nat) (fault : ε) (r : EStateM.Result (Error exception) MState (Except ε α)) : Prop :=
  if stop = n then ∃ a s, r = .ok (.ok a) s ∧ inv stop a s
  else ∃ a s, r = .ok (.error fault) s ∧ inv stop a s

private theorem scalar_until {ε α : Type}
    (done : α → ExceptT ε SailM Bool) (body : α → ExceptT ε SailM α)
    (inv : Nat → α → MState → Prop) (n stop : Nat) (fault : ε)
    (progress : ∀ i < stop, ∀ a s, inv i a s →
      ∃ b t, (body a).run.run s = .ok (.ok b) t ∧ inv (i + 1) b t)
    (finished : ∀ i a s, inv i a s → (done a).run.run s = .ok (.ok (i == n)) s)
    (blocked : ∀ a s, stop < n → inv stop a s → (body a).run.run s = .ok (.error fault) s)
    (fuel i : Nat) (a : α) (s : MState) (remaining : i + fuel = n)
    (before : i ≤ stop) (within : stop ≤ n) (start : inv i a s) :
    ScalarLoopResult inv stop n fault ((untilFuelM fuel done a body).run.run s) := by
  induction fuel generalizing i a s with
  | zero =>
    have same : i = stop := by omega
    subst i
    have ending : stop = n := by omega
    exact if_pos ending |>.mpr ⟨a, s, rfl, start⟩
  | succ fuel ih =>
    by_cases atStop : i = stop
    · subst i
      have early : stop < n := by omega
      unfold ScalarLoopResult
      rw [if_neg (by omega)]
      refine ⟨a, s, ?_, start⟩
      rw [untilFuelM, untilFuelM.go]
      simp only [ExceptT.run_bind, EStateM.run_bind, blocked a s early start]
      rfl
    · obtain ⟨b, t, action, next⟩ := progress i (by omega) a s start
      have nextResult := ih (i + 1) b t (by omega) (by omega) next
      have stepRun :
          (untilFuelM (fuel + 1) done a body).run.run s = (untilFuelM fuel done b body).run.run t := by
        rw [show untilFuelM (fuel + 1) done a body =
          (do let x ← body a; if ← done x then pure x else untilFuelM fuel done x body) from rfl]
        simp only [ExceptT.run_bind, EStateM.run_bind, action, finished _ _ _ next]
        by_cases last : i + 1 = n
        · have empty : fuel = 0 := by omega
          subst fuel
          simp only [last, beq_self_eq_true, if_true]
          rfl
        · simp only [beq_eq_false_iff_ne.mpr last, Bool.false_eq_true, if_false]
      exact stepRun ▸ nextResult

private def scalarChunkAddress (base : BitVec 64) (chunk : Int) (i : Nat) : BitVec 64 :=
  Sail.BitVec.addInt base ((i : Int) * chunk)

/-- Input shape shared by ordinary scalar loads and stores. The split is
that of the generated Sail machine; `endBound` uses a mathematical end. -/
structure ScalarFootprint (s : MState) (base : BitVec 64)
    (width : Nat) (count chunk : Int) : Prop where
  positive : 0 < width
  scalar : width ≤ 8
  endBound : base.toNat + width ≤ 2 ^ 64
  split : (split_misaligned (.Virtaddr base) width).run s = .ok (count, chunk) s

private theorem scalar_chunk_extent (s : MState) (base : BitVec 64) (width : Nat)
    (count chunk : Int) (shape : ScalarFootprint s base width count chunk) (i : Nat)
    (within : i < count.toNat) :
    0 < chunk.toNat ∧ chunk.toNat < 2 ^ 64 ∧
      (scalarChunkAddress base chunk i).toNat + chunk.toNat ≤ 2 ^ 64 ∧
      (scalarChunkAddress base chunk i).toNat = base.toNat + i * chunk.toNat := by
  have ⟨positive, total⟩ := split_sizes s (.Virtaddr base) width count chunk shape.positive shape.split
  have chunkNat : (chunk.toNat : Int) = chunk := Int.toNat_of_nonneg (by omega)
  have countNat : (count.toNat : Int) = count := Int.toNat_of_nonneg (by omega)
  have exactWidth : count.toNat * chunk.toNat = width := by
    exact_mod_cast (show ((count.toNat * chunk.toNat : Nat) : Int) = (width : Int) by
      rw [Int.natCast_mul, chunkNat, countNat, total])
  have partialWidth := Nat.mul_le_mul_right chunk.toNat (show i + 1 ≤ count.toNat by omega)
  rw [Nat.add_mul, Nat.one_mul, exactWidth] at partialWidth
  have fits := shape.endBound
  have narrow := shape.scalar
  have offsetExact : (BitVec.ofInt 64 ((i : Int) * chunk)).toNat = i * chunk.toNat := by
    have castOffset : ((i * chunk.toNat : Nat) : Int) = (i : Int) * chunk := by
      rw [Int.natCast_mul, chunkNat]
    rw [← castOffset, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega)]
    rfl
  have start : (scalarChunkAddress base chunk i).toNat = base.toNat + i * chunk.toNat := by
    rw [scalarChunkAddress, Sail.BitVec.addInt, BitVec.toNat_add, offsetExact, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by rw [start]; omega, start⟩

/-- Each earlier translated subaccess fits permitted RAM. For a load, the
bytes read by that subaccess are initialized; stores need no prior values. -/
def ScalarPrefix (s : MState) (regions : List PMA_Region) (write : Bool)
    (base : BitVec 64) (chunk : Int) (stop : Nat) : Prop :=
  ∀ i < stop,
    let address := scalarChunkAddress base chunk i
    is_aligned_paddr (.Physaddr address) chunk.toNat = true ∧
    ScalarChunkPermitted regions write address chunk.toNat ∧
    (write = false → ∀ j < chunk.toNat, ∃ b, s.mem.get? (address.toNat + j) = some b)

private theorem scalar_guard_denied (s : MState) (p : MemoryProfile) (regions : List PMA_Region)
    (ctl : ScalarRamControls s regions) (unmapped : GuardsUnmapped p s)
    (write : Bool) (address : BitVec 64) (width byte : Nat)
    (narrow : width < 2 ^ 64) (bounded : address.toNat + width ≤ 2 ^ 64)
    (inside : InRange address.toNat width byte)
    (guard : InRange zkvm_null_page.base.toNat zkvm_null_page.size.toNat byte ∨
      InRange (zkvm_stack_guard p).base.toNat (zkvm_stack_guard p).size.toNat byte) :
    (phys_access_check (scalarAccess write) .PBMT_PMA .Machine (.Physaddr address)
      width false).run s = .ok (some (scalarAccessFault write)) s := by
  have regions_eq : pmaRegions s = regions := by simp [pmaRegions, regOr, ctl.pma]
  have missing : matching_pma_region regions (.Physaddr address) width = none := by
    have addr : (zero_extend (m := 64) address).toNat = address.toNat := by
      simp [zero_extend, Sail.BitVec.zeroExtend, BitVec.zeroExtend]
    have size := pma_width_exact width narrow
    unfold matching_pma_region
    apply no_pma_match_at_gap _ _ _ byte
    · erw [addr, size]; exact bounded
    · erw [addr, size]; exact inside
    · intro r found
      exact ⟨(ctl.bounds r found).1, (ctl.bounds r found).2.2,
        unmapped r (regions_eq ▸ found) byte guard⟩
  have pmp : (pmpCheck (.Physaddr address) width (scalarAccess write) .Machine).run s =
      .ok none s := rfl
  rw [phys_access_check, EStateM.run_bind, pmp]
  have kind : (accessFaultFromAccessType (scalarAccess write)).run s =
      .ok (scalarAccessFault write) s := by cases write <;> rfl
  apply pma_missing_region_faults
  · simpa only [regions_eq] using ctl.pma
  · simpa only [regions_eq] using missing
  · exact kind

private def scalarAdvance (count : Int) (finished : Bool) (i : Nat) : Bool × Nat :=
  if i == (count - 1).toNat then (true, i) else (finished, ((i : Int) + 1).toNat)

private def ScalarCursor (count : Int) (i : Nat) (finished : Bool) (offset : Nat) : Prop :=
  finished = (i == count.toNat) ∧ offset = min i (count.toNat - 1)

private theorem scalar_cursor_next (count : Int) (i : Nat) (finished : Bool)
    (within : i < count.toNat) (start : ScalarCursor count i finished i) :
    let next := scalarAdvance count finished i
    ScalarCursor count (i + 1) next.1 next.2 := by
  have castCount : (count.toNat : Int) = count := Int.toNat_of_nonneg (by omega)
  have notDone : (i == count.toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
  have off : finished = false := start.1.trans notDone
  by_cases last : i + 1 = count.toNat
  · have yes : (i == (count - 1).toNat) = true := beq_iff_eq.mpr (by omega)
    simp only [scalarAdvance, yes, if_true, ScalarCursor, last, beq_self_eq_true, true_and]
    omega
  · have no : (i == (count - 1).toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [scalarAdvance, no, Bool.false_eq_true, if_false, ScalarCursor, off,
      beq_eq_false_iff_ne.mpr last, true_and]
    omega

private abbrev ScalarLoadAcc (count chunk : Int) := BitVec (8 * count * chunk).toNat × Bool × Nat
private abbrev ScalarStoreAcc := Bool × Nat × Bool

private def scalarLoadBody (base : BitVec 64) (width : Nat) (count chunk : Int)
    (arg : ScalarLoadAcc count chunk) :
    SailME (Result (BitVec (8 * width)) ExecutionResult) (ScalarLoadAcc count chunk) := do
  let data := arg.1
  let finished := arg.2.1
  let i := arg.2.2
  assert true "loop dummy assert"
  let a := scalarChunkAddress base chunk i
  let data ← ((do
    match (← translateAddr (.Virtaddr a) (.Load .Data)) with
    | .Err (e, _) => SailME.throw (← do pure (.Err (← memory_exception (.Virtaddr a) e)))
    | .Ok (paddr, pbmt, _) =>
      match (← mem_read (.Load .Data) pbmt paddr chunk.toNat false false false) with
      | .Err e => SailME.throw (← do pure (.Err (← memory_exception (.Virtaddr a) e)))
      | .Ok v => do
        pure ()
        pure (Sail.BitVec.updateSubrange (data.setWidth (8 * count.toNat * chunk.toNat))
          (((8 * ((i : Int) + 1)) * chunk) - 1).toNat ((8 * (i : Int)) * chunk).toNat v)) :
    SailME (Result (BitVec (8 * width)) ExecutionResult) (BitVec (8 * count.toNat * chunk.toNat)))
  let next := scalarAdvance count finished i
  pure (data.setWidth (8 * count * chunk).toNat, next.1, next.2)

private def scalarStoreBody (base : BitVec 64) (width : Nat) (count chunk : Int)
    (value : BitVec (8 * width)) (arg : ScalarStoreAcc) :
    SailME (Result Bool ExecutionResult) ScalarStoreAcc := do
  let finished := arg.1
  let i := arg.2.1
  let ok := arg.2.2
  assert true "loop dummy assert"
  let a := scalarChunkAddress base chunk i
  let ok ← ((do
    match (← translateAddr (.Virtaddr a) (.Store .Data)) with
    | .Err (e, _) => SailME.throw (← do pure (.Err (← memory_exception (.Virtaddr a) e)))
    | .Ok (paddr, pbmt, _) => do
      assert (false == is_store_conditional (.Store mem_payload.Data)) "sys/vmem_utils.sail:140.50-140.51"
      match (← mem_write_ea paddr chunk.toNat (.Store .Data) pbmt false false false) with
      | .Err e => SailME.throw (← do pure (.Err (← memory_exception (.Virtaddr a) e)))
      | .Ok () =>
        let piece := Sail.BitVec.extractLsb value
          (((8 * ((i : Int) + 1)) * chunk) - 1).toNat ((8 * (i : Int)) * chunk).toNat
        match (← mem_write_value paddr chunk.toNat piece (.Store .Data) pbmt false false false) with
        | .Err e => SailME.throw (← do pure (.Err (← memory_exception (.Virtaddr a) e)))
        | .Ok b => pure (ok && b)) : SailME (Result Bool ExecutionResult) Bool)
  let next := scalarAdvance count finished i
  pure (next.1, next.2, ok)

private theorem scalar_read_loop (s : MState) (base : BitVec 64) (width : Nat) (count chunk : Int)
    (part : (split_misaligned (.Virtaddr base) width).run s = .ok (count, chunk) s) :
    (vmem_read_addr (.Virtaddr base) width (.Load .Data) false false false).run s =
      (SailME.run (do
        let (data, _, _) ← do
          let vars ← untilFuelM count.toNat (fun a => pure a.2.1)
            (zeros, false, 0) (scalarLoadBody base width count chunk)
          pure (vars.1.setWidth (8 * count.toNat * chunk.toNat), vars.2.1, vars.2.2)
        pure (.Ok (data.setWidth (8 * width))))).run s := by
  have alignment : (plat_misaligned_exception (.Load .Data) false).run s = .ok none s :=
    scalar_alignment s false
  cases aligned : is_aligned_vaddr (.Virtaddr base) width <;>
    simp only [vmem_read_addr, SailME.run, PreSail.PreSailME.run, ExceptT.run_bind,
      EStateM.run_bind, lift_sail, scalar_run_except_pure, aligned, LeanRV64DExecutable.Functions.not,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true, alignment, part,
      misaligned_order, sys_misaligned_order_decreasing]
  all_goals
    let loop : ExceptT (Error exception ⊕ Result (BitVec (8 * width)) ExecutionResult) SailM _ :=
      untilFuelM count.toNat (fun a => pure a.2.1) (zeros, false, 0) (scalarLoadBody base width count chunk)
    cases h : loop.run.run s <;>
      unfold loop scalarLoadBody scalarChunkAddress scalarAdvance at h <;>
      simp only [bits_of_virtaddr, Int.toNat_zero] at * <;>
      erw [h] <;> try rfl
  all_goals rename_i r t; cases r <;> rfl

private theorem scalar_write_loop (s : MState) (base : BitVec 64) (width : Nat) (count chunk : Int)
    (value : BitVec (8 * width))
    (part : (split_misaligned (.Virtaddr base) width).run s = .ok (count, chunk) s) :
    (vmem_write_addr (.Virtaddr base) width value (.Store .Data) false false false).run s =
      (SailME.run (do
        let (_, _, ok) ← do
          let vars ← untilFuelM count.toNat (fun a => pure a.1)
            (false, 0, true) (scalarStoreBody base width count chunk value)
          pure vars
        pure (.Ok ok))).run s := by
  have alignment : (plat_misaligned_exception (.Store .Data) false).run s = .ok none s :=
    scalar_alignment s true
  cases aligned : is_aligned_vaddr (.Virtaddr base) width <;>
    simp only [vmem_write_addr, SailME.run, PreSail.PreSailME.run, ExceptT.run_bind,
      EStateM.run_bind, lift_sail, scalar_run_except_pure, aligned, LeanRV64DExecutable.Functions.not,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true, alignment, part,
      misaligned_order, sys_misaligned_order_decreasing]
  all_goals
    let loop : ExceptT (Error exception ⊕ Result Bool ExecutionResult) SailM _ :=
      untilFuelM count.toNat (fun a => pure a.1) (false, 0, true) (scalarStoreBody base width count chunk value)
    cases h : loop.run.run s <;>
      unfold loop scalarStoreBody scalarChunkAddress scalarAdvance at h <;>
      simp only [bits_of_virtaddr, Int.toNat_zero] at * <;>
      erw [h] <;> try rfl
  all_goals rename_i r t; cases r <;> rfl

private def scalarMemoryTrap (base : BitVec 64) (chunk : Int) (stop : Nat)
    (write : Bool) (pc : BitVec 64) : ExecutionResult :=
  .Trap (.Machine, make_sync_exception (scalarAccessFault write) (scalarChunkAddress base chunk stop), pc)

/-- Byte-level facts for the faulting chunk, not assumptions about a Sail
execution result. Earlier chunks must satisfy `ScalarPrefix` independently. -/
def ScalarGuardChunk (s : MState) (p : MemoryProfile) (base : BitVec 64)
    (chunk : Int) (stop : Nat) : Prop :=
  GuardsUnmapped p s ∧ ∃ byte,
    InRange (scalarChunkAddress base chunk stop).toNat chunk.toNat byte ∧
      (InRange zkvm_null_page.base.toNat zkvm_null_page.size.toNat byte ∨
        InRange (zkvm_stack_guard p).base.toNat (zkvm_stack_guard p).size.toNat byte)

/-- Any guard byte in the original nonwrapping scalar footprint is covered
by an actual translated chunk, not merely by an abstract memory interval. -/
theorem scalar_guard_cut_exists (s : MState) (p : MemoryProfile) (base : BitVec 64)
    (width : Nat) (count chunk : Int) (byte : Nat)
    (shape : ScalarFootprint s base width count chunk) (unmapped : GuardsUnmapped p s)
    (inside : InRange base.toNat width byte)
    (guard : InRange zkvm_null_page.base.toNat zkvm_null_page.size.toNat byte ∨
      InRange (zkvm_stack_guard p).base.toNat (zkvm_stack_guard p).size.toNat byte) :
    ∃ i < count.toNat, ScalarGuardChunk s p base chunk i := by
  obtain ⟨i, cut, _, covered⟩ :=
    scalar_split_covers_byte s (.Virtaddr base) width byte count chunk shape.split inside
  obtain ⟨_, _, _, translated⟩ := scalar_chunk_extent s base width count chunk shape i cut
  exact ⟨i, cut, unmapped, byte, by rw [translated]; exact covered, guard⟩

private theorem scalar_guard_trap_at (s : MState) (regions : List PMA_Region)
    (p : MemoryProfile) (base pc : BitVec 64) (chunk : Int) (stop : Nat) (write : Bool)
    (ctl : ScalarRamControls s regions) (gap : ScalarGuardChunk s p base chunk stop)
    (narrow : chunk.toNat < 2 ^ 64)
    (ending : (scalarChunkAddress base chunk stop).toNat + chunk.toNat ≤ 2 ^ 64)
    (pcStored : s.regs.get? Register.PC = some pc) :
    let a := scalarChunkAddress base chunk stop
    (translateAddr (.Virtaddr a) (scalarAccess write)).run s = .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) s ∧
    (phys_access_check (scalarAccess write) .PBMT_PMA .Machine (.Physaddr a)
      chunk.toNat false).run s = .ok (some (scalarAccessFault write)) s ∧
    (memory_exception (.Virtaddr a) (scalarAccessFault write)).run s =
      .ok (scalarMemoryTrap base chunk stop write pc) s := by
  obtain ⟨status, stored, mprv⟩ := ctl.status
  obtain ⟨unmapped, byte, inside, guard⟩ := gap
  exact ⟨scalar_translation s write _ status ctl.machine stored mprv,
    scalar_guard_denied s p regions ctl unmapped write _ _ byte narrow ending inside guard,
    memory_fault_reports_trap s _ _ .Machine pc ctl.machine pcStored⟩

private theorem scalar_load_cut (s : MState) (p : MemoryProfile) (regions : List PMA_Region)
    (base pc : BitVec 64) (width : Nat) (count chunk : Int) (stop : Nat)
    (ctl : ScalarRamControls s regions)
    (shape : ScalarFootprint s base width count chunk) (inSplit : stop ≤ count.toNat)
    (permitted : ScalarPrefix s regions false base chunk stop)
    (atGuard : stop < count.toNat → ScalarGuardChunk s p base chunk stop)
    (pcStored : stop < count.toNat → s.regs.get? Register.PC = some pc) :
    if stop = count.toNat then
      ∃ data, (vmem_read_addr (.Virtaddr base) width (.Load .Data) false false false).run s =
        .ok (.Ok data) s
    else (vmem_read_addr (.Virtaddr base) width (.Load .Data) false false false).run s =
      .ok (.Err (scalarMemoryTrap base chunk stop false pc)) s := by
  obtain ⟨status, stored, mprv⟩ := ctl.status
  let action := scalarLoadBody base width count chunk
  let state := fun (i : Nat) (arg : ScalarLoadAcc count chunk) (t : MState) =>
    ScalarCursor count i arg.2.1 arg.2.2 ∧ t = s
  let fault : Error exception ⊕ Result (BitVec (8 * width)) ExecutionResult :=
    .inr (.Err (scalarMemoryTrap base chunk stop false pc))
  have progress : ∀ i < stop, ∀ arg t, state i arg t →
      ∃ arg' t', (ExceptT.run (action arg)).run t = .ok (.ok arg') t' ∧ state (i + 1) arg' t' := by
    rintro i hi ⟨data, finished, offset⟩ t ⟨cursor, eq⟩
    change t = s at eq
    subst t
    have known : i < count.toNat := by omega
    have offsetEq : offset = i := cursor.2.trans (Nat.min_eq_left (by omega))
    subst offset
    let a := scalarChunkAddress base chunk i
    obtain ⟨positive, narrow, ending, _⟩ := scalar_chunk_extent s base width count chunk shape i known
    obtain ⟨aligned, allowed, initialized⟩ := permitted i hi
    obtain ⟨data', read⟩ := scalar_ram_read s regions a chunk.toNat ctl positive narrow ending
      aligned allowed (initialized rfl)
    have translated : (translateAddr (.Virtaddr a) (.Load .Data)).run s =
        .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) s :=
      scalar_translation s false a status ctl.machine stored mprv
    let next := scalarAdvance count finished i
    let updated := (Sail.BitVec.updateSubrange (data.setWidth (8 * count.toNat * chunk.toNat))
      (((8 * ((i : Int) + 1)) * chunk) - 1).toNat ((8 * (i : Int)) * chunk).toNat data').setWidth
        (8 * count * chunk).toNat
    refine ⟨(updated, next.1, next.2), s, ?_, scalar_cursor_next count i finished known cursor, rfl⟩
    simp only [action, scalarLoadBody, PreSail.assert, if_true, ExceptT.run_bind, EStateM.run_bind,
      lift_sail, scalar_run_pure, a] at translated read ⊢
    erw [translated]
    simp only [ExceptT.run_bind, EStateM.run_bind, lift_sail]
    erw [read]
    rfl
  have blocked : ∀ arg t, stop < count.toNat → state stop arg t →
      (ExceptT.run (action arg)).run t = .ok (.error fault) t := by
    rintro ⟨data, finished, offset⟩ t early ⟨cursor, eq⟩
    change t = s at eq
    subst t
    have offsetEq : offset = stop := cursor.2.trans (Nat.min_eq_left (by omega))
    subst offset
    let a := scalarChunkAddress base chunk stop
    obtain ⟨_, narrow, ending, _⟩ := scalar_chunk_extent s base width count chunk shape stop early
    obtain ⟨translated, checked, trap⟩ :=
      scalar_guard_trap_at s regions p base pc chunk stop false ctl (atGuard early) narrow ending (pcStored early)
    change (translateAddr (.Virtaddr a) (.Load .Data)).run s = _ at translated
    change (phys_access_check (.Load .Data) .PBMT_PMA .Machine (.Physaddr a)
      chunk.toNat false).run s = _ at checked
    have denied : (mem_read (.Load .Data) .PBMT_PMA (.Physaddr a) chunk.toNat false false false).run s =
        .ok (.Err (scalarAccessFault false)) s := by
      rw [scalar_plain_read s status _ chunk.toNat ctl.machine stored mprv,
        (physical_fault_short_circuits s s _ _ _ _ _ _ false false checked).1]
    simp only [a] at translated denied trap
    simp only [action, scalarLoadBody, PreSail.assert, if_true, ExceptT.run_bind, EStateM.run_bind,
      lift_sail, scalar_run_pure, scalar_run_except_pure, translated, denied, trap]
    rfl
  have start : state 0 (zeros, false, 0) s := by
    have ⟨pos, total⟩ := split_sizes s (.Virtaddr base) width count chunk shape.positive shape.split
    have posCount : 0 < count := by
      by_cases good : 0 < count
      · exact good
      · have := Int.mul_nonpos_of_nonpos_of_nonneg (show count ≤ 0 by omega) (Int.le_of_lt pos)
        have := shape.positive
        omega
    exact ⟨⟨by simp; omega, by simp⟩, rfl⟩
  have run := scalar_until (fun a => pure a.2.1) action state count.toNat stop fault progress
    (fun _ _ _ valid => by rw [← valid.1.1]; rfl) blocked count.toNat 0 _ s (by omega) (by omega) inSplit start
  by_cases done : stop = count.toNat
  · rw [if_pos done, scalar_read_loop s base width count chunk shape.split]
    rw [ScalarLoopResult, if_pos done] at run
    obtain ⟨arg, t, loop, _, eq⟩ := run
    change t = s at eq
    subst t
    dsimp only [action] at loop
    refine ⟨(arg.1.setWidth (8 * count.toNat * chunk.toNat)).setWidth (8 * width), ?_⟩
    simp only [SailME.run, PreSail.PreSailME.run, ExceptT.run_bind, EStateM.run_bind, loop,
      scalar_run_pure, scalar_run_except_pure]
  · rw [if_neg done, scalar_read_loop s base width count chunk shape.split]
    rw [ScalarLoopResult, if_neg done] at run
    obtain ⟨_, t, loop, _, eq⟩ := run
    change t = s at eq
    subst t
    dsimp only [action] at loop
    simp only [SailME.run, PreSail.PreSailME.run, ExceptT.run_bind, EStateM.run_bind, loop,
      scalar_run_pure, fault]

private def scalarStorePiece {width : Nat} (value : BitVec (8 * width)) (chunk : Int)
    (i : Nat) : BitVec (8 * chunk.toNat) :=
  (Sail.BitVec.extractLsb value (((8 * ((i : Int) + 1)) * chunk) - 1).toNat
    ((8 * (i : Int)) * chunk).toNat).setWidth (8 * chunk.toNat)

/-- Pure RAM image of the stores that preceded the cut. In particular a
partially completed store is not rolled back when a later chunk faults. -/
def scalarStorePrefix (s : MState) (base : BitVec 64) {width : Nat} (value : BitVec (8 * width))
    (chunk : Int) : Nat → MState
  | 0 => s
  | i + 1 =>
    let t := scalarStorePrefix s base value chunk i
    {t with mem := scalarStoreMem t (scalarChunkAddress base chunk i) (scalarStorePiece value chunk i)}

private theorem scalar_store_prefix_regs (s : MState) (base : BitVec 64) {width : Nat}
    (value : BitVec (8 * width)) (chunk : Int) (i : Nat) :
    (scalarStorePrefix s base value chunk i).regs = s.regs := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

private theorem scalar_controls_frame {s t : MState} {regions : List PMA_Region}
    (regs : t.regs = s.regs) (ctl : ScalarRamControls s regions) : ScalarRamControls t regions :=
  ⟨by simpa only [regs] using ctl.machine, by simpa only [regs] using ctl.status,
    by simpa only [regs] using ctl.htif, by simpa only [regs] using ctl.pma, ctl.bounds⟩

private theorem scalar_store_cut (s : MState) (p : MemoryProfile) (regions : List PMA_Region)
    (base pc : BitVec 64) (width : Nat) (count chunk : Int) (stop : Nat) (value : BitVec (8 * width))
    (ctl : ScalarRamControls s regions)
    (shape : ScalarFootprint s base width count chunk) (inSplit : stop ≤ count.toNat)
    (permitted : ScalarPrefix s regions true base chunk stop)
    (atGuard : stop < count.toNat → ScalarGuardChunk s p base chunk stop)
    (pcStored : stop < count.toNat → s.regs.get? Register.PC = some pc) :
    (vmem_write_addr (.Virtaddr base) width value (.Store .Data) false false false).run s =
      .ok (if stop = count.toNat then .Ok true else .Err (scalarMemoryTrap base chunk stop true pc))
        (scalarStorePrefix s base value chunk stop) := by
  let action := scalarStoreBody base width count chunk value
  let state := fun (i : Nat) (arg : ScalarStoreAcc) (t : MState) =>
    ScalarCursor count i arg.1 arg.2.1 ∧ arg.2.2 = true ∧ t = scalarStorePrefix s base value chunk i
  let fault : Error exception ⊕ Result Bool ExecutionResult :=
    .inr (.Err (scalarMemoryTrap base chunk stop true pc))
  have progress : ∀ i < stop, ∀ arg t, state i arg t →
      ∃ arg' t', (ExceptT.run (action arg)).run t = .ok (.ok arg') t' ∧ state (i + 1) arg' t' := by
    rintro i hi ⟨finished, offset, ok⟩ t ⟨cursor, hOk, eq⟩
    have known : i < count.toNat := by omega
    have offsetEq : offset = i := cursor.2.trans (Nat.min_eq_left (by omega))
    change ok = true at hOk
    change t = scalarStorePrefix s base value chunk i at eq
    subst offset ok t
    let t := scalarStorePrefix s base value chunk i
    let a := scalarChunkAddress base chunk i
    have regs := scalar_store_prefix_regs s base value chunk i
    have controls := scalar_controls_frame regs ctl
    obtain ⟨status, stored, mprv⟩ := controls.status
    obtain ⟨positive, narrow, ending, _⟩ := scalar_chunk_extent s base width count chunk shape i known
    obtain ⟨aligned, allowed, _⟩ := permitted i hi
    have translated : (translateAddr (.Virtaddr a) (.Store .Data)).run t =
        .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) t :=
      scalar_translation t true a status controls.machine stored mprv
    obtain ⟨ea, wrote⟩ := scalar_ram_write t regions a chunk.toNat (scalarStorePiece value chunk i)
      controls positive narrow ending aligned allowed
    let next := scalarAdvance count finished i
    refine ⟨(next.1, next.2, true), scalarStorePrefix s base value chunk (i + 1),
      ?_, scalar_cursor_next count i finished known cursor, rfl, rfl⟩
    simp only [a, t, scalarStorePiece] at wrote translated ea
    simp only [action, scalarStoreBody, PreSail.assert, is_store_conditional, beq_self_eq_true,
      if_true, ExceptT.run_bind, EStateM.run_bind, lift_sail, scalar_run_pure,
      translated, ea]
    erw [wrote]
    rfl
  have blocked : ∀ arg t, stop < count.toNat → state stop arg t →
      (ExceptT.run (action arg)).run t = .ok (.error fault) t := by
    rintro ⟨finished, offset, ok⟩ t early ⟨cursor, _, eq⟩
    have offsetEq : offset = stop := cursor.2.trans (Nat.min_eq_left (by omega))
    subst offset t
    let t := scalarStorePrefix s base value chunk stop
    let a := scalarChunkAddress base chunk stop
    have regs := scalar_store_prefix_regs s base value chunk stop
    have controls := scalar_controls_frame regs ctl
    have pma : pmaRegions t = pmaRegions s := by unfold pmaRegions regOr; rw [regs]
    have gap : ScalarGuardChunk t p base chunk stop := by
      obtain ⟨guard, byte⟩ := atGuard early
      exact ⟨fun r mem => guard r (pma ▸ mem), byte⟩
    obtain ⟨status, stored, mprv⟩ := controls.status
    obtain ⟨_, narrow, ending, _⟩ := scalar_chunk_extent s base width count chunk shape stop early
    obtain ⟨translated, checked, trap⟩ :=
      scalar_guard_trap_at t regions p base pc chunk stop true controls gap narrow ending
        (regs.symm ▸ pcStored early)
    change (translateAddr (.Virtaddr a) (.Store .Data)).run t = _ at translated
    change (phys_access_check (.Store .Data) .PBMT_PMA .Machine (.Physaddr a)
      chunk.toNat false).run t = _ at checked
    have denied : (mem_write_ea (.Physaddr a) chunk.toNat (.Store .Data) .PBMT_PMA false false false).run t =
        .ok (.Err (scalarAccessFault true)) t := by
      rw [scalar_plain_write_ea t status _ chunk.toNat controls.machine stored mprv, checked]
    simp only [a, t] at translated denied trap
    simp only [action, scalarStoreBody, PreSail.assert, is_store_conditional, beq_self_eq_true,
      if_true, ExceptT.run_bind, EStateM.run_bind, lift_sail, scalar_run_pure, scalar_run_except_pure,
      translated, denied, trap]
    rfl
  have start : state 0 (false, 0, true) s := by
    have ⟨pos, total⟩ := split_sizes s (.Virtaddr base) width count chunk shape.positive shape.split
    have posCount : 0 < count := by
      by_cases good : 0 < count
      · exact good
      · have := Int.mul_nonpos_of_nonpos_of_nonneg (show count ≤ 0 by omega) (Int.le_of_lt pos)
        have := shape.positive
        omega
    exact ⟨⟨by simp; omega, by simp⟩, rfl, rfl⟩
  have run := scalar_until (fun a => pure a.1) action state count.toNat stop fault progress
    (fun _ _ _ valid => by rw [← valid.1.1]; rfl) blocked count.toNat 0 _ s (by omega) (by omega) inSplit start
  rw [scalar_write_loop s base width count chunk value shape.split]
  by_cases done : stop = count.toNat
  · rw [ScalarLoopResult, if_pos done] at run
    rw [if_pos done]
    obtain ⟨arg, t, loop, _, ok, rfl⟩ := run
    dsimp only [action] at loop
    simp only [SailME.run, PreSail.PreSailME.run, ExceptT.run_bind, EStateM.run_bind, loop,
      scalar_run_pure, scalar_run_except_pure, ok]
  · rw [ScalarLoopResult, if_neg done] at run
    rw [if_neg done]
    obtain ⟨_, t, loop, _, _, rfl⟩ := run
    dsimp only [action] at loop
    simp only [SailME.run, PreSail.PreSailME.run, ExceptT.run_bind, EStateM.run_bind, loop,
      scalar_run_pure, fault]

/-- Ordinary aligned and misaligned loads succeed without changing state when
every translated chunk is readable and the bytes it actually reads are initialized. -/
theorem scalar_load_contiguous (s : MState) (p : MemoryProfile) (regions : List PMA_Region)
    (base : BitVec 64) (width : Nat) (count chunk : Int) (ctl : ScalarRamControls s regions)
    (shape : ScalarFootprint s base width count chunk)
    (permitted : ScalarPrefix s regions false base chunk count.toNat) :
    ∃ data, (vmem_read_addr (.Virtaddr base) width (.Load .Data) false false false).run s = .ok (.Ok data) s := by
  have h := scalar_load_cut s p regions base 0 width count chunk count.toNat ctl shape
    (by omega) permitted (fun h => False.elim (Nat.lt_irrefl _ h)) (fun h => False.elim (Nat.lt_irrefl _ h))
  simpa only [if_pos rfl] using h

/-- An ordinary store writes all its chunks in increasing address order. It
needs permissions, but no initialized destination bytes. -/
theorem scalar_store_contiguous (s : MState) (p : MemoryProfile) (regions : List PMA_Region)
    (base : BitVec 64) (width : Nat) (count chunk : Int) (value : BitVec (8 * width))
    (ctl : ScalarRamControls s regions) (shape : ScalarFootprint s base width count chunk)
    (permitted : ScalarPrefix s regions true base chunk count.toNat) :
    (vmem_write_addr (.Virtaddr base) width value (.Store .Data) false false false).run s =
      .ok (.Ok true) (scalarStorePrefix s base value chunk count.toNat) := by
  have h := scalar_store_cut s p regions base 0 width count chunk count.toNat value ctl shape
    (by omega) permitted (fun h => False.elim (Nat.lt_irrefl _ h)) (fun h => False.elim (Nat.lt_irrefl _ h))
  simpa only [if_pos rfl] using h

/-- A guard byte anywhere in the first denied chunk of a split load becomes
the architectural access-fault trap, not an uninitialized-memory error. -/
theorem scalar_load_guard (s : MState) (p : MemoryProfile) (regions : List PMA_Region)
    (base pc : BitVec 64) (width : Nat) (count chunk : Int) (stop : Nat)
    (ctl : ScalarRamControls s regions) (shape : ScalarFootprint s base width count chunk)
    (cut : stop < count.toNat) (permitted : ScalarPrefix s regions false base chunk stop)
    (gap : ScalarGuardChunk s p base chunk stop) (pcStored : s.regs.get? Register.PC = some pc) :
    (vmem_read_addr (.Virtaddr base) width (.Load .Data) false false false).run s =
      .ok (.Err (scalarMemoryTrap base chunk stop false pc)) s := by
  simpa only [if_neg (Nat.ne_of_lt cut)] using
    scalar_load_cut s p regions base pc width count chunk stop ctl shape (by omega)
      permitted (fun _ => gap) (fun _ => pcStored)

/-- A split store stops at the guard without touching its bytes. Earlier
completed chunks remain in RAM, as prescribed by the actual Sail loop. -/
theorem scalar_store_guard (s : MState) (p : MemoryProfile) (regions : List PMA_Region)
    (base pc : BitVec 64) (width : Nat) (count chunk : Int) (stop : Nat) (value : BitVec (8 * width))
    (ctl : ScalarRamControls s regions) (shape : ScalarFootprint s base width count chunk)
    (cut : stop < count.toNat) (permitted : ScalarPrefix s regions true base chunk stop)
    (gap : ScalarGuardChunk s p base chunk stop) (pcStored : s.regs.get? Register.PC = some pc) :
    (vmem_write_addr (.Virtaddr base) width value (.Store .Data) false false false).run s =
      .ok (.Err (scalarMemoryTrap base chunk stop true pc)) (scalarStorePrefix s base value chunk stop) := by
  simpa only [if_neg (Nat.ne_of_lt cut)] using
    scalar_store_cut s p regions base pc width count chunk stop value ctl shape (by omega)
      permitted (fun _ => gap) (fun _ => pcStored)

private theorem scalar_guard_load_exec (s : MState) (p : MemoryProfile) (regions : List PMA_Region)
    (base pc : BitVec 64) (width : Nat) (count chunk : Int) (stop : Nat)
    (imm : BitVec 12) (rs rd : regidx) (unsigned : Bool)
    (ctl : ScalarRamControls s regions) (shape : ScalarFootprint s base width count chunk)
    (cut : stop < count.toNat) (permitted : ScalarPrefix s regions false base chunk stop)
    (gap : ScalarGuardChunk s p base chunk stop) (pcStored : s.regs.get? Register.PC = some pc)
    (addr : (get_transformed_data_addr rs (sign_extend (m := 64) imm) (.Load .Data) width).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr base)) s) :
    (execute (.LOAD (imm, rs, rd, unsigned, width))).run s =
      .ok (scalarMemoryTrap base chunk stop false pc) s := by
  have size : (width ≤b LeanRV64DExecutable.Functions.xlen_bytes) = true := by
    change (width ≤b (8 : Nat)) = true
    simp [shape.scalar]
  have read := scalar_load_guard s p regions base pc width count chunk stop ctl shape cut permitted gap pcStored
  have memoryRun : (vmem_read rs (sign_extend (m := 64) imm) width (.Load .Data) false false false).run s =
      .ok (.Err (scalarMemoryTrap base chunk stop false pc)) s := by
    simp only [vmem_read, SailME.run, PreSail.PreSailME.run, ExceptT.run_bind, EStateM.run_bind,
      lift_sail, addr, read, scalar_run_pure, scalar_run_except_pure]
  simp only [execute, execute_LOAD, EStateM.run_bind, PreSail.assert, Int.toNat_natCast]
  erw [size]
  simp only [if_true, scalar_run_pure, memoryRun]

private theorem scalar_guard_store_exec (s : MState) (p : MemoryProfile) (regions : List PMA_Region)
    (base pc : BitVec 64) (width : Nat) (count chunk : Int) (stop : Nat)
    (imm : BitVec 12) (rs rd : regidx) (value : BitVec 64)
    (ctl : ScalarRamControls s regions) (shape : ScalarFootprint s base width count chunk)
    (cut : stop < count.toNat) (permitted : ScalarPrefix s regions true base chunk stop)
    (gap : ScalarGuardChunk s p base chunk stop) (pcStored : s.regs.get? Register.PC = some pc)
    (addr : (get_transformed_data_addr rs (sign_extend (m := 64) imm) (.Store .Data) width).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr base)) s)
    (readValue : (rX_bits rd).run s = .ok value s) :
    let data : BitVec (8 * width) := Sail.BitVec.extractLsb value ((width * 8 : Int) - 1).toNat 0
    (execute (.STORE (imm, rd, rs, width))).run s =
      .ok (scalarMemoryTrap base chunk stop true pc) (scalarStorePrefix s base data chunk stop) := by
  let data : BitVec (8 * width) := Sail.BitVec.extractLsb value ((width * 8 : Int) - 1).toNat 0
  have size : (width ≤b LeanRV64DExecutable.Functions.xlen_bytes) = true := by
    change (width ≤b (8 : Nat)) = true
    simp [shape.scalar]
  have written := scalar_store_guard s p regions base pc width count chunk stop data ctl shape cut permitted gap pcStored
  have memoryRun : (vmem_write rs (sign_extend (m := 64) imm) width data (.Store .Data) false false false).run s =
      .ok (.Err (scalarMemoryTrap base chunk stop true pc)) (scalarStorePrefix s base data chunk stop) := by
    simp only [vmem_write, SailME.run, PreSail.PreSailME.run, ExceptT.run_bind, EStateM.run_bind,
      lift_sail, addr, written, scalar_run_pure, scalar_run_except_pure]
  simp only [execute, execute_STORE, EStateM.run_bind, PreSail.assert, Int.toNat_natCast]
  erw [size]
  simp only [if_true, scalar_run_pure, readValue]
  erw [memoryRun]
  rfl

private def scalarGuardBefore (s : MState) (previous : BitVec 64) (recognized : Bool) : MState :=
  if recognized then
    {s with regs := s.regs.insert Register.zkvm_misaligned_accesses (BitVec.addInt previous 1)}
  else s

private def scalarGuardPrepared (s : MState) (previous : BitVec 64)
    (recognized increment : Bool) : MState :=
  preparedTargetStep (scalarGuardBefore s previous recognized) increment

/-- Data-memory premises refer to the state after the real instruction
wrapper's counter update, ISA preparation and default successor write. -/
def scalarGuardInstructionState (s : MState) (pc previous : BitVec 64)
    (recognized increment : Bool) : MState :=
  targetFallthrough (scalarGuardPrepared s previous recognized increment) pc

/-- Ordinary, non-host-dispatched 32-bit instruction fetch and control
premises, independent of the selected instruction's data-memory effects. -/
structure ScalarGuardStep (s : MState) (pc previous : BitVec 64) (recognized increment : Bool)
    (word : BitVec 32) (inst : instruction) : Prop where
  pcStored : s.regs.get? Register.PC = some pc
  pcAligned : Sail.BitVec.extractLsb pc 1 0 = 0#2
  noHost : (zkvm_host_at pc).run s = .ok none s
  running : s.regs.get? Register.zkvm_halt = some none
  previousStored : s.regs.get? Register.zkvm_misaligned_accesses = some previous
  recognizedRun : (zkvm_misaligned_data_access ()).run s = .ok recognized s
  machine : s.regs.get? Register.cur_privilege = some .Machine
  active : s.regs.get? Register.hart_state = some (.HART_ACTIVE ())
  counter : (should_inc_minstret .Machine).run (scalarGuardBefore s previous recognized) =
    .ok increment (scalarGuardBefore s previous recognized)
  noInterrupt : let t := scalarGuardPrepared s previous recognized increment
    (dispatchInterrupt .Machine).run t = .ok none t
  fetched : let t := scalarGuardPrepared s previous recognized increment
    (fetch ()).run t = .ok (.F_Base word) t
  decoded : let t := scalarGuardPrepared s previous recognized increment
    (ext_decode word).run t = .ok inst t
  noLandingPad : (scalarGuardPrepared s previous recognized increment).regs.get? Register.elp =
    some (landing_pad_bits_backwards .NO_LP_EXPECTED)
  trapControls : MachineTrapControls (scalarGuardInstructionState s pc previous recognized increment)

private theorem scalar_guard_before_other (s : MState) (previous : BitVec 64) (recognized : Bool)
    (r : Register) (other : r ≠ Register.zkvm_misaligned_accesses) :
    (scalarGuardBefore s previous recognized).regs.get? r = s.regs.get? r := by
  cases recognized <;> simp [scalarGuardBefore, Std.ExtDHashMap.get?_insert, Ne.symm other]

private theorem scalar_guard_prepared_other (s : MState) (previous : BitVec 64)
    (recognized increment : Bool) (r : Register) (other : r ≠ Register.minstret_increment) :
    (scalarGuardPrepared s previous recognized increment).regs.get? r =
      (scalarGuardBefore s previous recognized).regs.get? r := by
  change ((scalarGuardBefore s previous recognized).regs.insert Register.minstret_increment increment).get? r = _
  simp [Std.ExtDHashMap.get?_insert, Ne.symm other]

private theorem scalar_guard_instruction_other (s : MState) (pc previous : BitVec 64)
    (recognized increment : Bool) (r : Register) (other : r ≠ Register.nextPC) :
    (scalarGuardInstructionState s pc previous recognized increment).regs.get? r =
      (scalarGuardPrepared s previous recognized increment).regs.get? r := by
  change ((scalarGuardPrepared s previous recognized increment).regs.insert Register.nextPC
    (BitVec.addInt pc 4)).get? r = _
  simp [Std.ExtDHashMap.get?_insert, Ne.symm other]

private theorem scalar_guard_context_pc (s : MState) (pc previous : BitVec 64)
    (recognized increment : Bool) (word : BitVec 32) (inst : instruction)
    (ctx : ScalarGuardStep s pc previous recognized increment word inst) :
    (scalarGuardInstructionState s pc previous recognized increment).regs.get? Register.PC = some pc :=
  (scalar_guard_instruction_other s pc previous recognized increment .PC (by decide)).trans
    ((scalar_guard_prepared_other s previous recognized increment .PC (by decide)).trans
      ((scalar_guard_before_other s previous recognized .PC (by decide)).trans ctx.pcStored))

private theorem scalar_guard_finish (s executed : MState) (pc previous : BitVec 64)
    (recognized increment : Bool) (word : BitVec 32) (inst : instruction) (exc : sync_exception)
    (ctx : ScalarGuardStep s pc previous recognized increment word inst)
    (ran : (execute inst).run (scalarGuardInstructionState s pc previous recognized increment) =
      .ok (.Trap (.Machine, exc, pc)) executed)
    (frame : executed.regs = (scalarGuardInstructionState s pc previous recognized increment).regs)
    (fuel : Nat) :
    (runFinal (fuel + 1) s).1.outcome = .fault := by
  let pre := scalarGuardBefore s previous recognized
  let prepared := scalarGuardPrepared s previous recognized increment
  have preMachine : pre.regs.get? Register.cur_privilege = some .Machine :=
    (scalar_guard_before_other s previous recognized _ (by decide)).trans ctx.machine
  have preparedMachine : prepared.regs.get? Register.cur_privilege = some .Machine :=
    (scalar_guard_prepared_other s previous recognized increment _ (by decide)).trans preMachine
  have preparedPc : prepared.regs.get? Register.PC = some pc :=
    (scalar_guard_prepared_other s previous recognized increment _ (by decide)).trans
      ((scalar_guard_before_other s previous recognized _ (by decide)).trans ctx.pcStored)
  have active : prepared.regs.get? Register.hart_state = some (.HART_ACTIVE ()) :=
    (scalar_guard_prepared_other s previous recognized increment _ (by decide)).trans
      ((scalar_guard_before_other s previous recognized _ (by decide)).trans ctx.active)
  have activeAfter : executed.regs.get? Register.hart_state = some (.HART_ACTIVE ()) := by
    rw [frame, scalar_guard_instruction_other s pc previous recognized increment _ (by decide)]
    exact active
  have flag : executed.regs.get? Register.minstret_increment = some increment := by
    rw [frame, scalar_guard_instruction_other s pc previous recognized increment _ (by decide)]
    change (pre.regs.insert Register.minstret_increment increment).get? Register.minstret_increment = _
    simp [Std.ExtDHashMap.get?_insert_self]
  have controls : MachineTrapControls executed := by
    have c := ctx.trapControls
    exact ⟨by simpa only [frame] using c.machine, by simpa only [frame] using c.misa,
      by simpa only [frame] using c.delegation, by simpa only [frame] using c.status,
      by simpa only [frame] using c.cause, by simpa only [frame] using c.vector⟩
  have hart := run_hart_active_base prepared prepared prepared executed .Machine pc word inst
    (.Trap (.Machine, exc, pc)) preparedMachine ctx.noInterrupt ctx.fetched ctx.decoded
      ctx.noLandingPad preparedPc ran (fun i h => by cases h)
  obtain ⟨trapped, delivered, trapPC, _, halt, _, _⟩ :=
    try_step_delivers_machine_trap pre executed increment exc pc word preMachine ctx.counter active hart
      ⟨increment, flag⟩ activeAfter controls
  have trapHalt : trapped.regs.get? Register.zkvm_halt = some none := by
    rw [halt, frame, scalar_guard_instruction_other s pc previous recognized increment _ (by decide),
      scalar_guard_prepared_other s previous recognized increment _ (by decide),
      scalar_guard_before_other s previous recognized _ (by decide)]
    exact ctx.running
  exact delivered_instruction_trap_is_terminal s trapped pc previous recognized fuel ctx.pcStored
    ctx.pcAligned ctx.noHost ctx.running ctx.previousStored ctx.recognizedRun delivered trapPC trapHalt

/-- A guard-overlapping RV64 load with a legal translated prefix reaches the
wrapper's terminal fault through actual fetch, execute, and `try_step`. -/
theorem scalar_guard_load_is_terminal (s : MState) (p : MemoryProfile) (regions : List PMA_Region)
    (base pc previous : BitVec 64) (recognized increment : Bool) (word : BitVec 32)
    (width : Nat) (count chunk : Int) (stop : Nat) (imm : BitVec 12) (rs rd : regidx) (unsigned : Bool)
    (ctx : ScalarGuardStep s pc previous recognized increment word (.LOAD (imm, rs, rd, unsigned, width)))
    (ctl : ScalarRamControls (scalarGuardInstructionState s pc previous recognized increment) regions)
    (shape : ScalarFootprint (scalarGuardInstructionState s pc previous recognized increment) base width count chunk)
    (cut : stop < count.toNat)
    (permitted : ScalarPrefix (scalarGuardInstructionState s pc previous recognized increment)
      regions false base chunk stop)
    (gap : ScalarGuardChunk (scalarGuardInstructionState s pc previous recognized increment) p base chunk stop)
    (addr : (get_transformed_data_addr rs (sign_extend (m := 64) imm) (.Load .Data) width).run
      (scalarGuardInstructionState s pc previous recognized increment) = .ok (.Ext_DataAddr_OK (.Virtaddr base))
        (scalarGuardInstructionState s pc previous recognized increment)) (fuel : Nat) :
    (runFinal (fuel + 1) s).1.outcome = .fault := by
  let t := scalarGuardInstructionState s pc previous recognized increment
  have stored := scalar_guard_context_pc s pc previous recognized increment word _ ctx
  have ran := scalar_guard_load_exec t p regions base pc width count chunk stop imm rs rd unsigned ctl
    shape cut permitted gap stored addr
  exact scalar_guard_finish s t pc previous recognized increment word _ _ ctx ran rfl fuel

/-- A guard-overlapping RV64 store with a legal translated prefix reaches a
terminal fault even though its earlier, permitted chunks already wrote RAM. -/
theorem scalar_guard_store_is_terminal (s : MState) (p : MemoryProfile) (regions : List PMA_Region)
    (base pc previous : BitVec 64) (recognized increment : Bool) (word : BitVec 32)
    (width : Nat) (count chunk : Int) (stop : Nat) (imm : BitVec 12) (rs rd : regidx) (value : BitVec 64)
    (ctx : ScalarGuardStep s pc previous recognized increment word (.STORE (imm, rd, rs, width)))
    (ctl : ScalarRamControls (scalarGuardInstructionState s pc previous recognized increment) regions)
    (shape : ScalarFootprint (scalarGuardInstructionState s pc previous recognized increment) base width count chunk)
    (cut : stop < count.toNat)
    (permitted : ScalarPrefix (scalarGuardInstructionState s pc previous recognized increment)
      regions true base chunk stop)
    (gap : ScalarGuardChunk (scalarGuardInstructionState s pc previous recognized increment) p base chunk stop)
    (addr : (get_transformed_data_addr rs (sign_extend (m := 64) imm) (.Store .Data) width).run
      (scalarGuardInstructionState s pc previous recognized increment) = .ok (.Ext_DataAddr_OK (.Virtaddr base))
        (scalarGuardInstructionState s pc previous recognized increment))
    (readValue : (rX_bits rd).run (scalarGuardInstructionState s pc previous recognized increment) =
      .ok value (scalarGuardInstructionState s pc previous recognized increment)) (fuel : Nat) :
    (runFinal (fuel + 1) s).1.outcome = .fault := by
  let t := scalarGuardInstructionState s pc previous recognized increment
  let data : BitVec (8 * width) := Sail.BitVec.extractLsb value ((width * 8 : Int) - 1).toNat 0
  have stored := scalar_guard_context_pc s pc previous recognized increment word _ ctx
  have ran := scalar_guard_store_exec t p regions base pc width count chunk stop imm rs rd value ctl
    shape cut permitted gap stored addr readValue
  exact scalar_guard_finish s (scalarStorePrefix t base data chunk stop) pc previous recognized increment
    word _ _ ctx ran (scalar_store_prefix_regs t base data chunk stop) fuel

end ZkvmRef
