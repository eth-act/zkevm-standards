import ZkvmRef.Proofs.Memory
import ZkvmRef.Proofs.Run

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

private theorem empty_range_forIn {m : Type → Type} [Monad m] {α : Type}
    (range : IntRange) (empty : range.start ∉ range) (initial : α)
    (step : Int → α → m (ForInStep α)) :
    forIn range initial step = pure initial := by
  change IntRange.forIn' range initial (fun i _ acc => step i acc) = _
  rw [IntRange.forIn', IntRange.forIn'.loop]
  simp only [dif_neg empty]

private theorem empty_range_up {m : Type → Type} [Monad m] {α : Type} (start stop : Int)
    (empty : stop < start) (initial : α) (step : Int → α → m (ForInStep α)) :
    forIn ({start := start, stop := stop} : IntRange) initial step = pure initial := by
  apply empty_range_forIn
  simp [Membership.mem]
  omega

private theorem no_wrap_empty (address : BitVec 64) : zkvm_no_wrap address 0 = true := by
  apply (host_range_no_wrap address 0).mpr
  have bound := address.isLt
  constructor <;> omega

/-- A zero-byte host range neither reads private memory nor queries permissions. -/
theorem empty_host_range_checks (state : MState) (address : BitVec 64) :
    (zkvm_readable address 0).run state = .ok true state ∧
      (zkvm_writable address 0).run state = .ok true state := by
  have within := no_wrap_empty address
  constructor
  · simp (disch := omega) only [zkvm_readable, within, LeanRV64DExecutable.Functions.not, Bool.not_true, Bool.false_eq_true, if_false, empty_range_up]
    rfl
  · simp (disch := omega) only [zkvm_writable, within, LeanRV64DExecutable.Functions.not, Bool.not_true, Bool.false_eq_true, if_false, empty_range_up]
    rfl

/-- On the empty domain the actual Sail output hook only returns to the caller. -/
theorem write_output_empty_only_returns (state : MState) (address : BitVec 64)
    (addressArg : (rX (.Regno 10)).run state = .ok address state)
    (emptySizeArg : (rX (.Regno 11)).run state = .ok 0#64 state) :
    (zkvm_write_output ()).run state = (zkvm_ret ()).run state := by
  unfold zkvm_write_output
  simp only [EStateM.run_bind, addressArg, emptySizeArg]
  rw [show (pure (Sail.BitVec.toNatInt 0#64) : SailM Int).run state = .ok 0 state from rfl]
  simp (disch := omega) only [(empty_host_range_checks state address).1, LeanRV64DExecutable.Functions.not,
    Bool.not_true, Bool.false_eq_true, if_false, empty_range_up]
  rfl

theorem host_return_updates_pc_only (state : MState) (address : BitVec 64)
    (returnArg : (rX (.Regno 1)).run state = .ok address state) :
    (zkvm_ret ()).run state =
      .ok () {state with regs := (state.regs.insert Register.nextPC address).insert Register.PC address} := by
  let next := {state with regs := state.regs.insert Register.nextPC address}
  let final := {next with regs := next.regs.insert Register.PC address}
  have setNext : (set_next_pc address).run state = .ok () next := rfl
  have nextValue : next.regs.get? Register.nextPC = some address :=
    Std.ExtDHashMap.get?_insert_self
  have pcValue : final.regs.get? Register.PC = some address :=
    Std.ExtDHashMap.get?_insert_self
  have setPC : (Sail.writeReg Register.PC address).run next = .ok () final := rfl
  unfold zkvm_ret tick_pc
  simp only [EStateM.run_bind, returnArg, setNext,
    read_register_value (r := Register.nextPC) next address nextValue, setPC,
    read_register_value (r := Register.PC) final address pcValue]
  rfl

/-- The generated copy loop makes no reads or writes when its size is zero. -/
theorem memcpy_empty_only_returns (state : MState) (destination source : BitVec 64)
    (a0 : (rX (.Regno 10)).run state = .ok destination state)
    (a1 : (rX (.Regno 11)).run state = .ok source state)
    (a2 : (rX (.Regno 12)).run state = .ok 0#64 state) :
    (zkvm_memcpy ()).run state = (zkvm_ret ()).run state := by
  have zero : Sail.BitVec.toNatInt (0#64) = 0 := rfl
  simp (disch := omega) [zkvm_memcpy, SailME.run, PreSail.PreSailME.run, EStateM.run_bind,
    sail_run_lift_bind, a0, a1, a2, zero, no_wrap_empty, LeanRV64DExecutable.Functions.not, empty_range_up]
  rw [sail_run_lift]
  cases (zkvm_ret ()).run state <;> rfl

/-- Zero length bypasses copying regardless of the source and destination addresses. -/
theorem memmove_empty_only_returns (state : MState) (destination source : BitVec 64)
    (a0 : (rX (.Regno 10)).run state = .ok destination state)
    (a1 : (rX (.Regno 11)).run state = .ok source state)
    (a2 : (rX (.Regno 12)).run state = .ok 0#64 state) :
    (zkvm_memmove ()).run state = (zkvm_ret ()).run state := by
  have zero : Sail.BitVec.toNatInt (0#64) = 0 := rfl
  have forward : 0 ≤ Sail.BitVec.toNatInt (destination - source) := Int.natCast_nonneg _
  have readable := (empty_host_range_checks state source).1
  simp (disch := omega) [zkvm_memmove, SailME.run, PreSail.PreSailME.run, EStateM.run_bind,
    sail_run_lift_bind, a0, a1, a2, zero, no_wrap_empty, forward, readable,
    LeanRV64DExecutable.Functions.not, empty_range_up]
  all_goals rw [sail_run_lift]
  all_goals cases (zkvm_ret ()).run state <;> rfl

/-- The generated fill loop leaves memory untouched when its size is zero. -/
theorem memset_empty_only_returns (state : MState) (destination value : BitVec 64)
    (a0 : (rX (.Regno 10)).run state = .ok destination state)
    (a1 : (rX (.Regno 11)).run state = .ok value state)
    (a2 : (rX (.Regno 12)).run state = .ok 0#64 state) :
    (zkvm_memset ()).run state = (zkvm_ret ()).run state := by
  have zero : Sail.BitVec.toNatInt (0#64) = 0 := rfl
  simp (disch := omega) [zkvm_memset, SailME.run, PreSail.PreSailME.run, EStateM.run_bind,
    sail_run_lift_bind, a0, a1, a2, zero, no_wrap_empty, LeanRV64DExecutable.Functions.not, empty_range_up]
  rw [sail_run_lift]
  cases (zkvm_ret ()).run state <;> rfl

/-- A zero-byte comparison sets the ABI result to zero and returns. -/
theorem memcmp_empty_sets_zero_return (state : MState) (first second : BitVec 64)
    (a0 : (rX (.Regno 10)).run state = .ok first state)
    (a1 : (rX (.Regno 11)).run state = .ok second state)
    (a2 : (rX (.Regno 12)).run state = .ok 0#64 state) :
    (zkvm_memcmp ()).run state =
      (zkvm_ret ()).run {state with regs := state.regs.insert Register.x10 0#64} := by
  have zero : Sail.BitVec.toNatInt (0#64) = 0 := rfl
  have written : (wX (.Regno 10) (zeros : BitVec 64)).run state =
      .ok () {state with regs := state.regs.insert Register.x10 0#64} := rfl
  simp (disch := omega) [zkvm_memcmp, SailME.run, PreSail.PreSailME.run, EStateM.run_bind,
    sail_run_lift_bind, a0, a1, a2, zero, no_wrap_empty, LeanRV64DExecutable.Functions.not, empty_range_up, written]
  rw [sail_run_lift]
  cases (zkvm_ret ()).run {state with regs := state.regs.insert Register.x10 0#64} <;> rfl

end ZkvmRef
