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

/-- A zero-byte host range neither reads private memory nor queries permissions. -/
theorem empty_host_range_checks (state : MState) (address : BitVec 64) :
    (zkvm_readable address 0).run state = .ok true state ∧
      (zkvm_writable address 0).run state = .ok true state := by
  have within : zkvm_no_wrap address 0 = true := by
    apply (host_range_no_wrap address 0).mpr
    have bound := address.isLt
    constructor <;> omega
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

end ZkvmRef
