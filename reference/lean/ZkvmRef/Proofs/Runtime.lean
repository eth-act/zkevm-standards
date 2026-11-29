import ZkvmRef.Proofs.Run

open Sail LeanRV64DExecutable.Functions

namespace ZkvmRef

theorem host_lookup_follows_first_address (table : List zkvm_host_binding) (pc : BitVec 64) :
    zkvm_host_lookup table pc = (table.find? (fun entry => entry.addr == pc)).map (·.func) := by
  induction table with
  | nil => rfl
  | cons binding rest ih =>
    cases hit : (binding.addr == pc) <;> simp [zkvm_host_lookup, List.find?, ih, hit]

private theorem host_at_reads_table (state : MState) (pc : BitVec 64)
    (table : List zkvm_host_binding)
    (stored : state.regs.get? Register.zkvm_host_table = some table) :
    (zkvm_host_at pc).run state = .ok (zkvm_host_lookup table pc) state := by
  unfold zkvm_host_at
  rw [EStateM.run_bind, read_register_value (r := Register.zkvm_host_table) state table stored]
  rfl

theorem reference_stub_dispatch_refines (state fetched : MState) (pc : BitVec 64)
    (table : List zkvm_host_binding) (binding : zkvm_library_fn) (word : BitVec 32)
    (running : state.regs.get? Register.zkvm_halt = some none)
    (storedPc : state.regs.get? Register.PC = some pc)
    (storedTable : state.regs.get? Register.zkvm_host_table = some table)
    (found : (table.find? (fun entry => entry.addr == pc)).map (·.func) = some binding)
    (aligned : Sail.BitVec.extractLsb pc 1 0 = 0#2)
    (executable : (vmem_read_addr (.Virtaddr pc) 4 (.InstructionFetch ()) false false false).run state =
      .ok (.Ok word) fetched) :
    (zkvm_step ()).run state = (zkvm_host_call binding).run fetched := by
  have lookup : (zkvm_host_at pc).run state = .ok (some binding) state := by
    rw [host_at_reads_table state pc table storedTable, host_lookup_follows_first_address, found]
  have pureUnit : (pure () : SailM Unit).run state = .ok () state := rfl
  unfold zkvm_step
  simp only [EStateM.run_bind,
    read_register_value (r := Register.zkvm_halt) state none running, pureUnit,
    read_register_value (r := Register.PC) state pc storedPc, lookup, aligned,
    bne_iff_ne, ne_eq, not_true_eq_false, if_false, executable]

/-- When the pinned instruction fetch denies access, binding metadata cannot
authorize a host call. The normal instruction path receives the fetch state. -/
theorem failed_stub_fetch_uses_instruction_step (state fetched : MState) (pc : BitVec 64)
    (table : List zkvm_host_binding) (binding : zkvm_library_fn) (reason : ExecutionResult)
    (running : state.regs.get? Register.zkvm_halt = some none)
    (storedPc : state.regs.get? Register.PC = some pc)
    (storedTable : state.regs.get? Register.zkvm_host_table = some table)
    (found : (table.find? (fun entry => entry.addr == pc)).map (·.func) = some binding)
    (aligned : Sail.BitVec.extractLsb pc 1 0 = 0#2)
    (denied : (vmem_read_addr (.Virtaddr pc) 4 (.InstructionFetch ()) false false false).run state =
      .ok (.Err reason) fetched) :
    (zkvm_step ()).run state = (zkvm_instruction_step ()).run fetched := by
  have lookup : (zkvm_host_at pc).run state = .ok (some binding) state := by
    rw [host_at_reads_table state pc table storedTable, host_lookup_follows_first_address, found]
  have pureUnit : (pure () : SailM Unit).run state = .ok () state := rfl
  unfold zkvm_step
  simp only [EStateM.run_bind,
    read_register_value (r := Register.zkvm_halt) state none running, pureUnit,
    read_register_value (r := Register.PC) state pc storedPc, lookup, aligned,
    bne_iff_ne, ne_eq, not_true_eq_false, if_false, denied]

/-- Binding metadata cannot bypass the instruction alignment check. -/
theorem misaligned_stub_uses_instruction_step (state : MState) (pc : BitVec 64)
    (table : List zkvm_host_binding)
    (running : state.regs.get? Register.zkvm_halt = some none)
    (storedPc : state.regs.get? Register.PC = some pc)
    (storedTable : state.regs.get? Register.zkvm_host_table = some table)
    (misaligned : Sail.BitVec.extractLsb pc 1 0 ≠ 0#2) :
    (zkvm_step ()).run state = (zkvm_instruction_step ()).run state := by
  have pureUnit : (pure () : SailM Unit).run state = .ok () state := rfl
  unfold zkvm_step
  simp only [EStateM.run_bind, pureUnit,
    read_register_value (r := Register.zkvm_halt) state none running,
    read_register_value (r := Register.PC) state pc storedPc,
    host_at_reads_table state pc table storedTable, bne_iff_ne]
  cases zkvm_host_lookup table pc with
  | none => rfl
  | some binding => simp only [EStateM.run_bind,
      read_register_value (r := Register.PC) state pc storedPc, if_pos misaligned]

end ZkvmRef
