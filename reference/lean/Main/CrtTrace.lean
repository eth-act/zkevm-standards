import ZkvmRef

open ZkvmRef LeanRV64DExecutable.Functions

/- The symbol file is test instrumentation from the original link, not an input
   to `boot`. The stripped ELF uses the same checkpoints at the same addresses. -/
private structure Symbol where
  addr : Nat
  size : Nat

private def symbol (symbols : Lean.Json) (name : String) : Except String Symbol := do
  let fields ← (← symbols.getObjVal? name).getArr?
  let [addr, size] := fields.toList
    | throw s!"invalid symbol row for {name}"
  return ⟨← addr.getNat?, ← size.getNat?⟩

private def abiFrame (s : MState) : List (BitVec 64) :=
  let saved := (List.finRange 10).map fun i => (⟨18 + i.val, by omega⟩ : Fin 32)
  ([2, 3, 4, 8, 9] ++ saved).map (xreg s)

private structure Return where
  name : String
  pc : Nat
  frame : List (BitVec 64)

private def checkTrace (initial : MState) (symbols : Lean.Json) : Except String (Array (Nat × Nat)) := do
  let start ← symbol symbols "_start"
  let body ← symbol symbols "__zkvm_ref_start"
  let sp ← symbol symbols "_stack_top"
  let gp ← symbol symbols "__global_pointer$"
  let exit ← symbol symbols "__zkvm_ref_exit"
  unless (pc initial).toNat == start.addr do
    throw "ELF entry is not _start"
  for name in ["stored", "registration_count", "registrations"] do
    let bss ← symbol symbols name
    unless bss.size > 0 && (readMem initial bss.addr bss.size).any (·.data.all (· == 0)) do
      throw s!"{name} is not initialized to zero at boot"

  let names := ["preinit", "first", "second", "main", "__cxa_finalize",
                "registered_second", "registered_first", "dispose_second", "dispose_first"]
  let entries ← names.mapM fun name => do
    return ((← symbol symbols name).addr, name)
  let mut remaining := names
  let mut returns : List Return := []
  let mut s := initial
  let mut entered := false
  let mut saved := false
  let mut restored := false
  let mut trace := #[]
  for _ in [:4096] do
    let addr := (pc s).toNat
    let some word := readLE s addr 4 | throw s!"missing instruction bytes at {addr}"
    trace := trace.push (addr, word)
    let a0 := xreg s 10
    let s2 := xreg s 18
    if let frame :: outer := returns then
      if addr == frame.pc then
        unless abiFrame s == frame.frame do
          throw s!"{frame.name} did not preserve its ABI frame"
        if frame.name == "main" && a0 != 37 then
          throw s!"main returned {a0.toNat}, expected 37"
        if frame.name == "dispose_first" && a0 != 99 then
          throw s!"last finalizer left a0={a0.toNat}, expected 99"
        returns := outer
    if addr == body.addr then
      unless !entered && (xreg s 2).toNat == sp.addr && (xreg s 3).toNat == gp.addr do
        throw "_start did not set sp/gp before entering __zkvm_ref_start"
      entered := true
    if let some name := entries.lookup addr then
      unless entered && remaining.head? == some name do
        throw s!"unexpected call to {name}, next expected {remaining.head?}"
      remaining := remaining.tail
      returns := ⟨name, (xreg s 1).toNat, abiFrame s⟩ :: returns
    let next ← step s
    if body.addr ≤ addr && addr < body.addr + body.size then
      -- These are the linked addi words for moves between a0 and s2.
      match word with
      | 0x00050913 =>
        unless !saved && a0 == 37 && xreg next 18 == 37 &&
            remaining.head? == some "__cxa_finalize" && returns.isEmpty do
          throw "the save instruction did not receive main's return"
        saved := true
      | 0x00090513 =>
        let (landing, _) ← runM (currentlyEnabled .Ext_Zicfilp) s
        unless saved && !restored && !landing && a0 == 99 && s2 == 37 && xreg next 10 == 37 &&
            remaining.isEmpty && returns.isEmpty do
          throw "the restore instruction did not find the saved return and clobbered a0"
        restored := true
      | _ => pure ()
    match haltOf next with
    | some (.ZKVM_Failure code) =>
      unless addr == exit.addr && restored && a0 == 37 && code == 37 &&
          output next == "PABMba".toUTF8.data.toList do
        throw "wrong private-exit address, argument, outcome or event output"
      return trace
    | some _ => throw "unexpected halt before private exit"
    | none => s := next
  throw "CRT trace exceeded its step budget"

private def loadProfile (path : String) : IO MemoryProfile := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  IO.ofExcept (MemoryProfile.fromJson json)

private def checkCertificate (initial : MState) (traceSize : Nat) : Except String Unit := do
  let cert ← Crt.certify initial 4096
  unless cert.steps == traceSize && cert.mainResult == 37 && cert.exitArgBeforeRestore == 99 &&
      cert.registered.length == 2 && output cert.final == "PABMba".toUTF8.data.toList do
    throw "the linked CRT certificate did not witness the expected calls and saved result"

private def certificateVariant (profilePath elfPath : String) : IO UInt32 := do
  let profile ← loadProfile profilePath
  let elf ← IO.FS.readBinFile elfPath
  let witness := do
    let initial ← boot profile elf .empty Gprs.canary
    let cert ← Crt.certify initial 4096
    let observed := (runFinal (cert.steps + 1) initial).1
    let outcome ← match observed.outcome with
      | .success => pure "success"
      | .failure code => pure s!"failure:{code}"
      | _ => throw s!"unexpected outcome {repr observed.outcome}"
    return (cert.registered.length, outcome, observed.output)
  match witness with
  | .error msg => IO.eprintln msg; return 1
  | .ok (registrations, outcome, output) =>
    IO.println s!"registered={registrations} outcome={outcome} output={String.fromUTF8! ⟨output.toArray⟩}"
    return 0

def main (args : List String) : IO UInt32 := do
  if let ["--certificate", profile, elf] := args then
    return ← certificateVariant profile elf
  let [profilePath, linkedPath, strippedPath, symbolPath] := args
    | IO.eprintln "usage: crt-trace-check PROFILE LINKED_ELF STRIPPED_ELF SYMBOLS | --certificate PROFILE ELF"
      return 1
  let profile ← loadProfile profilePath
  let linked ← IO.FS.readBinFile linkedPath
  let stripped ← IO.FS.readBinFile strippedPath
  let symbols ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile symbolPath))
  for (label, gprs) in [("zero", Gprs.zero), ("canary", Gprs.canary)] do
    let traces := do
      let linkedInitial ← boot profile linked .empty gprs
      let strippedInitial ← boot profile stripped .empty gprs
      let linkedTrace ← checkTrace linkedInitial symbols
      let strippedTrace ← checkTrace strippedInitial symbols
      checkCertificate linkedInitial linkedTrace.size
      checkCertificate strippedInitial strippedTrace.size
      unless linkedTrace == strippedTrace do
        throw "stripping changed the sequence of executed addresses and words"
      return linkedTrace.size
    match traces with
    | .ok steps => IO.println s!"{label}: certified {steps} identical linked/stripped steps, PABMba, a0=99 → private exit 37"
    | .error msg => IO.eprintln s!"{label}: {msg}"; return 1
  return 0
