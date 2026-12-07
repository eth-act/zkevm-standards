import ZkvmRef.Proofs.Startup

open ZkvmRef LeanRV64DExecutable.Functions

/-- Read declaration names, not Doxygen mentions or declarations using another return type. -/
private def declarationNames (header returnPrefix : String) : List String :=
  (header.splitOn "\n").filterMap fun line => do
    let line := line.trimAscii.toString
    if !line.startsWith returnPrefix then none else
      match (line.drop returnPrefix.length).toString.splitOn "(" with
      | name :: _ :: _ =>
        let name := name.trimAscii.toString
        if !name.isEmpty && name.toList.all (fun c => c.isAlphanum || c == '_') then
          some name
        else none
      | _ => none

private def requiredOfKind (kind : zkvm_host_kind) : List String :=
  (zkvm_library.filter fun f => f.required && f.kind == kind).map (·.symbol)

private def auditDeclarations : IO Unit := do
  let io ← IO.FS.readFile "../../standards/io-interface/zkvm_io.h"
  let accelerators ← IO.FS.readFile "../../standards/c-interface-accelerators/zkvm_accelerators.h"
  let start := requiredOfKind .ZKVM_START
  let read := requiredOfKind .ZKVM_READ_INPUT
  let write := requiredOfKind .ZKVM_WRITE_OUTPUT
  let accel := requiredOfKind .ZKVM_ACCELERATOR
  unless start == ["_start"] && read == ["read_input"] && write == ["write_output"] do
    throw (IO.userError "wrong required startup or I/O dispatch in zkvm_library")
  let ioDecls := declarationNames io "void "
  let accelDecls := (declarationNames accelerators "zkvm_status ").filter (·.startsWith "zkvm_")
  unless List.mergeSort ioDecls == List.mergeSort (read ++ write) do
    throw (IO.userError s!"I/O declarations {ioDecls} do not match {read ++ write}")
  unless !accelDecls.isEmpty && List.mergeSort accelDecls == List.mergeSort accel do
    throw (IO.userError s!"accelerator declarations {accelDecls} do not match {accel}")
  unless List.mergeSort requiredExports == List.mergeSort (start ++ read ++ write ++ accel) do
    throw (IO.userError "zkvm_library has extraneous required bindings")
  unless requiredExports.eraseDups.length == requiredExports.length do
    throw (IO.userError "zkvm_library has duplicate required bindings")
  IO.println s!"required catalog: {requiredExports.length} symbols match the startup and C declarations"

private def auditStartupFixture (name : String) (gprs : Gprs) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"../memory-profiles/{name}.json"))
  let profile ← IO.ofExcept (MemoryProfile.fromJson json)
  let bytes ← IO.FS.readBinFile s!"../build/tests/{name}/native-startup.elf"
  let img ← IO.ofExcept (validate profile bytes)
  let lookup := zkvm_symbol_value img.elf.symbols
  for n in requiredExports ++ linkerScriptSymbols do
    if (lookup n).isNone then throw (IO.userError s!"{name} fixture lacks required symbol {n}")
  let entry := BitVec.ofInt 64 img.elf.entry
  unless lookup "_start" == some entry do
    throw (IO.userError s!"{name} fixture entry is not _start")
  let some mainAddr := lookup "main" | throw (IO.userError s!"{name} fixture lacks main")
  let some gp := lookup "__global_pointer$" | throw (IO.userError s!"{name} fixture lacks gp")
  let initial ← IO.ofExcept (boot profile bytes .empty gprs)
  for f in zkvm_library.filter (·.required) do
    let some addr := lookup f.symbol | throw (IO.userError s!"{name} fixture lacks {f.symbol}")
    unless (hostTable initial).any (fun b => b.addr == addr && b.func == f) do
      throw (IO.userError s!"{name} fixture did not bind {f.symbol} at its address")
  unless pc initial == entry do throw (IO.userError s!"{name} boot PC is not _start")
  let first ← IO.ofExcept (step initial)
  let stackTop := profile.stack.base + profile.stack.size
  unless pc first == mainAddr && xreg first 1 == entry && xreg first 2 == stackTop &&
      xreg first 3 == gp do
    throw (IO.userError s!"{name} startup did not enter main with the expected ra/sp/gp")
  let (obs, final) := runFinal 64 initial
  unless obs = ⟨.failure 37, []⟩ do
    throw (IO.userError s!"{name} native startup: unexpected observation {repr obs}")
  unless pc final == entry && xreg final 10 == 0x5a5a5a5a00000025 do
    throw (IO.userError s!"{name} native startup did not halt at _start with the raw return value")

#eval do
  auditDeclarations
  for name in ["reference-x", "reference-rx"] do
    auditStartupFixture name Gprs.zero
    auditStartupFixture name Gprs.canary
    IO.println s!"{name}: admitted startup witness with zero and canary initial GPRs"
