import ZkvmRef.Proofs.Loader

open ZkvmRef LeanRV64DExecutable.Functions

private def covers (r : PMA_Region) (addr : Nat) : Bool :=
  r.base.toNat ≤ addr && addr < r.base.toNat + r.size.toNat

private def auditInstall (name : String) (readable : Bool) (gprs : Gprs) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"../memory-profiles/{name}.json"))
  let profile ← IO.ofExcept (MemoryProfile.fromJson json)
  let elf ← IO.FS.readBinFile s!"../build/tests/{name}/echo.elf"
  let img ← IO.ofExcept (validate profile elf)
  -- ELF64 e_entry is the little-endian word at bytes [24, 32).
  let entry := BitVec.ofNat 64 ((List.range 8).foldr (fun i n => n * 256 + elf[24 + i]!.toNat) 0)
  let s ← IO.ofExcept (initial gprs)
  -- The pre-install PC and PMA cannot satisfy the expected postconditions.
  let wrong := zkvm_pma_region { base := 0, size := 4096, perm := .ZKVM_PERM_RW }
  let wrong := {wrong with attributes := {wrong.attributes with executable := true}}
  let start := {s with regs := (s.regs.insert Register.PC (entry + 4)).insert Register.pma_regions [wrong]}
  let final ← IO.ofExcept (load profile elf start)
  unless pc final == entry do
    throw (IO.userError s!"{name}: installed PC is not e_entry")
  let regions := pmaRegions final
  unless regions == zkvm_pma_regions img.regions do
    throw (IO.userError s!"{name}: installed PMAs differ from the admitted image")
  unless regions.all (fun r => !(r.attributes.writable && r.attributes.executable)) do
    throw (IO.userError s!"{name}: installed writable and executable PMA")
  unless regions.any (fun r => covers r entry.toNat && r.attributes.executable &&
      r.attributes.readable == readable) do
    throw (IO.userError s!"{name}: no executable PMA at e_entry with the required read permission")
  let lastStackByte := profile.stack.base.toNat + profile.stack.size.toNat - 1
  unless regions.any (fun r => covers r lastStackByte && r.attributes.writable) do
    throw (IO.userError s!"{name}: missing writable PMA at the top stack byte")

#eval show IO Unit from do
  for (name, readable) in [("reference-x", false), ("reference-rx", true)] do
    auditInstall name readable Gprs.zero
    auditInstall name readable Gprs.canary
    IO.println s!"{name}: admitted installer witness with zero and canary initial GPRs"
