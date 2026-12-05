import ZkvmRef.Loader

open ZkvmRef

private def hexAddr (n : Int) : String := "0x" ++ String.ofList (Nat.toDigits 16 n.toNat)

/-- Inspect an ELF without booting it. Only the decode observation needs an installed
machine, to supply its ISA configuration. Admission does not depend on decoding. -/
private def validateCmd (decodes : Bool) (profilePath elfPath : String) : IO UInt32 := do
  try
    let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile profilePath))
    let p ← IO.ofExcept (MemoryProfile.fromJson j)
    if let some m := LeanRV64DExecutable.Functions.zkvm_profile_error p then
      IO.eprintln s!"invalid profile: {m}"
      return (1 : UInt32)
    let elf ← IO.FS.readBinFile elfPath
    match validate p elf with
    | .error m =>
      IO.println s!"REJECT {m}"
      return (2 : UInt32)
    | .ok img =>
      if !decodes then
        IO.println "OK"
        return (0 : UInt32)
      let s ← IO.ofExcept (install p img elf (← IO.ofExcept (initial Gprs.zero)))
      match runM (LeanRV64DExecutable.Functions.zkvm_exec_undecodable (byteVector elf) img.elf.phdrs) s with
      | .ok (none, _) =>
        IO.println "OK"
        return (0 : UInt32)
      | .ok (some a, _) =>
        IO.println s!"UNDECODABLE {hexAddr a}"
        return (3 : UInt32)
      | .error m =>
        IO.eprintln s!"error: {m}"
        return (1 : UInt32)
  catch e =>
    IO.eprintln s!"error: {e}"
    return (1 : UInt32)

def main : List String → IO UInt32
  | ["--validate", p, e] => validateCmd false p e
  | ["--check-exec-decodes", p, e] => validateCmd true p e
  | _ => do
    IO.eprintln "usage: sail-elf-check --validate|--check-exec-decodes PROFILE ELF"
    return 1
