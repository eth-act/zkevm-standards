/-
zkvm-run [--canary] PROFILE ELF INPUT [FUEL]

Loads ELF under PROFILE, runs it on INPUT in the reference machine and prints
`outcome=<…> output=<hex> misaligned=<count>`. Integer registers x1…x31 start at 0, or at a
distinct nonzero pattern with `--canary` (the standards leave them unspecified, so a conforming
guest's observation must not change). Exit codes: 0 ran, 2 rejected (prints `REJECT <message>`),
1 other errors.

zkvm-run --list-symbols prints the symbol of every static-library function (Sail's
`zkvm_library`), one per line; the tests build their stub library from it.

zkvm-run --validate PROFILE ELF runs only the loader's checks (Sail's `zkvm_validate`) and prints
`OK` (exit 0) or `REJECT <message>` (exit 2).

zkvm-run --check-exec-decodes PROFILE ELF validates like `--validate`, then checks that every
4-byte word of each `PF_X`-only segment decodes as an RV64IM instruction (Sail's
`zkvm_exec_undecodable`): prints `OK` (exit 0) or `UNDECODABLE 0x<address>` of the first word that
does not (exit 3).
-/
import ZkvmRef

open ZkvmRef

def outcomeString : Outcome → String
  | .success => "success"
  | .failure c => s!"failure:{c}"
  | .fault => "fault"
  | .leanOutOfFuel => "lean_out_of_fuel"
  | .stuck m => s!"stuck:{m}"

def hexByte (b : UInt8) : String :=
  let d := Nat.toDigits 16 b.toNat
  String.ofList (if d.length < 2 then '0' :: d else d)

def hexAddr (n : Int) : String := "0x" ++ String.ofList (Nat.toDigits 16 n.toNat)

/-- `--validate` and, with `decodes`, `--check-exec-decodes`. -/
def validateCmd (decodes : Bool) (profilePath elfPath : String) : IO UInt32 := do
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
      -- Decoding reads the machine's configuration (misa), so it runs on the loaded machine.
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

def main (args : List String) : IO UInt32 := do
  if args == ["--list-symbols"] then
    IO.println "_start"
    for f in LeanRV64DExecutable.Functions.zkvm_library do
      if f.symbol != "__zkvm_ref_exit" then IO.println f.symbol
    return 0
  if args == ["--list-slots"] then
    for f in LeanRV64DExecutable.Functions.zkvm_library do
      IO.println s!"{f.slot} {f.symbol} {LeanRV64DExecutable.Functions.zkvm_abi_marker} {LeanRV64DExecutable.Functions.zkvm_slot_marker f} {LeanRV64DExecutable.Functions.zkvm_slot_fallback f} {LeanRV64DExecutable.Functions.zkvm_nop_word}"
    return 0
  match args with
  | ["--validate", p, e] => return ← validateCmd false p e
  | ["--check-exec-decodes", p, e] => return ← validateCmd true p e
  | _ => pure ()
  let sample := args.head? == some "--sample-prefix"
  let args := if sample then args.tail else args
  let canary := args.head? == some "--canary"
  let gprs := if canary then Gprs.canary else Gprs.zero
  let args := if canary then args.tail else args
  let (profilePath, elfPath, inputPath, fuelArg) ← match args with
    | [p, e, i, f] => pure (p, e, i, f)
    | [p, e, i] =>
      if sample then
        IO.eprintln "--sample-prefix requires an explicit FUEL"
        return 1
      pure (p, e, i, "50000000")
    | _ => IO.eprintln "usage: zkvm-run [--sample-prefix] [--canary] PROFILE ELF INPUT [FUEL]"; return 1
  let some fuel := fuelArg.toNat?
    | IO.eprintln s!"bad FUEL '{fuelArg}'"; return 1
  try
    let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile profilePath))
    let p ← IO.ofExcept (MemoryProfile.fromJson j)
    if let some m := LeanRV64DExecutable.Functions.zkvm_profile_error p then
      IO.eprintln s!"invalid profile: {m}"
      return (1 : UInt32)
    let elf ← IO.FS.readBinFile elfPath
    let input ← IO.FS.readBinFile inputPath
    if let .error m := validate p elf then
      IO.println s!"REJECT {m}"
      return (2 : UInt32)
    match boot p elf input gprs with
    | .error "input larger than the input region" =>
      IO.println "REJECT input larger than the input region"
      return (2 : UInt32)
    | .error m =>
      IO.eprintln s!"error: {m}"
      return (1 : UInt32)
    | .ok s =>
      let (o, final) := ZkvmRef.runFinal fuel s
      if sample then
        IO.println s!"sample=bounded fuel={fuel} gprs={if canary then "canary" else "zero"}"
      IO.println s!"outcome={outcomeString o.outcome} output={String.join (o.output.map hexByte)} misaligned={misalignedCount final}"
      return (0 : UInt32)
  catch e =>
    IO.eprintln s!"error: {e}"
    return 1
