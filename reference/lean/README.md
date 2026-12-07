# Lean reference

Package `zkvm-ref`, depending on the Lean model generated from Sail
(`../build/lean/Lean_RV64D_executable`, see `../scripts/build-lean.sh`). The platform, including the
loader, host-function semantics and machine initialisation, is Sail (`../sail`); this package
decodes input files, runs the step, and holds the statements and executable interfaces. See
[`../README.md`](../README.md) for the placement rule.

| Module                       | Contents                                                     |
| ---------------------------- | ------------------------------------------------------------ |
| `ZkvmRef/MemoryProfile.lean` | decodes `../memory-profiles/*.json` into Sail's              |
|                              | `zkvm_memory_profile` (with Lean's `Lean.Data.Json`)         |
| `ZkvmRef/Machine.lean`       | machine state `MState`, `runM`, initial integer registers    |
|                              | `Gprs` (`zero`, `canary`), `initial`, accessors (`haltOf`,   |
|                              | `output`, `misalignedCount`, `hostTable`, `pmaRegions`, …),  |
|                              | `InRange`                                                    |
| `ZkvmRef/Loader.lean`        | passes file bytes to the Sail loader: `validate` (Sail's     |
|                              | `zkvm_validate`), `install` and `provideInput` (Sail's       |
|                              | `zkvm_install` and `zkvm_provide_input`), `load`, `boot`     |
| `ZkvmRef/Run.lean`           | `step` (Sail's `zkvm_step`), `runFinal`, `run`, `Outcome`    |
|                              | (including `leanOutOfFuel`, which is not a standard          |
|                              | outcome), `Observation`, `Terminal`                          |
| `ZkvmRef/StaticLibrary.lean` | vocabulary for library statements: `Exports`, required and   |
|                              | optional exports, `stepN`, `CallReturns`, psABI callee-saved |
|                              | registers, `Readable`/`Writable`, `AtEntry`, `native`        |
| `ZkvmRef/LoaderSpec.lean`    | statements about the reference loader: `SegmentsLoaded`,     |
|                              | `PcAtEntry`, `GuardsUnmapped`, `WXRespected`,                |
|                              | `ExecMatchesProfile`, `LoaderCorrect`                        |
| `ZkvmRef/Compliance.lean`    | component predicates, including `LoaderConforms` (model    |
|                              | agreement), `HaltsFrom`, `Halts`, `NeverStuck`, `Type1Sound`, |
|                              | `Type2Sound`, `StaticLibraryConforms`, `ImplementsHost`      |
| `Main/ElfCheck.lean`         | external `sail-elf-check`: loader and decode observations   |
| `Main/Termination.lean`      | internal `sail-termination-check`: finite guest witnesses   |

`ZkvmRef.Proofs` builds the current terminal-stability, terminal-uniqueness,
loader-acceptance bridge, and reachable-state progress implications. Run
`lake env lean AuditProofs.lean` to check their axiom dependencies against
the documented Lean kernel allowlist. The guest progress implication requires
an invariant and a proof of progress for its running states.

`sail-termination-check [--canary] PROFILE ELF INPUT [FUEL]` (default fuel 50000000 steps)
boots a fixture and prints `outcome=<success|failure:N|fault|lean_out_of_fuel|stuck:MSG>
output=<hex> misaligned=<N>` (exit 0). The loader can refuse the artifact or oversized
input with `REJECT <message>` (exit 2); other errors exit 1. `--canary` selects a distinct
nonzero initial pattern instead of all zero registers. `--sample-prefix` requires explicit
fuel and prints the budget and register sample before the outcome line. `lean_out_of_fuel`
and `stuck:*` are model observations, not guest faults.

`sail-elf-check --validate PROFILE ELF` reports `OK` (exit 0) or `REJECT <message>` (exit 2)
without booting. `sail-elf-check --check-exec-decodes PROFILE ELF` also reports the first
undecodable word in a file-backed execute-only segment as `UNDECODABLE 0x<address>` (exit 3).
Argument, profile, I/O and model errors exit 1. Neither command establishes prose compliance.

Build with `../scripts/build-lean.sh`, or `lake build` here once the model is generated.
