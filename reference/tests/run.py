#!/usr/bin/env python3
"""Tests of the Lean reference: each guest must produce its expected observation, and
zkvm-run must reject malformed ELFs with the exact loader message.

Each guest `guests/<name>.c` has its expectations in sidecar files, in zkevm-test-monitor's
format (https://github.com/eth-act/zkevm-test-monitor/tree/main/tests/eth-act-standards):
  <name>.input     the private input (default: empty)
  <name>.expected  the public output (default: empty)
  <name>.outcome   `fail` (a fault: abnormal termination without an error code) or `fail <code>`
                   (main returned <code>); default: successful termination
and, for the reference only:
  <name>.misaligned  the misaligned-access count
  <name>.profiles  the memory profiles to run under, `x` and/or `rx` (default: `x`)
  <name>.<profile>.<kind>  overrides <name>.<kind> under that profile

Run from the repository root after scripts/build-lean.sh:
    python3 reference/tests/run.py
"""
import argparse
import json
import pathlib
import re
import shutil
import struct
import subprocess
import sys


ROOT = pathlib.Path.cwd()
REF = ROOT / "reference"
BUILD = REF / "build" / "tests"
ZKVM_RUN = REF / "lean" / ".lake" / "build" / "bin" / "zkvm-run"
PROFILES = ["reference-x", "reference-rx"]
CC = "riscv64-unknown-elf-gcc"
CFLAGS = [
    "-march=rv64im_zicclsm", "-mabi=lp64", "-mcmodel=medany", "-O2", "-ffreestanding",
    "-fno-builtin", "-fno-jump-tables", "-nostdlib",
    "-I", str(ROOT / "standards" / "io-interface"),
    "-I", str(ROOT / "standards" / "c-interface-accelerators"),
]
GUESTS = REF / "tests" / "guests"
ECHO_INPUT = (GUESTS / "echo.input").read_bytes()

results = []
compare_runner = None


def report(name, ok, detail=""):
    results.append(ok)
    print(f"{'PASS' if ok else 'FAIL'} {name}" + (f": {detail}" if detail and not ok else ""))


def profile_path(profile):
    return profile if isinstance(profile, pathlib.Path) else REF / "memory-profiles" / f"{profile}.json"


def link(src, ld, archive, elf):
    subprocess.run([CC, *CFLAGS, "-T", str(ld), str(src), str(archive), "-o", str(elf)], check=True)


def build():
    for profile in PROFILES:
        out = BUILD / profile
        subprocess.run([sys.executable, str(REF / "scripts/build-ref-library.py"),
                        str(profile_path(profile)), str(out)], check=True)
        for src in sorted(GUESTS.glob("*.c")):
            link(src, out / "link.ld", out / "libzkvm_reference.a", out / f"{src.stem}.elf")


def run_backend(runner, profile, elf, workdir, canary=False, fuel=None):
    args = [str(runner), *(["--canary"] if canary else []), str(profile_path(profile)),
            str(elf), str(workdir / "input.bin")]
    if fuel is not None:
        args.append(str(fuel))
    r = subprocess.run(args, capture_output=True, text=True)
    m = re.fullmatch(r"outcome=(.*) output=([0-9a-f]*) misaligned=(\d+)", r.stdout.strip())
    if r.returncode != 0 or not m:
        return f"error:{r.returncode}:{r.stdout.strip()}{r.stderr.strip()}", b"", None
    return m.group(1), bytes.fromhex(m.group(2)), int(m.group(3))


def portable_observation(result):
    outcome, output, misaligned = result
    if outcome.startswith("stuck:"):
        outcome = "stuck"
    return outcome, output if outcome == "success" else b"", misaligned


def run_lean(profile, elf, workdir, canary=False, fuel=None):
    reference = run_backend(ZKVM_RUN, profile, elf, workdir, canary, fuel)
    if compare_runner is not None:
        other = run_backend(compare_runner, profile, elf, workdir, canary, fuel)
        report(f"differential {profile}/{elf.stem} canary={canary} fuel={fuel}",
               portable_observation(reference) == portable_observation(other),
               f"Lean {reference!r}, C {other!r}")
    return reference


def compare_cli(args, reference, description):
    if compare_runner is None:
        return
    other = subprocess.run([str(compare_runner), *args], capture_output=True, text=True)
    reference_status = reference.stdout.split(maxsplit=1)[:1]
    other_status = other.stdout.split(maxsplit=1)[:1]
    if reference_status == ["UNDECODABLE"]:
        reference_status = reference.stdout.split()
        other_status = other.stdout.split()
    report(f"differential {description}", (reference.returncode, reference_status) ==
           (other.returncode, other_status),
           f"Lean {reference.returncode} {reference.stdout!r}, C {other.returncode} {other.stdout!r} {other.stderr!r}")


def sidecar(guest, profile, kind):
    """The bytes of guests/<guest>.<profile>.<kind>, else guests/<guest>.<kind>, else None."""
    short = profile.removeprefix("reference-")
    for path in (GUESTS / f"{guest}.{short}.{kind}", GUESTS / f"{guest}.{kind}"):
        if path.exists():
            return path.read_bytes()
    return None


def expected_outcome(text):
    """zkvm-run's outcome string for an `.outcome` file's contents (None: success)."""
    if text is None:
        return "success"
    words = text.decode().split()
    if words == ["fail"]:
        return "fault"
    if len(words) == 2 and words[0] == "fail":
        return f"failure:{int(words[1])}"
    raise ValueError(f"bad .outcome contents {text!r}")


def guest_profiles(guest):
    path = GUESTS / f"{guest}.profiles"
    names = path.read_text().split() if path.exists() else ["x"]
    return [f"reference-{p}" for p in names]


def case(guest, profile):
    """Run with x1..x31 all zero and again with a canary pattern: both must give the expected
    observation, since the standards leave the initial integer registers unspecified."""
    outcome = expected_outcome(sidecar(guest, profile, "outcome"))
    output = sidecar(guest, profile, "expected") or b""
    mis_text = sidecar(guest, profile, "misaligned")
    misaligned = int(mis_text) if mis_text is not None else None
    elf = BUILD / profile / f"{guest}.elf"
    workdir = BUILD / "runs" / profile / guest
    shutil.rmtree(workdir, ignore_errors=True)
    workdir.mkdir(parents=True)
    (workdir / "input.bin").write_bytes(sidecar(guest, profile, "input") or b"")
    problems = []
    for canary in (False, True):
        regs = "canary" if canary else "zero"
        got_outcome, got_output, got_mis = run_lean(profile, elf, workdir, canary)
        if (got_outcome, got_output) != (outcome, output):
            problems.append(f"{regs} registers: got {got_outcome} {got_output!r}")
        if misaligned is not None and got_mis != misaligned:
            problems.append(f"{regs} registers: misaligned count {got_mis}, expected {misaligned}")
    report(f"{profile}/{guest} -> {outcome} {output!r}", not problems,
           "; ".join(problems) + f" (expected {outcome} {output!r})")


def phdr_offsets(data):
    phoff = struct.unpack_from("<Q", data, 32)[0]
    phnum = struct.unpack_from("<H", data, 56)[0]
    offs = [phoff + i * 56 for i in range(phnum)]
    return [o for o in offs if struct.unpack_from("<I", data, o)[0] == 1]


def patched(edit, profile="reference-x", guest="echo"):
    data = bytearray((BUILD / profile / f"{guest}.elf").read_bytes())
    edit(data, phdr_offsets(data))
    return bytes(data)


def put(fmt, off, value):
    return lambda d, _: struct.pack_into(fmt, d, off, value)


def phdr_field(index, field_off, fmt, fn):
    def edit(d, loads):
        o = loads[index] + field_off
        struct.pack_into(fmt, d, o, fn(struct.unpack_from(fmt, d, o)[0]))
    return edit


def both(*edits):
    def edit(d, loads):
        for e in edits:
            e(d, loads)
    return edit


def rejection(name, elf_bytes, message, profile="reference-x"):
    workdir = BUILD / "reject" / name
    shutil.rmtree(workdir, ignore_errors=True)
    workdir.mkdir(parents=True)
    elf = workdir / "guest.elf"
    elf.write_bytes(elf_bytes)
    (workdir / "input.bin").write_bytes(ECHO_INPUT)
    want = f"REJECT {message}"
    args = [str(profile_path(profile)), str(elf), str(workdir / "input.bin")]
    r = subprocess.run([str(ZKVM_RUN), *args], capture_output=True, text=True)
    compare_cli(args, r, f"rejection {name}")
    ok = r.returncode == 2 and r.stdout.strip() == want
    report(f"reject {name} -> {want}", ok, f"exit {r.returncode} printed {r.stdout.strip()!r}{r.stderr.strip()!r}")


def validation(name, elf_bytes, expect, profile="reference-x"):
    workdir = BUILD / "validate" / name
    workdir.mkdir(parents=True, exist_ok=True)
    elf = workdir / "guest.elf"
    elf.write_bytes(elf_bytes)
    args = ["--validate", str(profile_path(profile)), str(elf)]
    r = subprocess.run([str(ZKVM_RUN), *args], capture_output=True, text=True)
    compare_cli(args, r, f"validation {name}")
    report(f"validate {name}", (r.returncode, r.stdout.strip()) == expect,
           f"exit {r.returncode} printed {r.stdout.strip()!r}{r.stderr.strip()!r}")


def accepted(name, elf_bytes, outcome, output, profile="reference-x", private_input=ECHO_INPUT):
    """A patched ELF the loader must accept, with its expected observation."""
    workdir = BUILD / "accept" / name
    shutil.rmtree(workdir, ignore_errors=True)
    workdir.mkdir(parents=True)
    elf = workdir / "guest.elf"
    elf.write_bytes(elf_bytes)
    (workdir / "input.bin").write_bytes(private_input)
    got_outcome, got_output, _ = run_lean(profile, elf, workdir)
    report(f"accept {name} -> {outcome} {output!r}", (got_outcome, got_output) == (outcome, output),
           f"got {got_outcome} {got_output!r}")


def check_slots(profile):
    elf = BUILD / profile / "echo.elf"
    data = elf.read_bytes()
    raw = subprocess.check_output([str(ZKVM_RUN), "--list-slots"], text=True)
    slots = [(int(number), symbol, tuple(map(int, words)))
             for number, symbol, *words in map(str.split, raw.splitlines())]
    base = int(json.loads(profile_path(profile).read_text())["memory"][0]["base"], 16)
    host = phdr_offsets(data)[0]
    flags = struct.unpack_from("<I", data, host + 4)[0]
    off, virtual, _, file_size, mem_size = struct.unpack_from("<QQQQQ", data, host + 8)
    problems = []
    if (virtual, file_size, mem_size) != (base, 16 * len(slots), 16 * len(slots)):
        problems.append("host slots do not occupy their own compact PT_LOAD")
    if flags != {"reference-x": 1, "reference-rx": 5}[profile]:
        problems.append(f"wrong execute flags {flags}")
    for number, symbol, words in slots:
        actual = struct.unpack_from("<IIII", data, off + 16 * number)
        if actual != words:
            problems.append(f"{symbol}: {actual!r} != {words!r}")
    report(f"{profile}/ABI slots match compiled Sail", not problems, ", ".join(problems))
    table = subprocess.check_output(["riscv64-unknown-elf-nm", "-P", str(elf)], text=True)
    symbols = {name: int(addr, 16) for name, _, addr, *_ in map(str.split, table.splitlines())}
    stack = json.loads(profile_path(profile).read_text())["stack"]
    bounds = (int(stack["base"], 16), int(stack["base"], 16) + int(stack["size"], 16))
    report(f"{profile}/linked stack symbols match profile",
           (symbols.get("_stack_bottom"), symbols.get("_stack_top")) == bounds)


def exec_decodes(profile, elf):
    """`zkvm-run --check-exec-decodes` accepts an ELF whose execute-only segment holds only
    instructions."""
    args = ["--check-exec-decodes", str(profile_path(profile)), str(elf)]
    r = subprocess.run([str(ZKVM_RUN), *args], capture_output=True, text=True)
    compare_cli(args, r, f"decode validation {elf.name}")
    report(f"check-exec-decodes {profile}/{elf.name} -> OK", r.returncode == 0 and r.stdout.strip() == "OK",
           f"exit {r.returncode} printed {r.stdout.strip()!r}{r.stderr.strip()!r}")


def main():
    global compare_runner
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", type=pathlib.Path, help="compare a second executable on the same fixtures")
    args = parser.parse_args()
    if args.compare is not None:
        compare_runner = args.compare.resolve()
        if not compare_runner.is_file():
            parser.error(f"comparison executable does not exist: {compare_runner}")
    build()

    for src in sorted(GUESTS.glob("*.c")):
        for profile in guest_profiles(src.stem):
            case(src.stem, profile)

    rejection("bad-magic", patched(put("<B", 0, 0)), "bad magic")
    rejection("class32", patched(put("<B", 4, 1)), "class is not ELFCLASS64")
    rejection("machine", patched(put("<H", 18, 0x3e)), "e_machine is not EM_RISCV")
    rejection("etype", patched(put("<H", 16, 3)), "e_type is not ET_EXEC")
    rejection("entry", patched(lambda d, _: struct.pack_into(
        "<Q", d, 24, struct.unpack_from("<Q", d, 24)[0] + 2)), "e_entry not 4-byte aligned")
    # The image is placed at p_vaddr; the ELF standard has no p_paddr check.
    accepted("paddr", patched(phdr_field(0, 24, "<Q", lambda v: v + 0x1000)),
             "success", b"len=10;mvkz olleh")
    rejection("wx", patched(phdr_field(0, 4, "<I", lambda v: 7)),
              "segment 0x80000000: W^X violated")
    rejection("rx-under-x", (BUILD / "reference-rx" / "echo.elf").read_bytes(),
              "segment 0x80000000: executable flags do not match profile")
    rejection("overlap", patched(both(phdr_field(3, 16, "<Q", lambda v: 0x80000000),
                                      phdr_field(3, 24, "<Q", lambda v: 0x80000000))),
              "segments 0x80000000 and 0x80000000 overlap")
    rejection("outside", patched(both(phdr_field(0, 16, "<Q", lambda v: 0x200000000),
                                      phdr_field(0, 24, "<Q", lambda v: 0x200000000))),
              "segment 0x200000000: outside the addressable space")
    rejection("segment-in-input", patched(both(phdr_field(3, 16, "<Q", lambda v: 0x40000000),
                                               phdr_field(3, 24, "<Q", lambda v: 0x40000000))),
              "segment 0x40000000 outside loadable memory")
    # Use page-sharing PT_LOADs with exact nonoverlapping byte ranges. Validation need not
    # relocate this fixture's linked code or prove that its instructions will use the moved data.
    def share_text_page(data, loads):
        text = loads[1]
        target = loads[3]
        base = struct.unpack_from("<Q", data, text + 16)[0]
        size = struct.unpack_from("<Q", data, text + 40)[0]
        start = base + ((size + 3) & ~3) + 1
        assert start < base + 4096
        struct.pack_into("<Q", data, target + 16, start)

    validation("unaligned-data-in-text-page", patched(share_text_page), (0, "OK"))
    # Admit a profile with RAM starting inside the null guard, but never install
    # those bytes. A segment beginning there cannot load even when it ends past it.
    null_profile = BUILD / "ram-overlapping-null-guard.json"
    profile = json.loads(profile_path("reference-x").read_text())
    profile["address_space"] = {"base": "0x400", "size": "0xfffffc00"}
    profile["memory"].append({"base": "0x400", "size": "0x4000"})
    null_profile.write_text(json.dumps(profile))
    def relocate_empty_loads(data, loads):
        for header in loads:
            if struct.unpack_from("<Q", data, header + 40)[0] == 0:
                struct.pack_into("<Q", data, header + 16, 0x1000)

    validation("ram-overlapping-null-guard", patched(relocate_empty_loads), (0, "OK"), null_profile)
    validation("load-crosses-null-guard", patched(both(relocate_empty_loads, both(
        phdr_field(3, 16, "<Q", lambda _: 0x800),
        phdr_field(3, 40, "<Q", lambda n: max(n, 4096))))),
        (2, "REJECT segment 0x800 outside loadable memory"), null_profile)
    stack_profile = BUILD / "unaligned-stack.json"
    profile = json.loads(profile_path("reference-x").read_text())
    profile["stack"]["base"] = "0x88001010"
    profile["memory"][0]["size"] = "0x9000000"
    stack_profile.write_text(json.dumps(profile))
    validation("unaligned-stack-profile", patched(lambda *_: None), (0, "OK"), stack_profile)
    validation("unaligned-stack-guard-is-carved",
               patched(phdr_field(3, 16, "<Q", lambda _: 0x88001008)),
               (2, "REJECT segment 0x88001008 outside loadable memory"), stack_profile)
    rejection("unaligned-executable-segment", patched(phdr_field(0, 16, "<Q", lambda v: v + 1)),
              "segment 0x80000001: p_vaddr not 4-byte aligned")
    clear_sections = both(put("<Q", 40, 0), put("<H", 58, 0), put("<H", 60, 0), put("<H", 62, 0))
    alter_sections = both(put("<Q", 40, 0xffffffffffffffff), put("<H", 60, 0xffff))

    def reverse_load_headers(data, loads):
        headers = [data[offset:offset + 56] for offset in loads]
        for offset, header in zip(loads, reversed(headers), strict=True):
            data[offset:offset + 56] = header

    for profile in PROFILES:
        check_slots(profile)
        for label, edit in [("stripped", clear_sections), ("altered-sections", alter_sections),
                            ("reordered-loads", reverse_load_headers)]:
            accepted(f"{profile}/{label}", patched(edit, profile), "success", b"len=10;mvkz olleh", profile)
        accepted(f"{profile}/stripped-runtime", patched(clear_sections, profile, "constructors"),
                 "failure:37", b"PABMba", profile, private_input=b"")
    # The eight initialized data bytes span a read-only and a read-write
    # PT_LOAD. The address is 4 mod 8, so one misaligned load crosses the seam.
    fixtures = REF / "tests" / "stublib"
    for name, option, expected in [
        ("read-crosses-permission-seam", [], "success"),
        ("write-to-executable-bytes", ["-DTRY_WRITE_CODE"], "fault"),
        ("execute-in-readable-data", ["-DTRY_EXEC_DATA"], "fault"),
    ]:
        seam = BUILD / "reference-rx" / f"{name}.elf"
        subprocess.run([CC, *CFLAGS, *option, "-T", str(fixtures / "seam.ld"), str(fixtures / "seam.S"),
                        str(BUILD / "reference-rx" / "host-slots.o"), "-o", str(seam)], check=True)
        accepted(name, seam.read_bytes(), expected, b"", "reference-rx")
    # LTO must leave a native call to the strong, always-linked slot.
    objects = BUILD / "reference-x"
    lto = objects / "lto.elf"
    subprocess.run([CC, *CFLAGS, "-flto", "-Wl,--no-relax", "-T", str(objects / "link.ld"),
                    str(fixtures / "lto.c"), str(objects / "libzkvm_reference.a"), "-o", str(lto)],
                   check=True)
    listing = subprocess.check_output(["riscv64-unknown-elf-objdump", "-d", lto], text=True)
    symbols = subprocess.check_output(["riscv64-unknown-elf-nm", lto], text=True)
    report("GNU LTO retains a call to the strong memcpy slot",
           re.search(r"\bjalr\b.*<memcpy>", listing) is not None and
           re.search(r"(?m)^[0-9a-f]+ T memcpy$", symbols) is not None)
    accepted("lto-strong-memcpy", lto.read_bytes(), "success", b"", "reference-x")
    exec_decodes("reference-x", BUILD / "reference-x" / "echo.elf")
    outcome, _, _ = run_lean("reference-x", BUILD / "reference-x" / "echo.elf",
                              BUILD / "runs" / "reference-x" / "echo", fuel=0)
    report("zero fuel reports a budget limit", outcome == "lean_out_of_fuel", outcome)
    sample = ["--sample-prefix", "--canary", str(profile_path("reference-x")),
              str(BUILD / "reference-x" / "echo.elf"),
              str(BUILD / "runs" / "reference-x" / "echo" / "input.bin"), "0"]
    observed = subprocess.run([str(ZKVM_RUN), *sample], capture_output=True, text=True)
    compare_cli(sample, observed, "bounded sample")
    report("bounded sample labels its budget and initial registers",
           observed.returncode == 0 and observed.stdout.splitlines() == [
               "sample=bounded fuel=0 gprs=canary", "outcome=lean_out_of_fuel output= misaligned=0"],
           observed.stdout + observed.stderr)

    passed = sum(results)
    failed = len(results) - passed
    print(f"passed {passed}, failed {failed}")
    sys.exit(0 if failed == 0 else 1)


if __name__ == "__main__":
    main()
