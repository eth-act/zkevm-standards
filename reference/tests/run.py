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
  <name>.outcome   `unspecified <symbol>` (the guest called an accelerator)
  <name>.misaligned  the misaligned-access count
  <name>.profiles  the memory profiles to run under, `x` and/or `rx` (default: `x`)
  <name>.<profile>.<kind>  overrides <name>.<kind> under that profile

Run from the repository root after scripts/build-lean.sh:
    python3 reference/tests/run.py
"""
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
STUBLIB = REF / "tests" / "stublib"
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


def report(name, ok, detail=""):
    results.append(ok)
    print(f"{'PASS' if ok else 'FAIL'} {name}" + (f": {detail}" if detail and not ok else ""))


def profile_path(profile):
    return REF / "memory-profiles" / f"{profile}.json"


def linker_script(profile, out):
    """Fill stublib/link.ld.in for a profile."""
    prof = json.loads(profile_path(profile).read_text())
    ram = prof["memory"][0]
    subst = {
        "@TEXT_FLAGS@": str({"x": 1, "rx": 5}[prof["exec_perm"]]),
        "@RAM_BASE@": ram["base"],
        "@RAM_END@": hex(int(ram["base"], 16) + int(ram["size"], 16)),
        "@STACK_BASE@": prof["stack"]["base"],
        "@STACK_END@": hex(int(prof["stack"]["base"], 16) + int(prof["stack"]["size"], 16)),
    }
    text = (STUBLIB / "link.ld.in").read_text()
    for key, value in subst.items():
        text = text.replace(key, value)
    out.write_text(text)


def link(src, ld, objs, elf):
    subprocess.run([CC, *CFLAGS, "-T", str(ld), str(src), *map(str, objs), "-o", str(elf)], check=True)


def stub_library(path):
    """One 4-byte label per static-library symbol, as listed by `zkvm-run --list-symbols` (Sail's
    `zkvm_library`). Never executed: the machine performs the host function when the PC reaches
    the symbol. Each label holds `ebreak`, an RV64I instruction, so execute-only segments stay
    decodable (`unimp` is a Zicsr instruction)."""
    symbols = subprocess.run([str(ZKVM_RUN), "--list-symbols"], capture_output=True, text=True,
                             check=True).stdout.split()
    lines = ["  .section .text", "  .balign 4"]
    for s in symbols:
        lines += ["", f"  .weak {s}", f"{s}:", "  ebreak"]
    path.write_text("\n".join(lines) + "\n")


def build():
    BUILD.mkdir(parents=True, exist_ok=True)
    stubs_src = BUILD / "stubs.S"
    stub_library(stubs_src)
    for profile in PROFILES:
        out = BUILD / profile
        out.mkdir(parents=True, exist_ok=True)
        ld = out / "link.ld"
        linker_script(profile, ld)
        stubs = out / "stubs.o"
        subprocess.run([CC, *CFLAGS, "-c", str(stubs_src), "-o", str(stubs)], check=True)
        for src in sorted((REF / "tests" / "guests").glob("*.c")):
            link(src, ld, [stubs], out / f"{src.stem}.elf")


def run_lean(profile, elf, workdir, canary=False, *, fuel=None):
    r = subprocess.run([str(ZKVM_RUN), *(["--canary"] if canary else []), str(profile_path(profile)),
                        str(elf), str(workdir / "input.bin"), *([] if fuel is None else [str(fuel)])],
                       capture_output=True, text=True)
    m = re.fullmatch(r"outcome=(.*) output=([0-9a-f]*) misaligned=(\d+)", r.stdout.strip())
    if r.returncode != 0 or not m:
        return f"error:{r.returncode}:{r.stdout.strip()}{r.stderr.strip()}", b"", None
    return m.group(1), bytes.fromhex(m.group(2)), int(m.group(3))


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
    if len(words) == 2 and words[0] == "unspecified":
        return f"unspecified:{words[1]}"
    raise ValueError(f"bad .outcome contents {text!r}")


def guest_profiles(guest):
    path = GUESTS / f"{guest}.profiles"
    names = path.read_text().split() if path.exists() else ["x"]
    return [f"reference-{p}" for p in names]


def case(guest, profile, *, input_override=None):
    """Run with x1..x31 all zero and again with a canary pattern: both must give the expected
    observation, since the standards leave the initial integer registers unspecified."""
    outcome = expected_outcome(sidecar(guest, profile, "outcome"))
    output = sidecar(guest, profile, "expected") or b""
    mis_text = sidecar(guest, profile, "misaligned")
    misaligned = int(mis_text) if mis_text is not None else None
    elf = BUILD / profile / f"{guest}.elf"
    variant = f"{guest}-{input_override.hex()}" if input_override is not None else guest
    workdir = BUILD / "runs" / profile / variant
    shutil.rmtree(workdir, ignore_errors=True)
    workdir.mkdir(parents=True)
    input_bytes = sidecar(guest, profile, "input") if input_override is None else input_override
    (workdir / "input.bin").write_bytes(input_bytes or b"")
    problems = []
    for canary in (False, True):
        regs = "canary" if canary else "zero"
        got_outcome, got_output, got_mis = run_lean(profile, elf, workdir, canary)
        if (got_outcome, got_output) != (outcome, output):
            problems.append(f"{regs} registers: got {got_outcome} {got_output!r}")
        if misaligned is not None and got_mis != misaligned:
            problems.append(f"{regs} registers: misaligned count {got_mis}, expected {misaligned}")
    report(f"{profile}/{variant} -> {outcome} {output!r}", not problems,
           "; ".join(problems) + f" (expected {outcome} {output!r})")


def phdr_offsets(data):
    phoff = struct.unpack_from("<Q", data, 32)[0]
    phnum = struct.unpack_from("<H", data, 56)[0]
    offs = [phoff + i * 56 for i in range(phnum)]
    return [o for o in offs if struct.unpack_from("<I", data, o)[0] == 1]


def patched(edit):
    data = bytearray((BUILD / "reference-x" / "echo.elf").read_bytes())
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


def rejection(name, elf_bytes, message, profile="reference-x", edit_profile=None):
    workdir = BUILD / "reject" / name
    shutil.rmtree(workdir, ignore_errors=True)
    workdir.mkdir(parents=True)
    elf = workdir / "guest.elf"
    profile_file = profile_path(profile)
    if edit_profile is not None:
        contents = json.loads(profile_file.read_text())
        edit_profile(contents)
        profile_file = workdir / "profile.json"
        profile_file.write_text(json.dumps(contents))
    elf.write_bytes(elf_bytes)
    (workdir / "input.bin").write_bytes(ECHO_INPUT)
    want = f"REJECT {message}"
    r = subprocess.run([str(ZKVM_RUN), str(profile_file), str(elf), str(workdir / "input.bin")],
                       capture_output=True, text=True)
    ok = r.returncode == 2 and r.stdout.strip() == want
    report(f"reject {name} -> {want}", ok, f"exit {r.returncode} printed {r.stdout.strip()!r}{r.stderr.strip()!r}")


def accepted(name, elf_bytes, outcome, output, profile="reference-x", *, fuel=None):
    """A patched ELF the loader must accept, with its expected observation."""
    workdir = BUILD / "accept" / name
    shutil.rmtree(workdir, ignore_errors=True)
    workdir.mkdir(parents=True)
    elf = workdir / "guest.elf"
    elf.write_bytes(elf_bytes)
    (workdir / "input.bin").write_bytes(ECHO_INPUT)
    got_outcome, got_output, _ = run_lean(profile, elf, workdir, fuel=fuel)
    report(f"accept {name} -> {outcome} {output!r}", (got_outcome, got_output) == (outcome, output),
           f"got {got_outcome} {got_output!r}")


def missing_symbol_elf():
    """exit3.c linked against a library that defines only `_start`."""
    workdir = BUILD / "reject" / "missing-symbol-build"
    workdir.mkdir(parents=True, exist_ok=True)
    stub = workdir / "start_only.S"
    stub.write_text("  .section .text\n  .balign 4\n  .globl _start\n_start:\n  unimp\n")
    obj = workdir / "start_only.o"
    subprocess.run([CC, *CFLAGS, "-c", str(stub), "-o", str(obj)], check=True)
    elf = workdir / "exit3.elf"
    link(REF / "tests" / "guests" / "exit3.c", BUILD / "reference-x" / "link.ld", [obj], elf)
    return elf.read_bytes()


def exec_decodes(profile, elf):
    """`zkvm-run --check-exec-decodes` accepts an ELF whose execute-only segment holds only
    instructions."""
    r = subprocess.run([str(ZKVM_RUN), "--check-exec-decodes", str(profile_path(profile)), str(elf)],
                       capture_output=True, text=True)
    report(f"check-exec-decodes {profile}/{elf.name} -> OK", r.returncode == 0 and r.stdout.strip() == "OK",
           f"exit {r.returncode} printed {r.stdout.strip()!r}{r.stderr.strip()!r}")


def address_space_endpoints():
    """Run an ELF whose final BSS byte is 2**64 - 1, then extend it one byte past the top."""
    workdir = BUILD / "address-space"
    workdir.mkdir(parents=True, exist_ok=True)
    stubs_src, stubs, ld = (workdir / name for name in ("stubs.S", "stubs.o", "link.ld"))
    stub_library(stubs_src)
    linker_script("reference-x", ld)
    subprocess.run([CC, *CFLAGS, "-c", str(stubs_src), "-o", str(stubs)], check=True)
    elf = workdir / "guest.elf"
    link(STUBLIB / "address-space.c", ld, [stubs], elf)

    top = 1 << 64
    data = bytearray(elf.read_bytes())
    rw = phdr_offsets(data)[2]  # The template's data PT_LOAD, empty in this guest.
    # ELF64 PT_LOAD: append one file byte followed by three zero-filled bytes.
    data.extend(b"\0" * (-len(data) % 4))
    struct.pack_into("<IIQQQQQQ", data, rw, 1, 6, len(data), top - 4, 0, 1, 4, 4)
    data.append(0xA5)
    elf.write_bytes(data)
    overrun = workdir / "overrun.elf"
    struct.pack_into("<Q", data, rw + 40, 5)
    overrun.write_bytes(data)

    profile = json.loads(profile_path("reference-x").read_text())
    profile["address_space"]["size"] = hex(top)
    profile["memory"].append({"base": hex(top - 4096), "size": hex(4096)})
    full = workdir / "full.json"
    full.write_text(json.dumps(profile))
    profile["memory"][-1]["size"] = hex(4097)
    invalid = workdir / "invalid.json"
    invalid.write_text(json.dumps(profile))
    input_path = workdir / "input.bin"
    input_path.write_bytes(b"")

    def check(name, prof, binary, code, stdout, *flags):
        r = subprocess.run([str(ZKVM_RUN), *flags, str(prof), str(binary), str(input_path), "1000"],
                           capture_output=True, text=True)
        report(name, (r.returncode, r.stdout.strip()) == (code, stdout),
               f"exit {r.returncode} printed {r.stdout.strip()!r}{r.stderr.strip()!r}")

    success = "outcome=success output= misaligned=0"
    check("address-space last byte", full, elf, 0, success)
    check("address-space last byte with canaries", full, elf, 0, success, "--canary")
    check("address-space PT_LOAD overrun", full, overrun, 2,
          "REJECT segment 0xfffffffffffffffc: outside the addressable space")
    check("address-space profile range overrun", invalid, elf, 2, "REJECT invalid profile address bounds")


def check_native_validation(name, data, expected, profile):
    directory = BUILD / "native-validation"
    directory.mkdir(parents=True, exist_ok=True)
    elf = directory / f"{profile}-{name}.elf"
    elf.write_bytes(data)
    result = subprocess.run([str(ZKVM_RUN), "--validate", str(profile_path(profile)), str(elf)],
                            capture_output=True, text=True)
    status = 0 if expected == "OK" else 2
    report(f"native validation {profile}/{name} -> {expected}",
           result.returncode == status and result.stdout.strip() == expected,
           f"exit {result.returncode} printed {result.stdout.strip()!r}{result.stderr.strip()!r}")


def elf_image_cases():
    for profile in PROFILES:
        original = (BUILD / profile / "echo.elf").read_bytes()
        loads = phdr_offsets(original)
        phoff, = struct.unpack_from("<Q", original, 32)
        phnum, = struct.unpack_from("<H", original, 56)
        table_end = phoff + phnum * 56
        last_payload_end, last_vaddr = max(
            (struct.unpack_from("<Q", original, offset + 8)[0] +
             struct.unpack_from("<Q", original, offset + 32)[0],
             struct.unpack_from("<Q", original, offset + 16)[0])
            for offset in loads)
        payload_end = max(table_end, last_payload_end)

        # These remain valid ELF layouts, but native execution requires symbol bindings.
        stripped = bytearray(original[:payload_end])
        struct.pack_into("<Q", stripped, 40, 0)  # e_shoff
        struct.pack_into("<HHH", stripped, 58, 0, 0, 0)  # e_shentsize, e_shnum, e_shstrndx
        check_native_validation("stripped-to-payload", stripped, "REJECT missing symbol _start", profile)
        check_native_validation("stripped-with-unmapped-tail", stripped + b"\x8a\x00\xff",
                                "REJECT missing symbol _start", profile)
        rejection(f"{profile}-stripped-boot", stripped, "missing symbol _start", profile)
        check_native_validation("unmapped-tail-with-symbols", original + b"\x8a\x00\xff", "OK", profile)
        check_native_validation("truncated-table", stripped[:table_end - 1],
                                "REJECT program headers outside the file", profile)
        check_native_validation("truncated-payload", stripped[:last_payload_end - 1],
                                f"REJECT segment {last_vaddr:#x}: file data outside the file", profile)

        # Reverse only PT_LOAD records; the section-backed host bindings stay intact.
        swapped = bytearray(original)
        for dst, src in zip(loads, reversed(loads)):
            swapped[dst:dst + 56] = original[src:src + 56]
        accepted(f"{profile}-permuted-loads", swapped, "success", b"len=10;mvkz olleh", profile)


def same_page_order():
    # Byte-disjoint loads with different permissions cannot share a mapped page
    # under the native layout, regardless of program-header order.
    base = 0x80000000
    header = struct.pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01",
                         2, 243, 1, base + 4, 64, 0, 0, 64, 56, 2, 0, 0, 0)
    phdr = "<IIQQQQQQ"
    payload = len(header) + 2 * struct.calcsize(phdr)
    data = struct.pack(phdr, 1, 4, payload, base, base, 4, 4, 4)
    text = struct.pack(phdr, 1, 1, payload + 4, base + 4, base + 4, 4, 4, 4)
    words = struct.pack("<II", 0x10203040, 0x0000006f)  # data; jal x0, 0
    message = "page 0x80000000 shared by segments with different permissions"
    rejection("same-page-text-first", header + text + data + words, message)
    rejection("same-page-data-first", header + data + text + words, message)


def run_boundaries():
    """Witness terminal stability and the two non-terminal results in the run proofs."""
    profile = "reference-x"
    artifacts = BUILD / profile
    workdir = BUILD / "runs" / "run-boundaries"
    workdir.mkdir(parents=True, exist_ok=True)
    (workdir / "input.bin").write_bytes(b"")
    unwritten = workdir / "unwritten-stack.elf"
    link(REF / "tests" / "run" / "unwritten-stack.S", artifacts / "link.ld",
         [artifacts / "stubs.o"], unwritten)
    stack = json.loads(profile_path(profile).read_text())["stack"]
    unwritten_addr = int(stack["base"], 0) + int(stack["size"], 0) - 8
    for canary in (False, True):
        regs = "canary" if canary else "zero"
        for elf, fuel, outcome in (
            (artifacts / "exit3.elf", 0, "lean_out_of_fuel"),
            (artifacts / "exit3.elf", 8, "failure:3"),
            (artifacts / "exit3.elf", 32, "failure:3"),
            (unwritten, 8, f"stuck:{unwritten_addr} Out of Memory Range"),
        ):
            got = run_lean(profile, elf, workdir, canary, fuel=fuel)
            report(f"{profile}/{elf.stem} fuel={fuel} {regs} -> {outcome}",
                   got == (outcome, b"", 0), f"got {got!r}")


def main():
    build()

    for src in sorted(GUESTS.glob("*.c")):
        for profile in guest_profiles(src.stem):
            case(src.stem, profile)
    for profile in guest_profiles("misaligned_targets"):
        # Empty input selects BEQ; the remaining selectors take the other
        # five branch conditions, JAL, and JALR with pre-mask residue 3.
        for selector in b"1234567":
            case("misaligned_targets", profile, input_override=bytes([selector]))
    run_boundaries()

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
    clean_elf = (BUILD / "reference-x" / "echo.elf").read_bytes()
    rejection("mapped-null-page", clean_elf, "null page is mapped",
              edit_profile=lambda p: p["memory"].append({"base": "0x0", "size": "0x1000"}))
    rejection("mapped-stack-guard", clean_elf, "stack guard page is mapped",
              edit_profile=lambda p: p["memory"].append({
                  "base": hex(int(p["stack"]["base"], 16) - 0x1000), "size": "0x1000"}))
    rejection("partly-mapped-stack-guard", clean_elf, "stack guard page is mapped",
              edit_profile=lambda p: p["stack"].update(base="0x88001800"))
    rejection("rx-under-x", (BUILD / "reference-rx" / "echo.elf").read_bytes(),
              "segment 0x80000000: executable flags do not match profile")
    rejection("overlap", patched(both(phdr_field(2, 16, "<Q", lambda v: 0x80000000),
                                      phdr_field(2, 24, "<Q", lambda v: 0x80000000))),
              "segments 0x80000000 and 0x80000000 overlap")
    rejection("outside", patched(both(phdr_field(0, 16, "<Q", lambda v: 0x200000000),
                                      phdr_field(0, 24, "<Q", lambda v: 0x200000000))),
              "segment 0x200000000: outside the addressable space")
    rejection("segment-in-input", patched(both(phdr_field(2, 16, "<Q", lambda v: 0x40000000),
                                               phdr_field(2, 24, "<Q", lambda v: 0x40000000))),
              "segment page 0x40000000 outside memory")
    rejection("missing-symbol", missing_symbol_elf(), "missing symbol read_input")
    address_space_endpoints()
    exec_decodes("reference-x", BUILD / "reference-x" / "echo.elf")
    elf_image_cases()
    same_page_order()

    passed = sum(results)
    failed = len(results) - passed
    print(f"passed {passed}, failed {failed}")
    sys.exit(0 if failed == 0 else 1)


if __name__ == "__main__":
    main()
