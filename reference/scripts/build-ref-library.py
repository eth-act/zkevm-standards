#!/usr/bin/env python3
"""Build the reference-only RV64IM ABI archive and linker script for a profile."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess

REF = Path(__file__).resolve().parents[1]
SLOT_SIZE = 16
ABI_MARKER = 0x5A200013
RET = 0x00008067
EBREAK = 0x00100073
NOP = 0x00000013


def slots():
    source = (REF / "sail/zkvm/zkvm_host.sail").read_text()
    entries = [(int(number), symbol) for number, symbol in re.findall(
        r'^\s*struct \{ slot = (\d+), symbol = "(\w+)", kind = ZKVM_\w+, required = (?:true|false) \},?$',
        source,
        re.M,
    )]
    if [number for number, _ in entries] != list(range(len(entries))):
        raise ValueError("host slots must be listed in order from slot zero")
    if len({symbol for _, symbol in entries}) != len(entries):
        raise ValueError("duplicate host slot symbol")
    if sum(symbol == "__zkvm_ref_exit" for _, symbol in entries) != 1:
        raise ValueError("expected one reference exit slot")
    if SLOT_SIZE * len(entries) > 4096:
        raise ValueError("host slots exceed the linker reservation")
    return entries


def slot_words(number, symbol):
    return (ABI_MARKER, (number << 20) | NOP,
            EBREAK if symbol == "__zkvm_ref_exit" else RET, NOP)


def write_assembly(path, entries):
    lines = ['.section .text.zkvm_host,"ax",@progbits', ".option push", ".option norelax",
             ".balign 16", ".option pop"]
    for number, symbol in entries:
        lines.extend(("", f".globl {symbol}", f".type {symbol},@function", f"{symbol}:"))
        lines.extend(f"  .word 0x{word:08x}" for word in slot_words(number, symbol))
        lines.append(f".size {symbol}, .-{symbol}")
    path.write_text("\n".join(lines) + "\n")


def write_linker_script(profile, path, entries):
    memory = profile["memory"][0]
    stack = profile["stack"]
    values = {
        "TEXT_FLAGS": str({"x": 1, "rx": 5}[profile["exec_perm"]]),
        "RAM_BASE": memory["base"],
        "RAM_END": hex(int(memory["base"], 16) + int(memory["size"], 16)),
        "STACK_BASE": stack["base"],
        "STACK_END": hex(int(stack["base"], 16) + int(stack["size"], 16)),
        "HOST_TABLE_SIZE": str(SLOT_SIZE * len(entries)),
    }
    text = (REF / "runtime/link.ld.in").read_text()
    path.write_text(re.sub(r"@([A-Z_]+)@", lambda match: values[match[1]], text))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    entries = slots()
    assembly = args.out / "host-slots.S"
    write_assembly(assembly, entries)
    write_linker_script(json.loads(args.profile.read_text()), args.out / "link.ld", entries)

    cc = os.environ.get("REF_CC", "riscv64-unknown-elf-gcc")
    ar = os.environ.get("REF_AR", "riscv64-unknown-elf-ar")
    flags = ["-march=rv64im_zicclsm", "-mabi=lp64", "-mcmodel=medany",
             "-ffreestanding", "-fno-builtin", "-O2"]
    objects = []
    for source, name in [
        (assembly, "host-slots"),
        (REF / "runtime/start.S", "start"),
        (REF / "runtime/start.c", "crt"),
    ]:
        obj = args.out / f"{name}.o"
        subprocess.run([cc, *flags, "-c", source, "-o", obj], check=True)
        objects.append(obj)
    subprocess.run([ar, "rcs", args.out / "libzkvm_reference.a", *objects], check=True)


if __name__ == "__main__":
    main()
