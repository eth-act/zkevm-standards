#!/usr/bin/env bash
# Build the C runner from the same pinned Sail sources and configuration as Lean.
set -euo pipefail
REF="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
"$REF/scripts/fetch-sail.sh"
SAIL="$REF/build/sail-0.20.2/sail/bin/sail"
OUT="$REF/build/c"
mkdir -p "$OUT"
python3 "$REF/scripts/make-config.py" "$OUT/zkvm.json"
(
    cd "$REF/sail-riscv/model"
    "$SAIL" --strict-var --strict-bitvector --strict-exponentials --require-version 0.20.2 \
        --config "$OUT/zkvm.json" --memo-z3 --memo-z3-path "$OUT/sail_smt_cache" \
        -c --c-no-main --c-no-rts \
        --c-preserve zkvm_profile_error --c-preserve zkvm_validate \
        --c-preserve zkvm_install --c-preserve zkvm_provide_input \
        --c-preserve zkvm_step --c-preserve zkvm_exec_undecodable \
        -o "$OUT/zkvm_model" riscv.sail_project "$REF/sail/zkvm.sail_project" \
        I_insts M_insts postlude zkvm_extension_fallback zkvm_machine
)
python3 - "$OUT/zkvm.json" "$OUT/config-embedded.h" <<'PY'
import json
from pathlib import Path
import sys

Path(sys.argv[2]).write_text("static const char model_config[] = " +
                            json.dumps(Path(sys.argv[1]).read_text()) + ";\n")
PY
LIB="$("$SAIL" --dir)/lib"
CC="${CC:-cc}"
KERNEL="$REF/lean-accelerators"
toolchain="$(cat "$KERNEL/lean-toolchain")"
elan toolchain list | grep -q "^${toolchain}" || elan toolchain install "$toolchain"
(cd "$KERNEL" && lake build ZkvmAccelerators:static)
LEAN_INCLUDE="$(cd "$KERNEL" && lean --print-prefix)/include"
# Keep the upstream RTS storage and GMP handling. The zkVM platform wrapper
# interposes on accesses to report an initialized-byte violation explicitly.
"$CC" -std=gnu11 -O2 -I"$LIB" \
    -Demulator_read_mem=sail_rts_read_mem \
    -Demulator_read_mem_ifetch=sail_rts_read_mem_ifetch \
    -Demulator_read_mem_exclusive=sail_rts_read_mem_exclusive \
    -Demulator_write_mem=sail_rts_write_mem \
    -Demulator_write_mem_exclusive=sail_rts_write_mem_exclusive \
    -c "$LIB/rts.c" -o "$OUT/rts.o"
objects=("$OUT/rts.o")
for source in "$REF/c/main.c" "$LIB/"{sail,sail_failure,sail_config,elf,cJSON}.c; do
    object="$OUT/$(basename "${source%.c}").o"
    "$CC" -std=gnu11 -O2 -I"$LIB" -I"$OUT" -I"$LEAN_INCLUDE" -c "$source" -o "$object"
    objects+=("$object")
done
(cd "$KERNEL" && lake env leanc "${objects[@]}" \
    .lake/build/lib/libzkvm_x2daccelerators_ZkvmAccelerators.a -lgmp -lm -o "$OUT/zkvm-run")
