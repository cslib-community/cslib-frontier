#!/bin/sh
# Copyright (c) 2026 Karn Seth. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Karn Seth

set -eu

skip_lean=0
for arg in "$@"; do
    case "$arg" in
        --skip-lean) skip_lean=1 ;;
        *)
            echo "Usage: $0 [--skip-lean]" >&2
            exit 2
            ;;
    esac
done

fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/rust-p521-codec.XXXXXX")
trap 'rm -rf "$scratch"' EXIT HUP INT TERM

export CARGO_TARGET_DIR="$scratch/cargo-target"

echo "[1/4] Running Rust tests (cargo test --locked, warnings denied)..."
(
    cd "$fixture/rust"
    RUSTFLAGS="-D warnings" cargo test --locked
)

echo "[2/4] Extracting LLBC with Charon..."
llbc="$scratch/p521_sec1_codec.llbc"
(
    cd "$fixture/rust"
    charon cargo \
        --preset=aeneas \
        --sysroot=default \
        --error-on-warnings \
        --dest-file "$llbc" \
        --rustc-arg="--cfg=aeneas" \
        -- --locked
)

python3 - "$llbc" <<'PY'
import json
import sys

with open(sys.argv[1], "r", encoding="utf-8") as f:
    data = json.load(f)
has_errors = data.get("has_errors")
if has_errors is not False:
    raise SystemExit(f"Charon LLBC has_errors must be False, got {has_errors!r}")
print(f"Charon LLBC OK (version={data.get('charon_version')}, has_errors=False)")
PY

echo "[3/4] Translating LLBC to Lean 4 with Aeneas and checking for drift..."
aeneas \
    -backend lean \
    -abort-on-error \
    -warnings-as-errors \
    -no-progress-bar \
    -dest "$scratch/lean" \
    -subdir P521Codec/Generated \
    "$llbc"

regen_raw="$scratch/lean/P521Codec/Generated/P521Sec1Codec.lean"
regen_hdr="$scratch/P521Sec1Codec.lean"
committed="$fixture/lean/P521Codec/Generated/P521Sec1Codec.lean"

cat <<'EOF' > "$regen_hdr"
/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

EOF
cat "$regen_raw" >> "$regen_hdr"

python3 - "$regen_hdr" <<'PY'
from pathlib import Path
import sys

text = Path(sys.argv[1]).read_text(encoding="utf-8")
for forbidden in ("/usr/", "/tmp/", "/home/", "sorry", "axiom "):
    if forbidden in text:
        raise SystemExit(f"Forbidden token {forbidden!r} found in generated Lean file")
print("Generated Lean hygiene check OK (no absolute paths, sorry, or axiom).")
PY

diff -u "$committed" "$regen_hdr"
echo "Generated Lean file matches $committed byte-for-byte."

if [ "$skip_lean" -eq 1 ]; then
    echo "[4/4] Skipping Lean/Lake build (--skip-lean)."
    exit 0
fi

echo "[4/4] Building standalone Lean 4 proofs and axiom guards (lake build --wfail --iofail)..."
(
    cd "$fixture/lean"
    lake build --wfail --iofail
)
echo "All checks passed."
