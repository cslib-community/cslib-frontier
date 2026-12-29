#!/bin/sh
# Copyright (c) 2026 Karn Seth. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Karn Seth
#
# Reproducible opt-in check for the x86-64 System V add_u64 assembly canary.
# Copies the standalone Lean package into a scratch directory so the git tree
# stays clean (when the output directory is outside the checkout), builds
# strictly (`--wfail --iofail`), checks byte-for-byte identity against the
# committed golden, assembles and runs the 10,081-case C11 test, verifies
# non-executable GNU_STACK via readelf, and checks an exact subq negative
# control failure.
set -eu

fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
if [ "$#" -gt 1 ]; then
    echo "Usage: $0 [output-directory]" >&2
    exit 2
fi
if [ "$#" -eq 1 ]; then
    mkdir -p "$1"
    scratch=$(CDPATH= cd -- "$1" && pwd)
else
    scratch=$(mktemp -d "${TMPDIR:-/tmp}/x86_64-add-u64.XXXXXX")
    trap 'rm -rf "$scratch"' EXIT HUP INT TERM
fi

# 1. Strict standalone Lean build inside scratch (model + zero-axiom guard + emitter).
pkg="$scratch/pkg"
mkdir -p "$pkg"
cp "$fixture/lean-toolchain" "$fixture/lakefile.toml" \
    "$fixture/AsmCanary.lean" "$fixture/CheckAxioms.lean" "$pkg/"
(
    cd "$pkg"
    lake build --wfail --iofail AsmCanary CheckAxioms emit_add_u64
    lake exe emit_add_u64 "$scratch/emitted.s"
)

# 2. Drift check against the committed golden assembly.
diff -u "$fixture/cslib_canary_add_u64.s" "$scratch/emitted.s"
echo "Verified emitted assembly is byte-identical to cslib_canary_add_u64.s"

# 3. Assemble, link, and execute the C11 test harness on the freshly emitted file.
as --64 -o "$scratch/emitted.o" "$scratch/emitted.s"
cc -std=c11 -O2 -Wall -Wextra -Werror \
    "$fixture/test_add_u64.c" "$scratch/emitted.o" -o "$scratch/test_add_u64"
pass_out=$("$scratch/test_add_u64")
printf '%s\n' "$pass_out"
expected_pass="PASS: 10081 cases verified for cslib_canary_add_u64"
if [ "$pass_out" != "$expected_pass" ]; then
    echo "ERROR: expected '$expected_pass', got '$pass_out'" >&2
    exit 1
fi

# 4. Require readelf (from GNU binutils) and verify GNU_STACK is non-executable (RW).
if ! command -v readelf >/dev/null 2>&1; then
    echo "ERROR: readelf is required to verify GNU_STACK permissions" >&2
    exit 1
fi
stack_line=$(readelf -lW "$scratch/test_add_u64" | awk '$1 == "GNU_STACK" { print }')
case "$stack_line" in
    *" RW "*)
        echo "Verified GNU_STACK is non-executable (RW)"
        ;;
    *)
        echo "ERROR: unexpected GNU_STACK line: $stack_line" >&2
        exit 1
        ;;
esac

# 5. Negative control: replace addq with subq and require exit 1 with the exact (0, 1) mismatch.
sed 's/addq %rsi, %rax/subq %rsi, %rax/' "$scratch/emitted.s" > "$scratch/bad.s"
if cmp -s "$scratch/emitted.s" "$scratch/bad.s"; then
    echo "ERROR: negative-control substitution did not modify assembly" >&2
    exit 1
fi
as --64 -o "$scratch/bad.o" "$scratch/bad.s"
cc -std=c11 -O2 -Wall -Wextra -Werror \
    "$fixture/test_add_u64.c" "$scratch/bad.o" -o "$scratch/test_bad"
set +e
bad_err=$("$scratch/test_bad" 2>&1 >/dev/null)
bad_rc=$?
set -e
expected_bad="FAIL: cslib_canary_add_u64(0x0000000000000000, 0x0000000000000001) = 0xffffffffffffffff, want 0x0000000000000001"
if [ "$bad_rc" -ne 1 ] || [ "$bad_err" != "$expected_bad" ]; then
    echo "ERROR: negative control exited $bad_rc with '$bad_err' (expected rc=1, '$expected_bad')" >&2
    exit 1
fi
echo "Rejected subq negative control as expected (exit 1 on (0, 1))"
