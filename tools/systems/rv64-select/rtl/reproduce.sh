#!/bin/sh
set -eu
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$fixture/../../../.." && pwd)
if [ "$#" -gt 1 ]; then
    echo "Usage: $0 [output-directory]" >&2
    exit 2
fi
if [ "$#" -eq 1 ]; then
    mkdir -p "$1"
    output=$(CDPATH= cd -- "$1" && pwd)
else
    output=$(mktemp -d "${TMPDIR:-/tmp}/rv64-select-rtl.XXXXXX")
fi
printf 'Reproduction outputs: %s\n' "$output"
llvm=${RV64_LLVM_BIN:-/opt/homebrew/opt/llvm/bin}
linker=${RV64_LD:-/opt/homebrew/bin/ld.lld}
{
    "$llvm/clang" --version
    "$linker" --version
    verilator --version
    yosys -V
    python3 --version
} > "$output/versions.txt"
(
    cd "$root"
    git rev-parse HEAD > "$output/revision.txt"
    shasum -a 256 tools/systems/rv64-select/select.S tools/systems/rv64-select/select.ld \
        tools/systems/rv64-select/check_elf.py tools/systems/rv64-select/reproduce.sh \
        tools/systems/rv64-select/rtl/*.sv tools/systems/rv64-select/rtl/reproduce.sh \
        CslibFrontier/Computability/Machines/RISCV/RV64I/Register.lean \
        CslibFrontier/Computability/Machines/RISCV/RV64I/Select.lean \
        lean-toolchain lake-manifest.json > "$output/sources-sha256.txt"
)

# Reuse the assembly, executable-ELF check, kernel-checked memory equality and
# arbitrary-input architectural execution proof, including the PF_X negative control.
sh "$fixture/../reproduce.sh" "$output" > "$output/fixture.log" 2>&1
cat "$output/fixture.log"
python3 "$fixture/../check_elf.py" "$output/select.elf" "$output/select.bin" \
    "$output/ElfBinding.lean" --rtl "$fixture/decoded_core.sv"
shasum -a 256 "$output/select.elf" "$output/select.bin" > "$output/image-sha256.txt"

# Isolate generated outputs and Yosys's constant paths per invocation.
mkdir -p "$output/rtl"
cp "$fixture/decoded_core.sv" "$fixture/decoded_miter.sv" "$fixture/test_decoded.sv" "$output/rtl/"
cd "$output/rtl"
# One compiler job at a time; the SAT runs below are sequential too.
verilator --binary --timing -j 1 --top-module test_decoded --Mdir "$output/obj" \
    decoded_core.sv decoded_miter.sv test_decoded.sv \
    > "$output/verilator-build.log" 2>&1
"$output/obj/Vtest_decoded" > "$output/simulation.log"
cat "$output/simulation.log"

# State 1 applies reset. State 2 observes reset; state 22 observes active clock 20.
# A timeout is a failed reproduction, never a successful proof.
yosys -Q -T -p '
    read_verilog -sv decoded_core.sv decoded_miter.sv
    prep -top decoded_miter -flatten
    memory_map
    opt
    sat -seq 22 -set-def-inputs -set reset 0 -set-at 1 reset 1 -prove-skip 1 -prove same_observation 1 -prove correct_execution 1 -timeout 120 -verify
' > "$output/proof.log" 2>&1
grep 'SAT proof finished - no model found: SUCCESS!' "$output/proof.log"

# The faulty core still computes the same function, but retirement time reveals the bit.
yosys -Q -T -p '
    read_verilog -sv decoded_core.sv decoded_miter.sv
    chparam -set EXTRA_WAIT_ON_ONE 1 decoded_miter
    prep -top decoded_miter -flatten
    memory_map
    opt
    sat -seq 7 -set-def-inputs -set reset 0 -set-at 1 reset 1 -prove-skip 1 -prove same_observation 1 -timeout 120 -falsify -show first_bit,second_bit,first_retired,second_retired,same_observation -dump_json timing-counterexample.json
' > "$output/negative-proof.log" 2>&1
grep 'SAT proof finished - model found: FAIL!' "$output/negative-proof.log"
printf 'Decoded RTL witness reproduced; logs and counterexample: %s\n' "$output"
