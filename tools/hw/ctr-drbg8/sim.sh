#!/bin/sh
# Simulate ctr_drbg8 against FIPS 197 and the CTR_DRBG reference model.
# Usage: sim.sh [output-directory]. Needs sv2v, iverilog (Icarus Verilog) and python3.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
up="$here/../opentitan-aes/upstream"
if [ "$#" -eq 1 ]; then mkdir -p "$1"; out=$(CDPATH= cd -- "$1" && pwd)
else out=$(mktemp -d "${TMPDIR:-/tmp}/ctr-drbg8-sim.XXXXXX"); fi
printf 'Outputs: %s\n' "$out"
cd "$out"
python3 -I "$here/ref_ctr_drbg.py" > tb_expected.vh
sv2v -DSYNTHESIS -I "$up/hw/ip/prim/rtl" --top=ctr_drbg8 \
    $(sed "s#^#$up/#" "$here/files.txt") "$here/ctr_drbg8.sv" > ctr_drbg8.v
iverilog -g2005 -I "$out" -o tb.vvp "$here/tb_ctr_drbg8.v" ctr_drbg8.v
vvp -n tb.vvp | tee sim.log
grep -q "ALL TESTS PASSED" sim.log
