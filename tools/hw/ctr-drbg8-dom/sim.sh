#!/bin/sh
# Simulate ctr_drbg8_dom: the core with ideal random masks (tb_ctr_drbg8_dom_core.v) and the core
# with its Kreyvium mask generator (tb_ctr_drbg8_dom.v). See README.md for the tests.
# Usage: sim.sh [output-directory]. Needs sv2v, iverilog (Icarus Verilog) and python3.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
up="$here/../opentitan-aes/upstream"
if [ "$#" -eq 1 ]; then mkdir -p "$1"; out=$(CDPATH= cd -- "$1" && pwd)
else out=$(mktemp -d "${TMPDIR:-/tmp}/ctr-drbg8-dom-sim.XXXXXX"); fi
printf 'Outputs: %s\n' "$out"
cd "$out"
python3 -B -I "$here/gen_expected.py" > tb_expected.vh
: > sim.log
for top in ctr_drbg8_dom_core ctr_drbg8_dom; do
    sv2v -DSYNTHESIS -I "$up/hw/ip/prim/rtl" --top="$top" \
        $(sed "s#^#$up/#" "$here/files.txt") "$here/ctr_drbg8_dom.sv" > "$top.v"
    iverilog -g2005 -I "$out" -I "$here" -o "tb_$top.vvp" "$here/tb_$top.v" "$top.v"
    printf '== %s\n' "$top" | tee -a sim.log
    vvp -n "tb_$top.vvp" | tee -a sim.log
done
test "$(grep -c "ALL TESTS PASSED" sim.log)" = 2
