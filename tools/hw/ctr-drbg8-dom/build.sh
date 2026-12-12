#!/bin/sh
# Synthesize, check and place and route ctr_drbg8_dom for the iCE40 HX8K (ct256):
#   RTL -> sv2v -> Yosys synth_ice40 with keep_hierarchy (synth.ys) -> share_check.py
#   -> nextpnr-ice40 (placement, routing, timing) -> icetime (timing of the placed design).
# Usage: build.sh [output-directory]. Needs sv2v, yosys, python3, nextpnr-ice40 and icetime
# (icestorm). The build stops after the timing reports: the placed design (`.asc`) is a
# temporary for icetime, deleted right after it, and no bitstream is made.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
up="$here/../opentitan-aes/upstream"
if [ "$#" -eq 1 ]; then mkdir -p "$1"; out=$(CDPATH= cd -- "$1" && pwd)
else out=$(mktemp -d "${TMPDIR:-/tmp}/ctr-drbg8-dom-build.XXXXXX"); fi
printf 'Outputs: %s\n' "$out"
cd "$out"
sv2v -DSYNTHESIS -I "$up/hw/ip/prim/rtl" --top=ctr_drbg8_dom \
    $(sed "s#^#$up/#" "$here/files.txt") "$here/ctr_drbg8_dom.sv" > ctr_drbg8_dom.v
yosys -q -l synth.log -s "$here/synth.ys"
# not `| tee`: a pipeline would hide the check's exit status from `set -e`
python3 -B -I "$here/share_check.py" hier.json flat.json ctr_drbg8_dom > share_check.txt \
    || { cat share_check.txt; exit 1; }
cat share_check.txt
nextpnr-ice40 --hx8k --package ct256 --json flat.json --asc ctr_drbg8_dom.asc \
    --pcf-allow-unconstrained --seed 1 --report nextpnr_report.json -l nextpnr.log --quiet
icetime -d hx8k -P ct256 -t -r icetime.rpt ctr_drbg8_dom.asc > icetime.log 2>&1 || true
# the placed design is only icetime's input: deleted at once, and no bitstream is packed
rm -f ctr_drbg8_dom.asc
{
    yosys -V | head -n 1
    nextpnr-ice40 --version 2>&1 | head -n 1
    grep -E "SB_LUT4|SB_DFF|SB_CARRY|SB_RAM" stat.txt
    grep -E "ICESTORM_LC:|ICESTORM_RAM:|SB_IO:|Max frequency" nextpnr.log | tail -n 5
    grep -E "Total path delay|Timing estimate" icetime.rpt | tail -n 2
} | tee summary.txt
