#!/bin/sh
set -eu
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$fixture/../../.." && pwd)
if [ "$#" -gt 1 ]; then
    echo "Usage: $0 [output-directory]" >&2
    exit 2
fi
if [ "$#" -eq 1 ]; then
    mkdir -p "$1"
    scratch=$(CDPATH= cd -- "$1" && pwd)
else
    scratch=$(mktemp -d "${TMPDIR:-/tmp}/rv64-select.XXXXXX")
    trap 'rm -rf "$scratch"' EXIT HUP INT TERM
fi
llvm=${RV64_LLVM_BIN:-/opt/homebrew/opt/llvm/bin}
linker=${RV64_LD:-/opt/homebrew/bin/ld.lld}
export LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-"$root/.lake/artifact-cache"}

"$llvm/clang" --target=riscv64-linux-gnu -march=rv64i -mabi=lp64 \
    -c "$fixture/select.S" -o "$scratch/select.o"
"$linker" -m elf64lriscv --no-relax -T "$fixture/select.ld" \
    -o "$scratch/select.elf" "$scratch/select.o"
"$llvm/llvm-objcopy" -O binary --only-section=.text "$scratch/select.elf" "$scratch/select.bin"
python3 "$fixture/check_elf.py" "$scratch/select.elf" "$scratch/select.bin" \
    "$scratch/ElfBinding.lean"
"$llvm/llvm-objdump" --disassemble --section=.text "$scratch/select.elf"
shasum -a 256 "$scratch/select.elf" "$scratch/select.bin"

cd "$root"
scripts/build.sh CslibFrontier.Computability.Machines.RISCV.RV64I.Select \
    CslibFrontierTests.RV64IRegister --wfail --iofail
lake env lean -DwarningAsError=true -j 1 -R "$scratch" "$scratch/ElfBinding.lean"

# Keep the bytes but remove executable permission from every loadable segment.
python3 - "$fixture/check_elf.py" "$scratch" <<'PY'
from pathlib import Path
from struct import pack_into, unpack_from
import subprocess
import sys

checker, scratch = sys.argv[1], Path(sys.argv[2])
elf = bytearray((scratch / "select.elf").read_bytes())
headers = unpack_from("<Q", elf, 32)[0]
header_size, header_count = unpack_from("<HH", elf, 54)
for index in range(header_count):
    offset = headers + index * header_size
    kind, flags = unpack_from("<II", elf, offset)
    if kind == 1:
        pack_into("<I", elf, offset + 4, flags & ~1)
bad_elf = scratch / "nonexecutable.elf"
bad_elf.write_bytes(elf)
result = subprocess.run(
    [sys.executable, checker, str(bad_elf), str(scratch / "select.bin"),
     str(scratch / "RejectedBinding.lean")], capture_output=True, text=True,
)
if result.returncode == 0 or "does not map the fixture bytes" not in result.stderr:
    raise RuntimeError("Non-executable ELF was not rejected")
print("Rejected non-executable PT_LOAD negative control")
PY
