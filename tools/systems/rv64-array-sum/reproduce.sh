#!/bin/sh
set -eu
fixture=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$fixture/../../.." && pwd)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/rv64-array-sum.XXXXXX")
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
llvm=${RV64_LLVM_BIN:-/opt/homebrew/opt/llvm/bin}
linker=${RV64_LD:-/opt/homebrew/bin/ld.lld}
export LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-"$root/.lake/artifact-cache"}

"$llvm/clang" --target=riscv64-linux-gnu -march=rv64i -mabi=lp64 \
    -c "$fixture/sum_u64.S" -o "$scratch/sum.o"
"$linker" -m elf64lriscv --no-relax -T "$fixture/sum.ld" \
    -o "$scratch/sum.elf" "$scratch/sum.o"
"$llvm/llvm-objcopy" -O binary --only-section=.text.sum "$scratch/sum.elf" "$scratch/sum.bin"
python3 "$fixture/bind_elf.py" "$scratch/sum.elf" "$scratch/sum.bin" \
    "$scratch/ElfBinding.lean"
"$llvm/llvm-objdump" --disassemble --section=.text.sum "$scratch/sum.elf"
shasum -a 256 "$scratch/sum.elf" "$scratch/sum.bin"

cd "$root"
scripts/build.sh CslibFrontier.Computability.Machines.RISCV.RV64I.ArraySum \
    CslibFrontierTests.RV64IArraySum --wfail --iofail
lake env lean -DwarningAsError=true -j 1 -R "$scratch" "$scratch/ElfBinding.lean"

# Keep the instruction bytes but place the function at a different virtual address.
"$linker" -m elf64lriscv --no-relax --defsym=relocated=1 -T "$fixture/sum.ld" \
    -o "$scratch/relocated.elf" "$scratch/sum.o"
python3 - "$fixture/bind_elf.py" "$scratch" <<'PY'
from pathlib import Path
from struct import pack_into, unpack_from
import subprocess
import sys

checker, scratch = sys.argv[1], Path(sys.argv[2])
elf = bytearray((scratch / "sum.elf").read_bytes())
entry = unpack_from("<Q", elf, 24)[0]
if entry == 0x10000:
    raise RuntimeError("Fixture must distinguish function entry from process entry")
print(f"Routine entry 0x10000; separate ELF process entry {entry:#x}")
text = bytearray((scratch / "sum.bin").read_bytes())
(scratch / "short.bin").write_bytes(text[:-1])
text[0] ^= 1
(scratch / "changed.bin").write_bytes(text)
headers = unpack_from("<Q", elf, 32)[0]
header_size, header_count = unpack_from("<HH", elf, 54)
for index in range(header_count):
    offset = headers + index * header_size
    kind, flags = unpack_from("<II", elf, offset)
    if kind == 1:
        pack_into("<I", elf, offset + 4, flags & ~1)
(scratch / "nonexecutable.elf").write_bytes(elf)
for label, image, data, error in [
    ("relocated function", "relocated.elf", "sum.bin", "does not map the fixture bytes"),
    ("changed byte", "sum.elf", "changed.bin", "does not map the fixture bytes"),
    ("short image", "sum.elf", "short.bin", "Expected the exact 100-byte"),
    ("non-executable segment", "nonexecutable.elf", "sum.bin", "does not map the fixture bytes"),
]:
    result = subprocess.run(
        [sys.executable, checker, str(scratch / image), str(scratch / data),
         str(scratch / "RejectedBinding.lean")], capture_output=True, text=True,
    )
    if result.returncode == 0 or error not in result.stderr:
        raise RuntimeError(f"Negative control was not rejected: {label}")
    print(f"Rejected {label} negative control")
PY
