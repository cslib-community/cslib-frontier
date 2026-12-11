"""Check the ELF entry mapping and generate a Lean binding to the proved selector."""

import argparse
from pathlib import Path
import re
from struct import unpack_from


def checked_image(
    elf_path: Path, text_path: Path, *, image_address: int | None = None,
) -> tuple[int, bytes]:
    """Check exact bytes at an address in an executable PT_LOAD (default: ELF entry)."""
    elf = elf_path.read_bytes()
    text = text_path.read_bytes()
    if len(elf) < 64:
        raise ValueError("Truncated ELF header")
    if elf[:7] != bytes.fromhex("7f454c46020101"):
        raise ValueError("Expected a little-endian ELF64 executable")
    elf_type, machine, version, entry = unpack_from("<HHIQ", elf, 16)
    if (elf_type, machine, version) != (2, 243, 1):
        raise ValueError("Expected an ELF executable for RISC-V")
    if image_address is None:
        image_address = entry
    if not 0 <= image_address < 2**64 or image_address + len(text) > 2**64:
        raise ValueError("Instruction fixture is outside the 64-bit address space")
    if not text:
        raise ValueError("Empty instruction fixture")
    headers = unpack_from("<Q", elf, 32)[0]
    header_size, header_count = unpack_from("<HH", elf, 54)
    if header_size != 56 or headers + header_size * header_count > len(elf):
        raise ValueError("Invalid ELF64 program-header table")
    for index in range(header_count):
        kind, flags, offset, address, _, file_size, memory_size, _ = unpack_from(
            "<IIQQQQQQ", elf, headers + index * header_size,
        )
        if kind != 1 or flags & 1 == 0 or image_address < address:  # PT_LOAD and PF_X
            continue
        relative = image_address - address
        start = offset + relative
        if (relative + len(text) <= file_size <= memory_size
                and offset + file_size <= len(elf)
                and elf[start:start + len(text)] == text):
            return image_address, text
    raise ValueError("ELF does not map the fixture bytes at the requested address through an executable segment")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("text", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--rtl", type=Path, help="also check the fixed decoded-core ROM")
    args = parser.parse_args()
    entry, text = checked_image(args.elf, args.text)
    if args.rtl is not None:
        image = re.search(
            r"parameter logic \[159:0\] IMAGE = 160'h([0-9a-fA-F]{40})",
            args.rtl.read_text(),
        )
        if image is None:
            raise ValueError("Could not find the fixed 20-byte RTL ROM")
        if entry != 0x10000 or int(image[1], 16).to_bytes(20, "little") != text:
            raise ValueError("Executable entry, extracted text, or RTL ROM differ")
        print(f"ELF executable entry = extracted text = RTL ROM: {text.hex()}")
    words = ", ".join(f"0x{byte:02x}" for byte in text)
    args.output.write_text(f"""import CslibFrontier.Computability.Machines.RISCV.RV64I.Select

open Cslib.RISCV.RV64I

private def loadedMemory : ByteMemory := fun address =>
  if 0x{entry:x} ≤ address.toNat then
    ([{words}] : List (BitVec 8))[address.toNat - 0x{entry:x}]?
  else none

private theorem memory_matches : loadedMemory = Select.memory := rfl

example (bit : Bool) (left right ra : BitVec 64) (initial : BitVec 5 → BitVec 64)
    (aligned : (ra &&& ~~~(1 : BitVec 64)).toNat % 4 = 0) :
    ∃ finish, (registerLTS loadedMemory).MTr (Select.start bit left right ra initial)
      (Select.trace ra) finish ∧ finish.read 10 = (if bit then left else right) ∧
      finish.pc = ra &&& ~~~(1 : BitVec 64) := by
  rw [memory_matches]
  exact Select.execution bit left right ra initial aligned
""")


if __name__ == "__main__":
    main()
