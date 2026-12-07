"""Bind the executable array routine's exact 100-byte image to its Lean theorem."""

import argparse
from pathlib import Path
import sys

# Reuse the selector fixture's ELF parser, selecting a function address explicitly.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "rv64-select"))
from check_elf import checked_image


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("text", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    _, text = checked_image(args.elf, args.text, image_address=0x10000)
    if len(text) != 100:
        parser.error("Expected the exact 100-byte routine and helper image")
    words = ", ".join(f"0x{byte:02x}" for byte in text)
    args.output.write_text(f"""import CslibFrontier.Computability.Machines.RISCV.RV64I.ArraySum

open Cslib.RISCV.RV64I

-- The parser checked this image at 0x10000 in an executable PT_LOAD, independently
-- of ELF e_entry. This equality binds every byte and the exact image extent.
example : ([{words}] : List (BitVec 8)) = ArraySum.bytes := rfl
""")


if __name__ == "__main__":
    main()
