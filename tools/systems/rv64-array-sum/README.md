# Callable RV64I array sum artifact

Run `sh tools/systems/rv64-array-sum/reproduce.sh` with the pinned Lean toolchain,
Python 3.10 or later, LLVM and LLD. As for the adjacent selector fixture,
`RV64_LLVM_BIN` and `RV64_LD` override the Homebrew defaults. The checked tools
were LLVM/LLD 22.1.7.

The script assembles the routine and its addition helper, links their exact
100-byte `.text.sum` image at `0x10000`, and checks that an executable `PT_LOAD`
maps those bytes at that address. The ELF process entry is a separate minimal
Linux caller at `0x11000`; it is not the function-entry PC in the theorem.
The generated Lean equality kernel-checks every extracted byte and the image
extent against `ArraySum.bytes`. No generated source or binary is committed.
Negative controls relocate the function, change a byte, shorten the image,
and remove executable permission. The ELF parser is shared with the selector
fixture.

`ArraySum.execution` proves the entire fetched call for an arbitrary admitted
list: the modular 64-bit sum, the caller's return PC, preservation of every
register other than `a0` and `a1`, and preservation of every byte outside the
32-byte stack frame. It includes the actual `JAL`/`ADD`/`JALR` helper call and
exactly `16 + 10 * length` architectural retirements. The imported test checks
all preconditions for both an overflowing three-word sum and an empty array
at a null pointer. Input, code and stack assumptions are named in
`CallPrecondition`; no execution premise is assumed.

The expected image SHA-256 is
`727547926d8863b4651e8c1a9f63b09a8c9f4999709f7c22ee49d9aed495a9b0`.
Assembler, linker and ELF parsing are external checks, not verified components.
The theorem uses the local aligned-access RV64I memory semantics; it does not
verify Linux, this separate process-entry caller, a compiler, generated Sail
correspondence, privileged traps, or physical clock timing. Linux conformance
runs use the existing guest harness separately from this small byte witness.
