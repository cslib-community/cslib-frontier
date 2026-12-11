# RV64I selector artifact check

Run `sh tools/systems/rv64-select/reproduce.sh` from a checkout with the pinned Lean
toolchain, Python 3.10 or later, LLVM and LLD. The defaults use Homebrew's LLVM binaries;
set `RV64_LLVM_BIN` to the directory containing `clang`, `llvm-objcopy` and
`llvm-objdump`, and `RV64_LD` to the linker executable on other installations.
The fixture was checked with LLVM/LLD 22.1.7.

The script assembles RV64I with the LP64 ABI and links at `0x10000` without relaxation.
It checks that an executable ELF load segment maps the entry point to the extracted text,
then generates and kernel-checks a Lean memory equality against
`Cslib.RISCV.RV64I.Select.memory`. The same generated file applies `Select.execution`
to that memory for arbitrary selector bits, input words and other initial registers.
No generated Lean file or binary is committed; each run uses its own temporary directory.
Pass an output directory as the sole argument to retain the ELF, extracted text, generated
Lean binding and non-executable negative fixture. The optional RTL reproduction below uses
this same path, assembler, linker and ELF checker.
Removing `PF_X` from the load segments is a negative control that must fail.

The expected executable text is:

```text
b302a04033c3c500337353003345660067800000
```

The Lean theorem proves a successful five-instruction architectural execution, the selected
word and its retirement trace. `Select.trace_eq` proves that every five-step execution
has that trace; the imported tests compare runs with arbitrary different secrets.
The public information includes the fixed instruction image and cleared return address.
Successful JALR retirement entails return-target alignment; `Select.trace_eq` does not ask
the caller to prove it separately. The observation consists of old PC, instruction word and
next PC at retirement.
It does not include secret register values or the returned word.

The ELF parser, assembler and linker are external checks, not verified implementations.
This checks the fixture's entry mapping, not a general ELF loader or process initialization.
The model has no compressed instructions, data memory, privilege, caches, speculation or
clock timing. Generated Sail correspondence, clocked RTL refinement, and physical leakage
remain separate obligations in issues #11884 and #11905.

The [decoded RTL fixture](rtl/README.md) adds an opt-in Verilator/Yosys check of the same
linked bytes through 20 active clocks. It checks the selected result, exact retirement
schedule, and equality of public clock observations, with a deliberate timing defect as a
negative control. It does not establish a refinement theorem between Lean and RTL.
