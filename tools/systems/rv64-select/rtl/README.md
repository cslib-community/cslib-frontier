# A decoded RTL witness for the RV64I selector

This small RTL core fetches the linked selector's actual bytes, decodes them, reads a
32-register bank, executes the instruction, and commits its result. Each successful
instruction takes four rising clock edges: fetch, decode, execute, writeback. The
selector returns the chosen 64-bit word after five retirements and 20 active clocks.

The artifact is a bounded hardware-model witness for issues #11905 and #11882. It is
not a Lean proof about the SystemVerilog, a verified compiler, or a physical timing
guarantee. The formal connection between this RTL and the Lean architectural model is
still open.

## Reproduce

Run from the repository root:

```sh
sh tools/systems/rv64-select/rtl/reproduce.sh
```

Requirements: the pinned Lean toolchain and project dependencies, LLVM's RISC-V
assembler and objcopy, LLD, Python 3.10 or later, Verilator, Yosys, a C++ compiler,
and make. The default LLVM and LLD paths target Homebrew;
override `RV64_LLVM_BIN` and `RV64_LD` as in the [shared fixture](../README.md).
The script uses one compiler job and runs the two SAT checks sequentially. Each SAT
solver has a 120-second timeout; a timeout fails reproduction. The full unrolling
used about 9.65 GB maximum resident memory in the isolated artifact reproduction.
This check is opt-in; it is not added to default CI. Allow at least 12 GB of available
memory and avoid overlapping SAT jobs on a shared machine. A cold Lean checkout also
needs the usual project cache/bootstrap time and space.

Each invocation prints a fresh temporary output directory and retains it for inspection.
Pass a fresh output directory as the sole argument to choose its location. The output
includes tool versions, source and image SHA-256 hashes, the checkout revision, the ELF,
the generated Lean binding, simulation and solver logs, and
`rtl/timing-counterexample.json`. Source hashes identify the exact inputs even when the
checkout has uncommitted changes. Generated files are not committed.

The isolated artifact was reproduced with LLVM/LLD 22.1.7, Verilator 5.050,
Yosys 0.67+post (`b8e7da6f40ae8f552c116bf6c359b07c6533e159`), and Python 3.14.5.
These are recorded versions, not a claim that every later tool version agrees.

The command performs four checks:

1. Run the [shared fixture](../README.md): assemble and link its `select.S` at
   `0x10000`, check the executable ELF entry against independently extracted `.text`,
   and kernel-check its equality with `Select.memory` and application of
   `Select.execution`. Identical bytes without executable segment permission must
   be rejected. The same checker then compares the bytes to the RTL ROM; there is
   no second assembly, ELF parser or Python expected-byte table.
2. Simulate 64 pairs of selector inputs, along with fetch, decode, x0, sign-extension,
   and JALR boundary cases.
3. Use Yosys SAT to prove both the expected trace/result and equal public observations
   for arbitrary pairs of secret inputs through active clock 20.
4. Enable a deliberate one-clock delay when the secret selection bit is one. The
   simulation must still return the right values, while SAT must find unequal public
   observations. This negative control is expected to fail the timing property.

## The bytes and their execution

The [shared fixture](../README.md) lists the exact 20 bytes. The miter separately
spells out the expected instruction words and schedule, so its assertion does not
derive the expected trace from the implementation under test.

| Active clock | Retired PC | Instruction word | Assembly | Next PC |
|---:|---:|---:|---|---:|
| 4 | `0x10000` | `0x40a002b3` | `sub t0, zero, a0` | `0x10004` |
| 8 | `0x10004` | `0x00c5c333` | `xor t1, a1, a2` | `0x10008` |
| 12 | `0x10008` | `0x00537333` | `and t1, t1, t0` | `0x1000c` |
| 16 | `0x1000c` | `0x00664533` | `xor a0, a2, t1` | `0x10010` |
| 20 | `0x10010` | `0x00008067` | `jalr zero, ra, 0` (`ret`) | `ra & ~1` |

Reset initializes `a0` to the secret selection bit, `a1` and `a2` to the secret left
and right words, and `ra` to the public return address. Other registers start at zero.
The first subtraction constructs either an all-zero or all-one mask. The XOR/AND/XOR
sequence puts the right word in `a0` when the bit is zero and the left word otherwise.
The core then jumps through `ra`; it does not halt. Checks stop at the return, before
the caller's next fetch.

`decoded_core.sv` also decodes ADDI. Arithmetic and addresses wrap modulo `2^64`.
Instruction fetch requires four mapped bytes and four-byte alignment. A mapped zero
byte is distinct from an absent byte. Register x0 always reads zero and ignores writes.
ADDI and JALR sign-extend their 12-bit immediates. JALR reads its source before writing
its destination, clears target bit zero, then checks four-byte alignment. Unsupported
encodings, missing bytes, and misalignment set a sticky fault without retiring or
committing the offending instruction. Reset clears the fault.

The simulator checks a missing fourth fetch byte, a misaligned entry, a reserved SUB
encoding, a zero instruction word, an ignored write to x0 followed by a read, negative
ADDI/JALR immediates, JALR with the same source and destination, low-bit clearing, and
a misaligned JALR that must neither retire nor overwrite its link register.

## What the bounded proof says

The two executions have independent secret selection bits and four independent
64-bit operand words. They share the program, reset, and public return address.
The return address may have bit zero set; bit one is clear, so clearing bit zero gives
an aligned target. All higher bits are arbitrary. Inputs are captured on reset;
later input changes do not affect this execution.

At every checked clock the observer is exactly:

```text
(retirement_valid, retired_pc, retired_instruction, retired_next_pc, fault)
```

Silent clocks have zero retirement fields. Secret registers and the selected result
are excluded from this public timing observer. The functional check separately
compares each result with its own selection specification. The proof also requires
the full table above, zero retirement fields on silent clocks, and no faults through
clock 20. Thus equal observations alone cannot pass by having both cores stall forever.

Yosys unrolls 22 states: state 1 applies reset, state 2 contains the reset state, and
state 22 contains active clock 20. The first unconstrained state is excluded with
`-prove-skip 1`. The two positive properties are `same_observation` and
`correct_execution`. The negative check unrolls seven states, enough to observe one
core's first retirement at active clock 4 and the delayed core's at clock 5.

This is a solver result for the translated finite RTL model, trusted through Yosys
and its SAT solver. It is not a certificate checked by Lean. The reset state fixes
unrelated registers to zero; the neighboring Lean selector theorem permits arbitrary
unrelated register contents. The SAT check concerns this fixed program and reset
configuration, not every supported instruction sequence or unbounded execution.

## Relationship to the architectural model

The companion Lean model is `Cslib.RISCV.RV64I` in
[`Register.lean`](../../../../CslibFrontier/Computability/Machines/RISCV/RV64I/Register.lean)
and [`Select.lean`](../../../../CslibFrontier/Computability/Machines/RISCV/RV64I/Select.lean).
Its successful architectural step
fetches and decodes bytes, returns the new state, and records `(pc, instruction,
nextPc)`. The RTL's successful retirement fields have those meanings. Filtering the
RTL trace to valid retirements is the intended bridge to that architectural trace;
no refinement theorem currently establishes this bridge.

The supported encodings, x0 convention, modular arithmetic, immediate extension,
and JALR order were compared with that Lean source. Lean represents unsupported,
fetch, and alignment failures by `none`; the RTL chooses concrete fault cycles and
a sticky fault bit. The Lean model makes no clock claim. Its cited Sail source is
not imported by this artifact, and generated Sail equivalence remains open.

There are no data loads/stores, caches, speculation, interrupts, privilege levels,
device effects, or an operating system. The RTL and SAT clocks model synchronous
digital transitions; they say nothing about transistor delay, clock frequency,
power, glitches, electromagnetic leakage, or an actual processor implementation.
Connecting these layers requires further models and proofs.

## Files and provenance

`decoded_core.sv` is the implementation; `decoded_miter.sv` gives the two properties
and expected trace; `test_decoded.sv` supplies simulation and negative controls.
The assembly, linker script and executable-image checker live one directory above and
are shared with the Lean binding. That checker is a fixture check, not a general or
formally verified ELF loader. The core replaces the earlier systems-foundations
witness's preselected arithmetic phases with actual byte fetch, decoding and register
state. The three SystemVerilog files preserve that decoded research artifact unchanged;
the integrated driver reuses the in-tree fixture instead of its duplicate ELF parser.

This original implementation is by Samuel Schlesinger with AI assistance. Instruction
semantics were compared with the in-tree Lean slice, whose module documentation credits
the pinned Sail RISC-V source and records the deviations. The original isolated artifact
received independent agent review, not human review, at source-manifest SHA-256
`e2693001389dc32169b935dea75b38254db02b8a867f309f8ba9f0e090bb80a2`.
That review does not supply the missing RTL-to-Lean proof or approve later integration
changes. Issues [#11905](https://github.com/cslib-community/cslib-frontier/issues/11905)
and [#11884](https://github.com/cslib-community/cslib-frontier/issues/11884) retain the
relational refinement, reference-ISA correspondence and physical-timing obligations.
