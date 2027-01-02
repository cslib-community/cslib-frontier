# First-party x86-64 System V `add_u64` assembly canary

This standalone opt-in fixture models and emits one Linux x86-64 System V leaf
function (`cslib_canary_add_u64`) that adds two unsigned 64-bit machine words.
It requires only Lean 4 core (`Init`), GNU binutils (`as`, `readelf`), and a
C11 compiler; it has zero external Lean or third-party dependencies and does not
modify the root `cslib-frontier` `lakefile.toml` or default Lean build. It is
not a cryptographic kernel.

## Reproduce

Run from the repository root on an x86-64 Linux host with the repository's
pinned Lean toolchain (`leanprover/lean4:v4.38.0-rc2`), GNU `as` and `readelf`,
and a C11 compiler:

```sh
sh tools/systems/x86_64-add-u64/reproduce.sh
```

The script copies the standalone Lean package into a temporary scratch directory
outside the checkout (or an explicit outside-checkout directory argument to keep
artifacts), without modifying the working tree or overwriting the committed
golden:

1. Runs a strict standalone Lake build (`lake build --wfail --iofail AsmCanary CheckAxioms emit_add_u64`), including `#guard_msgs` zero-axiom checks on the three model theorems in `CheckAxioms.lean`.
2. Runs `lake exe emit_add_u64` into scratch and verifies byte-for-byte identity against `cslib_canary_add_u64.s`.
3. Assembles (`as --64`) and links (`cc -std=c11 -O2 -Wall -Wextra -Werror`) the freshly emitted file with `test_add_u64.c`, asserting exact output `PASS: 10081 cases verified for cslib_canary_add_u64`.
4. Runs `readelf -lW` to check that the linked binary's `GNU_STACK` segment is `RW` (non-executable).
5. Runs a negative-control mutation (`addq` -> `subq`) and asserts exit status `1` with the expected `(0, 1)` mismatch diagnostic.

## Scope and boundaries

- **Proved in Lean (`AsmCanary.lean`, `0` axioms guarded in `CheckAxioms.lean`):**
  within the three-register abstract model (`rax`, `rdi`, `rsi`), `addU64Leaf`
  computes 64-bit modular addition `a + b` (`(a.toNat + b.toNat) % 2^64`) for
  all `a b initRax : UInt64` and leaves modeled `rdi`/`rsi` unchanged.
- **Outside the model proof:** the GAS assembly printer (`LeafFn.toGas`), GNU
  assembler, linker, ELF/ABI enforcement, CPU flags (`RFLAGS`), stack, memory,
  and `ret` semantics are outside the Lean proof. The external script performs
  golden-file comparison, native return-value testing (`10,081` pairs),
  `GNU_STACK` ELF inspection, and a negative-control check; individual hardware
  flags, stack/memory state, and return semantics are not separately asserted.
- **No security claims:** no constant-time, timing, zeroization, or
  cryptographic security claim is made.
