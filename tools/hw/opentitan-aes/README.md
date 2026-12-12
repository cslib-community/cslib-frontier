# OpenTitan's AES cipher core as a WDDL netlist

This directory turns the AES cipher core of OpenTitan (`aes_cipher_core`, unmasked, Canright
S-box, encryption only, AES-128/256) into a WDDL (dual-rail precharge) netlist of four-input
lookup tables for an iCE40-class FPGA, written as Lean `Cslib.Digital.Netlist` literals
(`CslibFrontier/Languages/Digital/Netlist.lean`) that the kernel checks with
`Cslib.Digital.Netlist.wddlCheck` (`CslibFrontier/Languages/Digital/DualRailCheck.lean`, which
the generated modules import). The iCE40 is the target of the proof only: no bitstream is
built, and the WDDL core (about 25k lookup tables) does not fit an iCE40 device.

Nothing here is trusted. The Lean side reads the generated data and checks it in the kernel; the
tools only have to produce data that passes.

## Contents

- `upstream/`: the OpenTitan files used, unmodified, with `UPSTREAM.md` (repository, commit,
  licence) and `upstream.sha256`; `fetch_check.sh` re-fetches them and compares.
- `patches/`: patch stacks applied to a copy of `upstream/` (`patches/README.md`); the `wddl`
  stack is empty.
- `files.txt`: the HDL files, in the order given to sv2v.
- `synth.ys`: the Yosys script (flatten, synchronous resets, plain flip-flops, two-input gates).
- `wddl.py`: the WDDL substitution and the Lean writer (canonical dual-rail numbering, chunks of
  500 tables, one `decide +kernel` per chunk).
- `generate.sh`: the pipeline.

## Reproduce

```sh
sh tools/hw/opentitan-aes/generate.sh [output-directory]
OPENTITAN_AES_INSTALL=1 sh tools/hw/opentitan-aes/generate.sh   # also copy into the tests
sh tools/hw/opentitan-aes/fetch_check.sh                          # check the vendored copy
```

Requirements: sv2v, Yosys, Python 3, `patch`, `sha256sum` or `shasum`. No generated data is
committed with this directory; `OPENTITAN_AES_INSTALL=1` writes it to `CslibFrontierTests/AesWddl/`.
The pipeline was run with sv2v 0.0.13.1, Yosys 0.62 and Python 3.13; these are recorded versions,
not a claim that other versions give the same netlist (the generated files record the versions,
the OpenTitan commit and the SHA-256 of every applied patch in their headers). The generator is deterministic for fixed tool versions.

## The WDDL substitution

Yosys maps the core to `$_DFF_P_` flip-flops and two-input gates (`synth.ys`): a dual-rail
lookup table has four inputs, the two rails of two signals, so every single-rail gate must have at
most two inputs. `wddl.py` then gives every single-rail signal a rail pair; an inverter or buffer
becomes a rail swap or an alias; a two-input gate `h (a, b)` becomes two lookup tables reading
`a_t, a_f, b_t, b_f`, the positive disjunctive normal forms of `h` and `!h`; a flip-flop becomes
a differential register; constants are folded. The input pairs are the input bits in port order
(the clock excluded), then the register pairs, then the gate pairs in topological order, pair `k`
being the signals `2 k` and `2 k + 1`. The gates are those of the flip-flop inputs' cones, then
those of the output ports' cones.

The resets of OpenTitan's flip-flops are asynchronous; `synth.ys` makes them synchronous
(`async2sync`), which is the model of the netlist format (one clock, no asynchronous set or
reset).

What the Lean model covers: one clock, synchronous resets, and the settled values of every wire
after the precharge and after the evaluation (`Cslib.Digital.DualRailNetlist`), with switching
counts and capacitive energy over those settled values (`Cslib.Digital.switchingEnergy`). What
it does not: the timing of asynchronous resets, arrival times, and so glitches (intermediate
transitions within a phase) and early propagation; the routing and its capacitances; the
precharge as a hardware phase; and any FPGA bitstream.
