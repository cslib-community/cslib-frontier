# OpenTitan's masked AES as gate netlists

This directory turns the masked AES of OpenTitan (first-order domain-oriented masking, DOM) into
synchronous gate netlists in the format of `CslibFrontier/Languages/Digital/Netlist.lean`, as Lean
data that the kernel checks. They are the gadgets of the masking proofs of #10769: there, "the
S-box" means the netlist `aesSBoxDom` written here, and its leakage is modelled per gate by the
glitch-extended probe of the gate (the flip-flop outputs and inputs in its combinational cone)
and per flip-flop by its transitions.

Nothing here is trusted. The Lean side reads the generated data and checks it in the kernel; the
tools only have to produce data that passes. What the proofs cover is the generated netlist, not
the RTL or a netlist from another synthesis.

## Contents

- `../patches/masked/`: the patch stack `masked`, applied to a copy of the vendored `../upstream/`
  (see `../patches/README.md`). `0001-prd-input.patch`: the cipher core takes its masking
  pseudo-random data from an input port `prd_masking_i` instead of the internal masking PRNG
  (Bivium); the update and reseed requests become output ports. This is the interface of the
  proofs with ideal randomness; a separately keyed CTR_DRBG is to drive it later.
- `sbox.ys`, `core.ys`: the Yosys scripts for the S-box `aes_sbox_dom` and for the masked cipher
  core `aes_cipher_core`.
- `netlist.py`: the writer of the Lean data.
- `generate.sh`: the pipeline.

## Reproduce

```sh
sh tools/hw/opentitan-aes/masked/generate.sh [output-directory]
OPENTITAN_AES_INSTALL=1 sh tools/hw/opentitan-aes/masked/generate.sh   # also copy into the tests
OPENTITAN_AES_TARGETS="sbox core" sh tools/hw/opentitan-aes/masked/generate.sh
```

Requirements: sv2v, Yosys, Python 3, `patch`, `sha256sum` or `shasum`. The committed data was
generated with sv2v 0.0.13.1, Yosys 0.62 and Python 3.13 (the generated files record the
versions in their headers); other versions may give another netlist. The generator is
deterministic for fixed tool versions.

## Synthesis

`sv2v` converts the patched HDL (the file list `../files.txt`, the top module selected with
`--top`). Yosys then maps every module **on its own**: all modules get `keep_hierarchy`, so no
optimization crosses a module boundary, in particular not the boundaries between the share
domains of the DOM multipliers (`aes_dom_indep_mul_gf2pn`, `aes_dom_dep_mul_gf2pn`), the
`prim_buf` barriers and the `prim_flop_en` registers. The asynchronous resets become synchronous
(`async2sync`, so a flip-flop output passes through a gate with the reset input), the enables
become logic (`dffunmap`), the flip-flops plain `$_DFF_P_` on one clock, and the gates `AND`, `OR`,
`XOR`, `XNOR` and `NOT` (`abc -g`). Only then is the design flattened, which adds no logic.

## The Lean data

`netlist.py` numbers the signals as `Cslib.Digital.Netlist` does: the input bits in port order
(the clock excluded), the flip-flop outputs, then the gates in a topological order. Buffers are
aliases; constant nets are folded into the gates that read them, and a constant still needed is
the `xor` or `xnor` of input `0` with itself. Every gate of the mapped design is kept, also one that
no flip-flop or output reads, since each gate leaks. The gates are written in chunks of 400. The
module documentation lists the input ports with their signals and the flip-flops, in runs, with
the RTL instance each belongs to and the net it drives: the register boundaries of the cones.
It also holds the **support certificate**: the glitch-extended probe of every signal (the inputs
and flip-flop outputs in its combinational fan-in) as one packed number, written as 256-bit limbs
(`Cslib.Digital.Netlist.ofLimbs`). The kernel checks that the netlist is well formed and that the
certificate is valid (`Cslib.Digital.Netlist.supportCheck`), both by `decide +kernel`; the
soundness of the certificate is `CslibFrontier/Languages/Digital/GlitchCone.lean`. For the S-box
the whole module checks in about 5 s and 0.7 GB.

The module also lists the ports with the signals of their bits (`aesSBoxDomPorts`), which the
functional check of the S-box (`CslibFrontierTests/AesMasked/SBoxFunction.lean`) reads: the netlist,
run from its reset state in lanes (`CslibFrontier/Languages/Digital/Lanes.lean`), computes the AES
S-box of FIPS 197.

**Register groups.** With the extra arguments of `generate.sh` (the control ports and the RTL
instances of control flip-flops), `netlist.py` also writes `SBoxCones.lean`: the flip-flops grouped
by the variables of their inputs (the stable signals of the input's support other than the control
signals), each with the closed cone of its inputs, checked by `Cslib.Digital.Netlist.coneClosed`.
Their truth tables over the variables (`CslibFrontier/Languages/Digital/TruthTable.lean`) are what
the stage-by-stage matching against the DOM model compares. For the S-box: 137 groups, at most 21
variables and 84 gates per group; the closure checks take about 100 s, the tables of the largest
group a few seconds per cycle.

**The register model.** With a last argument, `netlist.py` also writes `SBoxModelChecks0.lean` to
`SBoxModelChecks3.lean`: for each register group and each cycle of the protocol, the kernel checks
that every flip-flop input has the truth table of the input that the DOM register model
(`CslibFrontier/Crypto/Primitives/BlockCipher/AES/DomSBox.lean`, transcribed from the RTL) gives
it. The file also lists the flip-flops by RTL instance (`aesSBoxDomRegisterMap`), which ties the
model's registers to the netlist's. The four modules take about a minute each.

| target | top | inputs | flip-flops | gates | Lean module |
|---|---|---|---|---|---|
| `sbox` | `aes_sbox_dom` | 49 | 139 | 1529 | `CslibFrontierTests.AesMasked.SBox` |
| `core` | `aes_cipher_core` | 1754 | 3786 | about 50 000 | (statistics only, for now) |

The S-box parameters are the RTL defaults (`PipelineMul = 1`: five cycles per evaluation). The
core is configured as in `core.ys`: DOM S-boxes and masking (the defaults), AES-128/256, encryption
only.
