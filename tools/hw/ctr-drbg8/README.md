# An 8-bit serial AES-256 CTR_DRBG core for a dual-rail netlist

`ctr_drbg8.sv` is CTR_DRBG with AES-256 (NIST SP 800-90A Rev. 1, Sec. 10.2.1: no derivation
function, no additional input), with the Key and V inside the core and only the output block
leaving it, on an 8-bit serial AES-256 encryption datapath. It is written for the WDDL
(dual-rail precharge) netlist of an iCE40 HX8K (IcoBoard, ct256 package): see the module header
for the architecture. The S-box (Canright) and one column of MixColumns are OpenTitan's
`aes_sbox_canright` and `aes_mix_single_column`, used unmodified from
`../opentitan-aes/upstream/` (Apache-2.0, lowRISC contributors; see `NOTICE`).

Every wide register is a ring that shifts one byte every cycle, with data entering at fixed byte
insertion points: in a dual-rail netlist every hold or parallel-load multiplexer costs about five
two-input gates per bit, so the rings keep the core small. One S-box serves the data path and the
key schedule.

- Throughput: an AES-256 call is 16 frames of 32 cycles (load, 14 rounds, output), 512 cycles; a
  generate request (one 16-byte block) is 4 calls and a 32-cycle commit, 2,080 cycles; a reseed
  is 3 calls and the commit, 1,568 cycles; an instantiate adds a 32-cycle clear. In the dual-rail
  netlist each cycle is a precharge and an evaluation.
- Interface: `start_i` with `cmd_i` (1 generate, 2 reseed, 3 instantiate) is accepted at a frame
  boundary; `seed_i` supplies the 48 provided-data bytes, one per cycle while `seed_req_o`;
  `out_o` is the output block, one byte per cycle while `out_valid_o`.
- Not implemented: the derivation function, additional input, prediction resistance and the
  reseed counter of SP 800-90A (the seed must be full entropy; reseeding is the caller's).

## Simulation

```sh
sh tools/hw/ctr-drbg8/sim.sh [output-directory]
```

Needs sv2v, Icarus Verilog and Python 3 (checked with sv2v 0.0.13.1, Icarus Verilog 13.0, Python
3.13). The test bench `tb_ctr_drbg8.v` checks:

1. FIPS 197 (2001), Appendix C.3: AES-256 of `00112233...ff` under `000102...1f` is
   `8ea2b7ca516745bfeafc49904b496089` (Key and V set directly, V = plaintext - 1);
2. FIPS 197, Appendix A.3: the key words `w[8..59]` that the key schedule writes for the key
   `603deb10...` are those of the appendix;
3. CTR_DRBG: instantiate, two generates, reseed, generate, against `ref_ctr_drbg.py`, a reference
   model that checks itself against FIPS 197 A.3 and C.3. The reference model was also checked
   (outside this directory) against the first 15 `[AES-256 no df]` vectors of NIST's CAVP
   `CTR_DRBG.rsp` (no reseed, prediction resistance false).

## The dual-rail netlist for the iCE40 HX8K

```sh
sh tools/hw/ctr-drbg8/build.sh [output-directory]
CTR_DRBG8_INSTALL=1 sh tools/hw/ctr-drbg8/build.sh   # also copy the Lean data into the tests
```

Needs sv2v, Yosys, Python 3, nextpnr-ice40 and icestorm's `icetime`. The pipeline:

1. sv2v and Yosys (`synth.ys`) map the core to plain flip-flops and two-input gates;
2. `../opentitan-aes/wddl.py --precharge` makes it WDDL: two lookup tables per gate, a
   differential register per flip-flop, and the Tiri–Verbauwhede precharge gating of every
   register output (`q_t & pc`, `q_f & pc`), modelled as a lookup-table pair with a precharge
   input pair `pc` whose false rail is tied low; the raw register outputs stay in the netlist.
   It writes the netlist as Lean data (checked by the kernel, `CslibFrontierTests/CtrDrbg8/`)
   and as iCE40 primitives (`SB_LUT4`, `SB_DFF`);
3. Yosys reads the primitives unchanged (`pnr.ys`, no optimisation, so no rails are merged), and
   nextpnr-ice40 places and routes them for `--hx8k --package ct256` (I/O pins unconstrained);
   icetime checks the timing of the placed and routed design. No bitstream is built (no
   icepack): nextpnr's `.asc` configuration is a temporary input of icetime and is deleted
   right after it. Nothing is uploaded to a device.

Recorded results (sv2v 0.0.13.1, Yosys 0.62, nextpnr-ice40 0.11.1, icestorm 2025-06-03, seed 1):

| | |
|---|---|
| single-rail core | 1,055 flip-flops, 1,316 two-input gates |
| dual-rail netlist | 13 input pairs (with `pc`), 1,055 register pairs, 2,363 gate pairs (1,055 precharge gates), 4,726 LUT4, 2,110 flip-flops, 3,431 pairs |
| HX8K utilisation | 4,792 / 7,680 logic cells (62 %), 48 / 206 I/O, 1 global buffer |
| Fmax (nextpnr) | 21.19 MHz clock to clock; 49.9 ns from the `pc` input to the flip-flops |
| icetime | 50.37 ns critical path (19.85 MHz) |

In the hardware a cycle is a precharge phase (`pc` low) followed by an evaluation phase (`pc`
high) in which the slowest path, from `pc` through the gated register outputs and the S-box to a
flip-flop, takes about 50 ns, so a cycle of about 100 ns (10 MHz) with equal phases: an AES-256
call (512 cycles) takes about 51 µs and a generate request (2,080 cycles) about 208 µs.

## Symmetric routing

`build.sh` places and routes twice. The first run is unconstrained; its placement anchors the
second, in which `pair_place.py` (a nextpnr pre-place script) puts the two rails of every pair on
adjacent logic cells of one PLB, and `mirror.py` (a pre-route script) routes the design, then
rebuilds the route of one rail of every pair whose routes differ as a copy of the other rail's
routing tree, resource type by resource type, re-routing the pairs that still differ and
repeating (12 rounds). `routing_sig.py` reads the routed JSON and writes each rail's routing
signature, the number of routing resources of each type it occupies, as Lean data
(`CslibFrontierTests/CtrDrbg8/Routing.lean`). All three scripts are untrusted.

Both scripts find the two rails of gate `g` from its logic cells `g<g>_0_LC` and `g<g>_1_LC` (the
net on the `O` pin), not from net names: a rail that is also an output port carries the port's
name. A lookup table packed with the flip-flop it feeds (`DFF_ENABLE = 1`, 1,023 pairs) has no
routed rail and the signature `lc_internal`.

Gate pairs with equal signatures (of 2,363; the 13 input pairs are pad nets and are not
counted):

| | equal signatures |
|---|---|
| unconstrained | 2,066 (87.4 %) |
| rails on adjacent logic cells | 2,105 (89.1 %) |
| and routes copied rail to rail (12 rounds) | 2,300 (97.3 %) |

With the symmetric routing the utilisation is unchanged (4,792 / 7,680 logic cells), nextpnr
reports 21.11 MHz and icetime 49.03 ns (20.39 MHz).
