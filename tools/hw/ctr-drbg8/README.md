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
