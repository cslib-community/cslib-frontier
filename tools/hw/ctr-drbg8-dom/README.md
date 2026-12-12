# A first-order masked 8-bit serial AES-256 CTR_DRBG core

`ctr_drbg8_dom.sv` is the CTR_DRBG core of `../ctr-drbg8/` (AES-256, NIST SP 800-90A Rev. 1,
Sec. 10.2.1, no derivation function, no additional input; Key and V inside the core, only the
output block leaving it) with every secret value held as two Boolean shares, in the style of
domain-oriented masking (DOM). It is written for the iCE40 HX8K of the IcoBoard (ct256 package),
as the masked counterpart of the dual-rail core; both are targets. OpenTitan's masked S-box
`aes_sbox_dom`, MixColumns column `aes_mix_single_column` and DOM AND gadget
`prim_dom_and_2share` are used unmodified from `../opentitan-aes/upstream/` (Apache-2.0, lowRISC
contributors; see `NOTICE`). The masks come from the stream cipher Kreyvium.

## Modules

- `ctr_drbg8_dom_core`: the masked core with ideal randomness, 8 fresh bits per cycle on `rnd_i`.
- `ctr_drbg8_dom_share`: one share of the registers (state, key window, Key, V, new Key) and of
  the linear layers, instantiated twice (share A also adds the round constant).
- `ctr_drbg8_dom_unmask`: the XOR of the two shares of the output block, the only place where the
  shares of a value meet outside the DOM gadgets.
- `ctr_drbg8_dom_kreyvium`: Kreyvium (Canteaut, Carpov, Fontaine, Lepoint, Naya-Plasencia,
  Paillier, Sirdey, FSE 2016, LNCS 9783, pp. 313-333; IACR ePrint 2015/113, Sec. 3.2), 8 rounds
  per cycle, 128-bit key and IV.
- `ctr_drbg8_dom`: the core with Kreyvium as its mask generator.

The schedule is that of `ctr_drbg8.sv`, with these changes:
- one `aes_sbox_dom` evaluation takes five cycles, during which the whole core stalls (clock
  enables);
- V + 1 is a bit-serial masked ripple carry with one DOM AND (256 cycles per AES call);
- the Key is re-shared with fresh randomness in every load frame and each bit of V during the
  increment;
- the provided data (`seed_a_i`, `seed_b_i`) arrives as two shares;
- the output shares are gated by `out_valid` in their own registers before they are XORed.

Throughput: an AES call is 1,872 cycles, a generate request 7,520 and a reseed 5,648 (the
unmasked core: 512 and 2,080).

Randomness, per cycle (8 bits on `rnd_i`, each bit to one consumer):
- load frame (288 cycles per AES call): the byte re-shares a Key byte into the key window (32
  cycles, 256 bits), and during the increment `rnd_i[0]` is the DOM AND's fresh bit and `rnd_i[1]`
  re-shares the sum bit (128 bits each), while `rnd_i[7:2]` shift into a 128-bit buffer whose
  bytes re-share V as it is copied into the state in the second half of the load frame (16
  bytes, so the state and V never hold the same sharing);
- output frame (32 cycles): the byte re-shares a Key byte in Key itself (256 bits), so the key
  window and Key never hold the same sharing of a byte;
- every other cycle: all 8 bits shift into a 28-bit fill register. The S-box's PRD input is a
  second 28-bit register, loaded from the fill only while the S-box is idle or in the last cycle
  of an evaluation, and held for the whole five-cycle evaluation, as OpenTitan's core holds
  `prd_sub_bytes_q`. Between two loads that evaluations use, the fill takes at least 40 new bits
  (across the output and load frames: the 16 cycles of frame 14 after its last evaluation), so
  each evaluation's 28 PRD bits are fresh and are not used by anything else.

Per AES call, 276 evaluations use 7,728 PRD bits (of 12,416 drawn into the fill), and the two Key
refreshes, the V copy and the increment use 896 bits (of 1,536 drawn into the V buffer, only the
last 128 are used). Committing a new Key moves each byte out of the register `t` that holds it
and clears it there, so no register keeps a copy of a Key share.

Mask generator: every instantiate and reseed command first rekeys Kreyvium. The core requests 32
bytes on `ent_a_i` / `ent_b_i` (`ent_req_o` / `ent_ack_i`, one byte per handshake), each as two
shares: the 128-bit key, then the 128-bit IV, byte k bit b being key bit 8k+b. Kreyvium then runs
its 4 x 288 initialisation rounds (144 cycles) before the command starts, and runs every cycle
afterwards. Generate commands are ignored until the first instantiate. Rekeying also before every
generate is possible: it would cost 256 bits of key/IV entropy (512 share bits) and 32 handshakes
plus 145 cycles per generate request, about 2.4 % on top of 7,520 cycles.

The key and IV registers follow the authors' reference implementation
(github.com/renaud1239/Kreyvium, commit fd6828f6): the key bit of round i is K_{(i-1) mod 128}.
Read literally, the ePrint pseudo-code loads the key register in the opposite order; its result
does not match the reference implementation's published test vector, which this core matches.

## Assumptions (stated, not proved here)

- Kreyvium's key stream is used as uniform randomness for the masks: its security as a
  pseudorandom generator is an assumption. Its key and IV must be full entropy. Kreyvium runs
  unmasked: its key and state are not shares (the key and IV arrive as shares and are combined
  when loaded).
- First-order security of the gadgets: OpenTitan reports its DOM S-box verified with Coco-Alma in
  transient mode (header of `aes_sbox_dom.sv`), under OpenTitan's schedule: inputs and the 28 PRD
  bits held for the whole evaluation. This core keeps both (the stall, and the held PRD register
  above). With one S-box, every evaluation takes fresh randomness (no reuse of randomness from
  neighbouring S-boxes). The composition, the transitions in the registers and
  the glitch behaviour of the synthesized netlist are for the masking track's netlist proofs.
- Not implemented, as in `../ctr-drbg8/`: the derivation function, additional input, prediction
  resistance and the reseed counter.

## Simulation

```sh
sh tools/hw/ctr-drbg8-dom/sim.sh [output-directory]
```

Needs sv2v, Icarus Verilog and Python 3 (checked with sv2v 0.0.13.1, Icarus Verilog 13.0, Python
3.13). `gen_expected.py` writes the expected values, using `../ctr-drbg8/ref_ctr_drbg.py` (which
checks itself against FIPS 197) and `kreyvium_ref.py` (the pseudo-code of the Kreyvium paper, with
the key register order of the reference implementation, checked against its test vector). All
masks are random: `$random` every cycle in the first bench, Kreyvium in the second, and random
sharings of Key, V, the provided data and the Kreyvium key and IV.

`tb_ctr_drbg8_dom_core.v` (the core):
1. FIPS 197 (2001), Appendix C.3, and the key words w[8..59] of Appendix A.3;
2. 37 NIST CAVP AES-256 encryption vectors (`cavp_aes256.vh`: `ECBGFSbox256`, `ECBKeySbox256`,
   and the first eight of `ECBVarKey256` and `ECBVarTxt256` from `KAT_AES.zip`), with V set to the
   plaintext minus one; `gen_expected.py` also checks them against the reference model;
3. AES-256(K, V + 1) for V with carries over 1, 4 and 8 bytes, the 2^128 wrap and four random V;
4. CTR_DRBG: instantiate, two generates, a reseed and a generate against `ref_ctr_drbg.py`.
5. throughout, the S-box's PRD register does not change within an evaluation (56,856
   evaluations).

`tb_ctr_drbg8_dom.v` (the core with Kreyvium):
1. Kreyvium known answers: for the reference implementation's test vector (its 46 published bits)
   and a random key/IV pair, the first 512 key-stream bits equal those of `kreyvium_ref.py`;
2. the CTR_DRBG sequence above (each instantiate and reseed rekeying Kreyvium with a random
   key/IV pair), then FIPS 197 C.3, with the masks drawn from Kreyvium.

## Synthesis for the iCE40 HX8K

```sh
sh tools/hw/ctr-drbg8-dom/build.sh [output-directory]
```

Needs sv2v, Yosys, Python 3, nextpnr-ice40 and icetime (icestorm). The pipeline:
1. sv2v converts the RTL with the OpenTitan files of `files.txt`;
2. Yosys (`synth.ys`) runs `synth_ice40` with `keep_hierarchy` on every module, so every module
   is optimized and mapped to lookup tables on its own: no lookup table reads both share
   instances, and the share domains of the DOM gadgets, the `prim_buf` barriers and the
   `prim_flop_en` registers stay as OpenTitan wrote them. The design is flattened afterwards;
3. `share_check.py` checks the mapped netlist (below) and fails the build if the check fails;
4. nextpnr-ice40 places and routes it for `--hx8k --package ct256` (I/O pins unconstrained) and
   reports the timing; icetime checks the timing of the placed design. The build stops there.

The share check gives every flip-flop and input a share (A, B or neither, from the instance that
owns it; for OpenTitan's `prim_flop_en` from the half of `{share a, share b}` it holds) and
computes, for every lookup table, the sources in its combinational fan-in (its glitch-extended
probe). Lookup tables whose fan-in holds both shares are allowed only inside the DOM S-box and the
DOM AND (the cross-domain products, by design) and in the two recombinations: the output block
and the Kreyvium key and IV, combined when they are loaded. Lookup tables whose fan-in holds both
shares of one register bit are allowed only in the two recombinations. nextpnr packs lookup
tables with flip-flops and carries into logic cells but does not merge lookup tables, so the check
carries over to the placed design. It is structural: whether the DOM gadgets leak is not decided
by it.

Recorded results (sv2v 0.0.13.1, Yosys 0.62, nextpnr-ice40 0.11.1, icestorm 2025-06-03, seed 1):

| | |
|---|---|
| cells | 2,062 SB_LUT4, 2,976 flip-flops, 17 SB_CARRY, no block RAM |
| HX8K utilisation | 3,997 / 7,680 logic cells (52 %), 50 / 206 I/O, 0 / 32 RAM |
| Fmax (nextpnr) | 63.6 MHz; icetime 16.27 ns (61.5 MHz) |
| share check | passes |

In the share check, 244 of the 2,062 lookup tables see both shares: 228 in the DOM S-box and the
DOM AND, 8 in the output XOR and 8 in the Kreyvium key/IV input; the 16 that see both shares of
one register bit are the output XOR and the Kreyvium input. Kreyvium (544 flip-flops, 8 rounds
per cycle) takes about 650 logic cells; the masked core alone is about 3,350 (44 %), of which the
S-box's held PRD (two 28-bit registers) is 56 flip-flops and the buffer that re-shares V 128. At
61 MHz an AES call takes about 31 µs and a generate request about 122 µs.
