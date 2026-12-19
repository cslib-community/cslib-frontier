/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.MerkleDamgard.LengthPadding
public import CslibFrontier.Crypto.Computational.MerkleDamgard.LengthStrengthened
public import CslibFrontier.Crypto.Primitives.Hash.HMAC
public import CslibFrontier.Crypto.Primitives.Hash.Keccak.SHAKE128
public import CslibFrontier.Crypto.Primitives.Hash.MGF1
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
-- Unfolds unexposed `sha256Pad` and `sha512Pad` for kernel block-boundary checks.
import all CslibFrontier.Crypto.Primitives.Hash.SHA2

/-!
# Wycheproof-style adversarial edge-case vectors: hash functions, MACs, and padding

Kernel-checked adversarial edge-case theorems for SHA-2 padding/domains, HMAC, MGF1, Keccak-p[1600]
/ SHA-3 / SHAKE, generic Sponge constructions, and length-strengthened Merkle–Damgård padding,
covering all six Wycheproof failure categories:

1. **Non-canonical lengths & malformed encodings:** HMAC equivalent zero-padded keys (empty key vs.
   full-block all-zero key) and unseparated MGF1/XOF output lengths.
2. **Truncated & oversized inputs:** FIPS 180-4 `ValidSHA256Input` (`2 ^ 61 - 1` vs. `2 ^ 61`) and
   `ValidSHA512Input` (`2 ^ 125 - 1` vs. `2 ^ 125`) boundaries, plus off-by-one SHA-256 (`55`/`56`,
   `119`/`120`), SHA-512 (`111`/`112`), Keccak `pad10*1` (`r - 2`/`r - 1`), and Merkle–Damgård
   (`3`/`4` bits at `n = 8`) block-spill boundaries.
3. **Empty / zero / all-ones edge cases:** empty-message SHA-256 padding layout, zero-state fixed
   point of `Keccak.{theta,rho,pi,chi}` broken by `iota`, and empty/zero/all-ones byte expansions.
4. **1-bit & 1-byte tamper / avalanche checks:** 1-bit input flips in `sha256Pad`,
   `Keccak.byteBitsLE`, `Keccak.round`, and concrete `lengthStrengthenedMD`.
5. **Domain-separation & framing collision attacks:** `0x80` delimiter-injection rejection in
   `sha256Pad`, SHA-3 (`01`) vs. SHAKE (`1111`) domain-separation suffix separation, Merkle–Damgård
   suffix-freeness defeating length-extension attacks, and an explicit Sponge capacity-collision
   extension attack.
6. **Boundary overflows & modular wraparound:** silent 64-bit length-field wraparound in `sha256Pad`
   at `2 ^ 61` bytes and silent trailing-bit truncation in `mdLengthBlocks` when
   `mdLengthBlockCount n msg ≥ 2 ^ (n / 2)`.
-/

public section

namespace CslibFrontierTests.Crypto.AdversarialVectors.HashAndMAC

open Cslib Cslib.Crypto Cslib.Crypto.SHA2 Cslib.Crypto.HMAC Cslib.Crypto.MGF1
open Cslib.Crypto.Keccak Cslib.Crypto.Sponge

/-! ## SHA-256 & SHA-512 domain, padding, and overflow boundaries -/

/-- FIPS 180-4 SHA-256 input-domain boundary: `2 ^ 61 - 1` bytes (`< 2 ^ 64` bits) is valid while
`2 ^ 61` bytes (`= 2 ^ 64` bits) is rejected. -/
theorem sha256_domain_boundary_valid_vs_invalid :
    (∀ m : List Byte, m.length = 2 ^ 61 - 1 → ValidSHA256Input m) ∧
      (∀ m : List Byte, m.length = 2 ^ 61 → ¬ ValidSHA256Input m) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩ <;> simp [ValidSHA256Input, hm]

/-- FIPS 180-4 SHA-512 input-domain boundary: `2 ^ 125 - 1` bytes (`< 2 ^ 128` bits) is valid while
`2 ^ 125` bytes (`= 2 ^ 128` bits) is rejected. -/
theorem sha512_domain_boundary_valid_vs_invalid :
    (∀ m : List Byte, m.length = 2 ^ 125 - 1 → ValidSHA512Input m) ∧
      (∀ m : List Byte, m.length = 2 ^ 125 → ¬ ValidSHA512Input m) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩ <;> simp [ValidSHA512Input, hm]

/-- Off-by-one SHA-256 block-padding boundaries: `0` and `55` bytes fit in one 64-byte block,
`56` and `64` and `119` bytes occupy two blocks (`128` bytes), and `120` bytes spills to three
blocks (`192` bytes). -/
theorem sha256Pad_block_boundaries :
    (sha256Pad []).length = 64 ∧
      (sha256Pad (List.replicate 55 0)).length = 64 ∧
      (sha256Pad (List.replicate 56 0)).length = 128 ∧
      (sha256Pad (List.replicate 63 0)).length = 128 ∧
      (sha256Pad (List.replicate 64 0)).length = 128 ∧
      (sha256Pad (List.replicate 119 0)).length = 128 ∧
      (sha256Pad (List.replicate 120 0)).length = 192 := by
  simp only [sha256Pad, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, FixedBytes.length_toList]
  decide

/-- Off-by-one SHA-512 block-padding boundaries: `0` and `111` bytes fit in one 128-byte block,
while `112`, `127`, and `128` bytes occupy two blocks (`256` bytes). -/
theorem sha512Pad_block_boundaries :
    (sha512Pad []).length = 128 ∧
      (sha512Pad (List.replicate 111 0)).length = 128 ∧
      (sha512Pad (List.replicate 112 0)).length = 256 ∧
      (sha512Pad (List.replicate 127 0)).length = 256 ∧
      (sha512Pad (List.replicate 128 0)).length = 256 := by
  simp only [sha512Pad, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, FixedBytes.length_toList]
  decide

/-- Exact 64-byte FIPS 180-4 padding layout for the empty message: leading `0x80`, 55 zero bytes,
and eight zero bytes for the 64-bit zero bit length. -/
theorem sha256Pad_empty_exact_layout :
    sha256Pad [] = [0x80] ++ List.replicate 55 (0 : Byte) ++ List.replicate 8 (0 : Byte) := by
  have hlen : (natToFixedBytesBE 8 0).toList = List.replicate 8 (0 : Byte) := by
    have h := i2osp_eq_natToFixedBytesBE (len := 8) (n := 0) (by decide)
    have h0 : i2osp 8 0 = some (List.replicate 8 (0 : Byte)) := by decide
    exact Option.some.inj (h.symm.trans h0)
  simp [sha256Pad, hlen]

/-- Adversarial `0x80` delimiter injection and 1-bit message flips produce distinct SHA-256 padded
blocks: `sha256Pad [] ≠ sha256Pad [0x80]`, `sha256Pad [] ≠ sha256Pad [0x00]`, and
`sha256Pad [0x00] ≠ sha256Pad [0x01]`. -/
theorem sha256Pad_delimiter_and_bitFlip_separated :
    sha256Pad [] ≠ sha256Pad [0x80] ∧
      sha256Pad [] ≠ sha256Pad [0x00] ∧
      sha256Pad [0x00] ≠ sha256Pad [0x01] := by
  have h0 : (natToFixedBytesBE 8 0).toList = [0, 0, 0, 0, 0, 0, 0, 0] :=
    Option.some.inj ((i2osp_eq_natToFixedBytesBE (by decide)).symm.trans (by decide))
  have h8 : (natToFixedBytesBE 8 8).toList = [0, 0, 0, 0, 0, 0, 0, 8] :=
    Option.some.inj ((i2osp_eq_natToFixedBytesBE (by decide)).symm.trans (by decide))
  simp only [sha256Pad, List.length_nil, List.length_singleton, Nat.mul_zero, Nat.mul_one, h0, h8]
  decide

/-- Modular wraparound in the SHA-256 64-bit length field: at `2 ^ 61` bytes (one byte outside
`ValidSHA256Input`), `8 * (2 ^ 61) = 2 ^ 64` wraps silently to `0` in `natToFixedBytesBE 8`. -/
theorem sha256_lengthField_u64_wraparound :
    os2ip (natToFixedBytesBE 8 (8 * 2 ^ 61)).toList = 0 ∧
      os2ip (natToFixedBytesBE 8 (8 * (2 ^ 61 - 1))).toList = 2 ^ 64 - 8 := by
  simp only [os2ip_natToFixedBytesBE]
  decide

/-- Exact 64-bit length suffixes at the SHA-256 55-byte (`440`-bit) vs. 56-byte (`448`-bit)
single-to-two-block transition. -/
theorem sha256_lengthSuffix_55_vs_56_bytes :
    (natToFixedBytesBE 8 (8 * 55)).toList = [0, 0, 0, 0, 0, 0, 0x01, 0xb8] ∧
      (natToFixedBytesBE 8 (8 * 56)).toList = [0, 0, 0, 0, 0, 0, 0x01, 0xc0] := by
  refine ⟨?_, ?_⟩
  · exact Option.some.inj ((i2osp_eq_natToFixedBytesBE (by decide)).symm.trans (by decide))
  · exact Option.some.inj ((i2osp_eq_natToFixedBytesBE (by decide)).symm.trans (by decide))

/-! ## HMAC equivalent-key pitfall & MGF1 prefix-consistency checks -/

/-- Wycheproof HMAC equivalent-key edge case: trailing zero bytes up to the 64-byte SHA-256 block
size yield identical HMAC-SHA-256 tags, so `[]` and `List.replicate 64 0` are equivalent keys. -/
theorem hmacSHA256_zeroPadding_keyEquivalence (msg : List Byte) :
    hmacSHA256 (List.replicate 64 0) msg = hmacSHA256 [] msg ∧
      hmacSHA256 ([0x0b] ++ List.replicate 63 0) msg = hmacSHA256 [0x0b] msg := by
  refine ⟨?_, hmacSHA256_append_zeros [0x0b] msg 63 (by decide)⟩
  simpa using hmacSHA256_append_zeros [] msg 64 (by decide)

/-- Trailing zero bytes up to the 128-byte SHA-512 block size yield identical HMAC-SHA-512 tags. -/
theorem hmacSHA512_zeroPadding_keyEquivalence (msg : List Byte) :
    hmacSHA512 (List.replicate 128 0) msg = hmacSHA512 [] msg ∧
      hmacSHA512 ([0xaa, 0xbb] ++ List.replicate 126 0) msg = hmacSHA512 [0xaa, 0xbb] msg := by
  refine ⟨?_, hmacSHA512_append_zeros [0xaa, 0xbb] msg 126 (by decide)⟩
  simpa using hmacSHA512_append_zeros [] msg 128 (by decide)

/-- MGF1-SHA-256 output length does not domain-separate masks: requesting 64 bytes (or 33 bytes
crossing the second counter block) preserves the exact 32-byte prefix, and length `0` is empty. -/
theorem mgf1SHA256_zero_and_prefix_truncation (seed : List Byte) :
    (mgf1SHA256 seed 0).toList = [] ∧
      Fin.take 32 (by decide) (mgf1SHA256 seed 64) = mgf1SHA256 seed 32 ∧
      Fin.take 32 (by decide) (mgf1SHA256 seed 33) = mgf1SHA256 seed 32 :=
  ⟨rfl, mgf1SHA256_prefix seed (by decide), mgf1SHA256_prefix seed (by decide)⟩

/-- MGF1-SHA-512 output length does not domain-separate masks across the 64-byte counter boundary.
-/
theorem mgf1SHA512_prefix_truncation (seed : List Byte) :
    (mgf1SHA512 seed 0).toList = [] ∧
      Fin.take 64 (by decide) (mgf1SHA512 seed 65) = mgf1SHA512 seed 64 :=
  ⟨rfl, mgf1SHA512_prefix seed (by decide)⟩

/-! ## Keccak-p[1600], pad10*1, SHA-3 / SHAKE domain separation, and XOF prefixes -/

/-- FIPS 202 LSB-first byte expansion handles `0x00` and `0xff`, reverses bit order relative to
big-endian `byteBitsBE` (`0x01` vs. `0x80`), and responds to 1-bit flips. -/
theorem keccak_byteBitsLE_edges_and_bitOrder :
    byteBitsLE 0x00 = List.replicate 8 false ∧
      byteBitsLE 0xff = List.replicate 8 true ∧
      byteBitsLE 0x01 ≠ byteBitsBE 0x01 ∧
      byteBitsLE 0x01 = byteBitsBE 0x80 ∧
      bitsToByteLE (byteBitsLE 0x00) ≠ bitsToByteLE (byteBitsLE 0x01) := by
  decide

/-- FIPS 202 `pad10*1(x, m)` boundary spill: at `m = x - 2` padding is the minimal 2-bit word
`[true, true]`, while at `m = x - 1` (one bit past) padding wraps into an entire extra `x`-bit
block (`x + 1` bits total). -/
theorem keccak_pad10star1_boundary_spill :
    pad10star1 16 14 = [true, true] ∧
      (pad10star1 16 15).length = 17 ∧
      (pad10star1 1344 1342).length = 2 ∧
      (pad10star1 1344 1343).length = 1345 ∧
      (pad10star1 1088 1086).length = 2 ∧
      (pad10star1 1088 1087).length = 1089 ∧
      (pad10star1 576 574).length = 2 ∧
      (pad10star1 576 575).length = 577 := by
  simp only [pad10star1, List.cons_append, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil]
  decide

/-- SHA3-512, SHAKE256, and SHAKE128 have pairwise-distinct sponge rate/capacity layouts, and the
SHA-3 (`01`) vs. SHAKE (`1111`) domain-separation suffixes yield distinct leading pad bytes (`0x06`
vs. `0x1f`) on the empty message. -/
theorem keccak_domainSeparation_layouts_and_suffixes :
    sha3512Layout ≠ shake256Layout ∧
      sha3512Layout ≠ shake128Layout ∧
      shake256Layout ≠ shake128Layout ∧
      bitsToByteLE ([false, true] ++ pad10star1 576 2) = 0x06 ∧
      bitsToByteLE ([true, true, true, true] ++ pad10star1 1088 4) = 0x1f := by
  have h572 : List.replicate 572 false =
      [false, false, false, false, false] ++ List.replicate 567 false := by
    rw [show [false, false, false, false, false] = List.replicate 5 false from rfl,
      ← List.replicate_add]
  have h1082 : List.replicate 1082 false =
      [false, false, false] ++ List.replicate 1079 false := by
    rw [show [false, false, false] = List.replicate 3 false from rfl, ← List.replicate_add]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_, ?_⟩
  · have := congrArg SpongeLayout.rateLanes h
    simp [sha3512Layout, shake256Layout] at this
  · have := congrArg SpongeLayout.rateLanes h
    simp [sha3512Layout, shake128Layout] at this
  · have := congrArg SpongeLayout.rateLanes h
    simp [shake256Layout, shake128Layout] at this
  · simp only [bitsToByteLE, pad10star1, show (576 - (2 + 2) % 576) % 576 = 572 by decide, h572,
      List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero]
    apply Fin.ext
    dsimp only
    decide
  · simp only [bitsToByteLE, pad10star1, show (1088 - (4 + 2) % 1088) % 1088 = 1082 by decide,
      h1082, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero]
    apply Fin.ext
    dsimp only
    decide

/-- All-zero 25-lane Keccak-p[1600] state. -/
def zeroKeccakState : Keccak.State := Vector.replicate 25 0

/-- Keccak-p[1600] state with a single bit set in lane `(0, 0)`. -/
def oneBitKeccakState : Keccak.State :=
  Vector.ofFn fun lane => if lane.val = 0 then (1 : Keccak.Lane) else 0

/-- Zero-state symmetry and round-constant breaking: `theta`, `rho`, `pi`, and `chi` each fix the
all-zero Keccak state, while `iota` (round 0 constant `0x01`) breaks the zero fixed point. -/
theorem keccak_zeroState_fixed_until_iota :
    theta zeroKeccakState = zeroKeccakState ∧
      rho zeroKeccakState = zeroKeccakState ∧
      pi zeroKeccakState = zeroKeccakState ∧
      chi zeroKeccakState = zeroKeccakState ∧
      getLane (Keccak.round (roundConstants.getD 0 0) zeroKeccakState) 0 0 = 1 := by
  decide +kernel

/-- Single-bit tamper avalanche in Keccak-p[1600] round 0: flipping bit 0 of lane `(0, 0)` changes
the column-parity diffusion `theta` and the full round output in multiple lanes. -/
theorem keccak_singleBit_tamper_round_avalanche :
    theta oneBitKeccakState ≠ theta zeroKeccakState ∧
      Keccak.round (roundConstants.getD 0 0) oneBitKeccakState ≠
        Keccak.round (roundConstants.getD 0 0) zeroKeccakState := by
  decide +kernel

/-- XOF prefix consistency for SHAKE128 and SHAKE256: requesting `0` bytes produces `[]`, and a
longer squeeze preserves the exact shorter prefix (output length alone does not domain-separate). -/
theorem keccak_xof_prefix_consistency (msg : List (Fin 256)) :
    shake128 msg 0 = [] ∧
      shake256 msg 0 = [] ∧
      (shake128 msg 64).take 32 = shake128 msg 32 ∧
      (shake256 msg 64).take 32 = shake256 msg 32 :=
  ⟨List.eq_nil_of_length_eq_zero (length_shake128 msg 0),
    List.eq_nil_of_length_eq_zero (length_shake256 msg 0),
    take_shake128 msg (by decide),
    take_shake256 msg (by decide)⟩

/-- Keccak-p[1600] `rho` rotation and `pi` lane-permutation diffusion on non-origin lane `(1, 0)`:
`rotationOffset 1 0 = 1` rotates bit `0` to bit `1`, and `pi` relocates lane `(1, 0)` to `(0, 2)`.
-/
theorem keccak_rho_pi_nonOrigin_diffusion :
    let st : Keccak.State := Vector.ofFn fun lane => if lane.val = 1 then (1 : Keccak.Lane) else 0
    getLane (rho st) 1 0 = 2 ∧
      getLane (pi (rho st)) 0 2 = 2 ∧
      getLane (pi (rho st)) 1 0 = 0 := by
  decide +kernel

/-- Rate/capacity lane-index boundary for SHAKE128 (`21` rate lanes, `4` capacity lanes) and
SHAKE256 (`17` rate lanes, `8` capacity lanes). -/
theorem keccak_shake_rate_capacity_lane_boundaries :
    shake128Layout.rateLanes = 21 ∧
      shake128Layout.capacityLanes = 4 ∧
      shake256Layout.rateLanes = 17 ∧
      shake256Layout.capacityLanes = 8 ∧
      sha3512Layout.rateLanes = 9 ∧
      sha3512Layout.capacityLanes = 16 := by
  decide

/-! ## Sponge capacity-collision extension attack -/

/-- Toy 4-bit sponge permutation (`2`-bit rate, `2`-bit capacity) with an intentional capacity
collision `(0, 0)` vs. `(b1, 0)` after one absorption step. -/
def toySpongePerm : BitString 2 × BitString 2 → BitString 2 × BitString 2 :=
  fun (r, c) => (r + ![true, false], c)

/-- Concrete Sponge capacity-collision extension attack: because `toySpongePerm` leaves the capacity
unchanged across two distinct prefixes `a = [![false, false]]` and `a' = [![true, true]]`,
appending a compensating block extends the inner capacity collision into a full output collision on
distinct two-block messages. -/
theorem sponge_capacityCollision_extends_to_fullCollision :
    let b0 : BitString 2 := ![false, false]
    let b1 : BitString 2 := ![true, true]
    let comp : BitString 2 :=
      -(absorb toySpongePerm [b1]).1 + ((absorb toySpongePerm [b0]).1 + b0)
    [b0, b0] ≠ [b1, comp] ∧
      hashBlocks toySpongePerm Prod.fst 2 [b0, b0] =
        hashBlocks toySpongePerm Prod.fst 2 [b1, comp] := by
  refine ⟨by decide, ?_⟩
  have hcap : (absorb toySpongePerm [![false, false]]).2 =
      (absorb toySpongePerm [![true, true]]).2 := by
    decide
  have habs := absorb_eq_of_capacity_eq toySpongePerm hcap ![false, false] []
  simpa [hashBlocks] using congrArg (squeeze toySpongePerm Prod.fst 2) habs

/-- Absorbing the empty block list leaves the sponge at state `0`, distinct from absorbing one
all-zero block whenever `P 0 ≠ 0`. -/
theorem sponge_empty_vs_zeroBlock_distinct :
    absorb toySpongePerm [] ≠ absorb toySpongePerm [0] := by
  decide

/-! ## Merkle–Damgård length-strengthened padding and overflow boundaries -/

/-- Off-by-one block boundaries of `mdLengthPad` at block size `n = 8` (length field `4` bits):
empty and 3-bit messages fit in 1 block (`8` bits), while a 4-bit message spills to 2 blocks (`16`
bits). -/
theorem mdLengthPad_block_boundaries_n8 :
    mdLengthBlockCount 8 [] = 1 ∧
      (mdLengthPad 8 []).length = 8 ∧
      mdLengthBlockCount 8 [false, false, false] = 1 ∧
      (mdLengthPad 8 [false, false, false]).length = 8 ∧
      mdLengthBlockCount 8 [false, false, false, false] = 2 ∧
      (mdLengthPad 8 [false, false, false, false]).length = 16 := by
  decide

/-- Suffix-freeness defeats length-extension attacks: within the valid block-count domain (`< 16`
blocks at `n = 8`), `mdLengthBlocks 8 [true]` is not a suffix of `mdLengthBlocks 8 [false, true]`
or `mdLengthBlocks 8 [true, false]`. -/
theorem mdLengthBlocks_lengthExtension_suffix_rejected :
    ¬ (mdLengthBlocks 8 [true] <:+ mdLengthBlocks 8 [false, true]) ∧
      ¬ (mdLengthBlocks 8 [true] <:+ mdLengthBlocks 8 [true, false]) := by
  decide

/-- Single-bit tamper, trailing-zero extension, and `1`-delimiter injection all yield distinct
length-strengthened block sequences at `n = 8`. -/
theorem mdLengthBlocks_tamper_and_delimiter_separated :
    mdLengthBlocks 8 [] ≠ mdLengthBlocks 8 [true] ∧
      mdLengthBlocks 8 [false] ≠ mdLengthBlocks 8 [true] ∧
      mdLengthBlocks 8 [true] ≠ mdLengthBlocks 8 [true, false] := by
  decide

/-- Boundary overflow in `mdLengthBlocks`: at `n = 4` (2-bit length field, max `3` blocks), a
10-bit message produces `mdLengthBlockCount = 4 = 2 ^ 2`, causing `mdLengthPad` to grow to 17 bits
while `mdLengthBlocks` silently truncates the trailing bit (`flatten ≠ mdLengthPad`). -/
theorem mdLengthBlocks_lengthField_overflow_truncation :
    let msg : List Bool := List.replicate 10 false
    mdLengthBlockCount 4 msg = 4 ∧
      (mdLengthPad 4 msg).length = 17 ∧
      (mdLengthBlocks 4 msg).flatten.length = 16 ∧
      (mdLengthBlocks 4 msg).flatten ≠ mdLengthPad 4 msg := by
  decide

/-- Toy 4-bit keyed compression function XORing key, chaining state, and rotated message block for
concrete `lengthStrengthenedMD` avalanche checks. -/
def toyCompress4 (k x : List Bool) : List Bool :=
  let c := x.take 4
  let m := x.drop 4
  let mRot := m.drop 1 ++ m.take 1
  List.zipWith Bool.xor k (List.zipWith Bool.xor c mRot)

/-- Flipping a single message bit or key bit changes the `lengthStrengthenedMD` digest under
`toyCompress4`. -/
theorem lengthStrengthenedMD_singleBit_tamper :
    let k : List Bool := [true, false, true, false]
    let k' : List Bool := [false, false, true, false]
    lengthStrengthenedMD toyCompress4 k [false] ≠ lengthStrengthenedMD toyCompress4 k [true] ∧
      lengthStrengthenedMD toyCompress4 k [true] ≠ lengthStrengthenedMD toyCompress4 k' [true] := by
  decide

/-- All-ones bit-string inputs at the `n = 8` Merkle–Damgård block boundary (`3` vs. `4` true bits)
spill from 1 to 2 blocks and stay distinct from all-zero inputs of equal length. -/
theorem mdLengthBlocks_allOnes_boundary_and_zero_separation :
    mdLengthBlockCount 8 (List.replicate 3 true) = 1 ∧
      mdLengthBlockCount 8 (List.replicate 4 true) = 2 ∧
      mdLengthBlocks 8 (List.replicate 3 true) ≠ mdLengthBlocks 8 (List.replicate 3 false) := by
  decide

end CslibFrontierTests.Crypto.AdversarialVectors.HashAndMAC
