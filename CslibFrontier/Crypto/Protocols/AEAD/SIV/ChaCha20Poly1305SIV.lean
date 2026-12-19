/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
public import CslibFrontier.Crypto.Primitives.ByteString.Xor
public import CslibFrontier.Crypto.Protocols.AEAD.SIV
import CslibFrontier.Crypto.Primitives.ByteString.Uniform

/-!
# C2SP ChaCha20-Poly1305-SIV (`c2sp.org/chacha20-poly1305-siv`)

This module formalizes the C2SP `ChaCha20-Poly1305-SIV` (`CCP-SIV`) misuse-resistant,
key-committing AEAD specification ([C2SPChaCha20Poly1305SIV], v0.0.1 by Samuel Lucas, pinned to
`C2SP/C2SP@036496465e60816d209d67dbf550e5f3d7c79d81`) on top of the Layer-A SIV engine
(`CslibFrontier.Crypto.Protocols.AEAD.SIV`) and RFC 8439 ChaCha20/Poly1305 ([RFC8439]).

## Specification mapping ([C2SPChaCha20Poly1305SIV], [RFC8439])

1. **Constants and types ([C2SPChaCha20Poly1305SIV] lines 82–90):**
   * `keyLen = 32` (`K_LEN`), `nonceLen = 16` (`N_LEN`), `tagLen = 32` (`T_LEN`),
     `poly1305TagLen = 16`, `chachaBlockLen = 64`, `chachaNonceLen = 12`,
     `maxAdLen = 2 ^ 38` (`A_MAX`), `maxPlaintextLen = 2 ^ 38` (`P_MAX`),
     `maxCiphertextLen = maxPlaintextLen + tagLen` (`C_MAX`).
   * Parameterized over any RFC 8439 ChaCha20 64-byte block function
     `ChaChaBlockFn := Key → Counter32 → ChaChaNonce → ChaChaBlock` and raw Poly1305 MAC
     `Poly1305Fn := Key → List Byte → Poly1305Tag`, together with executable RFC 8439 reference
     instantiations `rfc8439ChaChaBlock` ([RFC8439] Section 2.3) and `rfc8439Poly1305`
     ([RFC8439] Section 2.5).

2. **Exact framing, subkey derivation, and RFC 8439 Poly1305 padding (lines 71–81, 123–178):**
   * `splitNonce16` splits a 16-byte nonce or Poly1305 tag into `(ReadLE32(x[0..4]), x[4..16])`
     with inverse `joinNonce16` (`splitNonce16_bijective`).
   * `lo32` (`b[0..32]`) and `hi32` (`b[32..64]`) split each 64-byte ChaCha20 block into
     independent halves (`block64Equiv`).
   * `poly1305AeadInput ad pt` implements the exact RFC 8439 AEAD MAC layout ([RFC8439]
     Section 2.8) `ad || pad16(ad) || pt || pad16(pt) || LE64(|ad|) || LE64(|pt|)`, proved
     16-byte-aligned (`dvd_length_poly1305AeadInput`) and strictly injective on all inputs shorter
     than `2 ^ 64` bytes (`poly1305AeadInput_injective`), hence on all spec-admissible inputs
     (`poly1305AeadInput_injective_of_spec_bounds`).
   * `ccpSivCipher` instantiates `singleKeySIVCipher` with:
     - `subkeys = ChaCha20(key, ReadLE32(nonce[0..4]), nonce[4..16], allZeros)`
     - `poly1305Tag = Poly1305(subkeys[0..32], poly1305AeadInput ad pt)`
     - `tag = ChaCha20(subkeys[32..64], ReadLE32(poly1305Tag[0..4]),`
       `poly1305Tag[4..16], allZeros)[0..32]`
     - `encKey = ChaCha20(subkeys[32..64], ReadLE32(tag[0..4]), tag[4..16], allZeros)[32..64]`
     - `ciphertext = ChaCha20(encKey, 0, tag[16..28], pt)`
     `ccpSivCipher` is deliberately totalized over arbitrary `List Byte` inputs (beyond `maxAdLen`
     and `maxPlaintextLen`), while framing injectivity and `CMT-4` trichotomy explicitly track
     length bounds (`poly1305AeadInput_injective_of_spec_bounds`, `ccpSivCipher_cmt4_extract`).
   * `appendTag` / `splitTag` formalize the concatenated `ciphertext || tag` wire layout (line 119).

3. **Correctness and key/context commitment (canonical `NonceCipher` `CMT-1` / `CMT-4`, modeled on
   [BellareHoang2022]; spec lines 42, 196, 226–236):**
   * `correct_ccpSivCipher` and `decrypt_ccpSivCipher_eq_some_iff_encrypt` establish exact
     decryption correctness and decrypt-iff-encrypt equivalence for any `ChaChaBlockFn` and
     `Poly1305Fn`.
   * `ccpSivCipher_cmt2_extract`, `ccpSivCipher_cmt1_extract`, and
     `succProbability_cmt1Experiment_ccpSivCipher_le` prove that every `CMT-2` / canonical
     `NonceCipher.IsCMT1Collision` break against `ccpSivCipher` explicitly extracts a collision in
     either the subkey map `ccpSivSubkeyCommit` (`subkeys[32..64]`) or the tag map
     `ccpSivTagCommit` (`tag[0..32]`).
   * `ccpSivCipher_cmt4_extract` shows that any canonical `NonceCipher.IsCMT4Collision` break on
     admissible-length inputs yields a collision in `ccpSivSubkeyCommit`, `ccpSivTagCommit`, or
     keyed `poly1305` on distinct framed inputs; conversely,
     `exists_cmt4Collision_of_weakPoly1305` exhibits an explicit `CMT-4` collision when Poly1305 is
     constant on a weak key ([RFC8439] Appendix A.3; spec line 236), formalizing why plain
     `ChaCha20-Poly1305-SIV` is not context-committing (lines 42, 226).
   * `hteCcpSivCipher_cmt4_extract` and `succProbability_cmt4Experiment_hteCcpSivCipher_le` prove
     that the Hash-then-Encrypt wrapper `hteCcpSivCipher` ([C2SPChaCha20Poly1305SIV] line 196;
     modeled on [BellareHoang2022]) achieves canonical `NonceCipher.cmt4Experiment` security from
     collision resistance of `hCtx`, `ccpSivSubkeyCommit`, and `ccpSivTagCommit` without relying on
     Poly1305 collision resistance.

4. **Key-split SIV MRAE instantiation ([RogawayShrimpton2006], full version Sections 3–4, 7,
   Appendix B):**
   * `ccpSivSplitCipher` instantiates Layer-A `sivCipher` on fixed-length `FixedBytes aLen` /
     `FixedBytes mLen` inputs with `ccpSivS2VFixed` under key `k₁` and `ccpSivEncFixed` using an
     independent static `tagKey` `k₂` directly (omitting per-nonce `ccpSivTagKey` derivation,
     explicitly modeling the key-split SIV paradigm rather than claiming a single-key multi-nonce
     reduction for `ccpSivCipher` where `subkeys[32..64]` is shared across `lo32`/`hi32` ChaCha20
     halves), yielding `mraeCPAAdvantage_ccpSivSplitCipher_le` and single-forgery
     `mraeIntCtxtAdvantage_ccpSivSplitCipher_le` with exact 256-bit forgery floor `(2 ^ 256)⁻¹`.

5. **End-to-end executable RFC 8439 test vectors (lines 298–401):**
   * Section 7 instantiates `ccpSivCipher` with pure executable `rfc8439ChaChaBlock` and
     `rfc8439Poly1305` and verifies Official C2SP Test Vectors 1 (`0B` AD, `0B` PT), 5 (`12B` AD,
     `114B` PT, exercising non-16-aligned padding and multi-block stream counters `ctr = 0` and
     `ctr = 1`), and 6 (`32B` AD, `32B` PT, plus wire format), as well as tampered-parameter
     rejection across all five parameters (single-bit flips on key, nonce, ciphertext, and tag, and
     empty-AD substitution on associated data).

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.keyLen`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.nonceLen`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.tagLen`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.maxAdLen`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.maxPlaintextLen`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.maxCiphertextLen`: specification constants.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.readLE32`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.writeLE32`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.splitNonce16`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.joinNonce16`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.lo32`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.hi32`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.tagEncKeyInput`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.tagEncNonce`: byte-level framing and
  slicing operations.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.pad16`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.writeLE64`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.poly1305AeadInput`: RFC 8439 Poly1305 AEAD
  padding and length framing.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.chacha20Encrypt`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.chacha20EncryptFixed`: ChaCha20 XOR stream
  encryption over an abstract 64-byte block function.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivSubkeys`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivS2V`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivStreamEnc`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivCipher`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.appendTag`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.splitTag`: exact `ChaCha20-Poly1305-SIV`
  AEAD scheme and wire-format tag concatenation.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivSubkeyCommit`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivTagCommit`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.hteCcpSivCipher`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivSplitCipher`: committing maps,
  Hash-then-Encrypt wrapper, and key-split fixed-length SIV instantiation.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.rfc8439ChaChaBlock`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.rfc8439Poly1305`: pure executable RFC 8439
  ChaCha20 block and Poly1305 MAC reference instantiations.

## Main results

* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.splitNonce16_bijective`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.poly1305AeadInput_injective`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.poly1305AeadInput_injective_of_spec_bounds`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.dvd_length_poly1305AeadInput`: strict
  framing bijectivity, alignment, and injectivity.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.correct_ccpSivCipher`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.decrypt_ccpSivCipher_eq_some_iff_encrypt`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.splitTag_appendTag`: exact correctness and
  wire-format round-trip.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivCipher_cmt2_extract`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivCipher_cmt1_extract`,
  `succProbability_cmt1Experiment_ccpSivCipher_le`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivCipher_cmt4_extract`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.exists_cmt4Collision_of_weakPoly1305`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.hteCcpSivCipher_cmt4_extract`,
  `succProbability_cmt4Experiment_hteCcpSivCipher_le`:
  key commitment, weak-key non-`CMT-4` witness, and `HtE` context-commitment lifting.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.mraeCPAAdvantage_ccpSivSplitCipher_le`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.mraeIntCtxtAdvantage_ccpSivSplitCipher_le`:
  key-split SIV MRAE-CPA and single-forgery MRAE INT-CTXT bounds with exact 256-bit forgery floor
  `(2 ^ 256)⁻¹`.

## References

* [S. Lucas, *ChaCha20-Poly1305-SIV*, C2SP v0.0.1][C2SPChaCha20Poly1305SIV], Sections "Conventions
  and Definitions" (lines 65–90), "The ChaCha20-Poly1305-SIV Algorithm" (lines 91–178), "Security
  Considerations" (lines 180–239), and "Test Vectors" (lines 298–401).
* [Y. Nir and A. Langley, *ChaCha20 and Poly1305 for IETF Protocols*, RFC 8439][RFC8439], Sections
  2.3–2.6, 2.8, and Appendix A.3.
* [P. Rogaway and T. Shrimpton, *A Provable-Security Treatment of the Key-Wrap Problem*,
  EUROCRYPT 2006][RogawayShrimpton2006], full version (ePrint 2006/221, Aug. 2007), Sections 3–4,
  7, and Appendix B (Definition 1, Theorem 2, Definition 5, Propositions 8–9).
* [M. Bellare and V. T. Hoang, *Efficient Schemes for Committing Authenticated Encryption*,
  EUROCRYPT 2022][BellareHoang2022], full version (July 23, 2024, ePrint 2022/268), Section 3
  (Figure 4 p. 11, Figure 6 & Theorem 3.1 p. 13).
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV

open Cslib.Crypto Cslib.Crypto.Protocols.AEAD.SIV Cslib.Probability
open scoped NNReal

/-! ### Section 1: Specification constants and byte-string types -/

/-- `K_LEN`: encryption key length in bytes (32 bytes = 256 bits; [C2SPChaCha20Poly1305SIV]
line 84). -/
@[expose] def keyLen : ℕ := 32

/-- `N_LEN`: nonce length in bytes (16 bytes = 128 bits; [C2SPChaCha20Poly1305SIV] line 85). -/
@[expose] def nonceLen : ℕ := 16

/-- `A_MAX`: maximum associated data length in bytes (`2 ^ 38` = 256 GiB;
[C2SPChaCha20Poly1305SIV] line 86). -/
@[expose] def maxAdLen : ℕ := 2 ^ 38

/-- `P_MAX`: maximum plaintext length in bytes (`2 ^ 38` = 256 GiB; [C2SPChaCha20Poly1305SIV]
line 87). -/
@[expose] def maxPlaintextLen : ℕ := 2 ^ 38

/-- `T_LEN`: authentication tag length in bytes (32 bytes = 256 bits; [C2SPChaCha20Poly1305SIV]
line 88). -/
@[expose] def tagLen : ℕ := 32

/-- `C_MAX`: maximum combined ciphertext-plus-tag length in bytes (`P_MAX + T_LEN`;
[C2SPChaCha20Poly1305SIV] line 89). -/
@[expose] def maxCiphertextLen : ℕ := maxPlaintextLen + tagLen

/-- Poly1305 authenticator output length in bytes (16 bytes = 128 bits). -/
@[expose] def poly1305TagLen : ℕ := 16

/-- ChaCha20 keystream block length in bytes (64 bytes = 512 bits). -/
@[expose] def chachaBlockLen : ℕ := 64

/-- RFC 8439 ChaCha20 nonce length in bytes (12 bytes = 96 bits). -/
@[expose] def chachaNonceLen : ℕ := 12

/-- 32-byte (256-bit) encryption or subkey. -/
abbrev Key := FixedBytes 32

/-- 16-byte (128-bit) ChaCha20-Poly1305-SIV nonce. -/
abbrev Nonce := FixedBytes 16

/-- 32-byte (256-bit) ChaCha20-Poly1305-SIV authentication tag. -/
abbrev Tag := FixedBytes 32

/-- 16-byte (128-bit) Poly1305 tag. -/
abbrev Poly1305Tag := FixedBytes 16

/-- 64-byte (512-bit) ChaCha20 block output. -/
abbrev ChaChaBlock := FixedBytes 64

/-- 12-byte (96-bit) RFC 8439 ChaCha20 nonce. -/
abbrev ChaChaNonce := FixedBytes 12

/-- Unsigned 32-bit ChaCha20 block counter (`uint32`). -/
abbrev Counter32 := Fin (2 ^ 32)

/-- Abstract RFC 8439 ChaCha20 single-block function `(key, counter, nonce12) ↦ 64-byte block`
(equivalently `ChaCha20(key, counter, nonce12, ByteArray(64))`). -/
abbrev ChaChaBlockFn := Key → Counter32 → ChaChaNonce → ChaChaBlock

/-- Abstract raw RFC 8439 Poly1305 MAC `(key32, framedMsg) ↦ 16-byte tag`. -/
abbrev Poly1305Fn := Key → List Byte → Poly1305Tag

/-! ### Section 2: `ReadLE32`, exact block/nonce/tag slicing, and ChaCha20 XOR stream -/

/-- `ReadLE32(a)`: little-endian conversion of 4 bytes into an unsigned 32-bit counter
([C2SPChaCha20Poly1305SIV] line 76). -/
@[expose] def readLE32 (b : FixedBytes 4) : Counter32 :=
  ⟨(b 0).val + (b 1).val * 2 ^ 8 + (b 2).val * 2 ^ 16 + (b 3).val * 2 ^ 24,
    by
      have h0 := (b 0).isLt
      have h1 := (b 1).isLt
      have h2 := (b 2).isLt
      have h3 := (b 3).isLt
      omega⟩

/-- `readLE32` agrees with `fixedBytesToNatLE` on 4-byte inputs. -/
theorem readLE32_val (b : FixedBytes 4) : (readLE32 b).val = fixedBytesToNatLE b := by
  simp only [readLE32, fixedBytesToNatLE, Fin.sum_univ_four]
  change (b 0).val + (b 1).val * 2 ^ 8 + (b 2).val * 2 ^ 16 + (b 3).val * 2 ^ 24 =
    (b 0).val * 2 ^ (8 * 0) + (b 1).val * 2 ^ (8 * 1) +
      (b 2).val * 2 ^ (8 * 2) + (b 3).val * 2 ^ (8 * 3)
  omega

/-- Encode an unsigned 32-bit counter into 4 little-endian bytes. -/
@[expose] def writeLE32 (c : Counter32) : FixedBytes 4 :=
  natToFixedBytesLE 4 c.val

/-- `readLE32` left-inverts `writeLE32`. -/
@[simp, scoped grind =]
theorem readLE32_writeLE32 (c : Counter32) : readLE32 (writeLE32 c) = c := by
  apply Fin.ext
  rw [readLE32_val, writeLE32, fixedBytesToNatLE_natToFixedBytesLE c.isLt]

/-- `writeLE32` left-inverts `readLE32`. -/
@[simp, scoped grind =]
theorem writeLE32_readLE32 (b : FixedBytes 4) : writeLE32 (readLE32 b) = b := by
  rw [writeLE32, readLE32_val, natToFixedBytesLE_fixedBytesToNatLE]

/-- Split a 16-byte value `x` into `(ReadLE32(x[0..4]), x[4..16])`, as used for `nonce`,
`poly1305Tag`, and `tag[0..16]` in [C2SPChaCha20Poly1305SIV] lines 125–131. -/
@[expose] def splitNonce16 (x : FixedBytes 16) : Counter32 × ChaChaNonce :=
  (readLE32 fun i : Fin 4 => x ⟨i.val, by omega⟩,
   fun i : Fin 12 => x ⟨4 + i.val, by omega⟩)

/-- Reassemble a 16-byte value from its 32-bit little-endian counter and 12-byte ChaCha20 nonce. -/
@[expose] def joinNonce16 (ctr : Counter32) (n12 : ChaChaNonce) : FixedBytes 16 :=
  fun i => if h : i.val < 4 then writeLE32 ctr ⟨i.val, h⟩ else n12 ⟨i.val - 4, by omega⟩

/-- `joinNonce16` left-inverts `splitNonce16`. -/
@[simp, scoped grind =]
theorem joinNonce16_splitNonce16 (x : FixedBytes 16) :
    joinNonce16 (splitNonce16 x).1 (splitNonce16 x).2 = x := by
  funext i
  dsimp only [joinNonce16, splitNonce16]
  split_ifs with h
  · rw [writeLE32_readLE32]
  · congr 1
    apply Fin.ext
    dsimp only
    omega

/-- `splitNonce16` left-inverts `joinNonce16`. -/
@[simp, scoped grind =]
theorem splitNonce16_joinNonce16 (ctr : Counter32) (n12 : ChaChaNonce) :
    splitNonce16 (joinNonce16 ctr n12) = (ctr, n12) := by
  refine Prod.ext ?_ ?_
  · have h4 : (fun i : Fin 4 => joinNonce16 ctr n12 ⟨i.val, by omega⟩) = writeLE32 ctr := by
      funext i
      simp [joinNonce16, i.isLt]
    dsimp only [splitNonce16]
    rw [h4, readLE32_writeLE32]
  · funext i
    dsimp only [splitNonce16, joinNonce16]
    have hge : ¬ (4 + i.val < 4) := by omega
    simp only [hge, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only
    omega

/-- `splitNonce16` is a bijection between `FixedBytes 16` and `Counter32 × ChaChaNonce`. -/
theorem splitNonce16_bijective : Function.Bijective splitNonce16 :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun p => joinNonce16 p.1 p.2, joinNonce16_splitNonce16,
      fun ⟨c, n⟩ => splitNonce16_joinNonce16 c n⟩

/-- Lower 32-byte half `b[0..32]` of a 64-byte ChaCha20 block (Poly1305 key / SIV tag). -/
@[expose] def lo32 (b : ChaChaBlock) : Key :=
  fun i => b ⟨i.val, by omega⟩

/-- Upper 32-byte half `b[32..64]` of a 64-byte ChaCha20 block (tag key / encryption key). -/
@[expose] def hi32 (b : ChaChaBlock) : Key :=
  fun i => b ⟨32 + i.val, by omega⟩

/-- Reassemble a 64-byte ChaCha20 block from its lower and upper 32-byte halves. -/
@[expose] def joinBlock64 (lo hi : Key) : ChaChaBlock :=
  fun i => if h : i.val < 32 then lo ⟨i.val, h⟩ else hi ⟨i.val - 32, by omega⟩

/-- Lower half of `joinBlock64 lo hi` is `lo`. -/
@[simp, scoped grind =]
theorem lo32_joinBlock64 (lo hi : Key) : lo32 (joinBlock64 lo hi) = lo := by
  funext i
  simp [lo32, joinBlock64, i.isLt]

/-- Upper half of `joinBlock64 lo hi` is `hi`. -/
@[simp, scoped grind =]
theorem hi32_joinBlock64 (lo hi : Key) : hi32 (joinBlock64 lo hi) = hi := by
  funext i
  dsimp only [hi32, joinBlock64]
  have hge : ¬ (32 + i.val < 32) := by omega
  simp only [hge, ↓reduceDIte]
  congr 1
  apply Fin.ext
  dsimp only
  omega

/-- `joinBlock64` recovers any 64-byte block from `(lo32 b, hi32 b)`. -/
@[simp, scoped grind =]
theorem joinBlock64_lo32_hi32 (b : ChaChaBlock) : joinBlock64 (lo32 b) (hi32 b) = b := by
  funext i
  dsimp only [joinBlock64, lo32, hi32]
  split_ifs with h
  · rfl
  · congr 1
    apply Fin.ext
    dsimp only
    omega

/-- Equivalence splitting a 64-byte ChaCha20 block into its disjoint lower and upper 32-byte
halves (`b[0..32]` and `b[32..64]`). -/
@[expose] def block64Equiv : ChaChaBlock ≃ Key × Key where
  toFun b := (lo32 b, hi32 b)
  invFun p := joinBlock64 p.1 p.2
  left_inv := joinBlock64_lo32_hi32
  right_inv := fun ⟨lo, hi⟩ => Prod.ext (lo32_joinBlock64 lo hi) (hi32_joinBlock64 lo hi)

/-- First 16 bytes `tag[0..16]` of a 32-byte SIV tag, fed to ChaCha20 to derive `encKey`
([C2SPChaCha20Poly1305SIV] line 131). -/
@[expose] def tagEncKeyInput (t : Tag) : FixedBytes 16 :=
  fun i => t ⟨i.val, by omega⟩

/-- Bytes `tag[16..28]` of a 32-byte SIV tag, used as the 12-byte ChaCha20 encryption nonce
([C2SPChaCha20Poly1305SIV] line 132). -/
@[expose] def tagEncNonce (t : Tag) : ChaChaNonce :=
  fun i => t ⟨16 + i.val, by omega⟩

/-- Single keystream byte at byte offset `idx` produced by RFC 8439 ChaCha20 starting from block
counter `initCtr` and 12-byte nonce `nonce12`. -/
@[expose] def chacha20KeystreamByte (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) (idx : ℕ) : Byte :=
  let blk := block key ⟨(initCtr.val + idx / 64) % 2 ^ 32, Nat.mod_lt _ (by decide)⟩ nonce12
  blk ⟨idx % 64, Nat.mod_lt _ (by decide)⟩

/-- RFC 8439 ChaCha20 stream encryption (`ChaCha20(key, counter, nonce12, plaintext)`): XORs each
byte of `msg` with the corresponding keystream byte from `block`. -/
@[expose] def chacha20Encrypt (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) (msg : List Byte) : List Byte :=
  msg.mapIdx fun i b => xorByte b (chacha20KeystreamByte block key initCtr nonce12 i)

/-- ChaCha20 encryption preserves message byte length. -/
@[simp, scoped grind =]
theorem length_chacha20Encrypt (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) (msg : List Byte) :
    (chacha20Encrypt block key initCtr nonce12 msg).length = msg.length :=
  List.length_mapIdx

/-- ChaCha20 stream encryption is an involution on arbitrary byte lists. -/
@[simp, scoped grind =]
theorem chacha20Encrypt_involutive (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) (msg : List Byte) :
    chacha20Encrypt block key initCtr nonce12
      (chacha20Encrypt block key initCtr nonce12 msg) = msg := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [chacha20Encrypt, List.getElem_mapIdx, xorByte_cancel_right]

/-- Fixed-length ChaCha20 XOR stream encryption on `FixedBytes mLen`. -/
@[expose] def chacha20EncryptFixed (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) {mLen : ℕ}
    (msg : FixedBytes mLen) : FixedBytes mLen :=
  fun i => xorByte (msg i) (chacha20KeystreamByte block key initCtr nonce12 i.val)

/-- Fixed-length ChaCha20 stream encryption is an involution. -/
@[simp, scoped grind =]
theorem chacha20EncryptFixed_involutive (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) {mLen : ℕ} (msg : FixedBytes mLen) :
    chacha20EncryptFixed block key initCtr nonce12
      (chacha20EncryptFixed block key initCtr nonce12 msg) = msg := by
  funext i
  exact xorByte_cancel_right (msg i) _

/-- `chacha20EncryptFixed` agrees byte-for-byte with `chacha20Encrypt` on `toList`. -/
theorem toList_chacha20EncryptFixed (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) {mLen : ℕ} (msg : FixedBytes mLen) :
    (chacha20EncryptFixed block key initCtr nonce12 msg).toList =
      chacha20Encrypt block key initCtr nonce12 msg.toList := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [FixedBytes.toList, chacha20EncryptFixed, chacha20Encrypt]

/-! ### Section 3: RFC 8439 Poly1305 AEAD framing and strict injectivity -/

/-- Number of zero padding bytes needed to align a length `n` to a 16-byte Poly1305 boundary
(`0` when `16 ∣ n`, otherwise `16 - n % 16`). -/
@[expose] def pad16Len (n : ℕ) : ℕ :=
  (16 - n % 16) % 16

/-- Zero padding `pad16(xs)` aligning `xs` to a 16-byte boundary. -/
@[expose] def pad16 (xs : List Byte) : List Byte :=
  List.replicate (pad16Len xs.length) 0

/-- 8-byte (64-bit) little-endian unsigned length encoding (`LE64`). -/
@[expose] def writeLE64 (n : ℕ) : List Byte :=
  (natToFixedBytesLE 8 n).toList

/-- Exact RFC 8439 Poly1305 AEAD MAC input framing with plaintext replacing ciphertext
([C2SPChaCha20Poly1305SIV] line 80):
`ad || pad16(ad) || pt || pad16(pt) || LE64(ad.length) || LE64(pt.length)`. -/
@[expose] def poly1305AeadInput (ad pt : List Byte) : List Byte :=
  ad ++ pad16 ad ++ pt ++ pad16 pt ++ writeLE64 ad.length ++ writeLE64 pt.length

/-- `pad16Len n` is always strictly less than `16`. -/
theorem pad16Len_lt (n : ℕ) : pad16Len n < 16 :=
  Nat.mod_lt _ (by decide)

/-- Adding `pad16Len n` aligns `n` to a multiple of 16. -/
theorem dvd_add_pad16Len (n : ℕ) : 16 ∣ n + pad16Len n := by
  unfold pad16Len
  omega

/-- Byte length of `writeLE64 n` is always `8`. -/
@[simp, scoped grind =]
theorem length_writeLE64 (n : ℕ) : (writeLE64 n).length = 8 :=
  FixedBytes.length_toList _

/-- Byte length of `pad16 xs` is `pad16Len xs.length`. -/
@[simp, scoped grind =]
theorem length_pad16 (xs : List Byte) : (pad16 xs).length = pad16Len xs.length :=
  List.length_replicate

/-- Exact byte length of `poly1305AeadInput ad pt`. -/
@[simp, scoped grind =]
theorem length_poly1305AeadInput (ad pt : List Byte) :
    (poly1305AeadInput ad pt).length =
      ad.length + pad16Len ad.length + pt.length + pad16Len pt.length + 16 := by
  simp only [poly1305AeadInput, List.length_append, length_pad16, length_writeLE64]

/-- `poly1305AeadInput ad pt` is always 16-byte aligned. -/
theorem dvd_length_poly1305AeadInput (ad pt : List Byte) :
    16 ∣ (poly1305AeadInput ad pt).length := by
  rw [length_poly1305AeadInput]
  have h1 := dvd_add_pad16Len ad.length
  have h2 := dvd_add_pad16Len pt.length
  omega

private theorem writeLE64_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : writeLE64 a = writeLE64 b) : a = b := by
  have hfb : natToFixedBytesLE 8 a = natToFixedBytesLE 8 b :=
    List.ofFn_injective h
  exact natToFixedBytesLE_injOn 8 ha hb hfb

/-- **Strict injectivity of RFC 8439 Poly1305 AEAD framing**: on any associated-data and plaintext
inputs shorter than `2 ^ 64` bytes, `poly1305AeadInput` uniquely determines `(ad, pt)`. -/
theorem poly1305AeadInput_injective {ad₁ pt₁ ad₂ pt₂ : List Byte}
    (had₁ : ad₁.length < 2 ^ 64) (hpt₁ : pt₁.length < 2 ^ 64)
    (had₂ : ad₂.length < 2 ^ 64) (hpt₂ : pt₂.length < 2 ^ 64)
    (heq : poly1305AeadInput ad₁ pt₁ = poly1305AeadInput ad₂ pt₂) :
    ad₁ = ad₂ ∧ pt₁ = pt₂ := by
  unfold poly1305AeadInput at heq
  have hptLen : pt₁.length = pt₂.length := by
    have htail := List.append_inj_right' heq (by simp)
    exact writeLE64_inj hpt₁ hpt₂ htail
  have hpre1 := List.append_inj_left' heq (by simp)
  have hadLen : ad₁.length = ad₂.length := by
    have htail := List.append_inj_right' hpre1 (by simp)
    exact writeLE64_inj had₁ had₂ htail
  have hpre2 := List.append_inj_left' hpre1 (by simp)
  have hpre3 := List.append_inj_left' hpre2 (by simp [hptLen])
  have hpt : pt₁ = pt₂ := List.append_inj_right' hpre3 hptLen
  have hpre4 := List.append_inj_left' hpre3 hptLen
  have had : ad₁ = ad₂ := List.append_inj_left' hpre4 (by simp [hadLen])
  exact ⟨had, hpt⟩

/-- Strict injectivity of `poly1305AeadInput` under the specification's `A_MAX = P_MAX = 2 ^ 38`
bounds ([C2SPChaCha20Poly1305SIV] lines 86–87). -/
theorem poly1305AeadInput_injective_of_spec_bounds {ad₁ pt₁ ad₂ pt₂ : List Byte}
    (had₁ : ad₁.length ≤ maxAdLen) (hpt₁ : pt₁.length ≤ maxPlaintextLen)
    (had₂ : ad₂.length ≤ maxAdLen) (hpt₂ : pt₂.length ≤ maxPlaintextLen)
    (heq : poly1305AeadInput ad₁ pt₁ = poly1305AeadInput ad₂ pt₂) :
    ad₁ = ad₂ ∧ pt₁ = pt₂ :=
  poly1305AeadInput_injective
    (lt_of_le_of_lt had₁ (by decide))
    (lt_of_le_of_lt hpt₁ (by decide))
    (lt_of_le_of_lt had₂ (by decide))
    (lt_of_le_of_lt hpt₂ (by decide))
    heq

/-! ### Section 4: Exact `ChaCha20-Poly1305-SIV` construction and wire format -/

section Scheme

variable (block : ChaChaBlockFn) (poly : Poly1305Fn)

/-- Step 1 (subkey derivation, [C2SPChaCha20Poly1305SIV] line 125):
`subkeys = ChaCha20(key, ReadLE32(nonce[0..4]), nonce[4..16], ByteArray(64))`. -/
@[expose] def ccpSivSubkeys (key : Key) (nonce : Nonce) : ChaChaBlock :=
  let (ctr, n12) := splitNonce16 nonce
  block key ctr n12

/-- Poly1305 subkey `subkeys[0..32]` ([C2SPChaCha20Poly1305SIV] line 127). -/
@[expose] def ccpSivPolyKey (key : Key) (nonce : Nonce) : Key :=
  lo32 (ccpSivSubkeys block key nonce)

/-- Tag/encryption subkey `subkeys[32..64]` ([C2SPChaCha20Poly1305SIV] lines 129, 131). -/
@[expose] def ccpSivTagKey (key : Key) (nonce : Nonce) : Key :=
  hi32 (ccpSivSubkeys block key nonce)

/-- Step 2a (Poly1305 authentication tag, [C2SPChaCha20Poly1305SIV] line 127):
`poly1305Tag = Poly1305(subkeys[0..32], associatedData, plaintext)`. -/
@[expose] def ccpSivPoly1305Tag (key : Key)
    (inp : SIVInput Nonce (List Byte) (List Byte)) : Poly1305Tag :=
  poly (ccpSivPolyKey block key inp.nonce) (poly1305AeadInput inp.ad inp.msg)

/-- Step 2b (tag derivation from `tagKey` and `poly1305Tag`, [C2SPChaCha20Poly1305SIV] line 129):
`tag = ChaCha20(tagKey, ReadLE32(poly1305Tag[0..4]), poly1305Tag[4..16], ByteArray(64))[0..32]`. -/
@[expose] def ccpSivTagFromSubkey (tagKey : Key) (pTag : Poly1305Tag) : Tag :=
  let (ctr, n12) := splitNonce16 pTag
  lo32 (block tagKey ctr n12)

/-- Complete `ChaCha20-Poly1305-SIV` synthetic-IV (`s2v`) tag computation. -/
@[expose] def ccpSivS2V (key : Key) (inp : SIVInput Nonce (List Byte) (List Byte)) : Tag :=
  ccpSivTagFromSubkey block (ccpSivTagKey block key inp.nonce)
    (ccpSivPoly1305Tag block poly key inp)

/-- Step 3a (encryption key derivation from `tagKey` and `tag`, [C2SPChaCha20Poly1305SIV] line 131):
`encKey = ChaCha20(tagKey, ReadLE32(tag[0..4]), tag[4..16], ByteArray(64))[32..64]`. -/
@[expose] def ccpSivEncKeyFromSubkey (tagKey : Key) (tag : Tag) : Key :=
  let (ctr, n12) := splitNonce16 (tagEncKeyInput tag)
  hi32 (block tagKey ctr n12)

/-- Step 3b (stream encryption/decryption, [C2SPChaCha20Poly1305SIV] lines 131–132, 165–166):
derives `encKey` from `(subkeys[32..64], tag[0..16])` and runs
`ChaCha20(encKey, 0, tag[16..28], payload)`. -/
@[expose] def ccpSivStreamEnc (key : Key) (nonce : Nonce) (tag : Tag)
    (payload : List Byte) : List Byte :=
  chacha20Encrypt block
    (ccpSivEncKeyFromSubkey block (ccpSivTagKey block key nonce) tag)
    ⟨0, by decide⟩ (tagEncNonce tag) payload

/-- **Exact `ChaCha20-Poly1305-SIV` AEAD cipher** ([C2SPChaCha20Poly1305SIV] lines 101–178),
expressed directly as a Layer-A `singleKeySIVCipher` returning `(tag, ciphertext)`.

Following standard Lean totalization conventions, `ccpSivCipher` accepts arbitrary `List Byte`
inputs (beyond `maxAdLen` and `maxPlaintextLen`); callers enforcing the specification length limits
use `poly1305AeadInput_injective_of_spec_bounds` and `ccpSivCipher_cmt4_extract`. -/
@[expose] def ccpSivCipher :
    NonceCipher Key (List Byte) (List Byte) (Tag × List Byte) Nonce :=
  singleKeySIVCipher (ccpSivS2V block poly) (ccpSivStreamEnc block) (ccpSivStreamEnc block)

/-- **Correctness of `ChaCha20-Poly1305-SIV`**: decryption recovers every plaintext encrypted under
the same `(key, nonce, ad)`. -/
theorem correct_ccpSivCipher : (ccpSivCipher block poly).Correct :=
  correct_singleKeySIVCipher (ccpSivS2V block poly) (ccpSivStreamEnc block)
    (ccpSivStreamEnc block) fun _ _ _ m => chacha20Encrypt_involutive block _ _ _ m

/-- **Exact decrypt-iff-encrypt characterization for `ChaCha20-Poly1305-SIV`**: decryption accepts
`(tag, ct)` with `some m` iff encryption of `m` produces `(tag, ct)`. -/
theorem decrypt_ccpSivCipher_eq_some_iff_encrypt (k : Key) (c : Tag × List Byte)
    (d : List Byte) (n : Nonce) (m : List Byte) :
    (ccpSivCipher block poly).decrypt k c d n = some m ↔
      (ccpSivCipher block poly).encrypt k m d n = c :=
  decrypt_singleKeySIVCipher_eq_some_iff_encrypt (ccpSivS2V block poly) (ccpSivStreamEnc block)
    (ccpSivStreamEnc block)
    (fun _ _ _ m => chacha20Encrypt_involutive block _ _ _ m)
    (fun _ _ _ c' => chacha20Encrypt_involutive block _ _ _ c')
    k c d n m

/-- Ciphertext body length equals plaintext length ([C2SPChaCha20Poly1305SIV] line 116). -/
@[simp, scoped grind =]
theorem length_ccpSivCipher_encrypt (k : Key) (m d : List Byte) (n : Nonce) :
    ((ccpSivCipher block poly).encrypt k m d n).2.length = m.length :=
  length_chacha20Encrypt block _ _ _ m

end Scheme

/-- Concatenate `(tag, ciphertext)` into the wire format `ciphertext || tag`
([C2SPChaCha20Poly1305SIV] line 119). -/
@[expose] def appendTag (c : Tag × List Byte) : List Byte :=
  c.2 ++ c.1.toList

/-- Parse a `ciphertext || tag` byte string into `(tag, ciphertext)`, returning `none` if shorter
than `tagLen` (32 bytes). -/
@[expose] def splitTag (ct : List Byte) : Option (Tag × List Byte) :=
  if tagLen ≤ ct.length then
    let bodyLen := ct.length - tagLen
    let body := ct.take bodyLen
    let tagBytes := ct.drop bodyLen
    some (fun i : Fin 32 => tagBytes.getD i.val 0, body)
  else
    none

/-- `splitTag` left-inverts `appendTag`. -/
@[simp, scoped grind =]
theorem splitTag_appendTag (c : Tag × List Byte) : splitTag (appendTag c) = some c := by
  rcases c with ⟨t, body⟩
  have hlen : tagLen ≤ (body ++ t.toList).length := by
    simp [tagLen, FixedBytes.length_toList]
  have hsub : (body ++ t.toList).length - tagLen = body.length := by
    simp [tagLen, FixedBytes.length_toList]
  simp only [splitTag, appendTag, hlen, ↓reduceIte, hsub, List.take_left, List.drop_left,
    Option.some.injEq, Prod.mk.injEq, and_true]
  funext i
  simp only [FixedBytes.toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some]

/-- Whenever `splitTag ct = some c`, re-appending recovers `ct`. -/
theorem appendTag_splitTag {ct : List Byte} {c : Tag × List Byte}
    (h : splitTag ct = some c) : appendTag c = ct := by
  unfold splitTag at h
  split_ifs at h with hlen
  · simp only [Option.some.injEq] at h
    subst h
    have hdropLen : (ct.drop (ct.length - tagLen)).length = 32 := by
      simp only [List.length_drop, tagLen] at hlen ⊢
      omega
    have htag : FixedBytes.toList (fun i : Fin 32 => (ct.drop (ct.length - tagLen)).getD i.val 0) =
        ct.drop (ct.length - tagLen) := by
      refine List.ext_getElem (by simp [hdropLen]) fun i hi₁ hi₂ => ?_
      simp only [FixedBytes.toList, List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi₂, Option.getD_some]
    simp only [appendTag, htag, List.take_append_drop]

/-! ### Section 5: Key commitment (`CMT-1` / `CMT-2`), weak-key non-`CMT-4`, and `HtE` `CMT-4` -/

section Commitment

variable (block : ChaChaBlockFn) (poly : Poly1305Fn)

/-- First commitment stage of `ChaCha20-Poly1305-SIV`: `(key, nonce) ↦ subkeys[32..64]`
([C2SPChaCha20Poly1305SIV] line 226: "The subkey is a commitment of the key and nonce"). -/
@[expose] def ccpSivSubkeyCommit : Key × Nonce → Key :=
  fun p => ccpSivTagKey block p.1 p.2

/-- Second commitment stage of `ChaCha20-Poly1305-SIV`: `(tagKey, poly1305Tag) ↦ tag`
([C2SPChaCha20Poly1305SIV] line 226: "the tag is a commitment of the subkey and Poly1305 tag"). -/
@[expose] def ccpSivTagCommit : Key × Poly1305Tag → Tag :=
  fun p => ccpSivTagFromSubkey block p.1 p.2

/-- **Explicit `CMT-2` collision extraction for `ChaCha20-Poly1305-SIV`**: every `(key, nonce)`
commitment collision explicitly yields a collision in either `ccpSivSubkeyCommit` or
`ccpSivTagCommit`. -/
theorem ccpSivCipher_cmt2_extract {validKey : Key → Bool} {validNonce : Nonce → Bool}
    {col : NonceCipher.CMTCollision Key (List Byte) Nonce (Tag × List Byte)}
    (h : IsCMT2Collision (ccpSivCipher block poly) validKey validNonce col) :
    IsCollision (ccpSivSubkeyCommit block)
        (col.lhs.key, col.lhs.nonce) (col.rhs.key, col.rhs.nonce) ∨
      IsCollision (ccpSivTagCommit block)
        (ccpSivTagKey block col.lhs.key col.lhs.nonce,
          ccpSivPoly1305Tag block poly col.lhs.key
            ⟨col.lhs.nonce, col.lhs.ad,
              ccpSivStreamEnc block col.lhs.key col.lhs.nonce col.ct.1 col.ct.2⟩)
        (ccpSivTagKey block col.rhs.key col.rhs.nonce,
          ccpSivPoly1305Tag block poly col.rhs.key
            ⟨col.rhs.nonce, col.rhs.ad,
              ccpSivStreamEnc block col.rhs.key col.rhs.nonce col.ct.1 col.ct.2⟩) :=
  singleKeySIVCipher_twoStage_cmt2_extract (ccpSivSubkeyCommit block)
    (ccpSivPoly1305Tag block poly) (ccpSivTagCommit block)
    (ccpSivStreamEnc block) (ccpSivStreamEnc block) h

/-- **Explicit `CMT-1` key-commitment collision extraction for `ChaCha20-Poly1305-SIV`**: every
canonical `NonceCipher.IsCMT1Collision` explicitly yields a collision in either
`ccpSivSubkeyCommit` or `ccpSivTagCommit`. -/
theorem ccpSivCipher_cmt1_extract {validKey : Key → Bool} {validNonce : Nonce → Bool}
    {col : NonceCipher.CMTCollision Key (List Byte) Nonce (Tag × List Byte)}
    (h : (ccpSivCipher block poly).IsCMT1Collision validKey validNonce col) :
    IsCollision (ccpSivSubkeyCommit block)
        (col.lhs.key, col.lhs.nonce) (col.rhs.key, col.rhs.nonce) ∨
      IsCollision (ccpSivTagCommit block)
        (ccpSivTagKey block col.lhs.key col.lhs.nonce,
          ccpSivPoly1305Tag block poly col.lhs.key
            ⟨col.lhs.nonce, col.lhs.ad,
              ccpSivStreamEnc block col.lhs.key col.lhs.nonce col.ct.1 col.ct.2⟩)
        (ccpSivTagKey block col.rhs.key col.rhs.nonce,
          ccpSivPoly1305Tag block poly col.rhs.key
            ⟨col.rhs.nonce, col.rhs.ad,
              ccpSivStreamEnc block col.rhs.key col.rhs.nonce col.ct.1 col.ct.2⟩) :=
  ccpSivCipher_cmt2_extract block poly (isCMT2Collision_of_isCMT1Collision h)

/-- **Probabilistic `CMT-1` security bound for `ChaCha20-Poly1305-SIV`** ([C2SPChaCha20Poly1305SIV]
line 226; [BellareHoang2022], full version Section 3, Figure 4, p. 11): any adversary's canonical
`NonceCipher.cmt1Experiment` success probability is bounded in `ℝ≥0` by the sum of its extracted
collision probabilities in `ccpSivSubkeyCommit` and `ccpSivTagCommit`. -/
theorem succProbability_cmt1Experiment_ccpSivCipher_le
    (validKey : Key → Bool) (validNonce : Nonce → Bool)
    (A : ProbComp (NonceCipher.CMTCollision Key (List Byte) Nonce (Tag × List Byte))) :
    Game.succProbability
        (ProbComp.eval ((ccpSivCipher block poly).cmt1Experiment validKey validNonce A)) ≤
      Game.succProbability
        (ProbComp.eval ((fun col => decide (IsCollision (ccpSivSubkeyCommit block)
          (col.lhs.key, col.lhs.nonce) (col.rhs.key, col.rhs.nonce))) <$> A)) +
      Game.succProbability
        (ProbComp.eval ((fun col => decide (IsCollision (ccpSivTagCommit block)
          (ccpSivTagKey block col.lhs.key col.lhs.nonce,
            ccpSivPoly1305Tag block poly col.lhs.key
              ⟨col.lhs.nonce, col.lhs.ad,
                ccpSivStreamEnc block col.lhs.key col.lhs.nonce col.ct.1 col.ct.2⟩)
          (ccpSivTagKey block col.rhs.key col.rhs.nonce,
            ccpSivPoly1305Tag block poly col.rhs.key
              ⟨col.rhs.nonce, col.rhs.ad,
                ccpSivStreamEnc block col.rhs.key col.rhs.nonce col.ct.1 col.ct.2⟩))) <$> A)) :=
  succProbability_cmt1Experiment_le_twoStage_collision (ccpSivSubkeyCommit block)
    (ccpSivPoly1305Tag block poly) (ccpSivTagCommit block)
    (ccpSivStreamEnc block) (ccpSivStreamEnc block) validKey validNonce A

/-- **Complete `CMT-4` trichotomy for `ChaCha20-Poly1305-SIV`**: on admissible-length openings
(`< 2 ^ 64` bytes), every canonical `NonceCipher.IsCMT4Collision` explicitly yields either a
collision in `ccpSivSubkeyCommit`, a collision in `ccpSivTagCommit`, or a keyed `poly1305`
collision on two strictly distinct RFC 8439 framed inputs (`poly1305AeadInput`). -/
theorem ccpSivCipher_cmt4_extract {validKey : Key → Bool} {validNonce : Nonce → Bool}
    {col : NonceCipher.CMTCollision Key (List Byte) Nonce (Tag × List Byte)}
    (had₁ : col.lhs.ad.length < 2 ^ 64) (had₂ : col.rhs.ad.length < 2 ^ 64)
    (hct : col.ct.2.length < 2 ^ 64)
    (h : (ccpSivCipher block poly).IsCMT4Collision validKey validNonce col) :
    IsCollision (ccpSivSubkeyCommit block)
        (col.lhs.key, col.lhs.nonce) (col.rhs.key, col.rhs.nonce) ∨
      IsCollision (ccpSivTagCommit block)
        (ccpSivTagKey block col.lhs.key col.lhs.nonce,
          ccpSivPoly1305Tag block poly col.lhs.key
            ⟨col.lhs.nonce, col.lhs.ad,
              ccpSivStreamEnc block col.lhs.key col.lhs.nonce col.ct.1 col.ct.2⟩)
        (ccpSivTagKey block col.rhs.key col.rhs.nonce,
          ccpSivPoly1305Tag block poly col.rhs.key
            ⟨col.rhs.nonce, col.rhs.ad,
              ccpSivStreamEnc block col.rhs.key col.rhs.nonce col.ct.1 col.ct.2⟩) ∨
      IsCollision (poly (ccpSivPolyKey block col.lhs.key col.lhs.nonce))
        (poly1305AeadInput col.lhs.ad
          (ccpSivStreamEnc block col.lhs.key col.lhs.nonce col.ct.1 col.ct.2))
        (poly1305AeadInput col.rhs.ad
          (ccpSivStreamEnc block col.rhs.key col.rhs.nonce col.ct.1 col.ct.2)) := by
  by_cases hkn : (col.lhs.key, col.lhs.nonce) ≠ (col.rhs.key, col.rhs.nonce)
  · rw [NonceCipher.isCMT4Collision_iff_ne_claim] at h
    rcases h with ⟨hk₁, hk₂, hn₁, hn₂, _, hd₁, hd₂⟩
    rcases ccpSivCipher_cmt2_extract block poly ⟨hk₁, hk₂, hn₁, hn₂, hkn, hd₁, hd₂⟩ with hsub | htag
    · exact Or.inl hsub
    · exact Or.inr (Or.inl htag)
  · push Not at hkn
    rcases Prod.mk.inj hkn with ⟨hk, hn⟩
    rcases h with ⟨_, _, _, _, m₁, m₂, hm₁, hm₂, hne⟩
    simp only [ccpSivCipher, decrypt_singleKeySIVCipher_eq_some_iff] at hm₁ hm₂
    rcases hm₁ with ⟨rfl, ht₁⟩
    rcases hm₂ with ⟨rfl, ht₂⟩
    by_cases hptag :
        ccpSivPoly1305Tag block poly col.lhs.key
            ⟨col.lhs.nonce, col.lhs.ad,
              ccpSivStreamEnc block col.lhs.key col.lhs.nonce col.ct.1 col.ct.2⟩ =
          ccpSivPoly1305Tag block poly col.rhs.key
            ⟨col.rhs.nonce, col.rhs.ad,
              ccpSivStreamEnc block col.rhs.key col.rhs.nonce col.ct.1 col.ct.2⟩
    · right
      right
      refine ⟨fun hframe => hne ?_, ?_⟩
      · have hlen₁ : (ccpSivStreamEnc block col.lhs.key col.lhs.nonce col.ct.1
            col.ct.2).length < 2 ^ 64 := by
          simpa [ccpSivStreamEnc] using hct
        have hlen₂ : (ccpSivStreamEnc block col.rhs.key col.rhs.nonce col.ct.1
            col.ct.2).length < 2 ^ 64 := by
          simpa [ccpSivStreamEnc] using hct
        obtain ⟨hadEq, _⟩ := poly1305AeadInput_injective had₁ hlen₁ had₂ hlen₂ hframe
        simp only [hk, hn, hadEq]
      · simpa only [ccpSivPoly1305Tag, hk, hn] using hptag
    · right
      left
      refine ⟨fun heq => hptag (Prod.mk.inj heq).2, ht₁.trans ht₂.symm⟩

/-- **Non-`CMT-4` witness for weak Poly1305 keys** ([C2SPChaCha20Poly1305SIV] lines 42, 226, 236):
whenever `poly` is constant on the derived Poly1305 subkey `ccpSivPolyKey block k n` (e.g., an
RFC 8439 weak key with `r = 0`), `ccpSivCipher` admits an explicit canonical
`NonceCipher.IsCMT4Collision` with identical `(key, nonce, plaintext)` and distinct associated data
`[] ≠ [0]`, without any collision in ChaCha20. -/
theorem exists_cmt4Collision_of_weakPoly1305 (k : Key) (n : Nonce)
    (hweak : ∀ x y, poly (ccpSivPolyKey block k n) x = poly (ccpSivPolyKey block k n) y) :
    (ccpSivCipher block poly).IsCMT4Collision (fun _ => true) (fun _ => true)
      ⟨(ccpSivCipher block poly).encrypt k [] [] n, ⟨k, [], n⟩, ⟨k, [0], n⟩⟩ := by
  have hct : (ccpSivCipher block poly).encrypt k [] [] n =
      (ccpSivCipher block poly).encrypt k [] [0] n := by
    simp only [ccpSivCipher, singleKeySIVCipher, ccpSivS2V, ccpSivPoly1305Tag,
      hweak (poly1305AeadInput [] []) (poly1305AeadInput [0] [])]
  exact NonceCipher.IsCMT4Collision.of_encrypt_eq (correct_ccpSivCipher block poly)
    rfl rfl rfl rfl (fun h => by simp at h) hct

/-- Empty-AD specialization of `ChaCha20-Poly1305-SIV`, for use inside Hash-then-Encrypt
(`HtE`, [C2SPChaCha20Poly1305SIV] line 196). -/
@[expose] def ccpSivEmptyADCipher :
    NonceCipher Key (List Byte) Unit (Tag × List Byte) Nonce :=
  singleKeySIVCipher
    (fun k inp => ccpSivS2V block poly k ⟨inp.nonce, [], inp.msg⟩)
    (ccpSivStreamEnc block) (ccpSivStreamEnc block)

/-- Bellare–Hoang Hash-then-Encrypt (`HtE`) context-committing wrapper over `ChaCha20-Poly1305-SIV`
([C2SPChaCha20Poly1305SIV] line 196; [BellareHoang2022], full version Section 3, Figure 6, p. 13):
hashes `(key, nonce, ad)` via `hCtx` to a fresh 32-byte key and encrypts with empty AD. -/
@[expose] def hteCcpSivCipher {K D : Type} (hCtx : K → Nonce → D → Key) :
    NonceCipher K (List Byte) D (Tag × List Byte) Nonce :=
  hteCipher (ccpSivEmptyADCipher block poly) hCtx

/-- `hteCcpSivCipher` satisfies decryption correctness. -/
theorem correct_hteCcpSivCipher {K D : Type} (hCtx : K → Nonce → D → Key) :
    (hteCcpSivCipher block poly hCtx).Correct :=
  correct_hteCipher
    (correct_singleKeySIVCipher
      (fun k inp => ccpSivS2V block poly k ⟨inp.nonce, [], inp.msg⟩)
      (ccpSivStreamEnc block) (ccpSivStreamEnc block)
      fun _ _ _ m => chacha20Encrypt_involutive block _ _ _ m)
    hCtx

/-- **Explicit `CMT-4` collision extraction for `hteCcpSivCipher`**: every canonical
`NonceCipher.IsCMT4Collision` yields a collision in `hCtx`, `ccpSivSubkeyCommit`, or
`ccpSivTagCommit` — with zero reliance on Poly1305 collision resistance
([C2SPChaCha20Poly1305SIV] line 196). -/
theorem hteCcpSivCipher_cmt4_extract {K D : Type} (hCtx : K → Nonce → D → Key)
    {validKey : K → Bool} {validNonce : Nonce → Bool}
    {col : NonceCipher.CMTCollision K D Nonce (Tag × List Byte)}
    (h : (hteCcpSivCipher block poly hCtx).IsCMT4Collision validKey validNonce col) :
    IsCollision (fun c : NonceCipher.CMTClaim K D Nonce => hCtx c.key c.nonce c.ad)
        col.lhs col.rhs ∨
      IsCollision (ccpSivSubkeyCommit block)
        (hCtx col.lhs.key col.lhs.nonce col.lhs.ad, col.lhs.nonce)
        (hCtx col.rhs.key col.rhs.nonce col.rhs.ad, col.rhs.nonce) ∨
      IsCollision (ccpSivTagCommit block)
        (ccpSivTagKey block (hCtx col.lhs.key col.lhs.nonce col.lhs.ad) col.lhs.nonce,
          ccpSivPoly1305Tag block poly (hCtx col.lhs.key col.lhs.nonce col.lhs.ad)
            ⟨col.lhs.nonce, [],
              ccpSivStreamEnc block (hCtx col.lhs.key col.lhs.nonce col.lhs.ad)
                col.lhs.nonce col.ct.1 col.ct.2⟩)
        (ccpSivTagKey block (hCtx col.rhs.key col.rhs.nonce col.rhs.ad) col.rhs.nonce,
          ccpSivPoly1305Tag block poly (hCtx col.rhs.key col.rhs.nonce col.rhs.ad)
            ⟨col.rhs.nonce, [],
              ccpSivStreamEnc block (hCtx col.rhs.key col.rhs.nonce col.rhs.ad)
                col.rhs.nonce col.ct.1 col.ct.2⟩) := by
  rcases hteCipher_cmt4_extract (ccpSivEmptyADCipher block poly) hCtx
      (validKey' := fun _ => true) (fun _ _ _ _ _ => rfl) h with hctx | h1
  · exact Or.inl hctx
  · right
    exact singleKeySIVCipher_twoStage_cmt1_extract (ccpSivSubkeyCommit block)
      (fun k inp => ccpSivPoly1305Tag block poly k ⟨inp.nonce, [], inp.msg⟩)
      (ccpSivTagCommit block) (ccpSivStreamEnc block) (ccpSivStreamEnc block) h1

/-- **Probabilistic `CMT-4` security bound for `hteCcpSivCipher`** ([C2SPChaCha20Poly1305SIV]
line 196; [BellareHoang2022], full version Section 3, Theorem 3.1 at `s = 2`, p. 13): bounds
canonical `NonceCipher.cmt4Experiment` success probability in `ℝ≥0` by the sum of extracted
collision probabilities in `hCtx`, `ccpSivSubkeyCommit`, and `ccpSivTagCommit`. -/
theorem succProbability_cmt4Experiment_hteCcpSivCipher_le {K D : Type}
    [DecidableEq K] [DecidableEq D]
    (hCtx : K → Nonce → D → Key)
    (validKey : K → Bool) (validNonce : Nonce → Bool)
    (A : ProbComp (NonceCipher.CMTCollision K D Nonce (Tag × List Byte))) :
    Game.succProbability
        (ProbComp.eval ((hteCcpSivCipher block poly hCtx).cmt4Experiment validKey validNonce A)) ≤
      Game.succProbability
        (ProbComp.eval ((fun col => decide (IsCollision
          (fun c : NonceCipher.CMTClaim K D Nonce => hCtx c.key c.nonce c.ad)
          col.lhs col.rhs)) <$> A)) +
      Game.succProbability
        (ProbComp.eval ((fun col => decide (IsCollision (ccpSivSubkeyCommit block)
          (hCtx col.lhs.key col.lhs.nonce col.lhs.ad, col.lhs.nonce)
          (hCtx col.rhs.key col.rhs.nonce col.rhs.ad, col.rhs.nonce))) <$> A)) +
      Game.succProbability
        (ProbComp.eval ((fun col => decide (IsCollision (ccpSivTagCommit block)
          (ccpSivTagKey block (hCtx col.lhs.key col.lhs.nonce col.lhs.ad) col.lhs.nonce,
            ccpSivPoly1305Tag block poly (hCtx col.lhs.key col.lhs.nonce col.lhs.ad)
              ⟨col.lhs.nonce, [],
                ccpSivStreamEnc block (hCtx col.lhs.key col.lhs.nonce col.lhs.ad)
                  col.lhs.nonce col.ct.1 col.ct.2⟩)
          (ccpSivTagKey block (hCtx col.rhs.key col.rhs.nonce col.rhs.ad) col.rhs.nonce,
            ccpSivPoly1305Tag block poly (hCtx col.rhs.key col.rhs.nonce col.rhs.ad)
              ⟨col.rhs.nonce, [],
                ccpSivStreamEnc block (hCtx col.rhs.key col.rhs.nonce col.rhs.ad)
                  col.rhs.nonce col.ct.1 col.ct.2⟩))) <$> A)) := by
  have h1 := succProbability_cmt4Experiment_hteCipher_le (ccpSivEmptyADCipher block poly) hCtx
    validKey (fun _ => true) validNonce (fun _ _ _ _ _ => rfl) A
  have h2 := succProbability_cmt1Experiment_le_twoStage_collision (ccpSivSubkeyCommit block)
    (fun k inp => ccpSivPoly1305Tag block poly k ⟨inp.nonce, [], inp.msg⟩)
    (ccpSivTagCommit block) (ccpSivStreamEnc block) (ccpSivStreamEnc block)
    (fun _ => true) validNonce (hteToCMT1Collision hCtx <$> A)
  simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, hteToCMT1Collision] at h1 h2 ⊢
  calc Game.succProbability
        (ProbComp.eval ((hteCcpSivCipher block poly hCtx).cmt4Experiment validKey validNonce A))
      ≤ _ := h1
    _ ≤ _ := by
        rw [add_assoc]
        exact add_le_add le_rfl h2

end Commitment

/-! ### Section 6: Key-split fixed-length SIV MRAE instantiation -/

section SplitMRAE

variable (block : ChaChaBlockFn) (poly : Poly1305Fn)

/-- Fixed-length `ccpSivS2V` on `FixedBytes aLen` associated data and `FixedBytes mLen` messages. -/
@[expose] def ccpSivS2VFixed {aLen mLen : ℕ} (k₁ : Key)
    (inp : SIVInput Nonce (FixedBytes aLen) (FixedBytes mLen)) : Tag :=
  ccpSivS2V block poly k₁ ⟨inp.nonce, inp.ad.toList, inp.msg.toList⟩

/-- Fixed-length ChaCha20 encryption under an independent static `tagKey` `k₂ : Key` (omitting
per-nonce `ccpSivTagKey` derivation) and 32-byte synthetic IV `tag`. -/
@[expose] def ccpSivEncFixed {mLen : ℕ} (k₂ : Key) (tag : Tag)
    (msg : FixedBytes mLen) : FixedBytes mLen :=
  chacha20EncryptFixed block (ccpSivEncKeyFromSubkey block k₂ tag)
    ⟨0, by decide⟩ (tagEncNonce tag) msg

/-- **Key-split SIV model of `ChaCha20-Poly1305-SIV`** on fixed-length `(aLen, mLen)` inputs:
uses `ccpSivS2VFixed` under key `k₁` and `ccpSivEncFixed` using an independent static `tagKey`
`k₂` directly (omitting per-nonce `ccpSivTagKey` derivation).

This instantiates the Rogaway–Shrimpton key-split SIV paradigm ([RogawayShrimpton2006], full
version Sections 3–4, 7, and Appendix B) via Layer-A `sivCipher`; a direct single-key multi-nonce
MRAE reduction for `ccpSivCipher` (where `subkeys[32..64]` is shared across the `lo32` tag and
`hi32` encryption-key halves) remains open. -/
@[expose] def ccpSivSplitCipher (aLen mLen : ℕ) :
    NonceCipher (Key × Key) (FixedBytes mLen) (FixedBytes aLen) (Tag × FixedBytes mLen) Nonce :=
  sivCipher (ccpSivS2VFixed block poly) (ccpSivEncFixed block) (ccpSivEncFixed block)

/-- Decryption correctness for `ccpSivSplitCipher`. -/
theorem correct_ccpSivSplitCipher (aLen mLen : ℕ) :
    (ccpSivSplitCipher block poly aLen mLen).Correct :=
  correct_sivCipher (ccpSivS2VFixed block poly) (ccpSivEncFixed block) (ccpSivEncFixed block)
    fun _ _ m => chacha20EncryptFixed_involutive block _ _ _ m

/-- **Concrete MRAE-CPA security of the key-split `ChaCha20-Poly1305-SIV` model**: directly
instantiates Layer-A `mraeCPAAdvantage_sivCipher_le` using the certified reductions `sivCPAToPRF`
and `sivCPAToIV`. -/
theorem mraeCPAAdvantage_ccpSivSplitCipher_le (aLen mLen : ℕ)
    (sampleK₂ : ProbComp Key)
    (valid : FixedBytes mLen → FixedBytes mLen → Bool) (validNonce : Nonce → Bool)
    (A : MRAECPAAdversary (FixedBytes mLen) (FixedBytes aLen) (Tag × FixedBytes mLen) Nonce) :
    mraeCPAAdvantage (ccpSivSplitCipher block poly aLen mLen)
        (pairKeyGen (ProbComp.uniform Key) sampleK₂) valid validNonce A ≤
      PRF.advantage (ccpSivS2VFixed block poly (aLen := aLen) (mLen := mLen))
        (sivCPAToPRF (ccpSivEncFixed block) sampleK₂ valid validNonce false A) +
      ivCPAAdvantage (ccpSivEncFixed block) sampleK₂ valid (sivCPAToIV valid validNonce A) +
      PRF.advantage (ccpSivS2VFixed block poly (aLen := aLen) (mLen := mLen))
        (sivCPAToPRF (ccpSivEncFixed block) sampleK₂ valid validNonce true A) :=
  mraeCPAAdvantage_sivCipher_le (ccpSivS2VFixed block poly)
    (ccpSivEncFixed block) (ccpSivEncFixed block) sampleK₂ valid validNonce A

/-- **Concrete single-forgery MRAE INT-CTXT security of the key-split `ChaCha20-Poly1305-SIV`
model**: directly instantiates Layer-A `mraeIntCtxtAdvantage_sivCipher_le` (single forgery after
adaptive encryption queries, no decryption oracle) with exact 256-bit forgery floor
`(2 ^ 256 : ℝ≥0)⁻¹`. -/
theorem mraeIntCtxtAdvantage_ccpSivSplitCipher_le (aLen mLen : ℕ)
    (sampleK₂ : ProbComp Key)
    (validMsg : FixedBytes mLen → Bool) (validNonce : Nonce → Bool)
    (A : MRAEIntCtxtAdversary (FixedBytes mLen) (FixedBytes aLen) (Tag × FixedBytes mLen) Nonce) :
    mraeIntCtxtAdvantage (ccpSivSplitCipher block poly aLen mLen)
        (pairKeyGen (ProbComp.uniform Key) sampleK₂) validMsg validNonce A ≤
      PRF.advantage (ccpSivS2VFixed block poly (aLen := aLen) (mLen := mLen))
        (sivIntCtxtToPRF (ccpSivEncFixed block) (ccpSivEncFixed block)
          sampleK₂ validMsg validNonce A) +
      (2 ^ 256 : ℝ≥0)⁻¹ := by
  have h := mraeIntCtxtAdvantage_sivCipher_le (ccpSivS2VFixed block poly)
    (ccpSivEncFixed block) (ccpSivEncFixed block) sampleK₂ validMsg validNonce
    (fun _ _ _ c' => chacha20EncryptFixed_involutive block _ _ _ c') A
  simpa only [ccpSivSplitCipher, FixedBytes.card, show 8 * 32 = 256 from rfl, Nat.cast_pow,
    Nat.cast_ofNat] using h

end SplitMRAE

/-! ### Section 7: Executable RFC 8439 Primitives and End-to-End Official Test Vectors -/

private structure ChaCha20State where
  s0 : ℕ
  s1 : ℕ
  s2 : ℕ
  s3 : ℕ
  s4 : ℕ
  s5 : ℕ
  s6 : ℕ
  s7 : ℕ
  s8 : ℕ
  s9 : ℕ
  s10 : ℕ
  s11 : ℕ
  s12 : ℕ
  s13 : ℕ
  s14 : ℕ
  s15 : ℕ
  deriving DecidableEq

private def chacha20Core (k : Key) (ctr : Counter32) (n : ChaChaNonce) : ChaCha20State :=
  let rd4 (b0 b1 b2 b3 : Byte) : ℕ :=
    b0.val + b1.val * 256 + b2.val * 65536 + b3.val * 16777216
  let rotl (x p q : ℕ) : ℕ := (x * p + x / q) % 4294967296
  let qr (a b c d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
    let a := (a + b) % 4294967296
    let d := rotl (Nat.xor d a) 65536 65536
    let c := (c + d) % 4294967296
    let b := rotl (Nat.xor b c) 4096 1048576
    let a := (a + b) % 4294967296
    let d := rotl (Nat.xor d a) 256 16777216
    let c := (c + d) % 4294967296
    let b := rotl (Nat.xor b c) 128 33554432
    (a, b, c, d)
  let dr (st : ChaCha20State) : ChaCha20State :=
    let (s0, s4, s8, s12) := qr st.s0 st.s4 st.s8 st.s12
    let (s1, s5, s9, s13) := qr st.s1 st.s5 st.s9 st.s13
    let (s2, s6, s10, s14) := qr st.s2 st.s6 st.s10 st.s14
    let (s3, s7, s11, s15) := qr st.s3 st.s7 st.s11 st.s15
    let (s0, s5, s10, s15) := qr s0 s5 s10 s15
    let (s1, s6, s11, s12) := qr s1 s6 s11 s12
    let (s2, s7, s8, s13) := qr s2 s7 s8 s13
    let (s3, s4, s9, s14) := qr s3 s4 s9 s14
    ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩
  let init : ChaCha20State :=
    ⟨0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
     rd4 (k 0) (k 1) (k 2) (k 3), rd4 (k 4) (k 5) (k 6) (k 7),
     rd4 (k 8) (k 9) (k 10) (k 11), rd4 (k 12) (k 13) (k 14) (k 15),
     rd4 (k 16) (k 17) (k 18) (k 19), rd4 (k 20) (k 21) (k 22) (k 23),
     rd4 (k 24) (k 25) (k 26) (k 27), rd4 (k 28) (k 29) (k 30) (k 31),
     ctr.val, rd4 (n 0) (n 1) (n 2) (n 3), rd4 (n 4) (n 5) (n 6) (n 7),
     rd4 (n 8) (n 9) (n 10) (n 11)⟩
  let st := dr (dr (dr (dr (dr (dr (dr (dr (dr (dr init)))))))))
  ⟨(st.s0 + init.s0) % 4294967296, (st.s1 + init.s1) % 4294967296,
   (st.s2 + init.s2) % 4294967296, (st.s3 + init.s3) % 4294967296,
   (st.s4 + init.s4) % 4294967296, (st.s5 + init.s5) % 4294967296,
   (st.s6 + init.s6) % 4294967296, (st.s7 + init.s7) % 4294967296,
   (st.s8 + init.s8) % 4294967296, (st.s9 + init.s9) % 4294967296,
   (st.s10 + init.s10) % 4294967296, (st.s11 + init.s11) % 4294967296,
   (st.s12 + init.s12) % 4294967296, (st.s13 + init.s13) % 4294967296,
   (st.s14 + init.s14) % 4294967296, (st.s15 + init.s15) % 4294967296⟩

private def stateToBlock64 (st : ChaCha20State) : ChaChaBlock := fun i =>
  let w := match i.val / 4 with
    | 0 => st.s0 | 1 => st.s1 | 2 => st.s2 | 3 => st.s3
    | 4 => st.s4 | 5 => st.s5 | 6 => st.s6 | 7 => st.s7
    | 8 => st.s8 | 9 => st.s9 | 10 => st.s10 | 11 => st.s11
    | 12 => st.s12 | 13 => st.s13 | 14 => st.s14 | _ => st.s15
  let shift := match i.val % 4 with
    | 0 => 1 | 1 => 256 | 2 => 65536 | _ => 16777216
  ⟨(w / shift) % 256, Nat.mod_lt _ (by decide)⟩

private def wordBytesLE (w : ℕ) : List Byte :=
  [⟨(w / 1) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(w / 256) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(w / 65536) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(w / 16777216) % 256, Nat.mod_lt _ (by decide)⟩]

private def stateToList (st : ChaCha20State) : List Byte :=
  wordBytesLE st.s0 ++ (wordBytesLE st.s1 ++ (wordBytesLE st.s2 ++ (wordBytesLE st.s3 ++
  (wordBytesLE st.s4 ++ (wordBytesLE st.s5 ++ (wordBytesLE st.s6 ++ (wordBytesLE st.s7 ++
  (wordBytesLE st.s8 ++ (wordBytesLE st.s9 ++ (wordBytesLE st.s10 ++ (wordBytesLE st.s11 ++
  (wordBytesLE st.s12 ++ (wordBytesLE st.s13 ++ (wordBytesLE st.s14 ++
   wordBytesLE st.s15))))))))))))))

private theorem length_stateToList (st : ChaCha20State) : (stateToList st).length = 64 := rfl

private theorem getElem_stateToList (st : ChaCha20State) (i : ℕ) (hi : i < 64) :
    (stateToList st)[i]'(by rw [length_stateToList]; exact hi) = stateToBlock64 st ⟨i, hi⟩ := by
  have h : ∀ j : Fin 64,
      (stateToList st)[j.val]'(by rw [length_stateToList]; exact j.isLt) =
        stateToBlock64 st j := by
    intro j
    fin_cases j <;> rfl
  exact h ⟨i, hi⟩

/-- Pure executable RFC 8439 ChaCha20 64-byte block function ([RFC8439] Section 2.3). -/
def rfc8439ChaChaBlock : ChaChaBlockFn := fun k ctr n =>
  stateToBlock64 (chacha20Core k ctr n)

private def poly1305LeNat : List Byte → ℕ
  | [] => 0
  | b :: bs => b.val + 256 * poly1305LeNat bs

private def poly1305Loop (r p acc : ℕ) : List Byte → ℕ
  | [] => acc
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest =>
    let blk := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]
    poly1305Loop r p (((acc + poly1305LeNat blk + 2 ^ 128) * r) % p) rest
  | xs => ((acc + poly1305LeNat xs + 2 ^ (8 * xs.length)) * r) % p

private def poly1305R (k : Key) : ℕ :=
  (k 0).val + (k 1).val * 2 ^ 8 + (k 2).val * 2 ^ 16 + ((k 3).val % 16) * 2 ^ 24 +
  ((k 4).val - (k 4).val % 4) * 2 ^ 32 + (k 5).val * 2 ^ 40 + (k 6).val * 2 ^ 48 +
  ((k 7).val % 16) * 2 ^ 56 + ((k 8).val - (k 8).val % 4) * 2 ^ 64 + (k 9).val * 2 ^ 72 +
  (k 10).val * 2 ^ 80 + ((k 11).val % 16) * 2 ^ 88 + ((k 12).val - (k 12).val % 4) * 2 ^ 96 +
  (k 13).val * 2 ^ 104 + (k 14).val * 2 ^ 112 + ((k 15).val % 16) * 2 ^ 120

private def poly1305S (k : Key) : ℕ :=
  (k 16).val + (k 17).val * 2 ^ 8 + (k 18).val * 2 ^ 16 + (k 19).val * 2 ^ 24 +
  (k 20).val * 2 ^ 32 + (k 21).val * 2 ^ 40 + (k 22).val * 2 ^ 48 + (k 23).val * 2 ^ 56 +
  (k 24).val * 2 ^ 64 + (k 25).val * 2 ^ 72 + (k 26).val * 2 ^ 80 + (k 27).val * 2 ^ 88 +
  (k 28).val * 2 ^ 96 + (k 29).val * 2 ^ 104 + (k 30).val * 2 ^ 112 + (k 31).val * 2 ^ 120

private def poly1305Val (k : Key) (msg : List Byte) : ℕ :=
  (poly1305Loop (poly1305R k) (2 ^ 130 - 5) 0 msg + poly1305S k) % 2 ^ 128

/-- Pure executable RFC 8439 Poly1305 16-byte MAC ([RFC8439] Section 2.5). -/
def rfc8439Poly1305 : Poly1305Fn := fun k msg =>
  natToFixedBytesLE 16 (poly1305Val k msg)

private theorem poly1305Loop_append_of_dvd (r p acc : ℕ) :
    ∀ (xs ys : List Byte), 16 ∣ xs.length →
      poly1305Loop r p acc (xs ++ ys) = poly1305Loop r p (poly1305Loop r p acc xs) ys
  | [], _, _ => rfl
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest, ys, hdvd => by
    simp only [List.cons_append, poly1305Loop]
    exact poly1305Loop_append_of_dvd r p _ rest ys (by simp only [List.length_cons] at hdvd; omega)
  | [_], _, h | [_, _], _, h | [_, _, _], _, h | [_, _, _, _], _, h
  | [_, _, _, _, _], _, h | [_, _, _, _, _, _], _, h | [_, _, _, _, _, _, _], _, h
  | [_, _, _, _, _, _, _, _], _, h | [_, _, _, _, _, _, _, _, _], _, h
  | [_, _, _, _, _, _, _, _, _, _], _, h | [_, _, _, _, _, _, _, _, _, _, _], _, h
  | [_, _, _, _, _, _, _, _, _, _, _, _], _, h | [_, _, _, _, _, _, _, _, _, _, _, _, _], _, h
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _], _, h
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, h => by
    simp only [List.length_cons, List.length_nil] at h; omega

private theorem poly1305Val_aead_split64 (k : Key) (ad pt : List Byte)
    (rVal a1 a2 a3 pVal : ℕ) (hpt : 64 ≤ pt.length)
    (hr : poly1305R k = rVal)
    (h1 : poly1305Loop rVal (2 ^ 130 - 5) 0 (ad ++ pad16 ad) = a1)
    (h2 : poly1305Loop rVal (2 ^ 130 - 5) a1 (pt.take 64) = a2)
    (h3 : poly1305Loop rVal (2 ^ 130 - 5) a2 (pt.drop 64 ++ pad16 pt) = a3)
    (h4 : (poly1305Loop rVal (2 ^ 130 - 5) a3 (writeLE64 ad.length ++ writeLE64 pt.length) +
      poly1305S k) % 2 ^ 128 = pVal) :
    poly1305Val k (poly1305AeadInput ad pt) = pVal := by
  have hlen1 : 16 ∣ (ad ++ pad16 ad).length := by
    simp only [List.length_append, length_pad16, pad16Len]; omega
  have hlen2 : 16 ∣ (pt.take 64).length := by simp only [List.length_take]; omega
  have hlen3 : 16 ∣ (pt.drop 64 ++ pad16 pt).length := by
    simp only [List.length_append, List.length_drop, length_pad16, pad16Len]; omega
  have hinput : poly1305AeadInput ad pt = (ad ++ pad16 ad) ++ ((pt.take 64) ++
      ((pt.drop 64 ++ pad16 pt) ++ (writeLE64 ad.length ++ writeLE64 pt.length))) := by
    simp only [poly1305AeadInput, List.append_assoc]
    congr 2
    rw [← List.append_assoc (pt.take 64), List.take_append_drop]
  rw [poly1305Val, hr, hinput, poly1305Loop_append_of_dvd _ _ _ _ _ hlen1, h1,
    poly1305Loop_append_of_dvd _ _ _ _ _ hlen2, h2,
    poly1305Loop_append_of_dvd _ _ _ _ _ hlen3, h3, h4]

private theorem ccpSivS2V_rfc8439_eq (k : Key) (n : Nonce) (ad pt : List Byte)
    (subSt tagSt : ChaCha20State) (pVal : ℕ)
    (hsub : chacha20Core k (splitNonce16 n).1 (splitNonce16 n).2 = subSt)
    (hpoly : poly1305Val (lo32 (stateToBlock64 subSt)) (poly1305AeadInput ad pt) = pVal)
    (htag : chacha20Core (hi32 (stateToBlock64 subSt))
      (splitNonce16 (natToFixedBytesLE 16 pVal)).1
      (splitNonce16 (natToFixedBytesLE 16 pVal)).2 = tagSt) :
    ccpSivS2V rfc8439ChaChaBlock rfc8439Poly1305 k ⟨n, ad, pt⟩ = lo32 (stateToBlock64 tagSt) := by
  simp only [ccpSivS2V, ccpSivTagFromSubkey, ccpSivPoly1305Tag, ccpSivTagKey, ccpSivPolyKey,
    ccpSivSubkeys, rfc8439ChaChaBlock, rfc8439Poly1305, hsub, hpoly, htag]

private theorem ccpSivStreamEnc_rfc8439_eq (k : Key) (n : Nonce) (tag : Tag)
    (payload : List Byte) (subSt ekSt ks0 ks1 : ChaCha20State)
    (hlen : payload.length ≤ 128)
    (hsub : chacha20Core k (splitNonce16 n).1 (splitNonce16 n).2 = subSt)
    (hek : chacha20Core (hi32 (stateToBlock64 subSt))
      (splitNonce16 (tagEncKeyInput tag)).1 (splitNonce16 (tagEncKeyInput tag)).2 = ekSt)
    (hks0 : chacha20Core (hi32 (stateToBlock64 ekSt)) ⟨0, by decide⟩ (tagEncNonce tag) = ks0)
    (hks1 : 64 < payload.length →
      chacha20Core (hi32 (stateToBlock64 ekSt)) ⟨1, by decide⟩ (tagEncNonce tag) = ks1) :
    ccpSivStreamEnc rfc8439ChaChaBlock k n tag payload =
      List.zipWith xorByte (payload.take 64) (stateToList ks0) ++
      List.zipWith xorByte (payload.drop 64) (stateToList ks1) := by
  simp only [ccpSivStreamEnc, ccpSivEncKeyFromSubkey, ccpSivTagKey, ccpSivSubkeys,
    chacha20Encrypt, rfc8439ChaChaBlock, hsub, hek]
  refine List.ext_getElem (by simp only [List.length_mapIdx, List.length_append,
    List.length_zipWith, List.length_take, List.length_drop, length_stateToList]; omega)
    fun i h₁ h₂ => ?_
  simp only [List.length_mapIdx] at h₁
  simp only [List.getElem_mapIdx, chacha20KeystreamByte, rfc8439ChaChaBlock, List.getElem_append,
    List.length_zipWith, List.length_take, length_stateToList]
  split_ifs with hi
  · have hctr : (⟨(0 + i / 64) % 2 ^ 32, Nat.mod_lt _ (by decide)⟩ : Counter32) =
        ⟨0, by decide⟩ := Fin.ext (by dsimp; omega)
    have hmod : (⟨i % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) = ⟨i, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [List.getElem_zipWith, List.getElem_take, getElem_stateToList, hctr, hks0, hmod]
  · have hctr : (⟨(0 + i / 64) % 2 ^ 32, Nat.mod_lt _ (by decide)⟩ : Counter32) =
        ⟨1, by decide⟩ := Fin.ext (by dsimp; omega)
    have hlt : i - min (min 64 payload.length) 64 < 64 := by omega
    have hmod : (⟨i % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) =
        ⟨i - min (min 64 payload.length) 64, hlt⟩ := Fin.ext (by dsimp; omega)
    rw [List.getElem_zipWith, List.getElem_drop, getElem_stateToList _ _ hlt, hctr,
      hks1 (by omega), hmod]
    congr 2
    omega

private theorem ccpSivCipher_rfc8439_decrypt_none_of_tag0_ne
    (k : Key) (n : Nonce) (ad ct decPt : List Byte) (tag : Tag)
    (subSt ekSt ks0 retagSt : ChaCha20State) (pVal : ℕ)
    (hlen : ct.length ≤ 64)
    (hsub : chacha20Core k (splitNonce16 n).1 (splitNonce16 n).2 = subSt)
    (hek : chacha20Core (hi32 (stateToBlock64 subSt))
      (splitNonce16 (tagEncKeyInput tag)).1 (splitNonce16 (tagEncKeyInput tag)).2 = ekSt)
    (hks0 : chacha20Core (hi32 (stateToBlock64 ekSt)) ⟨0, by decide⟩ (tagEncNonce tag) = ks0)
    (hdec : List.zipWith xorByte (ct.take 64) (stateToList ks0) ++
      List.zipWith xorByte (ct.drop 64) (stateToList ks0) = decPt)
    (hpoly : poly1305Val (lo32 (stateToBlock64 subSt)) (poly1305AeadInput ad decPt) = pVal)
    (hretag : chacha20Core (hi32 (stateToBlock64 subSt))
      (splitNonce16 (natToFixedBytesLE 16 pVal)).1
      (splitNonce16 (natToFixedBytesLE 16 pVal)).2 = retagSt)
    (hne : lo32 (stateToBlock64 retagSt) 0 ≠ tag 0) :
    (ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305).decrypt k (tag, ct) ad n = none := by
  have hstream := ccpSivStreamEnc_rfc8439_eq k n tag ct subSt ekSt ks0 ks0 (by omega)
    hsub hek hks0 (fun h => absurd h (by omega))
  have hs2v := ccpSivS2V_rfc8439_eq k n ad decPt subSt retagSt pVal hsub hpoly hretag
  simp only [ccpSivCipher, singleKeySIVCipher, hstream, hdec, hs2v]
  split_ifs with heq
  · exact absurd (congrFun heq 0) hne
  · rfl

private def bytesOfList (n : ℕ) (xs : List Byte) : FixedBytes n :=
  fun i => xs.getD i.val 0

/-- Official RFC 8439 Section 2.3.2 ChaCha20 block test vector check (`key = 00..1f`, `ctr = 1`,
`nonce = 000000090000004a00000000`). -/
private example :
    chacha20Core
      (bytesOfList 32 [
        0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
        0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
        0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
        0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f])
      ⟨1, by decide⟩
      (bytesOfList 12 [
        0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00]) =
    ⟨0xe4e7f110, 0x15593bd1, 0x1fdd0f50, 0xc47120a3,
     0xc7f4d1c7, 0x0368c033, 0x9aaa2204, 0x4e6cd4c3,
     0x466482d2, 0x09aa9f07, 0x05d7c214, 0xa2028bd9,
     0xd19c12b5, 0xb94e16de, 0xe883d0cb, 0x4e3c50a2⟩ := by
  decide

private def tvKey : Key := bytesOfList 32 [
  0x1a, 0x1e, 0xa9, 0x53, 0x7e, 0xf6, 0xe0, 0x58, 0x7a, 0xc4, 0xd3, 0x6d,
  0x4c, 0x73, 0xe0, 0x7b, 0x15, 0x26, 0xe1, 0x8b, 0xf5, 0xbb, 0x00, 0x8f,
  0x63, 0xe4, 0xa4, 0x9b, 0x21, 0x78, 0xa8, 0xd2
]

private def tvNonce : Nonce := bytesOfList 16 [
  0x53, 0x0e, 0xe5, 0xe3, 0xda, 0xe7, 0x69, 0x30, 0x17, 0xd2, 0x8e, 0x5d,
  0x7c, 0x69, 0x36, 0xce
]

private def tvSubSt : ChaCha20State :=
  ⟨0xd214bd84, 0x72ad5386, 0xb4a4f67a, 0x98112a40,
   0xf5cb2183, 0x3d90a4ee, 0xb1f43b0c, 0x6847db8b,
   0x6dc1356a, 0xa415246a, 0x51821777, 0x8a712f5e,
   0x5369d672, 0x8873f29f, 0x0d5f0c8b, 0x16395753⟩

private theorem tvSubSt_eq :
    chacha20Core tvKey (splitNonce16 tvNonce).1 (splitNonce16 tvNonce).2 = tvSubSt := by
  decide

private def tv1Tag : Tag := bytesOfList 32 [
  0x85, 0xeb, 0xd6, 0xb3, 0xa2, 0xdb, 0xad, 0x07, 0xd4, 0x81, 0x12, 0x83,
  0xaa, 0xf9, 0x77, 0x7a, 0xcf, 0xf5, 0x8b, 0xda, 0xb4, 0x09, 0x39, 0xa1,
  0x32, 0x37, 0xbe, 0x73, 0xd3, 0xdd, 0xd7, 0x3a
]

private def tv5Ad : List Byte := [
  0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7
]

private def tv5Pt : List Byte := [
  0x4c, 0x61, 0x64, 0x69, 0x65, 0x73, 0x20, 0x61, 0x6e, 0x64, 0x20, 0x47,
  0x65, 0x6e, 0x74, 0x6c, 0x65, 0x6d, 0x65, 0x6e, 0x20, 0x6f, 0x66, 0x20,
  0x74, 0x68, 0x65, 0x20, 0x63, 0x6c, 0x61, 0x73, 0x73, 0x20, 0x6f, 0x66,
  0x20, 0x27, 0x39, 0x39, 0x3a, 0x20, 0x49, 0x66, 0x20, 0x49, 0x20, 0x63,
  0x6f, 0x75, 0x6c, 0x64, 0x20, 0x6f, 0x66, 0x66, 0x65, 0x72, 0x20, 0x79,
  0x6f, 0x75, 0x20, 0x6f, 0x6e, 0x6c, 0x79, 0x20, 0x6f, 0x6e, 0x65, 0x20,
  0x74, 0x69, 0x70, 0x20, 0x66, 0x6f, 0x72, 0x20, 0x74, 0x68, 0x65, 0x20,
  0x66, 0x75, 0x74, 0x75, 0x72, 0x65, 0x2c, 0x20, 0x73, 0x75, 0x6e, 0x73,
  0x63, 0x72, 0x65, 0x65, 0x6e, 0x20, 0x77, 0x6f, 0x75, 0x6c, 0x64, 0x20,
  0x62, 0x65, 0x20, 0x69, 0x74, 0x2e
]

private def tv5Ct : List Byte := [
  0x65, 0x04, 0x7a, 0xb0, 0xad, 0xa9, 0x75, 0x74, 0x7e, 0x1a, 0x17, 0x37,
  0xab, 0xd6, 0xcb, 0x0a, 0xeb, 0x12, 0x6b, 0x8e, 0x8f, 0x97, 0x4c, 0x6d,
  0xc0, 0xa4, 0x5e, 0x09, 0x1a, 0x49, 0x92, 0xad, 0x11, 0x90, 0x08, 0x0a,
  0xb2, 0xac, 0xc2, 0xa5, 0xa6, 0x2c, 0x9f, 0xff, 0x72, 0x46, 0x6f, 0x7e,
  0x05, 0x4d, 0x2b, 0x4e, 0x94, 0x74, 0xf0, 0x1d, 0x5b, 0x20, 0x0c, 0xc6,
  0x78, 0x8e, 0x0e, 0x30, 0x35, 0x18, 0x42, 0xfc, 0x05, 0x8f, 0xae, 0xe1,
  0x4f, 0xe9, 0x7f, 0xe7, 0xce, 0xe8, 0xd0, 0xc8, 0x4e, 0x64, 0xfa, 0x1b,
  0x55, 0xc1, 0x9e, 0x65, 0x84, 0x68, 0xd6, 0x03, 0x53, 0x76, 0x61, 0x61,
  0x82, 0xd6, 0xd0, 0x9e, 0x30, 0x66, 0xe9, 0x31, 0x81, 0x34, 0xe4, 0xe2,
  0xbf, 0xad, 0xfd, 0x38, 0x12, 0x56
]

private def tv5Tag : Tag := bytesOfList 32 [
  0xe8, 0x5b, 0x5e, 0x83, 0x8e, 0x89, 0xc8, 0x4d, 0x2f, 0x54, 0x4f, 0x40,
  0xcd, 0x65, 0xbc, 0xcc, 0xfe, 0x6f, 0x44, 0x38, 0xed, 0x63, 0x25, 0xa0,
  0x6d, 0x30, 0x18, 0x81, 0xec, 0x2e, 0x90, 0xd2
]

private def tv6Ad : List Byte := [
  0x28, 0x91, 0xec, 0x11, 0x1a, 0x27, 0xc5, 0x5b, 0x3a, 0x67, 0x57, 0xff,
  0x17, 0x3e, 0xf9, 0xcf, 0xc0, 0x2b, 0xb6, 0x82, 0xbc, 0xee, 0x4a, 0xaa,
  0x31, 0x77, 0x15, 0xb0, 0xb7, 0x89, 0x5a, 0x58
]

private def tv6Pt : List Byte := [
  0xae, 0xad, 0xc4, 0x8d, 0x4a, 0x2e, 0xa7, 0xee, 0x06, 0xf9, 0xf4, 0x1a,
  0x6f, 0xbc, 0xd6, 0x51, 0xac, 0x5d, 0xf1, 0x58, 0x86, 0x0e, 0x14, 0xaf,
  0x1f, 0xb0, 0xeb, 0xbe, 0x0a, 0x04, 0xba, 0xb2
]

private def tv6Ct : List Byte := [
  0x10, 0x28, 0x7f, 0x0d, 0x99, 0x4c, 0xa8, 0xb9, 0x20, 0xdc, 0xed, 0xe7,
  0xce, 0x86, 0xa2, 0x9a, 0x05, 0x5a, 0xc8, 0xe1, 0xc0, 0xca, 0x14, 0xfe,
  0x65, 0x1b, 0xb3, 0x63, 0xa2, 0xaf, 0x7e, 0x03
]

private def tv6Tag : Tag := bytesOfList 32 [
  0x92, 0x83, 0x51, 0x5c, 0x1a, 0x67, 0xbf, 0x92, 0x34, 0x49, 0x40, 0x25,
  0x35, 0x66, 0x84, 0xab, 0xae, 0x83, 0x25, 0xad, 0x5a, 0x2f, 0x7c, 0xe2,
  0x75, 0xac, 0x7f, 0xa4, 0x9d, 0x88, 0xd7, 0x35
]

private def tv6EkSt : ChaCha20State :=
  ⟨0xfe010e3d, 0x1b28684a, 0xb74d8312, 0xb4d2acdf,
   0xe5a3e0b4, 0xe165a60c, 0x04fa71d5, 0x72e0d88f,
   0x2b2bb19f, 0x72dbb0d0, 0x1b7d34b4, 0xd23fdb09,
   0x1a79e2b1, 0x0a8eb85c, 0xcc384e7c, 0xc666217d⟩

private def tv6Ks0St : ChaCha20State :=
  ⟨0x80bb85be, 0x570f62d3, 0xfd192526, 0xcb743aa1,
   0xb93907a9, 0x5100c446, 0xdd58ab7a, 0xb1c4aba8,
   0x7f0bb300, 0x0e4ccc51, 0x302ae8e5, 0x1b794438,
   0xd0c55f26, 0x5c96ad93, 0xa9f83c02, 0x1c0b131e⟩

private theorem tv6EkSt_eq :
    chacha20Core (hi32 (stateToBlock64 tvSubSt))
      (splitNonce16 (tagEncKeyInput tv6Tag)).1
      (splitNonce16 (tagEncKeyInput tv6Tag)).2 = tv6EkSt := by
  decide

private theorem tv6Ks0St_eq :
    chacha20Core (hi32 (stateToBlock64 tv6EkSt)) ⟨0, by decide⟩ (tagEncNonce tv6Tag) =
      tv6Ks0St := by
  decide

/-- Exact `poly1305AeadInput` byte-framing check on Test Vectors 1 and 6 plus non-16-aligned
padding (`12`-byte AD of Test Vector 5 with `14`-byte plaintext)
([C2SPChaCha20Poly1305SIV] lines 80, 307–401). -/
private example :
    poly1305AeadInput [] [] = List.replicate 16 0 ∧
    (poly1305AeadInput tv5Ad (List.replicate 14 0x41)).length = 48 ∧
    (poly1305AeadInput tv5Ad (List.replicate 14 0x41)).drop 32 =
      [0x0c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x0e, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ∧
    (poly1305AeadInput tv6Ad tv6Pt).length = 80 ∧
    (poly1305AeadInput tv6Ad tv6Pt).drop 64 =
      [0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := by
  decide

/-- Exact length and 64-bit length trailer of `poly1305AeadInput` for Test Vector 5
(`12`-byte AD, `114`-byte plaintext; [C2SPChaCha20Poly1305SIV] lines 371–385). -/
private example :
    (poly1305AeadInput tv5Ad tv5Pt).length = 160 ∧
    (poly1305AeadInput tv5Ad tv5Pt).drop 144 =
      [0x0c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x72, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := by
  constructor
  · simp [poly1305AeadInput, pad16, pad16Len, tv5Ad, tv5Pt]
  · have hlen : (tv5Ad ++ pad16 tv5Ad ++ tv5Pt ++ pad16 tv5Pt).length = 144 := by
      simp [pad16, pad16Len, tv5Ad, tv5Pt]
    rw [poly1305AeadInput, List.append_assoc, ← hlen, List.drop_left]
    have h1 : tv5Ad.length = 12 := rfl
    have h2 : tv5Pt.length = 114 := rfl
    rw [h1, h2]
    decide

/-- Official C2SP Test Vector 1 genuine end-to-end encryption and decryption check on
`ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305` ([C2SPChaCha20Poly1305SIV] lines 307–321). -/
private example :
    let E := ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305
    E.encrypt tvKey [] [] tvNonce = (tv1Tag, []) ∧
    E.decrypt tvKey (tv1Tag, []) [] tvNonce = some [] := by
  let E := ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305
  let tagSt : ChaCha20State :=
    ⟨0xb3d6eb85, 0x07addba2, 0x831281d4, 0x7a77f9aa,
     0xda8bf5cf, 0xa13909b4, 0x73be3732, 0x3ad7ddd3,
     0xec9063c3, 0x54a05752, 0xbec236ab, 0xd94ae7ca,
     0xee288a91, 0x785e0846, 0x389c869b, 0xdaadd3ec⟩
  have htag : ccpSivS2V rfc8439ChaChaBlock rfc8439Poly1305 tvKey ⟨tvNonce, [], []⟩ = tv1Tag := by
    have h := ccpSivS2V_rfc8439_eq tvKey tvNonce [] [] tvSubSt tagSt
      0x725d505bb7c26f2240e94d53f8650e68 tvSubSt_eq (by decide) (by decide)
    exact h.trans (by decide)
  have henc : E.encrypt tvKey [] [] tvNonce = (tv1Tag, []) := by
    simp only [E, ccpSivCipher, singleKeySIVCipher, htag, ccpSivStreamEnc, chacha20Encrypt,
      List.mapIdx_nil]
  exact ⟨henc, henc ▸ correct_ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305 tvKey [] [] tvNonce⟩

/-- Official C2SP Test Vector 5 genuine end-to-end encryption and decryption check on
`ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305` (`12`-byte AD, `114`-byte plaintext, exercising
non-16-aligned padding and multi-block ChaCha20 counters `ctr = 0` and `ctr = 1`;
[C2SPChaCha20Poly1305SIV] lines 371–385). -/
private example :
    let E := ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305
    E.encrypt tvKey tv5Pt tv5Ad tvNonce = (tv5Tag, tv5Ct) ∧
    E.decrypt tvKey (tv5Tag, tv5Ct) tv5Ad tvNonce = some tv5Pt := by
  let E := ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305
  let tagSt : ChaCha20State :=
    ⟨0x835e5be8, 0x4dc8898e, 0x404f542f, 0xccbc65cd, 0x38446ffe, 0xa02563ed, 0x8118306d,
     0xd2902eec, 0x4f414314, 0xb9404be0, 0xed4b2fa9, 0xa1f26428, 0xee5fdcd4, 0xe4f70724,
     0xaf9e84ee, 0x3236e936⟩
  let ekSt : ChaCha20State :=
    ⟨0x7ccaca21, 0xb2b62bd9, 0x6e314051, 0x0714f872, 0xe2759970, 0x3a7b060d, 0x248b0973,
     0x768c2c93, 0x0e325b03, 0xd5c2113f, 0x77444c10, 0x6649f254, 0xa81e62ca, 0xc7f29c32,
     0x8392b796, 0x48e05e0d⟩
  let ks0St : ChaCha20State :=
    ⟨0xd91e6529, 0x1555dac8, 0x70377e10, 0x66bfb8ce, 0xe00e7f8e, 0x4d2af8af, 0x293bccb4,
     0xdef32579, 0x6c67b062, 0x9cfb8b92, 0x99d60c9c, 0x1d4f0f52, 0x2a47386a, 0x7b961bb4,
     0xbf2c523e, 0x5f2efb17⟩
  let ks1St : ChaCha20State :=
    ⟨0xdc3b745b, 0xc1cbe16a, 0xc70f803b, 0xe8a287a8, 0x3b9f0c3a, 0x10eab433, 0x23fa0df6,
     0x120f0320, 0xfbb5a4e1, 0x5e9e465e, 0xc28058f4, 0x51ddc8dd, 0x26497866, 0x525470e5,
     0x8896a1ee, 0x44b9b61a⟩
  have hpoly : poly1305Val (lo32 (stateToBlock64 tvSubSt)) (poly1305AeadInput tv5Ad tv5Pt) =
      0x6f61559de8d8d786b66346409a64a51d :=
    poly1305Val_aead_split64 _ tv5Ad tv5Pt 0x8112a4004a4f67802ad53840214bd84
      0x1f609870ed1e8f7eeeacae0f8f96a5851 0x26ce21d437863953a351bb7b1e44dbe05
      0x11460f51f70ad7a82c7ed6b2b8d881312 _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have htag : ccpSivS2V rfc8439ChaChaBlock rfc8439Poly1305 tvKey ⟨tvNonce, tv5Ad, tv5Pt⟩ =
      tv5Tag :=
    (ccpSivS2V_rfc8439_eq tvKey tvNonce tv5Ad tv5Pt tvSubSt tagSt _
      tvSubSt_eq hpoly (by decide)).trans (by decide)
  have hct : ccpSivStreamEnc rfc8439ChaChaBlock tvKey tvNonce tv5Tag tv5Pt = tv5Ct := by
    rw [ccpSivStreamEnc_rfc8439_eq tvKey tvNonce tv5Tag tv5Pt tvSubSt ekSt ks0St ks1St
      (by decide) tvSubSt_eq (by decide) (by decide) (fun _ => by decide),
      ← List.take_append_drop 64 tv5Ct]
    exact congrArg₂ (· ++ ·) (by decide) (by decide)
  have henc : E.encrypt tvKey tv5Pt tv5Ad tvNonce = (tv5Tag, tv5Ct) := by
    simp only [E, ccpSivCipher, singleKeySIVCipher, htag, hct]
  exact ⟨henc, henc ▸ correct_ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305
    tvKey tv5Pt tv5Ad tvNonce⟩

/-- Official C2SP Test Vector 6 genuine end-to-end encryption, decryption, and wire-format
`appendTag` / `splitTag` check on `ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305`
([C2SPChaCha20Poly1305SIV] lines 387–401). -/
private example :
    let E := ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305
    E.encrypt tvKey tv6Pt tv6Ad tvNonce = (tv6Tag, tv6Ct) ∧
    E.decrypt tvKey (tv6Tag, tv6Ct) tv6Ad tvNonce = some tv6Pt ∧
    splitTag (appendTag (tv6Tag, tv6Ct)) = some (tv6Tag, tv6Ct) := by
  let E := ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305
  let tagSt : ChaCha20State :=
    ⟨0x5c518392, 0x92bf671a, 0x25404934, 0xab846635,
     0xad2583ae, 0xe27c2f5a, 0xa47fac75, 0x35d7889d,
     0xea060e43, 0x4f12597f, 0x88c84484, 0x2640c280,
     0xcb3abeed, 0x6a29394a, 0xf1d88dfc, 0x83b9043f⟩
  have htag : ccpSivS2V rfc8439ChaChaBlock rfc8439Poly1305 tvKey ⟨tvNonce, tv6Ad, tv6Pt⟩ =
      tv6Tag := by
    have h := ccpSivS2V_rfc8439_eq tvKey tvNonce tv6Ad tv6Pt tvSubSt tagSt
      0x74b0e2de1c9c014f33927a65e4de44a3 tvSubSt_eq (by decide) (by decide)
    exact h.trans (by decide)
  have hct : ccpSivStreamEnc rfc8439ChaChaBlock tvKey tvNonce tv6Tag tv6Pt = tv6Ct := by
    have h := ccpSivStreamEnc_rfc8439_eq tvKey tvNonce tv6Tag tv6Pt tvSubSt tv6EkSt tv6Ks0St
      tv6Ks0St (by decide) tvSubSt_eq tv6EkSt_eq tv6Ks0St_eq (fun h => absurd h (by decide))
    exact h.trans (by decide)
  have henc : E.encrypt tvKey tv6Pt tv6Ad tvNonce = (tv6Tag, tv6Ct) := by
    simp only [E, ccpSivCipher, singleKeySIVCipher, htag, hct]
  exact ⟨henc,
    henc ▸ correct_ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305 tvKey tv6Pt tv6Ad tvNonce,
    splitTag_appendTag (tv6Tag, tv6Ct)⟩

/-- Official C2SP tampered-parameter rejection check on Test Vector 6 using the real RFC 8439
primitives (`rfc8439ChaChaBlock`, `rfc8439Poly1305`): tampering with key or nonce causes decryption
to return `none` ([C2SPChaCha20Poly1305SIV] lines 302–305). -/
private example :
    let E := ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305
    let badKey : Key := fun i => if i.val = 0 then xorByte (tvKey i) 1 else tvKey i
    let badNonce : Nonce := fun i => if i.val = 0 then xorByte (tvNonce i) 1 else tvNonce i
    E.decrypt badKey (tv6Tag, tv6Ct) tv6Ad tvNonce = none ∧
    E.decrypt tvKey (tv6Tag, tv6Ct) tv6Ad badNonce = none := by
  let badKey : Key := fun i => if i.val = 0 then xorByte (tvKey i) 1 else tvKey i
  let badNonce : Nonce := fun i => if i.val = 0 then xorByte (tvNonce i) 1 else tvNonce i
  let kSub : ChaCha20State :=
    ⟨0xb67550f2, 0x12d195be, 0x22cbc176, 0xe61e245c, 0xbaf105e6, 0x2b1b74ac, 0x709c92a2,
     0xa3542c42, 0x154cb2da, 0xdb8b5b1c, 0xc47a6c37, 0x9d70794a, 0x2411c355, 0x0d14f464,
     0x8f7bc5fb, 0x1a4c5e65⟩
  let kEk : ChaCha20State :=
    ⟨0x1a5a5bf0, 0x5dd9811f, 0x4ee9f59f, 0xfbe0196d, 0x4d30b232, 0xfc3ac9d6, 0xab6bc267,
     0x63a4f03a, 0xec6bbe00, 0xaddbd87c, 0xbefac00f, 0x9c62f944, 0x6aebf1d4, 0x7f26cf2e,
     0x2c27d691, 0x28e83193⟩
  let kKs : ChaCha20State :=
    ⟨0x3ec9bc30, 0x9690a069, 0xe4593b9d, 0x760d32ba, 0x4d4270e9, 0xd61ced63, 0x207293c8,
     0x68450ac7, 0xbb213d45, 0x0ea32f36, 0x0a43c305, 0x56122b77, 0x59d1759f, 0x91e95324,
     0x2f90ff58, 0xcd631942⟩
  let kRetag : ChaCha20State :=
    ⟨0xc5a3b672, 0x52f27db4, 0x13a0f294, 0x62524b3a, 0xc3cfb7d5, 0xff1caa8f, 0x5cd53261,
     0xdadeed04, 0x13e4f5a6, 0x54782071, 0x4805885d, 0xba758614, 0x1e0441ca, 0x83ff2f3c,
     0x8629cb9f, 0x54a30e25⟩
  let nSub : ChaCha20State :=
    ⟨0xf20f4c80, 0x39885b17, 0x7e8518b7, 0xdccec70e, 0xe93811ce, 0xe05a6712, 0xc4ae0ea3,
     0xf2a933d0, 0x064d5ddd, 0x8736b75a, 0x7f335f5a, 0xdade5fe0, 0xf0966e0f, 0x3b6f3356,
     0x3ecd67db, 0xedb77435⟩
  let nEk : ChaCha20State :=
    ⟨0xc9e4bcdb, 0x9cbc33bc, 0x672e8f8a, 0xb5b7eb02, 0xf197bfff, 0x9e301cea, 0x80c46848,
     0x953dee79, 0xfc235a00, 0x2a312285, 0x7e5c3845, 0xeaabc51f, 0xa8df018c, 0xabc75247,
     0x0a9b1845, 0x39ef2ff5⟩
  let nKs : ChaCha20State :=
    ⟨0x59c877aa, 0x80639c11, 0x1300209b, 0x932434e9, 0x74462ee4, 0x8660d300, 0x381bda6d,
     0xc60ecec1, 0xb52b988b, 0x1707e6b6, 0x547e9b7f, 0x64bd84c3, 0xb91722e5, 0x849c13d1,
     0xfd615184, 0xcacf9bd2⟩
  let nRetag : ChaCha20State :=
    ⟨0xa3d16526, 0x0715b634, 0x327917ef, 0x993ba1e4, 0x8d5b1922, 0x6435bea8, 0xf505a8a4,
     0x3716aba5, 0x19e4d779, 0xa71903ef, 0x42756bbb, 0x314b8fdb, 0x3913f2c8, 0xb3809698,
     0x3a7110ac, 0x17c312de⟩
  refine ⟨?_, ?_⟩
  · exact ccpSivCipher_rfc8439_decrypt_none_of_tag0_ne badKey tvNonce tv6Ad tv6Ct _ tv6Tag
      kSub kEk kKs kRetag 0xa48d84b47defabfd26d35ab205704985
      (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
  · exact ccpSivCipher_rfc8439_decrypt_none_of_tag0_ne tvKey badNonce tv6Ad tv6Ct _ tv6Tag
      nSub nEk nKs nRetag 0x4933ea89c105398e12dab51f4cc05d1a
      (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)

/-- Official C2SP tampered-parameter rejection check on Test Vector 6 using the real RFC 8439
primitives (`rfc8439ChaChaBlock`, `rfc8439Poly1305`): tampering with associated data, ciphertext,
or tag individually causes decryption to return `none` ([C2SPChaCha20Poly1305SIV]
lines 302–305). -/
private example :
    let E := ccpSivCipher rfc8439ChaChaBlock rfc8439Poly1305
    let badTag : Tag := fun i => if i.val = 0 then xorByte (tv6Tag i) 1 else tv6Tag i
    let badCt : List Byte := match tv6Ct with | b :: rest => xorByte b 1 :: rest | [] => []
    E.decrypt tvKey (tv6Tag, tv6Ct) [] tvNonce = none ∧
    E.decrypt tvKey (tv6Tag, badCt) tv6Ad tvNonce = none ∧
    E.decrypt tvKey (badTag, tv6Ct) tv6Ad tvNonce = none := by
  let badTag : Tag := fun i => if i.val = 0 then xorByte (tv6Tag i) 1 else tv6Tag i
  let badCt : List Byte := match tv6Ct with | b :: rest => xorByte b 1 :: rest | [] => []
  let adRetag : ChaCha20State :=
    ⟨0x9a8a00d7, 0x999fe817, 0x8bd17e71, 0x8a49cc9d, 0x5abc527d, 0xa4771b16, 0x37d81387,
     0xa6d2312c, 0x4791d118, 0x0f66c02d, 0x76a6a785, 0x62a8d878, 0xc31e9449, 0x7626be36,
     0x9eeecb08, 0x59e96f90⟩
  let ctRetag : ChaCha20State :=
    ⟨0xc357d7b9, 0x9da7269f, 0x2efd33e2, 0xb561a2e7, 0x8f8ae8b9, 0xbedf0927, 0x2078e084,
     0xa4f1032b, 0xbe50c357, 0xbeef7de1, 0xb263fb21, 0xc271ec8a, 0x97f88520, 0xbb695035,
     0xb3757cfd, 0x1549fb2d⟩
  let tEk : ChaCha20State :=
    ⟨0x171db923, 0xac6b23ca, 0x302553c9, 0x6e792815, 0x1e73f2b5, 0xfe335051, 0x7eb78402,
     0x34a5d3d1, 0x0b213c5f, 0x81ba2e22, 0xe96dacf5, 0xea5b9e51, 0x7f4da152, 0xe7bb2f1c,
     0x7c80562a, 0x6bc71ad8⟩
  let tKs : ChaCha20State :=
    ⟨0x8d754063, 0x6953dd4c, 0xdf8a075f, 0x51fe06a3, 0x386204aa, 0xfdf191ec, 0x0a5a08c4,
     0x21c70fe0, 0x2eff438d, 0x83d4685d, 0x6b6dc632, 0x2431110c, 0xc1cc7f02, 0xecede788,
     0x9de5f868, 0xe0e8d02f⟩
  let tRetag : ChaCha20State :=
    ⟨0x15215350, 0x4497e32a, 0x7de36c5b, 0xe731724b, 0x74dc08b6, 0xfd9e5d7a, 0x0ca11d27,
     0xb9cf39e4, 0xcf97649a, 0x83220621, 0xd5e281bb, 0x5e725d77, 0x22d1e849, 0xf145ea38,
     0x17519b20, 0x7237fd47⟩
  refine ⟨?_, ?_, ?_⟩
  · exact ccpSivCipher_rfc8439_decrypt_none_of_tag0_ne tvKey tvNonce [] tv6Ct _ tv6Tag
      tvSubSt tv6EkSt tv6Ks0St adRetag 0x8a1aef00c8038b358033783ee91e4e4d
      (by decide) tvSubSt_eq tv6EkSt_eq tv6Ks0St_eq rfl (by decide) (by decide) (by decide)
  · exact ccpSivCipher_rfc8439_decrypt_none_of_tag0_ne tvKey tvNonce tv6Ad badCt _ tv6Tag
      tvSubSt tv6EkSt tv6Ks0St ctRetag 0x68cd0ccf12e841d708ee681280607bd1
      (by decide) tvSubSt_eq tv6EkSt_eq tv6Ks0St_eq rfl (by decide) (by decide) (by decide)
  · exact ccpSivCipher_rfc8439_decrypt_none_of_tag0_ne tvKey tvNonce tv6Ad tv6Ct _ badTag
      tvSubSt tEk tKs tRetag 0x165dbbb1261cf3f80c1cb68be0b16dd9
      (by decide) tvSubSt_eq (by decide) (by decide) rfl (by decide) (by decide) (by decide)

/-- Non-vacuity check on the 256-bit tag forgery floor of
`mraeIntCtxtAdvantage_ccpSivSplitCipher_le`: `(2 ^ 256 : ℝ≥0)⁻¹ < 1`. -/
private example : ((2 ^ 256 : ℝ≥0)⁻¹ : ℝ≥0) < 1 := by
  norm_num

end Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV
