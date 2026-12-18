/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
public import CslibFrontier.Crypto.Protocols.AEAD.SIV
import CslibFrontier.Crypto.Primitives.ByteString.Uniform

/-!
# C2SP ChaCha20-Poly1305-SIV (`c2sp.org/chacha20-poly1305-siv`)

This module formalizes the C2SP `ChaCha20-Poly1305-SIV` (`CCP-SIV`) misuse-resistant,
key-committing AEAD specification ([C2SPChaCha20Poly1305SIV], v0.0.1 by Samuel Lucas, pinned to
`C2SP/C2SP@036496465e60816d209d67dbf550e5f3d7c79d81`) on top of the Layer-A SIV engine
(`CslibFrontier.Crypto.Protocols.AEAD.SIV`).

## Specification mapping ([C2SPChaCha20Poly1305SIV])

1. **Constants and types (lines 82–90):**
   * `keyLen = 32` (`K_LEN`), `nonceLen = 16` (`N_LEN`), `tagLen = 32` (`T_LEN`),
     `poly1305TagLen = 16`, `chachaBlockLen = 64`, `chachaNonceLen = 12`,
     `maxAdLen = 2 ^ 38` (`A_MAX`), `maxPlaintextLen = 2 ^ 38` (`P_MAX`),
     `maxCiphertextLen = maxPlaintextLen + tagLen` (`C_MAX`).
   * Parameterized over any RFC 8439 ChaCha20 64-byte block function
     `ChaChaBlockFn := Key → Counter32 → ChaChaNonce → ChaChaBlock` and raw Poly1305 MAC
     `Poly1305Fn := Key → List Byte → Poly1305Tag`.

2. **Exact framing, subkey derivation, and RFC 8439 Poly1305 padding (lines 71–81, 123–178):**
   * `splitNonce16` splits a 16-byte nonce or Poly1305 tag into `(ReadLE32(x[0..4]), x[4..16])`
     with inverse `joinNonce16` (`splitNonce16_bijective`).
   * `lo32` (`b[0..32]`) and `hi32` (`b[32..64]`) split each 64-byte ChaCha20 block into
     independent halves (`block64Equiv`).
   * `poly1305AeadInput ad pt` implements the exact RFC 8439 AEAD MAC layout
     `ad || pad16(ad) || pt || pad16(pt) || LE64(|ad|) || LE64(|pt|)`, proved 16-byte-aligned
     (`dvd_length_poly1305AeadInput`) and strictly injective on all inputs shorter than `2 ^ 64`
     bytes (`poly1305AeadInput_injective`), hence on all spec-admissible inputs
     (`poly1305AeadInput_injective_of_spec_bounds`).
   * `ccpSivCipher` instantiates `singleKeySIVCipher` with:
     - `subkeys = ChaCha20(key, ReadLE32(nonce[0..4]), nonce[4..16], allZeros)`
     - `poly1305Tag = Poly1305(subkeys[0..32], poly1305AeadInput ad pt)`
     - `tag = ChaCha20(subkeys[32..64], ReadLE32(poly1305Tag[0..4]),`
       `poly1305Tag[4..16], allZeros)[0..32]`
     - `encKey = ChaCha20(subkeys[32..64], ReadLE32(tag[0..4]), tag[4..16], allZeros)[32..64]`
     - `ciphertext = ChaCha20(encKey, 0, tag[16..28], pt)`
   * `appendTag` / `splitTag` formalize the concatenated `ciphertext || tag` wire layout (line 119).

3. **Correctness and key/context commitment (lines 42, 196, 226–228, 236):**
   * `correct_ccpSivCipher` and `decrypt_ccpSivCipher_eq_some_iff_encrypt` establish exact
     decryption correctness and decrypt-iff-encrypt equivalence for any `ChaChaBlockFn` and
     `Poly1305Fn`.
   * `ccpSivCipher_cmt2_extract`, `ccpSivCipher_cmt1_extract`, and
     `eval_cmt1Experiment_ccpSivCipher_le` prove that every `CMT-2` / `CMT-1` break against
     `ccpSivCipher` explicitly extracts a collision in either the subkey map
     `ccpSivSubkeyCommit` (`subkeys[32..64]`) or the tag map `ccpSivTagCommit` (`tag[0..32]`).
   * `ccpSivCipher_cmt4_extract` shows that any `CMT-4` break on admissible-length inputs yields a
     collision in `ccpSivSubkeyCommit`, `ccpSivTagCommit`, or keyed `poly1305` on distinct framed
     inputs; conversely, `exists_cmt4Break_of_weakPoly1305` exhibits an explicit
     `CMT-4` break when Poly1305 is constant on a weak key (line 236), formalizing why plain
     `ChaCha20-Poly1305-SIV` is not context-committing (lines 42, 226).
   * `hteCcpSivCipher_cmt4_extract` and `eval_cmt4Experiment_hteCcpSivCipher_le` prove that the
     Bellare–Hoang Hash-then-Encrypt wrapper `hteCcpSivCipher` (line 196) achieves `CMT-4` from
     collision resistance of `hCtx`, `ccpSivSubkeyCommit`, and `ccpSivTagCommit` without relying on
     Poly1305 collision resistance.

4. **Key-split SIV MRAE instantiation:**
   * `ccpSivSplitCipher` instantiates Layer-A `sivCipher` on fixed-length `FixedBytes aLen` /
     `FixedBytes mLen` inputs with `ccpSivS2VFixed` under key `k₁` and `ccpSivEncFixed` under an
     independent encryption subkey `k₂` (explicitly modeling the key-split SIV paradigm rather than
     claiming a single-key multi-nonce reduction where `tagKey` is shared across `lo32`/`hi32`
     ChaCha20 halves), yielding `mraeCPAAdvantage_ccpSivSplitCipher_le` and
     `mraeIntCtxtAdvantage_ccpSivSplitCipher_le` with exact 256-bit tag forgery floor
     `(2 ^ 256 : ℝ≥0)⁻¹`.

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
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.eval_cmt1Experiment_ccpSivCipher_le`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivCipher_cmt4_extract`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.exists_cmt4Break_of_weakPoly1305`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.hteCcpSivCipher_cmt4_extract`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.eval_cmt4Experiment_hteCcpSivCipher_le`:
  key commitment, weak-key non-`CMT-4` witness, and `HtE` context-commitment lifting.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.mraeCPAAdvantage_ccpSivSplitCipher_le`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.mraeIntCtxtAdvantage_ccpSivSplitCipher_le`:
  key-split SIV MRAE-CPA and MRAE INT-CTXT bounds with exact 256-bit forgery floor `(2 ^ 256)⁻¹`.

## References

* [S. Lucas, *ChaCha20-Poly1305-SIV*, C2SP v0.0.1][C2SPChaCha20Poly1305SIV], Sections "Conventions
  and Definitions" (lines 65–90), "The ChaCha20-Poly1305-SIV Algorithm" (lines 91–178), "Security
  Considerations" (lines 180–239), and "Test Vectors" (lines 298–401).
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV

open Cslib.Crypto Cslib.Crypto.Protocols.AEAD.SIV Cslib.Probability
open scoped NNReal ENNReal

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

/-- Bitwise XOR of two bytes (`Fin 256`). -/
@[expose] def byteXor (a b : Byte) : Byte :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

/-- `byteXor` cancels on the right (`(a ⊕ b) ⊕ b = a`). -/
@[simp, scoped grind =]
theorem byteXor_cancel_right (a b : Byte) : byteXor (byteXor a b) b = a := by
  apply Fin.ext
  change (a.val ^^^ b.val) ^^^ b.val = a.val
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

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
  msg.mapIdx fun i b => byteXor b (chacha20KeystreamByte block key initCtr nonce12 i)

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
  simp only [chacha20Encrypt, List.getElem_mapIdx, byteXor_cancel_right]

/-- Fixed-length ChaCha20 XOR stream encryption on `FixedBytes mLen`. -/
@[expose] def chacha20EncryptFixed (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) {mLen : ℕ}
    (msg : FixedBytes mLen) : FixedBytes mLen :=
  fun i => byteXor (msg i) (chacha20KeystreamByte block key initCtr nonce12 i.val)

/-- Fixed-length ChaCha20 stream encryption is an involution. -/
@[simp, scoped grind =]
theorem chacha20EncryptFixed_involutive (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) {mLen : ℕ} (msg : FixedBytes mLen) :
    chacha20EncryptFixed block key initCtr nonce12
      (chacha20EncryptFixed block key initCtr nonce12 msg) = msg := by
  funext i
  exact byteXor_cancel_right (msg i) _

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
expressed directly as a Layer-A `singleKeySIVCipher` returning `(tag, ciphertext)`. -/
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
commitment break explicitly yields a collision in either `ccpSivSubkeyCommit` or
`ccpSivTagCommit`. -/
theorem ccpSivCipher_cmt2_extract {b : CMTBreak Key Nonce (List Byte) (Tag × List Byte)}
    (h : IsCMT2Break (ccpSivCipher block poly) b) :
    IsCollision (ccpSivSubkeyCommit block)
        (b.left.key, b.left.nonce) (b.right.key, b.right.nonce) ∨
      IsCollision (ccpSivTagCommit block)
        (ccpSivTagKey block b.left.key b.left.nonce,
          ccpSivPoly1305Tag block poly b.left.key
            ⟨b.left.nonce, b.left.ad,
              ccpSivStreamEnc block b.left.key b.left.nonce b.ciphertext.1 b.ciphertext.2⟩)
        (ccpSivTagKey block b.right.key b.right.nonce,
          ccpSivPoly1305Tag block poly b.right.key
            ⟨b.right.nonce, b.right.ad,
              ccpSivStreamEnc block b.right.key b.right.nonce b.ciphertext.1 b.ciphertext.2⟩) :=
  singleKeySIVCipher_twoStage_cmt2_extract (ccpSivSubkeyCommit block)
    (ccpSivPoly1305Tag block poly) (ccpSivTagCommit block)
    (ccpSivStreamEnc block) (ccpSivStreamEnc block) h

/-- **Explicit `CMT-1` key-commitment collision extraction for `ChaCha20-Poly1305-SIV`**: every
key-commitment break explicitly yields a collision in either `ccpSivSubkeyCommit` or
`ccpSivTagCommit`. -/
theorem ccpSivCipher_cmt1_extract {b : CMTBreak Key Nonce (List Byte) (Tag × List Byte)}
    (h : IsCMT1Break (ccpSivCipher block poly) b) :
    IsCollision (ccpSivSubkeyCommit block)
        (b.left.key, b.left.nonce) (b.right.key, b.right.nonce) ∨
      IsCollision (ccpSivTagCommit block)
        (ccpSivTagKey block b.left.key b.left.nonce,
          ccpSivPoly1305Tag block poly b.left.key
            ⟨b.left.nonce, b.left.ad,
              ccpSivStreamEnc block b.left.key b.left.nonce b.ciphertext.1 b.ciphertext.2⟩)
        (ccpSivTagKey block b.right.key b.right.nonce,
          ccpSivPoly1305Tag block poly b.right.key
            ⟨b.right.nonce, b.right.ad,
              ccpSivStreamEnc block b.right.key b.right.nonce b.ciphertext.1 b.ciphertext.2⟩) :=
  ccpSivCipher_cmt2_extract block poly h.toCMT2Break

/-- **Probabilistic `CMT-1` security bound for `ChaCha20-Poly1305-SIV`**: any adversary's `CMT-1`
winning probability is at most the sum of its extracted collision probabilities in
`ccpSivSubkeyCommit` and `ccpSivTagCommit`. -/
theorem eval_cmt1Experiment_ccpSivCipher_le
    (A : ProbComp (CMTBreak Key Nonce (List Byte) (Tag × List Byte))) :
    ProbComp.eval (cmt1Experiment (ccpSivCipher block poly) A) true ≤
      ProbComp.eval
        ((fun b => decide (IsCollision (ccpSivSubkeyCommit block)
          (b.left.key, b.left.nonce) (b.right.key, b.right.nonce))) <$> A) true +
      ProbComp.eval
        ((fun b => decide (IsCollision (ccpSivTagCommit block)
          (ccpSivTagKey block b.left.key b.left.nonce,
            ccpSivPoly1305Tag block poly b.left.key
              ⟨b.left.nonce, b.left.ad,
                ccpSivStreamEnc block b.left.key b.left.nonce b.ciphertext.1 b.ciphertext.2⟩)
          (ccpSivTagKey block b.right.key b.right.nonce,
            ccpSivPoly1305Tag block poly b.right.key
              ⟨b.right.nonce, b.right.ad,
                ccpSivStreamEnc block b.right.key b.right.nonce
                  b.ciphertext.1 b.ciphertext.2⟩))) <$> A) true :=
  eval_cmt1Experiment_le_twoStage_collision (ccpSivSubkeyCommit block)
    (ccpSivPoly1305Tag block poly) (ccpSivTagCommit block)
    (ccpSivStreamEnc block) (ccpSivStreamEnc block) A

/-- **Complete `CMT-4` trichotomy for `ChaCha20-Poly1305-SIV`**: on admissible-length openings
(`< 2 ^ 64` bytes), every `CMT-4` break explicitly yields either a collision in
`ccpSivSubkeyCommit`, a collision in `ccpSivTagCommit`, or a keyed `poly1305` collision on two
strictly distinct RFC 8439 framed inputs (`poly1305AeadInput`). -/
theorem ccpSivCipher_cmt4_extract {b : CMTBreak Key Nonce (List Byte) (Tag × List Byte)}
    (had₁ : b.left.ad.length < 2 ^ 64) (had₂ : b.right.ad.length < 2 ^ 64)
    (hct : b.ciphertext.2.length < 2 ^ 64)
    (h : IsCMT4Break (ccpSivCipher block poly) b) :
    IsCollision (ccpSivSubkeyCommit block)
        (b.left.key, b.left.nonce) (b.right.key, b.right.nonce) ∨
      IsCollision (ccpSivTagCommit block)
        (ccpSivTagKey block b.left.key b.left.nonce,
          ccpSivPoly1305Tag block poly b.left.key
            ⟨b.left.nonce, b.left.ad,
              ccpSivStreamEnc block b.left.key b.left.nonce b.ciphertext.1 b.ciphertext.2⟩)
        (ccpSivTagKey block b.right.key b.right.nonce,
          ccpSivPoly1305Tag block poly b.right.key
            ⟨b.right.nonce, b.right.ad,
              ccpSivStreamEnc block b.right.key b.right.nonce b.ciphertext.1 b.ciphertext.2⟩) ∨
      IsCollision (poly (ccpSivPolyKey block b.left.key b.left.nonce))
        (poly1305AeadInput b.left.ad
          (ccpSivStreamEnc block b.left.key b.left.nonce b.ciphertext.1 b.ciphertext.2))
        (poly1305AeadInput b.right.ad
          (ccpSivStreamEnc block b.right.key b.right.nonce b.ciphertext.1 b.ciphertext.2)) := by
  by_cases hkn : (b.left.key, b.left.nonce) ≠ (b.right.key, b.right.nonce)
  · rw [isCMT4Break_iff_ne_claim] at h
    rcases ccpSivCipher_cmt2_extract block poly ⟨h.1, h.2.1, hkn⟩ with hsub | htag
    · exact Or.inl hsub
    · exact Or.inr (Or.inl htag)
  · push Not at hkn
    rcases Prod.mk.inj hkn with ⟨hk, hn⟩
    rcases h with ⟨m₁, m₂, hm₁, hm₂, hne⟩
    simp only [ccpSivCipher, decrypt_singleKeySIVCipher_eq_some_iff] at hm₁ hm₂
    rcases hm₁ with ⟨rfl, ht₁⟩
    rcases hm₂ with ⟨rfl, ht₂⟩
    by_cases hptag :
        ccpSivPoly1305Tag block poly b.left.key
            ⟨b.left.nonce, b.left.ad,
              ccpSivStreamEnc block b.left.key b.left.nonce b.ciphertext.1 b.ciphertext.2⟩ =
          ccpSivPoly1305Tag block poly b.right.key
            ⟨b.right.nonce, b.right.ad,
              ccpSivStreamEnc block b.right.key b.right.nonce b.ciphertext.1 b.ciphertext.2⟩
    · right
      right
      refine ⟨fun hframe => hne ?_, ?_⟩
      · have hlen₁ : (ccpSivStreamEnc block b.left.key b.left.nonce b.ciphertext.1
            b.ciphertext.2).length < 2 ^ 64 := by
          simpa [ccpSivStreamEnc] using hct
        have hlen₂ : (ccpSivStreamEnc block b.right.key b.right.nonce b.ciphertext.1
            b.ciphertext.2).length < 2 ^ 64 := by
          simpa [ccpSivStreamEnc] using hct
        obtain ⟨hadEq, hmEq⟩ := poly1305AeadInput_injective had₁ hlen₁ had₂ hlen₂ hframe
        exact Prod.ext (CMTClaim.ext hk hn hadEq) hmEq
      · simpa only [ccpSivPoly1305Tag, hk, hn] using hptag
    · right
      left
      refine ⟨fun heq => hptag (Prod.mk.inj heq).2, ht₁.trans ht₂.symm⟩

/-- **Non-`CMT-4` witness for weak Poly1305 keys** ([C2SPChaCha20Poly1305SIV] lines 42, 226, 236):
whenever `poly` is constant on the derived Poly1305 subkey `ccpSivPolyKey block k n` (e.g., an
RFC 8439 weak key with `r = 0`), `ccpSivCipher` admits an explicit `CMT-4` break with distinct
associated data `[] ≠ [0]` and identical `(key, nonce, plaintext)`, without any collision in
ChaCha20. -/
theorem exists_cmt4Break_of_weakPoly1305 (k : Key) (n : Nonce)
    (hweak : ∀ x y, poly (ccpSivPolyKey block k n) x = poly (ccpSivPolyKey block k n) y) :
    IsCMT4Break (ccpSivCipher block poly)
      ⟨⟨k, n, []⟩, ⟨k, n, [0]⟩, (ccpSivCipher block poly).encrypt k [] [] n⟩ := by
  have hct : (ccpSivCipher block poly).encrypt k [] [] n =
      (ccpSivCipher block poly).encrypt k [] [0] n := by
    simp only [ccpSivCipher, singleKeySIVCipher, ccpSivS2V, ccpSivPoly1305Tag,
      hweak (poly1305AeadInput [] []) (poly1305AeadInput [0] [])]
  exact isCMT4Break_of_encrypt (correct_ccpSivCipher block poly) hct
    fun h => by simp at h

/-- Empty-AD specialization of `ChaCha20-Poly1305-SIV`, for use inside Bellare–Hoang
Hash-then-Encrypt (`HtE`, [C2SPChaCha20Poly1305SIV] line 196). -/
@[expose] def ccpSivEmptyADCipher :
    NonceCipher Key (List Byte) Unit (Tag × List Byte) Nonce :=
  singleKeySIVCipher
    (fun k inp => ccpSivS2V block poly k ⟨inp.nonce, [], inp.msg⟩)
    (ccpSivStreamEnc block) (ccpSivStreamEnc block)

/-- Bellare–Hoang Hash-then-Encrypt (`HtE`) context-committing wrapper over `ChaCha20-Poly1305-SIV`
([C2SPChaCha20Poly1305SIV] line 196): hashes `(key, nonce, ad)` via `hCtx` to a fresh 32-byte key
and encrypts with empty AD. -/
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

/-- **Explicit `CMT-4` collision extraction for `hteCcpSivCipher`**: every `CMT-4` break yields a
collision in `hCtx`, `ccpSivSubkeyCommit`, or `ccpSivTagCommit` — with zero reliance on Poly1305
collision resistance ([C2SPChaCha20Poly1305SIV] line 196). -/
theorem hteCcpSivCipher_cmt4_extract {K D : Type} (hCtx : K → Nonce → D → Key)
    {b : CMTBreak K Nonce D (Tag × List Byte)}
    (h : IsCMT4Break (hteCcpSivCipher block poly hCtx) b) :
    IsCollision (fun c : CMTClaim K Nonce D => hCtx c.key c.nonce c.ad) b.left b.right ∨
      IsCollision (ccpSivSubkeyCommit block)
        (hCtx b.left.key b.left.nonce b.left.ad, b.left.nonce)
        (hCtx b.right.key b.right.nonce b.right.ad, b.right.nonce) ∨
      IsCollision (ccpSivTagCommit block)
        (ccpSivTagKey block (hCtx b.left.key b.left.nonce b.left.ad) b.left.nonce,
          ccpSivPoly1305Tag block poly (hCtx b.left.key b.left.nonce b.left.ad)
            ⟨b.left.nonce, [],
              ccpSivStreamEnc block (hCtx b.left.key b.left.nonce b.left.ad)
                b.left.nonce b.ciphertext.1 b.ciphertext.2⟩)
        (ccpSivTagKey block (hCtx b.right.key b.right.nonce b.right.ad) b.right.nonce,
          ccpSivPoly1305Tag block poly (hCtx b.right.key b.right.nonce b.right.ad)
            ⟨b.right.nonce, [],
              ccpSivStreamEnc block (hCtx b.right.key b.right.nonce b.right.ad)
                b.right.nonce b.ciphertext.1 b.ciphertext.2⟩) := by
  rcases hteCipher_cmt4_extract (ccpSivEmptyADCipher block poly) hCtx h with hctx | h1
  · exact Or.inl hctx
  · right
    exact singleKeySIVCipher_twoStage_cmt1_extract (ccpSivSubkeyCommit block)
      (fun k inp => ccpSivPoly1305Tag block poly k ⟨inp.nonce, [], inp.msg⟩)
      (ccpSivTagCommit block) (ccpSivStreamEnc block) (ccpSivStreamEnc block) h1

/-- **Probabilistic `CMT-4` security bound for `hteCcpSivCipher`**: bounds `CMT-4` advantage by the
sum of extracted collision probabilities in `hCtx`, `ccpSivSubkeyCommit`, and `ccpSivTagCommit`. -/
theorem eval_cmt4Experiment_hteCcpSivCipher_le {K D : Type} [DecidableEq K] [DecidableEq D]
    (hCtx : K → Nonce → D → Key)
    (A : ProbComp (CMTBreak K Nonce D (Tag × List Byte))) :
    ProbComp.eval (cmt4Experiment (hteCcpSivCipher block poly hCtx) A) true ≤
      ProbComp.eval
        ((fun b => decide (IsCollision (fun c : CMTClaim K Nonce D => hCtx c.key c.nonce c.ad)
          b.left b.right)) <$> A) true +
      ProbComp.eval
        ((fun b => decide (IsCollision (ccpSivSubkeyCommit block)
          (hCtx b.left.key b.left.nonce b.left.ad, b.left.nonce)
          (hCtx b.right.key b.right.nonce b.right.ad, b.right.nonce))) <$> A) true +
      ProbComp.eval
        ((fun b => decide (IsCollision (ccpSivTagCommit block)
          (ccpSivTagKey block (hCtx b.left.key b.left.nonce b.left.ad) b.left.nonce,
            ccpSivPoly1305Tag block poly (hCtx b.left.key b.left.nonce b.left.ad)
              ⟨b.left.nonce, [],
                ccpSivStreamEnc block (hCtx b.left.key b.left.nonce b.left.ad)
                  b.left.nonce b.ciphertext.1 b.ciphertext.2⟩)
          (ccpSivTagKey block (hCtx b.right.key b.right.nonce b.right.ad) b.right.nonce,
            ccpSivPoly1305Tag block poly (hCtx b.right.key b.right.nonce b.right.ad)
              ⟨b.right.nonce, [],
                ccpSivStreamEnc block (hCtx b.right.key b.right.nonce b.right.ad)
                  b.right.nonce b.ciphertext.1 b.ciphertext.2⟩))) <$> A) true := by
  have h1 := eval_cmt4Experiment_hteCipher_le (ccpSivEmptyADCipher block poly) hCtx A
  have h2 := eval_cmt1Experiment_le_twoStage_collision (ccpSivSubkeyCommit block)
    (fun k inp => ccpSivPoly1305Tag block poly k ⟨inp.nonce, [], inp.msg⟩)
    (ccpSivTagCommit block) (ccpSivStreamEnc block) (ccpSivStreamEnc block)
    (hteToCMT1Break hCtx <$> A)
  simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, hteToCMT1Break] at h1 h2 ⊢
  calc ProbComp.eval (cmt4Experiment (hteCcpSivCipher block poly hCtx) A) true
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

/-- Fixed-length ChaCha20 encryption under an independent encryption subkey `k₂ : Key` and 32-byte
synthetic IV `tag`. -/
@[expose] def ccpSivEncFixed {mLen : ℕ} (k₂ : Key) (tag : Tag)
    (msg : FixedBytes mLen) : FixedBytes mLen :=
  chacha20EncryptFixed block (ccpSivEncKeyFromSubkey block k₂ tag)
    ⟨0, by decide⟩ (tagEncNonce tag) msg

/-- **Key-split SIV model of `ChaCha20-Poly1305-SIV`** on fixed-length `(aLen, mLen)` inputs:
uses `ccpSivS2VFixed` under key `k₁` and `ccpSivEncFixed` under an independent subkey `k₂`.

This is the key-split SIV instantiation matching Layer-A `sivCipher` (not a single-key multi-nonce
reduction for `ccpSivCipher`, which shares per-nonce `tagKey` across the `lo32`/`hi32` halves of
ChaCha20 blocks). -/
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

/-- **Concrete MRAE INT-CTXT security of the key-split `ChaCha20-Poly1305-SIV` model**: directly
instantiates Layer-A `mraeIntCtxtAdvantage_sivCipher_le` with exact 256-bit forgery floor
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

/-! ### Section 7: Official C2SP Test-Vector & Framing Witnesses ([C2SPChaCha20Poly1305SIV]) -/

private def bytesOfList (n : ℕ) (xs : List Byte) : FixedBytes n :=
  fun i => xs.getD i.val 0

private def tvKey : Key := bytesOfList 32 [
  0x1a, 0x1e, 0xa9, 0x53, 0x7e, 0xf6, 0xe0, 0x58, 0x7a, 0xc4, 0xd3, 0x6d,
  0x4c, 0x73, 0xe0, 0x7b, 0x15, 0x26, 0xe1, 0x8b, 0xf5, 0xbb, 0x00, 0x8f,
  0x63, 0xe4, 0xa4, 0x9b, 0x21, 0x78, 0xa8, 0xd2
]

private def tvNonce : Nonce := bytesOfList 16 [
  0x53, 0x0e, 0xe5, 0xe3, 0xda, 0xe7, 0x69, 0x30, 0x17, 0xd2, 0x8e, 0x5d,
  0x7c, 0x69, 0x36, 0xce
]

private def tvSubkeys : ChaChaBlock := bytesOfList 64 [
  0x84, 0xbd, 0x14, 0xd2, 0x86, 0x53, 0xad, 0x72, 0x7a, 0xf6, 0xa4, 0xb4,
  0x40, 0x2a, 0x11, 0x98, 0x83, 0x21, 0xcb, 0xf5, 0xee, 0xa4, 0x90, 0x3d,
  0x0c, 0x3b, 0xf4, 0xb1, 0x8b, 0xdb, 0x47, 0x68, 0x6a, 0x35, 0xc1, 0x6d,
  0x6a, 0x24, 0x15, 0xa4, 0x77, 0x17, 0x82, 0x51, 0x5e, 0x2f, 0x71, 0x8a,
  0x72, 0xd6, 0x69, 0x53, 0x9f, 0xf2, 0x73, 0x88, 0x8b, 0x0c, 0x5f, 0x0d,
  0x53, 0x57, 0x39, 0x16
]

private def tv1PolyTag : Poly1305Tag := bytesOfList 16 [
  0x68, 0x0e, 0x65, 0xf8, 0x53, 0x4d, 0xe9, 0x40, 0x22, 0x6f, 0xc2, 0xb7,
  0x5b, 0x50, 0x5d, 0x72
]

private def tv1Tag : Tag := bytesOfList 32 [
  0x85, 0xeb, 0xd6, 0xb3, 0xa2, 0xdb, 0xad, 0x07, 0xd4, 0x81, 0x12, 0x83,
  0xaa, 0xf9, 0x77, 0x7a, 0xcf, 0xf5, 0x8b, 0xda, 0xb4, 0x09, 0x39, 0xa1,
  0x32, 0x37, 0xbe, 0x73, 0xd3, 0xdd, 0xd7, 0x3a
]

private def tv1EncKey : Key := bytesOfList 32 [
  0xb2, 0xa3, 0xee, 0x34, 0xd4, 0x22, 0x63, 0xdc, 0xb3, 0x88, 0xfe, 0x1c,
  0x6a, 0xf5, 0x16, 0x8c, 0x68, 0x27, 0x37, 0xfc, 0x3a, 0xb8, 0x0f, 0x12,
  0x49, 0x33, 0xb7, 0x64, 0x0f, 0x0b, 0xda, 0x81
]

private def tv5Ad : List Byte := [
  0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7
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

private def tv6PolyTag : Poly1305Tag := bytesOfList 16 [
  0xa3, 0x44, 0xde, 0xe4, 0x65, 0x7a, 0x92, 0x33, 0x4f, 0x01, 0x9c, 0x1c,
  0xde, 0xe2, 0xb0, 0x74
]

private def tv6Tag : Tag := bytesOfList 32 [
  0x92, 0x83, 0x51, 0x5c, 0x1a, 0x67, 0xbf, 0x92, 0x34, 0x49, 0x40, 0x25,
  0x35, 0x66, 0x84, 0xab, 0xae, 0x83, 0x25, 0xad, 0x5a, 0x2f, 0x7c, 0xe2,
  0x75, 0xac, 0x7f, 0xa4, 0x9d, 0x88, 0xd7, 0x35
]

private def tv6EncKey : Key := bytesOfList 32 [
  0x9f, 0xb1, 0x2b, 0x2b, 0xd0, 0xb0, 0xdb, 0x72, 0xb4, 0x34, 0x7d, 0x1b,
  0x09, 0xdb, 0x3f, 0xd2, 0xb1, 0xe2, 0x79, 0x1a, 0x5c, 0xb8, 0x8e, 0x0a,
  0x7c, 0x4e, 0x38, 0xcc, 0x7d, 0x21, 0x66, 0xc6
]

private def tv6Ks0 : ChaChaBlock := bytesOfList 64 [
  0xbe, 0x85, 0xbb, 0x80, 0xd3, 0x62, 0x0f, 0x57, 0x26, 0x25, 0x19, 0xfd,
  0xa1, 0x3a, 0x74, 0xcb, 0xa9, 0x07, 0x39, 0xb9, 0x46, 0xc4, 0x00, 0x51,
  0x7a, 0xab, 0x58, 0xdd, 0xa8, 0xab, 0xc4, 0xb1, 0x00, 0xb3, 0x0b, 0x7f,
  0x51, 0xcc, 0x4c, 0x0e, 0xe5, 0xe8, 0x2a, 0x30, 0x38, 0x44, 0x79, 0x1b,
  0x26, 0x5f, 0xc5, 0xd0, 0x93, 0xad, 0x96, 0x5c, 0x02, 0x3c, 0xf8, 0xa9,
  0x1e, 0x13, 0x0b, 0x1c
]

private def tvSubkeysLo : Key := lo32 tvSubkeys
private def tvSubkeysHi : Key := hi32 tvSubkeys
private def tvNonceSplit : Counter32 × ChaChaNonce := splitNonce16 tvNonce
private def tv1PolySplit : Counter32 × ChaChaNonce := splitNonce16 tv1PolyTag
private def tv1TagKeySplit : Counter32 × ChaChaNonce := splitNonce16 (tagEncKeyInput tv1Tag)
private def tv6PolySplit : Counter32 × ChaChaNonce := splitNonce16 tv6PolyTag
private def tv6TagKeySplit : Counter32 × ChaChaNonce := splitNonce16 (tagEncKeyInput tv6Tag)
private def tv6EncNonce : ChaChaNonce := tagEncNonce tv6Tag
private def tv1Framed : List Byte := poly1305AeadInput [] []
private def tv6Framed : List Byte := poly1305AeadInput tv6Ad tv6Pt

/-- Exact finite lookup-table stub for the RFC 8439 ChaCha20 block calls occurring in Official
Test Vectors 1 and 6 of [C2SPChaCha20Poly1305SIV]. -/
private def tvChaChaStub : ChaChaBlockFn := fun k ctr n12 =>
  if ctr = tvNonceSplit.1 ∧ k 0 = tvKey 0 ∧ n12 = tvNonceSplit.2 ∧ k = tvKey then tvSubkeys
  else if ctr = tv1PolySplit.1 ∧ k 0 = tvSubkeysHi 0 ∧ n12 = tv1PolySplit.2 ∧
      k = tvSubkeysHi then
    joinBlock64 tv1Tag (fun _ => 0)
  else if ctr = tv1TagKeySplit.1 ∧ k 0 = tvSubkeysHi 0 ∧ n12 = tv1TagKeySplit.2 ∧
      k = tvSubkeysHi then
    joinBlock64 (fun _ => 0) tv1EncKey
  else if ctr = tv6PolySplit.1 ∧ k 0 = tvSubkeysHi 0 ∧ n12 = tv6PolySplit.2 ∧
      k = tvSubkeysHi then
    joinBlock64 tv6Tag (fun _ => 0)
  else if ctr = tv6TagKeySplit.1 ∧ k 0 = tvSubkeysHi 0 ∧ n12 = tv6TagKeySplit.2 ∧
      k = tvSubkeysHi then
    joinBlock64 (fun _ => 0) tv6EncKey
  else if ctr = ⟨0, by decide⟩ ∧ k 0 = tv6EncKey 0 ∧ n12 = tv6EncNonce ∧ k = tv6EncKey then
    tv6Ks0
  else
    fun _ => 0

/-- Exact finite lookup-table stub for the RFC 8439 Poly1305 calls occurring in Official Test
Vectors 1 and 6 of [C2SPChaCha20Poly1305SIV]. -/
private def tvPolyStub : Poly1305Fn := fun k msg =>
  if k 0 = tvSubkeysLo 0 ∧ k = tvSubkeysLo ∧ msg = tv1Framed then tv1PolyTag
  else if k 0 = tvSubkeysLo 0 ∧ k = tvSubkeysLo ∧ msg = tv6Framed then tv6PolyTag
  else fun _ => 0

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
(`12`-byte AD, `114`-byte plaintext; [C2SPChaCha20Poly1305SIV] lines 369–385). -/
private example :
    (poly1305AeadInput tv5Ad (List.replicate 114 0x41)).length = 160 ∧
    (poly1305AeadInput tv5Ad (List.replicate 114 0x41)).drop 144 =
      [0x0c, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
       0x72, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := by
  constructor
  · simp [poly1305AeadInput, pad16, pad16Len, tv5Ad]
  · have hlen :
        (tv5Ad ++ pad16 tv5Ad ++ List.replicate 114 (0x41 : Byte) ++
          pad16 (List.replicate 114 (0x41 : Byte))).length = 144 := by
      simp [pad16, pad16Len, tv5Ad]
    rw [poly1305AeadInput, List.append_assoc, ← hlen, List.drop_left]
    have h1 : tv5Ad.length = 12 := rfl
    have h2 : (List.replicate 114 (0x41 : Byte)).length = 114 := List.length_replicate
    rw [h1, h2]
    decide

/-- Official C2SP Test Vector 1 end-to-end encryption and decryption check
([C2SPChaCha20Poly1305SIV] lines 307–321). -/
private example :
    let E := ccpSivCipher tvChaChaStub tvPolyStub
    E.encrypt tvKey [] [] tvNonce = (tv1Tag, []) ∧
    E.decrypt tvKey (tv1Tag, []) [] tvNonce = some [] := by
  decide

/-- Official C2SP Test Vector 6 end-to-end encryption, decryption, and wire-format
`appendTag` / `splitTag` check ([C2SPChaCha20Poly1305SIV] lines 387–401). -/
private example :
    let E := ccpSivCipher tvChaChaStub tvPolyStub
    E.encrypt tvKey tv6Pt tv6Ad tvNonce = (tv6Tag, tv6Ct) ∧
    E.decrypt tvKey (tv6Tag, tv6Ct) tv6Ad tvNonce = some tv6Pt ∧
    splitTag (appendTag (tv6Tag, tv6Ct)) = some (tv6Tag, tv6Ct) := by
  decide

/-- Official C2SP tampered-parameter rejection check on Test Vector 6: flipping any of key, nonce,
AD, ciphertext, or tag individually causes decryption to return `none` ([C2SPChaCha20Poly1305SIV]
lines 302–305). -/
private example :
    let E := ccpSivCipher tvChaChaStub tvPolyStub
    let badKey : Key := fun i => if i.val = 0 then byteXor (tvKey i) 1 else tvKey i
    let badNonce : Nonce := fun i => if i.val = 0 then byteXor (tvNonce i) 1 else tvNonce i
    let badTag : Tag := fun i => if i.val = 0 then byteXor (tv6Tag i) 1 else tv6Tag i
    let badCt : List Byte := match tv6Ct with | b :: rest => byteXor b 1 :: rest | [] => []
    E.decrypt badKey (tv6Tag, tv6Ct) tv6Ad tvNonce = none ∧
    E.decrypt tvKey (tv6Tag, tv6Ct) tv6Ad badNonce = none ∧
    E.decrypt tvKey (tv6Tag, tv6Ct) [] tvNonce = none ∧
    E.decrypt tvKey (tv6Tag, badCt) tv6Ad tvNonce = none ∧
    E.decrypt tvKey (badTag, tv6Ct) tv6Ad tvNonce = none := by
  decide

/-- Non-vacuity check on the 256-bit tag forgery floor of
`mraeIntCtxtAdvantage_ccpSivSplitCipher_le`: `(2 ^ 256 : ℝ≥0)⁻¹ < 1`. -/
private example : ((2 ^ 256 : ℝ≥0)⁻¹ : ℝ≥0) < 1 := by
  norm_num

end Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV
