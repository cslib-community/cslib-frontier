/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.MRAE
public import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher
public import CslibFrontier.Crypto.Primitives.PRP.Finite
public import CslibFrontier.Crypto.Protocols.AEAD.Committing.Polyval
public import CslibFrontier.Init
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform

/-!
# RFC 8452 AES-GCM-SIV Specification and Per-Nonce Key-Derivation MRAE Reduction

This module formalizes the RFC 8452 `AEAD_AES_128_GCM_SIV` and `AEAD_AES_256_GCM_SIV` misuse-
resistant authenticated encryption algorithms on top of `Polyval.lean` and `AES.Cipher`, together
with their structural correctness, domain-separation theorems, `POLYVAL` tag-input collision bound,
and per-nonce key-derivation `MRAE` security reduction (`NonceBased.MRAE`). Fixed-parameter strict
oracle-PPT efficiency witnesses for every reduction live in `AESGCMSIVEfficiency.lean`.

## Specification (RFC 8452 Sections 3–4)

1. **Per-nonce key derivation (`gcmSivDeriveBlock`, `gcmSivDeriveKeys128`,
   `gcmSivDeriveKeys256`):** Encrypts `le32(i) ‖ nonce` (`i ∈ {0..3}` for AES-128, `i ∈ {0..5}` for
   AES-256) and concatenates the first 8 bytes of each output block to obtain `(authKey, encKey)`.
2. **SIV tag computation (`gcmSivTagInput`, `gcmSivTag`):** Computes
   `S = POLYVAL(authKey, gcmSivHashBlocks aad pt)`, XORs the first 12 bytes with `nonce`, clears
   bit 7 of byte 15 (`&&& 0x7f`), and encrypts with `E encKey`.
3. **SIV counter mode (`gcmSivCtrBlock`, `gcmSivCtrEncrypt`):** Sets bit 7 of byte 15 of `tag`
   (`||| 0x80`), increments bytes 0..3 as a 32-bit little-endian counter modulo `2^32`, and XORs
   each 16-byte keystream block with the plaintext/ciphertext.
4. **Canonical `NonceCipher` instantiations:** `gcmSivSingleKeyCipher`, `gcmSivCipher128`,
   `gcmSivCipher256`, `aes128GcmSivCipher`, and `aes256GcmSivCipher` (wired directly to
   `Cslib.Crypto.AES.aes128Encrypt` and `Cslib.Crypto.AES.aes256Encrypt`), proved `Correct` and
   `Tidy`.

## Security Reductions and Defensive Boundary Witnesses

1. **Domain separation & missing-MSB counterexample:** `gcmSivTagInput_ne_gcmSivCtrBlock` proves
   that tag inputs and CTR counter blocks never collide (bit 7 of byte 15 is `0` vs `1`), while
   `exists_gcmSivTagCtrCollision_without_msbMask` witnesses a direct collision when bit-127 masking
   is omitted.
2. **Tag-input AXU collision bound (`prob_gcmSivTagInput_collision_le`):** Transporting
   `prob_polyval_xor_eq_le` across the two preimages of bit-127 clearing (`Δ = 0` and
   `Δ = msbMask`) yields the exact RFC 8452 `2 * ℓ / 2 ^ 128` (`= ℓ / 2 ^ 127`) collision bound
   for `gcmSivTagInput` under a uniform `authKey`.
3. **Per-nonce KDF PRP-to-PRF reductions (`prfAdvantage_gcmSivDeriveKeys128_le`,
   `prfAdvantage_gcmSivDeriveKeys256_le`):** Because the 4 (resp. 6) counter blocks per nonce are
   pairwise disjoint (`gcmSivDeriveBlock_injective`) and half-block truncation is a surjective
   additive homomorphism, under a uniform random function the derived `(authKey, encKey)` table is
   *exactly* uniform (`uniformOfFintype_map_addHom`), yielding tight PRP-to-PRF bounds with exact
   switching terms `(4 * Q).choose 2 / 2 ^ 128` and `(6 * Q).choose 2 / 2 ^ 128`.
4. **Per-nonce key-derivation `NonceBased.MRAE` reduction
   (`mraeAdvantage_gcmSivCipher128_le_indepKey`, `mraeAdvantage_gcmSivCipher256_le_indepKey`):**
   Reduces concrete `NonceCipher.mraeRealExperiment` vs `mraeIdealExperiment` advantage of
   `gcmSivCipher128`/`256` to master-key PRP security plus the idealized independent-per-nonce-key
   SIV MRAE game (which `AESGCMSIVHybrid.lean` reduces to a sum of single-nonce SIV MRAE instances).

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivDeriveBlock`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivHalfBlock`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivDeriveKeys128`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivDeriveKeys256`: RFC 8452 Section 4 key derivation.
* `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivTagInput`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivTag`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivCtrBlock`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivCtrEncrypt`,
  `Cslib.Crypto.Protocols.AEAD.Committing.GCMSIVCiphertext`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivSingleKeyCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivCipher128`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivCipher256`,
  `Cslib.Crypto.Protocols.AEAD.Committing.aes128GcmSivCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.aes256GcmSivCipher`: canonical RFC 8452 AES-GCM-SIV
  ciphers.
* `Cslib.Crypto.Protocols.AEAD.Committing.mraeAdvantage`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf128ToBlockCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf256ToBlockCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeKdfReduction`: concrete MRAE advantage and explicit
  per-nonce KDF reductions.

## Main results

* `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivDeriveBlock_injective`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivTagInput_ne_gcmSivCtrBlock`,
  `Cslib.Crypto.Protocols.AEAD.Committing.exists_gcmSivTagCtrCollision_without_msbMask`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivCtrEncrypt_involutive`,
  `Cslib.Crypto.Protocols.AEAD.Committing.correct_aes128GcmSivCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.tidy_aes128GcmSivCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.correct_aes256GcmSivCipher`,
  `Cslib.Crypto.Protocols.AEAD.Committing.tidy_aes256GcmSivCipher`: specification correctness,
  tidiness, and domain-separation theorems.
* `Cslib.Crypto.Protocols.AEAD.Committing.prob_gcmSivTagInput_collision_le`: exact
  `2 * ℓ / 2 ^ 128` (`= ℓ / 2 ^ 127`) `POLYVAL` tag-input collision bound.
* `Cslib.Crypto.Protocols.AEAD.Committing.prfAdvantage_gcmSivDeriveKeys128_le`,
  `Cslib.Crypto.Protocols.AEAD.Committing.prfAdvantage_gcmSivDeriveKeys256_le`: tight PRP-to-PRF
  bounds for RFC 8452 per-nonce key derivation.
* `Cslib.Crypto.Protocols.AEAD.Committing.mraeAdvantage_gcmSivCipher128_le_indepKey`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeAdvantage_gcmSivCipher256_le_indepKey`: per-nonce
  key-derivation MRAE security reductions.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 4.4.3 (PRP/PRF switching, Theorem 4.4).
* [National Institute of Standards and Technology, *Advanced Encryption Standard (AES)*, FIPS PUB
  197, updated May 2023][NIST2023FIPS197], Section 5.1 (AES-128 and AES-256).
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.Committing

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability
open scoped ENNReal NNReal BigOperators

/-! ### 1. Exact RFC 8452 AES-GCM-SIV specification -/

section Spec

/-- RFC 8452 Section 4 key-derivation counter block `le32(counter) ‖ nonce` (`counter < 6`). -/
@[expose]
def gcmSivDeriveBlock (nonce : FixedBytes 12) (counter : Fin 6) : FixedBytes 16 :=
  fun j =>
    if h : j.val < 4 then
      natToFixedBytesLE 4 counter.val ⟨j.val, h⟩
    else
      nonce ⟨j.val - 4, by omega⟩

/-- All RFC 8452 Section 4 key-derivation blocks are pairwise distinct across `(nonce, counter)`. -/
theorem gcmSivDeriveBlock_injective :
    Function.Injective (fun p : FixedBytes 12 × Fin 6 => gcmSivDeriveBlock p.1 p.2) := by
  rintro ⟨n₁, i₁⟩ ⟨n₂, i₂⟩ h
  have hi : natToFixedBytesLE 4 i₁.val = natToFixedBytesLE 4 i₂.val := by
    funext j
    have hj := j.isLt
    have h0 := congrFun h ⟨j.val, by omega⟩
    simpa [gcmSivDeriveBlock, hj] using h0
  have hival : i₁.val = i₂.val :=
    natToFixedBytesLE_injOn 4 (lt_trans i₁.isLt (by decide)) (lt_trans i₂.isLt (by decide)) hi
  have hn : n₁ = n₂ := by
    funext j
    have hj := j.isLt
    have h1 := congrFun h ⟨4 + j.val, by omega⟩
    have hge : ¬ 4 + j.val < 4 := by omega
    simpa [gcmSivDeriveBlock, hge] using h1
  exact Prod.ext hn (Fin.ext hival)

/-- First 8 bytes of a 16-byte AES output block (RFC 8452 Section 4 key-derivation truncation). -/
@[expose]
def gcmSivHalfBlock (blk : FixedBytes 16) : FixedBytes 8 :=
  fun i => blk ⟨i.val, by omega⟩

/-- Concatenate two 8-byte halves into a 16-byte key. -/
@[expose]
def joinBytes8 (lo hi : FixedBytes 8) : FixedBytes 16 :=
  fun i => if h : i.val < 8 then lo ⟨i.val, h⟩ else hi ⟨i.val - 8, by omega⟩

/-- Concatenate four 8-byte chunks into a 32-byte key. -/
@[expose]
def joinBytes8Four (b0 b1 b2 b3 : FixedBytes 8) : FixedBytes 32 :=
  fun i =>
    if h0 : i.val < 8 then b0 ⟨i.val, h0⟩
    else if h1 : i.val < 16 then b1 ⟨i.val - 8, by omega⟩
    else if h2 : i.val < 24 then b2 ⟨i.val - 16, by omega⟩
    else b3 ⟨i.val - 24, by omega⟩

/-- RFC 8452 Section 4 per-nonce key derivation for `AEAD_AES_128_GCM_SIV`: derives a 16-byte
`POLYVAL` authentication key and a 16-byte AES-128 encryption key from 4 block-cipher calls. -/
@[expose]
def gcmSivDeriveKeys128 (E : FixedBytes 16 → FixedBytes 16 → FixedBytes 16)
    (k : FixedBytes 16) (nonce : FixedBytes 12) : FixedBytes 16 × FixedBytes 16 :=
  let h0 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 0))
  let h1 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 1))
  let h2 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 2))
  let h3 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 3))
  (joinBytes8 h0 h1, joinBytes8 h2 h3)

/-- RFC 8452 Section 4 per-nonce key derivation for `AEAD_AES_256_GCM_SIV`: derives a 16-byte
`POLYVAL` authentication key and a 32-byte AES-256 encryption key from 6 block-cipher calls. -/
@[expose]
def gcmSivDeriveKeys256 (E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16)
    (k : FixedBytes 32) (nonce : FixedBytes 12) : FixedBytes 16 × FixedBytes 32 :=
  let h0 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 0))
  let h1 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 1))
  let h2 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 2))
  let h3 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 3))
  let h4 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 4))
  let h5 := gcmSivHalfBlock (E k (gcmSivDeriveBlock nonce 5))
  (joinBytes8 h0 h1, joinBytes8Four h2 h3 h4 h5)

/-- RFC 8452 Section 4 pre-encryption tag input block: compute
`S = polyval authKey (gcmSivHashBlocks aad pt)`, XOR bytes `0..11` with `nonce`, and clear bit 7
of byte `15` (`&&& 0x7f`). -/
@[expose]
def gcmSivTagInput (authKey : FixedBytes 16) (nonce : FixedBytes 12)
    (aad pt : List Byte) : FixedBytes 16 :=
  let s := polyval authKey (gcmSivHashBlocks aad pt)
  fun i =>
    if h : i.val < 12 then
      xorByte (s i) (nonce ⟨i.val, h⟩)
    else if i.val = 15 then
      ⟨(s i).val &&& 0x7f, Nat.and_lt_two_pow _ (by decide)⟩
    else
      s i

/-- RFC 8452 Section 4 synthetic IV / authentication tag: `E encKey (gcmSivTagInput ...)`. -/
@[expose]
def gcmSivTag {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16)
    (authKey : FixedBytes 16) (encKey : KEnc) (nonce : FixedBytes 12)
    (aad pt : List Byte) : FixedBytes 16 :=
  E encKey (gcmSivTagInput authKey nonce aad pt)

/-- RFC 8452 Section 4 CTR-mode counter block at index `blockIdx`: bytes `0..3` hold the 32-bit
little-endian counter `(le32(tag[0..3]) + blockIdx) mod 2^32`, bytes `4..14` copy `tag`, and byte
`15` forces bit 7 to `1` (`||| 0x80`). -/
@[expose]
def gcmSivCtrBlock (tag : FixedBytes 16) (blockIdx : ℕ) : FixedBytes 16 :=
  let c0 := fixedBytesToNatLE (fun i : Fin 4 => tag ⟨i.val, by omega⟩)
  let ctr := natToFixedBytesLE 4 (c0 + blockIdx)
  fun i =>
    if h : i.val < 4 then
      ctr ⟨i.val, h⟩
    else if i.val = 15 then
      ⟨(tag i).val ||| 0x80, Nat.or_lt_two_pow (tag i).isLt (by decide)⟩
    else
      tag i

/-- **RFC 8452 MSB domain separation**: every tag-generation input block has bit 7 of byte `15`
cleared (`false`), whereas every CTR-mode counter block has bit 7 of byte `15` set (`true`), so
tag inputs and counter blocks are unconditionally disjoint. -/
theorem gcmSivTagInput_ne_gcmSivCtrBlock (authKey : FixedBytes 16) (nonce : FixedBytes 12)
    (aad pt : List Byte) (tag : FixedBytes 16) (blockIdx : ℕ) :
    gcmSivTagInput authKey nonce aad pt ≠ gcmSivCtrBlock tag blockIdx := by
  intro h
  have h15 := congrArg (fun b : FixedBytes 16 => (b ⟨15, by decide⟩).val.testBit 7) h
  have hL : (gcmSivTagInput authKey nonce aad pt ⟨15, by decide⟩).val.testBit 7 = false := by
    change ((polyval authKey (gcmSivHashBlocks aad pt) ⟨15, by decide⟩).val &&& 0x7f).testBit 7 =
      false
    rw [Nat.testBit_and, show (0x7f : ℕ).testBit 7 = false by decide, Bool.and_false]
  have hR : (gcmSivCtrBlock tag blockIdx ⟨15, by decide⟩).val.testBit 7 = true := by
    change ((tag ⟨15, by decide⟩).val ||| 0x80).testBit 7 = true
    rw [Nat.testBit_or, show (0x80 : ℕ).testBit 7 = true by decide, Bool.or_true]
  rw [hL, hR] at h15
  cases h15

/-- **Missing-check counterexample (omitting RFC 8452's bit-127 MSB mask)**: if the MSB bit-7 mask
(`0x7f` / `0x80`) is omitted from `gcmSivTagInput` and `gcmSivCtrBlock`, then for every input
`(authKey, nonce, aad, pt)`, setting `tag := tagInputRaw authKey nonce aad pt` makes block `0` of
CTR mode collide identically with the tag-generation block. -/
theorem exists_gcmSivTagCtrCollision_without_msbMask (authKey : FixedBytes 16)
    (nonce : FixedBytes 12) (aad pt : List Byte) :
    let tagInputRaw : FixedBytes 16 :=
      let s := polyval authKey (gcmSivHashBlocks aad pt)
      fun i => if h : i.val < 12 then xorByte (s i) (nonce ⟨i.val, h⟩) else s i
    let ctrBlockRaw : FixedBytes 16 → ℕ → FixedBytes 16 :=
      fun tag blockIdx =>
        let c0 := fixedBytesToNatLE (fun i : Fin 4 => tag ⟨i.val, by omega⟩)
        let ctr := natToFixedBytesLE 4 (c0 + blockIdx)
        fun i => if h : i.val < 4 then ctr ⟨i.val, h⟩ else tag i
    tagInputRaw = ctrBlockRaw tagInputRaw 0 := by
  intro tagInputRaw ctrBlockRaw
  funext i
  dsimp only [ctrBlockRaw]
  split_ifs with hi
  · rw [Nat.add_zero]
    have hrt := congrFun (natToFixedBytesLE_fixedBytesToNatLE
      (fun j : Fin 4 => tagInputRaw ⟨j.val, by omega⟩)) ⟨i.val, hi⟩
    exact hrt.symm
  · rfl

/-- Chunk-wise 16-byte AES-GCM-SIV CTR encryption helper by structural recursion on `fuel`
(so the Lean kernel reduces `aes128GcmSivCipher` directly under `decide +kernel`), starting at
counter `blockIdx`. -/
@[expose]
def gcmSivCtrEncryptAux {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16)
    (encKey : KEnc) (tag : FixedBytes 16) : ℕ → ℕ → List Byte → List Byte
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, blockIdx, x :: xs =>
    let chunk := (x :: xs).take 16
    let rest := (x :: xs).drop 16
    let ks := (E encKey (gcmSivCtrBlock tag blockIdx)).toList
    xorBytes chunk ks ++ gcmSivCtrEncryptAux E encKey tag fuel (blockIdx + 1) rest

/-- RFC 8452 Section 4 CTR-mode encryption/decryption starting at counter block `0`. -/
@[expose]
def gcmSivCtrEncrypt {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16)
    (encKey : KEnc) (tag : FixedBytes 16) (input : List Byte) : List Byte :=
  gcmSivCtrEncryptAux E encKey tag input.length 0 input

private theorem length_gcmSivCtrEncryptAux {KEnc : Type}
    (E : KEnc → FixedBytes 16 → FixedBytes 16) (encKey : KEnc) (tag : FixedBytes 16) :
    ∀ (fuel blockIdx : ℕ) (input : List Byte), input.length ≤ fuel →
      (gcmSivCtrEncryptAux E encKey tag fuel blockIdx input).length = input.length
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, _, [], _ => rfl
  | fuel + 1, blockIdx, x :: xs, h => by
    simp only [gcmSivCtrEncryptAux, List.length_append, xorBytes_length,
      FixedBytes.length_toList, List.length_take, List.length_cons]
    have hrest : ((x :: xs).drop 16).length ≤ fuel := by
      simp only [List.length_drop, List.length_cons] at h ⊢; omega
    rw [length_gcmSivCtrEncryptAux E encKey tag fuel (blockIdx + 1) ((x :: xs).drop 16) hrest]
    have hle : min 16 (xs.length + 1) ≤ 16 := Nat.min_le_left _ _
    rw [Nat.min_eq_left hle, List.length_drop, List.length_cons]
    omega

/-- `gcmSivCtrEncrypt` preserves byte length. -/
@[simp, scoped grind =]
theorem length_gcmSivCtrEncrypt {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16)
    (encKey : KEnc) (tag : FixedBytes 16) (input : List Byte) :
    (gcmSivCtrEncrypt E encKey tag input).length = input.length :=
  length_gcmSivCtrEncryptAux E encKey tag input.length 0 input le_rfl

private theorem gcmSivCtrEncryptAux_involutive {KEnc : Type}
    (E : KEnc → FixedBytes 16 → FixedBytes 16) (encKey : KEnc) (tag : FixedBytes 16) :
    ∀ (fuel blockIdx : ℕ) (input : List Byte), input.length ≤ fuel →
      gcmSivCtrEncryptAux E encKey tag fuel blockIdx
        (gcmSivCtrEncryptAux E encKey tag fuel blockIdx input) = input
  | 0, _, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, _, [], _ => rfl
  | fuel + 1, blockIdx, x :: xs, h => by
    simp only [gcmSivCtrEncryptAux]
    set chunk := (x :: xs).take 16
    set rest := (x :: xs).drop 16
    set ks := (E encKey (gcmSivCtrBlock tag blockIdx)).toList
    set encChunk := xorBytes chunk ks
    set encRest := gcmSivCtrEncryptAux E encKey tag fuel (blockIdx + 1) rest
    have hrestFuel : rest.length ≤ fuel := by
      simp only [rest, List.length_drop, List.length_cons] at h ⊢; omega
    have hlenChunk : encChunk.length = min 16 (xs.length + 1) := by
      simp only [encChunk, chunk, ks, xorBytes_length, List.length_take, List.length_cons,
        FixedBytes.length_toList]
      exact Nat.min_eq_left (Nat.min_le_left _ _)
    have hne : encChunk ++ encRest ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_append, hlenChunk, List.length_nil] at this
      omega
    cases heq : encChunk ++ encRest with
    | nil => exact absurd heq hne
    | cons y ys =>
      simp only [gcmSivCtrEncryptAux]
      have htake : (y :: ys).take 16 = encChunk := by
        rw [← heq]
        by_cases h16 : 16 ≤ xs.length + 1
        · have hl : encChunk.length = 16 := by rw [hlenChunk]; omega
          rw [List.take_append_of_le_length hl.ge, List.take_of_length_le hl.le]
        · have hrest : rest = [] := List.drop_eq_nil_of_le (by simp; omega)
          have her : encRest = [] := by
            cases fuel <;> simp [encRest, hrest, gcmSivCtrEncryptAux]
          rw [her, List.append_nil, List.take_of_length_le (by rw [hlenChunk]; omega)]
      have hdrop : (y :: ys).drop 16 = encRest := by
        rw [← heq]
        by_cases h16 : 16 ≤ xs.length + 1
        · have hl : encChunk.length = 16 := by rw [hlenChunk]; omega
          rw [List.drop_append_of_le_length hl.ge, List.drop_eq_nil_of_le hl.le, List.nil_append]
        · have hrest : rest = [] := List.drop_eq_nil_of_le (by simp; omega)
          have her : encRest = [] := by
            cases fuel <;> simp [encRest, hrest, gcmSivCtrEncryptAux]
          rw [her, List.append_nil, List.drop_eq_nil_of_le (by rw [hlenChunk]; omega)]
      rw [htake, hdrop,
        gcmSivCtrEncryptAux_involutive E encKey tag fuel (blockIdx + 1) rest hrestFuel]
      have hcancel : xorBytes encChunk ks = chunk := by
        simp only [encChunk]
        exact xorBytes_cancel_right (by
          simp only [chunk, ks, List.length_take, List.length_cons, FixedBytes.length_toList]
          exact Nat.min_le_left _ _)
      rw [hcancel]
      exact List.take_append_drop 16 (x :: xs)

/-- RFC 8452 SIV counter mode is an involution on every byte string. -/
@[simp, scoped grind =]
theorem gcmSivCtrEncrypt_involutive {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16)
    (encKey : KEnc) (tag : FixedBytes 16) (input : List Byte) :
    gcmSivCtrEncrypt E encKey tag (gcmSivCtrEncrypt E encKey tag input) = input := by
  unfold gcmSivCtrEncrypt
  rw [length_gcmSivCtrEncryptAux E encKey tag input.length 0 input le_rfl]
  exact gcmSivCtrEncryptAux_involutive E encKey tag input.length 0 input le_rfl

/-- Sealed RFC 8452 AES-GCM-SIV ciphertext consisting of the CTR-encrypted body and 16-byte SIV
authentication tag (`toBytes = ciphertext ++ tag.toList` matches the RFC 8452 wire format). -/
@[ext]
structure GCMSIVCiphertext where
  /-- CTR-encrypted payload bytes (same byte length as the plaintext). -/
  ciphertext : List Byte
  /-- 16-byte synthetic IV / authentication tag. -/
  tag : FixedBytes 16
deriving DecidableEq

/-- RFC 8452 wire serialization `ciphertext ‖ tag`. -/
@[expose]
def GCMSIVCiphertext.toBytes (ct : GCMSIVCiphertext) : List Byte :=
  ct.ciphertext ++ ct.tag.toList

/-- Single-nonce-key RFC 8452 SIV cipher given pre-derived `(authKey, encKey)` and block cipher
`E`. -/
@[expose]
def gcmSivSingleKeyCipher {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16) :
    NonceCipher (FixedBytes 16 × KEnc) (List Byte) (List Byte) GCMSIVCiphertext (FixedBytes 12)
    where
  encrypt k pt aad nonce :=
    let tag := gcmSivTag E k.1 k.2 nonce aad pt
    let ct := gcmSivCtrEncrypt E k.2 tag pt
    ⟨ct, tag⟩
  decrypt k sealed aad nonce :=
    let pt := gcmSivCtrEncrypt E k.2 sealed.tag sealed.ciphertext
    if gcmSivTag E k.1 k.2 nonce aad pt = sealed.tag then
      some pt
    else
      none

/-- `gcmSivSingleKeyCipher E` satisfies perfect decryption correctness. -/
theorem correct_gcmSivSingleKeyCipher {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16) :
    (gcmSivSingleKeyCipher E).Correct := by
  intro ⟨authKey, encKey⟩ pt aad nonce
  simp [gcmSivSingleKeyCipher]

/-- `gcmSivSingleKeyCipher E` is tidy. -/
theorem tidy_gcmSivSingleKeyCipher {KEnc : Type} (E : KEnc → FixedBytes 16 → FixedBytes 16) :
    (gcmSivSingleKeyCipher E).Tidy := by
  intro ⟨authKey, encKey⟩ ⟨ct, tag⟩ aad nonce pt h
  simp only [gcmSivSingleKeyCipher] at h ⊢
  split_ifs at h with htag
  · have hpt : gcmSivCtrEncrypt E encKey tag ct = pt := Option.some.inj h
    have hct : gcmSivCtrEncrypt E encKey tag pt = ct := by
      rw [← hpt, gcmSivCtrEncrypt_involutive]
    rw [hpt] at htag
    exact GCMSIVCiphertext.ext (by dsimp only; rw [htag, hct]) htag

/-- Generic per-nonce key-derivation wrapper: derives `kdf k nonce` and delegates to `inner`. -/
@[expose]
def derivedKeyCipher {K K' M D C N : Type} (kdf : K → N → K') (inner : NonceCipher K' M D C N) :
    NonceCipher K M D C N where
  encrypt k m d n := inner.encrypt (kdf k n) m d n
  decrypt k c d n := inner.decrypt (kdf k n) c d n

/-- `derivedKeyCipher` preserves correctness unconditionally. -/
theorem correct_derivedKeyCipher {K K' M D C N : Type} {kdf : K → N → K'}
    {inner : NonceCipher K' M D C N} (h : inner.Correct) : (derivedKeyCipher kdf inner).Correct :=
  fun k m d n => h (kdf k n) m d n

/-- `derivedKeyCipher` preserves tidiness unconditionally. -/
theorem tidy_derivedKeyCipher {K K' M D C N : Type} {kdf : K → N → K'}
    {inner : NonceCipher K' M D C N} (h : inner.Tidy) : (derivedKeyCipher kdf inner).Tidy :=
  fun k c d n m hd => h (kdf k n) c d n m hd

/-- RFC 8452 `AEAD_AES_128_GCM_SIV` parameterized by a 128-bit block cipher `E`. -/
@[expose]
def gcmSivCipher128 (E : FixedBytes 16 → FixedBytes 16 → FixedBytes 16) :
    NonceCipher (FixedBytes 16) (List Byte) (List Byte) GCMSIVCiphertext (FixedBytes 12) :=
  derivedKeyCipher (gcmSivDeriveKeys128 E) (gcmSivSingleKeyCipher E)

/-- RFC 8452 `AEAD_AES_256_GCM_SIV` parameterized by a 256-bit-key block cipher `E`. -/
@[expose]
def gcmSivCipher256 (E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16) :
    NonceCipher (FixedBytes 32) (List Byte) (List Byte) GCMSIVCiphertext (FixedBytes 12) :=
  derivedKeyCipher (gcmSivDeriveKeys256 E) (gcmSivSingleKeyCipher E)

/-- Concrete RFC 8452 `AEAD_AES_128_GCM_SIV` instantiated with FIPS 197 `AES.aes128Encrypt`. -/
@[expose]
def aes128GcmSivCipher :
    NonceCipher (FixedBytes 16) (List Byte) (List Byte) GCMSIVCiphertext (FixedBytes 12) :=
  gcmSivCipher128 AES.aes128Encrypt

/-- Concrete RFC 8452 `AEAD_AES_256_GCM_SIV` instantiated with FIPS 197 `AES.aes256Encrypt`. -/
@[expose]
def aes256GcmSivCipher :
    NonceCipher (FixedBytes 32) (List Byte) (List Byte) GCMSIVCiphertext (FixedBytes 12) :=
  gcmSivCipher256 AES.aes256Encrypt

/-- `aes128GcmSivCipher` satisfies perfect decryption correctness. -/
theorem correct_aes128GcmSivCipher : aes128GcmSivCipher.Correct :=
  correct_derivedKeyCipher (correct_gcmSivSingleKeyCipher AES.aes128Encrypt)

/-- `aes128GcmSivCipher` is tidy. -/
theorem tidy_aes128GcmSivCipher : aes128GcmSivCipher.Tidy :=
  tidy_derivedKeyCipher (tidy_gcmSivSingleKeyCipher AES.aes128Encrypt)

/-- `aes256GcmSivCipher` satisfies perfect decryption correctness. -/
theorem correct_aes256GcmSivCipher : aes256GcmSivCipher.Correct :=
  correct_derivedKeyCipher (correct_gcmSivSingleKeyCipher AES.aes256Encrypt)

/-- `aes256GcmSivCipher` is tidy. -/
theorem tidy_aes256GcmSivCipher : aes256GcmSivCipher.Tidy :=
  tidy_derivedKeyCipher (tidy_gcmSivSingleKeyCipher AES.aes256Encrypt)

end Spec

/-! ### 2. RFC 8452 `gcmSivTagInput` `2 * ℓ / 2 ^ 128` (`= ℓ / 2 ^ 127`) AXU collision bound -/

section TagInputCollision

/-- 16-byte mask with `0x80` in byte 15 and `0` elsewhere (bit 127). -/
private def msbMask16 : FixedBytes 16 :=
  fun i => if i.val = 15 then ⟨0x80, by decide⟩ else 0

private theorem byte_xor_eq_zero_or_80_of_and_7f_eq {a b : Byte}
    (h : (a.val &&& 0x7f) = (b.val &&& 0x7f)) :
    xorByte a b = 0 ∨ xorByte a b = ⟨0x80, by decide⟩ := by
  have hbit : ∀ k < 7, (xorByte a b).val.testBit k = false := by
    intro k hk
    have h7f : (0x7f : ℕ).testBit k = true := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have heq := congrArg (fun x => x.testBit k) h
    simp only [Nat.testBit_and, h7f, Bool.and_true] at heq
    simp [xorByte, Nat.testBit_xor, heq]
  cases h7 : (xorByte a b).val.testBit 7
  · left
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 7
    · simp [hbit k hk]
    · by_cases hk7 : k = 7
      · subst hk7; simp [h7]
      · have hlt : (xorByte a b).val < 2 ^ k :=
          lt_of_lt_of_le (xorByte a b).isLt (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow hlt]
  · right
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 7
    · have h80 : (0x80 : ℕ).testBit k = false := by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp [hbit k hk, h80]
    · by_cases hk7 : k = 7
      · subst hk7; simp [h7, show (0x80 : ℕ).testBit 7 = true by decide]
      · have hlt1 : (xorByte a b).val < 2 ^ k :=
          lt_of_lt_of_le (xorByte a b).isLt (Nat.pow_le_pow_right (by decide) (by omega))
        have hlt2 : (0x80 : ℕ) < 2 ^ k :=
          lt_of_lt_of_le (by decide : 0x80 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private theorem xor_polyval_eq_zero_or_msbMask_of_tagInput_eq (H : FixedBytes 16)
    (nonce : FixedBytes 12) (aad₁ pt₁ aad₂ pt₂ : List Byte)
    (h : gcmSivTagInput H nonce aad₁ pt₁ = gcmSivTagInput H nonce aad₂ pt₂) :
    xorFixedBytes (polyval H (gcmSivHashBlocks aad₁ pt₁))
        (polyval H (gcmSivHashBlocks aad₂ pt₂)) = (fun _ => 0) ∨
      xorFixedBytes (polyval H (gcmSivHashBlocks aad₁ pt₁))
        (polyval H (gcmSivHashBlocks aad₂ pt₂)) = msbMask16 := by
  set s₁ := polyval H (gcmSivHashBlocks aad₁ pt₁)
  set s₂ := polyval H (gcmSivHashBlocks aad₂ pt₂)
  have hlt15 : ∀ i : Fin 16, i.val ≠ 15 → xorByte (s₁ i) (s₂ i) = 0 := by
    intro i hi15
    have hi := congrFun h i
    by_cases hi12 : i.val < 12
    · simp only [gcmSivTagInput, hi12, ↓reduceDIte] at hi
      have heq : s₁ i = s₂ i := by
        have := congrArg (fun b => xorByte b (nonce ⟨i.val, hi12⟩)) hi
        simpa [xorByte_cancel_right, s₁, s₂] using this
      rw [heq, xorByte_self]
    · simp only [gcmSivTagInput, hi12, hi15, ↓reduceDIte, ↓reduceIte] at hi
      change s₁ i = s₂ i at hi
      rw [hi, xorByte_self]
  have h15eq := congrFun h ⟨15, by decide⟩
  simp only [gcmSivTagInput, show ¬ (15 : ℕ) < 12 by decide, ↓reduceDIte, ↓reduceIte] at h15eq
  have h15val := congrArg Fin.val h15eq
  rcases byte_xor_eq_zero_or_80_of_and_7f_eq h15val with h0 | h80
  · left
    funext i
    simp only [xorFixedBytes]
    by_cases hi15 : i.val = 15
    · have hi : i = ⟨15, by decide⟩ := Fin.ext hi15
      subst hi; exact h0
    · exact hlt15 i hi15
  · right
    funext i
    simp only [xorFixedBytes, msbMask16]
    by_cases hi15 : i.val = 15
    · have hi : i = ⟨15, by decide⟩ := Fin.ext hi15
      subst hi; simpa using h80
    · simpa [hi15] using hlt15 i hi15

/-- **Exact RFC 8452 `gcmSivTagInput` collision bound**: under a uniform 16-byte `POLYVAL` key
`H`, any two distinct `(aad₁, pt₁) ≠ (aad₂, pt₂)` shorter than `2 ^ 61` bytes with at most `ℓ`
framed blocks collide in `gcmSivTagInput H nonce` with probability at most `2 * ℓ / 2 ^ 128`
(accounting for the two preimages `{0, 0x80 << 120}` of bit-127 clearing). -/
theorem prob_gcmSivTagInput_collision_le {ℓ : ℕ} (nonce : FixedBytes 12)
    {aad₁ pt₁ aad₂ pt₂ : List Byte} (hne : (aad₁, pt₁) ≠ (aad₂, pt₂))
    (ha₁ : aad₁.length < 2 ^ 61) (hp₁ : pt₁.length < 2 ^ 61)
    (ha₂ : aad₂.length < 2 ^ 61) (hp₂ : pt₂.length < 2 ^ 61)
    (hlen₁ : (gcmSivHashBlocks aad₁ pt₁).length ≤ ℓ)
    (hlen₂ : (gcmSivHashBlocks aad₂ pt₂).length ≤ ℓ) :
    (PMF.uniformOfFintype (FixedBytes 16)).toOuterMeasure
        {H | gcmSivTagInput H nonce aad₁ pt₁ = gcmSivTagInput H nonce aad₂ pt₂} ≤
      2 * ((ℓ : ℝ≥0∞) / 2 ^ 128) := by
  let S0 : Set (FixedBytes 16) :=
    {H | xorFixedBytes (polyval H (gcmSivHashBlocks aad₁ pt₁))
      (polyval H (gcmSivHashBlocks aad₂ pt₂)) = fun _ => 0}
  let S1 : Set (FixedBytes 16) :=
    {H | xorFixedBytes (polyval H (gcmSivHashBlocks aad₁ pt₁))
      (polyval H (gcmSivHashBlocks aad₂ pt₂)) = msbMask16}
  have hsub : {H | gcmSivTagInput H nonce aad₁ pt₁ = gcmSivTagInput H nonce aad₂ pt₂} ⊆ S0 ∪ S1 :=
    fun H hH => xor_polyval_eq_zero_or_msbMask_of_tagInput_eq H nonce aad₁ pt₁ aad₂ pt₂ hH
  have hle : (PMF.uniformOfFintype (FixedBytes 16)).toOuterMeasure
      {H | gcmSivTagInput H nonce aad₁ pt₁ = gcmSivTagInput H nonce aad₂ pt₂} ≤
      (PMF.uniformOfFintype (FixedBytes 16)).toOuterMeasure S0 +
        (PMF.uniformOfFintype (FixedBytes 16)).toOuterMeasure S1 :=
    (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le S0 S1)
  have hb0 := prob_polyval_xor_eq_le hne ha₁ hp₁ ha₂ hp₂ hlen₁ hlen₂ (fun _ => 0)
  have hb1 := prob_polyval_xor_eq_le hne ha₁ hp₁ ha₂ hp₂ hlen₁ hlen₂ msbMask16
  exact hle.trans (by rw [two_mul]; exact add_le_add hb0 hb1)

end TagInputCollision

/-! ### 3. Tight per-nonce KDF PRP-to-PRF reductions -/

section KdfPRPToPRF

/-- Explicit stateless PRF-to-PRP reduction for RFC 8452 `gcmSivDeriveKeys128`: simulates each
nonce query `n` with 4 block-cipher queries `gcmSivDeriveBlock n 0..3`. -/
@[expose]
def gcmSivKdf128ToBlockCipher
    (D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 16)) :
    PRF.Adversary (FixedBytes 16) (FixedBytes 16) :=
  ProbOracleComp.simulate (fun nonce => do
    let y0 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 0)
    let y1 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 1)
    let y2 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 2)
    let y3 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 3)
    return (joinBytes8 (gcmSivHalfBlock y0) (gcmSivHalfBlock y1),
      joinBytes8 (gcmSivHalfBlock y2) (gcmSivHalfBlock y3))) D

/-- Explicit stateless PRF-to-PRP reduction for RFC 8452 `gcmSivDeriveKeys256`: simulates each
nonce query `n` with 6 block-cipher queries `gcmSivDeriveBlock n 0..5`. -/
@[expose]
def gcmSivKdf256ToBlockCipher
    (D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 32)) :
    PRF.Adversary (FixedBytes 16) (FixedBytes 16) :=
  ProbOracleComp.simulate (fun nonce => do
    let y0 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 0)
    let y1 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 1)
    let y2 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 2)
    let y3 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 3)
    let y4 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 4)
    let y5 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
      (gcmSivDeriveBlock nonce 5)
    return (joinBytes8 (gcmSivHalfBlock y0) (gcmSivHalfBlock y1),
      joinBytes8Four (gcmSivHalfBlock y2) (gcmSivHalfBlock y3)
        (gcmSivHalfBlock y4) (gcmSivHalfBlock y5))) D

private theorem isCostBounded_scale {ι : Type} {spec : OracleSpec ι} {α : Type}
    {cost : ι → ℕ} {p : OracleComp spec α} {n : ℕ} (k : ℕ)
    (h : OracleComp.IsCostBounded cost p n) :
    OracleComp.IsCostBounded (fun q => k * cost q) p (k * n) := by
  induction h with
  | pure a m => exact .pure a (k * m)
  | liftBind q cont m _ ih =>
    rw [Nat.mul_add]
    exact .liftBind q cont (k * m) ih

private theorem isQueryBounded_simulate_mul {Query Query' α : Type}
    {spec : Query → Type} {spec' : Query' → Type}
    {handler : (q : Query) → ProbOracleComp spec' (spec q)} {k Q : ℕ}
    (hhandler : ∀ q, (handler q).IsQueryBounded k)
    {D : ProbOracleComp spec α} (hQ : D.IsQueryBounded Q) :
    (ProbOracleComp.simulate handler D).IsQueryBounded (k * Q) := by
  have hscale : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => k)) D (k * Q) := by
    refine (isCostBounded_scale k hQ).of_le fun q => ?_
    cases q <;> simp
  exact ProbOracleComp.isCostBounded_simulate (cost := fun _ => k) hhandler hscale

/-- Query budget: `Q` KDF queries become at most `4 * Q` block-cipher queries for AES-128-GCM-SIV.
-/
theorem isQueryBounded_gcmSivKdf128ToBlockCipher
    {D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 16)} {Q : ℕ}
    (hQ : D.IsQueryBounded Q) :
    (gcmSivKdf128ToBlockCipher D).IsQueryBounded (4 * Q) := by
  have hstep : ∀ nonce : FixedBytes 12,
      (do
        let y0 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 0)
        let y1 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 1)
        let y2 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 2)
        let y3 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 3)
        return (joinBytes8 (gcmSivHalfBlock y0) (gcmSivHalfBlock y1),
          joinBytes8 (gcmSivHalfBlock y2) (gcmSivHalfBlock y3))).IsQueryBounded 4 := by
    intro nonce
    refine ProbOracleComp.isCostBounded_query_bind (n := 3) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 2) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
    exact OracleComp.IsCostBounded.pure _ 0
  exact isQueryBounded_simulate_mul hstep hQ

/-- Query budget: `Q` KDF queries become at most `6 * Q` block-cipher queries for AES-256-GCM-SIV.
-/
theorem isQueryBounded_gcmSivKdf256ToBlockCipher
    {D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 32)} {Q : ℕ}
    (hQ : D.IsQueryBounded Q) :
    (gcmSivKdf256ToBlockCipher D).IsQueryBounded (6 * Q) := by
  have hstep : ∀ nonce : FixedBytes 12,
      (do
        let y0 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 0)
        let y1 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 1)
        let y2 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 2)
        let y3 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 3)
        let y4 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 4)
        let y5 ← ProbOracleComp.query (spec := fun _ : FixedBytes 16 => FixedBytes 16)
          (gcmSivDeriveBlock nonce 5)
        return (joinBytes8 (gcmSivHalfBlock y0) (gcmSivHalfBlock y1),
          joinBytes8Four (gcmSivHalfBlock y2) (gcmSivHalfBlock y3)
            (gcmSivHalfBlock y4) (gcmSivHalfBlock y5))).IsQueryBounded 6 := by
    intro nonce
    refine ProbOracleComp.isCostBounded_query_bind (n := 5) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 4) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 3) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 2) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ => ?_
    refine ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ => ?_
    exact OracleComp.IsCostBounded.pure _ 0
  exact isQueryBounded_simulate_mul hstep hQ

private def gcmSivKdf128TableHom :
    (FixedBytes 16 → FixedBytes 16) →+ (FixedBytes 12 → FixedBytes 16 × FixedBytes 16) where
  toFun f nonce :=
    (joinBytes8 (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 0)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 1))),
      joinBytes8 (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 2)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 3))))
  map_zero' := by
    funext nonce
    apply Prod.ext <;> funext i <;> simp [joinBytes8, gcmSivHalfBlock]
  map_add' f g := by
    funext nonce
    apply Prod.ext <;> funext i <;> by_cases hi : i.val < 8 <;>
      simp [joinBytes8, gcmSivHalfBlock, hi]

private def padHalfTo16 (h : FixedBytes 8) : FixedBytes 16 :=
  fun i => if hi : i.val < 8 then h ⟨i.val, hi⟩ else 0

private theorem gcmSivHalfBlock_padHalfTo16 (h : FixedBytes 8) :
    gcmSivHalfBlock (padHalfTo16 h) = h := by
  funext i
  simp [gcmSivHalfBlock, padHalfTo16, i.isLt]

private theorem gcmSivKdf128TableHom_surjective :
    Function.Surjective gcmSivKdf128TableHom := by
  classical
  intro g
  let target : FixedBytes 12 × Fin 6 → FixedBytes 16 := fun (n, i) =>
    match i.val with
    | 0 => padHalfTo16 (fun j => (g n).1 ⟨j.val, by omega⟩)
    | 1 => padHalfTo16 (fun j => (g n).1 ⟨8 + j.val, by omega⟩)
    | 2 => padHalfTo16 (fun j => (g n).2 ⟨j.val, by omega⟩)
    | 3 => padHalfTo16 (fun j => (g n).2 ⟨8 + j.val, by omega⟩)
    | _ => 0
  refine ⟨Function.extend (fun p : FixedBytes 12 × Fin 6 => gcmSivDeriveBlock p.1 p.2)
      target 0, ?_⟩
  funext n
  have h0 : Function.extend (fun p : FixedBytes 12 × Fin 6 => gcmSivDeriveBlock p.1 p.2)
      target 0 (gcmSivDeriveBlock n 0) = target (n, 0) :=
    gcmSivDeriveBlock_injective.extend_apply target 0 (n, 0)
  have h1 : Function.extend (fun p : FixedBytes 12 × Fin 6 => gcmSivDeriveBlock p.1 p.2)
      target 0 (gcmSivDeriveBlock n 1) = target (n, 1) :=
    gcmSivDeriveBlock_injective.extend_apply target 0 (n, 1)
  have h2 : Function.extend (fun p : FixedBytes 12 × Fin 6 => gcmSivDeriveBlock p.1 p.2)
      target 0 (gcmSivDeriveBlock n 2) = target (n, 2) :=
    gcmSivDeriveBlock_injective.extend_apply target 0 (n, 2)
  have h3 : Function.extend (fun p : FixedBytes 12 × Fin 6 => gcmSivDeriveBlock p.1 p.2)
      target 0 (gcmSivDeriveBlock n 3) = target (n, 3) :=
    gcmSivDeriveBlock_injective.extend_apply target 0 (n, 3)
  simp only [gcmSivKdf128TableHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h0, h1, h2, h3]
  change (joinBytes8 (gcmSivHalfBlock (padHalfTo16 (fun j => (g n).1 ⟨j.val, by omega⟩)))
        (gcmSivHalfBlock (padHalfTo16 (fun j => (g n).1 ⟨8 + j.val, by omega⟩))),
      joinBytes8 (gcmSivHalfBlock (padHalfTo16 (fun j => (g n).2 ⟨j.val, by omega⟩)))
        (gcmSivHalfBlock (padHalfTo16 (fun j => (g n).2 ⟨8 + j.val, by omega⟩)))) = g n
  simp only [gcmSivHalfBlock_padHalfTo16]
  apply Prod.ext <;> funext i <;> by_cases hi : i.val < 8
  · simp [joinBytes8, hi]
  · simp only [joinBytes8, hi, ↓reduceDIte]
    exact congrArg (g n).1 (Fin.ext (by dsimp; omega))
  · simp [joinBytes8, hi]
  · simp only [joinBytes8, hi, ↓reduceDIte]
    exact congrArg (g n).2 (Fin.ext (by dsimp; omega))

private def gcmSivKdf256TableHom :
    (FixedBytes 16 → FixedBytes 16) →+ (FixedBytes 12 → FixedBytes 16 × FixedBytes 32) where
  toFun f nonce :=
    (joinBytes8 (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 0)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 1))),
      joinBytes8Four (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 2)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 3)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 4)))
        (gcmSivHalfBlock (f (gcmSivDeriveBlock nonce 5))))
  map_zero' := by
    funext nonce
    apply Prod.ext <;> funext i
    · simp [joinBytes8, gcmSivHalfBlock]
    · simp [joinBytes8Four, gcmSivHalfBlock]
  map_add' f g := by
    funext nonce
    apply Prod.ext <;> funext i
    · by_cases hi : i.val < 8 <;> simp [joinBytes8, gcmSivHalfBlock, hi]
    · by_cases h0 : i.val < 8
      · simp [joinBytes8Four, gcmSivHalfBlock, h0]
      · by_cases h1 : i.val < 16
        · simp [joinBytes8Four, gcmSivHalfBlock, h0, h1]
        · by_cases h2 : i.val < 24 <;> simp [joinBytes8Four, gcmSivHalfBlock, h0, h1, h2]

private theorem gcmSivKdf256TableHom_surjective :
    Function.Surjective gcmSivKdf256TableHom := by
  classical
  intro g
  let target : FixedBytes 12 × Fin 6 → FixedBytes 16 := fun (n, i) =>
    match i.val with
    | 0 => padHalfTo16 (fun j => (g n).1 ⟨j.val, by omega⟩)
    | 1 => padHalfTo16 (fun j => (g n).1 ⟨8 + j.val, by omega⟩)
    | 2 => padHalfTo16 (fun j => (g n).2 ⟨j.val, by omega⟩)
    | 3 => padHalfTo16 (fun j => (g n).2 ⟨8 + j.val, by omega⟩)
    | 4 => padHalfTo16 (fun j => (g n).2 ⟨16 + j.val, by omega⟩)
    | 5 => padHalfTo16 (fun j => (g n).2 ⟨24 + j.val, by omega⟩)
    | _ => 0
  refine ⟨Function.extend (fun p : FixedBytes 12 × Fin 6 => gcmSivDeriveBlock p.1 p.2)
      target 0, ?_⟩
  funext n
  have hAt : ∀ i : Fin 6,
      Function.extend (fun p : FixedBytes 12 × Fin 6 => gcmSivDeriveBlock p.1 p.2)
        target 0 (gcmSivDeriveBlock n i) = target (n, i) :=
    fun i => gcmSivDeriveBlock_injective.extend_apply target 0 (n, i)
  simp only [gcmSivKdf256TableHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hAt]
  change (joinBytes8 (gcmSivHalfBlock (padHalfTo16 (fun j => (g n).1 ⟨j.val, by omega⟩)))
        (gcmSivHalfBlock (padHalfTo16 (fun j => (g n).1 ⟨8 + j.val, by omega⟩))),
      joinBytes8Four (gcmSivHalfBlock (padHalfTo16 (fun j => (g n).2 ⟨j.val, by omega⟩)))
        (gcmSivHalfBlock (padHalfTo16 (fun j => (g n).2 ⟨8 + j.val, by omega⟩)))
        (gcmSivHalfBlock (padHalfTo16 (fun j => (g n).2 ⟨16 + j.val, by omega⟩)))
        (gcmSivHalfBlock (padHalfTo16 (fun j => (g n).2 ⟨24 + j.val, by omega⟩)))) = g n
  simp only [gcmSivHalfBlock_padHalfTo16]
  apply Prod.ext <;> funext i
  · by_cases hi : i.val < 8
    · simp [joinBytes8, hi]
    · simp only [joinBytes8, hi, ↓reduceDIte]
      exact congrArg (g n).1 (Fin.ext (by dsimp; omega))
  · by_cases h0 : i.val < 8
    · simp [joinBytes8Four, h0]
    · by_cases h1 : i.val < 16
      · simp only [joinBytes8Four, h0, h1, ↓reduceDIte]
        exact congrArg (g n).2 (Fin.ext (by dsimp; omega))
      · by_cases h2 : i.val < 24
        · simp only [joinBytes8Four, h0, h1, h2, ↓reduceDIte]
          exact congrArg (g n).2 (Fin.ext (by dsimp; omega))
        · simp only [joinBytes8Four, h0, h1, h2, ↓reduceDIte]
          exact congrArg (g n).2 (Fin.ext (by dsimp; omega))

/-- Exact real-world simulation for `gcmSivKdf128ToBlockCipher`. -/
theorem eval_prfRealExperiment_gcmSivKdf128ToBlockCipher
    (E : FixedBytes 16 → FixedBytes 16 → FixedBytes 16)
    (D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 16)) :
    ProbComp.eval (PRF.realExperiment E (gcmSivKdf128ToBlockCipher D)) =
      ProbComp.eval (PRF.realExperiment (gcmSivDeriveKeys128 E) D) := by
  simp only [PRF.realExperiment, gcmSivKdf128ToBlockCipher, ProbOracleComp.run_simulate,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind]
  rfl

/-- Exact ideal-world equality for `gcmSivKdf128ToBlockCipher`: under a uniform random function
`f : FixedBytes 16 → FixedBytes 16`, the derived `(authKey, encKey)` table is *exactly* uniform. -/
theorem eval_prfIdealExperiment_gcmSivKdf128ToBlockCipher
    (D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 16)) :
    ProbComp.eval (PRF.idealExperiment (gcmSivKdf128ToBlockCipher D)) =
      ProbComp.eval (PRF.idealExperiment D) := by
  have hunif := PMF.uniformOfFintype_map_addHom gcmSivKdf128TableHom
    gcmSivKdf128TableHom_surjective
  simp only [PRF.idealExperiment, gcmSivKdf128ToBlockCipher, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_simulate, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind]
  rw [← hunif, PMF.bind_map]
  rfl

/-- Exact real-world simulation for `gcmSivKdf256ToBlockCipher`. -/
theorem eval_prfRealExperiment_gcmSivKdf256ToBlockCipher
    (E : FixedBytes 32 → FixedBytes 16 → FixedBytes 16)
    (D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 32)) :
    ProbComp.eval (PRF.realExperiment E (gcmSivKdf256ToBlockCipher D)) =
      ProbComp.eval (PRF.realExperiment (gcmSivDeriveKeys256 E) D) := by
  simp only [PRF.realExperiment, gcmSivKdf256ToBlockCipher, ProbOracleComp.run_simulate,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind]
  rfl

/-- Exact ideal-world equality for `gcmSivKdf256ToBlockCipher`. -/
theorem eval_prfIdealExperiment_gcmSivKdf256ToBlockCipher
    (D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 32)) :
    ProbComp.eval (PRF.idealExperiment (gcmSivKdf256ToBlockCipher D)) =
      ProbComp.eval (PRF.idealExperiment D) := by
  have hunif := PMF.uniformOfFintype_map_addHom gcmSivKdf256TableHom
    gcmSivKdf256TableHom_surjective
  simp only [PRF.idealExperiment, gcmSivKdf256ToBlockCipher, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_simulate, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind]
  rw [← hunif, PMF.bind_map]
  rfl

private theorem card_fixedBytes16 : Fintype.card (FixedBytes 16) = 2 ^ 128 := by
  rw [Fintype.card_congr fixedBytes16EquivFin, Fintype.card_fin]

/-- **Tight PRP-to-PRF bound for RFC 8452 `AEAD_AES_128_GCM_SIV` per-nonce key derivation**:
for any `Q`-query PRF adversary `D` against `gcmSivDeriveKeys128 (fun k => ⇑(P k))`, its PRF
advantage is at most `PRP.advantage P (gcmSivKdf128ToBlockCipher D) + (4 * Q).choose 2 / 2 ^ 128`.
-/
theorem prfAdvantage_gcmSivDeriveKeys128_le
    (P : FixedBytes 16 → Equiv.Perm (FixedBytes 16))
    {D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 16)} {Q : ℕ}
    (hQ : D.IsQueryBounded Q) :
    (PRF.advantage (gcmSivDeriveKeys128 (fun k => ⇑(P k))) D : ℝ) ≤
      PRP.advantage P (gcmSivKdf128ToBlockCipher D) + ((4 * Q).choose 2 : ℝ) / 2 ^ 128 := by
  have heq : PRF.advantage (gcmSivDeriveKeys128 (fun k => ⇑(P k))) D =
      PRF.advantage (fun k => ⇑(P k)) (gcmSivKdf128ToBlockCipher D) := by
    simp only [PRF.advantage, eval_prfRealExperiment_gcmSivKdf128ToBlockCipher,
      eval_prfIdealExperiment_gcmSivKdf128ToBlockCipher]
  rw [heq]
  have hsw := PRP.prfAdvantage_le_advantage_add P (isQueryBounded_gcmSivKdf128ToBlockCipher hQ)
  rw [card_fixedBytes16] at hsw
  exact_mod_cast hsw

/-- **Tight PRP-to-PRF bound for RFC 8452 `AEAD_AES_256_GCM_SIV` per-nonce key derivation**:
for any `Q`-query PRF adversary `D` against `gcmSivDeriveKeys256 (fun k => ⇑(P k))`, its PRF
advantage is at most `PRP.advantage P (gcmSivKdf256ToBlockCipher D) + (6 * Q).choose 2 / 2 ^ 128`.
-/
theorem prfAdvantage_gcmSivDeriveKeys256_le
    (P : FixedBytes 32 → Equiv.Perm (FixedBytes 16))
    {D : PRF.Adversary (FixedBytes 12) (FixedBytes 16 × FixedBytes 32)} {Q : ℕ}
    (hQ : D.IsQueryBounded Q) :
    (PRF.advantage (gcmSivDeriveKeys256 (fun k => ⇑(P k))) D : ℝ) ≤
      PRP.advantage P (gcmSivKdf256ToBlockCipher D) + ((6 * Q).choose 2 : ℝ) / 2 ^ 128 := by
  have heq : PRF.advantage (gcmSivDeriveKeys256 (fun k => ⇑(P k))) D =
      PRF.advantage (fun k => ⇑(P k)) (gcmSivKdf256ToBlockCipher D) := by
    simp only [PRF.advantage, eval_prfRealExperiment_gcmSivKdf256ToBlockCipher,
      eval_prfIdealExperiment_gcmSivKdf256ToBlockCipher]
  rw [heq]
  have hsw := PRP.prfAdvantage_le_advantage_add P (isQueryBounded_gcmSivKdf256ToBlockCipher hQ)
  rw [card_fixedBytes16] at hsw
  exact_mod_cast hsw

end KdfPRPToPRF

/-! ### 4. Per-nonce key-derivation `NonceBased.MRAE` reduction -/

section MRAEReduction

variable {K K' M D C N : Type}

/-- Concrete MRAE distinguishing advantage between `NonceCipher.mraeRealExperiment` and
`NonceCipher.mraeIdealExperiment`. -/
@[expose]
noncomputable def mraeAdvantage [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (E.mraeRealExperiment sampleKey validMsg validNonce adversary))
    (ProbComp.eval (mraeIdealExperiment (D := D) sampleCt validMsg validNonce adversary))

/-- Idealized per-nonce independent-key MRAE real experiment: draws an independent uniform subkey
`keys n ← Uniform K'` for every nonce `n` and evaluates `inner` under `keys n`. -/
@[expose]
noncomputable def mraeIndepKeyRealExperiment [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] [Fintype N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) : ProbComp Bool :=
  (derivedKeyCipher (fun (f : N → K') n => f n) inner).mraeRealExperiment
    (ProbComp.uniform (N → K')) validMsg validNonce adversary

/-- Stateful MRAE-to-KDF PRF handler: on each admissible encryption or decryption query with nonce
`n`, queries the external KDF oracle `N → K'` for the per-nonce subkey and runs `inner`. -/
@[expose]
def mraeKdfHandler [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (inner : NonceCipher K' M D C N) (validMsg : M → Bool) (validNonce : N → Bool)
    (query : EncQuery M D N ⊕ DecQuery C D N) :
    StateT (MRAEState M D C N) (ProbOracleComp (fun _ : N => K'))
      (Sum.elim (fun _ => Option C) (fun _ => Option M) query)
  | st =>
    match query with
    | Sum.inl q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries) then
        (fun k' =>
          let ct := inner.encrypt k' q.msg q.ad q.nonce
          (some ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)) <$>
          ProbOracleComp.query (spec := fun _ : N => K') q.nonce
      else
        pure (none, ⟨false, st.seenQueries, st.log⟩)
    | Sum.inr q =>
      if st.ok && validNonce q.nonce && decide (q ∉ st.log) then
        (fun k' => (inner.decrypt k' q.ct q.ad q.nonce, st)) <$>
          ProbOracleComp.query (spec := fun _ : N => K') q.nonce
      else
        pure (none, st)

/-- Explicit KDF PRF distinguisher reducing MRAE of `derivedKeyCipher kdf inner` to PRF security
of `kdf`. -/
@[expose]
def mraeKdfReduction [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (inner : NonceCipher K' M D C N) (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbOracleComp (fun _ : N => K') Bool := do
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (mraeKdfHandler inner validMsg validNonce))
      adversary).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- `mraeKdfReduction` makes at most `1` KDF query per MRAE query (`Q` MRAE queries → `≤ Q` KDF
queries). -/
theorem isQueryBounded_mraeKdfReduction [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] (inner : NonceCipher K' M D C N) (validMsg : M → Bool) (validNonce : N → Bool)
    {adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool} {Q : ℕ}
    (hQ : adversary.IsQueryBounded Q) :
    (mraeKdfReduction inner validMsg validNonce adversary).IsQueryBounded Q := by
  have hstep : ∀ (q : EncQuery M D N ⊕ DecQuery C D N) (st : MRAEState M D C N),
      (mraeKdfHandler inner validMsg validNonce q st).IsQueryBounded 1 := by
    intro q st
    cases q with
    | inl eq =>
      simp only [mraeKdfHandler]
      split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
      · exact OracleComp.IsCostBounded.pure _ 1
    | inr dq =>
      simp only [mraeKdfHandler]
      split_ifs
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
      · exact OracleComp.IsCostBounded.pure _ 1
  unfold mraeKdfReduction
  exact OracleComp.IsCostBounded.bind_pure
    (ProbOracleComp.IsCostBounded.run_interpret hstep hQ ⟨true, [], []⟩)

private theorem run_mraeKdfReduction_eq {K : Type} [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] (kdf : K → N → K') (inner : NonceCipher K' M D C N) (validMsg : M → Bool)
    (validNonce : N → Bool) (k : K)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval
        ((mraeKdfReduction inner validMsg validNonce adversary).run (fun n => pure (kdf k n))) =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval
          ((derivedKeyCipher kdf inner).mraeRealOracle validMsg validNonce k q st))
        adversary ⟨true, [], []⟩).map fun (guess, st) => st.ok && guess := by
  simp only [mraeKdfReduction, runWith_norm, pmf_norm]
  rw [PMF.map]
  congr 1
  congr 1
  funext q st
  cases q with
  | inl eq =>
    simp only [StateT.run, mraeKdfHandler, mraeRealOracle, derivedKeyCipher]
    split_ifs <;> simp [runWith_norm, pmf_norm]
  | inr dq =>
    simp only [StateT.run, mraeKdfHandler, mraeRealOracle, derivedKeyCipher]
    split_ifs <;> simp [runWith_norm, pmf_norm]

/-- Against `PRF.realExperiment kdf`, `mraeKdfReduction` reproduces `(derivedKeyCipher kdf
inner).mraeRealExperiment` identically. -/
theorem eval_prfRealExperiment_mraeKdfReduction [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] [Fintype K] [Nonempty K] (kdf : K → N → K')
    (inner : NonceCipher K' M D C N) (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (PRF.realExperiment kdf (mraeKdfReduction inner validMsg validNonce adversary)) =
      ProbComp.eval ((derivedKeyCipher kdf inner).mraeRealExperiment (ProbComp.uniform K)
        validMsg validNonce adversary) := by
  simp only [PRF.realExperiment, eval_mraeRealExperiment, ProbComp.eval_bind]
  refine congrArg (PMF.bind (ProbComp.eval (ProbComp.uniform K))) (funext fun k => ?_)
  exact run_mraeKdfReduction_eq kdf inner validMsg validNonce k adversary

/-- Against `PRF.idealExperiment`, `mraeKdfReduction` reproduces `mraeIndepKeyRealExperiment`
identically. -/
theorem eval_prfIdealExperiment_mraeKdfReduction [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] [Fintype N] [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' M D C N) (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (PRF.idealExperiment (mraeKdfReduction inner validMsg validNonce adversary)) =
      ProbComp.eval (mraeIndepKeyRealExperiment inner validMsg validNonce adversary) := by
  simp only [PRF.idealExperiment, mraeIndepKeyRealExperiment, eval_mraeRealExperiment,
    ProbComp.eval_bind]
  refine congrArg (PMF.bind (ProbComp.eval (ProbComp.uniform (N → K')))) (funext fun f => ?_)
  exact run_mraeKdfReduction_eq (fun (g : N → K') n => g n) inner validMsg validNonce f adversary

/-- **Per-nonce KDF MRAE hop**: reducing `(derivedKeyCipher kdf inner).mraeAdvantage` to the KDF's
PRF advantage plus the idealized per-nonce independent-key MRAE advantage. -/
theorem mraeAdvantage_derivedKeyCipher_le_indepKey [DecidableEq M] [DecidableEq C] [DecidableEq D]
    [DecidableEq N] [Fintype K] [Nonempty K] [Fintype N] [Fintype K'] [Nonempty K']
    (kdf : K → N → K') (inner : NonceCipher K' M D C N) (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    mraeAdvantage (derivedKeyCipher kdf inner) (ProbComp.uniform K) sampleCt validMsg validNonce
        adversary ≤
      PRF.advantage kdf (mraeKdfReduction inner validMsg validNonce adversary) +
        Game.advantage
          (ProbComp.eval (mraeIndepKeyRealExperiment inner validMsg validNonce adversary))
          (ProbComp.eval
            (mraeIdealExperiment (D := D) sampleCt validMsg validNonce adversary)) := by
  unfold mraeAdvantage PRF.advantage
  rw [eval_prfRealExperiment_mraeKdfReduction, eval_prfIdealExperiment_mraeKdfReduction]
  exact Game.advantage_triangle _ _ _

/-- **End-to-end RFC 8452 `AEAD_AES_128_GCM_SIV` per-nonce key-derivation MRAE bound**:
for any `Q`-query MRAE adversary `A` against `gcmSivCipher128 (fun k => ⇑(P k))`, its MRAE
advantage is bounded by the master-key PRP advantage of `gcmSivKdf128ToBlockCipher
(mraeKdfReduction ... A)`, plus the exact `(4 * Q).choose 2 / 2 ^ 128` KDF switching term, plus
the idealized independent-per-nonce-key SIV MRAE advantage. -/
theorem mraeAdvantage_gcmSivCipher128_le_indepKey
    (P : FixedBytes 16 → Equiv.Perm (FixedBytes 16))
    (sampleCt : List Byte → ProbComp GCMSIVCiphertext)
    (validMsg : List Byte → Bool) (validNonce : FixedBytes 12 → Bool)
    {adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery (List Byte) (List Byte) (FixedBytes 12) =>
          Option GCMSIVCiphertext)
        (fun _ : DecQuery GCMSIVCiphertext (List Byte) (FixedBytes 12) => Option (List Byte))) Bool}
    {Q : ℕ} (hQ : adversary.IsQueryBounded Q) :
    (mraeAdvantage (gcmSivCipher128 (fun k => ⇑(P k))) (ProbComp.uniform (FixedBytes 16))
        sampleCt validMsg validNonce adversary : ℝ) ≤
      PRP.advantage P
          (gcmSivKdf128ToBlockCipher
            (mraeKdfReduction (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
              validMsg validNonce adversary)) +
        ((4 * Q).choose 2 : ℝ) / 2 ^ 128 +
        Game.advantage
          (ProbComp.eval (mraeIndepKeyRealExperiment (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
            validMsg validNonce adversary))
          (ProbComp.eval (mraeIdealExperiment (D := List Byte) sampleCt validMsg validNonce
            adversary)) := by
  have h1 := NNReal.coe_le_coe.mpr (mraeAdvantage_derivedKeyCipher_le_indepKey
    (gcmSivDeriveKeys128 (fun k => ⇑(P k))) (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
    sampleCt validMsg validNonce adversary)
  have h2 := prfAdvantage_gcmSivDeriveKeys128_le P
    (isQueryBounded_mraeKdfReduction (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
      validMsg validNonce hQ)
  rw [NNReal.coe_add] at h1
  exact h1.trans (add_le_add h2 le_rfl)

/-- **End-to-end RFC 8452 `AEAD_AES_256_GCM_SIV` per-nonce key-derivation MRAE bound**:
same per-nonce key-derivation reduction with 6 block-cipher calls per nonce and switching term
`(6 * Q).choose 2 / 2 ^ 128`. -/
theorem mraeAdvantage_gcmSivCipher256_le_indepKey
    (P : FixedBytes 32 → Equiv.Perm (FixedBytes 16))
    (sampleCt : List Byte → ProbComp GCMSIVCiphertext)
    (validMsg : List Byte → Bool) (validNonce : FixedBytes 12 → Bool)
    {adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery (List Byte) (List Byte) (FixedBytes 12) =>
          Option GCMSIVCiphertext)
        (fun _ : DecQuery GCMSIVCiphertext (List Byte) (FixedBytes 12) => Option (List Byte))) Bool}
    {Q : ℕ} (hQ : adversary.IsQueryBounded Q) :
    (mraeAdvantage (gcmSivCipher256 (fun k => ⇑(P k))) (ProbComp.uniform (FixedBytes 32))
        sampleCt validMsg validNonce adversary : ℝ) ≤
      PRP.advantage P
          (gcmSivKdf256ToBlockCipher
            (mraeKdfReduction (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
              validMsg validNonce adversary)) +
        ((6 * Q).choose 2 : ℝ) / 2 ^ 128 +
        Game.advantage
          (ProbComp.eval (mraeIndepKeyRealExperiment (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
            validMsg validNonce adversary))
          (ProbComp.eval (mraeIdealExperiment (D := List Byte) sampleCt validMsg validNonce
            adversary)) := by
  have h1 := NNReal.coe_le_coe.mpr (mraeAdvantage_derivedKeyCipher_le_indepKey
    (gcmSivDeriveKeys256 (fun k => ⇑(P k))) (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
    sampleCt validMsg validNonce adversary)
  have h2 := prfAdvantage_gcmSivDeriveKeys256_le P
    (isQueryBounded_mraeKdfReduction (gcmSivSingleKeyCipher (fun k => ⇑(P k)))
      validMsg validNonce hQ)
  rw [NNReal.coe_add] at h1
  exact h1.trans (add_le_add h2 le_rfl)

end MRAEReduction


end Cslib.Crypto.Protocols.AEAD.Committing
