/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.Hash.HMAC
public import CslibFrontier.Crypto.Primitives.PRF.Finite
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Probability.Product -- shake: keep
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Extract-and-Expand KDF, Dual-PRF, Domain Separation, and Multi-Stage Key Schedules

Formalizes extract-and-expand key derivation (Krawczyk, CRYPTO 2010; RFC 5869) with an HMAC-SHA256
([NISTFIPS1981]) hook, finite-type Dual-PRF advantage duality over `Cslib.Crypto.PRF.advantage`
([BonehShoup2023], §4.4), self-delimiting big-endian `i2osp` ([RFC8017]) domain-separation tags
(`DomainTag`, `labeledExpand`, `BoundedBytes`), unconditional concrete hybrid multi-stage
key-schedule pseudorandomness reductions (`keySchedule_advantage_le_sum`,
`keySchedule_advantage_le_count_mul`, `keySchedule_advantage_le_mul`,
`hmacSHA256KeySchedule_advantage_le_sum`, `hmacSHA256KeySchedule_advantage_le_mul`), and checked
negative domain-collision attack witnesses (`collidingDomainTag_keySchedule_advantage_one`,
`collidingDomainTag_keySchedule_distinguishing_advantage`,
`collidingChainTag_keySchedule_advantage_one`,
`collidingChainTag_keySchedule_distinguishing_advantage`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 4.4.
* [National Institute of Standards and Technology, *The Keyed-Hash Message Authentication Code
  (HMAC)*, FIPS PUB 198-1, July 2008][NISTFIPS1981].
* [K. Moriarty, B. Kaliski, J. Jonsson and A. Rusch, *PKCS #1: RSA Cryptography Specifications
  Version 2.2*, RFC 8017, November 2016][RFC8017], Sections 4.1–4.2.
* H. Krawczyk, *Cryptographic Extraction and Key Derivation: The HKDF Scheme*, CRYPTO 2010
  (RFC 5869).
-/

public section

namespace Cslib.Crypto.KDF

open Probability
open scoped NNReal

/-! ## 1. Extract-and-Expand KDF Interface and HMAC-SHA256 Hook -/

/-- Canonical extract-and-expand key derivation function interface (Krawczyk, CRYPTO 2010;
RFC 5869), pairing a randomness extractor `extract` with a PRF-based expander `expand`. -/
structure ExtractAndExpand (Salt IKM PRK Info Out : Type) where
  /-- Extract a pseudorandom key (`PRK`) from salt and input keying material (`IKM`). -/
  extract : Salt → IKM → PRK
  /-- Expand a pseudorandom key (`PRK`) with domain/context info into output keying material. -/
  expand : PRK → Info → Out

section ExtractAndExpandAPI

variable {Salt IKM PRK Info Out : Type}

/-- Single-shot extract-then-expand key derivation `expand (extract salt ikm) info`. -/
@[expose] def ExtractAndExpand.derive (kdf : ExtractAndExpand Salt IKM PRK Info Out)
    (salt : Salt) (ikm : IKM) (info : Info) : Out :=
  kdf.expand (kdf.extract salt ikm) info

/-- Unfolding equation for `ExtractAndExpand.derive`. -/
@[simp, scoped grind =] theorem ExtractAndExpand.derive_eq
    (kdf : ExtractAndExpand Salt IKM PRK Info Out) (salt : Salt) (ikm : IKM) (info : Info) :
    kdf.derive salt ikm info = kdf.expand (kdf.extract salt ikm) info := rfl

/-- Concrete HKDF-Extract instantiation using `Cslib.Crypto.HMAC.hmacSHA256` ([NISTFIPS1981]). -/
@[expose] def hmacSHA256Extract (salt ikm : List Byte) : FixedBytes 32 :=
  HMAC.hmacSHA256 salt ikm

/-- `hmacSHA256Extract` delegates directly to `HMAC.hmacSHA256`. -/
@[simp, scoped grind =] theorem hmacSHA256Extract_eq (salt ikm : List Byte) :
    hmacSHA256Extract salt ikm = HMAC.hmacSHA256 salt ikm := rfl

/-- Fixed-length byte-string wrapper around `hmacSHA256Extract` for finite-type instantiations. -/
@[expose] def hmacSHA256ExtractFixed {saltLen ikmLen : ℕ}
    (salt : FixedBytes saltLen) (ikm : FixedBytes ikmLen) : FixedBytes 32 :=
  HMAC.hmacSHA256 salt.toList ikm.toList

/-- `hmacSHA256ExtractFixed` delegates directly to `HMAC.hmacSHA256` on list views. -/
@[simp, scoped grind =] theorem hmacSHA256ExtractFixed_eq {saltLen ikmLen : ℕ}
    (salt : FixedBytes saltLen) (ikm : FixedBytes ikmLen) :
    hmacSHA256ExtractFixed salt ikm = HMAC.hmacSHA256 salt.toList ikm.toList := rfl

/-- Build an `ExtractAndExpand` scheme whose `extract` step is `hmacSHA256Extract`. -/
@[expose] def mkHMACSHA256ExtractAndExpand (expand : FixedBytes 32 → Info → Out) :
    ExtractAndExpand (List Byte) (List Byte) (FixedBytes 32) Info Out where
  extract := hmacSHA256Extract
  expand := expand

/-- Projection of `extract` for `mkHMACSHA256ExtractAndExpand`. -/
@[simp, scoped grind =] theorem mkHMACSHA256ExtractAndExpand_extract
    (expand : FixedBytes 32 → Info → Out) :
    (mkHMACSHA256ExtractAndExpand expand).extract = hmacSHA256Extract := rfl

/-- Projection of `expand` for `mkHMACSHA256ExtractAndExpand`. -/
@[simp, scoped grind =] theorem mkHMACSHA256ExtractAndExpand_expand
    (expand : FixedBytes 32 → Info → Out) :
    (mkHMACSHA256ExtractAndExpand expand).expand = expand := rfl

/-- Build a fixed-byte `ExtractAndExpand` scheme whose `extract` step is
`hmacSHA256ExtractFixed`. -/
@[expose] def mkHMACSHA256FixedExtractAndExpand {saltLen ikmLen : ℕ}
    (expand : FixedBytes 32 → Info → Out) :
    ExtractAndExpand (FixedBytes saltLen) (FixedBytes ikmLen) (FixedBytes 32) Info Out where
  extract := hmacSHA256ExtractFixed
  expand := expand

/-- Projection of `extract` for `mkHMACSHA256FixedExtractAndExpand`. -/
@[simp, scoped grind =] theorem mkHMACSHA256FixedExtractAndExpand_extract
    {saltLen ikmLen : ℕ} (expand : FixedBytes 32 → Info → Out) :
    (mkHMACSHA256FixedExtractAndExpand (saltLen := saltLen) (ikmLen := ikmLen) expand).extract =
      hmacSHA256ExtractFixed := rfl

/-- Projection of `expand` for `mkHMACSHA256FixedExtractAndExpand`. -/
@[simp, scoped grind =] theorem mkHMACSHA256FixedExtractAndExpand_expand
    {saltLen ikmLen : ℕ} (expand : FixedBytes 32 → Info → Out) :
    (mkHMACSHA256FixedExtractAndExpand (saltLen := saltLen) (ikmLen := ikmLen) expand).expand =
      expand := rfl

/-- Appending zero bytes to an HMAC-SHA256 KDF salt does not change the extracted `PRK` while the
padded salt still fits within one 64-byte SHA-256 block (`HMAC.hmacSHA256_append_zeros`). -/
theorem hmacSHA256Extract_append_zeros (salt ikm : List Byte) (padding : ℕ)
    (h : salt.length + padding ≤ 64) :
    hmacSHA256Extract (salt ++ List.replicate padding 0) ikm = hmacSHA256Extract salt ikm := by
  rw [hmacSHA256Extract_eq, hmacSHA256Extract_eq]
  exact HMAC.hmacSHA256_append_zeros salt ikm padding h

/-- RFC 5869 §2.2 default-salt law: extracting with the empty salt agrees with extracting with
`32` zero bytes (one SHA-256 digest length of zeros). -/
theorem hmacSHA256Extract_nil_eq_zeros (ikm : List Byte) :
    hmacSHA256Extract [] ikm = hmacSHA256Extract (List.replicate 32 0) ikm :=
  (hmacSHA256Extract_append_zeros [] ikm 32 (by decide)).symm

/-- Zero-padding a salt within one 64-byte SHA-256 block preserves `derive` for every expander
paired with `hmacSHA256Extract`. -/
theorem mkHMACSHA256ExtractAndExpand_derive_append_zeros
    (expand : FixedBytes 32 → Info → Out) (salt ikm : List Byte) (info : Info) (padding : ℕ)
    (h : salt.length + padding ≤ 64) :
    (mkHMACSHA256ExtractAndExpand expand).derive (salt ++ List.replicate padding 0) ikm info =
      (mkHMACSHA256ExtractAndExpand expand).derive salt ikm info := by
  simp only [ExtractAndExpand.derive_eq, mkHMACSHA256ExtractAndExpand_extract,
    mkHMACSHA256ExtractAndExpand_expand, hmacSHA256Extract_append_zeros salt ikm padding h]

end ExtractAndExpandAPI

/-! ## 2. Dual-PRF Advantage and Duality -/

/-- Which argument of a binary extractor `F : A → B → C` serves as the secret uniform PRF key. -/
inductive DualPRFMode where
  /-- Keyed by the first argument (`salt` / prior chaining secret). -/
  | first
  /-- Keyed by the second argument (`ikm` / fresh keying material). -/
  | second
  deriving DecidableEq, Repr

section DualPRFAPI

variable {A B C : Type}

/-- Swap the two arguments of a binary function `F : A → B → C`. -/
@[expose] def flipArgs (F : A → B → C) : B → A → C :=
  fun b a => F a b

/-- Evaluation rule for `flipArgs`. -/
@[simp, scoped grind =] theorem flipArgs_apply (F : A → B → C) (b : B) (a : A) :
    flipArgs F b a = F a b := rfl

/-- Swapping arguments twice restores the original function. -/
@[simp, scoped grind =] theorem flipArgs_flipArgs (F : A → B → C) :
    flipArgs (flipArgs F) = F := rfl

/-- PRF distinguishing advantage of `adv` when `F : A → B → C` is keyed by its first argument. -/
noncomputable abbrev dualPRFFirstAdv [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Fintype C] [Nonempty C] (F : A → B → C) (adv : PRF.Adversary B C) : ℝ≥0 :=
  PRF.advantage F adv

/-- PRF distinguishing advantage of `adv` when `F : A → B → C` is keyed by its second argument. -/
noncomputable abbrev dualPRFSecondAdv [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B]
    [Fintype C] [Nonempty C] (F : A → B → C) (adv : PRF.Adversary A C) : ℝ≥0 :=
  PRF.advantage (flipArgs F) adv

/-- First-key advantage of `flipArgs F` equals second-key advantage of `F`. -/
@[simp, scoped grind =] theorem dualPRFFirstAdv_flip [Fintype A] [DecidableEq A]
    [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] (F : A → B → C) (adv : PRF.Adversary A C) :
    dualPRFFirstAdv (flipArgs F) adv = dualPRFSecondAdv F adv := rfl

/-- Second-key advantage of `flipArgs F` equals first-key advantage of `F`. -/
@[simp, scoped grind =] theorem dualPRFSecondAdv_flip [Fintype A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Fintype C] [Nonempty C] (F : A → B → C)
    (adv : PRF.Adversary B C) :
    dualPRFSecondAdv (flipArgs F) adv = dualPRFFirstAdv F adv := by
  rw [dualPRFSecondAdv, flipArgs_flipArgs]

/-- First-key Dual-PRF advantage is at most `1`. -/
theorem dualPRFFirstAdv_le_one [Fintype A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Fintype C] [Nonempty C] (F : A → B → C) (adv : PRF.Adversary B C) :
    dualPRFFirstAdv F adv ≤ 1 :=
  Game.advantage_le_one _ _

scoped grind_pattern dualPRFFirstAdv_le_one => dualPRFFirstAdv F adv

/-- Second-key Dual-PRF advantage is at most `1`. -/
theorem dualPRFSecondAdv_le_one [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B]
    [Fintype C] [Nonempty C] (F : A → B → C) (adv : PRF.Adversary A C) :
    dualPRFSecondAdv F adv ≤ 1 := by
  rw [← dualPRFFirstAdv_flip]
  exact dualPRFFirstAdv_le_one (flipArgs F) adv

scoped grind_pattern dualPRFSecondAdv_le_one => dualPRFSecondAdv F adv

end DualPRFAPI

/-! ## 3. Provably Injective Length-Prefixed Domain-Separation Tags (`DomainTag` / `LabeledExpand`)
-/

/-- Encode a byte list with a `lenBytes`-byte big-endian `i2osp` length prefix ([RFC8017]). -/
@[expose] def encodeLengthPrefixed (lenBytes : ℕ) (bs : List Byte) : Option (List Byte) :=
  (i2osp lenBytes bs.length).map (· ++ bs)

/-- Decode a `lenBytes`-byte big-endian length-prefixed chunk from the front of `bs`, returning
the decoded payload and the remaining suffix. -/
@[expose] def decodeLengthPrefixed (lenBytes : ℕ) (bs : List Byte) :
    Option (List Byte × List Byte) :=
  if lenBytes ≤ bs.length then
    let n := os2ip (bs.take lenBytes)
    let rest := bs.drop lenBytes
    if n ≤ rest.length then some (rest.take n, rest.drop n) else none
  else
    none

/-- `encodeLengthPrefixed` succeeds if and only if `bs.length < 256 ^ lenBytes`. -/
@[simp, scoped grind =] theorem encodeLengthPrefixed_isSome_iff {lenBytes : ℕ} {bs : List Byte} :
    (encodeLengthPrefixed lenBytes bs).isSome ↔ bs.length < 256 ^ lenBytes := by
  simp only [encodeLengthPrefixed, Option.isSome_map, i2osp_isSome_iff]

/-- Length of a successful `encodeLengthPrefixed` output is `lenBytes + bs.length`. -/
theorem encodeLengthPrefixed_length {lenBytes : ℕ} {bs out : List Byte}
    (h : encodeLengthPrefixed lenBytes bs = some out) :
    out.length = lenBytes + bs.length := by
  obtain ⟨hdr, hhdr, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.length_append, i2osp_length hhdr]

/-- Prefix-freeness of fixed-width `i2osp` encodings. -/
theorem i2osp_append_inj {len n₁ n₂ : ℕ} {b₁ b₂ r₁ r₂ : List Byte}
    (h₁ : i2osp len n₁ = some b₁) (h₂ : i2osp len n₂ = some b₂)
    (heq : b₁ ++ r₁ = b₂ ++ r₂) : n₁ = n₂ ∧ r₁ = r₂ := by
  obtain ⟨hb, hr⟩ := List.append_inj heq ((i2osp_length h₁).trans (i2osp_length h₂).symm)
  subst hb
  exact ⟨i2osp_injective h₁ h₂, hr⟩

/-- Prefix-freeness of `encodeLengthPrefixed`: matching prefixes determine both the payload and
the trailing suffix. -/
theorem encodeLengthPrefixed_append_inj {lenBytes : ℕ} {x₁ x₂ p₁ p₂ r₁ r₂ : List Byte}
    (h₁ : encodeLengthPrefixed lenBytes x₁ = some p₁)
    (h₂ : encodeLengthPrefixed lenBytes x₂ = some p₂)
    (heq : p₁ ++ r₁ = p₂ ++ r₂) : x₁ = x₂ ∧ r₁ = r₂ := by
  obtain ⟨l₁, hl₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨l₂, hl₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨hlenEq, htail⟩ := i2osp_append_inj hl₁ hl₂ heq
  exact List.append_inj htail hlenEq

/-- Round-trip decoding of a length-prefixed byte list followed by an arbitrary suffix. -/
theorem decodeLengthPrefixed_encodeLengthPrefixed {lenBytes : ℕ} {bs out rest : List Byte}
    (h : encodeLengthPrefixed lenBytes bs = some out) :
    decodeLengthPrefixed lenBytes (out ++ rest) = some (bs, rest) := by
  obtain ⟨hdr, hhdr, rfl⟩ := Option.map_eq_some_iff.mp h
  have hlenHdr : hdr.length = lenBytes := i2osp_length hhdr
  rw [List.append_assoc]
  unfold decodeLengthPrefixed
  rw [← hlenHdr]
  simp only [List.length_append, Nat.le_add_right, ↓reduceIte, List.take_left, List.drop_left,
    os2ip_i2osp hhdr]

/-- A structured domain-separation tag identifying a protocol suite, key-schedule stage,
key-derivation purpose label, and application or transcript context. -/
structure DomainTag where
  /-- Protocol suite identifier bytes. -/
  protocol : List Byte
  /-- Zero-indexed key-schedule stage counter. -/
  stage : ℕ
  /-- Key-derivation purpose label bytes. -/
  label : List Byte
  /-- Transcript hash or application context bytes. -/
  context : List Byte
  deriving DecidableEq, Repr

/-- Validity bounds ensuring every field of a `DomainTag` fits in its big-endian `i2osp` header
(`2`-byte length prefixes for `protocol`, `label`, and `context`; `4`-byte `stage` counter). -/
@[expose] def DomainTag.Valid (tag : DomainTag) : Prop :=
  tag.protocol.length < 256 ^ 2 ∧
  tag.stage < 256 ^ 4 ∧
  tag.label.length < 256 ^ 2 ∧
  tag.context.length < 256 ^ 2

instance (tag : DomainTag) : Decidable tag.Valid := by
  unfold DomainTag.Valid
  infer_instance

/-- Extract the protocol-length bound from `DomainTag.Valid`. -/
theorem DomainTag.Valid.protocol_lt {tag : DomainTag} (h : tag.Valid) :
    tag.protocol.length < 256 ^ 2 := h.1
/-- Extract the stage-counter bound from `DomainTag.Valid`. -/
theorem DomainTag.Valid.stage_lt {tag : DomainTag} (h : tag.Valid) :
    tag.stage < 256 ^ 4 := h.2.1
/-- Extract the label-length bound from `DomainTag.Valid`. -/
theorem DomainTag.Valid.label_lt {tag : DomainTag} (h : tag.Valid) :
    tag.label.length < 256 ^ 2 := h.2.2.1
/-- Extract the context-length bound from `DomainTag.Valid`. -/
theorem DomainTag.Valid.context_lt {tag : DomainTag} (h : tag.Valid) :
    tag.context.length < 256 ^ 2 := h.2.2.2

/-- Exact encoded byte length of a valid `DomainTag` (10 bytes of `i2osp` headers plus payloads). -/
@[expose] def DomainTag.encodedLength (tag : DomainTag) : ℕ :=
  10 + tag.protocol.length + tag.label.length + tag.context.length

/-- Linear defining equation for `DomainTag.encodedLength`. -/
@[scoped grind =] theorem DomainTag.encodedLength_eq (tag : DomainTag) :
    tag.encodedLength = 10 + tag.protocol.length + tag.label.length + tag.context.length := rfl

/-- Self-delimiting big-endian `i2osp` encoding of a `DomainTag`:
`i2osp 2 protocol.length || protocol || i2osp 4 stage || i2osp 2 label.length || label`
`|| i2osp 2 context.length || context`. -/
@[expose] def encodeDomainTag (tag : DomainTag) : Option (List Byte) :=
  (encodeLengthPrefixed 2 tag.protocol).bind fun p =>
    (i2osp 4 tag.stage).bind fun s =>
      (encodeLengthPrefixed 2 tag.label).bind fun l =>
        (encodeLengthPrefixed 2 tag.context).map fun c =>
          p ++ s ++ l ++ c

/-- Decode a framed `DomainTag` byte string produced by `encodeDomainTag`. -/
@[expose] def decodeDomainTag (bs : List Byte) : Option DomainTag :=
  (decodeLengthPrefixed 2 bs).bind fun pr₁ =>
    if 4 ≤ pr₁.2.length then
      let stage := os2ip (pr₁.2.take 4)
      let rest₂ := pr₁.2.drop 4
      (decodeLengthPrefixed 2 rest₂).bind fun pr₃ =>
        (decodeLengthPrefixed 2 pr₃.2).bind fun pr₄ =>
          if pr₄.2 = [] then some ⟨pr₁.1, stage, pr₃.1, pr₄.1⟩ else none
    else
      none

private theorem encodeDomainTag_eq_some_iff {tag : DomainTag} {bs : List Byte} :
    encodeDomainTag tag = some bs ↔
      ∃ p s l c,
        encodeLengthPrefixed 2 tag.protocol = some p ∧
        i2osp 4 tag.stage = some s ∧
        encodeLengthPrefixed 2 tag.label = some l ∧
        encodeLengthPrefixed 2 tag.context = some c ∧
        bs = p ++ s ++ l ++ c := by
  unfold encodeDomainTag
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  exact ⟨fun ⟨p, hp, s, hs, l, hl, c, hc, h⟩ => ⟨p, s, l, c, hp, hs, hl, hc, h.symm⟩,
    fun ⟨p, s, l, c, hp, hs, hl, hc, h⟩ => ⟨p, hp, s, hs, l, hl, c, hc, h.symm⟩⟩

/-- `encodeDomainTag` succeeds if and only if `tag.Valid`. -/
@[simp, scoped grind =] theorem encodeDomainTag_isSome_iff (tag : DomainTag) :
    (encodeDomainTag tag).isSome ↔ tag.Valid := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨bs, hbs⟩
    obtain ⟨p, s, l, c, hp, hs, hl, hc, _⟩ := encodeDomainTag_eq_some_iff.mp hbs
    exact ⟨encodeLengthPrefixed_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨p, hp⟩),
      i2osp_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨s, hs⟩),
      encodeLengthPrefixed_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨l, hl⟩),
      encodeLengthPrefixed_isSome_iff.mp (Option.isSome_iff_exists.mpr ⟨c, hc⟩)⟩
  · intro h
    obtain ⟨p, hp⟩ :=
      Option.isSome_iff_exists.mp (encodeLengthPrefixed_isSome_iff.mpr h.protocol_lt)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (i2osp_isSome_iff.mpr h.stage_lt)
    obtain ⟨l, hl⟩ :=
      Option.isSome_iff_exists.mp (encodeLengthPrefixed_isSome_iff.mpr h.label_lt)
    obtain ⟨c, hc⟩ :=
      Option.isSome_iff_exists.mp (encodeLengthPrefixed_isSome_iff.mpr h.context_lt)
    exact ⟨p ++ s ++ l ++ c, encodeDomainTag_eq_some_iff.mpr ⟨p, s, l, c, hp, hs, hl, hc, rfl⟩⟩

/-- Length of a successful `encodeDomainTag` output equals `tag.encodedLength`. -/
theorem encodeDomainTag_length {tag : DomainTag} {bs : List Byte}
    (h : encodeDomainTag tag = some bs) : bs.length = tag.encodedLength := by
  obtain ⟨p, s, l, c, hp, hs, hl, hc, rfl⟩ := encodeDomainTag_eq_some_iff.mp h
  simp only [List.length_append, encodeLengthPrefixed_length hp, i2osp_length hs,
    encodeLengthPrefixed_length hl, encodeLengthPrefixed_length hc, DomainTag.encodedLength_eq]
  omega

/-- Prefix-freeness of `encodeDomainTag`: matching prefixes determine both the `DomainTag` and the
remaining suffix. -/
theorem encodeDomainTag_append_inj {t₁ t₂ : DomainTag} {b₁ b₂ r₁ r₂ : List Byte}
    (h₁ : encodeDomainTag t₁ = some b₁) (h₂ : encodeDomainTag t₂ = some b₂)
    (heq : b₁ ++ r₁ = b₂ ++ r₂) : t₁ = t₂ ∧ r₁ = r₂ := by
  obtain ⟨p₁, s₁, l₁, c₁, hp₁, hs₁, hl₁, hc₁, rfl⟩ := encodeDomainTag_eq_some_iff.mp h₁
  obtain ⟨p₂, s₂, l₂, c₂, hp₂, hs₂, hl₂, hc₂, rfl⟩ := encodeDomainTag_eq_some_iff.mp h₂
  simp only [List.append_assoc] at heq
  obtain ⟨hprot, heq₁⟩ := encodeLengthPrefixed_append_inj hp₁ hp₂ heq
  obtain ⟨hstage, heq₂⟩ := i2osp_append_inj hs₁ hs₂ heq₁
  obtain ⟨hlabel, heq₃⟩ := encodeLengthPrefixed_append_inj hl₁ hl₂ heq₂
  obtain ⟨hctx, hr⟩ := encodeLengthPrefixed_append_inj hc₁ hc₂ heq₃
  cases t₁
  cases t₂
  simp only [DomainTag.mk.injEq] at *
  exact ⟨⟨hprot, hstage, hlabel, hctx⟩, hr⟩

/-- `encodeDomainTag` is injective on all valid domain tags: distinct tags never produce the same
encoded byte string. -/
theorem encodeDomainTag_injective {t₁ t₂ : DomainTag} {bs : List Byte}
    (h₁ : encodeDomainTag t₁ = some bs) (h₂ : encodeDomainTag t₂ = some bs) : t₁ = t₂ :=
  (encodeDomainTag_append_inj h₁ h₂ (r₁ := []) (r₂ := []) rfl).1

/-- Total byte-list encoder for a valid `DomainTag`. -/
@[expose] def encodeDomainTagBytes (tag : DomainTag) (h : tag.Valid) : List Byte :=
  (encodeDomainTag tag).get ((encodeDomainTag_isSome_iff tag).mpr h)

/-- Wrapping `encodeDomainTagBytes` in `some` recovers `encodeDomainTag`. -/
@[simp, scoped grind =] theorem some_encodeDomainTagBytes (tag : DomainTag) (h : tag.Valid) :
    some (encodeDomainTagBytes tag h) = encodeDomainTag tag :=
  Option.some_get _

/-- The byte length of `encodeDomainTagBytes tag h` is `tag.encodedLength`. -/
@[simp, scoped grind =] theorem length_encodeDomainTagBytes (tag : DomainTag) (h : tag.Valid) :
    (encodeDomainTagBytes tag h).length = tag.encodedLength :=
  encodeDomainTag_length (some_encodeDomainTagBytes tag h).symm

/-- `encodeDomainTagBytes` is injective across all valid `DomainTag`s. -/
theorem encodeDomainTagBytes_injective {t₁ t₂ : DomainTag} (h₁ : t₁.Valid) (h₂ : t₂.Valid)
    (heq : encodeDomainTagBytes t₁ h₁ = encodeDomainTagBytes t₂ h₂) : t₁ = t₂ := by
  refine encodeDomainTag_injective (bs := encodeDomainTagBytes t₁ h₁)
    (some_encodeDomainTagBytes t₁ h₁).symm ?_
  rw [heq]
  exact (some_encodeDomainTagBytes t₂ h₂).symm

/-- Round-trip decoding of `encodeDomainTagBytes` recovers the original `DomainTag`. -/
@[simp, scoped grind =] theorem decodeDomainTag_encodeDomainTagBytes (tag : DomainTag)
    (h : tag.Valid) : decodeDomainTag (encodeDomainTagBytes tag h) = some tag := by
  obtain ⟨p, s, l, c, hp, hs, hl, hc, hbs⟩ :=
    encodeDomainTag_eq_some_iff.mp (some_encodeDomainTagBytes tag h).symm
  have hlenS : s.length = 4 := i2osp_length hs
  have hrew : encodeDomainTagBytes tag h = p ++ (s ++ (l ++ (c ++ []))) := by
    rw [hbs]
    simp only [List.append_nil, List.append_assoc]
  rw [hrew]
  unfold decodeDomainTag
  simp only [decodeLengthPrefixed_encodeLengthPrefixed hp, Option.bind_some]
  rw [← hlenS]
  simp only [List.length_append, Nat.le_add_right, ↓reduceIte, List.take_left, List.drop_left,
    os2ip_i2osp hs, decodeLengthPrefixed_encodeLengthPrefixed hl, Option.bind_some,
    decodeLengthPrefixed_encodeLengthPrefixed hc]

/-- The framed `Expand` input byte list produced by `labeledExpand` for a valid `DomainTag`. -/
@[expose] def labeledExpandInput (tag : DomainTag) (h : tag.Valid) : List Byte :=
  encodeDomainTagBytes tag h

/-- Defining equation for `labeledExpandInput`. -/
@[simp, scoped grind =] theorem labeledExpandInput_eq (tag : DomainTag) (h : tag.Valid) :
    labeledExpandInput tag h = encodeDomainTagBytes tag h := rfl

/-- Domain-separated `LabeledExpand` wrapper invoking `kdf.expand prk` on the framed encoding of
a valid `DomainTag`. -/
@[expose] def labeledExpand {Salt IKM PRK Out : Type}
    (kdf : ExtractAndExpand Salt IKM PRK (List Byte) Out)
    (prk : PRK) (tag : DomainTag) (h : tag.Valid) : Out :=
  kdf.expand prk (labeledExpandInput tag h)

/-- Defining equation for `labeledExpand`. -/
@[simp, scoped grind =] theorem labeledExpand_eq {Salt IKM PRK Out : Type}
    (kdf : ExtractAndExpand Salt IKM PRK (List Byte) Out)
    (prk : PRK) (tag : DomainTag) (h : tag.Valid) :
    labeledExpand kdf prk tag h = kdf.expand prk (encodeDomainTagBytes tag h) := rfl

/-- Zero-padding an HMAC-SHA256 salt within one 64-byte block preserves `labeledExpand` on the
extracted `PRK`. -/
theorem mkHMACSHA256ExtractAndExpand_labeledExpand_append_zeros {Out : Type}
    (expand : FixedBytes 32 → List Byte → Out) (salt ikm : List Byte) (padding : ℕ)
    (hpad : salt.length + padding ≤ 64) (tag : DomainTag) (htag : tag.Valid) :
    labeledExpand (mkHMACSHA256ExtractAndExpand expand)
        (hmacSHA256Extract (salt ++ List.replicate padding 0) ikm) tag htag =
      labeledExpand (mkHMACSHA256ExtractAndExpand expand)
        (hmacSHA256Extract salt ikm) tag htag := by
  simp only [labeledExpand_eq, mkHMACSHA256ExtractAndExpand_expand,
    hmacSHA256Extract_append_zeros salt ikm padding hpad]

/-- **Injectivity of `labeledExpand` inputs**: distinct valid `DomainTag`s (differing in
`protocol`, `stage`, `label`, or `context`) always produce distinct `Expand` input byte lists,
guaranteeing cross-stage, cross-label, and cross-protocol input disjointness. -/
theorem labeledExpand_input_injective {t₁ t₂ : DomainTag} (h₁ : t₁.Valid) (h₂ : t₂.Valid)
    (heq : labeledExpandInput t₁ h₁ = labeledExpandInput t₂ h₂) : t₁ = t₂ :=
  encodeDomainTagBytes_injective h₁ h₂ heq

/-- Distinct valid `DomainTag`s map to distinct `labeledExpandInput` byte lists. -/
theorem labeledExpandInput_ne_of_ne {t₁ t₂ : DomainTag} (h₁ : t₁.Valid) (h₂ : t₂.Valid)
    (hne : t₁ ≠ t₂) : labeledExpandInput t₁ h₁ ≠ labeledExpandInput t₂ h₂ :=
  fun heq => hne (labeledExpand_input_injective h₁ h₂ heq)

/-- Byte lists of length at most `maxLen`, forming a finite nonempty `Info` type for connecting
`DomainTag` encodings to finite-type PRF and multi-stage key-schedule experiments. -/
structure BoundedBytes (maxLen : ℕ) where
  /-- The underlying byte string. -/
  bytes : List Byte
  /-- Upper bound on the byte length. -/
  length_le : bytes.length ≤ maxLen
  deriving DecidableEq

/-- Extensionality for `BoundedBytes`. -/
@[ext] theorem BoundedBytes.ext {maxLen : ℕ} {x y : BoundedBytes maxLen}
    (h : x.bytes = y.bytes) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Length upper bound for a `BoundedBytes` value. -/
theorem BoundedBytes.length_bytes_le {maxLen : ℕ} (x : BoundedBytes maxLen) :
    x.bytes.length ≤ maxLen := x.length_le

scoped grind_pattern BoundedBytes.length_bytes_le => x.bytes.length

instance (maxLen : ℕ) : Nonempty (BoundedBytes maxLen) :=
  ⟨⟨[], Nat.zero_le maxLen⟩⟩

private theorem fixedBytes_ofListExact_toList_heq {k m : ℕ} (fb : FixedBytes k)
    (h : fb.toList.length = m) (hm : m = k) :
    HEq (FixedBytes.ofListExact fb.toList h) fb := by
  subst hm
  apply heq_of_eq
  apply List.ofFn_injective
  exact FixedBytes.toList_ofListExact fb.toList h

/-- Equivalence identifying `BoundedBytes maxLen` with the finite dependent sum of fixed-length
byte arrays of length `0, 1, ..., maxLen`. -/
def boundedBytesEquiv (maxLen : ℕ) :
    BoundedBytes maxLen ≃ Σ k : Fin (maxLen + 1), FixedBytes k.val where
  toFun b :=
    ⟨⟨b.bytes.length, Nat.lt_succ_of_le b.length_bytes_le⟩, FixedBytes.ofListExact b.bytes rfl⟩
  invFun p := ⟨p.2.toList, by
    rw [FixedBytes.length_toList]
    exact Nat.le_of_lt_succ p.1.isLt⟩
  left_inv b := by
    apply BoundedBytes.ext
    exact FixedBytes.toList_ofListExact b.bytes rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, fb⟩
    have hlen : fb.toList.length = k := FixedBytes.length_toList fb
    refine Sigma.ext (Fin.ext hlen) ?_
    exact fixedBytes_ofListExact_toList_heq fb rfl hlen

noncomputable instance (maxLen : ℕ) : Fintype (BoundedBytes maxLen) :=
  Fintype.ofEquiv _ (boundedBytesEquiv maxLen).symm

/-- Embed a valid `DomainTag` whose encoded length is at most `maxLen` into
`BoundedBytes maxLen`. -/
@[expose] def encodeDomainTagBounded (maxLen : ℕ) (tag : DomainTag) (h : tag.Valid)
    (hlen : tag.encodedLength ≤ maxLen) : BoundedBytes maxLen :=
  ⟨encodeDomainTagBytes tag h, by
    rw [length_encodeDomainTagBytes]
    exact hlen⟩

/-- Underlying bytes of `encodeDomainTagBounded`. -/
@[simp, scoped grind =] theorem encodeDomainTagBounded_bytes (maxLen : ℕ) (tag : DomainTag)
    (h : tag.Valid) (hlen : tag.encodedLength ≤ maxLen) :
    (encodeDomainTagBounded maxLen tag h hlen).bytes = encodeDomainTagBytes tag h := rfl

/-- Injectivity of `encodeDomainTagBounded`. -/
theorem encodeDomainTagBounded_injective {maxLen : ℕ} {t₁ t₂ : DomainTag}
    (h₁ : t₁.Valid) (h₂ : t₂.Valid)
    (hlen₁ : t₁.encodedLength ≤ maxLen) (hlen₂ : t₂.encodedLength ≤ maxLen)
    (heq : encodeDomainTagBounded maxLen t₁ h₁ hlen₁ =
      encodeDomainTagBounded maxLen t₂ h₂ hlen₂) : t₁ = t₂ := by
  refine encodeDomainTagBytes_injective h₁ h₂ ?_
  rw [← encodeDomainTagBounded_bytes maxLen t₁ h₁ hlen₁,
    ← encodeDomainTagBounded_bytes maxLen t₂ h₂ hlen₂, heq]

/-! ## 4. Multi-Stage `PRK` Key Schedule and Hybrid Pseudorandomness -/

/-- Specification for an `n`-stage key schedule exporting `m` keys per stage.
At each stage `i : Fin n`:
1. `prk_i = kdf.extract salt_i ikm_i`, where `ikm_i` is `fixedIkm i` if `mode i = .first`
   (chaining-salt keyed) or uniform in `IKM` if `mode i = .second` (fresh-IKM keyed).
2. Exported stage keys are `outs i j = kdf.expand prk_i (exportTag i j)` for `j : Fin m`, and the
   chaining salt entering stage `i + 1` is `salt_{i+1} = kdf.expand prk_i (chainTag i)`.

When stage `0` is `.first`-keyed, the initial salt is uniform in `Out`; when `.second`-keyed, the
initial salt is the public `initSalt` (matching TLS 1.3 Early Secret derivation). -/
structure KeyScheduleSpec (Out IKM Info : Type) (n m : ℕ) where
  /-- Fixed public initial salt used when stage `0` is `.second`-keyed (or when `n = 0`). -/
  initSalt : Out
  /-- Per-stage Dual-PRF keying mode for the `Extract` step. -/
  mode : Fin n → DualPRFMode
  /-- Fixed public/schedule IKM used at stage `i` when `mode i = .first`. -/
  fixedIkm : Fin n → IKM
  /-- Domain tags for the `m` exported keys at stage `i`. -/
  exportTag : Fin n → Fin m → Info
  /-- Domain tag for deriving the next chaining salt at stage `i`. -/
  chainTag : Fin n → Info

section KeyScheduleDefs

variable {Out IKM PRK Info : Type} {n m : ℕ}

/-- Combine stage `i`'s chaining-salt tag (`none`) and `m` export tags (`some j`) into a single
tag family `Option (Fin m) → Info`. -/
@[expose] def KeyScheduleSpec.stageTag (spec : KeyScheduleSpec Out IKM Info n m)
    (i : Fin n) : Option (Fin m) → Info
  | none => spec.chainTag i
  | some j => spec.exportTag i j

/-- `stageTag i none` is `chainTag i`. -/
@[simp, scoped grind =] theorem KeyScheduleSpec.stageTag_none
    (spec : KeyScheduleSpec Out IKM Info n m) (i : Fin n) :
    spec.stageTag i none = spec.chainTag i := rfl

/-- `stageTag i (some j)` is `exportTag i j`. -/
@[simp, scoped grind =] theorem KeyScheduleSpec.stageTag_some
    (spec : KeyScheduleSpec Out IKM Info n m) (i : Fin n) (j : Fin m) :
    spec.stageTag i (some j) = spec.exportTag i j := rfl

/-- Domain-disjointness condition for a multi-stage schedule: within each stage `i`, all `m`
exported tags are pairwise distinct and disjoint from `chainTag i`. -/
@[expose] def KeyScheduleSpec.StageTagsInjective (spec : KeyScheduleSpec Out IKM Info n m) : Prop :=
  ∀ i : Fin n, Function.Injective (spec.stageTag i)

/-- Characterize `StageTagsInjective` directly in terms of `exportTag` and `chainTag`. -/
theorem KeyScheduleSpec.stageTagsInjective_iff (spec : KeyScheduleSpec Out IKM Info n m) :
    spec.StageTagsInjective ↔
      (∀ i : Fin n, Function.Injective (spec.exportTag i)) ∧
      (∀ i : Fin n, ∀ j : Fin m, spec.exportTag i j ≠ spec.chainTag i) := by
  constructor
  · intro h
    refine ⟨fun i j₁ j₂ heq => ?_, fun i j heq => ?_⟩
    · rw [← spec.stageTag_some i j₁, ← spec.stageTag_some i j₂] at heq
      exact Option.some.inj (h i heq)
    · rw [← spec.stageTag_some i j, ← spec.stageTag_none i] at heq
      exact Option.some_ne_none j (h i heq)
  · rintro ⟨hexp, hdisj⟩ i o₁ o₂ heq
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some j₂ =>
        rw [spec.stageTag_none, spec.stageTag_some] at heq
        exact (hdisj i j₂ heq.symm).elim
    | some j₁ =>
      cases o₂ with
      | none =>
        rw [spec.stageTag_some, spec.stageTag_none] at heq
        exact (hdisj i j₁ heq).elim
      | some j₂ =>
        rw [spec.stageTag_some, spec.stageTag_some] at heq
        exact congrArg some (hexp i heq)

/-- Any `KeyScheduleSpec` over `BoundedBytes maxLen` populated with pairwise-distinct valid
`DomainTag`s at each stage satisfies `StageTagsInjective` via `encodeDomainTagBounded_injective`. -/
theorem KeyScheduleSpec.stageTagsInjective_of_domainTags {maxLen : ℕ}
    (initSalt : Out) (mode : Fin n → DualPRFMode) (fixedIkm : Fin n → IKM)
    (exportTag : Fin n → Fin m → DomainTag) (chainTag : Fin n → DomainTag)
    (hexpValid : ∀ i j, (exportTag i j).Valid) (hchainValid : ∀ i, (chainTag i).Valid)
    (hexpLen : ∀ i j, (exportTag i j).encodedLength ≤ maxLen)
    (hchainLen : ∀ i, (chainTag i).encodedLength ≤ maxLen)
    (hexpInj : ∀ i, Function.Injective (exportTag i))
    (hdisj : ∀ i j, exportTag i j ≠ chainTag i) :
    KeyScheduleSpec.StageTagsInjective
      { initSalt := initSalt
        mode := mode
        fixedIkm := fixedIkm
        exportTag := fun i j =>
          encodeDomainTagBounded maxLen (exportTag i j) (hexpValid i j) (hexpLen i j)
        chainTag := fun i =>
          encodeDomainTagBounded maxLen (chainTag i) (hchainValid i) (hchainLen i) } := by
  rw [KeyScheduleSpec.stageTagsInjective_iff]
  exact ⟨fun i j₁ j₂ heq => hexpInj i
      (encodeDomainTagBounded_injective (hexpValid i j₁) (hexpValid i j₂)
        (hexpLen i j₁) (hexpLen i j₂) heq),
    fun i j heq => hdisj i j
      (encodeDomainTagBounded_injective (hexpValid i j) (hchainValid i)
        (hexpLen i j) (hchainLen i) heq)⟩

/-- Initial chaining-salt sampler for `spec`: uniform in `Out` when stage `0` is `.first`-keyed,
and deterministic `spec.initSalt` otherwise. -/
noncomputable def KeyScheduleSpec.initSaltComp [Fintype Out] [Nonempty Out]
    (spec : KeyScheduleSpec Out IKM Info n m) : ProbComp Out :=
  if h : 0 < n then
    match spec.mode ⟨0, h⟩ with
    | .first => ProbComp.uniform Out
    | .second => pure spec.initSalt
  else
    pure spec.initSalt

/-- Chaining-salt sampler entering stage `k` in hybrid `k`: `spec.initSaltComp` at `k = 0`, and
independent uniform `Out` for every `k > 0`. -/
noncomputable def KeyScheduleSpec.hybridSaltComp [Fintype Out] [Nonempty Out]
    (spec : KeyScheduleSpec Out IKM Info n m) (k : ℕ) : ProbComp Out :=
  if k = 0 then spec.initSaltComp else ProbComp.uniform Out

/-- Run `count` consecutive real key-schedule stages starting at index `start` from chaining salt
`salt`, writing each stage's `m` exported keys into `outs` (halting at `n`). -/
noncomputable def runRealStages [Fintype IKM] [Nonempty IKM]
    (kdf : ExtractAndExpand Out IKM PRK Info Out) (spec : KeyScheduleSpec Out IKM Info n m) :
    (start count : ℕ) → Out → (Fin n → Fin m → Out) → ProbComp (Fin n → Fin m → Out)
  | _, 0, _, outs => pure outs
  | start, count + 1, salt, outs =>
      if h : start < n then do
        let ikm ← match spec.mode ⟨start, h⟩ with
          | .first => pure (spec.fixedIkm ⟨start, h⟩)
          | .second => ProbComp.uniform IKM
        let prk := kdf.extract salt ikm
        let stageOuts : Fin m → Out := fun j => kdf.expand prk (spec.exportTag ⟨start, h⟩ j)
        let nextSalt := kdf.expand prk (spec.chainTag ⟨start, h⟩)
        runRealStages kdf spec (start + 1) count nextSalt
          (Function.update outs ⟨start, h⟩ stageOuts)
      else
        pure outs

section KeyScheduleExperiments

variable [Fintype Out] [Nonempty Out]

/-- The ideal multi-stage key-schedule experiment (independent uniform stage keys) as a
`ProbComp Bool`. -/
noncomputable def keyScheduleIdealExperiment (D : (Fin n → Fin m → Out) → ProbComp Bool) :
    ProbComp Bool := do
  let outs ← ProbComp.uniform (Fin n → Fin m → Out)
  D outs

/-- The ideal independent uniform stage-keys `Game`. -/
noncomputable def keyScheduleIdealGame (D : (Fin n → Fin m → Out) → ProbComp Bool) : Game :=
  ProbComp.eval (keyScheduleIdealExperiment D)

variable [Fintype IKM] [Nonempty IKM]
variable (kdf : ExtractAndExpand Out IKM PRK Info Out)
variable (spec : KeyScheduleSpec Out IKM Info n m)

/-- Run the complete real `n`-stage key schedule and return the matrix of `n × m` exported keys. -/
noncomputable def keyScheduleRealOutputs : ProbComp (Fin n → Fin m → Out) := do
  let salt₀ ← spec.initSaltComp
  runRealStages kdf spec 0 n salt₀ (fun _ _ => spec.initSalt)

variable (D : (Fin n → Fin m → Out) → ProbComp Bool)

/-- The real multi-stage key-schedule experiment as a `ProbComp Bool`. -/
noncomputable def keyScheduleRealExperiment : ProbComp Bool := do
  let outs ← keyScheduleRealOutputs kdf spec
  D outs

/-- The real multi-stage key-schedule `Game`. -/
noncomputable def keyScheduleRealGame : Game :=
  ProbComp.eval (keyScheduleRealExperiment kdf spec D)

/-- Explicit 1-query first-key PRF reduction for stage `i`'s `Extract` hop (used when
`spec.mode i = .first`, keyed by the uniform chaining salt). -/
noncomputable def extractFirstReduction (i : Fin n) : PRF.Adversary IKM PRK :=
  ((do
    let initOuts ← ProbOracleComp.sample (ProbComp.uniform (Fin n → Fin m → Out))
    let prk ← ProbOracleComp.query (spec.fixedIkm i)
    let stageOuts : Fin m → Out := fun j => kdf.expand prk (spec.exportTag i j)
    let nextSalt := kdf.expand prk (spec.chainTag i)
    let outs ← ProbOracleComp.sample
      (runRealStages kdf spec (i.val + 1) (n - (i.val + 1)) nextSalt
        (Function.update initOuts i stageOuts))
    ProbOracleComp.sample (D outs)) : ProbOracleComp (fun _ : IKM => PRK) Bool)

/-- Explicit 1-query second-key PRF reduction for stage `i`'s `Extract` hop (used when
`spec.mode i = .second`, keyed by fresh uniform `IKM`). -/
noncomputable def extractSecondReduction (i : Fin n) : PRF.Adversary Out PRK :=
  ((do
    let initOuts ← ProbOracleComp.sample (ProbComp.uniform (Fin n → Fin m → Out))
    let salt ← ProbOracleComp.sample (spec.hybridSaltComp i.val)
    let prk ← ProbOracleComp.query salt
    let stageOuts : Fin m → Out := fun j => kdf.expand prk (spec.exportTag i j)
    let nextSalt := kdf.expand prk (spec.chainTag i)
    let outs ← ProbOracleComp.sample
      (runRealStages kdf spec (i.val + 1) (n - (i.val + 1)) nextSalt
        (Function.update initOuts i stageOuts))
    ProbOracleComp.sample (D outs)) : ProbOracleComp (fun _ : Out => PRK) Bool)

/-- Explicit `(m + 1)`-query PRF reduction for stage `i`'s `Expand` hop: queries the `m` export
tags and the chaining-salt tag, then runs the real suffix from stage `i + 1`. -/
noncomputable def expandReduction (i : Fin n) : PRF.Adversary Info Out :=
  ((do
    let initOuts ← ProbOracleComp.sample (ProbComp.uniform (Fin n → Fin m → Out))
    let stageOuts ← OracleComp.pi fun j : Fin m =>
      ProbOracleComp.query (spec := fun _ : Info => Out) (spec.exportTag i j)
    let nextSalt ← ProbOracleComp.query (spec := fun _ : Info => Out) (spec.chainTag i)
    let outs ← ProbOracleComp.sample
      (runRealStages kdf spec (i.val + 1) (n - (i.val + 1)) nextSalt
        (Function.update initOuts i stageOuts))
    ProbOracleComp.sample (D outs)) : ProbOracleComp (fun _ : Info => Out) Bool)

/-- Per-stage `Extract` Dual-PRF advantage matching `spec.mode i`. -/
noncomputable def extractStageAdv [DecidableEq Out] [DecidableEq IKM] [Fintype PRK] [Nonempty PRK]
    (i : Fin n) : ℝ≥0 :=
  match spec.mode i with
  | .first => dualPRFFirstAdv kdf.extract (extractFirstReduction kdf spec D i)
  | .second => dualPRFSecondAdv kdf.extract (extractSecondReduction kdf spec D i)

/-- Per-stage `Expand` PRF advantage. -/
noncomputable def expandStageAdv [Fintype PRK] [Nonempty PRK] [Fintype Info] [DecidableEq Info]
    (i : Fin n) : ℝ≥0 :=
  PRF.advantage kdf.expand (expandReduction kdf spec D i)

/-- `extractFirstReduction` makes at most `1` external PRF query. -/
theorem isQueryBounded_extractFirstReduction (i : Fin n) :
    (extractFirstReduction kdf spec D i).IsQueryBounded 1 := by
  refine ProbOracleComp.isCostBounded_sample_bind fun initOuts => ?_
  simpa only [Nat.zero_add] using
    ProbOracleComp.isCostBounded_query_bind (cost := fun _ : IKM => 1) (n := 0) fun prk =>
      ProbOracleComp.isCostBounded_sample_bind fun outs =>
        ProbOracleComp.IsQueryBounded.sample (D outs)

/-- `extractSecondReduction` makes at most `1` external PRF query. -/
theorem isQueryBounded_extractSecondReduction (i : Fin n) :
    (extractSecondReduction kdf spec D i).IsQueryBounded 1 := by
  refine ProbOracleComp.isCostBounded_sample_bind fun initOuts =>
    ProbOracleComp.isCostBounded_sample_bind fun salt => ?_
  simpa only [Nat.zero_add] using
    ProbOracleComp.isCostBounded_query_bind (cost := fun _ : Out => 1) (n := 0) fun prk =>
      ProbOracleComp.isCostBounded_sample_bind fun outs =>
        ProbOracleComp.IsQueryBounded.sample (D outs)

/-- `expandReduction` makes at most `m + 1` external PRF queries (`m` export tags plus `1`
chaining-salt tag). -/
theorem isQueryBounded_expandReduction (i : Fin n) :
    (expandReduction kdf spec D i).IsQueryBounded (m + 1) := by
  refine ProbOracleComp.isCostBounded_sample_bind fun initOuts => ?_
  refine (ProbOracleComp.isQueryBounded_pi_query (spec := fun _ : Info => Out)
    (fun j => spec.exportTag i j)).bind fun stageOuts => ?_
  simpa only [Nat.zero_add] using
    ProbOracleComp.isCostBounded_query_bind (cost := fun _ : Info => 1) (n := 0) fun nextSalt =>
      ProbOracleComp.isCostBounded_sample_bind fun outs =>
        ProbOracleComp.IsQueryBounded.sample (D outs)

end KeyScheduleExperiments

end KeyScheduleDefs

/-! ### Hybrid Induction Proofs -/

section HybridProofs

variable {Out IKM PRK Info : Type}
variable [Fintype Out] [Nonempty Out] [DecidableEq Out]
variable [Fintype IKM] [Nonempty IKM] [DecidableEq IKM]
variable [Fintype PRK] [Nonempty PRK]
variable [Fintype Info] [DecidableEq Info]
variable {n m : ℕ}
variable (kdf : ExtractAndExpand Out IKM PRK Info Out)
variable (spec : KeyScheduleSpec Out IKM Info n m)
variable (D : (Fin n → Fin m → Out) → ProbComp Bool)

omit [Fintype Out] [Nonempty Out] [DecidableEq Out] [DecidableEq IKM] [Fintype PRK] [Nonempty PRK]
  [Fintype Info] [DecidableEq Info] in
private theorem runRealStages_eq_of_eq_lt (start count : ℕ) (hsum : start + count = n)
    (salt : Out) {outs₁ outs₂ : Fin n → Fin m → Out}
    (heq : ∀ j : Fin n, j.val < start → outs₁ j = outs₂ j) :
    runRealStages kdf spec start count salt outs₁ =
      runRealStages kdf spec start count salt outs₂ := by
  induction count generalizing start salt outs₁ outs₂ with
  | zero => rw [show outs₁ = outs₂ from funext fun j => heq j (by omega)]
  | succ count ih =>
    have hlt : start < n := by omega
    simp only [runRealStages, hlt, ↓reduceDIte]
    have hstep (ikm : IKM) :
        runRealStages kdf spec (start + 1) count
            (kdf.expand (kdf.extract salt ikm) (spec.chainTag ⟨start, hlt⟩))
            (Function.update outs₁ ⟨start, hlt⟩ fun j =>
              kdf.expand (kdf.extract salt ikm) (spec.exportTag ⟨start, hlt⟩ j)) =
          runRealStages kdf spec (start + 1) count
            (kdf.expand (kdf.extract salt ikm) (spec.chainTag ⟨start, hlt⟩))
            (Function.update outs₂ ⟨start, hlt⟩ fun j =>
              kdf.expand (kdf.extract salt ikm) (spec.exportTag ⟨start, hlt⟩ j)) := by
      refine ih (start + 1) (by omega) _ fun j hj => ?_
      by_cases hjeq : j = ⟨start, hlt⟩
      · subst hjeq
        simp only [Function.update_self]
      · rw [Function.update_of_ne hjeq, Function.update_of_ne hjeq]
        exact heq j (by
          have hne : j.val ≠ start := fun hv => hjeq (Fin.ext hv)
          omega)
    cases spec.mode ⟨start, hlt⟩ with
    | first =>
      simp only [pure_bind]
      exact hstep _
    | second => exact congrArg (ProbComp.uniform IKM >>= ·) (funext hstep)

private noncomputable def hybridGame (k : ℕ) : Game :=
  ProbComp.eval do
    let initOuts ← ProbComp.uniform (Fin n → Fin m → Out)
    let salt ← spec.hybridSaltComp k
    let outs ← runRealStages kdf spec k (n - k) salt initOuts
    D outs

private noncomputable def hybridMidGame (i : Fin n) : Game :=
  ProbComp.eval do
    let initOuts ← ProbComp.uniform (Fin n → Fin m → Out)
    let prk ← ProbComp.uniform PRK
    let stageOuts : Fin m → Out := fun j => kdf.expand prk (spec.exportTag i j)
    let nextSalt := kdf.expand prk (spec.chainTag i)
    let outs ← runRealStages kdf spec (i.val + 1) (n - (i.val + 1)) nextSalt
      (Function.update initOuts i stageOuts)
    D outs

omit [DecidableEq Out] [DecidableEq IKM] [Fintype PRK] [Nonempty PRK] [Fintype Info]
  [DecidableEq Info] in
private theorem hybridGame_zero :
    hybridGame kdf spec D 0 = keyScheduleRealGame kdf spec D := by
  simp only [hybridGame, KeyScheduleSpec.hybridSaltComp, ↓reduceIte, Nat.sub_zero,
    keyScheduleRealGame, keyScheduleRealExperiment, keyScheduleRealOutputs, pmf_norm,
    ProbComp.eval_uniform]
  have hconst (initOuts : Fin n → Fin m → Out) (salt : Out) :
      runRealStages kdf spec 0 n salt initOuts =
        runRealStages kdf spec 0 n salt (fun _ _ => spec.initSalt) :=
    runRealStages_eq_of_eq_lt kdf spec 0 n (Nat.zero_add n) salt fun j hj =>
      (Nat.not_lt_zero j.val hj).elim
  simp only [hconst, PMF.bind_const]

omit [DecidableEq Out] [DecidableEq IKM] [Fintype PRK] [Nonempty PRK] [Fintype Info]
  [DecidableEq Info] in
private theorem hybridGame_n : hybridGame kdf spec D n = keyScheduleIdealGame D := by
  simp only [hybridGame, Nat.sub_self, runRealStages, keyScheduleIdealGame,
    keyScheduleIdealExperiment, pmf_norm, ProbComp.eval_uniform, PMF.bind_const]

omit [DecidableEq Out] [Fintype IKM] [Nonempty IKM] [DecidableEq IKM] [Fintype PRK] [Nonempty PRK]
  [Fintype Info] [DecidableEq Info] in
private theorem hybridSaltComp_eq_uniform_of_mode_first (i : Fin n) (hmode : spec.mode i = .first) :
    spec.hybridSaltComp i.val = ProbComp.uniform Out := by
  unfold KeyScheduleSpec.hybridSaltComp
  split_ifs with hz
  · have hpos : 0 < n := by omega
    have hi0 : i = ⟨0, hpos⟩ := Fin.ext hz
    subst hi0
    simp only [KeyScheduleSpec.initSaltComp, hpos, ↓reduceDIte, hmode]
  · rfl

omit [DecidableEq Out] [DecidableEq IKM] [Fintype PRK] [Nonempty PRK] [Fintype Info]
  [DecidableEq Info] in
private theorem eval_realExperiment_extractFirstReduction (i : Fin n)
    (hmode : spec.mode i = .first) :
    ProbComp.eval (PRF.realExperiment kdf.extract (extractFirstReduction kdf spec D i)) =
      hybridGame kdf spec D i.val := by
  have hsub : n - i.val = (n - (i.val + 1)) + 1 := by omega
  have hsalt : spec.hybridSaltComp i.val = ProbComp.uniform Out :=
    hybridSaltComp_eq_uniform_of_mode_first spec i hmode
  simp only [PRF.realExperiment, extractFirstReduction, hybridGame, hsub, hsalt, runRealStages,
    i.isLt, ↓reduceDIte, hmode, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pmf_norm, ProbComp.eval_uniform]
  pmf_swap

omit [DecidableEq Out] [Fintype Info] [DecidableEq Info] in
private theorem eval_idealExperiment_extractFirstReduction (i : Fin n) :
    ProbComp.eval (PRF.idealExperiment (extractFirstReduction kdf spec D i)) =
      hybridMidGame kdf spec D i := by
  simp only [PRF.idealExperiment, extractFirstReduction, hybridMidGame, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_query, pmf_norm, ProbComp.eval_uniform]
  pmf_swap with initOuts
  have heval := PMF.uniformOfFintype_pi_map_eval (ι := IKM) (π := fun _ => PRK) (spec.fixedIkm i)
  rw [← heval, PMF.bind_map]
  rfl

omit [DecidableEq Out] [DecidableEq IKM] [Fintype PRK] [Nonempty PRK] [Fintype Info]
  [DecidableEq Info] in
private theorem eval_realExperiment_extractSecondReduction (i : Fin n)
    (hmode : spec.mode i = .second) :
    ProbComp.eval
        (PRF.realExperiment (flipArgs kdf.extract) (extractSecondReduction kdf spec D i)) =
      hybridGame kdf spec D i.val := by
  have hsub : n - i.val = (n - (i.val + 1)) + 1 := by omega
  simp only [PRF.realExperiment, extractSecondReduction, hybridGame, hsub, runRealStages, i.isLt,
    ↓reduceDIte, hmode, flipArgs_apply, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pmf_norm, ProbComp.eval_uniform]
  pmf_swap

omit [DecidableEq IKM] [Fintype Info] [DecidableEq Info] in
private theorem eval_idealExperiment_extractSecondReduction (i : Fin n) :
    ProbComp.eval (PRF.idealExperiment (extractSecondReduction kdf spec D i)) =
      hybridMidGame kdf spec D i := by
  simp only [PRF.idealExperiment, extractSecondReduction, hybridMidGame, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_query, pmf_norm, ProbComp.eval_uniform]
  pmf_swap with initOuts
  rw [PMF.bind_comm]
  let cont (prk : PRK) : Game :=
    (ProbComp.eval
      (runRealStages kdf spec (i.val + 1) (n - (i.val + 1)) (kdf.expand prk (spec.chainTag i))
        (Function.update initOuts i fun j => kdf.expand prk (spec.exportTag i j)))).bind
      fun outs => ProbComp.eval (D outs)
  have hpoint (salt : Out) :
      ((PMF.uniformOfFintype (Out → PRK)).bind fun f => cont (f salt)) =
        (PMF.uniformOfFintype PRK).bind cont := by
    rw [← PMF.uniformOfFintype_pi_map_eval (ι := Out) (π := fun _ => PRK) salt, PMF.bind_map]
    rfl
  change ((ProbComp.eval (spec.hybridSaltComp i.val)).bind fun salt =>
      (PMF.uniformOfFintype (Out → PRK)).bind fun f => cont (f salt)) =
    (PMF.uniformOfFintype PRK).bind cont
  simp only [hpoint, PMF.bind_const]

omit [DecidableEq Out] [DecidableEq IKM] [Fintype Info] [DecidableEq Info] in
private theorem eval_realExperiment_expandReduction (i : Fin n) :
    ProbComp.eval (PRF.realExperiment kdf.expand (expandReduction kdf spec D i)) =
      hybridMidGame kdf spec D i := by
  simp only [PRF.realExperiment, expandReduction, hybridMidGame, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_pi_query, ProbOracleComp.run_query, pmf_norm,
    ProbComp.eval_uniform]
  pmf_swap

omit [DecidableEq Out] [DecidableEq IKM] [Fintype PRK] [Nonempty PRK] in
private theorem eval_idealExperiment_expandReduction (i : Fin n)
    (hInj : Function.Injective (spec.stageTag i)) :
    ProbComp.eval (PRF.idealExperiment (expandReduction kdf spec D i)) =
      hybridGame kdf spec D (i.val + 1) := by
  let emb : Option (Fin m) ↪ Info := ⟨spec.stageTag i, hInj⟩
  have hsplit :
      (PMF.uniformOfFintype (Info → Out)).map (fun f o => f (emb o)) =
        (PMF.uniformOfFintype Out).bind fun nextSalt =>
          (PMF.uniformOfFintype (Fin m → Out)).map fun stageOuts o =>
            o.elim nextSalt stageOuts := by
    rw [PMF.uniformOfFintype_pi_map_comp_embedding emb, ← PMF.pi_uniformOfFintype,
      PMF.pi_option_eq_bind, PMF.pi_uniformOfFintype]
  let suffix (nextSalt : Out) (outs : Fin n → Fin m → Out) : Game :=
    (ProbComp.eval (runRealStages kdf spec (i.val + 1) (n - (i.val + 1)) nextSalt outs)).bind
      fun finalOuts => ProbComp.eval (D finalOuts)
  have hstep (initOuts : Fin n → Fin m → Out) :
      ((PMF.uniformOfFintype (Info → Out)).bind fun f =>
        suffix (f (spec.chainTag i)) (Function.update initOuts i fun j => f (spec.exportTag i j))) =
      (PMF.uniformOfFintype Out).bind fun nextSalt =>
        (PMF.uniformOfFintype (Fin m → Out)).bind fun stageOuts =>
          suffix nextSalt (Function.update initOuts i stageOuts) := by
    have hcomp :
        ((PMF.uniformOfFintype (Info → Out)).bind fun f =>
          suffix (f (spec.chainTag i))
            (Function.update initOuts i fun j => f (spec.exportTag i j))) =
        ((PMF.uniformOfFintype (Info → Out)).map (fun f o => f (emb o))).bind fun g =>
          suffix (g none) (Function.update initOuts i fun j => g (some j)) := by
      rw [PMF.bind_map]
      rfl
    rw [hcomp, hsplit, PMF.bind_bind]
    congr 1
    funext nextSalt
    rw [PMF.bind_map]
    rfl
  simp only [PRF.idealExperiment, expandReduction, hybridGame, KeyScheduleSpec.hybridSaltComp,
    Nat.succ_ne_zero, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_pi_query, ProbOracleComp.run_query, pmf_norm, ProbComp.eval_uniform]
  pmf_hoist (PMF.uniformOfFintype (Fin n → Fin m → Out))
  change ((PMF.uniformOfFintype (Fin n → Fin m → Out)).bind fun initOuts =>
      (PMF.uniformOfFintype (Info → Out)).bind fun f =>
        suffix (f (spec.chainTag i)) (Function.update initOuts i fun j => f (spec.exportTag i j))) =
    (PMF.uniformOfFintype (Fin n → Fin m → Out)).bind fun initOuts =>
      (PMF.uniformOfFintype Out).bind fun nextSalt => suffix nextSalt initOuts
  simp only [hstep]
  pmf_hoist (PMF.uniformOfFintype Out)
  pmf_swap with nextSalt
  pmf_hoist (PMF.uniformOfFintype (Fin m → Out))
  exact (PMF.bind_uniformOfFintype_update i (suffix nextSalt)).symm

private theorem hybridGame_step_le (hTags : spec.StageTagsInjective) (i : Fin n) :
    Game.advantage (hybridGame kdf spec D i.val) (hybridGame kdf spec D (i.val + 1)) ≤
      extractStageAdv kdf spec D i + expandStageAdv kdf spec D i := by
  refine (Game.advantage_triangle _ (hybridMidGame kdf spec D i) _).trans ?_
  refine add_le_add ?_ ?_
  · unfold extractStageAdv
    cases hmode : spec.mode i with
    | first =>
      rw [dualPRFFirstAdv, PRF.advantage,
        eval_realExperiment_extractFirstReduction kdf spec D i hmode,
        eval_idealExperiment_extractFirstReduction kdf spec D i]
    | second =>
      rw [dualPRFSecondAdv, PRF.advantage,
        eval_realExperiment_extractSecondReduction kdf spec D i hmode,
        eval_idealExperiment_extractSecondReduction kdf spec D i]
  · rw [expandStageAdv, PRF.advantage,
      eval_realExperiment_expandReduction kdf spec D i,
      eval_idealExperiment_expandReduction kdf spec D i (hTags i)]

/-- **Multi-stage key-schedule pseudorandomness (per-stage sum bound)**: for any
`ExtractAndExpand` scheme and `n`-stage `KeyScheduleSpec` with stage-wise injective domain tags
(`spec.StageTagsInjective`), the distinguishing advantage between the real multi-stage key
schedule and independent uniform stage keys is at most the sum over all `n` stages of the
explicit per-stage 1-query `Extract` Dual-PRF reduction advantage (`extractStageAdv`) plus the
explicit per-stage `(m + 1)`-query `Expand` PRF reduction advantage (`expandStageAdv`). This is a
concrete finite reduction bounding advantage by the explicit reductions
`extractFirstReduction`, `extractSecondReduction`, and `expandReduction`, without modeling
running time. -/
theorem keySchedule_advantage_le_sum (hTags : spec.StageTagsInjective) :
    Game.advantage (keyScheduleRealGame kdf spec D) (keyScheduleIdealGame D) ≤
      ∑ i : Fin n, (extractStageAdv kdf spec D i + expandStageAdv kdf spec D i) := by
  rw [← hybridGame_zero kdf spec D, ← hybridGame_n kdf spec D]
  refine (Game.advantage_hybrid_le_sum (fun k => hybridGame kdf spec D k) n).trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => hybridGame_step_le kdf spec D hTags i

/-- **Multi-stage key-schedule pseudorandomness (asymmetric Dual-PRF concrete reduction bound)**:
unconditionally bounds the multi-stage distinguishing advantage by charging each Dual-PRF
direction's worst explicit 1-query stage reduction (`Finset.sup`) only on the stages that invoke
that mode, plus `n` times the worst explicit `(m + 1)`-query `Expand` stage reduction. This is a
concrete finite reduction bounding advantage by the explicit reductions `extractFirstReduction`,
`extractSecondReduction`, and `expandReduction`, without modeling running time. -/
theorem keySchedule_advantage_le_count_mul (hTags : spec.StageTagsInjective) :
    Game.advantage (keyScheduleRealGame kdf spec D) (keyScheduleIdealGame D) ≤
      ((Finset.univ.filter fun i : Fin n => spec.mode i = .first).card : ℝ≥0) *
        ((Finset.univ.filter fun i : Fin n => spec.mode i = .first).sup
          (extractStageAdv kdf spec D)) +
      ((Finset.univ.filter fun i : Fin n => spec.mode i = .second).card : ℝ≥0) *
        ((Finset.univ.filter fun i : Fin n => spec.mode i = .second).sup
          (extractStageAdv kdf spec D)) +
      (n : ℝ≥0) * (Finset.univ.sup (expandStageAdv kdf spec D)) := by
  refine (keySchedule_advantage_le_sum kdf spec D hTags).trans ?_
  rw [Finset.sum_add_distrib]
  have hcomp :
      Finset.univ.filter (fun i : Fin n => ¬ spec.mode i = .first) =
        Finset.univ.filter (fun i : Fin n => spec.mode i = .second) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases spec.mode i <;> decide
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin n => spec.mode i = .first) (fun i => extractStageAdv kdf spec D i)).symm
  rw [hcomp] at hsplit
  refine add_le_add ?_ ?_
  · rw [hsplit]
    refine add_le_add ?_ ?_
    · exact (Finset.sum_le_sum
        (g := fun _ =>
          (Finset.univ.filter fun i : Fin n => spec.mode i = .first).sup
            (extractStageAdv kdf spec D))
        fun i hi => Finset.le_sup (f := extractStageAdv kdf spec D) hi).trans_eq
        (by simp only [Finset.sum_const, nsmul_eq_mul])
    · exact (Finset.sum_le_sum
        (g := fun _ =>
          (Finset.univ.filter fun i : Fin n => spec.mode i = .second).sup
            (extractStageAdv kdf spec D))
        fun i hi => Finset.le_sup (f := extractStageAdv kdf spec D) hi).trans_eq
        (by simp only [Finset.sum_const, nsmul_eq_mul])
  · exact (Finset.sum_le_sum (g := fun _ => Finset.univ.sup (expandStageAdv kdf spec D))
      fun i hi => Finset.le_sup (f := expandStageAdv kdf spec D) hi).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- **Multi-stage key-schedule pseudorandomness (uniform `n * (sup_ext + sup_exp)` concrete
reduction bound)**: unconditionally bounds an `n`-stage injective-tag schedule by `n` times the
sum of the maximum explicit 1-query `Extract` stage advantage and the maximum explicit `(m + 1)`-
query `Expand` stage advantage. This is a concrete finite reduction bounding advantage by the
explicit reductions `extractFirstReduction`, `extractSecondReduction`, and `expandReduction`,
without modeling running time. -/
theorem keySchedule_advantage_le_mul (hTags : spec.StageTagsInjective) :
    Game.advantage (keyScheduleRealGame kdf spec D) (keyScheduleIdealGame D) ≤
      (n : ℝ≥0) *
        (Finset.univ.sup (extractStageAdv kdf spec D) +
          Finset.univ.sup (expandStageAdv kdf spec D)) := by
  refine (keySchedule_advantage_le_sum kdf spec D hTags).trans ?_
  refine (Finset.sum_le_sum
    (g := fun _ =>
      Finset.univ.sup (extractStageAdv kdf spec D) +
        Finset.univ.sup (expandStageAdv kdf spec D))
    fun i hi => add_le_add (Finset.le_sup (f := extractStageAdv kdf spec D) hi)
      (Finset.le_sup (f := expandStageAdv kdf spec D) hi)).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

end HybridProofs

/-- Build a `KeyScheduleSpec` over `BoundedBytes maxLen` from stage-valid `DomainTag` families. -/
@[expose] def mkDomainTagScheduleSpec {Out IKM : Type} {n m maxLen : ℕ}
    (initSalt : Out) (mode : Fin n → DualPRFMode) (fixedIkm : Fin n → IKM)
    (exportTag : Fin n → Fin m → DomainTag) (chainTag : Fin n → DomainTag)
    (hexpValid : ∀ i j, (exportTag i j).Valid) (hchainValid : ∀ i, (chainTag i).Valid)
    (hexpLen : ∀ i j, (exportTag i j).encodedLength ≤ maxLen)
    (hchainLen : ∀ i, (chainTag i).encodedLength ≤ maxLen) :
    KeyScheduleSpec Out IKM (BoundedBytes maxLen) n m where
  initSalt := initSalt
  mode := mode
  fixedIkm := fixedIkm
  exportTag := fun i j =>
    encodeDomainTagBounded maxLen (exportTag i j) (hexpValid i j) (hexpLen i j)
  chainTag := fun i =>
    encodeDomainTagBounded maxLen (chainTag i) (hchainValid i) (hchainLen i)

/-- **Concrete HMAC-SHA256 multi-stage key-schedule instantiation (per-stage sum bound)**: pairs
`hmacSHA256ExtractFixed` over 32-byte keys with any expander
`expand : FixedBytes 32 → BoundedBytes maxLen → FixedBytes 32` and valid stage-distinct
`DomainTag`s. This is a concrete finite reduction bounding advantage by the explicit 1-query and
`(m + 1)`-query reductions (`extractFirstReduction`, `extractSecondReduction`, `expandReduction`),
without modeling running time. -/
theorem hmacSHA256KeySchedule_advantage_le_sum {n m maxLen : ℕ}
    (expand : FixedBytes 32 → BoundedBytes maxLen → FixedBytes 32)
    (initSalt : FixedBytes 32) (mode : Fin n → DualPRFMode)
    (fixedIkm : Fin n → FixedBytes 32)
    (exportTag : Fin n → Fin m → DomainTag) (chainTag : Fin n → DomainTag)
    (hexpValid : ∀ i j, (exportTag i j).Valid) (hchainValid : ∀ i, (chainTag i).Valid)
    (hexpLen : ∀ i j, (exportTag i j).encodedLength ≤ maxLen)
    (hchainLen : ∀ i, (chainTag i).encodedLength ≤ maxLen)
    (hexpInj : ∀ i, Function.Injective (exportTag i))
    (hdisj : ∀ i j, exportTag i j ≠ chainTag i)
    (D : (Fin n → Fin m → FixedBytes 32) → ProbComp Bool) :
    let kdf := mkHMACSHA256FixedExtractAndExpand (saltLen := 32) (ikmLen := 32) expand
    let spec := mkDomainTagScheduleSpec initSalt mode fixedIkm exportTag chainTag
      hexpValid hchainValid hexpLen hchainLen
    Game.advantage (keyScheduleRealGame kdf spec D) (keyScheduleIdealGame D) ≤
      ∑ i : Fin n, (extractStageAdv kdf spec D i + expandStageAdv kdf spec D i) :=
  keySchedule_advantage_le_sum _ _ D
    (KeyScheduleSpec.stageTagsInjective_of_domainTags initSalt mode fixedIkm exportTag chainTag
      hexpValid hchainValid hexpLen hchainLen hexpInj hdisj)

/-- **Concrete HMAC-SHA256 multi-stage key-schedule instantiation (uniform `n`-stage sup bound)**:
pairs `hmacSHA256ExtractFixed` over 32-byte keys with any expander
`expand : FixedBytes 32 → BoundedBytes maxLen → FixedBytes 32` and valid stage-distinct
`DomainTag`s. This is a concrete finite reduction bounding advantage by the explicit 1-query and
`(m + 1)`-query reductions (`extractFirstReduction`, `extractSecondReduction`, `expandReduction`),
without modeling running time. -/
theorem hmacSHA256KeySchedule_advantage_le_mul {n m maxLen : ℕ}
    (expand : FixedBytes 32 → BoundedBytes maxLen → FixedBytes 32)
    (initSalt : FixedBytes 32) (mode : Fin n → DualPRFMode)
    (fixedIkm : Fin n → FixedBytes 32)
    (exportTag : Fin n → Fin m → DomainTag) (chainTag : Fin n → DomainTag)
    (hexpValid : ∀ i j, (exportTag i j).Valid) (hchainValid : ∀ i, (chainTag i).Valid)
    (hexpLen : ∀ i j, (exportTag i j).encodedLength ≤ maxLen)
    (hchainLen : ∀ i, (chainTag i).encodedLength ≤ maxLen)
    (hexpInj : ∀ i, Function.Injective (exportTag i))
    (hdisj : ∀ i j, exportTag i j ≠ chainTag i)
    (D : (Fin n → Fin m → FixedBytes 32) → ProbComp Bool) :
    let kdf := mkHMACSHA256FixedExtractAndExpand (saltLen := 32) (ikmLen := 32) expand
    let spec := mkDomainTagScheduleSpec initSalt mode fixedIkm exportTag chainTag
      hexpValid hchainValid hexpLen hchainLen
    Game.advantage (keyScheduleRealGame kdf spec D) (keyScheduleIdealGame D) ≤
      (n : ℝ≥0) *
        (Finset.univ.sup (extractStageAdv kdf spec D) +
          Finset.univ.sup (expandStageAdv kdf spec D)) :=
  keySchedule_advantage_le_mul _ _ D
    (KeyScheduleSpec.stageTagsInjective_of_domainTags initSalt mode fixedIkm exportTag chainTag
      hexpValid hchainValid hexpLen hchainLen hexpInj hdisj)

/-! ## 5. Negative Domain-Collision Attack Witnesses and Non-Vacuity -/

/-- Unframed concatenation `tag.protocol ++ tag.label` without length prefixes. -/
@[expose] def naiveDomainConcat (tag : DomainTag) : List Byte :=
  tag.protocol ++ tag.label

/-- Defining equation for `naiveDomainConcat`. -/
@[simp, scoped grind =] theorem naiveDomainConcat_eq (tag : DomainTag) :
    naiveDomainConcat tag = tag.protocol ++ tag.label := rfl

/-- First witness tag for naive-concatenation collision: protocol `"a"`, label `"bc"`. -/
@[expose] def collidingTagA : DomainTag := ⟨[0x61], 0, [0x62, 0x63], []⟩

/-- Second witness tag for naive-concatenation collision: protocol `"ab"`, label `"c"`. -/
@[expose] def collidingTagB : DomainTag := ⟨[0x61, 0x62], 0, [0x63], []⟩

/-- The two witness `DomainTag`s are distinct. -/
theorem collidingTagA_ne_collidingTagB : collidingTagA ≠ collidingTagB := by decide

/-- `collidingTagA` is valid. -/
theorem collidingTagA_valid : collidingTagA.Valid := by decide

/-- `collidingTagB` is valid. -/
theorem collidingTagB_valid : collidingTagB.Valid := by decide

/-- Naive unframed concatenation collides `collidingTagA` (`"a" || "bc"`) and `collidingTagB`
(`"ab" || "c"`) to the exact same byte string `"abc"`. -/
theorem naiveDomainConcat_collision :
    naiveDomainConcat collidingTagA = naiveDomainConcat collidingTagB := by
  rw [naiveDomainConcat_eq, naiveDomainConcat_eq]
  rfl

/-- In contrast to `naiveDomainConcat`, length-prefixed `encodeDomainTag` separates `collidingTagA`
and `collidingTagB`. -/
theorem encodeDomainTag_collidingTags_ne :
    encodeDomainTag collidingTagA ≠ encodeDomainTag collidingTagB := by
  intro heq
  have hbytes :
      labeledExpandInput collidingTagA collidingTagA_valid =
        labeledExpandInput collidingTagB collidingTagB_valid := by
    apply Option.some.inj
    rw [labeledExpandInput_eq, labeledExpandInput_eq, some_encodeDomainTagBytes,
      some_encodeDomainTagBytes, heq]
  exact collidingTagA_ne_collidingTagB
    (labeledExpand_input_injective collidingTagA_valid collidingTagB_valid hbytes)

/-- A 1-stage, 2-export key-schedule specification whose two exported labels use unframed
`naiveDomainConcat` on `collidingTagA` and `collidingTagB`, causing an exact domain collision. -/
@[expose] def collidingScheduleSpec {Out IKM : Type} (initSalt : Out) (fixedIkm : IKM)
    (mode0 : DualPRFMode) : KeyScheduleSpec Out IKM (BoundedBytes 4) 1 2 where
  initSalt := initSalt
  mode := fun _ => mode0
  fixedIkm := fun _ => fixedIkm
  exportTag := fun _ j =>
    match j with
    | ⟨0, _⟩ => ⟨naiveDomainConcat collidingTagA, by decide⟩
    | ⟨1, _⟩ => ⟨naiveDomainConcat collidingTagB, by decide⟩
  chainTag := fun _ => ⟨[0x64], by decide⟩

/-- Explicit adversary predicting the second exported key from the first by testing equality
`outs 0 0 = outs 0 1`. -/
@[expose] def collidingKeyDistinguisher {Out : Type} [DecidableEq Out]
    (outs : Fin 1 → Fin 2 → Out) : ProbComp Bool :=
  pure (decide (outs 0 0 = outs 0 1))

section NegativeWitnesses

variable {Out IKM PRK Info : Type}
variable [Fintype Out] [Nonempty Out] [DecidableEq Out]
variable [Fintype IKM] [Nonempty IKM]

omit [Fintype IKM] [Nonempty IKM] in
private theorem succProbability_uniform_prod_eq_fn (g : Out → Out) :
    Game.succProbability
        ((PMF.uniformOfFintype (Out × Out)).map (fun p => decide (p.2 = g p.1))) =
      (Fintype.card Out : ℝ≥0)⁻¹ := by
  have hmass :
      ((PMF.uniformOfFintype (Out × Out)).map (fun p => decide (p.2 = g p.1))) true =
        (Fintype.card Out : ENNReal)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    dsimp only
    trans ∑ _a : Out, ((Fintype.card Out : ENNReal) * (Fintype.card Out : ENNReal))⁻¹
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (g a)]
      · simp only [decide_true, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_prod,
          Nat.cast_mul]
      · intro b _ hne
        simp only [hne, decide_false, Bool.true_eq_false, ↓reduceIte]
      · intro hmem
        exact (hmem (Finset.mem_univ (g a))).elim
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _),
        one_mul]
  rw [Game.succProbability, hmass, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

section IntraStageCollision

variable (kdf : ExtractAndExpand Out IKM PRK (BoundedBytes 4) Out)
variable (initSalt : Out) (fixedIkm : IKM) (mode0 : DualPRFMode)

private theorem eval_keyScheduleRealGame_colliding :
    keyScheduleRealGame kdf (collidingScheduleSpec initSalt fixedIkm mode0)
      collidingKeyDistinguisher = PMF.pure true := by
  have htagEq :
      (⟨naiveDomainConcat collidingTagA, by decide⟩ : BoundedBytes 4) =
        ⟨naiveDomainConcat collidingTagB, by decide⟩ :=
    BoundedBytes.ext naiveDomainConcat_collision
  have h0 : (⟨0, by decide⟩ : Fin 1) = (0 : Fin 1) := rfl
  cases mode0 <;>
    simp only [keyScheduleRealGame, keyScheduleRealExperiment, keyScheduleRealOutputs,
      runRealStages, show (0 : ℕ) < 1 by decide, ↓reduceDIte, collidingScheduleSpec,
      collidingKeyDistinguisher, h0, Function.update_self, htagEq, decide_true, pmf_norm,
      PMF.bind_const]

omit [Fintype IKM] [Nonempty IKM] in
private theorem succProbability_keyScheduleIdealGame_colliding :
    Game.succProbability (keyScheduleIdealGame (n := 1) (m := 2)
      (collidingKeyDistinguisher (Out := Out))) = (Fintype.card Out : ℝ≥0)⁻¹ := by
  let e : (Fin 1 → Fin 2 → Out) ≃ Out × Out :=
    { toFun := fun f => (f 0 1, f 0 0)
      invFun := fun p _ j => match j with | ⟨0, _⟩ => p.2 | ⟨1, _⟩ => p.1
      left_inv := fun f => by
        funext i j
        fin_cases i
        fin_cases j <;> rfl
      right_inv := fun _ => rfl }
  have hlaw :
      keyScheduleIdealGame (n := 1) (m := 2) (collidingKeyDistinguisher (Out := Out)) =
        (PMF.uniformOfFintype (Out × Out)).map (fun p => decide (p.2 = p.1)) := by
    simp only [keyScheduleIdealGame, keyScheduleIdealExperiment, collidingKeyDistinguisher,
      pmf_norm, ProbComp.eval_uniform]
    rw [PMF.map]
    relabel_uniform e
  rw [hlaw]
  exact succProbability_uniform_prod_eq_fn (Out := Out) id

/-- **Negative domain-collision attack witness (exact key-prediction advantage `= 1`)**: when a
schedule uses unframed `naiveDomainConcat` on `collidingTagA` (`"a" || "bc"`) and `collidingTagB`
(`"ab" || "c"`), `collidingKeyDistinguisher` predicts the second exported key from the first with
probability `1` (`Game.advantage ... (PMF.pure false) = 1`) for *every* `ExtractAndExpand` scheme
and every keying mode. -/
theorem collidingDomainTag_keySchedule_advantage_one :
    Game.advantage
        (keyScheduleRealGame kdf (collidingScheduleSpec initSalt fixedIkm mode0)
          collidingKeyDistinguisher)
        (PMF.pure false) = 1 := by
  rw [eval_keyScheduleRealGame_colliding, Game.advantage_pure_false, Game.succProbability,
    PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- **Negative domain-collision attack witness (tight distinguishing advantage against ideal
independent uniform keys)**: for every `ExtractAndExpand` scheme, the colliding unframed schedule
is distinguished from independent uniform keys with exact advantage
`1 - (Fintype.card Out : ℝ≥0)⁻¹`. -/
theorem collidingDomainTag_keySchedule_distinguishing_advantage :
    Game.advantage
        (keyScheduleRealGame kdf (collidingScheduleSpec initSalt fixedIkm mode0)
          collidingKeyDistinguisher)
        (keyScheduleIdealGame (collidingKeyDistinguisher (Out := Out))) =
      1 - (Fintype.card Out : ℝ≥0)⁻¹ := by
  rw [eval_keyScheduleRealGame_colliding, Game.advantage_pure_true_left, Game.failProbability_eq,
    succProbability_keyScheduleIdealGame_colliding]

/-- Whenever `2 ≤ Fintype.card Out`, the unframed domain-collision distinguisher achieves
distinguishing advantage at least `1 / 2` against independent uniform keys. -/
theorem collidingDomainTag_keySchedule_advantage_ge_half (hcard : 2 ≤ Fintype.card Out) :
    (1 : ℝ≥0) / 2 ≤
      Game.advantage
        (keyScheduleRealGame kdf (collidingScheduleSpec initSalt fixedIkm mode0)
          collidingKeyDistinguisher)
        (keyScheduleIdealGame (collidingKeyDistinguisher (Out := Out))) := by
  rw [collidingDomainTag_keySchedule_distinguishing_advantage]
  have hinv : (Fintype.card Out : ℝ≥0)⁻¹ ≤ (2 : ℝ≥0)⁻¹ := by
    refine inv_anti₀ (by norm_num) ?_
    exact_mod_cast hcard
  have hle1 : (Fintype.card Out : ℝ≥0)⁻¹ ≤ 1 := hinv.trans (by norm_num)
  rw [← NNReal.coe_le_coe, NNReal.coe_sub hle1, NNReal.coe_one, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, NNReal.coe_inv, NNReal.coe_natCast]
  have hinvR : ((Fintype.card Out : ℝ)⁻¹) ≤ 1 / 2 := by
    simpa only [one_div] using (show ((Fintype.card Out : ℝ)⁻¹) ≤ (2 : ℝ)⁻¹ from by
      exact_mod_cast hinv)
  linarith

end IntraStageCollision

/-- A 2-stage, 1-export schedule whose stage-`0` export tag collides with its stage-`0` chaining
salt tag (with stage `1` in `.first` salt-keyed mode), leaking stage `1`'s salt directly as
stage `0`'s exported key. -/
@[expose] def collidingChainScheduleSpec (initSalt : Out)
    (fixedIkm₀ fixedIkm₁ : IKM) (mode0 : DualPRFMode) (sharedTag stage1Export stage1Chain : Info) :
    KeyScheduleSpec Out IKM Info 2 1 where
  initSalt := initSalt
  mode := fun i => match i with | ⟨0, _⟩ => mode0 | ⟨1, _⟩ => .first
  fixedIkm := fun i => match i with | ⟨0, _⟩ => fixedIkm₀ | ⟨1, _⟩ => fixedIkm₁
  exportTag := fun i _ => match i with | ⟨0, _⟩ => sharedTag | ⟨1, _⟩ => stage1Export
  chainTag := fun i => match i with | ⟨0, _⟩ => sharedTag | ⟨1, _⟩ => stage1Chain

/-- Cross-stage key-recovery adversary predicting stage `1`'s exported key from stage `0`'s
exported key when `exportTag 0 0 = chainTag 0`. -/
@[expose] def collidingChainDistinguisher (kdf : ExtractAndExpand Out IKM PRK Info Out)
    (fixedIkm₁ : IKM) (stage1Export : Info) (outs : Fin 2 → Fin 1 → Out) : ProbComp Bool :=
  pure (decide (outs 1 0 = kdf.derive (outs 0 0) fixedIkm₁ stage1Export))

private theorem eval_keyScheduleRealGame_collidingChain
    (kdf : ExtractAndExpand Out IKM PRK Info Out)
    (initSalt : Out) (fixedIkm₀ fixedIkm₁ : IKM) (mode0 : DualPRFMode)
    (sharedTag stage1Export stage1Chain : Info) :
    keyScheduleRealGame kdf
        (collidingChainScheduleSpec initSalt fixedIkm₀ fixedIkm₁ mode0
          sharedTag stage1Export stage1Chain)
        (collidingChainDistinguisher kdf fixedIkm₁ stage1Export) =
      PMF.pure true := by
  have h0 : (⟨0, by decide⟩ : Fin 2) = (0 : Fin 2) := rfl
  have h1 : (⟨0 + 1, by decide⟩ : Fin 2) = (1 : Fin 2) := rfl
  have hne : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  cases mode0 <;>
    simp only [keyScheduleRealGame, keyScheduleRealExperiment, keyScheduleRealOutputs,
      runRealStages, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceDIte,
      collidingChainScheduleSpec, collidingChainDistinguisher, ExtractAndExpand.derive_eq,
      h0, h1, Function.update_self, Function.update_of_ne hne, decide_true, pmf_norm,
      PMF.bind_const]

/-- **Cross-stage chain/export collision witness (exact key-prediction advantage `= 1`)**: if stage
`0`'s exported key tag collides with stage `0`'s chaining-salt tag (`sharedTag`) and stage `1` is
salt-keyed, an adversary deterministically derives stage `1`'s exported key from stage `0`'s
exported key with probability `1`. -/
theorem collidingChainTag_keySchedule_advantage_one
    (kdf : ExtractAndExpand Out IKM PRK Info Out)
    (initSalt : Out) (fixedIkm₀ fixedIkm₁ : IKM) (mode0 : DualPRFMode)
    (sharedTag stage1Export stage1Chain : Info) :
    Game.advantage
        (keyScheduleRealGame kdf
          (collidingChainScheduleSpec initSalt fixedIkm₀ fixedIkm₁ mode0
            sharedTag stage1Export stage1Chain)
          (collidingChainDistinguisher kdf fixedIkm₁ stage1Export))
        (PMF.pure false) = 1 := by
  rw [eval_keyScheduleRealGame_collidingChain, Game.advantage_pure_false, Game.succProbability,
    PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- **Cross-stage chain/export collision witness (tight distinguishing advantage against ideal
independent uniform keys)**: for every `ExtractAndExpand` scheme, the colliding 2-stage
chain/export schedule is distinguished from independent uniform keys with exact advantage
`1 - (Fintype.card Out : ℝ≥0)⁻¹`. -/
theorem collidingChainTag_keySchedule_distinguishing_advantage
    (kdf : ExtractAndExpand Out IKM PRK Info Out)
    (initSalt : Out) (fixedIkm₀ fixedIkm₁ : IKM) (mode0 : DualPRFMode)
    (sharedTag stage1Export stage1Chain : Info) :
    Game.advantage
        (keyScheduleRealGame kdf
          (collidingChainScheduleSpec initSalt fixedIkm₀ fixedIkm₁ mode0
            sharedTag stage1Export stage1Chain)
          (collidingChainDistinguisher kdf fixedIkm₁ stage1Export))
        (keyScheduleIdealGame (collidingChainDistinguisher kdf fixedIkm₁ stage1Export)) =
      1 - (Fintype.card Out : ℝ≥0)⁻¹ := by
  let e : (Fin 2 → Fin 1 → Out) ≃ Out × Out :=
    { toFun := fun f => (f 0 0, f 1 0)
      invFun := fun p i _ => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      left_inv := fun f => by
        funext i j
        fin_cases i
        · fin_cases j
          rfl
        · fin_cases j
          rfl
      right_inv := fun _ => rfl }
  have hlaw :
      keyScheduleIdealGame (collidingChainDistinguisher kdf fixedIkm₁ stage1Export) =
        (PMF.uniformOfFintype (Out × Out)).map
          (fun p => decide (p.2 = kdf.derive p.1 fixedIkm₁ stage1Export)) := by
    simp only [keyScheduleIdealGame, keyScheduleIdealExperiment, collidingChainDistinguisher,
      pmf_norm, ProbComp.eval_uniform]
    rw [PMF.map]
    relabel_uniform e
  rw [eval_keyScheduleRealGame_collidingChain, Game.advantage_pure_true_left,
    Game.failProbability_eq, hlaw]
  exact congrArg (1 - ·)
    (succProbability_uniform_prod_eq_fn (Out := Out) (fun x => kdf.derive x fixedIkm₁ stage1Export))

end NegativeWitnesses

/-! ### Checked Concrete Non-Vacuity Witnesses -/

private example :
    let tagTls0 : DomainTag := ⟨[0x74, 0x6c, 0x73], 0, [0x6b, 0x65, 0x79], [0x01]⟩
    let tagTls1 : DomainTag := ⟨[0x74, 0x6c, 0x73], 1, [0x6b, 0x65, 0x79], [0x01]⟩
    let tagHpke0 : DomainTag := ⟨[0x68, 0x70, 0x6b], 0, [0x6b, 0x65, 0x79], [0x01]⟩
    labeledExpandInput tagTls0 (by decide) ≠ labeledExpandInput tagTls1 (by decide) ∧
    labeledExpandInput tagTls0 (by decide) ≠ labeledExpandInput tagHpke0 (by decide) ∧
    decodeDomainTag (encodeDomainTagBytes tagTls0 (by decide)) = some tagTls0 :=
  ⟨labeledExpandInput_ne_of_ne (by decide) (by decide) (by decide),
    labeledExpandInput_ne_of_ne (by decide) (by decide) (by decide),
    decodeDomainTag_encodeDomainTagBytes _ (by decide)⟩

private example (salt ikm : FixedBytes 32) (msg : List Byte) :
    hmacSHA256Extract [] msg = hmacSHA256Extract (List.replicate 32 0) msg ∧
    hmacSHA256ExtractFixed salt ikm = HMAC.hmacSHA256 salt.toList ikm.toList :=
  ⟨hmacSHA256Extract_nil_eq_zeros msg, hmacSHA256ExtractFixed_eq salt ikm⟩

private example (F : Byte → Byte → Byte) (adv : PRF.Adversary Byte Byte) :
    dualPRFSecondAdv (flipArgs F) adv = dualPRFFirstAdv F adv ∧
    dualPRFSecondAdv F adv ≤ 1 :=
  ⟨dualPRFSecondAdv_flip F adv, dualPRFSecondAdv_le_one F adv⟩

private example (kdf : ExtractAndExpand Byte Byte Byte (BoundedBytes 4) Byte)
    (initSalt fixedIkm : Byte) (mode0 : DualPRFMode) :
    Game.advantage
        (keyScheduleRealGame kdf (collidingScheduleSpec initSalt fixedIkm mode0)
          collidingKeyDistinguisher)
        (keyScheduleIdealGame (collidingKeyDistinguisher (Out := Byte))) = 255 / 256 := by
  rw [collidingDomainTag_keySchedule_distinguishing_advantage]
  have hcard : Fintype.card Byte = 256 := by
    simp only [Byte, Fintype.card_fin]
  rw [hcard]
  have hle : (((256 : ℕ) : ℝ≥0)⁻¹) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  apply NNReal.eq
  rw [NNReal.coe_sub hle]
  norm_num

/-- Hypothesis-free concrete 2-stage mixed `.second`/`.first` HMAC-SHA256 instantiation of
`hmacSHA256KeySchedule_advantage_le_mul` with valid stage-distinct `DomainTag`s and explicit
1-query / 2-query bounds on all stage reductions. -/
private example :
    let expand : FixedBytes 32 → BoundedBytes 20 → FixedBytes 32 :=
      fun prk info => HMAC.hmacSHA256 prk.toList (info.bytes ++ [1])
    let initSalt : FixedBytes 32 := fun _ => 0
    let mode : Fin 2 → DualPRFMode := fun i => match i with | ⟨0, _⟩ => .second | ⟨1, _⟩ => .first
    let fixedIkm : Fin 2 → FixedBytes 32 := fun _ _ => 0
    let expTag : Fin 2 → Fin 1 → DomainTag := fun i _ =>
      ⟨[0x74, 0x6c, 0x73], i.val, [0x6b, 0x65, 0x79], []⟩
    let chTag : Fin 2 → DomainTag := fun i => ⟨[0x74, 0x6c, 0x73], i.val, [0x64, 0x65, 0x72], []⟩
    let kdf := mkHMACSHA256FixedExtractAndExpand (saltLen := 32) (ikmLen := 32) expand
    let spec := mkDomainTagScheduleSpec initSalt mode fixedIkm expTag chTag
      (fun i j => by fin_cases i <;> fin_cases j <;> decide) (fun i => by fin_cases i <;> decide)
      (fun i j => by fin_cases i <;> fin_cases j <;> decide) (fun i => by fin_cases i <;> decide)
    let D : (Fin 2 → Fin 1 → FixedBytes 32) → ProbComp Bool := fun _ => ProbComp.uniform Bool
    Game.advantage (keyScheduleRealGame kdf spec D) (keyScheduleIdealGame D) ≤
      (2 : ℝ≥0) *
        (Finset.univ.sup (extractStageAdv kdf spec D) +
          Finset.univ.sup (expandStageAdv kdf spec D)) ∧
    (extractSecondReduction kdf spec D 0).IsQueryBounded 1 ∧
    (extractFirstReduction kdf spec D 1).IsQueryBounded 1 ∧
    (expandReduction kdf spec D 0).IsQueryBounded 2 ∧
    (expandReduction kdf spec D 1).IsQueryBounded 2 := by
  intro expand initSalt mode fixedIkm expTag chTag kdf spec D
  refine ⟨?_,
    isQueryBounded_extractSecondReduction kdf spec D 0,
    isQueryBounded_extractFirstReduction kdf spec D 1,
    isQueryBounded_expandReduction kdf spec D 0,
    isQueryBounded_expandReduction kdf spec D 1⟩
  exact hmacSHA256KeySchedule_advantage_le_mul expand initSalt mode fixedIkm expTag chTag
    (fun i j => by fin_cases i <;> fin_cases j <;> decide) (fun i => by fin_cases i <;> decide)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide) (fun i => by fin_cases i <;> decide)
    (fun i j₁ j₂ _ => Subsingleton.elim j₁ j₂)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide) D

/-- Hypothesis-free unconditional 2-stage information-theoretic non-vacuity witness: for every
distinguisher `D`, every stage's `Extract` and `Expand` reduction advantage vanishes identically
and the multi-stage schedule achieves exact distinguishing advantage `0 < 1`. -/
private example (D : (Fin 2 → Fin 1 → Bool) → ProbComp Bool) :
    let kdf : ExtractAndExpand Bool (Fin 4 → Bool) (Fin 4 → Bool) (Fin 4) Bool :=
      ⟨fun _ ikm => ikm, fun f x => f x⟩
    let spec : KeyScheduleSpec Bool (Fin 4 → Bool) (Fin 4) 2 1 :=
      { initSalt := false
        mode := fun _ => .second
        fixedIkm := fun _ _ => false
        exportTag := fun i _ => ⟨2 * i.val, by omega⟩
        chainTag := fun i => ⟨2 * i.val + 1, by omega⟩ }
    (∀ i : Fin 2, extractStageAdv kdf spec D i = 0) ∧
    (∀ i : Fin 2, expandStageAdv kdf spec D i = 0) ∧
    Game.advantage (keyScheduleRealGame kdf spec D) (keyScheduleIdealGame D) = 0 ∧
    Game.advantage (keyScheduleRealGame kdf spec D) (keyScheduleIdealGame D) < 1 := by
  intro kdf spec
  have hExt : ∀ i : Fin 2, extractStageAdv kdf spec D i = 0 := by
    intro i
    simp only [extractStageAdv, spec, dualPRFSecondAdv, PRF.advantage]
    rw [eval_realExperiment_extractSecondReduction kdf spec D i rfl,
      eval_idealExperiment_extractSecondReduction kdf spec D i]
    have hsub : 2 - i.val = (2 - (i.val + 1)) + 1 := by omega
    have hgame : hybridGame kdf spec D i.val = hybridMidGame kdf spec D i := by
      simp only [hybridGame, hybridMidGame, hsub, runRealStages, i.isLt, ↓reduceDIte, spec, kdf,
        pmf_norm, ProbComp.eval_uniform, PMF.bind_const]
    rw [hgame, Game.advantage_self]
  have hExp : ∀ i : Fin 2, expandStageAdv kdf spec D i = 0 := by
    intro i
    exact Game.advantage_self _
  have hTags : spec.StageTagsInjective := by
    rw [KeyScheduleSpec.stageTagsInjective_iff]
    refine ⟨fun _ j₁ j₂ _ => Subsingleton.elim j₁ j₂, fun i _ heq => ?_⟩
    have hval := congrArg Fin.val heq
    dsimp only [spec] at hval
    omega
  have hle : Game.advantage (keyScheduleRealGame kdf spec D) (keyScheduleIdealGame D) ≤ 0 := by
    have hmul := keySchedule_advantage_le_mul kdf spec D hTags
    have hsupExt : Finset.univ.sup (extractStageAdv kdf spec D) = 0 := by
      rw [← bot_eq_zero, Finset.sup_eq_bot_iff]
      intro i _
      exact hExt i
    have hsupExp : Finset.univ.sup (expandStageAdv kdf spec D) = 0 := by
      rw [← bot_eq_zero, Finset.sup_eq_bot_iff]
      intro i _
      exact hExp i
    rw [hsupExt, hsupExp, add_zero, mul_zero] at hmul
    exact hmul
  have hzero : Game.advantage (keyScheduleRealGame kdf spec D) (keyScheduleIdealGame D) = 0 :=
    le_antisymm hle zero_le
  refine ⟨hExt, hExp, hzero, ?_⟩
  rw [hzero]
  exact zero_lt_one

end Cslib.Crypto.KDF
