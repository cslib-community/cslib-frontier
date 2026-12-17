/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# RFC 9497 Byte-Level Wire Framing, Domain Separation, and Ciphersuite Parameters

This module formalizes the exact octet-level wire encoding, length-prefixed framing,
domain-separation tags, hash transcript layouts, and IANA-registered ciphersuite parameter records
of IETF RFC 9497 (*Oblivious Pseudorandom Functions (OPRFs) Using Prime-Order Groups*, Davidson,
Faz-Hernandez, Sullivan, and Wood, December 2023; locator not verified).

1. **Big-endian octet codecs (`i2osp`, `os2ip`):** Exact `Option`-returning `I2OSP` (rejecting
   `n ≥ 256 ^ len` with `none`, matching [RFC8017], Section 4.1, and RFC 9497, locator not
   verified) and `OS2IP` ([RFC8017], Section 4.2) on `List UInt8`. Unlike
   `Cslib.Crypto.natToFixedBytesBE` (which truncates modulo `2 ^ (8 * n)` into `FixedBytes n`),
   `i2osp` enforces the RFC overflow guard directly on variable-length octet strings. Note that
   `i2osp (len n : ℕ)` takes the octet length first so `i2osp 2` partially applies as the 2-byte
   big-endian length encoder.
2. **2-byte length-prefixed framing (`lenPrefixed`, `parseLenPrefixed`):** Exact RFC 9497
   `I2OSP(|bs|, 2) || bs` framing (rejecting `|bs| ≥ 65536`) paired with a prefix-free parser,
   proving unambiguous deserialization (`parseLenPrefixed_append`), prefix-free injectivity
   (`lenPrefixed_append_inj`, `lenPrefixed_injective`), and parse faithfulness
   (`exists_lenPrefixed_of_parseLenPrefixed`).
3. **Context strings, DSTs, and byte transcripts:** `createContextString`
   (`"OPRFV1-" || modeByte || "-" || suiteID`), the six domain-separation tags (`hashToGroupDST`,
   `hashToScalarDST`, `deriveKeyPairDST`, `seedDST`, `compositeDST`, `challengeDST`) with joint
   `(tag, modeByte, suiteID)` collision-freedom (`dst_injective`), and the length-prefixed
   transcripts `finalizeInput`, `poprfFinalizeInput`, `seedInput`, `compositeInput`, and
   `challengeInput` with injectivity and cross-transcript disjointness
   (`finalizeInput_ne_poprfFinalizeInput`, `compositeInput_ne_challengeInput`).
4. **IANA-registered ciphersuite parameters (`Ciphersuite`, `CiphersuiteParams`):** All five
   RFC 9497 ciphersuites (`p256Sha256`, `p384Sha384`, `p521Sha512`, `ristretto255Sha512`,
   `decaf448Shake256`) with pairwise-distinct suite identifiers (`ciphersuite_suiteID_injective`,
   `ciphersuite_suiteIDBytes_injective`), cross-suite DST disjointness
   (`ciphersuite_dst_injective`), and 2-byte `I2OSP` framing bounds
   (`ciphersuite_lengths_fit_i2osp2`, `ciphersuite_seedDST_fit_lenPrefixed`).

## Scope

This module formalizes executable byte-level wire serialization and algebraic injectivity /
domain-separation theorems. It makes no claim about group-level serialization (`SerializeElement` /
`SerializeScalar`), hash-function collision resistance, or UC/computational security, which are
tracked separately under `#17987`. Full RFC 9497 source text was not inspected locally in this
pass, so RFC 9497 references are marked `(locator not verified)`.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.i2osp`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.os2ip`: big-endian octet-string integer codecs.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.lenPrefixed`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.parseLenPrefixed`: 2-byte length-prefixed framing and
  prefix-free parser.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.createContextString`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.DomainTag`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.dst`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.hashToGroupDST`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.hashToScalarDST`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.deriveKeyPairDST`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.seedDST`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.compositeDST`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.challengeDST`: context string and domain-separation
  tags.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.finalizeInput`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.poprfFinalizeInput`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.seedInput`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.compositeInput`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.challengeInput`: length-prefixed RFC 9497 byte
  transcripts.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.Ciphersuite`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.CiphersuiteParams`: the five IANA-registered RFC 9497
  ciphersuites and their parameter records.

## Main results

* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.i2osp_length`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.os2ip_i2osp`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.i2osp_os2ip`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.i2osp_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.os2ip_injective_of_length_eq`: exact round-trip,
  length, and injectivity laws for `i2osp` / `os2ip`.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.parseLenPrefixed_append`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.lenPrefixed_append_inj`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.lenPrefixed_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.exists_lenPrefixed_of_parseLenPrefixed`: exact
  prefix-free parsing and injectivity of 2-byte length-prefixed framing.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.createContextString_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.dst_injective`: cross-tag, cross-mode, and cross-suite
  DST disjointness.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.finalizeInput_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.poprfFinalizeInput_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.finalizeInput_ne_poprfFinalizeInput`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.seedInput_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.compositeInput_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.challengeInput_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.compositeInput_ne_challengeInput`: transcript
  injectivity and cross-transcript disjointness.
* `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.ciphersuite_suiteID_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.ciphersuite_suiteIDBytes_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.ciphersuite_dst_injective`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.ciphersuite_lengths_fit_i2osp2`,
  `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.ciphersuite_seedDST_fit_lenPrefixed`: ciphersuite
  identifier distinctness, cross-suite DST disjointness, and 2-byte framing compatibility.

## References

* [K. Moriarty, B. Kaliski, J. Jonsson and A. Rusch, *PKCS #1: RSA Cryptography Specifications
  Version 2.2*, RFC 8017, November 2016][RFC8017], Sections 4.1–4.2.
* A. Davidson, A. Faz-Hernandez, N. Sullivan, and C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*, IETF RFC 9497, December 2023 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.RFC9497.Wire

/-! ### Big-endian octet codecs (`I2OSP` and `OS2IP`) -/

/-- Encode a nonnegative integer `n` as a big-endian octet string of exact length `len`
(`I2OSP(n, len)` of [RFC8017], Section 4.1, and RFC 9497, locator not verified), returning `none`
when `256 ^ len ≤ n`. Takes `len` first so `i2osp 2` partially applies as the 2-byte encoder. -/
@[expose] def i2osp : ℕ → ℕ → Option (List UInt8)
  | 0, n => if n = 0 then some [] else none
  | k + 1, n =>
      if n < 256 ^ (k + 1) then
        (i2osp k (n % 256 ^ k)).map (UInt8.ofNat (n / 256 ^ k) :: ·)
      else
        none

/-- Decode a big-endian octet string into a natural number (`OS2IP` of [RFC8017], Section 4.2,
and RFC 9497, locator not verified). -/
@[expose] def os2ip : List UInt8 → ℕ
  | [] => 0
  | b :: bs => b.toNat * 256 ^ bs.length + os2ip bs

/-- `os2ip` of the empty octet string is `0`. -/
@[simp, scoped grind =] theorem os2ip_nil : os2ip [] = 0 := rfl

/-- `os2ip` peels the most-significant octet at base `256 ^ bs.length`. -/
@[simp, scoped grind =] theorem os2ip_cons (b : UInt8) (bs : List UInt8) :
    os2ip (b :: bs) = b.toNat * 256 ^ bs.length + os2ip bs := rfl

/-- Every `len`-octet big-endian integer lies strictly below `256 ^ len`. -/
theorem os2ip_lt_pow (bs : List UInt8) : os2ip bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    have hpow : 256 ^ (bs.length + 1) = 256 * 256 ^ bs.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    simp only [os2ip_cons, List.length_cons, hpow]
    have hmul : (b.toNat + 1) * 256 ^ bs.length ≤ 256 * 256 ^ bs.length :=
      Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

scoped grind_pattern os2ip_lt_pow => os2ip bs

/-- `os2ip` splits across concatenation by shifting the prefix by `256 ^ ys.length`. -/
theorem os2ip_append (xs ys : List UInt8) :
    os2ip (xs ++ ys) = os2ip xs * 256 ^ ys.length + os2ip ys := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    simp only [List.cons_append, os2ip_cons, List.length_append, ih, Nat.pow_add, Nat.add_mul,
      Nat.mul_assoc, Nat.add_assoc]

/-- `i2osp len n` fails if and only if `256 ^ len ≤ n`. -/
@[simp, scoped grind =] theorem i2osp_eq_none_iff {len n : ℕ} :
    i2osp len n = none ↔ 256 ^ len ≤ n := by
  induction len generalizing n with
  | zero =>
    simp only [i2osp, Nat.pow_zero]
    split
    · next h0 =>
      simp only [reduceCtorEq, false_iff, Nat.not_le]
      omega
    · next h0 =>
      simp only [true_iff]
      omega
  | succ k ih =>
    simp only [i2osp]
    by_cases h : n < 256 ^ (k + 1)
    · simp only [h, ↓reduceIte, Option.map_eq_none_iff]
      have hmod : ¬ 256 ^ k ≤ n % 256 ^ k :=
        Nat.not_le.mpr (Nat.mod_lt n (Nat.pow_pos (by decide : 0 < 256)))
      have hne : i2osp k (n % 256 ^ k) ≠ none := fun hnone => hmod (ih.mp hnone)
      exact ⟨fun hnone => absurd hnone hne, fun hle => absurd h (Nat.not_lt.mpr hle)⟩
    · simp only [h, ↓reduceIte, true_iff]
      exact Nat.le_of_not_lt h

/-- `i2osp len n` succeeds if and only if `n < 256 ^ len`. -/
@[simp, scoped grind =] theorem i2osp_isSome_iff {len n : ℕ} :
    (i2osp len n).isSome ↔ n < 256 ^ len := by
  rw [Option.isSome_iff_ne_none, ne_eq, i2osp_eq_none_iff, Nat.not_le]

/-- Every octet string produced by `i2osp len n` has exact length `len`. -/
theorem i2osp_length {len n : ℕ} {bs : List UInt8} (h : i2osp len n = some bs) :
    bs.length = len := by
  induction len generalizing n bs with
  | zero =>
    simp only [i2osp] at h
    split at h
    · cases h
      rfl
    · cases h
  | succ k ih =>
    simp only [i2osp] at h
    split at h
    · obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.length_cons, ih htail]
    · cases h

/-- Decoding the output of `i2osp len n` via `os2ip` recovers `n` exactly. -/
theorem os2ip_i2osp {len n : ℕ} {bs : List UInt8} (h : i2osp len n = some bs) :
    os2ip bs = n := by
  induction len generalizing n bs with
  | zero =>
    simp only [i2osp] at h
    split at h
    · next h0 =>
      cases h
      exact h0.symm
    · cases h
  | succ k ih =>
    simp only [i2osp] at h
    split at h
    · next hlt =>
      obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.mp h
      have hlen : tail.length = k := i2osp_length htail
      have hdiv_lt : n / 256 ^ k < 256 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 256))]
        rwa [← Nat.pow_succ']
      have hbyte : (UInt8.ofNat (n / 256 ^ k)).toNat = n / 256 ^ k := by
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hdiv_lt]
      simp only [os2ip_cons, hlen, hbyte, ih htail]
      exact Nat.div_add_mod' n (256 ^ k)
    · cases h

/-- Encoding `os2ip bs` at length `bs.length` via `i2osp` recovers `bs` for every octet string. -/
@[simp, scoped grind =] theorem i2osp_os2ip (bs : List UInt8) :
    i2osp bs.length (os2ip bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hlt : os2ip (b :: bs) < 256 ^ (bs.length + 1) := os2ip_lt_pow (b :: bs)
    have hpos : 0 < 256 ^ bs.length := Nat.pow_pos (by decide : 0 < 256)
    have hrem : os2ip bs < 256 ^ bs.length := os2ip_lt_pow bs
    have hdiv : os2ip (b :: bs) / 256 ^ bs.length = b.toNat := by
      simp only [os2ip_cons]
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem, Nat.add_zero]
    have hmod : os2ip (b :: bs) % 256 ^ bs.length = os2ip bs := by
      simp only [os2ip_cons]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    simp only [List.length_cons, i2osp, hlt, ↓reduceIte, hdiv, hmod, ih, Option.map_some,
      UInt8.ofNat_toNat]

/-- `i2osp len` is injective on successful outputs. -/
theorem i2osp_injective {len n₁ n₂ : ℕ} {bs : List UInt8}
    (h₁ : i2osp len n₁ = some bs) (h₂ : i2osp len n₂ = some bs) : n₁ = n₂ := by
  rw [← os2ip_i2osp h₁, os2ip_i2osp h₂]

/-- `os2ip` is injective on equal-length octet strings. -/
theorem os2ip_injective_of_length_eq {xs ys : List UInt8}
    (hlen : xs.length = ys.length) (h : os2ip xs = os2ip ys) : xs = ys :=
  Option.some.inj (by rw [← i2osp_os2ip xs, ← i2osp_os2ip ys, hlen, h])

/-! ### 2-byte big-endian length-prefixed framing -/

/-- Frame an octet string `bs` with its 2-byte big-endian length prefix `I2OSP(|bs|, 2) || bs`,
returning `none` when `65536 ≤ bs.length` (RFC 9497, locator not verified). -/
@[expose] def lenPrefixed (bs : List UInt8) : Option (List UInt8) :=
  (i2osp 2 bs.length).map (· ++ bs)

/-- Parse one 2-byte big-endian length-prefixed octet string from the front of `stream`, returning
`some (payload, rest)` when the header and declared payload are present, and `none` if truncated. -/
@[expose] def parseLenPrefixed : List UInt8 → Option (List UInt8 × List UInt8)
  | b₀ :: b₁ :: tail =>
      let len := os2ip [b₀, b₁]
      if len ≤ tail.length then
        some (tail.take len, tail.drop len)
      else
        none
  | _ => none

/-- `lenPrefixed bs` fails if and only if `65536 ≤ bs.length`. -/
@[simp, scoped grind =] theorem lenPrefixed_eq_none_iff {bs : List UInt8} :
    lenPrefixed bs = none ↔ 65536 ≤ bs.length := by
  simp only [lenPrefixed, Option.map_eq_none_iff, i2osp_eq_none_iff]

/-- `lenPrefixed bs` succeeds if and only if `bs.length < 65536`. -/
@[simp, scoped grind =] theorem lenPrefixed_isSome_iff {bs : List UInt8} :
    (lenPrefixed bs).isSome ↔ bs.length < 65536 := by
  rw [Option.isSome_iff_ne_none, ne_eq, lenPrefixed_eq_none_iff, Nat.not_le]

/-- Every successful `lenPrefixed bs` has exact length `2 + bs.length`. -/
theorem lenPrefixed_length {bs framed : List UInt8} (h : lenPrefixed bs = some framed) :
    framed.length = 2 + bs.length := by
  obtain ⟨hdr, hhdr, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.length_append, i2osp_length hhdr]

/-- Exact prefix-free deserialization: `parseLenPrefixed` applied to `framed ++ rest` recovers
`(bs, rest)` unambiguously for any trailing bytes `rest`. -/
theorem parseLenPrefixed_append {bs framed : List UInt8}
    (h : lenPrefixed bs = some framed) (rest : List UInt8) :
    parseLenPrefixed (framed ++ rest) = some (bs, rest) := by
  obtain ⟨hdr, hhdr, rfl⟩ := Option.map_eq_some_iff.mp h
  have hlen : hdr.length = 2 := i2osp_length hhdr
  match hdr, hlen, hhdr with
  | [b₀, b₁], _, hhdr =>
    have hos : os2ip [b₀, b₁] = bs.length := os2ip_i2osp hhdr
    have hle : bs.length ≤ (bs ++ rest).length := by
      simp only [List.length_append]
      omega
    simp only [List.cons_append, List.nil_append, parseLenPrefixed, hos, hle, ↓reduceIte,
      List.take_left, List.drop_left]

/-- Prefix-free injectivity of `lenPrefixed`: equality of two framed messages with arbitrary
trailing suffixes recovers both the payloads and the suffixes. -/
theorem lenPrefixed_append_inj {bs₁ bs₂ f₁ f₂ r₁ r₂ : List UInt8}
    (h₁ : lenPrefixed bs₁ = some f₁) (h₂ : lenPrefixed bs₂ = some f₂)
    (heq : f₁ ++ r₁ = f₂ ++ r₂) : bs₁ = bs₂ ∧ r₁ = r₂ := by
  have hp := congrArg parseLenPrefixed heq
  rw [parseLenPrefixed_append h₁ r₁, parseLenPrefixed_append h₂ r₂] at hp
  exact Prod.mk.inj (Option.some.inj hp)

/-- `lenPrefixed` is injective on successful framings. -/
theorem lenPrefixed_injective {bs₁ bs₂ framed : List UInt8}
    (h₁ : lenPrefixed bs₁ = some framed) (h₂ : lenPrefixed bs₂ = some framed) :
    bs₁ = bs₂ :=
  (lenPrefixed_append_inj (r₁ := []) (r₂ := []) h₁ h₂ (by simp)).1

/-- Parse soundness: every successful `parseLenPrefixed stream = some (payload, rest)` splits
`stream` into `framed ++ rest` where `lenPrefixed payload = some framed`. -/
theorem exists_lenPrefixed_of_parseLenPrefixed {stream payload rest : List UInt8}
    (h : parseLenPrefixed stream = some (payload, rest)) :
    ∃ framed, lenPrefixed payload = some framed ∧ stream = framed ++ rest := by
  cases stream with
  | nil => cases h
  | cons b₀ t₀ =>
    cases t₀ with
    | nil => cases h
    | cons b₁ tail =>
      simp only [parseLenPrefixed] at h
      split at h
      · next hle =>
        cases h
        have hplen : (tail.take (os2ip [b₀, b₁])).length = os2ip [b₀, b₁] :=
          List.length_take_of_le hle
        refine ⟨[b₀, b₁] ++ tail.take (os2ip [b₀, b₁]), ?_, ?_⟩
        · simp only [lenPrefixed, hplen]
          have hi := i2osp_os2ip [b₀, b₁]
          simp only [List.length_cons, List.length_nil] at hi
          rw [hi, Option.map_some]
        · simp only [List.cons_append, List.nil_append, List.take_append_drop]
      · cases h

/-! ### RFC 9497 context string, domain-separation tags, and wire transcripts -/

/-- Encode an ASCII string as a list of octets (`List UInt8`), taking each character code modulo
`256`. Intended for ASCII protocol labels and ciphersuite identifiers. -/
@[expose] def asciiBytes (s : String) : List UInt8 :=
  s.toList.map fun c => UInt8.ofNat c.toNat

/-- RFC 9497 mode byte `0x00` for base `OPRF` (locator not verified). -/
@[expose] def modeOPRF : UInt8 := 0x00

/-- RFC 9497 mode byte `0x01` for verifiable `VOPRF` (locator not verified). -/
@[expose] def modeVOPRF : UInt8 := 0x01

/-- RFC 9497 mode byte `0x02` for partially oblivious `POPRF` (locator not verified). -/
@[expose] def modePOPRF : UInt8 := 0x02

/-- RFC 9497 `CreateContextString(mode, suiteID) = "OPRFV1-" || I2OSP(mode, 1) || "-" || suiteID`
(locator not verified). Since `modeByte : UInt8` already represents a 1-byte unsigned integer
(`i2osp 1 modeByte.toNat = some [modeByte]`), it is embedded directly as `[modeByte]`. -/
@[expose] def createContextString (modeByte : UInt8) (suiteID : List UInt8) : List UInt8 :=
  asciiBytes "OPRFV1-" ++ [modeByte] ++ asciiBytes "-" ++ suiteID

/-- The context string adds exactly 9 header bytes (`"OPRFV1-"`, `modeByte`, `"-"`) to `suiteID`. -/
@[simp, scoped grind =] theorem length_createContextString (modeByte : UInt8)
    (suiteID : List UInt8) :
    (createContextString modeByte suiteID).length = 9 + suiteID.length := by
  simp [createContextString, asciiBytes]
  omega

/-- `createContextString` is jointly injective in the mode byte and ciphersuite identifier. -/
theorem createContextString_injective {m₁ m₂ : UInt8} {s₁ s₂ : List UInt8}
    (h : createContextString m₁ s₁ = createContextString m₂ s₂) :
    m₁ = m₂ ∧ s₁ = s₂ := by
  simp only [createContextString, List.append_assoc, List.cons_append, List.nil_append] at h
  have htail := List.append_cancel_left h
  simp only [List.cons.injEq] at htail
  exact ⟨htail.1, List.append_cancel_left htail.2⟩

/-- Domain-separation tag kinds used in RFC 9497 (locator not verified).

In RFC 9497, `"HashToGroup-"`, `"HashToScalar-"`, `"DeriveKeyPair"`, and `"Seed-"` are
concatenated directly with `createContextString`, whereas `"Composite"` and `"Challenge"` appear as
trailing ASCII labels inside length-prefixed `HashToScalar` transcripts (`compositeInput`,
`challengeInput`). Binding all six prefixes to `createContextString` via `dst` yields a unified
collision-free tag family over `(tag, modeByte, suiteID)`. -/
inductive DomainTag where
  /-- `"HashToGroup-"` prefix for input-to-group hashing `H1`. -/
  | hashToGroup
  /-- `"HashToScalar-"` prefix for scalar hashing (`H3`, composite weights, challenges). -/
  | hashToScalar
  /-- `"DeriveKeyPair"` prefix for deterministic key-pair derivation. -/
  | deriveKeyPair
  /-- `"Seed-"` prefix for batched DLEQ composite-weight seed derivation. -/
  | seed
  /-- `"Composite"` label for per-index batched DLEQ composite weights. -/
  | composite
  /-- `"Challenge"` label for batched DLEQ Fiat–Shamir challenge derivation. -/
  | challenge
  deriving DecidableEq, Repr

/-- Exact ASCII prefix bytes for each `DomainTag`. -/
@[expose] def DomainTag.prefixBytes : DomainTag → List UInt8
  | .hashToGroup => asciiBytes "HashToGroup-"
  | .hashToScalar => asciiBytes "HashToScalar-"
  | .deriveKeyPair => asciiBytes "DeriveKeyPair"
  | .seed => asciiBytes "Seed-"
  | .composite => asciiBytes "Composite"
  | .challenge => asciiBytes "Challenge"

/-- Unified domain-separation tag `tag.prefixBytes ++ createContextString modeByte suiteID`. -/
@[expose] def dst (tag : DomainTag) (modeByte : UInt8) (suiteID : List UInt8) : List UInt8 :=
  tag.prefixBytes ++ createContextString modeByte suiteID

/-- RFC 9497 `HashToGroup` DST `"HashToGroup-" || contextString` (locator not verified). -/
abbrev hashToGroupDST (modeByte : UInt8) (suiteID : List UInt8) : List UInt8 :=
  dst .hashToGroup modeByte suiteID

/-- RFC 9497 `HashToScalar` DST `"HashToScalar-" || contextString` (locator not verified). -/
abbrev hashToScalarDST (modeByte : UInt8) (suiteID : List UInt8) : List UInt8 :=
  dst .hashToScalar modeByte suiteID

/-- RFC 9497 `DeriveKeyPair` DST `"DeriveKeyPair" || contextString` (locator not verified). -/
abbrev deriveKeyPairDST (modeByte : UInt8) (suiteID : List UInt8) : List UInt8 :=
  dst .deriveKeyPair modeByte suiteID

/-- RFC 9497 `Seed` DST `"Seed-" || contextString` (locator not verified). -/
abbrev seedDST (modeByte : UInt8) (suiteID : List UInt8) : List UInt8 :=
  dst .seed modeByte suiteID

/-- `Composite` domain-separation tag `"Composite" || contextString`, binding RFC 9497's
`"Composite"` label directly to `createContextString` (RFC 9497 places `"Composite"` as the
trailing label of `compositeInput` under `hashToScalarDST`; locator not verified). -/
abbrev compositeDST (modeByte : UInt8) (suiteID : List UInt8) : List UInt8 :=
  dst .composite modeByte suiteID

/-- `Challenge` domain-separation tag `"Challenge" || contextString`, binding RFC 9497's
`"Challenge"` label directly to `createContextString` (RFC 9497 places `"Challenge"` as the
trailing label of `challengeInput` under `hashToScalarDST`; locator not verified). -/
abbrev challengeDST (modeByte : UInt8) (suiteID : List UInt8) : List UInt8 :=
  dst .challenge modeByte suiteID

/-- The six `DomainTag.prefixBytes` prefixes are pairwise prefix-free. -/
private theorem prefixBytes_append_inj {t₁ t₂ : DomainTag} {a b : List UInt8}
    (h : t₁.prefixBytes ++ a = t₂.prefixBytes ++ b) :
    t₁ = t₂ ∧ a = b := by
  by_cases ht : t₁ = t₂
  · subst ht
    exact ⟨rfl, List.append_cancel_left h⟩
  · exfalso
    cases t₁ <;> cases t₂ <;> first | exact ht rfl | simp [DomainTag.prefixBytes, asciiBytes] at h

/-- Joint cross-tag, cross-mode, and cross-ciphersuite collision-freedom of `dst`: any two distinct
`(tag, modeByte, suiteID)` triples produce distinct DST byte strings. -/
theorem dst_injective {t₁ t₂ : DomainTag} {m₁ m₂ : UInt8} {s₁ s₂ : List UInt8}
    (h : dst t₁ m₁ s₁ = dst t₂ m₂ s₂) :
    t₁ = t₂ ∧ m₁ = m₂ ∧ s₁ = s₂ := by
  obtain ⟨ht, hctx⟩ := prefixBytes_append_inj h
  exact ⟨ht, createContextString_injective hctx⟩

/-! #### Length-prefixed RFC 9497 hash transcripts -/

/-- RFC 9497 `OPRF` / `VOPRF` `Finalize` hash input:
`I2OSP(|input|, 2) || input || I2OSP(|unblinded|, 2) || unblinded || "Finalize"`
(locator not verified). -/
@[expose] def finalizeInput (input unblinded : List UInt8) : Option (List UInt8) := do
  let pInput ← lenPrefixed input
  let pUnblinded ← lenPrefixed unblinded
  pure (pInput ++ pUnblinded ++ asciiBytes "Finalize")

/-- RFC 9497 `POPRF` `Finalize` hash input:
`I2OSP(|input|, 2) || input || I2OSP(|info|, 2) || info || I2OSP(|unblinded|, 2) || unblinded ||
"Finalize"` (locator not verified). -/
@[expose] def poprfFinalizeInput (input info unblinded : List UInt8) : Option (List UInt8) := do
  let pInput ← lenPrefixed input
  let pInfo ← lenPrefixed info
  let pUnblinded ← lenPrefixed unblinded
  pure (pInput ++ pInfo ++ pUnblinded ++ asciiBytes "Finalize")

/-- RFC 9497 `ComputeComposites` seed hash input:
`I2OSP(|pkS|, 2) || pkS || I2OSP(|seedDST|, 2) || seedDST` (locator not verified). -/
@[expose] def seedInput (pkS : List UInt8) (modeByte : UInt8) (suiteID : List UInt8) :
    Option (List UInt8) := do
  let pPk ← lenPrefixed pkS
  let pDst ← lenPrefixed (seedDST modeByte suiteID)
  pure (pPk ++ pDst)

/-- RFC 9497 `ComputeComposites` per-element `HashToScalar` input:
`I2OSP(|seed|, 2) || seed || I2OSP(index, 2) || I2OSP(|mi|, 2) || mi || I2OSP(|zi|, 2) || zi ||
"Composite"` (locator not verified). -/
@[expose] def compositeInput (seed : List UInt8) (index : ℕ) (mi zi : List UInt8) :
    Option (List UInt8) := do
  let pSeed ← lenPrefixed seed
  let pIdx ← i2osp 2 index
  let pMi ← lenPrefixed mi
  let pZi ← lenPrefixed zi
  pure (pSeed ++ pIdx ++ pMi ++ pZi ++ asciiBytes "Composite")

/-- RFC 9497 `GenerateProof` / `VerifyProof` Fiat–Shamir challenge `HashToScalar` input:
`I2OSP(|bm|, 2) || bm || I2OSP(|a0|, 2) || a0 || I2OSP(|a1|, 2) || a1 || I2OSP(|a2|, 2) || a2 ||
I2OSP(|a3|, 2) || a3 || "Challenge"` (locator not verified). -/
@[expose] def challengeInput (bm a0 a1 a2 a3 : List UInt8) : Option (List UInt8) := do
  let pBm ← lenPrefixed bm
  let pA0 ← lenPrefixed a0
  let pA1 ← lenPrefixed a1
  let pA2 ← lenPrefixed a2
  let pA3 ← lenPrefixed a3
  pure (pBm ++ pA0 ++ pA1 ++ pA2 ++ pA3 ++ asciiBytes "Challenge")

/-- `finalizeInput` is jointly injective in `input` and `unblinded`. -/
theorem finalizeInput_injective {i₁ u₁ i₂ u₂ t : List UInt8}
    (h₁ : finalizeInput i₁ u₁ = some t) (h₂ : finalizeInput i₂ u₂ = some t) :
    i₁ = i₂ ∧ u₁ = u₂ := by
  simp only [finalizeInput, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h₁ h₂
  obtain ⟨pi₁, hpi₁, pu₁, hpu₁, rfl⟩ := h₁
  obtain ⟨pi₂, hpi₂, pu₂, hpu₂, heq⟩ := h₂
  simp only [List.append_assoc] at heq
  obtain ⟨hi, hrest⟩ := lenPrefixed_append_inj hpi₂ hpi₁ heq
  obtain ⟨hu, _⟩ := lenPrefixed_append_inj hpu₂ hpu₁ hrest
  exact ⟨hi.symm, hu.symm⟩

/-- `poprfFinalizeInput` is jointly injective in `input`, `info`, and `unblinded`. -/
theorem poprfFinalizeInput_injective {i₁ info₁ u₁ i₂ info₂ u₂ t : List UInt8}
    (h₁ : poprfFinalizeInput i₁ info₁ u₁ = some t)
    (h₂ : poprfFinalizeInput i₂ info₂ u₂ = some t) :
    i₁ = i₂ ∧ info₁ = info₂ ∧ u₁ = u₂ := by
  simp only [poprfFinalizeInput, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h₁ h₂
  obtain ⟨pi₁, hpi₁, pinfo₁, hpinfo₁, pu₁, hpu₁, rfl⟩ := h₁
  obtain ⟨pi₂, hpi₂, pinfo₂, hpinfo₂, pu₂, hpu₂, heq⟩ := h₂
  simp only [List.append_assoc] at heq
  obtain ⟨hi, hrest₁⟩ := lenPrefixed_append_inj hpi₂ hpi₁ heq
  obtain ⟨hinfo, hrest₂⟩ := lenPrefixed_append_inj hpinfo₂ hpinfo₁ hrest₁
  obtain ⟨hu, _⟩ := lenPrefixed_append_inj hpu₂ hpu₁ hrest₂
  exact ⟨hi.symm, hinfo.symm, hu.symm⟩

/-- An `OPRF`/`VOPRF` `finalizeInput` transcript can never collide with a `POPRF`
`poprfFinalizeInput` transcript, even though both end in `"Finalize"`. -/
theorem finalizeInput_ne_poprfFinalizeInput {i₁ u₁ i₂ info₂ u₂ t : List UInt8}
    (h₁ : finalizeInput i₁ u₁ = some t) :
    poprfFinalizeInput i₂ info₂ u₂ ≠ some t := by
  intro h₂
  simp only [finalizeInput, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h₁
  simp only [poprfFinalizeInput, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h₂
  obtain ⟨pi₁, hpi₁, pu₁, hpu₁, rfl⟩ := h₁
  obtain ⟨pi₂, hpi₂, pinfo₂, hpinfo₂, pu₂, hpu₂, heq⟩ := h₂
  simp only [List.append_assoc] at heq
  obtain ⟨_, hrest₁⟩ := lenPrefixed_append_inj hpi₂ hpi₁ heq
  obtain ⟨_, hrest₂⟩ := lenPrefixed_append_inj hpinfo₂ hpu₁ hrest₁
  have hlen := congrArg List.length hrest₂
  rw [List.length_append, lenPrefixed_length hpu₂] at hlen
  omega

/-- `seedInput` is jointly injective in `pkS`, `modeByte`, and `suiteID`. -/
theorem seedInput_injective {pk₁ pk₂ s₁ s₂ t : List UInt8} {m₁ m₂ : UInt8}
    (h₁ : seedInput pk₁ m₁ s₁ = some t) (h₂ : seedInput pk₂ m₂ s₂ = some t) :
    pk₁ = pk₂ ∧ m₁ = m₂ ∧ s₁ = s₂ := by
  simp only [seedInput, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h₁ h₂
  obtain ⟨ppk₁, hppk₁, pd₁, hpd₁, rfl⟩ := h₁
  obtain ⟨ppk₂, hppk₂, pd₂, hpd₂, heq⟩ := h₂
  obtain ⟨hpk, hdstEq⟩ := lenPrefixed_append_inj hppk₂ hppk₁ heq
  have hdst : seedDST m₂ s₂ = seedDST m₁ s₁ :=
    lenPrefixed_injective (hpd₂.trans (congrArg some hdstEq)) hpd₁
  obtain ⟨_, hm, hs⟩ := dst_injective hdst
  exact ⟨hpk.symm, hm.symm, hs.symm⟩

/-- `compositeInput` is jointly injective in `seed`, `index`, `mi`, and `zi`. -/
theorem compositeInput_injective {seed₁ mi₁ zi₁ seed₂ mi₂ zi₂ t : List UInt8} {idx₁ idx₂ : ℕ}
    (h₁ : compositeInput seed₁ idx₁ mi₁ zi₁ = some t)
    (h₂ : compositeInput seed₂ idx₂ mi₂ zi₂ = some t) :
    seed₁ = seed₂ ∧ idx₁ = idx₂ ∧ mi₁ = mi₂ ∧ zi₁ = zi₂ := by
  simp only [compositeInput, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h₁ h₂
  obtain ⟨ps₁, hps₁, pi₁, hpi₁, pm₁, hpm₁, pz₁, hpz₁, rfl⟩ := h₁
  obtain ⟨ps₂, hps₂, pi₂, hpi₂, pm₂, hpm₂, pz₂, hpz₂, heq⟩ := h₂
  simp only [List.append_assoc] at heq
  obtain ⟨hseed, hrest₁⟩ := lenPrefixed_append_inj hps₂ hps₁ heq
  have hilen : pi₂.length = pi₁.length := by rw [i2osp_length hpi₂, i2osp_length hpi₁]
  obtain ⟨hidxBytes, hrest₂⟩ := (List.append_inj hrest₁ hilen)
  have hidx : idx₂ = idx₁ := i2osp_injective (hpi₂.trans (congrArg some hidxBytes)) hpi₁
  obtain ⟨hmi, hrest₃⟩ := lenPrefixed_append_inj hpm₂ hpm₁ hrest₂
  obtain ⟨hzi, _⟩ := lenPrefixed_append_inj hpz₂ hpz₁ hrest₃
  exact ⟨hseed.symm, hidx.symm, hmi.symm, hzi.symm⟩

/-- `challengeInput` is jointly injective in all five serialized group elements. -/
theorem challengeInput_injective
    {bm₁ a0₁ a1₁ a2₁ a3₁ bm₂ a0₂ a1₂ a2₂ a3₂ t : List UInt8}
    (h₁ : challengeInput bm₁ a0₁ a1₁ a2₁ a3₁ = some t)
    (h₂ : challengeInput bm₂ a0₂ a1₂ a2₂ a3₂ = some t) :
    bm₁ = bm₂ ∧ a0₁ = a0₂ ∧ a1₁ = a1₂ ∧ a2₁ = a2₂ ∧ a3₁ = a3₂ := by
  simp only [challengeInput, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h₁ h₂
  obtain ⟨pbm₁, hpbm₁, pa0₁, hpa0₁, pa1₁, hpa1₁, pa2₁, hpa2₁, pa3₁, hpa3₁, rfl⟩ := h₁
  obtain ⟨pbm₂, hpbm₂, pa0₂, hpa0₂, pa1₂, hpa1₂, pa2₂, hpa2₂, pa3₂, hpa3₂, heq⟩ := h₂
  simp only [List.append_assoc] at heq
  obtain ⟨hbm, r1⟩ := lenPrefixed_append_inj hpbm₂ hpbm₁ heq
  obtain ⟨ha0, r2⟩ := lenPrefixed_append_inj hpa0₂ hpa0₁ r1
  obtain ⟨ha1, r3⟩ := lenPrefixed_append_inj hpa1₂ hpa1₁ r2
  obtain ⟨ha2, r4⟩ := lenPrefixed_append_inj hpa2₂ hpa2₁ r3
  obtain ⟨ha3, _⟩ := lenPrefixed_append_inj hpa3₂ hpa3₁ r4
  exact ⟨hbm.symm, ha0.symm, ha1.symm, ha2.symm, ha3.symm⟩

/-- A `compositeInput` transcript can never collide with a `challengeInput` transcript under the
shared `HashToScalar` oracle, because their trailing ASCII labels (`"Composite"` vs. `"Challenge"`)
differ at the penultimate byte. -/
theorem compositeInput_ne_challengeInput
    {seed mi zi bm a0 a1 a2 a3 t : List UInt8} {idx : ℕ}
    (h₁ : compositeInput seed idx mi zi = some t) :
    challengeInput bm a0 a1 a2 a3 ≠ some t := by
  intro h₂
  simp only [compositeInput, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h₁
  simp only [challengeInput, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h₂
  obtain ⟨ps, _, pi, _, pm, _, pz, _, rfl⟩ := h₁
  obtain ⟨pbm, _, pa0, _, pa1, _, pa2, _, pa3, _, heq⟩ := h₂
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append, asciiBytes] at hrev
  simp at hrev

/-! ### IANA-registered RFC 9497 ciphersuite parameter records -/

/-- The five IANA-registered RFC 9497 ciphersuites (locator not verified). -/
inductive Ciphersuite where
  /-- `OPRF(P-256, SHA-256)` (`"P256-SHA256"`). -/
  | p256Sha256
  /-- `OPRF(P-384, SHA-384)` (`"P384-SHA384"`). -/
  | p384Sha384
  /-- `OPRF(P-521, SHA-512)` (`"P521-SHA512"`). -/
  | p521Sha512
  /-- `OPRF(ristretto255, SHA-512)` (`"ristretto255-SHA512"`). -/
  | ristretto255Sha512
  /-- `OPRF(decaf448, SHAKE256)` (`"decaf448-SHAKE256"`). -/
  | decaf448Shake256
  deriving DecidableEq, Repr

/-- Wire-level parameter record for an RFC 9497 ciphersuite (locator not verified). -/
structure CiphersuiteParams where
  /-- ASCII ciphersuite identifier embedded in `createContextString`. -/
  suiteID : String
  /-- Serialized public-key length in bytes. -/
  Npk : ℕ
  /-- Serialized private-key length in bytes. -/
  Nsk : ℕ
  /-- Output length of `Hash` (`Finalize` / `Evaluate`) in bytes. -/
  Nh : ℕ
  /-- Serialized group-element length in bytes (`Ne` in RFC 9497). -/
  Noe : ℕ
  /-- Serialized scalar length in bytes (`Ns` in RFC 9497). -/
  Ns : ℕ
  deriving DecidableEq, Repr

/-- ASCII byte representation of `p.suiteID`. -/
@[expose] def CiphersuiteParams.suiteIDBytes (p : CiphersuiteParams) : List UInt8 :=
  asciiBytes p.suiteID

/-- RFC 9497 parameters for `OPRF(P-256, SHA-256)` (SEC 1 compressed points; locator not
verified). -/
@[expose] def p256Sha256 : CiphersuiteParams where
  suiteID := "P256-SHA256"
  Npk := 33
  Nsk := 32
  Nh := 32
  Noe := 33
  Ns := 32

/-- RFC 9497 parameters for `OPRF(P-384, SHA-384)` (SEC 1 compressed points; locator not
verified). -/
@[expose] def p384Sha384 : CiphersuiteParams where
  suiteID := "P384-SHA384"
  Npk := 49
  Nsk := 48
  Nh := 48
  Noe := 49
  Ns := 48

/-- RFC 9497 parameters for `OPRF(P-521, SHA-512)` (SEC 1 compressed points; locator not
verified). -/
@[expose] def p521Sha512 : CiphersuiteParams where
  suiteID := "P521-SHA512"
  Npk := 67
  Nsk := 66
  Nh := 64
  Noe := 67
  Ns := 66

/-- RFC 9497 parameters for `OPRF(ristretto255, SHA-512)` (locator not verified). -/
@[expose] def ristretto255Sha512 : CiphersuiteParams where
  suiteID := "ristretto255-SHA512"
  Npk := 32
  Nsk := 32
  Nh := 64
  Noe := 32
  Ns := 32

/-- RFC 9497 parameters for `OPRF(decaf448, SHAKE256)` (64-byte `SHAKE256` output; locator not
verified). -/
@[expose] def decaf448Shake256 : CiphersuiteParams where
  suiteID := "decaf448-SHAKE256"
  Npk := 56
  Nsk := 56
  Nh := 64
  Noe := 56
  Ns := 56

/-- Parameter record associated with each IANA-registered RFC 9497 ciphersuite. -/
@[expose] def Ciphersuite.params : Ciphersuite → CiphersuiteParams
  | .p256Sha256 => Wire.p256Sha256
  | .p384Sha384 => Wire.p384Sha384
  | .p521Sha512 => Wire.p521Sha512
  | .ristretto255Sha512 => Wire.ristretto255Sha512
  | .decaf448Shake256 => Wire.decaf448Shake256

/-- All five IANA-registered RFC 9497 ciphersuites have pairwise-distinct `suiteIDBytes`. -/
theorem ciphersuite_suiteIDBytes_injective :
    Function.Injective fun c : Ciphersuite => c.params.suiteIDBytes := by
  intro c₁ c₂ h
  cases c₁ <;> cases c₂ <;> first | rfl | exact absurd h (by decide)

/-- All five IANA-registered RFC 9497 ciphersuites have pairwise-distinct string `suiteID`s. -/
theorem ciphersuite_suiteID_injective :
    Function.Injective fun c : Ciphersuite => c.params.suiteID :=
  fun _ _ h => ciphersuite_suiteIDBytes_injective (congrArg asciiBytes h)

/-- Cross-tag, cross-mode, and cross-ciphersuite DST collision-freedom over all five IANA-registered
RFC 9497 ciphersuites. -/
theorem ciphersuite_dst_injective {t₁ t₂ : DomainTag} {m₁ m₂ : UInt8} {c₁ c₂ : Ciphersuite}
    (h : dst t₁ m₁ c₁.params.suiteIDBytes = dst t₂ m₂ c₂.params.suiteIDBytes) :
    t₁ = t₂ ∧ m₁ = m₂ ∧ c₁ = c₂ := by
  obtain ⟨ht, hm, hs⟩ := dst_injective h
  exact ⟨ht, hm, ciphersuite_suiteIDBytes_injective hs⟩

/-- Every byte-length parameter (`Npk`, `Nsk`, `Nh`, `Noe`, `Ns`) and `suiteIDBytes.length` of all
five IANA-registered RFC 9497 ciphersuites fit in 2-byte big-endian `i2osp` framing. -/
theorem ciphersuite_lengths_fit_i2osp2 (c : Ciphersuite) :
    (i2osp 2 c.params.Npk).isSome ∧
    (i2osp 2 c.params.Nsk).isSome ∧
    (i2osp 2 c.params.Nh).isSome ∧
    (i2osp 2 c.params.Noe).isSome ∧
    (i2osp 2 c.params.Ns).isSome ∧
    (i2osp 2 c.params.suiteIDBytes.length).isSome := by
  cases c <;> decide

/-- For every IANA-registered RFC 9497 ciphersuite and every mode byte, `seedDST` fits in 2-byte
`lenPrefixed` framing. -/
theorem ciphersuite_seedDST_fit_lenPrefixed (c : Ciphersuite) (m : UInt8) :
    (lenPrefixed (seedDST m c.params.suiteIDBytes)).isSome := by
  rw [lenPrefixed_isSome_iff]
  simp only [seedDST, dst, DomainTag.prefixBytes, List.length_append, length_createContextString,
    CiphersuiteParams.suiteIDBytes, asciiBytes, List.length_map]
  cases c <;> decide

end Cslib.Crypto.Protocols.OPRF.RFC9497.Wire
