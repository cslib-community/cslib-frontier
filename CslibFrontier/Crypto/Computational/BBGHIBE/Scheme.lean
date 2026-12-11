/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBGHIBE
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.PowerTable
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level BBG '05 HIBE scheme, correctness, and efficiency

This module equips the algebraic BBG '05 constant-size-ciphertext HIBE construction
(`Cslib.Crypto.BBGHIBE`) with canonical hierarchical identity words (`decodeValidBBGID`),
structured word-level keys and ciphertexts (`BBGWordMPK`, `BBGWordMSK`, `BBGWordSK`, `BBGWordCT`),
word-level setup/key-generation/delegation/encryption/decryption algorithms built on
`PrimeOrderGroupFamily.dotProductNat` and `PrimeOrderGroupFamily.cappedAddFold`, exact decryption
and delegation compatibility, and uniform strict-PPT certificates (`isPPTOn_bbgWordSetup`,
`computableInPolyTime_bbgWordDecrypt`).

The certified selective-ID IND-sID-CPA reduction to `BGWBroadcastEnc.DecisionBDHEHard` lives in
`CslibFrontier.Crypto.Computational.BBGHIBE.Security`.

## Main definitions

* `Cslib.Crypto.BBGHIBE.decodeValidBBGID`, `Cslib.Crypto.BBGHIBE.isPrefixNatList`,
  `Cslib.Crypto.BBGHIBE.firstDiffIdxNat`, `Cslib.Crypto.BBGHIBE.bbgWordGetD`: canonical
  hierarchical identity decoding, prefix test, first-difference lookup, and computed-default word
  indexing shared with `BBGHIBE.Security`.
* `Cslib.Crypto.BBGHIBE.BBGWordMPK`, `Cslib.Crypto.BBGHIBE.encBBGWordMPK`,
  `Cslib.Crypto.BBGHIBE.BBGWordMSK`, `Cslib.Crypto.BBGHIBE.encBBGWordMSK`,
  `Cslib.Crypto.BBGHIBE.BBGWordSK`, `Cslib.Crypto.BBGHIBE.encBBGWordSK`,
  `Cslib.Crypto.BBGHIBE.BBGWordCT`, `Cslib.Crypto.BBGHIBE.encBBGWordCT`: structured word-level
  keys and constant-size (3-element) ciphertexts.
* `Cslib.Crypto.BBGHIBE.bbgWordMPKOf`, `Cslib.Crypto.BBGHIBE.bbgWordSetup`,
  `Cslib.Crypto.BBGHIBE.bbgWordSecretKey`, `Cslib.Crypto.BBGHIBE.bbgWordDelegateDet`,
  `Cslib.Crypto.BBGHIBE.bbgWordEncryptDet`, `Cslib.Crypto.BBGHIBE.bbgWordEncrypt`,
  `Cslib.Crypto.BBGHIBE.bbgWordDecrypt`: word-level BBG '05 HIBE algorithms.
* `Cslib.Crypto.BBGHIBE.bbgWordMPKOfTyped`, `Cslib.Crypto.BBGHIBE.bbgWordSKOfTyped`,
  `Cslib.Crypto.BBGHIBE.bbgTypedMSKOf`: bridges between typed and word-level BBG '05 objects.

## Main results

* `Cslib.Crypto.BBGHIBE.decodeValidBBGID_eq_some_iff`,
  `Cslib.Crypto.BBGHIBE.isPrefixNatList_eq_true_iff`,
  `Cslib.Crypto.BBGHIBE.firstDiffIdxNat_spec`: correctness of canonical identity decoding, prefix
  testing, and first-difference lookup.
* `Cslib.Crypto.BBGHIBE.natCast_add_dotProductNat_eq_bbgIdSum`,
  `Cslib.Crypto.BBGHIBE.cappedAddFold_hash₀`, `Cslib.Crypto.BBGHIBE.cappedAddFold_hash₁`:
  algebraic bridge lemmas for modular dot-product and capped-fold identity hashes.
* `Cslib.Crypto.BBGHIBE.bbgWordDecrypt_encryptDet`,
  `Cslib.Crypto.BBGHIBE.bbgWordDelegateDet_eq`: word-level decryption correctness and delegation
  compatibility with `bbgSecretKey`.
* `Cslib.Crypto.BBGHIBE.isPPTOn_bbgWordSetup`,
  `Cslib.Crypto.BBGHIBE.computableInPolyTime_bbgWordDecrypt`: uniform strict-PPT setup and
  polynomial-time decryption certificates.

## References

* [D. Boneh, X. Boyen, and E.-J. Goh, *Hierarchical Identity Based Encryption with Constant Size
  Ciphertext*][BonehBoyenGoh2005], EUROCRYPT 2005, LNCS 3494, pp. 440–456.
-/

public section

namespace Cslib.Crypto.BBGHIBE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

attribute [local fun_prop] PairingGroupFamily.computableInPolyTime_pairEncoded

/-! ### Canonical hierarchical identities and word-level helpers -/

section WordHelpers

/-- Decode a canonical valid BBG '05 hierarchical identity word: a canonical `encList encNat` word
encoding `ids : List ℕ` of length `≤ ℓ` with every component in `{1, …, q - 1}`. -/
@[expose] def decodeValidBBGID (q ℓ : ℕ) (w : List Bool) : Option (List ℕ) :=
  ((PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)).decode w).elim none fun ids =>
    if decide (ids.length ≤ ℓ) && ids.all (fun x => decide (0 < x ∧ x < q)) then
      some ids
    else none

/-- Characterization of `decodeValidBBGID q ℓ w = some ids`. -/
theorem decodeValidBBGID_eq_some_iff {q ℓ : ℕ} {w : List Bool} {ids : List ℕ} :
    decodeValidBBGID q ℓ w = some ids ↔
      encList encNat ids = w ∧ ids.length ≤ ℓ ∧ ∀ x ∈ ids, 0 < x ∧ x < q := by
  let dec : PartialDecoder (encList encNat) :=
    PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)
  change (dec.decode w).elim none (fun ids =>
    if decide (ids.length ≤ ℓ) && ids.all (fun x => decide (0 < x ∧ x < q)) then
      some ids
    else none) = some ids ↔ _
  cases h : dec.decode w with
  | none =>
    simp only [Option.elim_none, reduceCtorEq, false_iff, not_and]
    intro heq
    rw [dec.decode_eq_none_iff] at h
    exact (h ⟨ids, heq⟩).elim
  | some ys =>
    have hys : encList encNat ys = w := (dec.decode_eq_some_iff w ys).mp h
    simp only [Option.elim_some]
    split_ifs with hc
    · simp only [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc ⊢
      constructor
      · rintro rfl
        exact ⟨hys, hc.1, hc.2⟩
      · rintro ⟨hw, _, _⟩
        exact (encList encNat).injective (hys.trans hw.symm)
    · simp only [false_iff]
      rintro ⟨hw, hlen, hall⟩
      have hyeq : ys = ids := (encList encNat).injective (hys.trans hw.symm)
      subst hyeq
      exact hc (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hlen,
        List.all_eq_true.mpr fun x hx => decide_eq_true (hall x hx)⟩)

/-- `decodeValidBBGID` is computable in polynomial time (binary `q`, unary `ℓ`). -/
@[fun_prop] theorem computableInPolyTime_decodeValidBBGID {γ : Type} {encIn : γ ↪ List Bool}
    {q ℓ : γ → ℕ} {w : γ → List Bool}
    (hq : ComputableInPolyTime q encIn encNat)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => decodeValidBBGID (q a) (ℓ a) (w a))
      encIn (encSilentOption (encList encNat)) := by
  have hdec : ComputableInPolyTime
      (fun a => (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)).decode (w a))
      encIn (encSilentOption (encList encNat)) :=
    (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)).computable.comp hw
  have htest : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (0 < p.2 ∧ p.2 < p.1))
      (encProd encNat encNat) encBool := by realize_ppt
  have hall : ComputableInPolyTime
      (fun p : γ × List ℕ => p.2.all fun x => decide (0 < x ∧ x < q p.1))
      (encProd encIn (encList encNat)) encBool :=
    ComputableInPolyTime.allWith htest (hq.comp (by fun_prop)) (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun p : γ × List ℕ =>
        decide (p.2.length ≤ ℓ p.1) && p.2.all fun x => decide (0 < x ∧ x < q p.1))
      (encProd encIn (encList encNat)) encBool :=
    (ComputableInPolyTime.unary_le' (by fun_prop) (hℓ.comp (by fun_prop))).bool_and' hall
  unfold decodeValidBBGID
  exact hdec.optionElimWithInput (.const none)
    (ComputableInPolyTime.ite hcond
      ((ComputableInPolyTime.optionSome (encList encNat)).comp (by fun_prop)) (.const none))

/-- Boolean prefix test on `List ℕ`. -/
@[expose] def isPrefixNatList (a b : List ℕ) : Bool :=
  decide (a.length ≤ b.length) && (b.take a.length == a)

/-- `isPrefixNatList a b = true ↔ a <+: b`. -/
theorem isPrefixNatList_eq_true_iff {a b : List ℕ} :
    isPrefixNatList a b = true ↔ a <+: b := by
  simp only [isPrefixNatList, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨_, htake⟩
    exact ⟨b.drop a.length, by
      have h := List.take_append_drop a.length b
      rwa [htake] at h⟩
  · rintro ⟨c, rfl⟩
    exact ⟨by simp, by simp⟩

/-- `isPrefixNatList` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isPrefixNatList {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → List ℕ} (ha : ComputableInPolyTime a encIn (encList encNat))
    (hb : ComputableInPolyTime b encIn (encList encNat)) :
    ComputableInPolyTime (fun x => isPrefixNatList (a x) (b x)) encIn encBool := by
  have hle : ComputableInPolyTime (fun x => decide ((a x).length ≤ (b x).length)) encIn encBool :=
    ComputableInPolyTime.unary_le' (by fun_prop) (by fun_prop)
  have htake : ComputableInPolyTime (fun x => (b x).take (a x).length) encIn (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput hb (by fun_prop)
  exact hle.bool_and' (htake.beq ha)

/-- First index `j` where `ids` and `target` differ (in unary; equals `ids.length` if none). -/
@[expose] def firstDiffIdxNat (ids target : List ℕ) : ℕ :=
  (List.range ids.length).findIdx fun i => decide (ids.getD i 0 ≠ target.getD i 0)

/-- When `ids` has strictly positive components and is not a prefix of `target`,
`firstDiffIdxNat ids target` is strictly less than `ids.length` and witnesses a differing
coordinate. -/
theorem firstDiffIdxNat_spec {ids target : List ℕ} (hpos : ∀ x ∈ ids, 0 < x)
    (hnp : ¬ (ids <+: target)) :
    firstDiffIdxNat ids target < ids.length ∧
      ids.getD (firstDiffIdxNat ids target) 0 ≠ target.getD (firstDiffIdxNat ids target) 0 := by
  set p : ℕ → Bool := fun i => decide (ids.getD i 0 ≠ target.getD i 0)
  have hex : ∃ i ∈ List.range ids.length, p i = true := by
    by_contra hall
    have heq (i : ℕ) (hi : i < ids.length) : ids.getD i 0 = target.getD i 0 := by
      have hp : p i ≠ true := fun h => hall ⟨i, List.mem_range.mpr hi, h⟩
      simpa [p] using hp
    by_cases hlen : ids.length ≤ target.length
    · refine hnp ⟨target.drop ids.length, List.ext_getElem (by simp [hlen]) fun i hi _ => ?_⟩
      by_cases h : i < ids.length
      · simpa [List.getElem_append_left h, List.getD_eq_getElem?_getD, h,
          lt_of_lt_of_le h hlen] using heq i h
      · simp [List.getElem_append_right (Nat.le_of_not_lt h),
          Nat.add_sub_cancel' (Nat.le_of_not_lt h)]
    · have htlt : target.length < ids.length := Nat.lt_of_not_le hlen
      have hz := heq target.length htlt
      simp only [List.getD_eq_getElem?_getD, htlt, getElem?_pos, Option.getD_some,
        List.getElem?_eq_none le_rfl, Option.getD_none] at hz
      exact Nat.ne_of_gt (hpos ids[target.length] (List.getElem_mem htlt)) hz
  have hlt : (List.range ids.length).findIdx p < (List.range ids.length).length :=
    List.findIdx_lt_length.mpr hex
  have hsat := List.findIdx_getElem (xs := List.range ids.length) (p := p) (w := hlt)
  simp only [List.length_range, List.getElem_range] at hlt hsat
  exact ⟨hlt, by simpa [firstDiffIdxNat, p] using hsat⟩

/-- `firstDiffIdxNat` is computable in polynomial time (unary output). -/
@[fun_prop] theorem computableInPolyTime_firstDiffIdxNat {γ : Type} {encIn : γ ↪ List Bool}
    {ids target : γ → List ℕ} (hi : ComputableInPolyTime ids encIn (encList encNat))
    (ht : ComputableInPolyTime target encIn (encList encNat)) :
    ComputableInPolyTime (fun a => firstDiffIdxNat (ids a) (target a)) encIn encUnary := by
  have hrange :
      ComputableInPolyTime (fun a => List.range (ids a).length) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (by fun_prop)
  have hpred : ComputableInPolyTime
      (fun p : γ × ℕ => decide ((ids p.1).getD p.2 0 ≠ (target p.1).getD p.2 0))
      (encProd encIn encUnary) encBool := by
    have _ : ComputableInPolyTime (fun p : γ × ℕ => (ids p.1).getD p.2 0)
        (encProd encIn encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (hi.comp (by fun_prop)) (by fun_prop) 0
    have _ : ComputableInPolyTime (fun p : γ × ℕ => (target p.1).getD p.2 0)
        (encProd encIn encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (ht.comp (by fun_prop)) (by fun_prop) 0
    realize_ppt
  exact ComputableInPolyTime.findIdxWithInput hrange hpred

/-- Read a list of words at unary index `i`, falling back to a computed default `zero`. -/
@[expose] def bbgWordGetD (l : List (List Bool)) (i : ℕ) (zero : List Bool) : List Bool :=
  if i < l.length then l.getD i [] else zero

/-- `bbgWordGetD` agrees pointwise with `List.getD`. -/
theorem bbgWordGetD_eq_getD (l : List (List Bool)) (i : ℕ) (zero : List Bool) :
    bbgWordGetD l i zero = l.getD i zero := by
  unfold bbgWordGetD
  split_ifs with h <;> simp [List.getD_eq_getElem?_getD, h]

/-- `bbgWordGetD` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bbgWordGetD {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List (List Bool)} {i : γ → ℕ} {zero : γ → List Bool}
    (hl : ComputableInPolyTime l encIn (encList encBits))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hz : ComputableInPolyTime zero encIn encBits) :
    ComputableInPolyTime (fun a => bbgWordGetD (l a) (i a) (zero a)) encIn encBits := by
  have hlt : ComputableInPolyTime (fun a => decide (i a < (l a).length)) encIn encBool :=
    ComputableInPolyTime.unary_lt' hi (by fun_prop)
  have hget : ComputableInPolyTime (fun a => (l a).getD (i a) []) encIn encBits :=
    ComputableInPolyTime.listGetDWithInput hl hi []
  exact ComputableInPolyTime.ite_decide hlt hget hz

/-- Casting `(δ : ZMod q) + dotProductNat q ids hs` into `ZMod q` equals `bbgIdSum` on
`ids.map Nat.cast` against `hs`. -/
theorem natCast_add_dotProductNat_eq_bbgIdSum (q δ : ℕ) (ids hs : List ℕ) :
    (δ : ZMod q) + (PrimeOrderGroupFamily.dotProductNat q ids hs : ZMod q) =
      bbgIdSum (δ : ZMod q) (fun i : Fin hs.length => (hs[i] : ZMod q)) (ids.map Nat.cast) := by
  rw [PrimeOrderGroupFamily.dotProductNat_cast]
  unfold bbgIdSum
  congr 1
  have hzip : ((ids.zip hs).map fun p => (p.1 : ZMod q) * (p.2 : ZMod q)) =
      List.ofFn fun i : Fin (min ids.length hs.length) =>
        (ids[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)) : ZMod q) *
          (hs[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)) : ZMod q) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_zip] at hi
    simp [List.getElem_zip]
  rw [hzip, List.sum_ofFn]
  dsimp only
  have hfilt : (∑ i : Fin (ids.map (Nat.cast : ℕ → ZMod q)).length,
      (ids.map (Nat.cast : ℕ → ZMod q))[i] *
        if hi : i.val < hs.length then (hs[(⟨i.val, hi⟩ : Fin hs.length)] : ZMod q) else 0) =
      ∑ i ∈ Finset.univ.filter
          (fun i : Fin (ids.map (Nat.cast : ℕ → ZMod q)).length => i.val < hs.length),
        (ids.map (Nat.cast : ℕ → ZMod q))[i] *
          if hi : i.val < hs.length then (hs[(⟨i.val, hi⟩ : Fin hs.length)] : ZMod q) else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]
  rw [hfilt]
  refine Finset.sum_bij
    (fun (i : Fin (min ids.length hs.length)) _ =>
      (⟨i.val, by simpa using lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)⟩ :
        Fin (ids.map (Nat.cast : ℕ → ZMod q)).length))
    (fun i _ => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)⟩)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := (ids.map _).length)) h))
    (fun j hj => ⟨⟨j.val, lt_min (by simpa using j.isLt) (Finset.mem_filter.mp hj).2⟩,
      Finset.mem_univ _, Fin.ext rfl⟩)
    fun i _ => by
      have hlt : i.val < hs.length := lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)
      simp [hlt]

end WordHelpers

/-! ### Word-level BBG '05 HIBE scheme, correctness, and efficiency -/

section WordScheme

variable (P : PairingGroupFamily)

/-- Word-level BBG '05 master public key over `P`. -/
@[ext] structure BBGWordMPK where
  /-- Public pairing-group descriptor `d`. -/
  desc : P.G₀.Desc
  /-- Encoded `α • g₁ ∈ G₁`. -/
  u₁ : List Bool
  /-- Encoded `β • g₀ ∈ G₀`. -/
  g₂ : List Bool
  /-- Encoded `δ • g₀ ∈ G₀`. -/
  h₀Zero : List Bool
  /-- Encoded list `[h_0 • g₀, …, h_{ℓ-1} • g₀]` in `G₀`. -/
  hsZero : List (List Bool)
  /-- Encoded `δ • g₁ ∈ G₁`. -/
  h₀One : List Bool
  /-- Encoded list `[h_0 • g₁, …, h_{ℓ-1} • g₁]` in `G₁`. -/
  hsOne : List (List Bool)

/-- Structured bit-string encoding of `BBGWordMPK P`. -/
enc_structure encBBGWordMPK (P : PairingGroupFamily) : BBGWordMPK P where
  desc : P.G₀.encDesc,
  u₁ : encBits,
  g₂ : encBits,
  h₀Zero : encBits,
  hsZero : (encList encBits),
  h₀One : encBits,
  hsOne : (encList encBits)

/-- Word-level BBG '05 master secret key storing `d` and binary exponents `(α, β, δ, h)`. -/
@[ext] structure BBGWordMSK where
  /-- Public pairing-group descriptor `d`. -/
  desc : P.G₀.Desc
  /-- Master exponent `α`. -/
  αNat : ℕ
  /-- Master exponent `β`. -/
  βNat : ℕ
  /-- Base hash exponent `δ`. -/
  δNat : ℕ
  /-- Per-level hash exponents `[h_0, …, h_{ℓ-1}]`. -/
  hNats : List ℕ

/-- Structured bit-string encoding of `BBGWordMSK P`. -/
enc_structure encBBGWordMSK (P : PairingGroupFamily) : BBGWordMSK P where
  desc : P.G₀.encDesc,
  αNat : encNat,
  βNat : encNat,
  δNat : encNat,
  hNats : (encList encNat)

/-- Word-level BBG '05 secret key `(a₀, a₁, bs)` as encoded `G₀` words. -/
@[ext] structure BBGWordSK where
  /-- Primary decryption component `(α * β + r * bbgIdSum δ h ID) • g₀`. -/
  a₀ : List Bool
  /-- Randomness component `r • g₀`. -/
  a₁ : List Bool
  /-- Delegation tail components `(r * h (k + j)) • g₀`. -/
  bs : List (List Bool)

/-- Structured bit-string encoding of `BBGWordSK`. -/
enc_structure encBBGWordSK : BBGWordSK where
  a₀ : encBits,
  a₁ : encBits,
  bs : (encList encBits)

/-- Word-level BBG '05 constant-size (3-element) ciphertext `(c₀, c₁, c₂)`. -/
@[ext] structure BBGWordCT where
  /-- Ephemeral base component `s • g₁ ∈ G₁`. -/
  c₀ : List Bool
  /-- Identity-hash component `s • bbgHash₁ mpk ID ∈ G₁`. -/
  c₁ : List Bool
  /-- Masked message component `s • e(mpk.g₂, mpk.u₁) + m ∈ G_T`. -/
  c₂ : List Bool

/-- Structured bit-string encoding of `BBGWordCT`. -/
enc_structure encBBGWordCT : BBGWordCT where
  c₀ : encBits,
  c₁ : encBits,
  c₂ : encBits

/-- Derive the word-level BBG '05 master public key from `(d, α, β, δ, hs)`. -/
@[expose] def bbgWordMPKOf (d : P.G₀.Desc) (α β δ : ℕ) (hs : List ℕ) : BBGWordMPK P where
  desc := d
  u₁ := P.G₁.toFamily.smul (d, α, P.G₁.encode d (P.G₁.generator d))
  g₂ := P.G₀.smul (d, β, P.G₀.encode d (P.G₀.generator d))
  h₀Zero := P.G₀.smul (d, δ, P.G₀.encode d (P.G₀.generator d))
  hsZero := hs.map fun h => P.G₀.smul (d, h, P.G₀.encode d (P.G₀.generator d))
  h₀One := P.G₁.toFamily.smul (d, δ, P.G₁.encode d (P.G₁.generator d))
  hsOne := hs.map fun h => P.G₁.toFamily.smul (d, h, P.G₁.encode d (P.G₁.generator d))

/-- Word-level BBG '05 setup: draw `d ← gen n`, exponents `α, β, δ` and `depth n` hash exponents
via `sampleExp n d`. -/
@[expose] noncomputable def bbgWordSetup (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc)
    (n : ℕ) : ProbComp (BBGWordMPK P × BBGWordMSK P) := do
  let d ← gen n
  let α ← P.G₀.sampleExp n d
  let β ← P.G₀.sampleExp n d
  let δ ← P.G₀.sampleExp n d
  let hs ← OracleComp.replicate (depth n) (P.G₀.sampleExp n d)
  return (bbgWordMPKOf P d α β δ hs, ⟨d, α, β, δ, hs⟩)

/-- Deterministic word-level BBG '05 secret key for `ids` with randomness `r`. -/
@[expose] def bbgWordSecretKey (msk : BBGWordMSK P) (ids : List ℕ) (r : ℕ) : BBGWordSK :=
  let d := msk.desc
  let q := P.G₀.order d
  let g₀ := P.G₀.encode d (P.G₀.generator d)
  let idSum := (msk.δNat + PrimeOrderGroupFamily.dotProductNat q ids msk.hNats) % q
  { a₀ := P.G₀.smul (d, (msk.αNat * msk.βNat + r * idSum) % q, g₀)
    a₁ := P.G₀.smul (d, r, g₀)
    bs := (List.range (msk.hNats.length - ids.length)).map fun j =>
      P.G₀.smul (d, (r * msk.hNats.getD (ids.length + j) 0) % q, g₀) }

/-- Deterministic word-level BBG '05 delegation from `ids` to `ids ++ [idNext]` with
rerandomization `t`, using only `mpk` and `sk`. -/
@[expose] noncomputable def bbgWordDelegateDet (mpk : BBGWordMPK P) (ids : List ℕ) (sk : BBGWordSK)
    (idNext t : ℕ) : BBGWordSK :=
  let d := mpk.desc
  let zero₀ := P.G₀.encode d 0
  let hash₀ := P.G₀.cappedAddFold (P.G₀.elemLenBound d) d mpk.h₀Zero
    ((List.range ids.length).map fun i =>
      P.G₀.smul (d, ids.getD i 0, bbgWordGetD mpk.hsZero i zero₀))
  let hNext := bbgWordGetD mpk.hsZero ids.length zero₀
  { a₀ := P.G₀.add (d,
      P.G₀.add (d, sk.a₀, P.G₀.smul (d, idNext, bbgWordGetD sk.bs 0 zero₀)),
      P.G₀.smul (d, t, P.G₀.add (d, hash₀, P.G₀.smul (d, idNext, hNext))))
    a₁ := P.G₀.add (d, sk.a₁, P.G₀.smul (d, t, P.G₀.encode d (P.G₀.generator d)))
    bs := (List.range (mpk.hsZero.length - (ids.length + 1))).map fun j =>
      P.G₀.add (d, bbgWordGetD sk.bs.tail j zero₀,
        P.G₀.smul (d, t, bbgWordGetD mpk.hsZero (ids.length + 1 + j) zero₀)) }

/-- Deterministic word-level BBG '05 constant-size encryption of `m` to `ids`
with randomness `s`. -/
@[expose] noncomputable def bbgWordEncryptDet (mpk : BBGWordMPK P) (ids : List ℕ) (s : ℕ)
    (m : List Bool) : BBGWordCT :=
  let d := mpk.desc
  let zero₁ := P.G₁.encode d 0
  let hash₁ := P.G₁.toFamily.cappedAddFold (P.G₁.toFamily.elemLenBound d) d mpk.h₀One
    ((List.range ids.length).map fun i =>
      P.G₁.toFamily.smul (d, ids.getD i 0, bbgWordGetD mpk.hsOne i zero₁))
  { c₀ := P.G₁.toFamily.smul (d, s, P.G₁.encode d (P.G₁.generator d))
    c₁ := P.G₁.toFamily.smul (d, s, hash₁)
    c₂ := P.GT.toFamily.add (d, P.GT.toFamily.smul (d, s, P.pairEncoded (d, mpk.g₂, mpk.u₁)), m) }

/-- Probabilistic word-level BBG '05 encryption drawing `s ← sampleExp n mpk.desc`. -/
@[expose] noncomputable def bbgWordEncrypt (n : ℕ) (mpk : BBGWordMPK P) (ids : List ℕ)
    (m : List Bool) : ProbComp BBGWordCT :=
  (fun s => bbgWordEncryptDet P mpk ids s m) <$> P.G₀.sampleExp n mpk.desc

/-- Deterministic word-level BBG '05 constant-time (2-pairing) decryption. -/
@[expose] def bbgWordDecrypt (d : P.G₀.Desc) (sk : BBGWordSK) (ct : BBGWordCT) : List Bool :=
  P.GT.toFamily.wordSub d ct.c₂
    (P.GT.toFamily.wordSub d (P.pairEncoded (d, sk.a₀, ct.c₀)) (P.pairEncoded (d, sk.a₁, ct.c₁)))

/-- Word-level setup runs in uniform strict PPT whenever `gen` and `depth` do. -/
theorem isPPTOn_bbgWordSetup {depth : ℕ → ℕ} {gen : ℕ → ProbComp P.G₀.Desc}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hgen : IsPPTOn encUnary P.G₀.encDesc gen) :
    IsPPTOn encUnary (encProd (encBBGWordMPK P) (encBBGWordMSK P))
      (bbgWordSetup P depth gen) := by
  have _ : ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ × ℕ × List ℕ =>
        bbgWordMPKOf P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd P.G₀.encDesc (encProd encNat (encProd encNat (encProd encNat (encList encNat)))))
      (encBBGWordMPK P) := by
    realize_ppt [bbgWordMPKOf]
  realize_ppt [bbgWordSetup]

/-- Word-level decryption runs in deterministic polynomial time. -/
theorem computableInPolyTime_bbgWordDecrypt :
    ComputableInPolyTime (fun p : P.G₀.Desc × BBGWordSK × BBGWordCT =>
      bbgWordDecrypt P p.1 p.2.1 p.2.2)
      (encProd P.G₀.encDesc (encProd encBBGWordSK encBBGWordCT)) encBits := by
  realize_ppt [bbgWordDecrypt]

/-! #### Algebraic bridge between word-level and typed BBG '05 objects -/

/-- Lift a typed `BBGMPK P d ℓ` to a `BBGWordMPK P`. -/
@[expose] def bbgWordMPKOfTyped {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ) : BBGWordMPK P where
  desc := d
  u₁ := P.G₁.encode d mpk.u₁
  g₂ := P.G₀.encode d mpk.g₂
  h₀Zero := P.G₀.encode d mpk.h₀Zero
  hsZero := List.ofFn fun i : Fin ℓ => P.G₀.encode d (mpk.hsZero i)
  h₀One := P.G₁.encode d mpk.h₀One
  hsOne := List.ofFn fun i : Fin ℓ => P.G₁.encode d (mpk.hsOne i)

/-- Lift a typed `BBGSK P d` to a `BBGWordSK`. -/
@[expose] def bbgWordSKOfTyped {d : P.G₀.Desc} (sk : BBGSK P d) : BBGWordSK where
  a₀ := P.G₀.encode d sk.a₀
  a₁ := P.G₀.encode d sk.a₁
  bs := sk.bs.map (P.G₀.encode d)

/-- Lift a typed `BBGCT P d` to a `BBGWordCT`. -/
private def bbgWordCTOfTyped {d : P.G₀.Desc} (ct : BBGCT P d) : BBGWordCT where
  c₀ := P.G₁.encode d ct.c₀
  c₁ := P.G₁.encode d ct.c₁
  c₂ := P.GT.encode d ct.c₂

/-- Cast a `BBGWordMSK` into a typed `BBGMSK P d msk.hNats.length`. -/
@[expose] def bbgTypedMSKOf (msk : BBGWordMSK P) : BBGMSK P msk.desc msk.hNats.length where
  α := (msk.αNat : ZMod (P.G₀.order msk.desc))
  β := (msk.βNat : ZMod (P.G₀.order msk.desc))
  δ := (msk.δNat : ZMod (P.G₀.order msk.desc))
  h i := (msk.hNats[i] : ZMod (P.G₀.order msk.desc))

/-- `bbgWordMPKOf` matches `bbgWordMPKOfTyped (bbgMPKOf (bbgTypedMSKOf …))`. -/
theorem bbgWordMPKOf_eq (d : P.G₀.Desc) (α β δ : ℕ) (hs : List ℕ) :
    bbgWordMPKOf P d α β δ hs =
      bbgWordMPKOfTyped P (bbgMPKOf P (bbgTypedMSKOf P ⟨d, α, β, δ, hs⟩)) := by
  refine BBGWordMPK.ext rfl ?_ ?_ ?_ ?_ ?_ ?_
  · simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₁.smul_encode]
  · simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₀.smul_encode]
  · simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₀.smul_encode]
  · refine List.ext_getElem (by simp [bbgWordMPKOf, bbgWordMPKOfTyped]) fun i hi₁ _ => ?_
    simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₀.smul_encode]
  · simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₁.smul_encode]
  · refine List.ext_getElem (by simp [bbgWordMPKOf, bbgWordMPKOfTyped]) fun i hi₁ _ => ?_
    simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₁.smul_encode]

/-- `bbgWordSecretKey` matches `bbgWordSKOfTyped (bbgSecretKey …)`. -/
theorem bbgWordSecretKey_eq (msk : BBGWordMSK P) (ids : List ℕ) (r : ℕ) :
    bbgWordSecretKey P msk ids r =
      bbgWordSKOfTyped P (bbgSecretKey P (bbgTypedMSKOf P msk)
        (ids.map Nat.cast) (r : ZMod (P.G₀.order msk.desc))) := by
  refine BBGWordSK.ext ?_ ?_ ?_
  · simp only [bbgWordSecretKey, bbgWordSKOfTyped, bbgSecretKey, P.G₀.smul_encode,
      ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, bbgTypedMSKOf,
      natCast_add_dotProductNat_eq_bbgIdSum]
  · simp only [bbgWordSecretKey, bbgWordSKOfTyped, bbgSecretKey, P.G₀.smul_encode]
  · refine List.ext_getElem (by simp [bbgWordSecretKey, bbgWordSKOfTyped, bbgSecretKey])
      fun i hi₁ _ => ?_
    simp only [bbgWordSecretKey, List.length_map, List.length_range] at hi₁
    have hk : ids.length + i < msk.hNats.length := by omega
    simp only [bbgWordSecretKey, bbgWordSKOfTyped, bbgSecretKey, bbgTypedMSKOf, List.getElem_map,
      List.getElem_range, List.length_map, hk, ↓reduceDIte, P.G₀.smul_encode, ZMod.natCast_mod,
      Nat.cast_mul, List.getD_eq_getElem?_getD, getElem?_pos, Option.getD_some]
    rfl

private theorem cappedAddFold_hash_ofFamily (F : PrimeOrderGroupFamily) {d : F.Desc} {ℓ : ℕ}
    (h₀ : F.Carrier d) (hs : Fin ℓ → F.Carrier d) (ids : List ℕ) :
    F.cappedAddFold (F.elemLenBound d) d (F.encode d h₀)
        ((List.range ids.length).map fun i =>
          F.smul (d, ids.getD i 0,
            bbgWordGetD (List.ofFn fun j => F.encode d (hs j)) i (F.encode d 0))) =
      F.encode d (h₀ + ∑ i : Fin (ids.map (Nat.cast : ℕ → ZMod (F.order d))).length,
        (ids.map (Nat.cast : ℕ → ZMod (F.order d)))[i.val] •
          if hi : i.val < ℓ then hs ⟨i.val, hi⟩ else 0) := by
  have hmap : ((List.range ids.length).map fun i =>
        F.smul (d, ids.getD i 0,
          bbgWordGetD (List.ofFn fun j => F.encode d (hs j)) i (F.encode d 0))) =
      ((List.range ids.length).map fun i =>
        (ids.getD i 0 : ZMod (F.order d)) •
          if hi : i < ℓ then hs ⟨i, hi⟩ else 0).map (F.encode d) := by
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, bbgWordGetD_eq_getD, List.getD_eq_getElem?_getD]
    split_ifs with h <;> simp [h, F.smul_encode]
  rw [hmap, F.cappedAddFold_eq_encode _ d (F.length_encode_le_elemLenBound d),
    List.map_range_eq_ofFn, List.sum_ofFn]
  congr 2
  refine Finset.sum_bij (fun (i : Fin ids.length) _ => (⟨i.val, by simp⟩ : Fin (ids.map _).length))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := (ids.map _).length)) h))
    (fun j _ => ⟨⟨j.val, by simpa using j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun i _ => by simp [List.getD_eq_getElem?_getD, i.isLt]

/-- Word-level `G₀` identity hash matches `P.G₀.encode d (bbgHash₀ …)`. -/
theorem cappedAddFold_hash₀ {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ) (ids : List ℕ) :
    P.G₀.cappedAddFold (P.G₀.elemLenBound d) d (bbgWordMPKOfTyped P mpk).h₀Zero
        ((List.range ids.length).map fun i =>
          P.G₀.smul (d, ids.getD i 0,
            bbgWordGetD (bbgWordMPKOfTyped P mpk).hsZero i (P.G₀.encode d 0))) =
      P.G₀.encode d (bbgHash₀ P mpk (ids.map Nat.cast)) :=
  cappedAddFold_hash_ofFamily P.G₀ mpk.h₀Zero mpk.hsZero ids

/-- Word-level `G₁` identity hash matches `P.G₁.encode d (bbgHash₁ …)`. -/
theorem cappedAddFold_hash₁ {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ) (ids : List ℕ) :
    P.G₁.toFamily.cappedAddFold (P.G₁.toFamily.elemLenBound d) d (bbgWordMPKOfTyped P mpk).h₀One
        ((List.range ids.length).map fun i =>
          P.G₁.toFamily.smul (d, ids.getD i 0,
            bbgWordGetD (bbgWordMPKOfTyped P mpk).hsOne i (P.G₁.encode d 0))) =
      P.G₁.encode d (bbgHash₁ P mpk (ids.map Nat.cast)) :=
  cappedAddFold_hash_ofFamily P.G₁.toFamily mpk.h₀One mpk.hsOne ids

private theorem bbgWordEncryptDet_eq {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ) (ids : List ℕ)
    (s : ℕ) (m : P.GT.Carrier d) :
    bbgWordEncryptDet P (bbgWordMPKOfTyped P mpk) ids s (P.GT.encode d m) =
      bbgWordCTOfTyped P (bbgCiphertext P mpk (ids.map Nat.cast) (s : ZMod (P.G₀.order d)) m) := by
  refine BBGWordCT.ext ?_ ?_ ?_
  · simp [bbgWordEncryptDet, bbgWordMPKOfTyped, bbgWordCTOfTyped, bbgCiphertext, P.G₁.smul_encode]
  · dsimp only [bbgWordEncryptDet, bbgWordCTOfTyped, bbgCiphertext]
    rw [show (bbgWordMPKOfTyped P mpk).desc = d from rfl, cappedAddFold_hash₁]
    exact P.G₁.smul_encode d s _
  · simp [bbgWordEncryptDet, bbgWordMPKOfTyped, bbgWordCTOfTyped, bbgCiphertext,
      P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode]

private theorem bbgWordDecrypt_eq {d : P.G₀.Desc} (sk : BBGSK P d) (ct : BBGCT P d) :
    bbgWordDecrypt P d (bbgWordSKOfTyped P sk) (bbgWordCTOfTyped P ct) =
      P.GT.encode d (bbgDecrypt P sk ct) := by
  simp only [bbgWordDecrypt, bbgWordSKOfTyped, bbgWordCTOfTyped, P.pairEncoded_encode, bbgDecrypt]
  change P.GT.toFamily.wordSub d (P.GT.toFamily.encode d ct.c₂)
    (P.GT.toFamily.wordSub d (P.GT.toFamily.encode d (P.pair d sk.a₀ ct.c₀))
      (P.GT.toFamily.encode d (P.pair d sk.a₁ ct.c₁))) = _
  rw [P.GT.toFamily.wordSub_encode, P.GT.toFamily.wordSub_encode]

/-- **Word-level BBG '05 decryption correctness**: for any master key pair derived from
`(d, α, β, δ, hs)`, any identity `ids`, exponents `r, s`, and target-group message `m`,
word-level decryption recovers `P.GT.encode d m`. -/
theorem bbgWordDecrypt_encryptDet (d : P.G₀.Desc) (α β δ : ℕ) (hs ids : List ℕ) (r s : ℕ)
    (m : P.GT.Carrier d) :
    bbgWordDecrypt P d (bbgWordSecretKey P ⟨d, α, β, δ, hs⟩ ids r)
        (bbgWordEncryptDet P (bbgWordMPKOf P d α β δ hs) ids s (P.GT.encode d m)) =
      P.GT.encode d m := by
  rw [bbgWordSecretKey_eq, bbgWordMPKOf_eq, bbgWordEncryptDet_eq, bbgWordDecrypt_eq,
    bbgDecrypt_ciphertext]

/-- **Word-level BBG '05 delegation compatibility**: delegating a word-level key for `ids`
(with `ids.length < hs.length`) to `ids ++ [idNext]` with rerandomization `t` produces the exact
word-level secret key with randomness `r + t`. -/
theorem bbgWordDelegateDet_eq (d : P.G₀.Desc) (α β δ : ℕ) (hs ids : List ℕ)
    (hids : ids.length < hs.length) (r idNext t : ℕ) :
    bbgWordDelegateDet P (bbgWordMPKOf P d α β δ hs) ids
        (bbgWordSecretKey P ⟨d, α, β, δ, hs⟩ ids r) idNext t =
      bbgWordSecretKey P ⟨d, α, β, δ, hs⟩ (ids ++ [idNext]) (r + t) := by
  let mskZ := bbgTypedMSKOf P ⟨d, α, β, δ, hs⟩
  let mpkZ := bbgMPKOf P mskZ
  let skZ := bbgSecretKey P mskZ (ids.map Nat.cast) (r : ZMod (P.G₀.order d))
  rw [bbgWordMPKOf_eq, bbgWordSecretKey_eq, bbgWordSecretKey_eq]
  have hhead : bbgWordGetD (bbgWordSKOfTyped P skZ).bs 0 (P.G₀.encode d 0) =
      P.G₀.encode d (skZ.bs.headD 0) := by
    rw [bbgWordGetD_eq_getD]
    cases h : skZ.bs <;> simp [bbgWordSKOfTyped, h]
  have hdel : bbgWordDelegateDet P (bbgWordMPKOfTyped P mpkZ) ids (bbgWordSKOfTyped P skZ)
      idNext t = bbgWordSKOfTyped P (bbgDelegateDet P mpkZ (ids.map Nat.cast) skZ
        (idNext : ZMod (P.G₀.order d)) (t : ZMod (P.G₀.order d))) := by
    refine BBGWordSK.ext ?_ ?_ ?_
    · dsimp only [bbgWordDelegateDet, bbgDelegateDet]
      rw [show (bbgWordMPKOfTyped P mpkZ).desc = d from rfl, cappedAddFold_hash₀, hhead]
      simp only [bbgWordSKOfTyped, bbgWordGetD_eq_getD, bbgWordMPKOfTyped,
        List.getD_eq_getElem?_getD, List.length_ofFn, List.length_map, hids, ↓reduceDIte,
        getElem?_pos, List.getElem_ofFn, Option.getD_some, P.G₀.smul_encode, P.G₀.add_encode]
    · simp only [bbgWordDelegateDet, bbgWordSKOfTyped, bbgWordMPKOfTyped, bbgDelegateDet,
        P.G₀.smul_encode, P.G₀.add_encode]
    · have hlen_bs : skZ.bs.length = hs.length - ids.length := by simp [skZ, bbgSecretKey]
      have hlen_tail : skZ.bs.tail.length = hs.length - (ids.length + 1) := by
        rw [List.length_tail, hlen_bs]
        omega
      refine List.ext_getElem (by simp [bbgWordDelegateDet, bbgWordSKOfTyped, bbgDelegateDet,
          bbgWordMPKOfTyped, hlen_tail]) fun j hj₁ _ => ?_
      simp only [bbgWordDelegateDet, bbgWordMPKOfTyped, List.length_map, List.length_range,
        List.length_ofFn] at hj₁
      have hkj : ids.length + 1 + j < hs.length := by omega
      have hjt : j < skZ.bs.tail.length := by omega
      simp only [bbgWordDelegateDet, bbgWordSKOfTyped, bbgDelegateDet, bbgWordMPKOfTyped,
        List.getElem_map, List.getElem_range, List.getElem_zipWith, ← List.map_tail,
        List.length_map, bbgWordGetD_eq_getD, List.getD_eq_getElem?_getD, List.length_ofFn,
        hkj, ↓reduceDIte, hjt, getElem?_pos, List.getElem_ofFn, Option.getD_some,
        P.G₀.smul_encode, P.G₀.add_encode]
  rw [hdel, bbg_delegateDet_eq_secretKey P mskZ (ids.map Nat.cast) (by simpa using hids)]
  simp only [List.map_append, List.map_cons, List.map_nil, Nat.cast_add]
  rfl

end WordScheme

end Cslib.Crypto.BBGHIBE
