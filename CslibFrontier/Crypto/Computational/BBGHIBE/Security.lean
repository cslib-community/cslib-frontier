/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBGHIBE.Concrete
public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc.BDHE
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level BBG '05 HIBE, strict-PPT BDHE reduction, and asymptotic IND-sID-CPA security

This module equips the Boneh–Boyen–Goh (`BBG '05`) constant-size-ciphertext HIBE scheme
(`CslibFrontier.Crypto.Computational.BBGHIBE`) with bit-string word encodings, uniform strict-PPT
word-level algorithms (`bbgWordSetup`, `bbgWordKeyGen`, `bbgWordEncrypt`), a word-level
selective-ID IND-sID-CPA security game (`bbgWordSelectiveGame`) over
`Encryption.SelectiveIBEAdversaryOf`, a certified strict-PPT reduction `bbgBDHEAdversary` to
`BGWBroadcastEnc.DecisionBDHEHard`, an exact `PMF` law equality linking `bbgBDHEAdversary` to
`bbgSimDistinguisher` (`CslibFrontier.Crypto.Computational.BBGHIBE.Concrete`), and an asymptotic
IND-sID-CPA theorem `bbgWordSelective_of_decisionBDHEHard`.

## Main definitions

* `Cslib.Crypto.BBGHIBE.BBGMPKWord`, `.BBGSKWord`, `.BBGCTWord`: bit-string word structures and
  `enc_structure` encodings for BBG '05 master public keys, secret keys, and ciphertexts.
* `Cslib.Crypto.BBGHIBE.encodeBBGMPK`, `.encodeBBGSK`, `.encodeBBGCT`: canonical encoders from typed
  BBG '05 keys and ciphertexts.
* `Cslib.Crypto.BBGHIBE.isValidBBGIDWord`, `.decodeBBGID`, `.isPrefixBBGID`: canonical
  nonzero-scalar identity word validation, decoding, and prefix testing.
* `Cslib.Crypto.BBGHIBE.bbgWordSetup`, `.bbgWordKeyGen`, `.bbgWordEncrypt`: word-level BBG '05
  setup, key extraction, and encryption algorithms using `sampleExp`.
* `Cslib.Crypto.BBGHIBE.bbgWordSelectiveGame`: asymptotic word-level selective-ID IND-sID-CPA game.
* `Cslib.Crypto.BBGHIBE.bbgBDHEAdversary`: strict-PPT Decision `ℓ`-BDHE distinguisher reduction.

## Main results

* `Cslib.Crypto.BBGHIBE.isPPTOn_bbgWordSetup`, `.isPPTOn_bbgWordKeyGen`,
  `.isPPTOn_bbgWordEncrypt`: uniform strict-PPT certificates for the word-level scheme.
* `Cslib.Crypto.BBGHIBE.isPPT_bbgBDHEAdversary`: uniform strict-PPT certificate for
  `bbgBDHEAdversary`.
* `Cslib.Crypto.BBGHIBE.bbgWordSelective_of_decisionBDHEHard`: asymptotic selective-ID
  IND-sID-CPA security of word-level BBG '05 under `BGWBroadcastEnc.DecisionBDHEHard`.
-/

public section

namespace Cslib.Crypto.BBGHIBE

open Cslib.Crypto Cslib.Crypto.BGWBroadcastEnc Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF PairingGroupFamily Encryption

/-! ### Word encodings and canonical identity codecs -/

/-- Word-level BBG '05 master public key payload. -/
structure BBGMPKWord where
  /-- Encoded `u₁ ∈ G₁`. -/
  u₁Word : List Bool
  /-- Encoded `g₂ ∈ G₀`. -/
  g₂Word : List Bool
  /-- Encoded `h₀Zero ∈ G₀`. -/
  h₀ZeroWord : List Bool
  /-- Encoded `hsZero : Fin ℓ → G₀`. -/
  hsZeroWords : List (List Bool)
  /-- Encoded `h₀One ∈ G₁`. -/
  h₀OneWord : List Bool
  /-- Encoded `hsOne : Fin ℓ → G₁`. -/
  hsOneWords : List (List Bool)

/-- Bit-string encoding for `BBGMPKWord`. -/
enc_structure encBBGMPKWord : BBGMPKWord where
  u₁Word : encBits,
  g₂Word : encBits,
  h₀ZeroWord : encBits,
  hsZeroWords : (encList encBits),
  h₀OneWord : encBits,
  hsOneWords : (encList encBits)

/-- Word-level BBG '05 secret key payload. -/
structure BBGSKWord where
  /-- Encoded `a₀ ∈ G₀`. -/
  a₀Word : List Bool
  /-- Encoded `a₁ ∈ G₀`. -/
  a₁Word : List Bool
  /-- Encoded `bs : List G₀`. -/
  bsWords : List (List Bool)

/-- Bit-string encoding for `BBGSKWord`. -/
enc_structure encBBGSKWord : BBGSKWord where
  a₀Word : encBits,
  a₁Word : encBits,
  bsWords : (encList encBits)

/-- Word-level BBG '05 ciphertext payload. -/
structure BBGCTWord where
  /-- Encoded `c₀ ∈ G₁`. -/
  c₀Word : List Bool
  /-- Encoded `c₁ ∈ G₁`. -/
  c₁Word : List Bool
  /-- Encoded `c₂ ∈ G_T`. -/
  c₂Word : List Bool

/-- Bit-string encoding for `BBGCTWord`. -/
enc_structure encBBGCTWord : BBGCTWord where
  c₀Word : encBits,
  c₁Word : encBits,
  c₂Word : encBits

private def encodeBBGMPKWord (x : BBGMPKWord) : List Bool := encBBGMPKWord x
private def encodeBBGSKWord (x : BBGSKWord) : List Bool := encBBGSKWord x
private def encodeBBGCTWord (x : BBGCTWord) : List Bool := encBBGCTWord x

@[local fun_prop]
private theorem computableInPolyTime_encodeBBGMPKWord {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → BBGMPKWord} (hf : ComputableInPolyTime f encIn encBBGMPKWord) :
    ComputableInPolyTime (fun a => encodeBBGMPKWord (f a)) encIn encBits :=
  hf.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_encodeBBGSKWord {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → BBGSKWord} (hf : ComputableInPolyTime f encIn encBBGSKWord) :
    ComputableInPolyTime (fun a => encodeBBGSKWord (f a)) encIn encBits :=
  hf.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_encodeBBGCTWord {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → BBGCTWord} (hf : ComputableInPolyTime f encIn encBBGCTWord) :
    ComputableInPolyTime (fun a => encodeBBGCTWord (f a)) encIn encBits :=
  hf.of_enc_eq fun _ => rfl

/-- Encode a typed `BBGMPK P d ℓ` as a bit string via `encBBGMPKWord`. -/
@[expose] def encodeBBGMPK (P : PairingGroupFamily) (d : P.G₀.Desc) {ℓ : ℕ}
    (mpk : BBGMPK P d ℓ) : List Bool :=
  encBBGMPKWord
    ⟨P.G₁.encode d mpk.u₁, P.G₀.encode d mpk.g₂, P.G₀.encode d mpk.h₀Zero,
      List.ofFn (fun i => P.G₀.encode d (mpk.hsZero i)), P.G₁.encode d mpk.h₀One,
      List.ofFn (fun i => P.G₁.encode d (mpk.hsOne i))⟩

/-- Encode a typed `BBGSK P d` as a bit string via `encBBGSKWord`. -/
@[expose] def encodeBBGSK (P : PairingGroupFamily) (d : P.G₀.Desc) (sk : BBGSK P d) :
    List Bool :=
  encBBGSKWord ⟨P.G₀.encode d sk.a₀, P.G₀.encode d sk.a₁, sk.bs.map (P.G₀.encode d)⟩

/-- Encode a typed `BBGCT P d` as a bit string via `encBBGCTWord`. -/
@[expose] def encodeBBGCT (P : PairingGroupFamily) (d : P.G₀.Desc) (ct : BBGCT P d) :
    List Bool :=
  encBBGCTWord ⟨P.G₁.encode d ct.c₀, P.G₁.encode d ct.c₁, P.GT.encode d ct.c₂⟩

private def idListDecoder : PartialDecoder (encList encNat) :=
  PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)

private def mpkWordDecoder : PartialDecoder encBBGMPKWord :=
  let bitsDec := PartialDecoder.ofDecoder Decoder.bits
  let listBitsDec := PartialDecoder.list bitsDec
  let prodDec :=
    bitsDec.pair (bitsDec.pair (bitsDec.pair (listBitsDec.pair (bitsDec.pair listBitsDec))))
  PartialDecoder.checked (enc := encBBGMPKWord)
    (fun w =>
      (prodDec.decode w).map fun ⟨u₁, g₂, h₀Z, hsZ, h₀O, hsO⟩ =>
        (⟨u₁, g₂, h₀Z, hsZ, h₀O, hsO⟩ : BBGMPKWord))
    (by
      intro mpk
      rcases mpk with ⟨u₁, g₂, h₀Z, hsZ, h₀O, hsO⟩
      rw [encBBGMPKWord_apply]
      dsimp only [encBBGMPKWordFields]
      rw [PartialDecoder.decode_enc]
      rfl)
    (by
      have _ := prodDec.computable
      realize_ppt)

private def mskWordDecoder :
    PartialDecoder (encProd encNat (encProd encNat (encProd encNat (encList encNat)))) :=
  let natDec := PartialDecoder.ofDecoder Decoder.nat
  natDec.pair (natDec.pair (natDec.pair idListDecoder))

private def isValidIDList (q ℓ : ℕ) (xs : List ℕ) : Bool :=
  decide (xs.length ≤ ℓ) && xs.all (fun k => decide (0 < k) && decide (k < q))

@[local fun_prop]
private theorem computableInPolyTime_isValidIDList {γ : Type} {encIn : γ ↪ List Bool}
    {q ℓ : γ → ℕ} {xs : γ → List ℕ} (hq : ComputableInPolyTime q encIn encNat)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hxs : ComputableInPolyTime xs encIn (encList encNat)) :
    ComputableInPolyTime (fun a => isValidIDList (q a) (ℓ a) (xs a)) encIn encBool := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (0 < p.2) && decide (p.2 < p.1))
      (encProd encNat encNat) encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.snd encNat encNat)).prod
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd encNat encNat)
          (ComputableInPolyTime.fst encNat encNat)))
  have _ := ComputableInPolyTime.allWith h1 hq hxs
  realize_ppt [isValidIDList]

/-- Check whether `w` is a canonical `encList encNat` encoding of a valid nonzero-component
identity of length `≤ ℓ` with every component in `{1, …, q - 1}`. -/
def isValidBBGIDWord (q ℓ : ℕ) (w : List Bool) : Bool :=
  match idListDecoder.decode w with
  | some xs => isValidIDList q ℓ xs
  | none => false

/-- Decode a canonical BBG '05 identity word into `List (ZMod q)`, returning `none` if `w` is
not canonical or fails depth/nonzero bounds. -/
def decodeBBGID (q ℓ : ℕ) (w : List Bool) : Option (List (ZMod q)) :=
  match idListDecoder.decode w with
  | some xs =>
    if isValidIDList q ℓ xs then
      some (xs.map (Nat.cast : ℕ → ZMod q))
    else
      none
  | none => none

/-- Check whether two canonical identity words encode a prefix relation `xs₁ <+: xs₂`. -/
def isPrefixBBGID (w₁ w₂ : List Bool) : Bool :=
  match idListDecoder.decode w₁, idListDecoder.decode w₂ with
  | some xs, some ys => xs == ys.take xs.length
  | _, _ => false

@[local fun_prop]
private theorem computableInPolyTime_isValidBBGIDWord {γ : Type} {encIn : γ ↪ List Bool}
    {q ℓ : γ → ℕ} {w : γ → List Bool} (hq : ComputableInPolyTime q encIn encNat)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary) (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => isValidBBGIDWord (q a) (ℓ a) (w a)) encIn encBool := by
  have _ := idListDecoder.computable
  realize_ppt [isValidBBGIDWord]

@[local fun_prop]
private theorem computableInPolyTime_isPrefixBBGID {γ : Type} {encIn : γ ↪ List Bool}
    {w₁ w₂ : γ → List Bool} (hw₁ : ComputableInPolyTime w₁ encIn encBits)
    (hw₂ : ComputableInPolyTime w₂ encIn encBits) :
    ComputableInPolyTime (fun a => isPrefixBBGID (w₁ a) (w₂ a)) encIn encBool := by
  have _ := idListDecoder.computable
  realize_ppt [isPrefixBBGID]

private theorem isValidBBGIDWord_eq_isSome_decodeBBGID (q ℓ : ℕ) (w : List Bool) :
    isValidBBGIDWord q ℓ w = (decodeBBGID q ℓ w).isSome := by
  dsimp only [isValidBBGIDWord, decodeBBGID]
  cases idListDecoder.decode w with
  | none => rfl
  | some xs => by_cases h : isValidIDList q ℓ xs = true <;> simp [h]

private theorem bbgValidIDBool_of_decodeBBGID {q ℓ : ℕ} {w : List Bool}
    {ID : List (ZMod q)} (h : decodeBBGID q ℓ w = some ID) :
    bbgValidIDBool ℓ ID = true := by
  dsimp only [decodeBBGID] at h
  cases hd : idListDecoder.decode w with
  | none => simp [hd] at h
  | some xs =>
    simp only [hd] at h
    split_ifs at h with hcond
    simp only [Option.some.injEq] at h
    subst h
    simp only [isValidIDList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
    simp only [bbgValidIDBool, List.length_map, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_map]
    refine ⟨hcond.1, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    have hbounds := hcond.2 k hk
    intro hzero
    have hdvd : q ∣ k := (ZMod.natCast_eq_zero_iff k q).mp hzero
    exact Nat.not_dvd_of_pos_of_lt hbounds.1 hbounds.2 hdvd

private theorem decodeBBGID_eq_some_iff {q ℓ : ℕ} {w : List Bool} {ID : List (ZMod q)} :
    decodeBBGID q ℓ w = some ID ↔
      ∃ xs : List ℕ, idListDecoder.decode w = some xs ∧ xs.length ≤ ℓ ∧
        (∀ k ∈ xs, 0 < k ∧ k < q) ∧ ID = xs.map (Nat.cast : ℕ → ZMod q) := by
  dsimp only [decodeBBGID]
  cases hd : idListDecoder.decode w with
  | none => simp
  | some xs =>
    dsimp only
    split_ifs with hcond
    · simp only [isValidIDList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
      constructor
      · intro h
        exact ⟨xs, rfl, hcond.1, hcond.2, (Option.some.inj h).symm⟩
      · rintro ⟨xs', hxs', _, _, hID⟩
        cases Option.some.inj hxs'
        rw [hID]
    · simp only [isValidIDList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, not_and,
        not_forall, not_lt] at hcond
      simp only [false_iff, not_exists, not_and]
      intro xs' hxs' hlen hlt _
      cases Option.some.inj hxs'
      rcases hcond hlen with ⟨k, hk, hbad⟩
      have hqlt := hbad (hlt k hk).1
      exact Nat.not_lt.mpr hqlt (hlt k hk).2

private theorem isPrefixBBGID_eq_decide {q ℓ : ℕ} {w₁ w₂ : List Bool}
    {id₁ id₂ : List (ZMod q)} (h₁ : decodeBBGID q ℓ w₁ = some id₁)
    (h₂ : decodeBBGID q ℓ w₂ = some id₂) :
    isPrefixBBGID w₁ w₂ = decide (id₁ <+: id₂) := by
  obtain ⟨xs₁, hx₁, _, hlt₁, rfl⟩ := decodeBBGID_eq_some_iff.mp h₁
  obtain ⟨xs₂, hx₂, _, hlt₂, rfl⟩ := decodeBBGID_eq_some_iff.mp h₂
  dsimp only [isPrefixBBGID]
  rw [hx₁, hx₂]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  rw [← List.prefix_iff_eq_take]
  constructor
  · exact fun h => h.map _
  · intro h
    obtain ⟨t, ht⟩ := h
    have hlen : xs₁.length ≤ xs₂.length := by
      have := congrArg List.length ht
      simp only [List.length_map, List.length_append] at this
      omega
    refine (List.prefix_iff_eq_take).mpr (List.ext_getElem (by simp [hlen]) fun i hi _ => ?_)
    have hith := congrArg (fun l => l[i]?) ht
    have hi1 : i < xs₁.length := hi
    have hi2 : i < (xs₂.take xs₁.length).length := by simp [hlen, hi]
    have hcast : ((xs₁[i] : ℕ) : ZMod q) = ((xs₂[i] : ℕ) : ZMod q) := by
      rw [List.getElem?_append_left (by simp [hi1]), List.getElem?_map,
        List.getElem?_eq_getElem hi1, List.getElem?_map,
        List.getElem?_eq_getElem (by omega)] at hith
      exact Option.some.inj hith
    have h1 := (hlt₁ xs₁[i] (List.getElem_mem hi1)).2
    have h2 := (hlt₂ xs₂[i] (List.getElem_mem (by omega))).2
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    simpa [List.getElem_take] using hv

/-! ### Word-level BBG '05 algorithms and strict-PPT certificates -/

private noncomputable def bbgWordKeysOfExps (P : PairingGroupFamily) (d : P.G₀.Desc)
    (α β δ : ℕ) (hs : List ℕ) : List Bool :=
  let g₀W := P.G₀.encode d (P.G₀.generator d)
  let g₁W := P.G₁.encode d (P.G₁.generator d)
  encodeBBGMPKWord
    ⟨P.G₁.smul (d, α, g₁W), P.G₀.smul (d, β, g₀W), P.G₀.smul (d, δ, g₀W),
      hs.map (fun h => P.G₀.smul (d, h, g₀W)), P.G₁.smul (d, δ, g₁W),
      hs.map (fun h => P.G₁.smul (d, h, g₁W))⟩

/-- Word-level BBG '05 setup for group `d`, depth `ℓ`, and security parameter `n`. -/
noncomputable def bbgWordSetup (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let α ← P.G₀.sampleExp n d
  let β ← P.G₀.sampleExp n d
  let δ ← P.G₀.sampleExp n d
  let hs ← OracleComp.replicate ℓ (P.G₀.sampleExp n d)
  let mpkW := bbgWordKeysOfExps P d α β δ hs
  let mskW := encProd encNat (encProd encNat (encProd encNat (encList encNat))) (α, β, δ, hs)
  return (mpkW, mskW)

/-- Uniform strict-PPT certificate for `bbgWordSetup`. -/
@[program_certificate]
theorem isPPTOn_bbgWordSetup (P : PairingGroupFamily) :
    IsPPTOn (encProd P.G₀.encDesc (encProd encUnary encUnary)) (encProd encBits encBits)
      (fun ⟨d, ℓ, n⟩ => bbgWordSetup P d ℓ n) := by
  realize_ppt [bbgWordSetup, bbgWordKeysOfExps]

private noncomputable def bbgWordKeyGenDet (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α β δ : ℕ) (hs idList : List ℕ) (r : ℕ) : List Bool :=
  let q := P.G₀.order d
  let g₀W := P.G₀.encode d (P.G₀.generator d)
  let idTerms := (List.range ℓ).map fun i => (idList.getD i 0 * hs.getD i 0) % q
  let idExp := (δ + idTerms.sum) % q
  let a₀ := P.G₀.smul (d, (α * β + r * idExp) % q, g₀W)
  let a₁ := P.G₀.smul (d, r % q, g₀W)
  let bs := (List.range (ℓ - idList.length)).map fun j =>
    if idList.length + j < ℓ then
      P.G₀.smul (d, (r * hs.getD (idList.length + j) 0) % q, g₀W)
    else P.G₀.encode d 0
  encodeBBGSKWord ⟨a₀, a₁, bs⟩

/-- Word-level BBG '05 key generation for `mskWord` and canonical `idWord`. -/
noncomputable def bbgWordKeyGen (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ)
    (mskWord idWord : List Bool) : ProbComp (Option (List Bool)) :=
  match mskWordDecoder.decode mskWord, idListDecoder.decode idWord with
  | some ⟨α, β, δ, hs⟩, some idList =>
    if isValidIDList (P.G₀.order d) ℓ idList then do
      let r ← P.G₀.sampleExp n d
      return some (bbgWordKeyGenDet P d ℓ α β δ hs idList r)
    else
      return none
  | _, _ => return none

/-- Uniform strict-PPT certificate for `bbgWordKeyGen`. -/
@[program_certificate]
theorem isPPTOn_bbgWordKeyGen (P : PairingGroupFamily) :
    IsPPTOn
      (encProd P.G₀.encDesc (encProd encUnary (encProd encUnary (encProd encBits encBits))))
      (encSilentOption encBits)
      (fun ⟨d, ℓ, n, mskWord, idWord⟩ => bbgWordKeyGen P d ℓ n mskWord idWord) := by
  have _ := mskWordDecoder.computable
  have _ := idListDecoder.computable
  realize_ppt [bbgWordKeyGen, bbgWordKeyGenDet]

private noncomputable def bbgWordEncryptDet (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (mpk : BBGMPKWord) (targetList : List ℕ) (mWord : List Bool) (s : ℕ) : List Bool :=
  let c₀ := P.G₁.smul (d, s, P.G₁.encode d (P.G₁.generator d))
  let hsOneTerms := (List.range ℓ).map fun i =>
    P.G₁.smul (d, targetList.getD i 0, mpk.hsOneWords.getD i [])
  let hSum := P.G₁.toFamily.cappedAddFold (P.G₁.toFamily.elemLenBound d) d mpk.h₀OneWord hsOneTerms
  let c₁ := P.G₁.smul (d, s, hSum)
  let c₂ := P.GT.add (d, P.GT.smul (d, s, P.pairEncoded (d, mpk.g₂Word, mpk.u₁Word)), mWord)
  encodeBBGCTWord ⟨c₀, c₁, c₂⟩

/-- Word-level BBG '05 encryption to `targetWord` for plaintext `mWord`. -/
noncomputable def bbgWordEncrypt (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ)
    (mpkWord targetWord mWord : List Bool) : ProbComp (List Bool) :=
  match mpkWordDecoder.decode mpkWord, idListDecoder.decode targetWord with
  | some mpk, some targetList => do
    let s ← P.G₀.sampleExp n d
    return bbgWordEncryptDet P d ℓ mpk targetList mWord s
  | _, _ => return []

/-- Uniform strict-PPT certificate for `bbgWordEncrypt`. -/
@[program_certificate]
theorem isPPTOn_bbgWordEncrypt (P : PairingGroupFamily) :
    IsPPTOn
      (encProd P.G₀.encDesc
        (encProd encUnary (encProd encUnary (encProd encBits (encProd encBits encBits)))))
      encBits
      (fun ⟨d, ℓ, n, mpkWord, targetWord, mWord⟩ =>
        bbgWordEncrypt P d ℓ n mpkWord targetWord mWord) := by
  have _ := mpkWordDecoder.computable
  have _ := idListDecoder.computable
  realize_ppt [bbgWordEncrypt, bbgWordEncryptDet]

private noncomputable def bbgWordKeyOracle (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ)
    (mskWord targetWord : List Bool) (req : Unit × List Bool) : ProbComp (List Bool) :=
  if isValidBBGIDWord (P.G₀.order d) ℓ req.2 && !isPrefixBBGID req.2 targetWord then do
    let skOpt ← bbgWordKeyGen P d ℓ n mskWord req.2
    return encSilentOption encBits skOpt
  else
    return encSilentOption encBits none

private noncomputable def runWordKeyOracle {α : Type}
    (oracle : Unit × List Bool → ProbComp (List Bool)) (prog : FunctionOracleComp Unit α) :
    ProbComp α :=
  Prod.fst <$>
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (fun req => StateT.lift (oracle req)))
      prog).run ()

/-- Asymptotic word-level selective-ID IND-sID-CPA security game for BBG '05 HIBE under depth
schedule `ℓ`, descriptor distribution `setup`, and `G_T` validity predicate `isElemT`. -/
noncomputable def bbgWordSelectiveGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (b : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let ⟨targetWord, st₀⟩ ← ProbComp.eval (A.target n)
  if isValidBBGIDWord (P.G₀.order d) (ℓ n) targetWord then do
    let ⟨mpkWord, mskWord⟩ ← ProbComp.eval (bbgWordSetup P d (ℓ n) n)
    let oracle := bbgWordKeyOracle P d (ℓ n) n mskWord targetWord
    let out₁ ← ProbComp.eval (runWordKeyOracle oracle (A.choose n st₀ mpkWord))
    if isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁) then do
      let ctWord ← ProbComp.eval
        (bbgWordEncrypt P d (ℓ n) n mpkWord targetWord (if b then out₁.msg₁ else out₁.msg₀))
      ProbComp.eval (runWordKeyOracle oracle (A.guess n out₁.state ctWord))
    else
      PMF.pure false
  else
    PMF.pure false

/-! ### Word-level simulator and certified strict-PPT BDHE adversary -/

private def bbgSimFirstDiffNat (xs ys : List ℕ) : Option ℕ :=
  (List.range xs.length).find? fun j => !(decide (xs.getD j 0 = ys.getD j 0))

private noncomputable def bbgSimLbdhePowWord (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (g₁Powers : List (List Bool)) (e : ℕ) : List Bool :=
  if 1 ≤ e ∧ e ≤ ℓ then
    g₁Powers.getD e []
  else if ℓ + 2 ≤ e ∧ e ≤ 2 * ℓ then
    g₁Powers.getD e []
  else
    P.G₀.encode d 0

private noncomputable def bbgSimMPKWord (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (g₁Powers g₂Powers : List (List Bool)) (β' δ' : ℕ) (γs targetIDs : List ℕ) : List Bool :=
  let q := P.G₀.order d
  let g₀W := g₁Powers.getD 0 []
  let g₁W := g₂Powers.getD 0 []
  let cap₀ := P.G₀.elemLenBound d
  let cap₁ := P.G₁.toFamily.elemLenBound d
  let u₁ := g₂Powers.getD 1 []
  let g₂ := P.G₀.add (d, g₁Powers.getD ℓ [], P.G₀.smul (d, β', g₀W))
  let h₀ZeroTerms := (List.range ℓ).map fun i =>
    P.G₀.smul (d, ((q - 1) * targetIDs.getD i 0) % q, g₁Powers.getD (ℓ - i) [])
  let h₀Zero := P.G₀.cappedAddFold cap₀ d (P.G₀.smul (d, δ', g₀W)) h₀ZeroTerms
  let hsZero := (List.range ℓ).map fun i =>
    P.G₀.add (d, P.G₀.smul (d, γs.getD i 0, g₀W), g₁Powers.getD (ℓ - i) [])
  let h₀OneTerms := (List.range ℓ).map fun i =>
    P.G₁.smul (d, ((q - 1) * targetIDs.getD i 0) % q, g₂Powers.getD (ℓ - i) [])
  let h₀One := P.G₁.toFamily.cappedAddFold cap₁ d (P.G₁.smul (d, δ', g₁W)) h₀OneTerms
  let hsOne := (List.range ℓ).map fun i =>
    P.G₁.toFamily.add (d, P.G₁.smul (d, γs.getD i 0, g₁W), g₂Powers.getD (ℓ - i) [])
  encodeBBGMPKWord ⟨u₁, g₂, h₀Zero, hsZero, h₀One, hsOne⟩

private noncomputable def bbgSimCTWord (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (g₁Powers : List (List Bool)) (hWord candWord : List Bool) (β' δ' : ℕ)
    (γs targetIDs : List ℕ) (mWord : List Bool) : List Bool :=
  let q := P.G₀.order d
  let c₁Exp := (δ' + ((List.range ℓ).map fun i => (targetIDs.getD i 0 * γs.getD i 0) % q).sum) % q
  let c₁ := P.G₁.smul (d, c₁Exp, hWord)
  let c₂ := P.GT.add (d, P.GT.add (d, candWord,
    P.GT.smul (d, β', P.pairEncoded (d, g₁Powers.getD 1 [], hWord))), mWord)
  encodeBBGCTWord ⟨hWord, c₁, c₂⟩

private noncomputable def bbgSimKeyAtWord (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (g₁Powers : List (List Bool)) (mpk : BBGMPKWord) (β' δ' : ℕ)
    (γs targetIDs IDs : List ℕ) (j r' : ℕ) : List Bool :=
  let q := P.G₀.order d
  let g₀W := g₁Powers.getD 0 []
  let cap₀ := P.G₀.elemLenBound d
  let diffMod := (IDs.getD j 0 + (q - targetIDs.getD j 0 % q)) % q
  let inv := BinaryGcd.modInv diffMod q
  let C := (δ' + ((List.range ℓ).map fun i => (IDs.getD i 0 * γs.getD i 0) % q).sum) % q
  let yj := g₁Powers.getD (j + 1) []
  let hash₀Terms := (List.range (min IDs.length ℓ)).map fun i =>
    P.G₀.smul (d, IDs.getD i 0, mpk.hsZeroWords.getD i [])
  let hash₀ := P.G₀.cappedAddFold cap₀ d mpk.h₀ZeroWord hash₀Terms
  let a₀Init := P.G₀.cappedAddFold cap₀ d (P.G₀.smul (d, β', g₁Powers.getD 1 []))
    [P.G₀.smul (d, r', hash₀), P.G₀.smul (d, ((q - 1) * ((inv * C) % q)) % q, yj)]
  let crossTerms := (List.range ℓ).map fun i =>
    if decide (i = j) then
      P.G₀.encode d 0
    else
      let Δi := (IDs.getD i 0 + (q - targetIDs.getD i 0 % q)) % q
      P.G₀.smul (d, ((q - 1) * ((inv * Δi) % q)) % q,
        bbgSimLbdhePowWord P d ℓ g₁Powers (ℓ - i + j + 1))
  let a₀ := P.G₀.cappedAddFold cap₀ d a₀Init crossTerms
  let a₁ := P.G₀.add (d, P.G₀.smul (d, r', g₀W), P.G₀.smul (d, (q - inv % q) % q, yj))
  let bs := (List.range (ℓ - IDs.length)).map fun m =>
    if IDs.length + m < ℓ then
      let k := IDs.length + m
      let t₀ := P.G₀.smul (d, r', mpk.hsZeroWords.getD k [])
      let t₁ := P.G₀.smul (d, ((q - 1) * ((inv * γs.getD k 0) % q)) % q, yj)
      let t₂ := P.G₀.smul (d, (q - inv % q) % q,
        bbgSimLbdhePowWord P d ℓ g₁Powers (ℓ - k + j + 1))
      P.G₀.cappedAddFold cap₀ d t₀ [t₁, t₂]
    else
      P.G₀.encode d 0
  encodeBBGSKWord ⟨a₀, a₁, bs⟩

private noncomputable def bbgSimKeyWord (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (g₁Powers : List (List Bool)) (mpkWord : List Bool) (β' δ' : ℕ)
    (γs targetIDs IDs : List ℕ) (r' : ℕ) : List Bool :=
  match mpkWordDecoder.decode mpkWord, bbgSimFirstDiffNat IDs targetIDs with
  | some mpk, some j =>
    if j < ℓ then
      bbgSimKeyAtWord P d ℓ g₁Powers mpk β' δ' γs targetIDs IDs j r'
    else
      encodeBBGSKWord ⟨P.G₀.encode d 0, P.G₀.encode d 0, []⟩
  | _, _ => encodeBBGSKWord ⟨P.G₀.encode d 0, P.G₀.encode d 0, []⟩

private noncomputable def bbgSimReply (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ)
    (g₁Powers : List (List Bool)) (mpkWord : List Bool) (β' δ' : ℕ)
    (γs : List ℕ) (targetWord idWord : List Bool) : ProbComp (List Bool) :=
  match idListDecoder.decode targetWord, idListDecoder.decode idWord with
  | some targetIDs, some IDs =>
    if isValidIDList (P.G₀.order d) ℓ IDs &&
        !(decide (IDs = targetIDs.take IDs.length)) then do
      let r' ← P.G₀.sampleExp n d
      return encSilentOption encBits
        (some (bbgSimKeyWord P d ℓ g₁Powers mpkWord β' δ' γs targetIDs IDs r'))
    else
      return encSilentOption encBits none
  | _, _ => return encSilentOption encBits none

private structure BBGSimCaller (P : PairingGroupFamily) where
  desc : P.G₀.Desc
  depth : ℕ
  secParam : ℕ
  g₁Powers : List (List Bool)
  mpkWord : List Bool
  β' : ℕ
  δ' : ℕ
  γs : List ℕ
  targetWord : List Bool

private enc_structure encBBGSimCaller (P : PairingGroupFamily) : BBGSimCaller P where
  desc : P.G₀.encDesc,
  depth : encUnary,
  secParam : encUnary,
  g₁Powers : (encList encBits),
  mpkWord : encBits,
  β' : encNat,
  δ' : encNat,
  γs : (encList encNat),
  targetWord : encBits

private noncomputable def bbgBDHESetupCaller (P : PairingGroupFamily)
    (n : ℕ) (inp : BDHEInput P) (ℓ : ℕ) (tgtWord : List Bool) :
    ProbComp (BBGSimCaller P × List ℕ) := do
  let d := inp.desc
  let β' ← P.G₀.sampleExp n d
  let δ' ← P.G₀.sampleExp n d
  let γs ← OracleComp.replicate ℓ (P.G₀.sampleExp n d)
  let targetIDs := (idListDecoder.decode tgtWord).getD []
  let mpkWord := bbgSimMPKWord P d ℓ inp.g₁Powers inp.g₂Powers β' δ' γs targetIDs
  return (⟨d, ℓ, n, inp.g₁Powers, mpkWord, β', δ', γs, tgtWord⟩, targetIDs)

private noncomputable def bbgBDHETail (P : PairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (b : Bool)
    (inp : BDHEInput P) (st₀ : List Bool) (caller : BBGSimCaller P) (targetIDs : List ℕ) :
    ProbComp Bool := do
  let oracle : Unit × List Bool → ProbComp (List Bool) := fun req =>
    bbgSimReply P caller.desc caller.depth caller.secParam caller.g₁Powers caller.mpkWord
      caller.β' caller.δ' caller.γs caller.targetWord req.2
  let out₁ ← runWordKeyOracle oracle (A.choose caller.secParam st₀ caller.mpkWord)
  if isElemT (inp.desc, out₁.msg₀) && isElemT (inp.desc, out₁.msg₁) then do
    let ctWord := bbgSimCTWord P inp.desc caller.depth inp.g₁Powers inp.hWord inp.candWord
      caller.β' caller.δ' caller.γs targetIDs (if b then out₁.msg₁ else out₁.msg₀)
    runWordKeyOracle oracle (A.guess caller.secParam out₁.state ctWord)
  else
    return false

private noncomputable def bbgBDHECore (P : PairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (b : Bool)
    (n : ℕ) (inp : BDHEInput P) (ℓ : ℕ) (tgtWord st₀ : List Bool) : ProbComp Bool := do
  let ⟨caller, targetIDs⟩ ← bbgBDHESetupCaller P n inp ℓ tgtWord
  bbgBDHETail P isElemT A b inp st₀ caller targetIDs

/-- Certified word-level Decision `ℓ`-BDHE distinguisher simulating `bbgWordSelectiveGame` for
challenge bit `b`. -/
noncomputable def bbgBDHEAdversary (P : PairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (b : Bool) : BDHEAdversary P :=
  fun n inp => do
  let d := inp.desc
  let ℓ := inp.g₂Powers.length - 1
  if 1 ≤ ℓ then do
    let ⟨tgtWord, st₀⟩ ← A.target n
    if isValidBBGIDWord (P.G₀.order d) ℓ tgtWord then
      bbgBDHECore P isElemT A b n inp ℓ tgtWord st₀
    else
      return false
  else
    return false

@[local fun_prop]
private theorem computableInPolyTime_bbgSimFirstDiffNat {γ : Type} {encIn : γ ↪ List Bool}
    {xs ys : γ → List ℕ} (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hys : ComputableInPolyTime ys encIn (encList encNat)) :
    ComputableInPolyTime (fun a => bbgSimFirstDiffNat (xs a) (ys a)) encIn
      (encSilentOption encUnary) := by
  have hneq :
      ComputableInPolyTime
        (fun p : (List ℕ × List ℕ) × ℕ => !(decide (p.1.1.getD p.2 0 = p.1.2.getD p.2 0)))
        (encProd (encProd (encList encNat) (encList encNat)) encUnary) encBool := by
    have hget1 : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.1.getD p.2 0)
        (encProd (encProd (encList encNat) (encList encNat)) encUnary) encNat := by
      realize_ppt
    have hget2 : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.2.getD p.2 0)
        (encProd (encProd (encList encNat) (encList encNat)) encUnary) encNat := by
      realize_ppt
    have heq := hget1.decide_eq' hget2
    realize_ppt
  have hrange :
      ComputableInPolyTime (fun a => List.range (xs a).length) encIn (encList encUnary) := by
    realize_ppt
  have _ := ComputableInPolyTime.findWith hneq (hxs.prod hys) hrange
  realize_ppt [bbgSimFirstDiffNat]

@[local fun_prop]
private theorem computableInPolyTime_bbgSimKeyWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : BBGSimCaller P × List ℕ × List ℕ × ℕ =>
        bbgSimKeyWord P p.1.desc p.1.depth p.1.g₁Powers p.1.mpkWord p.1.β' p.1.δ' p.1.γs
          p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encBBGSimCaller P) (encProd (encList encNat) (encProd (encList encNat) encNat)))
      encBits := by
  have _ := mpkWordDecoder.computable
  realize_ppt [bbgSimKeyWord, bbgSimKeyAtWord, bbgSimLbdhePowWord]

private theorem isPPTOn_bbgSimReply (P : PairingGroupFamily) :
    IsPPTOn (encProd (encBBGSimCaller P) encBits) encBits
      (fun p : BBGSimCaller P × List Bool =>
        bbgSimReply P p.1.desc p.1.depth p.1.secParam p.1.g₁Powers p.1.mpkWord p.1.β' p.1.δ'
          p.1.γs p.1.targetWord p.2) := by
  have _ := idListDecoder.computable
  have _ := computableInPolyTime_bbgSimKeyWord P
  have hneq :
      ComputableInPolyTime (fun p : List ℕ × List ℕ => !(decide (p.2 = p.1.take p.2.length)))
        (encProd (encList encNat) (encList encNat)) encBool := by
    have htake : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1.take p.2.length)
        (encProd (encList encNat) (encList encNat)) (encList encNat) := by
      realize_ppt
    have heq := (ComputableInPolyTime.snd (encList encNat) (encList encNat)).decide_eq' htake
    realize_ppt
  realize_ppt [bbgSimReply]

@[local fun_prop]
private theorem isPPTOn_run_bbgSimReply (P : PairingGroupFamily) {β γ : Type}
    {encIn : γ ↪ List Bool} {output : β ↪ List Bool}
    {program : ℕ → List Bool → List Bool → FunctionOracleComp Unit β}
    (hprogram : IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) output
      (fun p => program p.1 p.2.1 p.2.2))
    {caller : γ → BBGSimCaller P} {st word : γ → List Bool}
    (hcaller : ComputableInPolyTime caller encIn (encBBGSimCaller P))
    (hst : ComputableInPolyTime st encIn encBits)
    (hword : ComputableInPolyTime word encIn encBits) :
    IsPPTOn encIn output
      (fun a => runWordKeyOracle
        (fun req => bbgSimReply P (caller a).desc (caller a).depth (caller a).secParam
          (caller a).g₁Powers (caller a).mpkWord (caller a).β' (caller a).δ'
          (caller a).γs (caller a).targetWord req.2)
        (program (caller a).secParam (st a) (word a))) := by
  obtain ⟨cR, dR, hR⟩ := (isPPTOn_bbgSimReply P).length_le
  let resources (a : γ) (w : List Bool) : ℕ :=
    cR * ((encProd (encBBGSimCaller P) encBits (caller a, w)).length + 1) ^ dR + 1
  let handler (a : γ) (req : Unit × List Bool) (u : Unit) : ProbComp (List Bool × Unit) :=
    (fun r => (r, u)) <$> bbgSimReply P (caller a).desc (caller a).depth (caller a).secParam
      (caller a).g₁Powers (caller a).mpkWord (caller a).β' (caller a).δ'
      (caller a).γs (caller a).targetWord req.2
  have _ := isPPTOn_bbgSimReply P
  have hhandler : IsPPTOn (encHandlerCall encIn (encFinEnum Unit) encUnit)
      (encProd encBits encUnit) (fun x => handler x.1 x.2.1 x.2.2) := by
    realize_ppt [encHandlerCall, handler]
  have hrun := hprogram.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
    (prepare := fun a => ((caller a).secParam, st a, word a))
    (handler := handler) (initial := fun _ => ()) (resources := resources)
    (by realize_ppt) hhandler (by realize_ppt)
    (fun _ _ => True) (fun _ => trivial) (by realize_ppt [resources])
    (fun a req _ _ res hres => by
      dsimp only [handler] at hres
      supp_cases hres with ⟨r, hr, rfl⟩
      have hrlen := hR (caller a, req.2) r hr
      simp only [encBits_apply] at hrlen
      refine ⟨trivial, by dsimp only [resources]; lia, ?_⟩
      dsimp only [resources]
      enc_len)
  have hhandler_eq : ∀ a : γ,
      handler a = fun req => StateT.lift (bbgSimReply P (caller a).desc (caller a).depth
        (caller a).secParam (caller a).g₁Powers (caller a).mpkWord (caller a).β' (caller a).δ'
        (caller a).γs (caller a).targetWord req.2) := fun a => by
    funext req u
    simp only [handler, StateT.lift, bind_pure_comp]
  exact (hrun.map (f := Prod.fst) (ComputableInPolyTime.fst output encUnit)).congr fun a => by
    dsimp only [runWordKeyOracle]
    rw [hhandler_eq a]

private theorem isPPTOn_bbgBDHESetupCaller (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd (encBDHEInput P) (encProd encUnary encBits)))
      (encProd (encBBGSimCaller P) (encList encNat))
      (fun p => bbgBDHESetupCaller P p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have _ := idListDecoder.computable
  realize_ppt [bbgBDHESetupCaller, bbgSimMPKWord]

private theorem isPPTOn_bbgBDHETail (P : PairingGroupFamily)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (b : Bool) :
    IsPPTOn
      (encProd (encBDHEInput P) (encProd encBits (encProd (encBBGSimCaller P) (encList encNat))))
      encBool (fun p => bbgBDHETail P isElemT A b p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let encTailIn :=
    encProd (encBDHEInput P) (encProd encBits (encProd (encBBGSimCaller P) (encList encNat)))
  have hchoose : IsPPTOn encTailIn (Encryption.encChoiceOut encBits)
      (fun p => runWordKeyOracle
        (fun req => bbgSimReply P p.2.2.1.desc p.2.2.1.depth p.2.2.1.secParam p.2.2.1.g₁Powers
          p.2.2.1.mpkWord p.2.2.1.β' p.2.2.1.δ' p.2.2.1.γs p.2.2.1.targetWord req.2)
        (A.choose p.2.2.1.secParam p.2.1 p.2.2.1.mpkWord)) :=
    isPPTOn_run_bbgSimReply P hA.choose
      (encIn := encTailIn)
      (caller := fun p => p.2.2.1) (st := fun p => p.2.1) (word := fun p => p.2.2.1.mpkWord)
      (by polytime) (by polytime) (by polytime)
  have hguess : IsPPTOn (encProd encTailIn (Encryption.encChoiceOut encBits)) encBool
      (fun p => runWordKeyOracle
        (fun req => bbgSimReply P p.1.2.2.1.desc p.1.2.2.1.depth p.1.2.2.1.secParam
          p.1.2.2.1.g₁Powers p.1.2.2.1.mpkWord p.1.2.2.1.β' p.1.2.2.1.δ' p.1.2.2.1.γs
          p.1.2.2.1.targetWord req.2)
        (A.guess p.1.2.2.1.secParam p.2.state
          (bbgSimCTWord P p.1.1.desc p.1.2.2.1.depth p.1.1.g₁Powers p.1.1.hWord
            p.1.1.candWord p.1.2.2.1.β' p.1.2.2.1.δ' p.1.2.2.1.γs p.1.2.2.2
            (if b then p.2.msg₁ else p.2.msg₀)))) :=
    isPPTOn_run_bbgSimReply P hA.guess
      (encIn := encProd encTailIn (Encryption.encChoiceOut encBits))
      (caller := fun p => p.1.2.2.1) (st := fun p => p.2.state)
      (word := fun p => bbgSimCTWord P p.1.1.desc p.1.2.2.1.depth p.1.1.g₁Powers p.1.1.hWord
        p.1.1.candWord p.1.2.2.1.β' p.1.2.2.1.δ' p.1.2.2.1.γs p.1.2.2.2
        (if b then p.2.msg₁ else p.2.msg₀))
      (by polytime) (by polytime) (by realize_ppt [bbgSimCTWord])
  have hcond : ComputableInPolyTime
      (fun p : (BDHEInput P × List Bool × BBGSimCaller P × List ℕ) ×
          Encryption.ChoiceOut (List Bool) =>
        isElemT (p.1.1.desc, p.2.msg₀) && isElemT (p.1.1.desc, p.2.msg₁))
      (encProd encTailIn (Encryption.encChoiceOut encBits)) encBool := by
    realize_ppt
  exact hchoose.bind_with (IsPPTOn.cond hcond hguess (by realize_ppt))

@[local fun_prop]
private theorem isPPTOn_bbgBDHECore (P : PairingGroupFamily)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (b : Bool) :
    IsPPTOn
      (encProd encUnary (encProd (encBDHEInput P) (encProd encUnary (encProd encBits encBits))))
      encBool (fun p => bbgBDHECore P isElemT A b p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have _ := isPPTOn_bbgBDHESetupCaller P
  have _ := isPPTOn_bbgBDHETail P hT hA b
  realize_ppt [bbgBDHECore]

/-- Uniform strict-PPT certificate for the BBG '05 BDHE reduction `bbgBDHEAdversary`. -/
theorem isPPT_bbgBDHEAdversary (P : PairingGroupFamily)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (b : Bool) :
    (bbgBDHEAdversary P isElemT A b).IsPPT := by
  have _ := hA.target
  have _ := isPPTOn_bbgBDHECore P hT hA b
  realize_ppt [BDHEAdversary.IsPPT, bbgBDHEAdversary]

/-! ### Exact word-to-typed equivalence and BDHE reduction equality -/

private theorem natCast_neg_mul_mod (q x : ℕ) [NeZero q] :
    ((((q - 1) * x % q : ℕ) : ZMod q)) = -(x : ZMod q) := by
  rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (NeZero.pos q), Nat.cast_one,
    ZMod.natCast_self]
  ring

private theorem natCast_sub_mod_self (q a b : ℕ) [NeZero q] :
    (((a + (q - b % q)) % q : ℕ) : ZMod q) = (a : ZMod q) - (b : ZMod q) := by
  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, sub_eq_add_neg]

private theorem bbgPadID_cast (ℓ : ℕ) {q : ℕ} (xs : List ℕ) (i : Fin ℓ) :
    bbgPadID ℓ (xs.map (Nat.cast : ℕ → ZMod q)) i = (xs.getD i.val 0 : ZMod q) := by
  dsimp only [bbgPadID]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i.val]? <;> simp

private theorem list_sum_range_map_natCast (ℓ q : ℕ) (f : ℕ → ℕ) :
    ((((List.range ℓ).map fun i => f i % q).sum : ℕ) : ZMod q) =
      ∑ i : Fin ℓ, (f i.val : ZMod q) := by
  rw [Finset.sum_fin_eq_sum_range]
  have h1 : ∀ k : ℕ, ((((List.range k).map fun i => f i % q).sum : ℕ) : ZMod q) =
      ∑ i ∈ Finset.range k, (f i : ZMod q) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Nat.cast_add, ih,
        Finset.sum_range_succ]
      simp [ZMod.natCast_mod]
  rw [h1 ℓ]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

private theorem bbgWordKeysOfExps_eq_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ℓ : ℕ} (α β δ : ℕ) {hs : List ℕ} (hhs : hs.length = ℓ) :
    bbgWordKeysOfExps P d α β δ hs =
      encodeBBGMPK P d (bbgMPKOf P (ℓ := ℓ) ⟨(α : ZMod (P.G₀.order d)), β, δ,
        fun i => (hs[i.val]'(hhs.symm ▸ i.isLt) : ZMod (P.G₀.order d))⟩) := by
  dsimp only [bbgWordKeysOfExps, encodeBBGMPK, encodeBBGMPKWord, bbgMPKOf]
  simp only [P.G₀.smul_encode, P.G₁.smul_encode]
  congr 1
  simp only [BBGMPKWord.mk.injEq, true_and]
  constructor <;>
  · refine List.ext_getElem (by simp [hhs]) fun i hi _ => ?_
    simp [List.getElem_map, List.getElem_ofFn]

private theorem bbgWordKeyGenDet_eq_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ℓ : ℕ} (α β δ : ℕ) {hs : List ℕ} (hhs : hs.length = ℓ) (idList : List ℕ) (r : ℕ) :
    bbgWordKeyGenDet P d ℓ α β δ hs idList r =
      encodeBBGSK P d (bbgSecretKey P (ℓ := ℓ) ⟨(α : ZMod (P.G₀.order d)), β, δ,
        fun i => (hs[i.val]'(hhs.symm ▸ i.isLt) : ZMod (P.G₀.order d))⟩
        (idList.map Nat.cast) r) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let msk : BBGMSK P d ℓ :=
    ⟨α, β, δ, fun i => (hs[i.val]'(hhs.symm ▸ i.isLt) : ZMod (P.G₀.order d))⟩
  have hidSum :
      (((δ + ((List.range ℓ).map fun i => idList.getD i 0 * hs.getD i 0 % P.G₀.order d).sum) %
        P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) =
      bbgIdSum msk.δ msk.h (idList.map Nat.cast) := by
    rw [bbgIdSum_eq_sum_padID, ZMod.natCast_mod, Nat.cast_add, list_sum_range_map_natCast]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [bbgPadID_cast, Nat.cast_mul, List.getD_eq_getElem?_getD (l := hs),
      List.getElem?_eq_getElem (hhs.symm ▸ i.isLt)]
    rfl
  dsimp only [bbgWordKeyGenDet, encodeBBGSK, encodeBBGSKWord, bbgSecretKey]
  simp only [P.G₀.smul_encode]
  congr 1
  simp only [BBGSKWord.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hidSum]
  · congr 1
    rw [ZMod.natCast_mod]
  · simp only [List.length_map]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_map, List.length_range] at hj
    have hj' : idList.length + j < ℓ := by omega
    simp only [List.getElem_map, List.getElem_range, hj', ↓reduceIte, ↓reduceDIte,
      ZMod.natCast_mod, Nat.cast_mul]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hhs.symm ▸ hj')]
    rfl

private theorem bbgHash₁_eq_sum_padID (P : PairingGroupFamily) (d : P.G₀.Desc) {ℓ : ℕ}
    (mpk : BBGMPK P d ℓ) (ID : List (ZMod (P.G₀.order d))) :
    bbgHash₁ P mpk ID = mpk.h₀One + ∑ i : Fin ℓ, bbgPadID ℓ ID i • mpk.hsOne i := by
  unfold bbgHash₁ bbgPadID
  congr 1
  have hL : ∑ i : Fin ID.length, ID[i] • (if hi : i.val < ℓ then mpk.hsOne ⟨i.val, hi⟩ else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ID.length => i.val < ℓ),
        ID[i] • (if hi : i.val < ℓ then mpk.hsOne ⟨i.val, hi⟩ else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]
  have hR : ∑ i : Fin ℓ, ID.getD i.val 0 • mpk.hsOne i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.val < ID.length),
        ID.getD i.val 0 • mpk.hsOne i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rw [hL, hR]
  refine Finset.sum_bij (fun (i : Fin ID.length) hi =>
      (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin ℓ))
    (fun i _ => by simp [i.isLt])
    (fun _ _ _ _ hij => Fin.ext (congrArg (Fin.val (n := ℓ)) hij))
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, by simp [j.isLt], Fin.ext rfl⟩)
    (fun i hi => by
      have hlt : i.val < ℓ := (Finset.mem_filter.mp hi).2
      simp [hlt, List.getD_eq_getElem?_getD])

private theorem bbgWordEncryptDet_eq_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ℓ : ℕ} (mpk : BBGMPK P d ℓ) {mpkW : BBGMPKWord}
    (hmpk : encodeBBGMPKWord mpkW = encodeBBGMPK P d mpk)
    (targetList : List ℕ) (s : ℕ) (m : P.GT.Carrier d) :
    bbgWordEncryptDet P d ℓ mpkW targetList (P.GT.encode d m) s =
      encodeBBGCT P d (bbgCiphertext P mpk (targetList.map Nat.cast) s m) := by
  have hw := encBBGMPKWord.injective hmpk
  have hu₁ : mpkW.u₁Word = P.G₁.encode d mpk.u₁ := by
    simpa [encodeBBGMPK] using congrArg BBGMPKWord.u₁Word hw
  have hg₂ : mpkW.g₂Word = P.G₀.encode d mpk.g₂ := by
    simpa [encodeBBGMPK] using congrArg BBGMPKWord.g₂Word hw
  have hh₀ : mpkW.h₀OneWord = P.G₁.encode d mpk.h₀One := by
    simpa [encodeBBGMPK] using congrArg BBGMPKWord.h₀OneWord hw
  have hhs : mpkW.hsOneWords = List.ofFn (fun i => P.G₁.encode d (mpk.hsOne i)) := by
    simpa [encodeBBGMPK] using congrArg BBGMPKWord.hsOneWords hw
  have hfold : P.G₁.toFamily.cappedAddFold (P.G₁.toFamily.elemLenBound d) d mpkW.h₀OneWord
      ((List.range ℓ).map fun i => P.G₁.smul (d, targetList.getD i 0, mpkW.hsOneWords.getD i [])) =
      P.G₁.encode d (bbgHash₁ P mpk (targetList.map Nat.cast)) := by
    have hterms : ((List.range ℓ).map fun i =>
        P.G₁.smul (d, targetList.getD i 0, mpkW.hsOneWords.getD i [])) =
        (List.ofFn (fun i : Fin ℓ =>
          bbgPadID ℓ (targetList.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) i •
            mpk.hsOne i)).map (P.G₁.encode d) := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      simp only [hhs, List.getD_eq_getElem?_getD]
      have hlen : i < (List.ofFn (fun k => P.G₁.encode d (mpk.hsOne k))).length := by
        rw [List.length_ofFn]
        exact hi
      rw [List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_ofFn,
        P.G₁.smul_encode, bbgPadID_cast]
      simp only [List.getD_eq_getElem?_getD]
    rw [hh₀, hterms, P.G₁.toFamily.cappedAddFold_eq_encode (P.G₁.toFamily.elemLenBound d) d
      (P.G₁.toFamily.length_encode_le_elemLenBound d), List.sum_ofFn, bbgHash₁_eq_sum_padID]
  dsimp only [bbgWordEncryptDet, encodeBBGCT, encodeBBGCTWord, bbgCiphertext]
  rw [hfold, hu₁, hg₂]
  simp only [P.G₁.smul_encode, P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode]

private theorem bbgSimLbdhePowWord_eq_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ℓ : ℕ} (α : ZMod (P.G₀.order d)) {e : ℕ}
    (he : (1 ≤ e ∧ e ≤ ℓ) ∨ (ℓ + 2 ≤ e ∧ e ≤ 2 * ℓ)) :
    bbgSimLbdhePowWord P d ℓ (bdheG₁Powers P d ℓ α) e =
      P.G₀.encode d (bbgLbdhePow₀ P (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) e) := by
  dsimp only [bbgSimLbdhePowWord, bbgLbdhePow₀]
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have he1 : 1 ≤ e ∧ e ≤ ℓ := ⟨h1, h2⟩
    have hle : e ≤ 2 * ℓ := by omega
    have hne : e ≠ ℓ + 1 := by omega
    simp only [he1, and_self, ↓reduceIte, ↓reduceDIte, getD_bdheG₁Powers P d ℓ α hle hne,
      lbdheY0Low, pkPow, Nat.sub_add_cancel h1]
  · have hnot : ¬ (1 ≤ e ∧ e ≤ ℓ) := by omega
    have he2 : ℓ + 2 ≤ e ∧ e ≤ 2 * ℓ := ⟨h1, h2⟩
    have hle : e ≤ 2 * ℓ := by omega
    have hne : e ≠ ℓ + 1 := by omega
    simp only [hnot, ↓reduceIte, ↓reduceDIte, he2, and_self, getD_bdheG₁Powers P d ℓ α hle hne,
      lbdheY0High, pkPow, show ℓ + 2 + (e - (ℓ + 2)) = e by omega]

private theorem bbgSimMPKWord_h₀_aux (F : PrimeOrderGroupFamily) (d : F.Desc) {ℓ : ℕ}
    [NeZero (F.order d)] (α : ZMod (F.order d)) (δ' : ℕ) (targetIDs : List ℕ)
    (tbl : List (List Bool)) (h0 : tbl.getD 0 [] = F.encode d (F.generator d))
    (hpow : ∀ i < ℓ, tbl.getD (ℓ - i) [] = F.encode d (pkPow (F.generator d) α (ℓ - i))) :
    F.cappedAddFold (F.elemLenBound d) d (F.smul (d, δ', tbl.getD 0 []))
      ((List.range ℓ).map fun i => F.smul (d, ((F.order d - 1) * targetIDs.getD i 0) % F.order d,
        tbl.getD (ℓ - i) [])) =
      F.encode d ((δ' : ZMod (F.order d)) • F.generator d -
        ∑ i : Fin ℓ, bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (F.order d))) i •
          pkPow (F.generator d) α (ℓ - i.val)) := by
  let q := F.order d
  rw [h0, F.smul_encode]
  have hterms : ((List.range ℓ).map fun i => F.smul (d, ((q - 1) * targetIDs.getD i 0) % q,
      tbl.getD (ℓ - i) [])) =
      (List.ofFn fun i : Fin ℓ => -(bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod q)) i) •
        pkPow (F.generator d) α (ℓ - i.val)).map (F.encode d) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [hpow i hi, F.smul_encode, natCast_neg_mul_mod, ← bbgPadID_cast ℓ targetIDs ⟨i, hi⟩]
  rw [hterms, F.cappedAddFold_eq_encode (F.elemLenBound d) d (F.length_encode_le_elemLenBound d),
    List.sum_ofFn, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp [neg_smul]

private theorem bbgSimMPKWord_eq_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ZMod (P.G₀.order d)) (β' δ' : ℕ)
    {γs : List ℕ} (targetIDs : List ℕ) (hγ : γs.length = ℓ) :
    bbgSimMPKWord P d ℓ (bdheG₁Powers P d ℓ α)
        (P.G₁.toFamily.powerTable d ℓ α) β' δ' γs targetIDs =
      encodeBBGMPK P d (bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ'
        (fun i => (γs[i.val]'(hγ.symm ▸ i.isLt) : ZMod (P.G₀.order d)))
        (targetIDs.map Nat.cast)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hg₀ : (bdheG₁Powers P d ℓ α).getD 0 [] = P.G₀.encode d (P.G₀.generator d) := by
    rw [getD_bdheG₁Powers P d ℓ α (k := 0) (Nat.zero_le _) (by omega)]; simp [pkPow]
  have hg₁ : (P.G₁.toFamily.powerTable d ℓ α).getD 0 [] = P.G₁.encode d (P.G₁.generator d) := by
    rw [PrimeOrderGroupFamily.getD_powerTable P.G₁.toFamily d ℓ α (i := 0) (Nat.zero_le ℓ)]; simp
  have hu₁ : (P.G₁.toFamily.powerTable d ℓ α).getD 1 [] =
      P.G₁.encode d (lbdheY1Low P d ℓ α ⟨0, hℓ⟩) := by
    rw [PrimeOrderGroupFamily.getD_powerTable P.G₁.toFamily d ℓ α (i := 1) hℓ]; simp [lbdheY1Low]
  have hg₂ : P.G₀.add (d, (bdheG₁Powers P d ℓ α).getD ℓ [],
      P.G₀.smul (d, β', (bdheG₁Powers P d ℓ α).getD 0 [])) =
      P.G₀.encode d ((lbdheY0Low P d ℓ α ⟨ℓ - 1, by omega⟩) +
        (β' : ZMod (P.G₀.order d)) • P.G₀.generator d) := by
    rw [hg₀, getD_bdheG₁Powers P d ℓ α (k := ℓ) (by omega) (by omega), P.G₀.smul_encode,
      P.G₀.add_encode]
    simp [lbdheY0Low, pkPow, Nat.sub_add_cancel hℓ]
  have hh₀Z := bbgSimMPKWord_h₀_aux P.G₀ d α δ' targetIDs (bdheG₁Powers P d ℓ α) hg₀ fun i hi =>
    getD_bdheG₁Powers P d ℓ α (k := ℓ - i) (by omega) (by omega)
  have hh₀O := bbgSimMPKWord_h₀_aux P.G₁.toFamily d α δ' targetIDs
    (P.G₁.toFamily.powerTable d ℓ α) hg₁ fun i hi =>
    PrimeOrderGroupFamily.getD_powerTable P.G₁.toFamily d ℓ α (i := ℓ - i) (by omega)
  dsimp only [bbgSimMPKWord, encodeBBGMPK, encodeBBGMPKWord, bbgSimMPK]
  simp only [lbdheY0Low, lbdheY1Low, pkPow, show ∀ i : Fin ℓ, ℓ - 1 - i.val + 1 = ℓ - i.val from
    fun i => by omega] at *
  congr 1
  simp only [BBGMPKWord.mk.injEq]
  refine ⟨hu₁, hg₂, hh₀Z, ?_, hh₀O, ?_⟩
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, hg₀,
      getD_bdheG₁Powers P d ℓ α (k := ℓ - i) (by omega) (by omega), P.G₀.smul_encode,
      P.G₀.add_encode, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hγ.symm ▸ hi)]
    simp [pkPow]
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, hg₁,
      PrimeOrderGroupFamily.getD_powerTable P.G₁.toFamily d ℓ α (i := ℓ - i) (by omega),
      P.G₁.smul_encode, P.G₁.add_encode, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hγ.symm ▸ hi)]
    simp

private theorem bbgSimCTWord_eq_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ZMod (P.G₀.order d)) (sG₁ : P.G₁.Carrier d) (Z : P.GT.Carrier d)
    (β' δ' : ℕ) {γs targetIDs : List ℕ} (hγ : γs.length = ℓ) (m : P.GT.Carrier d) :
    bbgSimCTWord P d ℓ (bdheG₁Powers P d ℓ α) (P.G₁.encode d sG₁) (P.GT.encode d Z) β' δ' γs
        targetIDs (P.GT.encode d m) =
      encodeBBGCT P d (bbgSimCT P hℓ (lbdheY0Low P d ℓ α) sG₁ Z β' δ'
        (fun i => (γs[i.val]'(hγ.symm ▸ i.isLt) : ZMod (P.G₀.order d)))
        (targetIDs.map Nat.cast) m) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hc₁ : (((δ' + ((List.range ℓ).map fun i =>
        targetIDs.getD i 0 * γs.getD i 0 % P.G₀.order d).sum) % P.G₀.order d : ℕ) :
        ZMod (P.G₀.order d)) =
      (δ' : ZMod (P.G₀.order d)) + ∑ i : Fin ℓ, bbgPadID ℓ (targetIDs.map Nat.cast) i *
        (γs[i.val]'(hγ.symm ▸ i.isLt) : ZMod (P.G₀.order d)) := by
    rw [ZMod.natCast_mod, Nat.cast_add, list_sum_range_map_natCast]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Nat.cast_mul, bbgPadID_cast]
    rw [List.getD_eq_getElem?_getD (l := γs), List.getElem?_eq_getElem (hγ.symm ▸ i.isLt)]
    rfl
  have hy1 : (bdheG₁Powers P d ℓ α).getD 1 [] = P.G₀.encode d (lbdheY0Low P d ℓ α ⟨0, hℓ⟩) := by
    rw [getD_bdheG₁Powers P d ℓ α (k := 1) (by omega) (by omega)]
    simp [lbdheY0Low, pkPow]
  dsimp only [bbgSimCTWord, encodeBBGCT, encodeBBGCTWord, bbgSimCT]
  simp only [hy1, P.G₁.smul_encode, hc₁, P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode]

private theorem list_find?_congr_mem {α : Type} {p q : α → Bool} :
    ∀ l : List α, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.find?_cons, h x List.mem_cons_self]
    cases q x
    · exact list_find?_congr_mem xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    · rfl

private theorem isValidIDList_getD_lt {q ℓ : ℕ} {xs : List ℕ}
    (hq : 0 < q) (hx : isValidIDList q ℓ xs = true) (j : ℕ) :
    xs.getD j 0 < q := by
  simp only [isValidIDList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx
  by_cases hj : j < xs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact (hx.2 _ (List.getElem_mem hj)).2
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
    exact hq

private theorem bbgSimFirstDiffNat_eq_bbgFirstDiffIdx {q ℓ : ℕ} (hq : 0 < q)
    {xs ys : List ℕ} (hx : isValidIDList q ℓ xs = true) (hy : isValidIDList q ℓ ys = true) :
    bbgSimFirstDiffNat xs ys =
      bbgFirstDiffIdx (xs.map (Nat.cast : ℕ → ZMod q)) (ys.map (Nat.cast : ℕ → ZMod q)) := by
  dsimp only [bbgSimFirstDiffNat, bbgFirstDiffIdx]
  simp only [List.length_map]
  refine list_find?_congr_mem (List.range xs.length) fun j _ => ?_
  have hxj := isValidIDList_getD_lt hq hx j
  have hyj := isValidIDList_getD_lt hq hy j
  have hcast : ((xs.getD j 0 : ℕ) : ZMod q) = ((ys.getD j 0 : ℕ) : ZMod q) ↔
      xs.getD j 0 = ys.getD j 0 := by
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hxj, ZMod.val_natCast_of_lt hyj] at hv
    · intro h; rw [h]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, ne_eq]
  have hgetx :
      (Option.map (Nat.cast : ℕ → ZMod q) xs[j]?).getD 0 = ((xs[j]?.getD 0 : ℕ) : ZMod q) := by
    cases xs[j]? <;> simp
  have hgety :
      (Option.map (Nat.cast : ℕ → ZMod q) ys[j]?).getD 0 = ((ys[j]?.getD 0 : ℕ) : ZMod q) := by
    cases ys[j]? <;> simp
  rw [hgetx, hgety]
  have hcast' : ((xs[j]?.getD 0 : ℕ) : ZMod q) = ((ys[j]?.getD 0 : ℕ) : ZMod q) ↔
      xs[j]?.getD 0 = ys[j]?.getD 0 := by
    simpa [List.getD_eq_getElem?_getD] using hcast
  simp [hcast']

private theorem bbgSimKeyAtWord_diffInv {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ}
    {targetIDs IDs : List ℕ} (htgt : isValidIDList (P.G₀.order d) ℓ targetIDs = true)
    (hID : isValidIDList (P.G₀.order d) ℓ IDs = true) {j : ℕ} (hj : j < ℓ)
    (hdiff : IDs.getD j 0 ≠ targetIDs.getD j 0) :
    (BinaryGcd.modInv ((IDs.getD j 0 + (P.G₀.order d - targetIDs.getD j 0 % P.G₀.order d)) %
        P.G₀.order d) (P.G₀.order d) : ZMod (P.G₀.order d)) =
      (bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩ -
        bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩)⁻¹ := by
  have hprime := P.G₀.prime_order d
  have : NeZero (P.G₀.order d) := ⟨hprime.ne_zero⟩
  have hxjLt := isValidIDList_getD_lt hprime.pos hID j
  have hyjLt := isValidIDList_getD_lt hprime.pos htgt j
  set diffMod := (IDs.getD j 0 + (P.G₀.order d - targetIDs.getD j 0 % P.G₀.order d)) %
    P.G₀.order d
  have hΔj : (diffMod : ZMod (P.G₀.order d)) =
      bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩ -
        bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩ := by
    rw [natCast_sub_mod_self]
    simp [bbgPadID_cast]
  have hΔj_ne : bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩ -
      bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩ ≠ 0 := by
    intro h0
    have hEq :
        (IDs.getD j 0 : ZMod (P.G₀.order d)) = (targetIDs.getD j 0 : ZMod (P.G₀.order d)) := by
      simpa [bbgPadID_cast, sub_eq_zero] using h0
    have hv := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt hxjLt, ZMod.val_natCast_of_lt hyjLt] at hv
    exact hdiff hv
  have hdiff_ne0 : diffMod ≠ 0 := fun h0 => hΔj_ne (by rw [← hΔj, h0, Nat.cast_zero])
  rw [← hΔj]
  exact BinaryGcd.natCast_modInv_eq_inv_of_prime hprime (Nat.pos_of_ne_zero hdiff_ne0)
    (Nat.mod_lt _ hprime.pos)

private theorem bbgSimKeyAtWord_hash₀ {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ}
    (mpk : BBGMPK P d ℓ) {IDs : List ℕ} (hID : isValidIDList (P.G₀.order d) ℓ IDs = true) :
    P.G₀.cappedAddFold (P.G₀.elemLenBound d) d (P.G₀.encode d mpk.h₀Zero)
        ((List.range (min IDs.length ℓ)).map fun i => P.G₀.smul (d, IDs.getD i 0,
          (List.ofFn (fun k => P.G₀.encode d (mpk.hsZero k))).getD i [])) =
      P.G₀.encode d (bbgHash₀ P mpk (IDs.map Nat.cast)) := by
  have hIDlen : IDs.length ≤ ℓ := by
    simpa [isValidIDList] using (Bool.and_eq_true _ _ |>.mp hID).1
  have hterms : ((List.range IDs.length).map fun i => P.G₀.smul (d, IDs.getD i 0,
      (List.ofFn (fun k => P.G₀.encode d (mpk.hsZero k))).getD i [])) =
      (List.ofFn fun i : Fin IDs.length => (IDs[i.val] : ZMod (P.G₀.order d)) •
        (if hi : i.val < ℓ then mpk.hsZero ⟨i.val, hi⟩ else 0)).map (P.G₀.encode d) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    have hil : i < ℓ := Nat.lt_of_lt_of_le hi hIDlen
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem?_getD (l := IDs), List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hil]), Option.getD_some,
      Option.getD_some, List.getElem_ofFn, P.G₀.smul_encode]
    simp [hil]
  rw [Nat.min_eq_left hIDlen, hterms,
    P.G₀.cappedAddFold_eq_encode (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d),
    List.sum_ofFn]
  congr 1
  dsimp only [bbgHash₀]
  congr 1
  refine Finset.sum_bij
    (fun i _ => (⟨i.val, by simp⟩ : Fin (IDs.map Nat.cast).length))
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun j _ => ⟨⟨j.val, by simpa using j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => by simp only [Fin.getElem_fin, List.getElem_map])

private theorem bbgSimKeyAtWord_cross {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ}
    (α : ZMod (P.G₀.order d)) {targetIDs IDs : List ℕ}
    (htgt : isValidIDList (P.G₀.order d) ℓ targetIDs = true)
    (hID : isValidIDList (P.G₀.order d) ℓ IDs = true)
    {j : ℕ} (hj : j < ℓ) (hdiff : IDs.getD j 0 ≠ targetIDs.getD j 0)
    (init : P.G₀.Carrier d) :
    P.G₀.cappedAddFold (P.G₀.elemLenBound d) d (P.G₀.encode d init)
        ((List.range ℓ).map fun i =>
          if decide (i = j) then P.G₀.encode d 0
          else P.G₀.smul (d, ((P.G₀.order d - 1) * ((BinaryGcd.modInv
            ((IDs.getD j 0 + (P.G₀.order d - targetIDs.getD j 0 % P.G₀.order d)) % P.G₀.order d)
            (P.G₀.order d) *
            ((IDs.getD i 0 + (P.G₀.order d - targetIDs.getD i 0 % P.G₀.order d)) % P.G₀.order d)) %
            P.G₀.order d)) % P.G₀.order d,
            bbgSimLbdhePowWord P d ℓ (bdheG₁Powers P d ℓ α) (ℓ - i + j + 1))) =
      P.G₀.encode d (init - ∑ i ∈ Finset.univ.erase (⟨j, hj⟩ : Fin ℓ),
        (((bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩ -
            bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩)⁻¹ *
          (bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) i -
            bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) i)) •
          bbgLbdhePow₀ P (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (ℓ - i.val + j + 1))) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hinv := bbgSimKeyAtWord_diffInv htgt hID hj hdiff
  have hterms : ((List.range ℓ).map fun i =>
      if decide (i = j) then P.G₀.encode d 0
      else P.G₀.smul (d, ((P.G₀.order d - 1) * ((BinaryGcd.modInv
          ((IDs.getD j 0 + (P.G₀.order d - targetIDs.getD j 0 % P.G₀.order d)) % P.G₀.order d)
          (P.G₀.order d) *
        ((IDs.getD i 0 + (P.G₀.order d - targetIDs.getD i 0 % P.G₀.order d)) % P.G₀.order d)) %
          P.G₀.order d)) % P.G₀.order d,
        bbgSimLbdhePowWord P d ℓ (bdheG₁Powers P d ℓ α) (ℓ - i + j + 1))) =
      (List.ofFn fun i : Fin ℓ => if i.val = j then 0 else
        -((bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩ -
            bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩)⁻¹ *
          (bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) i -
            bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) i)) •
          bbgLbdhePow₀ P (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (ℓ - i.val + j + 1)).map
        (P.G₀.encode d) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    by_cases hij : i = j
    · simp [hij]
    · have he : (1 ≤ ℓ - i + j + 1 ∧ ℓ - i + j + 1 ≤ ℓ) ∨
          (ℓ + 2 ≤ ℓ - i + j + 1 ∧ ℓ - i + j + 1 ≤ 2 * ℓ) := by omega
      simp only [↓reduceIte, hij]
      rw [bbgSimLbdhePowWord_eq_encode P d α he, P.G₀.smul_encode, natCast_neg_mul_mod,
        ZMod.natCast_mod, Nat.cast_mul, hinv, natCast_sub_mod_self]
      simp [bbgPadID_cast, neg_smul]
  have hneg : ∑ i : Fin ℓ, (if i.val = j then 0 else
      -((bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩ -
          bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩)⁻¹ *
        (bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) i -
          bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) i)) •
        bbgLbdhePow₀ P (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (ℓ - i.val + j + 1)) =
      -∑ i : Fin ℓ, (if i.val = j then 0 else
        ((bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩ -
            bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩)⁻¹ *
          (bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) i -
            bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) i)) •
          bbgLbdhePow₀ P (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (ℓ - i.val + j + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [hterms, P.G₀.cappedAddFold_eq_encode (P.G₀.elemLenBound d) d
    (P.G₀.length_encode_le_elemLenBound d), List.sum_ofFn, hneg]
  conv_lhs => rw [sub_eq_add_neg]
  conv_rhs => rw [sub_eq_add_neg]
  congr 3
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (⟨j, hj⟩ : Fin ℓ))]
  simp only [↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i.val ≠ j := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
  simp [hne, sub_eq_add_neg]

private theorem bbgSimKeyAtWord_a₀ {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α : ZMod (P.G₀.order d)) (mpk : BBGMPK P d ℓ) (β' δ' : ℕ) {γs targetIDs IDs : List ℕ}
    (hγ : γs.length = ℓ) (htgt : isValidIDList (P.G₀.order d) ℓ targetIDs = true)
    (hID : isValidIDList (P.G₀.order d) ℓ IDs = true) {j : ℕ} (hj : j < ℓ)
    (hdiff : IDs.getD j 0 ≠ targetIDs.getD j 0) (r' : ℕ) :
    P.G₀.cappedAddFold (P.G₀.elemLenBound d) d
        (P.G₀.cappedAddFold (P.G₀.elemLenBound d) d
          (P.G₀.smul (d, β', (bdheG₁Powers P d ℓ α).getD 1 []))
          [P.G₀.smul (d, r', P.G₀.cappedAddFold (P.G₀.elemLenBound d) d (P.G₀.encode d mpk.h₀Zero)
            ((List.range (min IDs.length ℓ)).map fun i => P.G₀.smul (d, IDs.getD i 0,
              (List.ofFn (fun k => P.G₀.encode d (mpk.hsZero k))).getD i []))),
           P.G₀.smul (d, ((P.G₀.order d - 1) * ((BinaryGcd.modInv
             ((IDs.getD j 0 + (P.G₀.order d - targetIDs.getD j 0 % P.G₀.order d)) % P.G₀.order d)
             (P.G₀.order d) *
             ((δ' + ((List.range ℓ).map fun i => IDs.getD i 0 * γs.getD i 0 % P.G₀.order d).sum) %
               P.G₀.order d)) % P.G₀.order d)) % P.G₀.order d,
             (bdheG₁Powers P d ℓ α).getD (j + 1) [])])
        ((List.range ℓ).map fun i =>
          if decide (i = j) then P.G₀.encode d 0
          else P.G₀.smul (d, ((P.G₀.order d - 1) * ((BinaryGcd.modInv
            ((IDs.getD j 0 + (P.G₀.order d - targetIDs.getD j 0 % P.G₀.order d)) % P.G₀.order d)
            (P.G₀.order d) *
            ((IDs.getD i 0 + (P.G₀.order d - targetIDs.getD i 0 % P.G₀.order d)) % P.G₀.order d)) %
            P.G₀.order d)) % P.G₀.order d,
            bbgSimLbdhePowWord P d ℓ (bdheG₁Powers P d ℓ α) (ℓ - i + j + 1))) =
      P.G₀.encode d ((β' : ZMod (P.G₀.order d)) • lbdheY0Low P d ℓ α ⟨0, hℓ⟩ +
        (r' : ZMod (P.G₀.order d)) • bbgHash₀ P mpk (IDs.map Nat.cast) -
        ((bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩ -
            bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩)⁻¹ *
          ((δ' : ZMod (P.G₀.order d)) + ∑ i : Fin ℓ, bbgPadID ℓ (IDs.map Nat.cast) i *
            (γs[i.val]'(hγ ▸ i.isLt) : ZMod (P.G₀.order d)))) • lbdheY0Low P d ℓ α ⟨j, hj⟩ -
        ∑ i ∈ Finset.univ.erase (⟨j, hj⟩ : Fin ℓ),
          (((bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩ -
              bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩)⁻¹ *
            (bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) i -
              bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) i)) •
            bbgLbdhePow₀ P (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (ℓ - i.val + j + 1))) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hinv := bbgSimKeyAtWord_diffInv htgt hID hj hdiff
  have hC : (((δ' + ((List.range ℓ).map fun i =>
        IDs.getD i 0 * γs.getD i 0 % P.G₀.order d).sum) % P.G₀.order d : ℕ) :
        ZMod (P.G₀.order d)) =
      (δ' : ZMod (P.G₀.order d)) + ∑ i : Fin ℓ, bbgPadID ℓ (IDs.map Nat.cast) i *
        (γs[i.val]'(hγ ▸ i.isLt) : ZMod (P.G₀.order d)) := by
    rw [ZMod.natCast_mod, Nat.cast_add, list_sum_range_map_natCast]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Nat.cast_mul, bbgPadID_cast, List.getD_eq_getElem?_getD (l := γs),
      List.getElem?_eq_getElem (hγ.symm ▸ i.isLt)]
    rfl
  have hy₁ : (bdheG₁Powers P d ℓ α).getD 1 [] = P.G₀.encode d (lbdheY0Low P d ℓ α ⟨0, hℓ⟩) := by
    rw [getD_bdheG₁Powers P d ℓ α (k := 1) (by omega) (by omega)]
    simp [lbdheY0Low, pkPow]
  have hyj : (bdheG₁Powers P d ℓ α).getD (j + 1) [] =
      P.G₀.encode d (lbdheY0Low P d ℓ α ⟨j, hj⟩) := by
    rw [getD_bdheG₁Powers P d ℓ α (k := j + 1) (by omega) (by omega)]
    simp [lbdheY0Low, pkPow]
  rw [bbgSimKeyAtWord_hash₀ mpk hID, hy₁, hyj, P.G₀.smul_encode, P.G₀.smul_encode,
    P.G₀.smul_encode]
  have hfold1 : P.G₀.cappedAddFold (P.G₀.elemLenBound d) d
      (P.G₀.encode d ((β' : ZMod (P.G₀.order d)) • lbdheY0Low P d ℓ α ⟨0, hℓ⟩))
      [P.G₀.encode d ((r' : ZMod (P.G₀.order d)) • bbgHash₀ P mpk (IDs.map Nat.cast)),
       P.G₀.encode d (((((P.G₀.order d - 1) * ((BinaryGcd.modInv ((IDs.getD j 0 + (P.G₀.order d -
         targetIDs.getD j 0 % P.G₀.order d)) % P.G₀.order d) (P.G₀.order d) *
         ((δ' + (List.map (fun i => IDs.getD i 0 * γs.getD i 0 % P.G₀.order d)
           (List.range ℓ)).sum) % P.G₀.order d)) % P.G₀.order d)) % P.G₀.order d : ℕ) :
         ZMod (P.G₀.order d)) • lbdheY0Low P d ℓ α ⟨j, hj⟩)] =
      P.G₀.encode d ((β' : ZMod (P.G₀.order d)) • lbdheY0Low P d ℓ α ⟨0, hℓ⟩ +
        (r' : ZMod (P.G₀.order d)) • bbgHash₀ P mpk (IDs.map Nat.cast) -
        ((bbgPadID ℓ (IDs.map Nat.cast) ⟨j, hj⟩ -
            bbgPadID ℓ (targetIDs.map Nat.cast) ⟨j, hj⟩)⁻¹ *
          ((δ' : ZMod (P.G₀.order d)) + ∑ i : Fin ℓ, bbgPadID ℓ (IDs.map Nat.cast) i *
            (γs[i.val]'(hγ ▸ i.isLt) : ZMod (P.G₀.order d)))) •
          lbdheY0Low P d ℓ α ⟨j, hj⟩) := by
    rw [← List.map_singleton (f := P.G₀.encode d), ← List.map_cons,
      P.G₀.cappedAddFold_eq_encode (P.G₀.elemLenBound d) d
        (P.G₀.length_encode_le_elemLenBound d)]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    rw [natCast_neg_mul_mod]
    simp only [ZMod.natCast_mod, Nat.cast_mul, hinv, hC, neg_smul, sub_eq_add_neg, add_assoc]
  rw [hfold1]
  exact bbgSimKeyAtWord_cross α htgt hID hj hdiff _

private theorem bbgSimKeyAtWord_bs {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ}
    (α : ZMod (P.G₀.order d)) (mpk : BBGMPK P d ℓ) {γs targetIDs IDs : List ℕ}
    (hγ : γs.length = ℓ) (htgt : isValidIDList (P.G₀.order d) ℓ targetIDs = true)
    (hID : isValidIDList (P.G₀.order d) ℓ IDs = true) {j : ℕ} (hj : j < ℓ) (hjx : j < IDs.length)
    (hdiff : IDs.getD j 0 ≠ targetIDs.getD j 0) (r' : ℕ) :
    ((List.range (ℓ - IDs.length)).map fun m =>
      if IDs.length + m < ℓ then
        P.G₀.cappedAddFold (P.G₀.elemLenBound d) d
          (P.G₀.smul (d, r', (List.ofFn (fun i => P.G₀.encode d (mpk.hsZero i))).getD
            (IDs.length + m) []))
          [P.G₀.smul (d, ((P.G₀.order d - 1) * ((BinaryGcd.modInv
            ((IDs.getD j 0 + (P.G₀.order d - targetIDs.getD j 0 % P.G₀.order d)) % P.G₀.order d)
            (P.G₀.order d) * γs.getD (IDs.length + m) 0) % P.G₀.order d)) % P.G₀.order d,
            (bdheG₁Powers P d ℓ α).getD (j + 1) []),
           P.G₀.smul (d, (P.G₀.order d - BinaryGcd.modInv
             ((IDs.getD j 0 + (P.G₀.order d - targetIDs.getD j 0 % P.G₀.order d)) % P.G₀.order d)
             (P.G₀.order d) % P.G₀.order d) % P.G₀.order d,
            bbgSimLbdhePowWord P d ℓ (bdheG₁Powers P d ℓ α) (ℓ - (IDs.length + m) + j + 1))]
      else P.G₀.encode d 0) =
      (List.ofFn fun m : Fin (ℓ - (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))).length) =>
        P.G₀.encode d ((r' : ZMod (P.G₀.order d)) •
          mpk.hsZero ⟨(IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))).length + m.val,
            Nat.add_lt_of_lt_sub' m.isLt⟩ -
          ((bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩ -
              bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩)⁻¹ *
            (γs[(IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))).length + m.val]'(
              hγ.symm ▸ Nat.add_lt_of_lt_sub' m.isLt) : ZMod (P.G₀.order d))) •
            lbdheY0Low P d ℓ α ⟨j, hj⟩ -
          (bbgPadID ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩ -
              bbgPadID ℓ (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) ⟨j, hj⟩)⁻¹ •
            bbgLbdhePow₀ P (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α)
              (ℓ - ((IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))).length + m.val) + j + 1))) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hinv := bbgSimKeyAtWord_diffInv htgt hID hj hdiff
  have hyj : (bdheG₁Powers P d ℓ α).getD (j + 1) [] =
      P.G₀.encode d (lbdheY0Low P d ℓ α ⟨j, hj⟩) := by
    rw [getD_bdheG₁Powers P d ℓ α (k := j + 1) (by omega) (by omega)]
    simp [lbdheY0Low, pkPow]
  refine List.ext_getElem (by simp) fun m hm _ => ?_
  simp only [List.length_map, List.length_range] at hm
  have hk : IDs.length + m < ℓ := by omega
  have he : (1 ≤ ℓ - (IDs.length + m) + j + 1 ∧ ℓ - (IDs.length + m) + j + 1 ≤ ℓ) ∨
      (ℓ + 2 ≤ ℓ - (IDs.length + m) + j + 1 ∧ ℓ - (IDs.length + m) + j + 1 ≤ 2 * ℓ) := by
    left; omega
  simp only [List.getElem_map, List.getElem_range, hk, ↓reduceIte, List.getElem_ofFn]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk]), Option.getD_some,
    List.getElem_ofFn, hyj, bbgSimLbdhePowWord_eq_encode P d α he, P.G₀.smul_encode,
    P.G₀.smul_encode, P.G₀.smul_encode]
  rw [← List.map_singleton (f := P.G₀.encode d), ← List.map_cons,
    P.G₀.cappedAddFold_eq_encode (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)]
  have hgk : (γs.getD (IDs.length + m) 0 : ZMod (P.G₀.order d)) =
      (γs[IDs.length + m]'(hγ ▸ hk) : ZMod (P.G₀.order d)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hγ ▸ hk)]
    rfl
  simp only [List.sum_cons, List.sum_nil, add_zero]
  rw [natCast_neg_mul_mod]
  simp only [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_sub_mod_eq_neg, hinv, hgk, neg_smul,
    sub_eq_add_neg, add_assoc, List.length_map]

private theorem bbgSimKeyAtWord_eq_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ZMod (P.G₀.order d)) (mpk : BBGMPK P d ℓ) (β' δ' : ℕ)
    {γs targetIDs IDs : List ℕ} (hγ : γs.length = ℓ)
    (htgt : isValidIDList (P.G₀.order d) ℓ targetIDs = true)
    (hID : isValidIDList (P.G₀.order d) ℓ IDs = true)
    {j : ℕ} (hj : j < ℓ) (hjx : j < IDs.length) (hdiff : IDs.getD j 0 ≠ targetIDs.getD j 0)
    (r' : ℕ) :
    bbgSimKeyAtWord P d ℓ (bdheG₁Powers P d ℓ α)
        ⟨P.G₁.encode d mpk.u₁, P.G₀.encode d mpk.g₂, P.G₀.encode d mpk.h₀Zero,
          List.ofFn (fun i => P.G₀.encode d (mpk.hsZero i)), P.G₁.encode d mpk.h₀One,
          List.ofFn (fun i => P.G₁.encode d (mpk.hsOne i))⟩
        β' δ' γs targetIDs IDs j r' =
      encodeBBGSK P d (bbgSimKeyAt P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) mpk β' δ'
        (fun i => (γs[i.val]'(hγ ▸ i.isLt) : ZMod (P.G₀.order d)))
        (targetIDs.map Nat.cast) (IDs.map Nat.cast) j hj r') := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hinv := bbgSimKeyAtWord_diffInv htgt hID hj hdiff
  have hg₀ : (bdheG₁Powers P d ℓ α).getD 0 [] = P.G₀.encode d (P.G₀.generator d) := by
    rw [getD_bdheG₁Powers P d ℓ α (k := 0) (Nat.zero_le _) (by omega)]
    simp [pkPow]
  have hyj : (bdheG₁Powers P d ℓ α).getD (j + 1) [] =
      P.G₀.encode d (lbdheY0Low P d ℓ α ⟨j, hj⟩) := by
    rw [getD_bdheG₁Powers P d ℓ α (k := j + 1) (by omega) (by omega)]
    simp [lbdheY0Low, pkPow]
  dsimp only [bbgSimKeyAtWord, encodeBBGSK, encodeBBGSKWord, bbgSimKeyAt]
  congr 1
  rw [bbgSimKeyAtWord_a₀ hℓ α mpk β' δ' hγ htgt hID hj hdiff r',
    bbgSimKeyAtWord_bs α mpk hγ htgt hID hj hjx hdiff r']
  simp only [BBGSKWord.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · rw [hg₀, hyj, P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.add_encode,
      ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, hinv, neg_smul]
    simp only [sub_eq_add_neg]
  · refine List.ext_getElem (by simp) fun k hk _ => ?_
    simp only [List.length_ofFn, List.length_map] at hk
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    have hlt : (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))).length + k < ℓ := by
      simp only [List.length_map]
      omega
    simp only [hlt, ↓reduceDIte]

private theorem bbgSimKeyWord_eq_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (α : ZMod (P.G₀.order d)) (mpk : BBGMPK P d ℓ) (β' δ' : ℕ)
    {γs targetIDs IDs : List ℕ} (hγ : γs.length = ℓ)
    (htgt : isValidIDList (P.G₀.order d) ℓ targetIDs = true)
    (hID : isValidIDList (P.G₀.order d) ℓ IDs = true) (r' : ℕ) :
    bbgSimKeyWord P d ℓ (bdheG₁Powers P d ℓ α) (encodeBBGMPK P d mpk) β' δ' γs targetIDs IDs r' =
      encodeBBGSK P d (bbgSimKey P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) mpk β' δ'
        (fun i => (γs[i.val]'(hγ ▸ i.isLt) : ZMod (P.G₀.order d)))
        (targetIDs.map Nat.cast) (IDs.map Nat.cast) r') := by
  have hdec : mpkWordDecoder.decode (encodeBBGMPK P d mpk) =
      some ⟨P.G₁.encode d mpk.u₁, P.G₀.encode d mpk.g₂, P.G₀.encode d mpk.h₀Zero,
        List.ofFn (fun i => P.G₀.encode d (mpk.hsZero i)), P.G₁.encode d mpk.h₀One,
        List.ofFn (fun i => P.G₁.encode d (mpk.hsOne i))⟩ := by
    exact mpkWordDecoder.decode_enc _
  have hq := (P.G₀.prime_order d).pos
  dsimp only [bbgSimKeyWord, bbgSimKey]
  rw [hdec, bbgSimFirstDiffNat_eq_bbgFirstDiffIdx hq hID htgt]
  cases hfind : bbgFirstDiffIdx (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
      (targetIDs.map Nat.cast) with
  | none =>
    simp [encodeBBGSK, encodeBBGSKWord]
  | some j =>
    dsimp only
    by_cases hj : j < ℓ
    · have hfindNat : bbgSimFirstDiffNat IDs targetIDs = some j := by
        rwa [bbgSimFirstDiffNat_eq_bbgFirstDiffIdx hq hID htgt]
      have hjx : j < IDs.length := List.mem_range.mp (List.mem_of_find?_eq_some hfindNat)
      have hdiff : IDs.getD j 0 ≠ targetIDs.getD j 0 := by
        simpa using List.find?_some hfindNat
      simp only [hj, ↓reduceIte, ↓reduceDIte]
      exact bbgSimKeyAtWord_eq_encode P d hℓ α mpk β' δ' hγ htgt hID hj hjx hdiff r'
    · simp [hj, encodeBBGSK, encodeBBGSKWord]

private noncomputable def toTypedKeyHandler (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (req : Unit × List Bool) : ProbOracleComp (bbgKeySpec P d) (List Bool) :=
  match decodeBBGID (P.G₀.order d) ℓ req.2 with
  | some ID =>
    (fun skOpt => encSilentOption encBits (skOpt.map (encodeBBGSK P d))) <$>
      ProbOracleComp.query ID
  | none => return encSilentOption encBits none

private noncomputable def toTypedProg (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    {α : Type} (prog : FunctionOracleComp Unit α) : ProbOracleComp (bbgKeySpec P d) α :=
  ProbOracleComp.simulate (toTypedKeyHandler P d ℓ) prog

open Classical in
private noncomputable def decodeGT (P : PairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) : P.GT.Carrier d :=
  if h : w ∈ Set.range (P.GT.encode d) then Classical.choose h else 0

private theorem encode_decodeGT {P : PairingGroupFamily} {d : P.G₀.Desc} {w : List Bool}
    (hw : w ∈ Set.range (P.GT.encode d)) : P.GT.encode d (decodeGT P d w) = w := by
  simp only [decodeGT, hw, ↓reduceDIte]
  exact Classical.choose_spec hw

@[reducible] private noncomputable def toTypedBBGSelectiveAdversary (P : PairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) (d : P.G₀.Desc) (ℓ : ℕ) :
    BBGSelectiveAdversary P d ℓ where
  TargetState := Bool × List Bool
  GuessState := Bool × List Bool
  target := do
    let ⟨tgtWord, st₀⟩ ← A.target n
    match decodeBBGID (P.G₀.order d) ℓ tgtWord with
    | some targetID => return (targetID, (true, st₀))
    | none => return (List.replicate (ℓ + 1) 1, (false, st₀))
  choose st₀ mpk := do
    let out₁ ← toTypedProg P d ℓ (A.choose n st₀.2 (encodeBBGMPK P d mpk))
    let ok := isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁)
    return ⟨decodeGT P d out₁.msg₀, decodeGT P d out₁.msg₁, (ok, out₁.state)⟩
  guess st₁ ct :=
    if st₁.1 then
      toTypedProg P d ℓ (A.guess n st₁.2 (encodeBBGCT P d ct))
    else
      return false

private theorem runWordKeyOracle_eq_run {α : Type}
    (oracle : Unit × List Bool → ProbComp (List Bool)) (prog : FunctionOracleComp Unit α) :
    runWordKeyOracle oracle prog = prog.run oracle := by
  dsimp only [runWordKeyOracle, ProbOracleComp.run]
  have hlift : (fun q => StateT.lift (σ := Unit)
      (OracleComp.sumHandler ProbComp.unifFin oracle q)) =
      OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (fun req => StateT.lift (oracle req)) := by
    funext q
    cases q <;> rfl
  rw [← hlift, OracleComp.run_interpret_lift, Functor.map_map]
  simp

private theorem eval_runWordKeyOracle_eq_run_toTypedProg {α : Type} (P : PairingGroupFamily)
    (d : P.G₀.Desc) (ℓ : ℕ) (wordOracle : Unit × List Bool → ProbComp (List Bool))
    (typedOracle : List (ZMod (P.G₀.order d)) → ProbComp (Option (BBGSK P d)))
    (hstep : ∀ idWord,
      (match decodeBBGID (P.G₀.order d) ℓ idWord with
      | some ID =>
        (fun skOpt => encSilentOption encBits (skOpt.map (encodeBBGSK P d))) <$> typedOracle ID
      | none => return encSilentOption encBits none) = wordOracle ((), idWord))
    (prog : FunctionOracleComp Unit α) :
    ProbComp.eval (runWordKeyOracle wordOracle prog) =
      ProbComp.eval ((toTypedProg P d ℓ prog).run typedOracle) := by
  rw [runWordKeyOracle_eq_run, toTypedProg, ProbOracleComp.run_simulate]
  congr 1
  congr 1
  funext ⟨fst, idWord⟩
  symm
  dsimp only [toTypedKeyHandler]
  cases h : decodeBBGID (P.G₀.order d) ℓ idWord with
  | none => simpa [h] using hstep idWord
  | some ID =>
    simp only [ProbOracleComp.run_map, ProbOracleComp.run_query]
    simpa [h] using hstep idWord

private theorem mem_support_replicate_length {α : Type} :
    ∀ (count : ℕ) (prog : ProbComp α) (xs : List α),
      xs ∈ (ProbComp.eval (OracleComp.replicate count prog)).support → xs.length = count
  | 0, _, xs, hx => by
    simp only [OracleComp.replicate_zero, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hx
    simp [hx]
  | count + 1, prog, xs, hx => by
    rw [OracleComp.replicate_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hx
    rcases hx with ⟨y, _, hy⟩
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hy
    rcases hy with ⟨ys, hys, rfl⟩
    simp [mem_support_replicate_length count prog ys hys]

private theorem bbgSimReply_eq_toTyped_oracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (n : ℕ) (α : ZMod (P.G₀.order d)) (β' δ' : ℕ)
    {γs targetIDs : List ℕ} (hγ : γs.length = ℓ)
    {tgtWord : List Bool}
    (htgt : decodeBBGID (P.G₀.order d) ℓ tgtWord = some (targetIDs.map Nat.cast))
    (htidList : idListDecoder.decode tgtWord = some targetIDs)
    (htidValid : isValidIDList (P.G₀.order d) ℓ targetIDs = true)
    (idWord : List Bool) :
    let mpk := bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ'
      (fun i => (γs[i.val]'(hγ ▸ i.isLt) : ZMod (P.G₀.order d))) (targetIDs.map Nat.cast)
    (match decodeBBGID (P.G₀.order d) ℓ idWord with
    | some ID =>
      (fun skOpt => encSilentOption encBits (skOpt.map (encodeBBGSK P d))) <$>
        bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) mpk β' δ'
          (fun i => (γs[i.val]'(hγ ▸ i.isLt) : ZMod (P.G₀.order d))) (targetIDs.map Nat.cast) ID
          (some ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d))
    | none => return encSilentOption encBits none) =
      bbgSimReply P d ℓ n (bdheG₁Powers P d ℓ α)
        (bbgSimMPKWord P d ℓ (bdheG₁Powers P d ℓ α) (P.G₁.toFamily.powerTable d ℓ α)
          β' δ' γs targetIDs)
        β' δ' γs tgtWord idWord := by
  have hmpk := bbgSimMPKWord_eq_encode P d hℓ α β' δ' targetIDs hγ
  dsimp only [bbgSimReply, decodeBBGID]
  rw [htidList]
  cases hid : idListDecoder.decode idWord with
  | none => simp
  | some IDs =>
    dsimp only
    by_cases hIDv : isValidIDList (P.G₀.order d) ℓ IDs = true
    · have hIDdec : decodeBBGID (P.G₀.order d) ℓ idWord = some (IDs.map Nat.cast) := by
        simp [decodeBBGID, hid, hIDv]
      have hIDbbg : bbgValidIDBool ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) = true :=
        bbgValidIDBool_of_decodeBBGID hIDdec
      have hpref : decide (IDs = targetIDs.take IDs.length) =
          decide ((IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) <+:
            (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d)))) := by
        have hp := isPrefixBBGID_eq_decide hIDdec htgt
        dsimp only [isPrefixBBGID] at hp
        rw [hid, htidList] at hp
        apply Bool.eq_iff_iff.mpr
        simpa [beq_iff_eq] using Bool.eq_iff_iff.mp hp
      simp only [hIDv, ↓reduceIte, Bool.true_and, hpref]
      by_cases hnp : decide ((IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) <+:
          (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d)))) = false
      · simp only [bbgSimKeyOracle, hIDbbg, Bool.true_and, hnp, Bool.not_false, ↓reduceIte,
          bind_map_left, map_bind]
        congr 1 with r'
        rw [hmpk, bbgSimKeyWord_eq_encode P d hℓ α _ β' δ' hγ htidValid hIDv r']
        simp
      · have htrue : decide ((IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) <+:
            (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d)))) = true :=
          Bool.eq_true_of_not_eq_false hnp
        simp [bbgSimKeyOracle, hIDbbg, htrue]
    · simp [hIDv]

private theorem eval_bbgBDHETail_eq_simBody (P : PairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (hT_sound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (b : Bool) (n : ℕ) (d : P.G₀.Desc)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (α s : ZMod (P.G₀.order d)) (Z : P.GT.Carrier d)
    (β' δ' : ℕ) {γs targetIDs : List ℕ} (hγ : γs.length = ℓ)
    {tgtWord st₀ : List Bool}
    (htgt : decodeBBGID (P.G₀.order d) ℓ tgtWord = some (targetIDs.map Nat.cast))
    (htidList : idListDecoder.decode tgtWord = some targetIDs)
    (htidValid : isValidIDList (P.G₀.order d) ℓ targetIDs = true) :
    let mpkWord := bbgSimMPKWord P d ℓ (bdheG₁Powers P d ℓ α)
      (P.G₁.toFamily.powerTable d ℓ α) β' δ' γs targetIDs
    let caller : BBGSimCaller P :=
      ⟨d, ℓ, n, bdheG₁Powers P d ℓ α, mpkWord, β', δ', γs, tgtWord⟩
    let inp : BDHEInput P :=
      ⟨d, bdheG₁Powers P d ℓ α, P.G₁.toFamily.powerTable d ℓ α,
        P.G₁.encode d (s • P.G₁.generator d), P.GT.encode d Z⟩
    let mpk := bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ'
      (fun i => (γs[i.val]'(hγ ▸ i.isLt) : ZMod (P.G₀.order d))) (targetIDs.map Nat.cast)
    let oracle := bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) mpk β' δ'
      (fun i => (γs[i.val]'(hγ ▸ i.isLt) : ZMod (P.G₀.order d))) (targetIDs.map Nat.cast)
      (expSampler := some ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d))
    ProbComp.eval (bbgBDHETail P isElemT A b inp st₀ caller targetIDs) =
      ProbComp.eval (do
        let choice ← ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose (true, st₀) mpk).run
          oracle
        let ct := bbgSimCT P hℓ (lbdheY0Low P d ℓ α) (s • P.G₁.generator d) Z β' δ'
          (fun i => (γs[i.val]'(hγ ▸ i.isLt) : ZMod (P.G₀.order d))) (targetIDs.map Nat.cast)
          (if b then choice.m₁ else choice.m₀)
        ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state ct).run oracle) := by
  have hmpk := bbgSimMPKWord_eq_encode P d hℓ α β' δ' targetIDs hγ
  have hstep := fun idWord =>
    bbgSimReply_eq_toTyped_oracle P d hℓ n α β' δ' hγ htgt htidList htidValid idWord
  have hch := eval_runWordKeyOracle_eq_run_toTypedProg P d ℓ
    (fun req => bbgSimReply P d ℓ n (bdheG₁Powers P d ℓ α)
      (bbgSimMPKWord P d ℓ (bdheG₁Powers P d ℓ α) (P.G₁.toFamily.powerTable d ℓ α)
        β' δ' γs targetIDs) β' δ' γs tgtWord req.2)
    (fun ID => bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α)
      (bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ'
        (fun i => (γs[i.val]'(hγ ▸ i.isLt) : ZMod (P.G₀.order d))) (targetIDs.map Nat.cast))
      β' δ' (fun i => (γs[i.val]'(hγ ▸ i.isLt) : ZMod (P.G₀.order d))) (targetIDs.map Nat.cast)
      ID (some ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d)))
    (fun idWord => by simpa using hstep idWord)
    (A.choose n st₀ (bbgSimMPKWord P d ℓ (bdheG₁Powers P d ℓ α) (P.G₁.toFamily.powerTable d ℓ α)
      β' δ' γs targetIDs))
  dsimp only [bbgBDHETail, toTypedBBGSelectiveAdversary]
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_pure, bind_assoc, pure_bind,
    ProbComp.eval_bind, ← hmpk, hch]
  congr 1
  funext out₁
  by_cases hok : (isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁)) = true
  · simp only [Bool.and_eq_true] at hok
    have hw₀ := encode_decodeGT (hT_sound d out₁.msg₀ hok.1)
    have hw₁ := encode_decodeGT (hT_sound d out₁.msg₁ hok.2)
    have hct : bbgSimCTWord P d ℓ (bdheG₁Powers P d ℓ α) (P.G₁.encode d (s • P.G₁.generator d))
        (P.GT.encode d Z) β' δ' γs targetIDs (if b then out₁.msg₁ else out₁.msg₀) =
        encodeBBGCT P d (bbgSimCT P hℓ (lbdheY0Low P d ℓ α) (s • P.G₁.generator d) Z β' δ'
          (fun i => (γs[i.val]'(hγ ▸ i.isLt) : ZMod (P.G₀.order d))) (targetIDs.map Nat.cast)
          (if b then decodeGT P d out₁.msg₁ else decodeGT P d out₁.msg₀)) := by
      have hmsg : (if b then out₁.msg₁ else out₁.msg₀) =
          P.GT.encode d (if b then decodeGT P d out₁.msg₁ else decodeGT P d out₁.msg₀) := by
        cases b <;> simp [hw₀, hw₁]
      rw [hmsg]
      exact bbgSimCTWord_eq_encode P d hℓ α (s • P.G₁.generator d) Z β' δ' hγ _
    simp only [hok.1, hok.2, Bool.and_self, ↓reduceIte, hct]
    exact eval_runWordKeyOracle_eq_run_toTypedProg P d ℓ _ _
      (fun idWord => by simpa using hstep idWord) _
  · have hokF : (isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁)) = false :=
      Bool.eq_false_iff.mpr hok
    simp [hokF]

private theorem eval_bbgBDHEAdversary_eq_bbgSimDistinguisher (P : PairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (hT_sound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (b : Bool) (n : ℕ) (d : P.G₀.Desc)
    {ℓ : ℕ → ℕ} (hℓ : 1 ≤ ℓ n) (α s : ZMod (P.G₀.order d)) (Z : P.GT.Carrier d) :
    ProbComp.eval (bbgBDHEAdversary P isElemT A b n
      ⟨d, bdheG₁Powers P d (ℓ n) α, P.G₁.toFamily.powerTable d (ℓ n) α,
        P.G₁.encode d (s • P.G₁.generator d), P.GT.encode d Z⟩) =
      ProbComp.eval (bbgSimDistinguisher P d (ℓ n) hℓ
        (toTypedBBGSelectiveAdversary P isElemT A n d (ℓ n)) b
        (lbdheY0Low P d (ℓ n) α) (lbdheY0High P d (ℓ n) α) (lbdheY1Low P d (ℓ n) α)
        (s • P.G₁.generator d) Z
        (some ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d))
        (some ((fun hs (i : Fin (ℓ n)) => (hs.getD i.val 0 : ZMod (P.G₀.order d))) <$>
          OracleComp.replicate (ℓ n) (P.G₀.sampleExp n d)))) := by
  have hℓLen : (P.G₁.toFamily.powerTable d (ℓ n) α).length - 1 = ℓ n := by
    simp [PrimeOrderGroupFamily.length_powerTable]
  dsimp only [bbgBDHEAdversary, bbgSimDistinguisher, toTypedBBGSelectiveAdversary]
  simp only [hℓLen, hℓ, ↓reduceIte, bind_assoc, ProbComp.eval_bind]
  congr 1
  funext ⟨tgtWord, st₀⟩
  by_cases hvalid : isValidBBGIDWord (P.G₀.order d) (ℓ n) tgtWord = true
  · have hdec : ∃ targetID, decodeBBGID (P.G₀.order d) (ℓ n) tgtWord = some targetID :=
      Option.isSome_iff_exists.mp
        (by rw [← isValidBBGIDWord_eq_isSome_decodeBBGID]; exact hvalid)
    rcases hdec with ⟨targetID, htargetID⟩
    obtain ⟨targetIDs, htidList, htidLen, htidBounds, rfl⟩ := decodeBBGID_eq_some_iff.mp htargetID
    have htidValid : isValidIDList (P.G₀.order d) (ℓ n) targetIDs = true := by
      simp only [isValidIDList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨htidLen, htidBounds⟩
    have hbbgValid : bbgValidIDBool (ℓ n) (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) =
        true :=
      bbgValidIDBool_of_decodeBBGID htargetID
    simp only [hvalid, ↓reduceIte, htargetID, hbbgValid, bbgBDHECore, bbgBDHESetupCaller,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_map, htidList, Option.getD_some]
    refine congrArg (PMF.bind _) (funext fun β' => ?_)
    refine congrArg (PMF.bind _) (funext fun δ' => ?_)
    ext b'
    simp only [PMF.bind_apply]
    refine tsum_congr fun γs => ?_
    by_cases hγs : γs ∈ (ProbComp.eval (OracleComp.replicate (ℓ n) (P.G₀.sampleExp n d))).support
    · have hγ := mem_support_replicate_length (ℓ n) (P.G₀.sampleExp n d) γs hγs
      have hfun : (fun i : Fin (ℓ n) => (γs.getD i.val 0 : ZMod (P.G₀.order d))) =
          fun i : Fin (ℓ n) =>
            (γs[i.val]'(lt_of_lt_of_eq i.isLt hγ.symm) : ZMod (P.G₀.order d)) := by
        funext i
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (lt_of_lt_of_eq i.isLt hγ.symm)]
        rfl
      have hbody := eval_bbgBDHETail_eq_simBody P isElemT hT_sound A b n d hℓ α s Z β' δ'
        hγ (tgtWord := tgtWord) (st₀ := st₀) htargetID htidList htidValid
      simp only [← hfun] at hbody
      dsimp only [toTypedBBGSelectiveAdversary, Function.comp_def] at hbody ⊢
      simp only [ProbComp.eval_bind] at hbody ⊢
      rw [hbody]
    · simp [not_not.mp ((PMF.mem_support_iff _ _).not.mp hγs)]
  · have hnone : decodeBBGID (P.G₀.order d) (ℓ n) tgtWord = none :=
      Option.not_isSome_iff_eq_none.mp
        (by rw [← isValidBBGIDWord_eq_isSome_decodeBBGID]; exact hvalid)
    have hbbgFalse : bbgValidIDBool (ℓ n) (List.replicate (ℓ n + 1) (1 : ZMod (P.G₀.order d))) =
        false := by
      simp [bbgValidIDBool]
    simp [hvalid, hnone, hbbgFalse]

/-! ### Encoding bounds, statistical-distance bridges, and asymptotic BDHE theorem -/

private theorem length_encList_bits_le {L : ℕ} :
    ∀ xs : List (List Bool), (∀ x ∈ xs, x.length ≤ L) →
      (encList encBits xs).length ≤ xs.length * (2 * L + 2) + 1
  | [], _ => by enc_len
  | x :: xs, hx => by
    have hx0 : x.length ≤ L := hx x List.mem_cons_self
    have ih := length_encList_bits_le xs fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hcons : (encList encBits (x :: xs)).length ≤
        2 * x.length + 2 + (encList encBits xs).length := by
      enc_len
    have hmul : (x :: xs).length * (2 * L + 2) = xs.length * (2 * L + 2) + (2 * L + 2) := by
      simp [Nat.succ_mul]
    omega

private theorem encodeBBGMPK_length_le {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ}
    {L₀ L₁ : ℕ} (h₀ : ∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ L₀)
    (h₁ : ∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ L₁) (mpk : BBGMPK P d ℓ) :
    (encodeBBGMPK P d mpk).length ≤ 14 + 4 * L₀ + 8 * L₁ + 4 * ℓ * (L₀ + L₁ + 2) := by
  have hu₁ := h₁ mpk.u₁
  have hg₂ := h₀ mpk.g₂
  have hh₀Z := h₀ mpk.h₀Zero
  have hh₀O := h₁ mpk.h₀One
  have hhsZ : (encList encBits (List.ofFn fun i => P.G₀.encode d (mpk.hsZero i))).length ≤
      ℓ * (2 * L₀ + 2) + 1 :=
    (length_encList_bits_le _ fun w hw => by
      rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩
      exact h₀ _).trans (by simp)
  have hhsO : (encList encBits (List.ofFn fun i => P.G₁.encode d (mpk.hsOne i))).length ≤
      ℓ * (2 * L₁ + 2) + 1 :=
    (length_encList_bits_le _ fun w hw => by
      rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩
      exact h₁ _).trans (by simp)
  dsimp only [encodeBBGMPK]
  have hlen : (encBBGMPKWord ⟨P.G₁.encode d mpk.u₁, P.G₀.encode d mpk.g₂,
      P.G₀.encode d mpk.h₀Zero, List.ofFn fun i => P.G₀.encode d (mpk.hsZero i),
      P.G₁.encode d mpk.h₀One, List.ofFn fun i => P.G₁.encode d (mpk.hsOne i)⟩).length ≤
      2 * (P.G₁.encode d mpk.u₁).length + 1 + (2 * (P.G₀.encode d mpk.g₂).length + 1 +
        (2 * (P.G₀.encode d mpk.h₀Zero).length + 1 +
          (2 * (encList encBits (List.ofFn fun i => P.G₀.encode d (mpk.hsZero i))).length + 1 +
            (2 * (P.G₁.encode d mpk.h₀One).length + 1 +
              (encList encBits (List.ofFn fun i => P.G₁.encode d (mpk.hsOne i))).length)))) := by
    enc_len [encBBGMPKWord_apply, encBBGMPKWordFields]
  nlinarith

private theorem encodeBBGCT_length_le {P : PairingGroupFamily} {d : P.G₀.Desc}
    {L₁ LT : ℕ} (h₁ : ∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ L₁)
    (hT : ∀ x : P.GT.Carrier d, (P.GT.encode d x).length ≤ LT) (ct : BBGCT P d) :
    (encodeBBGCT P d ct).length ≤ 2 + 4 * L₁ + LT := by
  have hc₀ := h₁ ct.c₀
  have hc₁ := h₁ ct.c₁
  have hc₂ := hT ct.c₂
  have hlen : (encodeBBGCT P d ct).length ≤
      2 * (P.G₁.encode d ct.c₀).length + 1 +
        (2 * (P.G₁.encode d ct.c₁).length + 1 + (P.GT.encode d ct.c₂).length) := by
    dsimp only [encodeBBGCT]
    enc_len [encBBGCTWord_apply, encBBGCTWordFields]
  omega

open Classical in
private theorem closeTo_replicate_sampleExp_uniform (P : PairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (m : ℕ) :
    CloseTo
      (ProbComp.eval ((fun hs (i : Fin m) => (hs.getD i.val 0 : ZMod (P.G₀.order d))) <$>
        OracleComp.replicate m (P.G₀.sampleExp n d)))
      (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order d)))
      ((m : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
  have h0 : CloseTo
      (ProbComp.eval ((fun hs (i : Fin m) => (hs.getD i.val 0 : ZMod (P.G₀.order d))) <$>
        OracleComp.replicate m (P.G₀.sampleExp n d)))
      (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order d)))
      (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    refine Game.closeTo_of_advantage_decide_le fun E => ?_
    rw [ProbComp.eval_map, ProbComp.eval_replicate_iid, PMF.map_comp, PMF.map_comp]
    have heq : (((fun (a : Fin m → ZMod (P.G₀.order d)) => decide (a ∈ E)) ∘
          fun (hs : List ℕ) (i : Fin m) => (hs.getD i.val 0 : ZMod (P.G₀.order d))) ∘
          List.ofFn) =
        fun (a : Fin m → ℕ) => decide ((fun i : Fin m => (a i : ZMod (P.G₀.order d))) ∈ E) := by
      funext a
      simp only [Function.comp_apply]
      apply decide_eq_decide.mpr
      refine iff_of_eq (congrArg (· ∈ E) (funext fun i => ?_))
      simp [List.getD_eq_getElem?_getD]
    rw [heq, ← PMF.iid_uniformOfFintype m, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    exact P.G₀.advantage_bind_iid_sampleExp_le n d m fun σ => PMF.pure (decide (σ ∈ E))
  simpa [ENNReal.coe_div (pow_ne_zero n two_ne_zero), div_eq_mul_inv] using h0

private theorem closeTo_sampleExp_uniform (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    CloseTo
      (ProbComp.eval ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d))
      (PMF.uniformOfFintype (ZMod (P.G₀.order d)))
      (((2 : ℝ≥0∞) ^ n)⁻¹) := by
  simpa only [ProbComp.eval_map, ENNReal.coe_div (pow_ne_zero n two_ne_zero),
    ENNReal.coe_inv (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat, one_div] using (P.G₀.closeTo_uniform_sampleExp n d).symm

private theorem eval_run_eq_map_fst_runWith {Query α : Type} {spec : Query → Type}
    (O : (q : Query) → ProbComp (spec q)) (prog : ProbOracleComp spec α) :
    ProbComp.eval (prog.run O) =
      (ProbOracleComp.runWith (fun q => StateT.lift (ProbComp.eval (O q))) prog ()).map
        Prod.fst := by
  rw [ProbOracleComp.eval_run, ProbOracleComp.runWith_eq_run_interpret]
  have hlift : (fun q => StateT.lift (σ := Unit)
      (OracleComp.sumHandler ProbComp.unifOracle (fun q => ProbComp.eval (O q)) q)) =
      OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
        (fun q => StateT.lift (ProbComp.eval (O q))) := by
    funext q
    cases q <;> rfl
  rw [← hlift, OracleComp.run_interpret_lift]
  simp only [PMF.monad_map_eq_map, PMF.map_comp]
  exact (PMF.map_id _).symm

private theorem closeTo_run_toTypedProg {α : Type} (P : PairingGroupFamily) (d : P.G₀.Desc)
    (ℓ : ℕ) {O₁ O₂ : List (ZMod (P.G₀.order d)) → ProbComp (Option (BBGSK P d))}
    {ε : ℝ≥0∞} (hO : ∀ ID, CloseTo (ProbComp.eval (O₁ ID)) (ProbComp.eval (O₂ ID)) ε)
    {prog : FunctionOracleComp Unit α} {Q : ℕ} (hQ : prog.IsQueryBounded Q) :
    CloseTo (ProbComp.eval ((toTypedProg P d ℓ prog).run O₁))
      (ProbComp.eval ((toTypedProg P d ℓ prog).run O₂)) (Q * ε) := by
  let W (O : List (ZMod (P.G₀.order d)) → ProbComp (Option (BBGSK P d)))
      (req : Unit × List Bool) : ProbComp (List Bool) :=
    match decodeBBGID (P.G₀.order d) ℓ req.2 with
    | some ID => (fun skOpt => encSilentOption encBits (skOpt.map (encodeBBGSK P d))) <$> O ID
    | none => return encSilentOption encBits none
  rw [← eval_runWordKeyOracle_eq_run_toTypedProg P d ℓ (W O₁) O₁ (fun _ => rfl),
    ← eval_runWordKeyOracle_eq_run_toTypedProg P d ℓ (W O₂) O₂ (fun _ => rfl),
    runWordKeyOracle_eq_run, runWordKeyOracle_eq_run,
    eval_run_eq_map_fst_runWith (W O₁) prog, eval_run_eq_map_fst_runWith (W O₂) prog]
  refine (ProbOracleComp.closeTo_runWith_of_isQueryBounded (fun req s => ?_) hQ ()).map Prod.fst
  dsimp only [StateT.lift, W]
  cases decodeBBGID (P.G₀.order d) ℓ req.2 with
  | none =>
    simp only [ProbComp.eval_pure]
    exact (CloseTo.refl _).mono zero_le
  | some ID =>
    simp only [ProbComp.eval_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    have hcomp : (fun a : List Bool => PMF.pure (a, s)) = PMF.pure ∘ (fun a => (a, s)) := rfl
    simp only [hcomp, PMF.bind_pure_comp, PMF.map_comp]
    exact (hO ID).map _

private noncomputable def bbgWordTypedOracle (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ)
    (msk : BBGMSK P d ℓ) (targetID ID : List (ZMod (P.G₀.order d))) :
    ProbComp (Option (BBGSK P d)) :=
  if bbgValidIDBool ℓ ID && !decide (ID <+: targetID) then
    (fun r : ℕ => some (bbgSecretKey P msk ID r)) <$> P.G₀.sampleExp n d
  else
    return none

private theorem closeTo_bbgWordTypedOracle (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ)
    (msk : BBGMSK P d ℓ) (targetID ID : List (ZMod (P.G₀.order d))) :
    CloseTo (ProbComp.eval (bbgWordTypedOracle P d ℓ n msk targetID ID))
      (ProbComp.eval (bbgRealKeyOracle P d ℓ msk targetID ID)) ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  dsimp only [bbgWordTypedOracle, bbgRealKeyOracle, bbgTypedHIBE]
  split_ifs
  · simpa only [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp, Function.comp_def] using
      (closeTo_sampleExp_uniform P n d).map (fun r => some (bbgSecretKey P msk ID r))
  · exact (CloseTo.refl _).mono zero_le

private theorem bbgWordKeyOracle_eq_toTyped_oracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ℓ : ℕ} (n : ℕ) (α β δ : ℕ) {hs : List ℕ} (hhs : hs.length = ℓ)
    {tgtWord : List Bool} {targetIDs : List ℕ}
    (htgt : decodeBBGID (P.G₀.order d) ℓ tgtWord = some (targetIDs.map Nat.cast))
    (idWord : List Bool) :
    let msk : BBGMSK P d ℓ :=
      ⟨(α : ZMod (P.G₀.order d)), β, δ, fun i => (hs[i.val]'(hhs.symm ▸ i.isLt) : ZMod _)⟩
    let mskW := encProd encNat (encProd encNat (encProd encNat (encList encNat))) (α, β, δ, hs)
    (match decodeBBGID (P.G₀.order d) ℓ idWord with
    | some ID =>
      (fun skOpt => encSilentOption encBits (skOpt.map (encodeBBGSK P d))) <$>
        bbgWordTypedOracle P d ℓ n msk (targetIDs.map Nat.cast) ID
    | none => return encSilentOption encBits none) =
      bbgWordKeyOracle P d ℓ n mskW tgtWord ((), idWord) := by
  dsimp only [bbgWordKeyOracle, bbgWordKeyGen, decodeBBGID]
  rw [mskWordDecoder.decode_enc]
  cases hid : idListDecoder.decode idWord with
  | none => simp [isValidBBGIDWord, hid]
  | some IDs =>
    dsimp only
    by_cases hIDv : isValidIDList (P.G₀.order d) ℓ IDs = true
    · have hIDdec : decodeBBGID (P.G₀.order d) ℓ idWord = some (IDs.map Nat.cast) := by
        simp [decodeBBGID, hid, hIDv]
      have hIDbbg : bbgValidIDBool ℓ (IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) = true :=
        bbgValidIDBool_of_decodeBBGID hIDdec
      have hpref : isPrefixBBGID idWord tgtWord =
          decide ((IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) <+:
            (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d)))) :=
        isPrefixBBGID_eq_decide hIDdec htgt
      simp only [isValidBBGIDWord, hid, hIDv, ↓reduceIte, Bool.true_and, hpref]
      by_cases hnp : decide ((IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) <+:
          (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d)))) = false
      · simp only [bbgWordTypedOracle, hIDbbg, Bool.true_and, hnp, Bool.not_false, ↓reduceIte,
          Functor.map_map, bind_pure_comp]
        congr 1
        funext r
        rw [bbgWordKeyGenDet_eq_encode P d α β δ hhs IDs r]
        simp
      · have htrue : decide ((IDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))) <+:
            (targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d)))) = true :=
          Bool.eq_true_of_not_eq_false hnp
        simp [bbgWordTypedOracle, hIDbbg, htrue]
    · simp [isValidBBGIDWord, hid, hIDv]

private theorem eval_bbgWordBody_eq_typed (P : PairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (hT_sound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (b : Bool) (n : ℕ) (d : P.G₀.Desc)
    {ℓ : ℕ} (α β δ : ℕ) {hs : List ℕ} (hhs : hs.length = ℓ)
    {tgtWord st₀ : List Bool} {targetIDs : List ℕ}
    (htgt : decodeBBGID (P.G₀.order d) ℓ tgtWord = some (targetIDs.map Nat.cast))
    (htidList : idListDecoder.decode tgtWord = some targetIDs) :
    let mpkW := bbgWordKeysOfExps P d α β δ hs
    let mskW := encProd encNat (encProd encNat (encProd encNat (encList encNat))) (α, β, δ, hs)
    let msk : BBGMSK P d ℓ :=
      ⟨(α : ZMod (P.G₀.order d)), β, δ, fun i => (hs[i.val]'(hhs.symm ▸ i.isLt) : ZMod _)⟩
    let targetID := targetIDs.map (Nat.cast : ℕ → ZMod (P.G₀.order d))
    let oracle := bbgWordTypedOracle P d ℓ n msk targetID
    ProbComp.eval (do
      let out₁ ← runWordKeyOracle (bbgWordKeyOracle P d ℓ n mskW tgtWord) (A.choose n st₀ mpkW)
      if isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁) then
        let ctWord ← bbgWordEncrypt P d ℓ n mpkW tgtWord (if b then out₁.msg₁ else out₁.msg₀)
        runWordKeyOracle (bbgWordKeyOracle P d ℓ n mskW tgtWord) (A.guess n out₁.state ctWord)
      else return false) =
      ProbComp.eval (do
        let choice ← ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose (true, st₀)
          (bbgMPKOf P msk)).run oracle
        let ct ← (fun s : ℕ => bbgCiphertext P (bbgMPKOf P msk) targetID s
          (if b then choice.m₁ else choice.m₀)) <$> P.G₀.sampleExp n d
        ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state ct).run oracle) := by
  intro mpkW mskW msk targetID oracle
  have hmpk : mpkW = encodeBBGMPK P d (bbgMPKOf P msk) := bbgWordKeysOfExps_eq_encode P d α β δ hhs
  have hstep : ∀ idWord, _ = bbgWordKeyOracle P d ℓ n mskW tgtWord ((), idWord) := fun idWord =>
    bbgWordKeyOracle_eq_toTyped_oracle P d n α β δ hhs htgt idWord
  have hch := eval_runWordKeyOracle_eq_run_toTypedProg P d ℓ
    (bbgWordKeyOracle P d ℓ n mskW tgtWord) oracle hstep (A.choose n st₀ mpkW)
  dsimp only [toTypedBBGSelectiveAdversary]
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_pure, bind_assoc, pure_bind,
    ProbComp.eval_bind, ← hmpk, hch]
  congr 1
  funext out₁
  by_cases hok : (isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁)) = true
  · simp only [Bool.and_eq_true] at hok
    have hw₀ := encode_decodeGT (hT_sound d out₁.msg₀ hok.1)
    have hw₁ := encode_decodeGT (hT_sound d out₁.msg₁ hok.2)
    simp only [hok.1, hok.2, Bool.and_self, ↓reduceIte, bbgWordEncrypt, hmpk, encodeBBGMPK,
      mpkWordDecoder.decode_enc, htidList, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun s => ?_)
    have hmsg : (if b then out₁.msg₁ else out₁.msg₀) =
        P.GT.encode d (if b then decodeGT P d out₁.msg₁ else decodeGT P d out₁.msg₀) := by
      cases b <;> simp [hw₀, hw₁]
    have hct : bbgWordEncryptDet P d ℓ
        ⟨P.G₁.encode d (bbgMPKOf P msk).u₁, P.G₀.encode d (bbgMPKOf P msk).g₂,
          P.G₀.encode d (bbgMPKOf P msk).h₀Zero,
          List.ofFn (fun i => P.G₀.encode d ((bbgMPKOf P msk).hsZero i)),
          P.G₁.encode d (bbgMPKOf P msk).h₀One,
          List.ofFn (fun i => P.G₁.encode d ((bbgMPKOf P msk).hsOne i))⟩
        targetIDs (if b then out₁.msg₁ else out₁.msg₀) s =
        encodeBBGCT P d (bbgCiphertext P (bbgMPKOf P msk) targetID s
          (if b then decodeGT P d out₁.msg₁ else decodeGT P d out₁.msg₀)) := by
      rw [hmsg]
      exact bbgWordEncryptDet_eq_encode P d (bbgMPKOf P msk) rfl targetIDs s _
    rw [hct]
    exact eval_runWordKeyOracle_eq_run_toTypedProg P d ℓ
      (bbgWordKeyOracle P d ℓ n mskW tgtWord) oracle hstep _
  · have hokF : (isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁)) = false :=
      Bool.eq_false_iff.mpr hok
    simp [hokF]

private theorem closeTo_bbgWordTypedBody_ct_guess (P : PairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool) (A : Encryption.SelectiveIBEAdversaryOf (List Bool))
    (b : Bool) (n : ℕ) (d : P.G₀.Desc) {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (targetID : List (ZMod (P.G₀.order d))) (choice : BBGSelectiveChoice P d (Bool × List Bool))
    {Q₂ : ℕ}
    (hQ₂ : ∀ s : ZMod (P.G₀.order d), choice.state.1 = true →
      (A.guess n choice.state.2 (encodeBBGCT P d (bbgCiphertext P (bbgMPKOf P msk) targetID s
        (if b then choice.m₁ else choice.m₀)))).IsQueryBounded Q₂) :
    CloseTo
      ((ProbComp.eval ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d)).bind fun s =>
        ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state
          (bbgCiphertext P (bbgMPKOf P msk) targetID s (if b then choice.m₁ else choice.m₀))).run
          (bbgWordTypedOracle P d ℓ n msk targetID)))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
        ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state
          (bbgCiphertext P (bbgMPKOf P msk) targetID s (if b then choice.m₁ else choice.m₀))).run
          (bbgRealKeyOracle P d ℓ msk targetID)))
      (((1 + Q₂ : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
  let ε : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ n)⁻¹
  let O₁ := bbgWordTypedOracle P d ℓ n msk targetID
  let O₂ := bbgRealKeyOracle P d ℓ msk targetID
  let tail (O : List (ZMod (P.G₀.order d)) → ProbComp (Option (BBGSK P d)))
      (s : ZMod (P.G₀.order d)) : Game :=
    ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state
      (bbgCiphertext P (bbgMPKOf P msk) targetID s (if b then choice.m₁ else choice.m₀))).run O)
  have hct : CloseTo
      ((ProbComp.eval ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d)).bind
        (tail O₁))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (tail O₁)) ε :=
    (closeTo_sampleExp_uniform P n d).bind_left _
  have hgu : CloseTo
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (tail O₁))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (tail O₂)) (Q₂ * ε) := by
    refine CloseTo.bind_right _ fun s _ => ?_
    dsimp only [tail, toTypedBBGSelectiveAdversary]
    by_cases hst : choice.state.1 = true
    · simp only [hst, ↓reduceIte]
      exact closeTo_run_toTypedProg P d ℓ (closeTo_bbgWordTypedOracle P d ℓ n msk targetID)
        (hQ₂ s hst)
    · simp only [hst, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure]
      exact (CloseTo.refl _).mono zero_le
  refine (hct.trans hgu).mono (le_of_eq ?_)
  push_cast
  ring

private theorem closeTo_bbgWordTypedBody (P : PairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool) (A : Encryption.SelectiveIBEAdversaryOf (List Bool))
    (b : Bool) (n : ℕ) (d : P.G₀.Desc) {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (targetID : List (ZMod (P.G₀.order d))) (st₀ : List Bool) {Q₁ Q₂ : ℕ}
    (hQ₁ : (A.choose n st₀ (encodeBBGMPK P d (bbgMPKOf P msk))).IsQueryBounded Q₁)
    (hQ₂ : ∀ out₁ ∈ (ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose
        (true, st₀) (bbgMPKOf P msk)).run (bbgWordTypedOracle P d ℓ n msk targetID))).support,
      ∀ s : ZMod (P.G₀.order d), out₁.state.1 = true →
        (A.guess n out₁.state.2 (encodeBBGCT P d (bbgCiphertext P (bbgMPKOf P msk) targetID s
          (if b then out₁.m₁ else out₁.m₀)))).IsQueryBounded Q₂) :
    CloseTo
      (ProbComp.eval (do
        let choice ← ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose (true, st₀)
          (bbgMPKOf P msk)).run (bbgWordTypedOracle P d ℓ n msk targetID)
        let ct ← (fun s : ℕ => bbgCiphertext P (bbgMPKOf P msk) targetID s
          (if b then choice.m₁ else choice.m₀)) <$> P.G₀.sampleExp n d
        ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state ct).run
          (bbgWordTypedOracle P d ℓ n msk targetID)))
      (ProbComp.eval (do
        let choice ← ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose (true, st₀)
          (bbgMPKOf P msk)).run (bbgRealKeyOracle P d ℓ msk targetID)
        let ct ← (bbgTypedHIBE P d ℓ).encrypt (bbgMPKOf P msk) targetID
          (if b then choice.m₁ else choice.m₀)
        ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state ct).run
          (bbgRealKeyOracle P d ℓ msk targetID)))
      (((Q₁ + 1 + Q₂ : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
  let ε : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ n)⁻¹
  let O₁ := bbgWordTypedOracle P d ℓ n msk targetID
  let O₂ := bbgRealKeyOracle P d ℓ msk targetID
  let C := ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose (true, st₀) (bbgMPKOf P msk))
  let tail (O : List (ZMod (P.G₀.order d)) → ProbComp (Option (BBGSK P d)))
      (choice : BBGSelectiveChoice P d (Bool × List Bool)) (s : ZMod (P.G₀.order d)) : Game :=
    ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state
      (bbgCiphertext P (bbgMPKOf P msk) targetID s (if b then choice.m₁ else choice.m₀))).run O)
  have hC1 : CloseTo (ProbComp.eval (C.run O₁)) (ProbComp.eval (C.run O₂)) (Q₁ * ε) := by
    dsimp only [C, toTypedBBGSelectiveAdversary]
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_bind,
      ProbComp.eval_pure]
    exact CloseTo.bind_left
      (closeTo_run_toTypedProg P d ℓ (closeTo_bbgWordTypedOracle P d ℓ n msk targetID) hQ₁) _
  have hK1 : CloseTo
      ((ProbComp.eval (C.run O₁)).bind fun choice =>
        (ProbComp.eval ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d)).bind
          (tail O₁ choice))
      ((ProbComp.eval (C.run O₁)).bind fun choice =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (tail O₂ choice))
      (((1 + Q₂ : ℕ) : ℝ≥0∞) * ε) :=
    CloseTo.bind_right _ fun choice hchoice =>
      closeTo_bbgWordTypedBody_ct_guess P isElemT A b n d msk targetID choice (hQ₂ choice hchoice)
  have hEqL : ProbComp.eval (do
      let choice ← C.run O₁
      let ct ← (fun s : ℕ => bbgCiphertext P (bbgMPKOf P msk) targetID s
        (if b then choice.m₁ else choice.m₀)) <$> P.G₀.sampleExp n d
      ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state ct).run O₁) =
      (ProbComp.eval (C.run O₁)).bind fun choice =>
        (ProbComp.eval ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d)).bind
          (tail O₁ choice) := by
    simp only [tail, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  have hEqR : ProbComp.eval (do
      let choice ← C.run O₂
      let ct ← (bbgTypedHIBE P d ℓ).encrypt (bbgMPKOf P msk) targetID
        (if b then choice.m₁ else choice.m₀)
      ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state ct).run O₂) =
      (ProbComp.eval (C.run O₂)).bind fun choice =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (tail O₂ choice) := by
    simp only [bbgTypedHIBE, tail, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform,
      PMF.bind_map, Function.comp_def]
  rw [hEqL, hEqR]
  refine (hK1.trans (hC1.bind_left _)).mono (le_of_eq ?_)
  push_cast
  ring

private theorem eval_bbgWordSetupBody_eq_typed (P : PairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (hT_sound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (b : Bool) (n : ℕ) (d : P.G₀.Desc)
    {ℓ : ℕ} {tgtWord st₀ : List Bool} {targetIDs : List ℕ}
    (htgt : decodeBBGID (P.G₀.order d) ℓ tgtWord = some (targetIDs.map Nat.cast))
    (htidList : idListDecoder.decode tgtWord = some targetIDs) :
    ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun α =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun β =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
            (ProbComp.eval (OracleComp.replicate ℓ (P.G₀.sampleExp n d))).bind fun hs =>
              ((ProbComp.eval (runWordKeyOracle (bbgWordKeyOracle P d ℓ n
                  (encProd encNat (encProd encNat (encProd encNat (encList encNat))) (α, β, δ, hs))
                  tgtWord) (A.choose n st₀ (bbgWordKeysOfExps P d α β δ hs)))).bind fun out₁ =>
                if isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁) then
                  (ProbComp.eval (bbgWordEncrypt P d ℓ n (bbgWordKeysOfExps P d α β δ hs) tgtWord
                    (if b then out₁.msg₁ else out₁.msg₀))).bind fun ctWord =>
                    ProbComp.eval (runWordKeyOracle (bbgWordKeyOracle P d ℓ n
                      (encProd encNat (encProd encNat (encProd encNat (encList encNat)))
                        (α, β, δ, hs)) tgtWord) (A.guess n out₁.state ctWord))
                else PMF.pure false)) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun α =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun β =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
            (ProbComp.eval ((fun hs (i : Fin ℓ) =>
                (hs.getD i.val 0 : ZMod (P.G₀.order d))) <$>
              OracleComp.replicate ℓ (P.G₀.sampleExp n d))).bind fun h =>
              ProbComp.eval (do
                let msk : BBGMSK P d ℓ := ⟨α, β, δ, h⟩
                let choice ← ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose
                  (true, st₀) (bbgMPKOf P msk)).run
                  (bbgWordTypedOracle P d ℓ n msk (targetIDs.map Nat.cast))
                let ct ← (fun s : ℕ => bbgCiphertext P (bbgMPKOf P msk)
                  (targetIDs.map Nat.cast) s (if b then choice.m₁ else choice.m₀)) <$>
                  P.G₀.sampleExp n d
                ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state ct).run
                  (bbgWordTypedOracle P d ℓ n msk (targetIDs.map Nat.cast)))) := by
  refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun β =>
    congrArg (PMF.bind _) (funext fun δ => ?_)))
  rw [ProbComp.eval_map, PMF.bind_map]
  ext x
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun hs => ?_
  by_cases hhs_supp : hs ∈ (ProbComp.eval (OracleComp.replicate ℓ (P.G₀.sampleExp n d))).support
  · have hhs := mem_support_replicate_length ℓ (P.G₀.sampleExp n d) hs hhs_supp
    have hfun : (fun i : Fin ℓ => (hs.getD i.val 0 : ZMod (P.G₀.order d))) =
        fun i : Fin ℓ =>
          (hs[i.val]'(lt_of_lt_of_eq i.isLt hhs.symm) : ZMod (P.G₀.order d)) := by
      funext i
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (lt_of_lt_of_eq i.isLt hhs.symm)]
      rfl
    have hbody := eval_bbgWordBody_eq_typed P isElemT hT_sound A b n d α β δ hhs
      (tgtWord := tgtWord) (st₀ := st₀) htgt htidList
    dsimp only at hbody
    conv at hbody =>
      lhs
      simp only [apply_ite ProbComp.eval, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    simp only [Function.comp_def, hfun]
    exact congrArg ((ProbComp.eval (OracleComp.replicate ℓ (P.G₀.sampleExp n d))) hs * ·)
      (congrArg (fun f : PMF Bool => f x) hbody)
  · rw [PMF.mem_support_iff, not_not] at hhs_supp
    simp [hhs_supp]

private theorem closeTo_bbgWordSetup_uniform (P : PairingGroupFamily) (d : P.G₀.Desc)
    (ℓ n : ℕ) (typedBody : BBGMSK P d ℓ → Game) :
    CloseTo
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun α =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun β =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
            (ProbComp.eval ((fun hs (i : Fin ℓ) =>
                (hs.getD i.val 0 : ZMod (P.G₀.order d))) <$>
              OracleComp.replicate ℓ (P.G₀.sampleExp n d))).bind fun h =>
              typedBody ⟨α, β, δ, h⟩)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
            (PMF.uniformOfFintype (Fin ℓ → ZMod (P.G₀.order d))).bind fun h =>
              typedBody ⟨α, β, δ, h⟩)
      (((3 + ℓ : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
  let ε : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ n)⁻¹
  have h3 : CloseTo
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun α =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun β =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
            (ProbComp.eval ((fun hs (i : Fin ℓ) =>
                (hs.getD i.val 0 : ZMod (P.G₀.order d))) <$>
              OracleComp.replicate ℓ (P.G₀.sampleExp n d))).bind fun h =>
              typedBody ⟨α, β, δ, h⟩)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
            (ProbComp.eval ((fun hs (i : Fin ℓ) =>
                (hs.getD i.val 0 : ZMod (P.G₀.order d))) <$>
              OracleComp.replicate ℓ (P.G₀.sampleExp n d))).bind fun h =>
              typedBody ⟨α, β, δ, h⟩) (3 * ε) := by
    have hadv := Game.closeTo_iff_advantage_le.mpr
      (P.G₀.advantage_bind_sampleExp_triple_le n d fun α β δ =>
        (ProbComp.eval ((fun hs (i : Fin ℓ) => (hs.getD i.val 0 : ZMod (P.G₀.order d))) <$>
          OracleComp.replicate ℓ (P.G₀.sampleExp n d))).bind fun h => typedBody ⟨α, β, δ, h⟩)
    simpa [ε, ENNReal.coe_div (pow_ne_zero n two_ne_zero),
      ENNReal.coe_inv (pow_ne_zero n two_ne_zero), div_eq_mul_inv] using hadv
  have hℓc : CloseTo ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
          (ProbComp.eval ((fun hs (i : Fin ℓ) => (hs.getD i.val 0 : ZMod (P.G₀.order d))) <$>
            OracleComp.replicate ℓ (P.G₀.sampleExp n d))).bind fun h =>
            typedBody ⟨α, β, δ, h⟩)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
            (PMF.uniformOfFintype (Fin ℓ → ZMod (P.G₀.order d))).bind fun h =>
              typedBody ⟨α, β, δ, h⟩) ((ℓ : ℝ≥0∞) * ε) := by
    refine CloseTo.bind_right _ fun α _ => CloseTo.bind_right _ fun β _ =>
      CloseTo.bind_right _ fun δ _ => (closeTo_replicate_sampleExp_uniform P n d ℓ).bind_left _
  refine (h3.trans hℓc).mono (le_of_eq ?_)
  push_cast
  ring

private theorem closeTo_bbgWordSetupBody_typed (P : PairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool) (A : Encryption.SelectiveIBEAdversaryOf (List Bool))
    (b : Bool) (n : ℕ) (d : P.G₀.Desc) (ℓ : ℕ) (targetID : List (ZMod (P.G₀.order d)))
    (st₀ : List Bool) {Q₁ Q₂ : ℕ}
    (hQ₁ : ∀ msk : BBGMSK P d ℓ,
      (A.choose n st₀ (encodeBBGMPK P d (bbgMPKOf P msk))).IsQueryBounded Q₁)
    (hQ₂ : ∀ (msk : BBGMSK P d ℓ),
      ∀ out₁ ∈ (ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose
          (true, st₀) (bbgMPKOf P msk)).run (bbgWordTypedOracle P d ℓ n msk targetID))).support,
        ∀ s : ZMod (P.G₀.order d), out₁.state.1 = true →
          (A.guess n out₁.state.2 (encodeBBGCT P d (bbgCiphertext P (bbgMPKOf P msk) targetID s
            (if b then out₁.m₁ else out₁.m₀)))).IsQueryBounded Q₂)
    (typedBody : BBGMSK P d ℓ → Game)
    (htyped : ∀ msk : BBGMSK P d ℓ, typedBody msk = ProbComp.eval (do
      let choice ← ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose (true, st₀)
        (bbgMPKOf P msk)).run (bbgRealKeyOracle P d ℓ msk targetID)
      let ct ← (bbgTypedHIBE P d ℓ).encrypt (bbgMPKOf P msk) targetID
        (if b then choice.m₁ else choice.m₀)
      ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state ct).run
        (bbgRealKeyOracle P d ℓ msk targetID))) :
    CloseTo
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun α =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun β =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
            (ProbComp.eval ((fun hs (i : Fin ℓ) => (hs.getD i.val 0 : ZMod (P.G₀.order d))) <$>
              OracleComp.replicate ℓ (P.G₀.sampleExp n d))).bind fun h =>
              ProbComp.eval (do
                let msk : BBGMSK P d ℓ := ⟨α, β, δ, h⟩
                let choice ← ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose (true, st₀)
                  (bbgMPKOf P msk)).run (bbgWordTypedOracle P d ℓ n msk targetID)
                let ct ← (fun s : ℕ => bbgCiphertext P (bbgMPKOf P msk) targetID s
                  (if b then choice.m₁ else choice.m₀)) <$> P.G₀.sampleExp n d
                ((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state ct).run
                  (bbgWordTypedOracle P d ℓ n msk targetID)))
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun α =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun β =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
            (ProbComp.eval ((fun hs (i : Fin ℓ) => (hs.getD i.val 0 : ZMod (P.G₀.order d))) <$>
              OracleComp.replicate ℓ (P.G₀.sampleExp n d))).bind fun h =>
              typedBody ⟨α, β, δ, h⟩)
      (((Q₁ + 1 + Q₂ : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
  refine CloseTo.bind_right _ fun α _ => CloseTo.bind_right _ fun β _ =>
    CloseTo.bind_right _ fun δ _ => CloseTo.bind_right _ fun h _ => ?_
  rw [htyped ⟨α, β, δ, h⟩]
  exact closeTo_bbgWordTypedBody P isElemT A b n d ⟨α, β, δ, h⟩ targetID st₀
    (hQ₁ ⟨α, β, δ, h⟩) (hQ₂ ⟨α, β, δ, h⟩)

private theorem closeTo_bbgWordSelectiveGame_typed (P : PairingGroupFamily)
    (ℓ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc) (isElemT : P.G₀.Desc × List Bool → Bool)
    (hT_sound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (b : Bool) (n : ℕ) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ t ∈ (ProbComp.eval (A.target n)).support,
      ∀ msk : BBGMSK P d (ℓ n),
        (A.choose n t.2 (encodeBBGMPK P d (bbgMPKOf P msk))).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ t ∈ (ProbComp.eval (A.target n)).support,
      ∀ (msk : BBGMSK P d (ℓ n)) (targetID : List (ZMod (P.G₀.order d))),
        ∀ out₁ ∈ (ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d (ℓ n)).choose
          (true, t.2) (bbgMPKOf P msk)).run (bbgWordTypedOracle P d (ℓ n) n msk targetID))).support,
          ∀ s : ZMod (P.G₀.order d), out₁.state.1 = true →
            (A.guess n out₁.state.2 (encodeBBGCT P d (bbgCiphertext P (bbgMPKOf P msk) targetID s
              (if b then out₁.m₁ else out₁.m₀)))).IsQueryBounded Q₂) :
    CloseTo (bbgWordSelectiveGame P ℓ setup isElemT A b n)
      ((setup n).bind fun d =>
        ProbComp.eval (bbgSelectiveExperiment P d (ℓ n)
          (toTypedBBGSelectiveAdversary P isElemT A n d (ℓ n)) b))
      (((4 + ℓ n + Q₁ + Q₂ : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
  dsimp only [bbgWordSelectiveGame, bbgSelectiveExperiment]
  refine CloseTo.bind_right _ fun d hd => ?_
  conv =>
    arg 1
    simp only [ProbComp.eval_bind, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind]
  conv =>
    arg 2
    rw [ProbComp.eval_bind]
    arg 1
    rw [ProbComp.eval_bind]
  conv =>
    arg 2
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind]
  refine CloseTo.bind_right _ fun ⟨tgtWord, st₀⟩ ht => ?_
  cases hdec : decodeBBGID (P.G₀.order d) (ℓ n) tgtWord with
  | none =>
    have hvalid : isValidBBGIDWord (P.G₀.order d) (ℓ n) tgtWord = false := by
      simp [isValidBBGIDWord_eq_isSome_decodeBBGID, hdec]
    have hbbgFalse : bbgValidIDBool (ℓ n)
        (List.replicate (ℓ n + 1) (1 : ZMod (P.G₀.order d))) = false := by
      simp [bbgValidIDBool]
    simp only [hvalid, Bool.false_eq_true, ↓reduceIte, hbbgFalse, ProbComp.eval_pure,
      PMF.pure_bind]
    exact (CloseTo.refl _).mono zero_le
  | some targetID =>
    have hvalid : isValidBBGIDWord (P.G₀.order d) (ℓ n) tgtWord = true := by
      simp [isValidBBGIDWord_eq_isSome_decodeBBGID, hdec]
    obtain ⟨targetIDs, htidList, _, _, rfl⟩ := decodeBBGID_eq_some_iff.mp hdec
    have hbbgValid := bbgValidIDBool_of_decodeBBGID hdec
    let typedBody (msk : BBGMSK P d (ℓ n)) : Game := ProbComp.eval (do
      let choice ← ((toTypedBBGSelectiveAdversary P isElemT A n d (ℓ n)).choose (true, st₀)
        (bbgMPKOf P msk)).run (bbgRealKeyOracle P d (ℓ n) msk (targetIDs.map Nat.cast))
      let ct ← (bbgTypedHIBE P d (ℓ n)).encrypt (bbgMPKOf P msk) (targetIDs.map Nat.cast)
        (if b then choice.m₁ else choice.m₀)
      ((toTypedBBGSelectiveAdversary P isElemT A n d (ℓ n)).guess choice.state ct).run
        (bbgRealKeyOracle P d (ℓ n) msk (targetIDs.map Nat.cast)))
    conv =>
      arg 1
      simp only [hvalid, ↓reduceIte, bbgWordSetup, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    conv =>
      arg 2
      simp only [ProbComp.eval_pure, PMF.pure_bind, hbbgValid, ↓reduceIte]
      rw [ProbComp.eval_bind]
      arg 1
      dsimp only [bbgTypedHIBE]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    conv =>
      arg 2
      simp only [PMF.bind_bind, PMF.pure_bind]
    rw [eval_bbgWordSetupBody_eq_typed P isElemT hT_sound A b n d hdec htidList]
    have hstep1 := closeTo_bbgWordSetupBody_typed P isElemT A b n d (ℓ n)
      (targetIDs.map Nat.cast) st₀ (hQ₁ d hd (tgtWord, st₀) ht)
      (fun msk => hQ₂ d hd (tgtWord, st₀) ht msk (targetIDs.map Nat.cast)) typedBody
      (fun _ => rfl)
    refine (hstep1.trans (closeTo_bbgWordSetup_uniform P d (ℓ n) n typedBody)).mono
      (le_of_eq ?_)
    push_cast
    ring

private theorem closeTo_bbgSimKeyOracle_some_none (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (n : ℕ) (y₀Low : Fin ℓ → P.G₀.Carrier d)
    (y₀High : Fin (ℓ - 1) → P.G₀.Carrier d) (mpk : BBGMPK P d ℓ)
    (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID ID : List (ZMod (P.G₀.order d))) :
    CloseTo
      (ProbComp.eval (bbgSimKeyOracle P hℓ y₀Low y₀High mpk β' δ' γ targetID ID
        (some ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d))))
      (ProbComp.eval (bbgSimKeyOracle P hℓ y₀Low y₀High mpk β' δ' γ targetID ID none))
      ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  dsimp only [bbgSimKeyOracle]
  split_ifs
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
    exact (closeTo_sampleExp_uniform P n d).map
      (fun r' => some (bbgSimKey P hℓ y₀Low y₀High mpk β' δ' γ targetID ID r'))
  · exact (CloseTo.refl _).mono zero_le

private theorem closeTo_bbgSimDistinguisher_body (P : PairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool) (A : Encryption.SelectiveIBEAdversaryOf (List Bool))
    (b : Bool) (n : ℕ) (d : P.G₀.Desc) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α s : ZMod (P.G₀.order d)) (Z : P.GT.Carrier d) (st₀ : List Bool)
    (targetID : List (ZMod (P.G₀.order d))) (β' δ' : ZMod (P.G₀.order d))
    (γ : Fin ℓ → ZMod (P.G₀.order d)) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ mpk : BBGMPK P d ℓ, (A.choose n st₀ (encodeBBGMPK P d mpk)).IsQueryBounded Q₁)
    (hQ₂ : ∀ (mpk : BBGMPK P d ℓ),
      ∀ out₁ ∈ (ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose
        (true, st₀) mpk).run (fun ID => bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α)
          (lbdheY0High P d ℓ α) mpk β' δ' γ targetID ID
          (some ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d))))).support,
        out₁.state.1 = true →
          (A.guess n out₁.state.2 (encodeBBGCT P d (bbgSimCT P hℓ (lbdheY0Low P d ℓ α)
            (s • P.G₁.generator d) Z β' δ' γ targetID
            (if b then out₁.m₁ else out₁.m₀)))).IsQueryBounded Q₂) :
    let mpk := bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ' γ targetID
    let samp := (Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d
    let O₁ := fun ID => bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) mpk
      β' δ' γ targetID ID (some samp)
    let O₂ := fun ID => bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) mpk
      β' δ' γ targetID ID none
    CloseTo
      ((ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose
        (true, st₀) mpk).run O₁)).bind fun choice =>
          ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state
            (bbgSimCT P hℓ (lbdheY0Low P d ℓ α) (s • P.G₁.generator d) Z β' δ' γ targetID
              (if b then choice.m₁ else choice.m₀))).run O₁))
      ((ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose
        (true, st₀) mpk).run O₂)).bind fun choice =>
          ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state
            (bbgSimCT P hℓ (lbdheY0Low P d ℓ α) (s • P.G₁.generator d) Z β' δ' γ targetID
              (if b then choice.m₁ else choice.m₀))).run O₂))
      (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
  intro mpk samp O₁ O₂
  let ε : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ n)⁻¹
  have hO : ∀ ID, CloseTo (ProbComp.eval (O₁ ID)) (ProbComp.eval (O₂ ID)) ε := fun ID =>
    closeTo_bbgSimKeyOracle_some_none P d hℓ n (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) mpk
      β' δ' γ targetID ID
  have hC : CloseTo (ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose
      (true, st₀) mpk).run O₁))
      (ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose
        (true, st₀) mpk).run O₂)) (Q₁ * ε) := by
    dsimp only [toTypedBBGSelectiveAdversary]
    simp only [ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_bind,
      ProbComp.eval_pure]
    exact CloseTo.bind_left (closeTo_run_toTypedProg P d ℓ hO (hQ₁ mpk)) _
  have hG : CloseTo ((ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose
      (true, st₀) mpk).run O₁)).bind fun choice =>
        ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state
          (bbgSimCT P hℓ (lbdheY0Low P d ℓ α) (s • P.G₁.generator d) Z β' δ' γ targetID
            (if b then choice.m₁ else choice.m₀))).run O₁))
      ((ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose
        (true, st₀) mpk).run O₁)).bind fun choice =>
        ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state
          (bbgSimCT P hℓ (lbdheY0Low P d ℓ α) (s • P.G₁.generator d) Z β' δ' γ targetID
            (if b then choice.m₁ else choice.m₀))).run O₂)) (Q₂ * ε) := by
    refine CloseTo.bind_right _ fun choice hch => ?_
    dsimp only [toTypedBBGSelectiveAdversary]
    by_cases hst : choice.state.1 = true
    · simp only [hst, ↓reduceIte]
      exact closeTo_run_toTypedProg P d ℓ hO (hQ₂ mpk choice hch hst)
    · simp only [hst, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure]
      exact (CloseTo.refl _).mono zero_le
  refine (hG.trans (hC.bind_left _)).mono (le_of_eq ?_)
  push_cast
  ring

private theorem closeTo_bbgSimDistinguisher_some_none (P : PairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool) (A : Encryption.SelectiveIBEAdversaryOf (List Bool))
    (b : Bool) (n : ℕ) (d : P.G₀.Desc) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α s : ZMod (P.G₀.order d)) (Z : P.GT.Carrier d) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ t ∈ (ProbComp.eval (A.target n)).support,
      ∀ mpk : BBGMPK P d ℓ, (A.choose n t.2 (encodeBBGMPK P d mpk)).IsQueryBounded Q₁)
    (hQ₂ : ∀ t ∈ (ProbComp.eval (A.target n)).support,
      ∀ (mpk : BBGMPK P d ℓ) (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
        (targetID : List (ZMod (P.G₀.order d))),
        ∀ out₁ ∈ (ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose
          (true, t.2) mpk).run (fun ID => bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α)
            (lbdheY0High P d ℓ α) mpk β' δ' γ targetID ID
            (some ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d))))).support,
          out₁.state.1 = true →
            (A.guess n out₁.state.2 (encodeBBGCT P d (bbgSimCT P hℓ (lbdheY0Low P d ℓ α)
              (s • P.G₁.generator d) Z β' δ' γ targetID
              (if b then out₁.m₁ else out₁.m₀)))).IsQueryBounded Q₂) :
    CloseTo
      (ProbComp.eval (bbgSimDistinguisher P d ℓ hℓ
        (toTypedBBGSelectiveAdversary P isElemT A n d ℓ) b
        (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (lbdheY1Low P d ℓ α) (s • P.G₁.generator d) Z
        (some ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d))
        (some ((fun hs (i : Fin ℓ) => (hs.getD i.val 0 : ZMod (P.G₀.order d))) <$>
          OracleComp.replicate ℓ (P.G₀.sampleExp n d)))))
      (ProbComp.eval (bbgSimDistinguisher P d ℓ hℓ
        (toTypedBBGSelectiveAdversary P isElemT A n d ℓ) b
        (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (lbdheY1Low P d ℓ α) (s • P.G₁.generator d) Z
        none none))
      (((2 + ℓ + Q₁ + Q₂ : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
  let ε : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ n)⁻¹
  dsimp only [bbgSimDistinguisher, toTypedBBGSelectiveAdversary]
  simp only [ProbComp.eval_bind, PMF.bind_bind]
  refine CloseTo.bind_right _ fun ⟨tgtWord, st₀⟩ ht => ?_
  cases hdec : decodeBBGID (P.G₀.order d) ℓ tgtWord with
  | none =>
    simp only [ProbComp.eval_pure, PMF.pure_bind, bbgValidIDBool,
      List.length_replicate, show ¬ (ℓ + 1 ≤ ℓ) by omega, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    exact (CloseTo.refl _).mono zero_le
  | some targetID =>
    have hbbg : bbgValidIDBool ℓ targetID = true := bbgValidIDBool_of_decodeBBGID hdec
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hbbg, ↓reduceIte,
      ProbComp.eval_uniform]
    let expS := ProbComp.eval ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d)
    let γS := ProbComp.eval ((fun hs (i : Fin ℓ) => (hs.getD i.val 0 : ZMod (P.G₀.order d))) <$>
      OracleComp.replicate ℓ (P.G₀.sampleExp n d))
    let U := PMF.uniformOfFintype (ZMod (P.G₀.order d))
    let Uγ := PMF.uniformOfFintype (Fin ℓ → ZMod (P.G₀.order d))
    let body (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
        (samp : Option (ProbComp (ZMod (P.G₀.order d)))) : Game :=
      let mpk := bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ' γ targetID
      let oracle := fun ID => bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) mpk
        β' δ' γ targetID ID samp
      (ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose
        (true, st₀) mpk).run oracle)).bind fun choice =>
        ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).guess choice.state
          (bbgSimCT P hℓ (lbdheY0Low P d ℓ α) (s • P.G₁.generator d) Z β' δ' γ targetID
            (if b then choice.m₁ else choice.m₀))).run oracle)
    have hSamp : CloseTo
        (expS.bind fun β' => expS.bind fun δ' => γS.bind fun γ =>
          body β' δ' γ (some ((Nat.cast : ℕ → ZMod (P.G₀.order d)) <$> P.G₀.sampleExp n d)))
        (expS.bind fun β' => expS.bind fun δ' => γS.bind fun γ => body β' δ' γ none)
        (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * ε) :=
      CloseTo.bind_right _ fun β' _ => CloseTo.bind_right _ fun δ' _ =>
        CloseTo.bind_right _ fun γ _ =>
          closeTo_bbgSimDistinguisher_body P isElemT A b n d hℓ α s Z st₀ targetID β' δ' γ
            Q₁ Q₂ (hQ₁ (tgtWord, st₀) ht) (fun mpk => hQ₂ (tgtWord, st₀) ht mpk β' δ' γ targetID)
    have hβ : CloseTo
        (expS.bind fun β' => expS.bind fun δ' => γS.bind fun γ => body β' δ' γ none)
        (U.bind fun β' => expS.bind fun δ' => γS.bind fun γ => body β' δ' γ none) ε :=
      (closeTo_sampleExp_uniform P n d).bind_left _
    have hδ : CloseTo
        (U.bind fun β' => expS.bind fun δ' => γS.bind fun γ => body β' δ' γ none)
        (U.bind fun β' => U.bind fun δ' => γS.bind fun γ => body β' δ' γ none) ε :=
      CloseTo.bind_right _ fun β' _ => (closeTo_sampleExp_uniform P n d).bind_left _
    have hγ : CloseTo
        (U.bind fun β' => U.bind fun δ' => γS.bind fun γ => body β' δ' γ none)
        (U.bind fun β' => U.bind fun δ' => Uγ.bind fun γ => body β' δ' γ none)
        ((ℓ : ℝ≥0∞) * ε) :=
      CloseTo.bind_right _ fun β' _ => CloseTo.bind_right _ fun δ' _ =>
        (closeTo_replicate_sampleExp_uniform P n d ℓ).bind_left _
    refine (hSamp.trans (hβ.trans (hδ.trans hγ))).mono (le_of_eq ?_)
    push_cast
    ring

private theorem exists_poly_bbgWordQueryBounds (P : PairingGroupFamily)
    {ℓ : ℕ → ℕ} (hℓ_poly : PolynomiallyBounded ℓ)
    {gen : ℕ → ProbComp P.G₀.Desc} (hgen : IsPPTOn encUnary P.G₀.encDesc gen)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    ∃ Q₁ Q₂ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧ PolynomiallyBounded Q₂ ∧ ∀ n,
      (∀ d ∈ (ProbComp.eval (gen n)).support, ∀ t ∈ (ProbComp.eval (A.target n)).support,
        ∀ mpk : BBGMPK P d (ℓ n), (A.choose n t.2 (encodeBBGMPK P d mpk)).IsQueryBounded (Q₁ n)) ∧
      (∀ d ∈ (ProbComp.eval (gen n)).support, ∀ t ∈ (ProbComp.eval (A.target n)).support,
        ∀ (mpk : BBGMPK P d (ℓ n)) (oracle : Unit × List Bool → StateT Unit PMF (List Bool))
          (out₁ : Encryption.ChoiceOut (List Bool)) (st₁ : Unit),
          (out₁, st₁) ∈ (ProbOracleComp.runWith oracle
            (A.choose n t.2 (encodeBBGMPK P d mpk)) ()).support →
          ∀ ct : BBGCT P d, (A.guess n out₁.state (encodeBBGCT P d ct)).IsQueryBounded (Q₂ n)) := by
  obtain ⟨cG, kG, hG⟩ := hgen.length_le
  obtain ⟨c₀, k₀, hL₀⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, k₁, hL₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cT, kT, hLT⟩ := P.GT.toFamily.exists_length_encode_le
  obtain ⟨cℓ, kℓ, hℓBd⟩ := Cslib.polynomiallyBounded_iff_le.mp hℓ_poly
  let LD : ℕ → ℕ := fun n => cG * (n + 1) ^ kG
  let E₀ : ℕ → ℕ := fun n => c₀ * (LD n + 1) ^ k₀
  let E₁ : ℕ → ℕ := fun n => c₁ * (LD n + 1) ^ k₁
  let ET : ℕ → ℕ := fun n => cT * (LD n + 1) ^ kT
  let L : ℕ → ℕ := fun n => cℓ * (n + 1) ^ kℓ
  let pkLen : ℕ → ℕ := fun n => 14 + 4 * E₀ n + 8 * E₁ n + 4 * L n * (E₀ n + E₁ n + 2)
  let ctLen : ℕ → ℕ := fun n => 2 + 4 * E₁ n + ET n
  have hpkPoly : PolynomiallyBounded pkLen := by
    dsimp only [pkLen, L, E₀, E₁, LD]
    fun_prop
  have hctPoly : PolynomiallyBounded ctLen := by
    dsimp only [ctLen, E₁, ET, LD]
    fun_prop
  obtain ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, hQs⟩ := hA.exists_poly_query_bounds hpkPoly hctPoly
  refine ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, fun n => ?_⟩
  have hBound (d : P.G₀.Desc) (hd : d ∈ (ProbComp.eval (gen n)).support) :
      (∀ mpk : BBGMPK P d (ℓ n), (encodeBBGMPK P d mpk).length ≤ pkLen n) ∧
      (∀ ct : BBGCT P d, (encodeBBGCT P d ct).length ≤ ctLen n) := by
    have hdesc : (P.G₀.encDesc d).length ≤ LD n := by simpa [LD] using hG n d hd
    have he₀ : ∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ E₀ n := fun x =>
      (hL₀ d x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hdesc 1) _))
    have he₁ : ∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ E₁ n := fun x =>
      (hL₁ d x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hdesc 1) _))
    have heT : ∀ x : P.GT.Carrier d, (P.GT.encode d x).length ≤ ET n := fun x =>
      (hLT d x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hdesc 1) _))
    have hℓn : ℓ n ≤ L n := hℓBd n
    refine ⟨fun mpk => (encodeBBGMPK_length_le he₀ he₁ mpk).trans (by dsimp only [pkLen]; gcongr),
      fun ct => encodeBBGCT_length_le he₁ heT ct⟩
  refine ⟨fun d hd t ht mpk =>
      (hQs n n le_rfl t ht (encodeBBGMPK P d mpk) ((hBound d hd).1 mpk)).1,
    fun d hd t ht mpk oracle out₁ st₁ hout₁ ct =>
      (hQs n n le_rfl t ht (encodeBBGMPK P d mpk) ((hBound d hd).1 mpk)).2 () oracle out₁ st₁
        hout₁ (encodeBBGCT P d ct) ((hBound d hd).2 ct)⟩

private theorem isQueryBounded_toTyped_guess (P : PairingGroupFamily)
    (isElemT : P.G₀.Desc × List Bool → Bool) (A : Encryption.SelectiveIBEAdversaryOf (List Bool))
    (n : ℕ) (d : P.G₀.Desc) (ℓ : ℕ) (mpk : BBGMPK P d ℓ) (st₀ : List Bool)
    (typedO : List (ZMod (P.G₀.order d)) → ProbComp (Option (BBGSK P d)))
    {Q₂ : ℕ}
    (hQ₂ : ∀ (oracle : Unit × List Bool → StateT Unit PMF (List Bool))
      (out₁ : Encryption.ChoiceOut (List Bool)) (st₁ : Unit),
      (out₁, st₁) ∈
        (ProbOracleComp.runWith oracle (A.choose n st₀ (encodeBBGMPK P d mpk)) ()).support →
      ∀ ct : BBGCT P d, (A.guess n out₁.state (encodeBBGCT P d ct)).IsQueryBounded Q₂)
    {out₁ : BBGSelectiveChoice P d (Bool × List Bool)}
    (hout₁ : out₁ ∈ (ProbComp.eval (((toTypedBBGSelectiveAdversary P isElemT A n d ℓ).choose
      (true, st₀) mpk).run typedO)).support) (ct : BBGCT P d) :
    (A.guess n out₁.state.2 (encodeBBGCT P d ct)).IsQueryBounded Q₂ := by
  let W := fun req : Unit × List Bool => match decodeBBGID (P.G₀.order d) ℓ req.2 with
    | some ID => (fun skOpt : Option (BBGSK P d) =>
        encSilentOption encBits (skOpt.map (encodeBBGSK P d))) <$> typedO ID
    | none => return encSilentOption encBits none
  have hout₁' : out₁ ∈ (ProbComp.eval ((do
      let a ← toTypedProg P d ℓ (A.choose n st₀ (encodeBBGMPK P d mpk))
      pure (⟨decodeGT P d a.msg₀, decodeGT P d a.msg₁,
        (isElemT (d, a.msg₀) && isElemT (d, a.msg₁), a.state)⟩ :
          BBGSelectiveChoice P d (Bool × List Bool))).run typedO)).support := hout₁
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_bind] at hout₁'
  rcases (PMF.mem_support_bind_iff _ _ _).1 hout₁' with ⟨outW, houtW, hout₁''⟩
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout₁''
  subst hout₁''
  dsimp only
  rw [← eval_runWordKeyOracle_eq_run_toTypedProg P d ℓ W typedO (fun _ => rfl),
    runWordKeyOracle_eq_run, eval_run_eq_map_fst_runWith W] at houtW
  rcases (PMF.mem_support_map_iff _ _ _).1 houtW with ⟨⟨outW', stW⟩, hWsupp, rfl⟩
  exact hQ₂ (fun req => StateT.lift (ProbComp.eval (W req))) outW' () hWsupp ct

private theorem closeTo_bdheGames_lbdhe (P : PairingGroupFamily)
    {ℓ : ℕ → ℕ} (hℓ_pos : ∀ n, 1 ≤ ℓ n) (setup : ℕ → PMF P.G₀.Desc)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (hT_sound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (b : Bool) (n Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ t ∈ (ProbComp.eval (A.target n)).support,
      ∀ mpk : BBGMPK P d (ℓ n), (A.choose n t.2 (encodeBBGMPK P d mpk)).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ t ∈ (ProbComp.eval (A.target n)).support,
      ∀ (mpk : BBGMPK P d (ℓ n)) (oracle : Unit × List Bool → StateT Unit PMF (List Bool))
        (out₁ : Encryption.ChoiceOut (List Bool)) (st₁ : Unit),
        (out₁, st₁) ∈ (ProbOracleComp.runWith oracle
          (A.choose n t.2 (encodeBBGMPK P d mpk)) ()).support →
        ∀ ct : BBGCT P d, (A.guess n out₁.state (encodeBBGCT P d ct)).IsQueryBounded Q₂) :
    Game.advantage (bdheRealGame P ℓ setup (bbgBDHEAdversary P isElemT A b) n)
      ((setup n).bind fun d => ProbComp.eval (lbdheRealExperiment P d (ℓ n)
        (bbgSimDistinguisher P d (ℓ n) (hℓ_pos n)
          (toTypedBBGSelectiveAdversary P isElemT A n d (ℓ n)) b))) ≤
      ((2 + ℓ n + Q₁ + Q₂ : ℕ) : ℝ≥0) / 2 ^ n ∧
    Game.advantage (bdheRandomGame P ℓ setup (bbgBDHEAdversary P isElemT A b) n)
      ((setup n).bind fun d => ProbComp.eval (lbdheRandomExperiment P d (ℓ n)
        (bbgSimDistinguisher P d (ℓ n) (hℓ_pos n)
          (toTypedBBGSelectiveAdversary P isElemT A n d (ℓ n)) b))) ≤
      ((2 + ℓ n + Q₁ + Q₂ : ℕ) : ℝ≥0) / 2 ^ n := by
  have hStep (d : P.G₀.Desc) (hd : d ∈ (setup n).support) (α s : ZMod (P.G₀.order d))
      (Z : P.GT.Carrier d) :
      CloseTo
        (ProbComp.eval (bbgBDHEAdversary P isElemT A b n ⟨d, bdheG₁Powers P d (ℓ n) α,
          P.G₁.toFamily.powerTable d (ℓ n) α, P.G₁.encode d (s • P.G₁.generator d),
          P.GT.encode d Z⟩))
        (ProbComp.eval (bbgSimDistinguisher P d (ℓ n) (hℓ_pos n)
          (toTypedBBGSelectiveAdversary P isElemT A n d (ℓ n)) b
          (lbdheY0Low P d (ℓ n) α) (lbdheY0High P d (ℓ n) α) (lbdheY1Low P d (ℓ n) α)
          (s • P.G₁.generator d) Z none none))
        (((2 + ℓ n + Q₁ + Q₂ : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
    rw [eval_bbgBDHEAdversary_eq_bbgSimDistinguisher P isElemT hT_sound A b n d (hℓ_pos n)]
    exact closeTo_bbgSimDistinguisher_some_none P isElemT A b n d (hℓ_pos n) α s Z Q₁ Q₂
      (hQ₁ d hd) (fun t ht mpk β' δ' γ targetID out₁ hout₁ _ =>
        isQueryBounded_toTyped_guess P isElemT A n d (ℓ n) mpk t.2 _ (hQ₂ d hd t ht mpk) hout₁ _)
  constructor
  · rw [← Game.closeTo_iff_advantage_le, ENNReal.coe_div (pow_ne_zero n two_ne_zero),
      div_eq_mul_inv, ENNReal.coe_natCast]
    dsimp only [bdheRealGame, lbdheRealExperiment]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
    refine CloseTo.bind_right _ fun d hd => CloseTo.bind_right _ fun α _ =>
      CloseTo.bind_right _ fun s _ => ?_
    rw [sessionKey, P.pair_generator d]
    exact hStep d hd α s _
  · rw [← Game.closeTo_iff_advantage_le, ENNReal.coe_div (pow_ne_zero n two_ne_zero),
      div_eq_mul_inv, ENNReal.coe_natCast]
    dsimp only [bdheRandomGame, lbdheRandomExperiment]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
    refine CloseTo.bind_right _ fun d hd => CloseTo.bind_right _ fun α _ =>
      CloseTo.bind_right _ fun s _ => CloseTo.bind_right _ fun z _ => hStep d hd α s _

private theorem exists_advantage_bbgWordSelective_le (P : PairingGroupFamily)
    {ℓ : ℕ → ℕ} (hℓ_poly : PolynomiallyBounded ℓ) (hℓ_pos : ∀ n, 1 ≤ ℓ n)
    {gen : ℕ → ProbComp P.G₀.Desc} (hgen : IsPPTOn encUnary P.G₀.encDesc gen)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT_sound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
      Game.advantage
        (bbgWordSelectiveGame P ℓ (fun n => ProbComp.eval (gen n)) isElemT A false n)
        (bbgWordSelectiveGame P ℓ (fun n => ProbComp.eval (gen n)) isElemT A true n) ≤
        Game.advantage
          (bdheRealGame P ℓ (fun n => ProbComp.eval (gen n)) (bbgBDHEAdversary P isElemT A false) n)
          (bdheRandomGame P ℓ (fun n => ProbComp.eval (gen n))
            (bbgBDHEAdversary P isElemT A false) n) +
        Game.advantage
          (bdheRealGame P ℓ (fun n => ProbComp.eval (gen n)) (bbgBDHEAdversary P isElemT A true) n)
          (bdheRandomGame P ℓ (fun n => ProbComp.eval (gen n))
            (bbgBDHEAdversary P isElemT A true) n) +
        (p n : ℝ≥0) / 2 ^ n := by
  obtain ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, hQs⟩ := exists_poly_bbgWordQueryBounds P hℓ_poly hgen hA
  let setup : ℕ → PMF P.G₀.Desc := fun n => ProbComp.eval (gen n)
  let p : ℕ → ℕ := fun n => 16 + 6 * ℓ n + 6 * Q₁ n + 6 * Q₂ n
  refine ⟨p, by dsimp only [p]; fun_prop, fun n => ?_⟩
  have hQ₁d := (hQs n).1; have hQ₂d := (hQs n).2
  let sim := fun d b =>
    bbgSimDistinguisher P d (ℓ n) (hℓ_pos n) (toTypedBBGSelectiveAdversary P isElemT A n d (ℓ n)) b
  set WGame := fun b => bbgWordSelectiveGame P ℓ setup isElemT A b n
  set SReal := fun b =>
    (setup n).bind fun d => ProbComp.eval (lbdheRealExperiment P d (ℓ n) (sim d b))
  set SRand := fun b =>
    (setup n).bind fun d => ProbComp.eval (lbdheRandomExperiment P d (ℓ n) (sim d b))
  set BReal := fun b => bdheRealGame P ℓ setup (bbgBDHEAdversary P isElemT A b) n
  set BRand := fun b => bdheRandomGame P ℓ setup (bbgBDHEAdversary P isElemT A b) n
  have hWordAdv (b : Bool) : Game.advantage (WGame b)
      ((setup n).bind fun d => ProbComp.eval (bbgSelectiveExperiment P d (ℓ n)
        (toTypedBBGSelectiveAdversary P isElemT A n d (ℓ n)) b)) ≤
      ((4 + ℓ n + Q₁ n + Q₂ n : ℕ) : ℝ≥0) / 2 ^ n := by
    rw [← Game.closeTo_iff_advantage_le, ENNReal.coe_div (pow_ne_zero n two_ne_zero),
      div_eq_mul_inv, ENNReal.coe_natCast]
    exact closeTo_bbgWordSelectiveGame_typed P ℓ setup isElemT hT_sound A b n (Q₁ n) (Q₂ n)
      (fun d hd t ht msk => hQ₁d d hd t ht (bbgMPKOf P msk))
      (fun d hd t ht msk targetID out₁ hout₁ _ _ =>
        isQueryBounded_toTyped_guess P isElemT A n d (ℓ n) (bbgMPKOf P msk) t.2 _
          (hQ₂d d hd t ht (bbgMPKOf P msk)) hout₁ _)
  have hBDHE0 := closeTo_bdheGames_lbdhe P hℓ_pos setup isElemT hT_sound A false n (Q₁ n) (Q₂ n)
    hQ₁d hQ₂d
  have hBDHE1 := closeTo_bdheGames_lbdhe P hℓ_pos setup isElemT hT_sound A true n (Q₁ n) (Q₂ n)
    hQ₁d hQ₂d
  have hRandEq : SRand false = SRand true := congrArg (PMF.bind _) (funext fun d =>
    eval_lbdheRandom_bbgSimDistinguisher_eq P d (ℓ n) (hℓ_pos n) _)
  have hSelReal (b : Bool) : ((setup n).bind fun d => ProbComp.eval (bbgSelectiveExperiment P d
      (ℓ n) (toTypedBBGSelectiveAdversary P isElemT A n d (ℓ n)) b)) = SReal b :=
    congrArg (PMF.bind _) (funext fun d =>
      (eval_lbdheReal_bbgSimDistinguisher P d (ℓ n) (hℓ_pos n) _ b).symm)
  have hW0 : Game.advantage (WGame false) (SReal false) ≤
      ((4 + ℓ n + Q₁ n + Q₂ n : ℕ) : ℝ≥0) / 2 ^ n := hSelReal false ▸ hWordAdv false
  have hW1 : Game.advantage (SReal true) (WGame true) ≤
      ((4 + ℓ n + Q₁ n + Q₂ n : ℕ) : ℝ≥0) / 2 ^ n := by
    rw [Game.advantage_comm, ← hSelReal true]; exact hWordAdv true
  have htr : Game.advantage (WGame false) (WGame true) ≤
      Game.advantage (WGame false) (SReal false) + Game.advantage (SReal false) (BReal false) +
      Game.advantage (BReal false) (BRand false) + Game.advantage (BRand false) (SRand false) +
      Game.advantage (SRand true) (BRand true) + Game.advantage (BRand true) (BReal true) +
      Game.advantage (BReal true) (SReal true) + Game.advantage (SReal true) (WGame true) := by
    game_trans [SReal false, BReal false, BRand false, SRand false, SRand true,
      BRand true, BReal true, SReal true] using
      [le_rfl, le_rfl, le_rfl, le_rfl, hRandEq, le_rfl, le_rfl, le_rfl, le_rfl]
  refine htr.trans ?_
  rw [Game.advantage_comm (SReal false) (BReal false),
    Game.advantage_comm (SRand true) (BRand true),
    Game.advantage_comm (BRand true) (BReal true)]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    hW0 hBDHE0.1) le_rfl) hBDHE0.2) hBDHE1.2) le_rfl) hBDHE1.1) hW1).trans_eq ?_
  dsimp only [p]; push_cast; ring

/-- Word-level asymptotic selective-ID IND-sID-CPA reduction step under
`BGWBroadcastEnc.DecisionBDHEHard` ([BonehBoyenGoh2005]): for any polynomially bounded depth
schedule `ℓ` with `1 ≤ ℓ n`, any uniform strict-PPT group generator `gen` satisfying
`BGWBroadcastEnc.DecisionBDHEHard`, and any polynomial-time `G_T` validity check `isElemT`
admitting only encoded `G_T` elements, no uniform strict-PPT selective adversary has
non-negligible advantage in `bbgWordSelectiveGame`. -/
theorem bbgWordSelective_of_decisionBDHEHard (P : PairingGroupFamily)
    {ℓ : ℕ → ℕ} (hℓ_poly : PolynomiallyBounded ℓ) (hℓ_pos : ∀ n, 1 ≤ ℓ n)
    {gen : ℕ → ProbComp P.G₀.Desc} (hgen : IsPPTOn encUnary P.G₀.encDesc gen)
    (hBDHE : BGWBroadcastEnc.DecisionBDHEHard P fun n => ProbComp.eval (gen n))
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT_ppt : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hT_sound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    Negligible fun n =>
      Game.advantage
        (bbgWordSelectiveGame P ℓ (fun n => ProbComp.eval (gen n)) isElemT A false n)
        (bbgWordSelectiveGame P ℓ (fun n => ProbComp.eval (gen n)) isElemT A true n) := by
  obtain ⟨p, hp, hle⟩ := exists_advantage_bbgWordSelective_le P hℓ_poly hℓ_pos hgen hT_sound hA
  have h₀ := hBDHE ℓ hℓ_poly hℓ_pos (bbgBDHEAdversary P isElemT A false)
    (isPPT_bbgBDHEAdversary P hT_ppt hA false)
  have h₁ := hBDHE ℓ hℓ_poly hℓ_pos (bbgBDHEAdversary P isElemT A true)
    (isPPT_bbgBDHEAdversary P hT_ppt hA true)
  negligible using hle

end Cslib.Crypto.BBGHIBE
