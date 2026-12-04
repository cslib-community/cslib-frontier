/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Word-level BGLS verifiably encrypted signatures over decodable pairing families

This module builds the word-level algorithms, polynomial-time and strict-PPT certificates,
soundness, completeness, universal adjudication soundness, uniqueness, and statistical
re-randomization hiding for the asymmetric BGLS verifiably encrypted signature scheme
(`CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig`) over a
`DecodablePairingGroupFamily`.

In the `PairingGroupFamily` conventions, `P.G₀` plays the role of the signature/digest/blinding
group (`G₁` in `Params`), `P.G₁` plays the role of the verification-key group (`G₂` in `Params`),
and `P.GT` is the target group. Every description `d : P.G₀.Desc` yields fixed parameters
`toParams P d` satisfying `Params.LeftNondegenerate` (`leftNondegenerate_toParams`).

## Main definitions

* `Cslib.Crypto.VerifiablyEncryptedSig.toParams`: fixed `Params` induced by a pairing family and
  group description `d`.
* `Cslib.Crypto.VerifiablyEncryptedSig.encodeVES`, `decodeVES`, `isValidVES`, `encodeAdjPK`:
  canonical word codecs for VES pairs `(ω, μ) ∈ G₀ × G₀` and adjudicator keys `(pkA₁, pkA₂)`.
* `Cslib.Crypto.VerifiablyEncryptedSig.vesSignerKeyGenWord`, `vesAdjKeyGenWord`,
  `vesAdjKeyCheckWord`: word-level signer/adjudicator key generation and key-consistency check.
* `Cslib.Crypto.VerifiablyEncryptedSig.vesCreateWord`, `vesWordCreate`, `vesVerifyWord`,
  `vesWordVerify`, `vesReRandWord`, `vesAdjudicateWord`: word-level VES creation, verification,
  re-randomization, and adjudication algorithms.

## Main results

* `isPPTOn_vesSignerKeyGenWord`, `isPPTOn_vesAdjKeyGenWord`,
  `computableInPolyTime_vesAdjKeyCheckWord`, `isPPTOn_vesCreateWord`,
  `isOraclePPTOn_vesWordCreate`, `computableInPolyTime_vesVerifyWord`,
  `isOraclePPTOn_vesWordVerify`, `isPPTOn_vesReRandWord`,
  `computableInPolyTime_vesAdjudicateWord`: uniform strict-PPT / polynomial-time certificates for
  every algorithm.
* `vesVerifyWord_iff_verifyVES`, `vesVerifyWord_vesCreateWord`, `vesVerifyWord_vesReRandWord`,
  `vesAdjudicateWord_vesReRandWord`: word-level verification equivalence, completeness, and
  re-randomization invariance.
* `blsVerify_vesAdjudicateWord_of_vesVerifyWord`, `vesAdjudicateWord_eq_blsSign_of_vesVerifyWord`:
  universal word-level adjudication soundness and uniqueness.
* `closeTo_vesReRandWord_vesCreateWord`: `(2 : ℝ≥0∞) / 2 ^ n` statistical re-randomization hiding
  for every valid word-level VES.

## References

* D. Boneh, C. Gentry, B. Lynn, and H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003.
-/

public section

namespace Cslib.Crypto.VerifiablyEncryptedSig

open Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Bridge to `Params` and compound encodings -/

/-- Fixed BGLS `Params` induced by a `PairingGroupFamily` `P` and description `d`, mapping `P.G₀`
to the signature/blinding group and `P.G₁` to the verification-key group. -/
@[expose] def toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) where
  g₁ := P.G₀.generator d
  g₂ := P.G₁.generator d
  pair := P.pair d

/-- Every `PairingGroupFamily` description satisfies `Params.LeftNondegenerate`. -/
theorem leftNondegenerate_toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (toParams P d).LeftNondegenerate := fun x hx =>
  P.pair_right_generator_injective d (by simpa only [toParams, map_zero, LinearMap.zero_apply]
    using hx)

/-- Total decoder for framed bit-string pairs `(w₁, w₂)`. -/
@[expose] def vesPairDecoder : Decoder (encProd encBits encBits) :=
  Decoder.pair Decoder.bits Decoder.bits

/-- Encoding of a word-level `(w₁, w₂)` pair (used for VES pairs and adjudicator keys). -/
abbrev encWordPair : (List Bool × List Bool) ↪ List Bool :=
  encProd encBits encBits

/-- Encoding of `(1ⁿ, d)` for key generation. -/
abbrev encVESKeyGenInput (P : PairingGroupFamily) : (ℕ × P.G₀.Desc) ↪ List Bool :=
  encProd encUnary P.G₀.encDesc

/-- Encoding of `((pkA₁, pkA₂), skA)` returned by `vesAdjKeyGenWord`. -/
abbrev encVESAdjKeyPair : ((List Bool × List Bool) × List Bool) ↪ List Bool :=
  encProd encWordPair encBits

/-- Encoding of `(d, pkA₁, pkA₂)` for `vesAdjKeyCheckWord`. -/
abbrev encVESAdjKeyCheckInput (P : PairingGroupFamily) :
    (P.G₀.Desc × List Bool × List Bool) ↪ List Bool :=
  encProd P.G₀.encDesc encWordPair

/-- Encoding of `(1ⁿ, d, skS, pkA₁, h)` for `vesCreateWord`. -/
abbrev encVESCreateInput (P : PairingGroupFamily) :
    (ℕ × P.G₀.Desc × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc (encProd encBits encWordPair))

/-- Encoding of `(1ⁿ, d, limit, skS, pkA₁, msg)` for `vesWordCreate`. -/
abbrev encVESWordCreateInput (P : PairingGroupFamily) :
    (ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc (encProd encUnary (encProd encBits encWordPair)))

/-- Encoding of `(d, pkS, pkA₂, h, ves)` for `vesVerifyWord`. -/
abbrev encVESVerifyInput (P : PairingGroupFamily) :
    (P.G₀.Desc × List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits (encProd encBits encWordPair))

/-- Encoding of `(d, limit, pkS, pkA₂, msg, ves)` for `vesWordVerify`. -/
abbrev encVESWordVerifyInput (P : PairingGroupFamily) :
    (P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encUnary (encProd encBits (encProd encBits encWordPair)))

/-- Encoding of `(1ⁿ, d, pkA₁, ves)` for `vesReRandWord`. -/
abbrev encVESReRandInput (P : PairingGroupFamily) :
    (ℕ × P.G₀.Desc × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc encWordPair)

/-- Encoding of `(d, skA, ves)` for `vesAdjudicateWord`. -/
abbrev encVESAdjudicateInput (P : PairingGroupFamily) :
    (P.G₀.Desc × List Bool × List Bool) ↪ List Bool :=
  encProd P.G₀.encDesc encWordPair

/-! ### Canonical word codecs for VES pairs and adjudicator keys -/

/-- Canonical word encoding of a typed VES pair `⟨ω, μ⟩ ∈ G₀ × G₀`. -/
@[expose] def encodeVES (P : PairingGroupFamily) (d : P.G₀.Desc) (v : VES (P.G₀.Carrier d)) :
    List Bool :=
  encWordPair (P.G₀.encode d v.omega, P.G₀.encode d v.mu)

/-- Canonical word encoding of a typed adjudicator public-key pair `(pkA₁, pkA₂) ∈ G₀ × G₁`. -/
@[expose] def encodeAdjPK (P : PairingGroupFamily) (d : P.G₀.Desc)
    (pkA₁ : P.G₀.Carrier d) (pkA₂ : P.G₁.Carrier d) : List Bool :=
  encWordPair (P.G₀.encode d pkA₁, P.G₁.encode d pkA₂)

/-- Canonical decoder for a word-encoded VES pair: checks exact pair framing and `P.decode₀` on
both components. -/
@[expose] def decodeVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) :
    Option (VES (P.G₀.Carrier d)) :=
  let p := vesPairDecoder.decode w
  if encWordPair p = w then
    match P.decode₀ d p.1, P.decode₀ d p.2 with
    | some ω, some μ => some ⟨ω, μ⟩
    | _, _ => none
  else none

/-- Boolean canonical validity test for a word-encoded VES pair. -/
@[expose] def isValidVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) : Bool :=
  let p := vesPairDecoder.decode w
  decide (encWordPair p = w) && P.isElem₀ (d, p.1) && P.isElem₀ (d, p.2)

/-- Decoding an encoded VES recovers the original value. -/
@[simp] theorem decodeVES_encodeVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (v : VES (P.G₀.Carrier d)) :
    decodeVES P d (encodeVES P.toPairingGroupFamily d v) = some v := by
  simp only [decodeVES, encodeVES, vesPairDecoder, Decoder.decode_enc, ↓reduceIte,
    P.decode₀_encode]

/-- A word that decodes to `some v` equals `encodeVES P d v`. -/
theorem encodeVES_eq_of_decodeVES_eq_some (P : DecodablePairingGroupFamily) {d : P.G₀.Desc}
    {w : List Bool} {v : VES (P.G₀.Carrier d)} (h : decodeVES P d w = some v) :
    w = encodeVES P.toPairingGroupFamily d v := by
  unfold decodeVES at h
  dsimp only at h
  split_ifs at h with hframe
  · cases h1 : P.decode₀ d (vesPairDecoder.decode w).1 with
    | none => simp [h1] at h
    | some ω =>
      cases h2 : P.decode₀ d (vesPairDecoder.decode w).2 with
      | none => simp [h1, h2] at h
      | some μ =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        have hw1 := P.encode_eq_of_decode₀_eq_some h1
        have hw2 := P.encode_eq_of_decode₀_eq_some h2
        rw [← hframe, encodeVES, ← hw1, ← hw2]

/-- `isValidVES` is true iff `decodeVES` returns `some _`. -/
theorem isValidVES_eq_isSome_decodeVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) :
    isValidVES P d w = (decodeVES P d w).isSome := by
  unfold isValidVES decodeVES DecodablePairingGroupFamily.isElem₀
    DecodablePrimeOrderGroupFamily.isElem DecodablePairingGroupFamily.toDecodableG₀
  dsimp only
  by_cases hframe : encWordPair (vesPairDecoder.decode w) = w
  · simp only [hframe, decide_true, Bool.true_and, ↓reduceIte]
    cases P.decode₀ d (vesPairDecoder.decode w).1 <;>
      cases P.decode₀ d (vesPairDecoder.decode w).2 <;> rfl
  · simp only [hframe, decide_false, Bool.false_and, ↓reduceIte, Option.isSome_none]

/-- Every canonical encoded VES passes `isValidVES`. -/
@[simp] theorem isValidVES_encodeVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (v : VES (P.G₀.Carrier d)) :
    isValidVES P d (encodeVES P.toPairingGroupFamily d v) = true := by
  rw [isValidVES_eq_isSome_decodeVES, decodeVES_encodeVES]; rfl

/-- `isValidVES` is computable in polynomial time. -/
theorem computableInPolyTime_isValidVES (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => isValidVES P p.1 p.2)
      (encProd P.G₀.encDesc encBits) encBool := by
  let E := encProd P.G₀.encDesc encBits
  have hd : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => p.1) E P.G₀.encDesc := by
    fun_prop
  have hw : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => p.2) E encBits := by fun_prop
  have hdec : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => vesPairDecoder.decode p.2)
      E encWordPair := vesPairDecoder.computableInPolyTime.comp hw
  have hre : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => encWordPair (vesPairDecoder.decode p.2)) E encBits :=
    hdec.of_enc_eq fun _ => rfl
  have hframe : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => decide (encWordPair (vesPairDecoder.decode p.2) = p.2))
      E encBool := (hre.beq hw).of_enc_eq fun p => by simp [beq_eq_decide]; rfl
  have h1 := P.computableInPolyTime_isElem₀_app hd ((ComputableInPolyTime.fst _ _).comp hdec)
  have h2 := P.computableInPolyTime_isElem₀_app hd ((ComputableInPolyTime.snd _ _).comp hdec)
  exact (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' hframe h1) h2).of_enc_eq fun _ => rfl

/-! ### Word-level key generation and adjudicator key check -/

/-- Word-level signer key generation: delegates to `P.G₁.toFamily.schnorrSigKeyGen n d`, outputting
`(P.G₁.encode d (skS • g₁), (skS % q).bits)`. -/
@[expose] noncomputable def vesSignerKeyGenWord (P : PairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) : ProbComp (List Bool × List Bool) :=
  P.G₁.toFamily.schnorrSigKeyGen n d

/-- Word-level signer key generation is uniform strict PPT. -/
theorem isPPTOn_vesSignerKeyGenWord (P : PairingGroupFamily) :
    IsPPTOn (encVESKeyGenInput P) encWordPair (fun x => vesSignerKeyGenWord P x.1 x.2) :=
  P.G₁.toFamily.isPPTOn_schnorrSigKeyGen

/-- Word-level signer key generation is within `1 / 2 ^ n` of the ideal uniform key law. -/
theorem closeTo_vesSignerKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    CloseTo (P.G₁.toFamily.schnorrIdealKeyGen d)
      (ProbComp.eval (vesSignerKeyGenWord P n d)) (1 / 2 ^ n : ℝ≥0) :=
  P.G₁.toFamily.closeTo_schnorrSigKeyGen n d

/-- Ideal word-level adjudicator key distribution for uniform `skA : ZMod (P.G₀.order d)`. -/
@[expose] noncomputable def vesAdjIdealKeyGen (P : PairingGroupFamily) (d : P.G₀.Desc) :
    PMF ((List Bool × List Bool) × List Bool) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun skA =>
    ((P.G₀.encode d (skA • P.G₀.generator d), P.G₁.encode d (skA • P.G₁.generator d)),
      P.G₀.encScalar d skA)

/-- Word-level adjudicator key generation: samples `skA ← P.G₀.sampleExp n d` and outputs the
matched public-key pair `(skA • g₀, skA • g₁)` together with `(skA % q).bits`. -/
@[expose] noncomputable def vesAdjKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp ((List Bool × List Bool) × List Bool) := do
  let skA ← P.G₀.sampleExp n d
  return ((P.G₀.smul (d, skA, P.G₀.encode d (P.G₀.generator d)),
    P.G₁.smul (d, skA, P.G₁.encode d (P.G₁.generator d))), (skA % P.G₀.order d).bits)

/-- Output distribution of `vesAdjKeyGenWord`. -/
theorem eval_vesAdjKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp.eval (vesAdjKeyGenWord P n d) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).map
        fun skA => ((P.G₀.encode d (skA • P.G₀.generator d),
          P.G₁.encode d (skA • P.G₁.generator d)), P.G₀.encScalar d skA) := by
  rw [vesAdjKeyGenWord, ProbComp.eval_bind, PMF.map_comp]
  simp only [ProbComp.eval_pure, P.G₀.smul_encode, P.G₁.smul_encode,
    PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply]
  rw [← PMF.bind_pure_comp]
  congr 1 with s : 1
  simp only [Function.comp_apply, ZMod.val_natCast]

/-- Word-level adjudicator key generation is within `1 / 2 ^ n` of `vesAdjIdealKeyGen`. -/
theorem closeTo_vesAdjKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    CloseTo (vesAdjIdealKeyGen P d) (ProbComp.eval (vesAdjKeyGenWord P n d)) (1 / 2 ^ n : ℝ≥0) := by
  rw [vesAdjIdealKeyGen, eval_vesAdjKeyGenWord]
  exact (P.G₀.closeTo_uniform_sampleExp n d).map _

/-- Word-level adjudicator key generation is uniform strict PPT. -/
theorem isPPTOn_vesAdjKeyGenWord (P : PairingGroupFamily) :
    IsPPTOn (encVESKeyGenInput P) encVESAdjKeyPair (fun x => vesAdjKeyGenWord P x.1 x.2) := by
  let E := encProd (encVESKeyGenInput P) encNat
  have hd : ComputableInPolyTime (fun p : (ℕ × P.G₀.Desc) × ℕ => p.1.2) E P.G₀.encDesc := by
    fun_prop
  have hs : ComputableInPolyTime (fun p : (ℕ × P.G₀.Desc) × ℕ => p.2) E encNat := by fun_prop
  let outFn (x : ℕ × P.G₀.Desc) (skA : ℕ) : (List Bool × List Bool) × List Bool :=
    ((P.G₀.smul (x.2, skA, P.G₀.encode x.2 (P.G₀.generator x.2)),
      P.G₁.smul (x.2, skA, P.G₁.encode x.2 (P.G₁.generator x.2))),
      (skA % P.G₀.order x.2).bits)
  have hpk0 := P.G₀.computableInPolyTime_smul.comp
    (hd.prod (hs.prod (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd)))
  have hpk1 := P.G₁.computableInPolyTime_smul.comp
    (hd.prod (hs.prod (P.G₁.computableInPolyTime_encode_generator hd)))
  have hsk : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc) × ℕ => (p.2 % P.G₀.order p.1.2).bits) E encBits :=
    (hs.binary_mod' (P.G₀.computableInPolyTime_order.comp hd)).of_enc_eq fun _ => rfl
  have hout : ComputableInPolyTime (fun p : (ℕ × P.G₀.Desc) × ℕ => outFn p.1 p.2)
      E encVESAdjKeyPair := (hpk0.prod hpk1).prod hsk
  have hsample := P.G₀.isPPTOn_sampleExp
    (ComputableInPolyTime.fst encUnary P.G₀.encDesc)
    (ComputableInPolyTime.snd encUnary P.G₀.encDesc)
  exact (hsample.map_with (f := outFn) hout).congr fun x => by
    simp only [vesAdjKeyGenWord, outFn, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
    exact (PMF.bind_pure_comp _ _).symm

/-- Word-level adjudicator public-key consistency check: verifies `P.isElem₀ (d, pkA₁)` and
`pair pkA₁ g₁ = pair g₀ pkA₂`. -/
@[expose] def vesAdjKeyCheckWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkA₁Word pkA₂Word : List Bool) : Bool :=
  P.isElem₀ (d, pkA₁Word) &&
    decide (P.pairEncoded (d, pkA₁Word, P.G₁.encode d (P.G₁.generator d)) =
      P.pairEncoded (d, P.G₀.encode d (P.G₀.generator d), pkA₂Word))

/-- `vesAdjKeyCheckWord` is computable in polynomial time. -/
theorem computableInPolyTime_vesAdjKeyCheckWord (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool =>
        vesAdjKeyCheckWord P x.1 x.2.1 x.2.2)
      (encVESAdjKeyCheckInput P.toPairingGroupFamily) encBool := by
  let E := encVESAdjKeyCheckInput P.toPairingGroupFamily
  have hd : ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool => x.1) E
      P.G₀.encDesc := by fun_prop
  have hpk1 : ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool => x.2.1) E
      encBits := by fun_prop
  have hpk2 : ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool => x.2.2) E
      encBits := by fun_prop
  have hlhs := P.computableInPolyTime_pairEncoded.comp
    (hd.prod (hpk1.prod (P.G₁.computableInPolyTime_encode_generator hd)))
  have hrhs := P.computableInPolyTime_pairEncoded.comp
    (hd.prod ((PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd).prod hpk2))
  have heq : ComputableInPolyTime
      (fun x : P.G₀.Desc × List Bool × List Bool =>
        decide (P.pairEncoded (x.1, x.2.1, P.G₁.encode x.1 (P.G₁.generator x.1)) =
          P.pairEncoded (x.1, P.G₀.encode x.1 (P.G₀.generator x.1), x.2.2)))
      E encBool := (hlhs.beq hrhs).of_enc_eq fun _ => by simp [beq_eq_decide]
  exact (ComputableInPolyTime.bool_and' (P.computableInPolyTime_isElem₀_app hd hpk1) heq).of_enc_eq
    fun _ => rfl

/-- On canonical `pkA₂ = P.G₁.encode d u₂`, `vesAdjKeyCheckWord` holds iff `pkA₁Word` is a
canonical encoding of `u₁ ∈ G₀` satisfying `Params.AdjudicatorKeyValid u₁ u₂`. -/
theorem vesAdjKeyCheckWord_iff (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkA₁Word : List Bool) (u₂ : P.G₁.Carrier d) :
    vesAdjKeyCheckWord P d pkA₁Word (P.G₁.encode d u₂) = true ↔
      ∃ u₁ : P.G₀.Carrier d, pkA₁Word = P.G₀.encode d u₁ ∧
        (toParams P.toPairingGroupFamily d).AdjudicatorKeyValid u₁ u₂ := by
  simp only [vesAdjKeyCheckWord, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨helem, hpair⟩
    obtain ⟨u₁, _, hu₁⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem helem
    change P.G₀.Carrier d at u₁
    change P.G₀.encode d u₁ = pkA₁Word at hu₁
    rw [← hu₁, P.pairEncoded_encode, P.pairEncoded_encode, (P.GT.encode_injective d).eq_iff]
      at hpair
    exact ⟨u₁, hu₁.symm, hpair⟩
  · rintro ⟨u₁, rfl, hvalid⟩
    refine ⟨DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d u₁, ?_⟩
    rw [P.pairEncoded_encode, P.pairEncoded_encode]
    exact congrArg (P.GT.encode d) hvalid

/-- Every adjudicator key generated by `vesAdjKeyGenWord` passes `vesAdjKeyCheckWord`. -/
theorem vesAdjKeyCheckWord_vesAdjKeyGenWord (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) {pkA₁ pkA₂ skA : List Bool}
    (hk : ((pkA₁, pkA₂), skA) ∈
      (ProbComp.eval (vesAdjKeyGenWord P.toPairingGroupFamily n d)).support) :
    vesAdjKeyCheckWord P d pkA₁ pkA₂ = true := by
  rw [eval_vesAdjKeyGenWord, PMF.mem_support_map_iff] at hk
  obtain ⟨sk, -, hEq⟩ := hk
  cases hEq
  exact (vesAdjKeyCheckWord_iff P d _ _).mpr
    ⟨sk • P.G₀.generator d, rfl, (toParams P.toPairingGroupFamily d).adjudicatorKeyValid_of_sk sk⟩

/-! ### Word-level VES creation, verification, re-randomization, and adjudication -/

/-- Word-level VES creation on an encoded hash digest `hWord`: samples `r ← P.G₀.sampleExp n d`
and returns `encWordPair (skS • h + r • pkA₁, r • g₀)`. -/
@[expose] noncomputable def vesCreateWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (skSWord pkA₁Word hWord : List Bool) : ProbComp (List Bool) := do
  let r ← P.G₀.sampleExp n d
  let ω := P.G₀.add (d, P.G₀.smul (d, ofBits skSWord, hWord), P.G₀.smul (d, r, pkA₁Word))
  let μ := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
  return encWordPair (ω, μ)

/-- Word-level VES creation is uniform strict PPT. -/
theorem isPPTOn_vesCreateWord (P : PairingGroupFamily) :
    IsPPTOn (encVESCreateInput P) encBits
      (fun x => vesCreateWord P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let E := encProd (encVESCreateInput P) encNat
  have hd : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List Bool × List Bool × List Bool) × ℕ => p.1.2.1) E
      P.G₀.encDesc := by fun_prop
  have hsk : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List Bool × List Bool × List Bool) × ℕ => ofBits p.1.2.2.1) E
      encNat := by
    dsimp only [E, encVESCreateInput, encWordPair]
    fun_prop
  have hpkA : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List Bool × List Bool × List Bool) × ℕ => p.1.2.2.2.1) E
      encBits := by fun_prop
  have hh : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List Bool × List Bool × List Bool) × ℕ => p.1.2.2.2.2) E
      encBits := by fun_prop
  have hr : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List Bool × List Bool × List Bool) × ℕ => p.2) E encNat := by
    fun_prop
  let outFn (x : ℕ × P.G₀.Desc × List Bool × List Bool × List Bool) (r : ℕ) : List Bool :=
    encWordPair
      (P.G₀.add (x.2.1, P.G₀.smul (x.2.1, ofBits x.2.2.1, x.2.2.2.2),
        P.G₀.smul (x.2.1, r, x.2.2.2.1)),
       P.G₀.smul (x.2.1, r, P.G₀.encode x.2.1 (P.G₀.generator x.2.1)))
  have hω := P.G₀.computableInPolyTime_add.comp (hd.prod
    ((P.G₀.computableInPolyTime_smul.comp (hd.prod (hsk.prod hh))).prod
      (P.G₀.computableInPolyTime_smul.comp (hd.prod (hr.prod hpkA)))))
  have hμ := P.G₀.computableInPolyTime_smul.comp
    (hd.prod (hr.prod (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd)))
  have hout : ComputableInPolyTime (fun p => outFn p.1 p.2) E encBits :=
    (hω.prod hμ).of_enc_eq fun _ => rfl
  have hsample := P.G₀.isPPTOn_sampleExp
    (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × P.G₀.Desc × List Bool × List Bool × List Bool => x.1)
      (encVESCreateInput P) encUnary)
    (by fun_prop : ComputableInPolyTime
      (fun x : ℕ × P.G₀.Desc × List Bool × List Bool × List Bool => x.2.1)
      (encVESCreateInput P) P.G₀.encDesc)
  exact (hsample.map_with (f := outFn) hout).congr fun x => by
    simp only [vesCreateWord, outFn, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
    exact (PMF.bind_pure_comp _ _).symm

/-- Random-oracle word-level VES creation: queries `msg` (reading at most `limit` reply bits) and
invokes `vesCreateWord`. -/
@[expose] noncomputable def vesWordCreate (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (limit : ℕ) (skSWord pkA₁Word msg : List Bool) : WordOracleComp Unit (List Bool) := do
  let hBits ← List.take limit <$> ProbOracleComp.query ((), msg)
  ProbOracleComp.sample (vesCreateWord P n d skSWord pkA₁Word hBits)

/-- `vesWordCreate` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_vesWordCreate (P : PairingGroupFamily) :
    IsOraclePPTOn (encVESWordCreateInput P) encBits
      (fun x => vesWordCreate P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  let E := encVESWordCreateInput P
  have hq : IsOraclePPTOn E encBits
      (fun x => List.take x.2.2.1 <$> ProbOracleComp.query ((), x.2.2.2.2.2)) :=
    IsOraclePPTOn.query_take () (by fun_prop) (by fun_prop)
  have hprep : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool) × List Bool =>
        (p.1.1, p.1.2.1, p.1.2.2.2.1, p.1.2.2.2.2.1, p.2))
      (encProd E encBits) (encVESCreateInput P) := by
    dsimp only [E, encVESWordCreateInput, encVESCreateInput, encWordPair]
    fun_prop
  have hcont : IsOraclePPTOn (encProd E encBits) encBits
      (fun p : (ℕ × P.G₀.Desc × ℕ × List Bool × List Bool × List Bool) × List Bool =>
        ProbOracleComp.sample (vesCreateWord P p.1.1 p.1.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.2)) :=
    ((isPPTOn_vesCreateWord P).preprocess hprep).isOraclePPTOn (Operation := Unit)
  exact hq.bind_with hcont

/-- Word-level VES verification on an encoded digest `hWord`: checks canonical framing and `G₀`
membership via `isValidVES`, and checks `pair ω g₁ = pair h pkS + pair μ pkA₂` in `GT`. -/
@[expose] def vesVerifyWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkSWord pkA₂Word hWord vesWord : List Bool) : Bool :=
  let p := vesPairDecoder.decode vesWord
  isValidVES P d vesWord &&
    decide (P.pairEncoded (d, p.1, P.G₁.encode d (P.G₁.generator d)) =
      P.GT.add (d, P.pairEncoded (d, hWord, pkSWord), P.pairEncoded (d, p.2, pkA₂Word)))

/-- `vesVerifyWord` is computable in polynomial time. -/
theorem computableInPolyTime_vesVerifyWord (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun x : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        vesVerifyWord P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (encVESVerifyInput P.toPairingGroupFamily) encBool := by
  let E := encVESVerifyInput P.toPairingGroupFamily
  have hd : ComputableInPolyTime (fun x : _ => x.1) E P.G₀.encDesc := by fun_prop
  have hpkS : ComputableInPolyTime (fun x : _ => x.2.1) E encBits := by fun_prop
  have hpkA : ComputableInPolyTime (fun x : _ => x.2.2.1) E encBits := by fun_prop
  have hh : ComputableInPolyTime (fun x : _ => x.2.2.2.1) E encBits := by fun_prop
  have hv : ComputableInPolyTime (fun x : _ => x.2.2.2.2) E encBits := by fun_prop
  have hvalid := (computableInPolyTime_isValidVES P).comp (hd.prod hv)
  have hdec := vesPairDecoder.computableInPolyTime.comp hv
  have hω := (ComputableInPolyTime.fst encBits encBits).comp hdec
  have hμ := (ComputableInPolyTime.snd encBits encBits).comp hdec
  have hlhs := P.computableInPolyTime_pairEncoded.comp
    (hd.prod (hω.prod (P.G₁.computableInPolyTime_encode_generator hd)))
  have hrhs := P.GT.computableInPolyTime_add.comp (hd.prod
    ((P.computableInPolyTime_pairEncoded.comp (hd.prod (hh.prod hpkS))).prod
      (P.computableInPolyTime_pairEncoded.comp (hd.prod (hμ.prod hpkA)))))
  have heq : ComputableInPolyTime
      (fun x : P.G₀.Desc × List Bool × List Bool × List Bool × List Bool =>
        let p := vesPairDecoder.decode x.2.2.2.2
        decide (P.pairEncoded (x.1, p.1, P.G₁.encode x.1 (P.G₁.generator x.1)) =
          P.GT.add (x.1, P.pairEncoded (x.1, x.2.2.2.1, x.2.1),
            P.pairEncoded (x.1, p.2, x.2.2.1))))
      E encBool := (hlhs.beq hrhs).of_enc_eq fun _ => by simp [beq_eq_decide]
  exact (ComputableInPolyTime.bool_and' hvalid heq).of_enc_eq fun _ => rfl

/-- Random-oracle word-level VES verification: queries `msg` (reading at most `limit` reply bits)
and runs `vesVerifyWord`. -/
@[expose] def vesWordVerify (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (limit : ℕ)
    (pkSWord pkA₂Word msg vesWord : List Bool) : WordOracleComp Unit Bool :=
  (fun hBits => vesVerifyWord P d pkSWord pkA₂Word hBits vesWord) <$>
    (List.take limit <$> ProbOracleComp.query ((), msg))

/-- `vesWordVerify` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_vesWordVerify (P : DecodablePairingGroupFamily) :
    IsOraclePPTOn (encVESWordVerifyInput P.toPairingGroupFamily) encBool
      (fun x => vesWordVerify P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  let E := encVESWordVerifyInput P.toPairingGroupFamily
  let f (x : P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool)
      (hBits : List Bool) : Bool :=
    vesVerifyWord P x.1 x.2.2.1 x.2.2.2.1 hBits x.2.2.2.2.2
  have hq : IsOraclePPTOn E encBits
      (fun x => List.take x.2.1 <$> ProbOracleComp.query ((), x.2.2.2.2.1)) :=
    IsOraclePPTOn.query_take () (by dsimp only [E, encVESWordVerifyInput, encWordPair]; fun_prop)
      (by dsimp only [E, encVESWordVerifyInput, encWordPair]; fun_prop)
  have hprep : ComputableInPolyTime
      (fun p : (P.G₀.Desc × ℕ × List Bool × List Bool × List Bool × List Bool) × List Bool =>
        (p.1.1, p.1.2.2.1, p.1.2.2.2.1, p.2, p.1.2.2.2.2.2))
      (encProd E encBits) (encVESVerifyInput P.toPairingGroupFamily) := by
    dsimp only [E, encVESWordVerifyInput, encVESVerifyInput, encWordPair]
    fun_prop
  have hpost : ComputableInPolyTime (fun p => f p.1 p.2) (encProd E encBits) encBool :=
    (computableInPolyTime_vesVerifyWord P).comp hprep
  exact hq.map_with (f := f) hpost

/-- Word-level public re-randomization of an encoded VES pair using fresh blinding scalar
`r' ← P.G₀.sampleExp n d`. -/
@[expose] noncomputable def vesReRandWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pkA₁Word vesWord : List Bool) : ProbComp (List Bool) := do
  let r' ← P.G₀.sampleExp n d
  let p := vesPairDecoder.decode vesWord
  let ω' := P.G₀.add (d, p.1, P.G₀.smul (d, r', pkA₁Word))
  let μ' := P.G₀.add (d, p.2, P.G₀.smul (d, r', P.G₀.encode d (P.G₀.generator d)))
  return encWordPair (ω', μ')

/-- `vesReRandWord` is uniform strict PPT. -/
theorem isPPTOn_vesReRandWord (P : PairingGroupFamily) :
    IsPPTOn (encVESReRandInput P) encBits
      (fun x => vesReRandWord P x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let E := encProd (encVESReRandInput P) encNat
  have hd : ComputableInPolyTime (fun p : (ℕ × P.G₀.Desc × List Bool × List Bool) × ℕ => p.1.2.1)
      E P.G₀.encDesc := by fun_prop
  have hpkA : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List Bool × List Bool) × ℕ => p.1.2.2.1) E encBits := by fun_prop
  have hv : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List Bool × List Bool) × ℕ => p.1.2.2.2) E encBits := by fun_prop
  have hr : ComputableInPolyTime
      (fun p : (ℕ × P.G₀.Desc × List Bool × List Bool) × ℕ => p.2) E encNat := by fun_prop
  have hdec := vesPairDecoder.computableInPolyTime.comp hv
  have hω0 := (ComputableInPolyTime.fst encBits encBits).comp hdec
  have hμ0 := (ComputableInPolyTime.snd encBits encBits).comp hdec
  let outFn (x : ℕ × P.G₀.Desc × List Bool × List Bool) (r' : ℕ) : List Bool :=
    let p := vesPairDecoder.decode x.2.2.2
    encWordPair
      (P.G₀.add (x.2.1, p.1, P.G₀.smul (x.2.1, r', x.2.2.1)),
       P.G₀.add (x.2.1, p.2, P.G₀.smul (x.2.1, r', P.G₀.encode x.2.1 (P.G₀.generator x.2.1))))
  have hω' := P.G₀.computableInPolyTime_add.comp
    (hd.prod (hω0.prod (P.G₀.computableInPolyTime_smul.comp (hd.prod (hr.prod hpkA)))))
  have hμ' := P.G₀.computableInPolyTime_add.comp (hd.prod (hμ0.prod
    (P.G₀.computableInPolyTime_smul.comp
      (hd.prod (hr.prod (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd))))))
  have hout : ComputableInPolyTime (fun p => outFn p.1 p.2) E encBits :=
    (hω'.prod hμ').of_enc_eq fun _ => rfl
  have hsample := P.G₀.isPPTOn_sampleExp
    (by fun_prop : ComputableInPolyTime (fun x : ℕ × P.G₀.Desc × List Bool × List Bool => x.1)
      (encVESReRandInput P) encUnary)
    (by fun_prop : ComputableInPolyTime (fun x : ℕ × P.G₀.Desc × List Bool × List Bool => x.2.1)
      (encVESReRandInput P) P.G₀.encDesc)
  exact (hsample.map_with (f := outFn) hout).congr fun x => by
    simp only [vesReRandWord, outFn, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
    exact (PMF.bind_pure_comp _ _).symm

/-- Word-level adjudication: given adjudicator secret key word `skAWord` and VES word `vesWord`,
extracts `ω - skA • μ = ω + (q - skA % q) • μ` as a `G₀` element word. -/
@[expose] def vesAdjudicateWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (skAWord vesWord : List Bool) : List Bool :=
  let p := vesPairDecoder.decode vesWord
  let q := P.G₀.order d
  P.G₀.add (d, p.1, P.G₀.smul (d, q - ofBits skAWord % q, p.2))

/-- `vesAdjudicateWord` is computable in polynomial time. -/
theorem computableInPolyTime_vesAdjudicateWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool =>
        vesAdjudicateWord P x.1 x.2.1 x.2.2)
      (encVESAdjudicateInput P) encBits := by
  let E := encVESAdjudicateInput P
  have hd : ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool => x.1) E
      P.G₀.encDesc := by fun_prop
  have hsk : ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool => ofBits x.2.1) E
      encNat := by
    dsimp only [E, encVESAdjudicateInput, encWordPair]
    fun_prop
  have hdec := vesPairDecoder.computableInPolyTime.comp
    (by fun_prop : ComputableInPolyTime (fun x : P.G₀.Desc × List Bool × List Bool => x.2.2) E
      encBits)
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hneg := hq.binary_sub' (hsk.binary_mod' hq)
  exact (P.G₀.computableInPolyTime_add.comp (hd.prod
    (((ComputableInPolyTime.fst encBits encBits).comp hdec).prod
      (P.G₀.computableInPolyTime_smul.comp
        (hd.prod (hneg.prod ((ComputableInPolyTime.snd encBits encBits).comp hdec))))))).of_enc_eq
    fun _ => rfl

/-- On canonical inputs, `vesAdjudicateWord` equals the encoded algebraic adjudication
`adjudicate skA v`. -/
theorem vesAdjudicateWord_encodeVES (P : PairingGroupFamily) (d : P.G₀.Desc)
    (skA : ZMod (P.G₀.order d)) (v : VES (P.G₀.Carrier d)) :
    vesAdjudicateWord P d (P.G₀.encScalar d skA) (encodeVES P d v) =
      P.G₀.encode d (adjudicate skA v) := by
  have hsk : (ofBits (P.G₀.encScalar d skA) : ZMod (P.G₀.order d)) = skA := by
    simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
      ofBits_bits, ZMod.natCast_zmod_val]
  simp only [vesAdjudicateWord, encodeVES, vesPairDecoder, Decoder.decode_enc, P.G₀.smul_encode,
    ZMod.natCast_sub_mod_eq_neg, hsk, neg_smul, P.G₀.add_encode, ← sub_eq_add_neg, adjudicate]

/-! ### Verification equivalence, completeness, soundness, uniqueness, and hiding -/

/-- Word-level VES verification holds on canonical `(pkS, pkA₂, h)` iff `vesWord` is the canonical
encoding of a typed VES satisfying `Params.verifyVES`. -/
theorem vesVerifyWord_iff_verifyVES (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pkS pkA₂ : P.G₁.Carrier d) (h : P.G₀.Carrier d) (vesWord : List Bool) :
    vesVerifyWord P d (P.G₁.encode d pkS) (P.G₁.encode d pkA₂) (P.G₀.encode d h) vesWord = true ↔
      ∃ v : VES (P.G₀.Carrier d), vesWord = encodeVES P.toPairingGroupFamily d v ∧
        (toParams P.toPairingGroupFamily d).verifyVES pkS pkA₂ h v := by
  simp only [vesVerifyWord, Bool.and_eq_true, decide_eq_true_eq, isValidVES_eq_isSome_decodeVES]
  constructor
  · rintro ⟨hsome, hpair⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    have hves := encodeVES_eq_of_decodeVES_eq_some P hv
    refine ⟨v, hves, ?_⟩
    rw [hves, encodeVES, vesPairDecoder, Decoder.decode_enc, P.pairEncoded_encode,
      P.pairEncoded_encode, P.pairEncoded_encode, P.GT.add_encode,
      (P.GT.encode_injective d).eq_iff] at hpair
    exact hpair
  · rintro ⟨v, rfl, hver⟩
    refine ⟨by simp [decodeVES_encodeVES], ?_⟩
    rw [encodeVES, vesPairDecoder, Decoder.decode_enc, P.pairEncoded_encode,
      P.pairEncoded_encode, P.pairEncoded_encode, P.GT.add_encode]
    exact congrArg (P.GT.encode d) hver

/-- Output law of `vesCreateWord` on canonical inputs. -/
theorem eval_vesCreateWord_eq (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (skS : ZMod (P.G₀.order d)) (pkA₁ h : P.G₀.Carrier d) :
    ProbComp.eval (vesCreateWord P n d (P.G₁.toFamily.encScalar d skS)
        (P.G₀.encode d pkA₁) (P.G₀.encode d h)) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).map
        fun r => encodeVES P d ((toParams P d).createVES skS pkA₁ h r) := by
  have hsk : (ofBits (P.G₁.toFamily.encScalar d skS) : ZMod (P.G₀.order d)) = skS := by
    simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
      ofBits_bits, ZMod.natCast_zmod_val]
  rw [vesCreateWord, ProbComp.eval_bind, PMF.map_comp, ← PMF.bind_pure_comp]
  congr 1 with r : 1
  simp only [ProbComp.eval_pure, Function.comp_apply, P.G₀.smul_encode, P.G₀.add_encode, hsk,
    encodeVES, Params.createVES, toParams]

/-- Word-level completeness: every VES in the support of `vesCreateWord` passes `vesVerifyWord`
whenever the adjudicator public-key pair is consistent. -/
theorem vesVerifyWord_vesCreateWord (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (skS : ZMod (P.G₀.order d)) {pkA₁ h : P.G₀.Carrier d} {pkA₂ : P.G₁.Carrier d}
    (hkey : (toParams P.toPairingGroupFamily d).AdjudicatorKeyValid pkA₁ pkA₂)
    {vesWord : List Bool}
    (hmem : vesWord ∈ (ProbComp.eval (vesCreateWord P.toPairingGroupFamily n d
      (P.G₁.toFamily.encScalar d skS) (P.G₀.encode d pkA₁) (P.G₀.encode d h))).support) :
    vesVerifyWord P d (P.G₁.encode d (skS • P.G₁.generator d)) (P.G₁.encode d pkA₂)
      (P.G₀.encode d h) vesWord = true := by
  rw [eval_vesCreateWord_eq, PMF.mem_support_map_iff] at hmem
  obtain ⟨r, -, rfl⟩ := hmem
  exact (vesVerifyWord_iff_verifyVES P d _ _ _ _).mpr
    ⟨_, rfl, (toParams P.toPairingGroupFamily d).verifyVES_createVES hkey⟩

/-- Output law of `vesReRandWord` on a canonical VES pair. -/
theorem eval_vesReRandWord_encodeVES (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (pkA₁ : P.G₀.Carrier d) (v : VES (P.G₀.Carrier d)) :
    ProbComp.eval (vesReRandWord P n d (P.G₀.encode d pkA₁) (encodeVES P d v)) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))).map
        fun r' => encodeVES P d ((toParams P d).reRand pkA₁ r' v) := by
  rw [vesReRandWord, ProbComp.eval_bind, PMF.map_comp, ← PMF.bind_pure_comp]
  congr 1 with r' : 1
  simp only [ProbComp.eval_pure, Function.comp_apply, encodeVES, vesPairDecoder, Decoder.decode_enc,
    P.G₀.smul_encode, P.G₀.add_encode, Params.reRand, toParams]

/-- Word-level public re-randomization preserves `vesVerifyWord`. -/
theorem vesVerifyWord_vesReRandWord (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pkS pkA₂ : P.G₁.Carrier d} {pkA₁ h : P.G₀.Carrier d} {vesWord vesWord' : List Bool}
    (hkey : (toParams P.toPairingGroupFamily d).AdjudicatorKeyValid pkA₁ pkA₂)
    (hver : vesVerifyWord P d (P.G₁.encode d pkS) (P.G₁.encode d pkA₂) (P.G₀.encode d h)
      vesWord = true)
    (hmem : vesWord' ∈ (ProbComp.eval (vesReRandWord P.toPairingGroupFamily n d
      (P.G₀.encode d pkA₁) vesWord)).support) :
    vesVerifyWord P d (P.G₁.encode d pkS) (P.G₁.encode d pkA₂) (P.G₀.encode d h)
      vesWord' = true := by
  obtain ⟨v, rfl, hv⟩ := (vesVerifyWord_iff_verifyVES P d pkS pkA₂ h vesWord).mp hver
  rw [eval_vesReRandWord_encodeVES, PMF.mem_support_map_iff] at hmem
  obtain ⟨r', -, rfl⟩ := hmem
  exact (vesVerifyWord_iff_verifyVES P d pkS pkA₂ h _).mpr
    ⟨_, rfl, (toParams P.toPairingGroupFamily d).verifyVES_reRand hkey hv⟩

/-- Word-level public re-randomization leaves adjudication invariant. -/
theorem vesAdjudicateWord_vesReRandWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (skA : ZMod (P.G₀.order d)) (v : VES (P.G₀.Carrier d)) {vesWord' : List Bool}
    (hmem : vesWord' ∈ (ProbComp.eval (vesReRandWord P n d
      (P.G₀.encode d (skA • P.G₀.generator d)) (encodeVES P d v))).support) :
    vesAdjudicateWord P d (P.G₀.encScalar d skA) vesWord' =
      vesAdjudicateWord P d (P.G₀.encScalar d skA) (encodeVES P d v) := by
  rw [eval_vesReRandWord_encodeVES, PMF.mem_support_map_iff] at hmem
  obtain ⟨r', -, rfl⟩ := hmem
  rw [vesAdjudicateWord_encodeVES, vesAdjudicateWord_encodeVES]
  exact congrArg (P.G₀.encode d) (adjudicate_reRand (toParams P d) skA r' v)

/-- Universal word-level adjudication soundness: adjudicating any valid word VES (even
adversarially crafted) yields a canonically encoded word BLS signature passing the native BLS
verification check. -/
theorem blsVerify_vesAdjudicateWord_of_vesVerifyWord (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) {pkS : P.G₁.Carrier d} {skA : ZMod (P.G₀.order d)} {h : P.G₀.Carrier d}
    {vesWord : List Bool}
    (hver : vesVerifyWord P d (P.G₁.encode d pkS) (P.G₁.encode d (skA • P.G₁.generator d))
      (P.G₀.encode d h) vesWord = true) :
    let sigWord := vesAdjudicateWord P.toPairingGroupFamily d (P.G₀.encScalar d skA) vesWord
    P.isElem₀ (d, sigWord) = true ∧
      P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d pkS) =
        P.pairEncoded (d, sigWord, P.G₁.encode d (P.G₁.generator d)) := by
  obtain ⟨v, rfl, hv⟩ := (vesVerifyWord_iff_verifyVES P d pkS _ h vesWord).mp hver
  dsimp only
  rw [vesAdjudicateWord_encodeVES]
  refine ⟨DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d _, ?_⟩
  rw [P.pairEncoded_encode, P.pairEncoded_encode]
  exact congrArg (P.GT.encode d)
    ((toParams P.toPairingGroupFamily d).verifyBLS_adjudicate_of_verifyVES hv).symm

/-- Word-level adjudication uniqueness: adjudicating any valid word VES under `(skS • g₁, skA • g₁)`
recovers the exact encoded BLS signature `P.G₀.encode d (skS • h)`. -/
theorem vesAdjudicateWord_eq_blsSign_of_vesVerifyWord (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) {skS skA : ZMod (P.G₀.order d)} {h : P.G₀.Carrier d} {vesWord : List Bool}
    (hver : vesVerifyWord P d (P.G₁.encode d (skS • P.G₁.generator d))
      (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encode d h) vesWord = true) :
    vesAdjudicateWord P.toPairingGroupFamily d (P.G₀.encScalar d skA) vesWord =
      P.G₀.encode d (skS • h) := by
  obtain ⟨v, rfl, hv⟩ := (vesVerifyWord_iff_verifyVES P d _ _ h vesWord).mp hver
  rw [vesAdjudicateWord_encodeVES,
    (toParams P.toPairingGroupFamily d).adjudicate_eq_sign_of_verifyVES
      (leftNondegenerate_toParams P.toPairingGroupFamily d) hv]

/-- Word-level statistical re-randomization hiding: for any valid word VES `vesWord`,
re-randomizing it with `vesReRandWord` is within statistical distance `2 / 2 ^ n` of a fresh
`vesCreateWord` on the same digest `h`. -/
theorem closeTo_vesReRandWord_vesCreateWord (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (skS skA : ZMod (P.G₀.order d)) (h : P.G₀.Carrier d) {vesWord : List Bool}
    (hver : vesVerifyWord P d (P.G₁.encode d (skS • P.G₁.generator d))
      (P.G₁.encode d (skA • P.G₁.generator d)) (P.G₀.encode d h) vesWord = true) :
    CloseTo
      (ProbComp.eval (vesReRandWord P.toPairingGroupFamily n d
        (P.G₀.encode d (skA • P.G₀.generator d)) vesWord))
      (ProbComp.eval (vesCreateWord P.toPairingGroupFamily n d
        (P.G₁.toFamily.encScalar d skS) (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₀.encode d h)))
      ((2 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  obtain ⟨v, rfl, hv⟩ := (vesVerifyWord_iff_verifyVES P d _ _ h vesWord).mp hver
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let _ : Fintype (P.G₀.Carrier d) := P.toPairingGroupFamily.fintypeG₀ d
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    simpa only [ZMod.card] using
      (Fintype.card_of_bijective (P.G₀.smul_generator_bijective d)).symm
  have hideal :
      ((toParams P.toPairingGroupFamily d).reRandDist (skA • P.G₀.generator d) v).map
          (encodeVES P.toPairingGroupFamily d) =
        ((toParams P.toPairingGroupFamily d).createVESDist skS
          (skA • P.G₀.generator d) h).map (encodeVES P.toPairingGroupFamily d) :=
    congrArg (PMF.map (encodeVES P.toPairingGroupFamily d))
      ((toParams P.toPairingGroupFamily d).reRandDist_eq_createVESDist hcard
        (P.G₀.generator_ne_zero d) (leftNondegenerate_toParams P.toPairingGroupFamily d)
        skS skA h hv)
  have h1 : CloseTo
      (ProbComp.eval (vesReRandWord P.toPairingGroupFamily n d
        (P.G₀.encode d (skA • P.G₀.generator d)) (encodeVES P.toPairingGroupFamily d v)))
      (((toParams P.toPairingGroupFamily d).reRandDist (skA • P.G₀.generator d) v).map
        (encodeVES P.toPairingGroupFamily d))
      ((1 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    rw [eval_vesReRandWord_encodeVES, Params.reRandDist]
    simpa only [PMF.map_comp, Function.comp_def] using (P.G₀.closeTo_uniform_sampleExp n d).symm.map
      (fun r' => encodeVES P.toPairingGroupFamily d
        ((toParams P.toPairingGroupFamily d).reRand (skA • P.G₀.generator d) r' v))
  have h2 : CloseTo
      (((toParams P.toPairingGroupFamily d).createVESDist skS (skA • P.G₀.generator d) h).map
        (encodeVES P.toPairingGroupFamily d))
      (ProbComp.eval (vesCreateWord P.toPairingGroupFamily n d
        (P.G₁.toFamily.encScalar d skS) (P.G₀.encode d (skA • P.G₀.generator d))
        (P.G₀.encode d h)))
      ((1 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    rw [eval_vesCreateWord_eq, Params.createVESDist]
    simpa only [PMF.map_comp, Function.comp_def] using (P.G₀.closeTo_uniform_sampleExp n d).map
      (fun r => encodeVES P.toPairingGroupFamily d
        ((toParams P.toPairingGroupFamily d).createVES skS (skA • P.G₀.generator d) h r))
  refine ((h1.trans (hideal ▸ h2)).mono ?_)
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← add_div, one_add_one_eq_two]

end Cslib.Crypto.VerifiablyEncryptedSig
