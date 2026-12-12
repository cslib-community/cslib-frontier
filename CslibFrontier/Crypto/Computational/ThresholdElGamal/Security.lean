/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Computational.ElGamal.ProbComp
public import CslibFrontier.Crypto.Computational.ThresholdElGamal.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime.Init
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Static-Corruption IND-CPA Security of `(t, n)` Threshold ElGamal under `DDH`

This module formalizes static-corruption chosen-plaintext security (`Encryption.INDCPAOn`,
`Encryption.INDCPA`) for word-level `(t, n)` threshold ElGamal encryption
([BonehShoup2023], Sections 22.1.1 and 22.5.2, Corollary 22.2) over any prime-order group family
`F : PrimeOrderGroupFamily`, assuming only `F.DDH`:

1. **Static-corruption view and strict-PPT scheme algorithms:**
   * `Cslib.Crypto.ThresholdElGamal.AdversaryView`,
     `Cslib.Crypto.ThresholdElGamal.encAdversaryView`: the adversary's Phase-1 input containing
     the full `PublicKey` (`desc`, `params`, joint key `α • g`, all `n` verification keys
     `sk_i • g`) together with the corrupted coalition's `PartyShare`s.
   * `Cslib.Crypto.ThresholdElGamal.thresholdElGamalKeyGenProb`,
     `Cslib.Crypto.ThresholdElGamal.thresholdElGamalEncryptProb`: strict-PPT (`IsPPTOn`)
     key-generation and encryption algorithms plugging directly into `Encryption.gameOn` and
     `Encryption.INDCPAOn`.
2. **Exact share simulation and Lagrange verification-key interpolation:**
   * `Cslib.Crypto.ThresholdElGamal.fillCorruptIndices`,
     `Cslib.Crypto.ThresholdElGamal.simulateViewFromExps`: extends any unauthorized `Nodup`
     corrupt coalition (`corrupt.length ≤ threshold - 1`) in polynomial time to `threshold - 1`
     parties, samples random scalar shares, and computes all `n` honest verification keys
     in the exponent via `F.lagrangeCombine` from `(0, u)` and those `threshold - 1` shares.
   * `Cslib.Crypto.ThresholdElGamal.view_dealKeySharesWord_eq`,
     `Cslib.Crypto.ThresholdElGamal.map_restrict_fill_uniform`: algebraic equality and exact
     uniformity (via `Shamir.uniformOfFintype_map_restrict_share`) proving the real keygen view
     and simulated view are identically distributed.
3. **Reduction to `DDH`, threshold break boundary, and fixed-group non-vacuity:**
   * `Cslib.Crypto.ThresholdElGamal.thresholdElGamalCPAGameOn`,
     `Cslib.Crypto.ThresholdElGamal.thresholdToDDHDistinguisher`: ideal-exponent threshold
     IND-CPA game and its certified uniform strict-PPT `DDH` distinguisher.
   * `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpaOn_thresholdElGamal`,
     `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpa_thresholdElGamalBit`: under `F.DDH`,
     static-corruption threshold ElGamal satisfies `Encryption.INDCPAOn` and `Encryption.INDCPA`.
   * `Cslib.Crypto.ThresholdElGamal.not_thresholdINDCPA_corruptThreshold`: when `threshold` or more
     valid distinct shares are corrupted, a uniform strict-PPT adversary decrypts using
     `partialDecryptWord` and `thresholdDecryptWord` with advantage `1`, refuting
     `Encryption.INDCPA`.
   * `Cslib.Crypto.ThresholdElGamal.not_thresholdINDCPA_const`: unconditional non-vacuity for any
     fixed group `d₀`.

## Main definitions

* `Cslib.Crypto.ThresholdElGamal.AdversaryView`,
  `Cslib.Crypto.ThresholdElGamal.encAdversaryView`
* `Cslib.Crypto.ThresholdElGamal.corruptPartyShares`,
  `Cslib.Crypto.ThresholdElGamal.extractJointKeyWord`,
  `Cslib.Crypto.ThresholdElGamal.decodePartyShares`
* `Cslib.Crypto.ThresholdElGamal.thresholdElGamalKeyGenProb`,
  `Cslib.Crypto.ThresholdElGamal.thresholdElGamalEncryptProb`
* `Cslib.Crypto.ThresholdElGamal.fillCorruptIndices`,
  `Cslib.Crypto.ThresholdElGamal.simulateViewFromExps`
* `Cslib.Crypto.ThresholdElGamal.AdmitsThresholdGroupElementsOn`,
  `Cslib.Crypto.ThresholdElGamal.thresholdElGamalCPAGameOn`,
  `Cslib.Crypto.ThresholdElGamal.thresholdToDDHDistinguisher`
* `Cslib.Crypto.ThresholdElGamal.corruptCoalitionBitAdversary`,
  `Cslib.Crypto.ThresholdElGamal.zeroSecretBitAdversary`

## Main results

* `Cslib.Crypto.ThresholdElGamal.isPPTOn_thresholdElGamalKeyGenProb`,
  `Cslib.Crypto.ThresholdElGamal.isPPTOn_thresholdElGamalEncryptProb`
* `Cslib.Crypto.ThresholdElGamal.view_dealKeySharesWord_eq`,
  `Cslib.Crypto.ThresholdElGamal.map_restrict_fill_uniform`
* `Cslib.Crypto.ThresholdElGamal.isPPT_thresholdToDDHDistinguisher`,
  `Cslib.Crypto.ThresholdElGamal.negligible_thresholdElGamalCPAGameOn_of_ddh`
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpaOn_thresholdElGamal`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpa_thresholdElGamalBit`
* `Cslib.Crypto.ThresholdElGamal.not_thresholdINDCPA_corruptThreshold`,
  `Cslib.Crypto.ThresholdElGamal.not_thresholdINDCPA_const`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 11.5 (p. 445), 22.1.1 (Lemma 22.1 and Corollary 22.2,
  pp. 928–929), and 22.5.2 (pp. 977–978).
* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.ThresholdElGamal

open Cslib.Probability Turing.MultiTapeTM Cslib.Crypto.Encryption
open Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal NNReal

/-! ## Static-corruption adversary view and word-level scheme algorithms -/

/-- Static-corruption adversary view for `(t, n)` threshold ElGamal: the public key
(`desc`, `params`, `jointKey`, `verifyKeys`) and the corrupt coalition's `PartyShare`s. -/
@[ext]
structure AdversaryView (Desc : Type) where
  /-- Public group parameters, `(t, n)` configuration, joint key, and verification keys. -/
  publicKey : PublicKey Desc
  /-- Secret shares held by the statically corrupted coalition. -/
  corruptShares : List PartyShare
  deriving DecidableEq

/-- Bit-string framing for `AdversaryView`. -/
enc_structure encAdversaryView (Desc : Type) (encDesc : Desc ↪ List Bool) :
    AdversaryView Desc where
  publicKey : (encPublicKey Desc encDesc), corruptShares : (encList encPartyShare)

/-- Extract the statically corrupted parties' `PartyShare`s from `shares` at `0`-based indices. -/
@[expose] def corruptPartyShares (shares : List PartyShare) (corrupt : List ℕ) :
    List PartyShare :=
  corrupt.map fun i => shares.getD i ⟨0, 0⟩

/-- `corruptPartyShares` is computable in polynomial time. -/
theorem computableInPolyTime_corruptPartyShares {α : Type} {enc : α ↪ List Bool}
    {shares : α → List PartyShare} {corrupt : α → List ℕ}
    (hs : ComputableInPolyTime shares enc (encList encPartyShare))
    (hc : ComputableInPolyTime corrupt enc (encList encUnary)) :
    ComputableInPolyTime (fun a => corruptPartyShares (shares a) (corrupt a)) enc
      (encList encPartyShare) :=
  ComputableInPolyTime.mapWith
    (ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.fst (encList encPartyShare) encUnary)
      (ComputableInPolyTime.snd (encList encPartyShare) encUnary) ⟨0, 0⟩) hs hc

/-- Extract the joint public-key word from an encoded `AdversaryView`. -/
@[expose] def extractJointKeyWord (viewWord : List Bool) : List Bool :=
  undelimit (dropDelimited (dropDelimited (undelimit viewWord)))

/-- On an encoded `AdversaryView`, `extractJointKeyWord` recovers `view.publicKey.jointKey`. -/
theorem extractJointKeyWord_encAdversaryView {Desc : Type} (encDesc : Desc ↪ List Bool)
    (view : AdversaryView Desc) :
    extractJointKeyWord (encAdversaryView Desc encDesc view) = view.publicKey.jointKey := by
  simp only [extractJointKeyWord, encAdversaryView_apply, encPublicKey_apply, encProd_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append]

/-- `extractJointKeyWord` is computable in polynomial time. -/
theorem computableInPolyTime_extractJointKeyWord :
    ComputableInPolyTime extractJointKeyWord encBits encBits := by
  unfold extractJointKeyWord
  fun_prop

/-- Decode a framed list of `PartyShare`s from its bit-string encoding. -/
@[expose] def decodePartyShares (w : List Bool) : List PartyShare :=
  (frames w).map fun s => ⟨ofBits (undelimit s), ofBits (dropDelimited s)⟩

/-- `decodePartyShares` is an exact left inverse of `encList encPartyShare`. -/
theorem decodePartyShares_encList (shs : List PartyShare) :
    decodePartyShares (encList encPartyShare shs) = shs := by
  rw [decodePartyShares, frames_encList, List.map_map]
  conv_rhs => rw [← List.map_id shs]
  refine List.map_congr_left fun sh _ => ?_
  simp only [Function.comp_def, encPartyShare_apply, encProd_apply,
    undelimit_delimit_append, dropDelimited_delimit_append, ofBits_encNat, PartyShare.ext_iff]
  exact ⟨rfl, rfl⟩

/-- `decodePartyShares` is computable in polynomial time. -/
theorem computableInPolyTime_decodePartyShares :
    ComputableInPolyTime decodePartyShares encBits (encList encPartyShare) := by
  unfold decodePartyShares
  refine (ComputableInPolyTime.map ?_).comp computableInPolyTime_frames
  exact ComputableInPolyTime.of_enc_eq
    ((ComputableInPolyTime.bitsToNat.comp (by fun_prop)).prod
      (ComputableInPolyTime.bitsToNat.comp (by fun_prop))) fun _ => rfl

/-- Word-level strict-PPT static-corruption threshold key generation, returning
`(encAdversaryView view, encKeyBundle bundle)` for `Encryption.gameOn`. -/
@[expose] noncomputable def thresholdElGamalKeyGenProb (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let bundle ← thresholdKeyGenWord F d params n
  let view : AdversaryView F.Desc :=
    ⟨bundle.publicKey, corruptPartyShares bundle.shares (corrupt n)⟩
  pure (encAdversaryView F.Desc F.encDesc view, encKeyBundle F.Desc F.encDesc bundle)

/-- `thresholdElGamalKeyGenProb` is uniform strict PPT when `d`, `params`, and `corrupt` are
computable in polynomial time. -/
theorem isPPTOn_thresholdElGamalKeyGenProb (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary)) :
    IsPPTOn encUnary (encProd encBits encBits)
      (thresholdElGamalKeyGenProb F d params corrupt) := by
  refine (isPPTOn_thresholdKeyGenWord F hd hp).bind_with ?_
  have hn1 : ComputableInPolyTime (fun q : ℕ × KeyBundle F.Desc => q.1)
      (encProd encUnary (encKeyBundle F.Desc F.encDesc)) encUnary :=
    ComputableInPolyTime.fst encUnary (encKeyBundle F.Desc F.encDesc)
  have hbun : ComputableInPolyTime (fun q : ℕ × KeyBundle F.Desc => q.2)
      (encProd encUnary (encKeyBundle F.Desc F.encDesc)) (encKeyBundle F.Desc F.encDesc) :=
    ComputableInPolyTime.snd encUnary (encKeyBundle F.Desc F.encDesc)
  have hpk : ComputableInPolyTime (fun q : ℕ × KeyBundle F.Desc => q.2.publicKey)
      (encProd encUnary (encKeyBundle F.Desc F.encDesc)) (encPublicKey F.Desc F.encDesc) := by
    fun_prop
  have hsh : ComputableInPolyTime (fun q : ℕ × KeyBundle F.Desc => q.2.shares)
      (encProd encUnary (encKeyBundle F.Desc F.encDesc)) (encList encPartyShare) := by
    fun_prop
  have hcs := computableInPolyTime_corruptPartyShares hsh (hc.comp hn1)
  have hview : ComputableInPolyTime
      (fun q : ℕ × KeyBundle F.Desc =>
        (⟨q.2.publicKey, corruptPartyShares q.2.shares (corrupt q.1)⟩ : AdversaryView F.Desc))
      (encProd encUnary (encKeyBundle F.Desc F.encDesc)) (encAdversaryView F.Desc F.encDesc) :=
    ComputableInPolyTime.of_enc_eq (hpk.prod hcs) fun _ => rfl
  exact (hview.encoding_comp.prod hbun.encoding_comp).isPPTOn

/-- Word-level strict-PPT threshold ElGamal encryption taking an encoded `AdversaryView` as the
public-key input of `Encryption.gameOn`. -/
@[expose] noncomputable def thresholdElGamalEncryptProb (F : PrimeOrderGroupFamily) {Msg : Type}
    (encodeMsg : F.Desc → Msg → List Bool) (d : ℕ → F.Desc) (n : ℕ) (viewWord : List Bool)
    (m : Msg) : ProbComp (List Bool) := do
  let b ← F.sampleExp n (d n)
  let p := F.encodeElGamalEncrypt (d n, extractJointKeyWord viewWord, encodeMsg (d n) m, b)
  pure (encCiphertext ⟨p.1, p.2⟩)

/-- `thresholdElGamalEncryptProb` is uniform strict PPT whenever `encodeMsg` and `d` are
computable in polynomial time. -/
theorem isPPTOn_thresholdElGamalEncryptProb (F : PrimeOrderGroupFamily) {Msg : Type}
    {encMsg : Msg ↪ List Bool} {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, viewWord, m⟩ => thresholdElGamalEncryptProb F encodeMsg d n viewWord m) := by
  let E0 := encKeyedInput encMsg
  let hp1 := ComputableInPolyTime.fst E0 encNat
  let hd1 := hd.comp' hp1.fst'
  let hf := ComputableInPolyTime.fst encUnary (encProd encBits encMsg)
  have henc := F.computableInPolyTime_encodeElGamalEncrypt.comp'
    (hd1.prod ((computableInPolyTime_extractJointKeyWord.comp' hp1.snd'.fst').prod
      ((hencMsg.comp' (hd1.prod hp1.snd'.snd')).prod (.snd E0 encNat))))
  have hct : ComputableInPolyTime
      (fun q : (ℕ × List Bool × Msg) × ℕ =>
        let r := F.encodeElGamalEncrypt (d q.1.1, extractJointKeyWord q.1.2.1,
          encodeMsg (d q.1.1) q.1.2.2, q.2)
        encCiphertext ⟨r.1, r.2⟩) (encProd E0 encNat) encBits :=
    ComputableInPolyTime.encoding_comp
      (ComputableInPolyTime.of_enc_eq (henc.fst'.prod henc.snd') fun _ => rfl)
  exact (F.isPPTOn_sampleExp hf (hd.comp' hf)).bind_with hct.isPPTOn

/-! ## Constructive superset completion and share simulation -/

/-- Extend a corrupt index list `corrupt` to a `threshold - 1` list of `0`-based party indices
in `List.range numParties` by appending the first available honest indices. -/
@[expose] def fillCorruptIndices (numParties threshold : ℕ) (corrupt : List ℕ) : List ℕ :=
  corrupt ++
    ((List.range numParties).filter fun i => !(corrupt.any fun j => j == i)).take
      (threshold - 1 - corrupt.length)

/-- `fillCorruptIndices` is computable in polynomial time on unary inputs. -/
theorem computableInPolyTime_fillCorruptIndices {α : Type} {enc : α ↪ List Bool}
    {numParties threshold : α → ℕ} {corrupt : α → List ℕ}
    (hnum : ComputableInPolyTime numParties enc encUnary)
    (hthr : ComputableInPolyTime threshold enc encUnary)
    (hcor : ComputableInPolyTime corrupt enc (encList encUnary)) :
    ComputableInPolyTime
      (fun a => fillCorruptIndices (numParties a) (threshold a) (corrupt a)) enc
      (encList encUnary) := by
  have hany : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.any fun j => j == p.2)
      (encProd (encList encUnary) encUnary) encBool :=
    ComputableInPolyTime.anyWith (encP := encUnary) (encA := encUnary)
      (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd encUnary encUnary)
        (ComputableInPolyTime.fst encUnary encUnary))
      (ComputableInPolyTime.snd (encList encUnary) encUnary)
      (ComputableInPolyTime.fst (encList encUnary) encUnary)
  have hmem : ComputableInPolyTime
      (fun p : List ℕ × ℕ => !(p.1.any fun j => j == p.2))
      (encProd (encList encUnary) encUnary) encBool :=
    ComputableInPolyTime.bool_not.comp hany
  have hfilt : ComputableInPolyTime
      (fun a => (List.range (numParties a)).filter fun i => !((corrupt a).any fun j => j == i))
      enc (encList encUnary) :=
    ComputableInPolyTime.filterWith hmem hcor (ComputableInPolyTime.range.comp hnum)
  have hlen := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_sub' hthr (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.length_list' hcor)
  exact (ComputableInPolyTime.listAppend encUnary).comp
    (hcor.prod (ComputableInPolyTime.listTakeWithInput hfilt hlen))

theorem mem_fillCorruptIndices_lt {numParties threshold : ℕ} {corrupt : List ℕ}
    (hbound : ∀ i ∈ corrupt, i < numParties) :
    ∀ i ∈ fillCorruptIndices numParties threshold corrupt, i < numParties := by
  intro i hi
  rw [fillCorruptIndices, List.mem_append] at hi
  rcases hi with h | h
  · exact hbound i h
  · exact List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take h)).1

theorem nodup_fillCorruptIndices {numParties threshold : ℕ} {corrupt : List ℕ}
    (hnodup : corrupt.Nodup) : (fillCorruptIndices numParties threshold corrupt).Nodup := by
  unfold fillCorruptIndices
  refine List.nodup_append.mpr ⟨hnodup, ((List.nodup_range).filter _).take, ?_⟩
  intro a ha b hb hab
  subst hab
  have hnot := (List.mem_filter.mp (List.mem_of_mem_take hb)).2
  simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hnot
  exact hnot a ha rfl

theorem length_fillCorruptIndices {numParties threshold : ℕ} {corrupt : List ℕ}
    (ht : threshold ≤ numParties) (hnodup : corrupt.Nodup)
    (hbound : ∀ i ∈ corrupt, i < numParties) (hle : corrupt.length ≤ threshold - 1) :
    (fillCorruptIndices numParties threshold corrupt).length = threshold - 1 := by
  let rest := (List.range numParties).filter fun i => !(corrupt.any fun j => j == i)
  have hrest_nodup : rest.Nodup := (List.nodup_range).filter _
  have hrest_fin : rest.toFinset = (List.range numParties).toFinset \ corrupt.toFinset := by
    ext i
    simp only [rest, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.not_eq_true',
      List.any_eq_false, beq_iff_eq, Finset.mem_sdiff]
    constructor
    · rintro ⟨hi, hno⟩; exact ⟨hi, fun hc => hno _ hc rfl⟩
    · rintro ⟨hi, hno⟩; exact ⟨hi, fun x hx heq => hno (heq ▸ hx)⟩
  have hsub : corrupt.toFinset ⊆ (List.range numParties).toFinset := fun i hi =>
    List.mem_toFinset.mpr (List.mem_range.mpr (hbound i (List.mem_toFinset.mp hi)))
  have hrest_len : rest.length = numParties - corrupt.length := by
    rw [← List.toFinset_card_of_nodup hrest_nodup, hrest_fin, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hsub, List.toFinset_card_of_nodup List.nodup_range,
      List.length_range, List.toFinset_card_of_nodup hnodup]
  have hneed : threshold - 1 - corrupt.length ≤ rest.length := by
    rw [hrest_len]
    omega
  rw [fillCorruptIndices, List.length_append, List.length_take_of_le hneed]
  omega

theorem take_fillCorruptIndices (numParties threshold : ℕ) (corrupt : List ℕ) :
    (fillCorruptIndices numParties threshold corrupt).take corrupt.length = corrupt := by
  rw [fillCorruptIndices, List.take_left]

/-- Construct a simulated `AdversaryView` from joint key element `u : F.Carrier d` and scalar
shares `exps` evaluated at `fillCorruptIndices params.numParties params.threshold corrupt`:
every verification key is interpolated in the exponent using `F.lagrangeCombine` from
`(0, u)` and the simulated party points. -/
@[expose] def simulateViewFromExps (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (corrupt : List ℕ) (u : F.Carrier d)
    (exps : List ℕ) : AdversaryView F.Desc :=
  let full := fillCorruptIndices params.numParties params.threshold corrupt
  let pairs := full.zip exps
  let fullShares : List PartyShare := pairs.map fun q => ⟨q.1 + 1, q.2 % F.order d⟩
  let nodes : List (ℕ × F.Carrier d) :=
    (0, u) :: pairs.map fun q => (q.1 + 1, (q.2 : ZMod (F.order d)) • F.generator d)
  let vks := ((List.range params.numParties).map (· + 1)).map fun x =>
    F.encode d (F.lagrangeCombine d x nodes)
  ⟨⟨d, params, F.encode d u, vks⟩, fullShares.take corrupt.length⟩

private theorem simulateViewFromExps_congr_mod (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (corrupt : List ℕ) (u : F.Carrier d) (exps : List ℕ) :
    simulateViewFromExps F d params corrupt u exps =
      simulateViewFromExps F d params corrupt u (exps.map (· % F.order d)) := by
  apply AdversaryView.ext
  · refine PublicKey.ext rfl rfl rfl ?_
    simp only [simulateViewFromExps]
    congr 1; funext x
    congr 2; congr 1
    apply List.ext_getElem (by simp)
    intro k hk1 _
    have hk : k < min (fillCorruptIndices params.numParties params.threshold corrupt).length
        exps.length := by
      simpa using hk1
    simp only [List.getElem_map, List.getElem_zip, ZMod.natCast_mod]
  · simp only [simulateViewFromExps]
    congr 1
    apply List.ext_getElem (by simp)
    intro k hk1 _
    simp only [List.getElem_map, List.getElem_zip, Nat.mod_mod]

private theorem computableInPolyTime_simulate_vks (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {params : α → ThresholdParams}
    {corrupt : α → List ℕ} {u : (a : α) → F.Carrier (d a)} {exps : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime params enc encThresholdParams)
    (hu : ComputableInPolyTime (fun a => F.encode (d a) (u a)) enc encBits)
    (hpairs : ComputableInPolyTime
      (fun a => (fillCorruptIndices (params a).numParties (params a).threshold (corrupt a)).zip
        (exps a))
      enc (encList (encProd encUnary encNat))) :
    ComputableInPolyTime
      (fun a =>
        (simulateViewFromExps F (d a) (params a) (corrupt a) (u a) (exps a)).publicKey.verifyKeys)
      enc (encList encBits) := by
  let pairs := fun a =>
    (fillCorruptIndices (params a).numParties (params a).threshold (corrupt a)).zip (exps a)
  let pts := fun a => (List.range (params a).numParties).map (· + 1)
  have hpts : ComputableInPolyTime pts enc (encList encNat) :=
    ComputableInPolyTime.mapWith (encP := encUnit) (encA := encUnary)
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encUnit encUnary)
          (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const ()) (ComputableInPolyTime.range.comp
        (by fun_prop : ComputableInPolyTime (fun a => (params a).numParties) enc encUnary))
  let nodes (a : α) : List (ℕ × F.Carrier (d a)) :=
    (0, u a) :: (pairs a).map fun q => (q.1 + 1, (q.2 : ZMod (F.order (d a))) • F.generator (d a))
  have hnodesWords : ComputableInPolyTime
      (fun q : α × ℕ => (nodes q.1).map fun s => (s.1, F.encode (d q.1) s.2))
      (encProd enc encNat) (encList (encProd encNat encBits)) := by
    have ha : ComputableInPolyTime (fun q : α × ℕ => q.1) (encProd enc encNat) enc :=
      ComputableInPolyTime.fst enc encNat
    have hhead : ComputableInPolyTime
        (fun q : α × ℕ => (0, F.encode (d q.1) (u q.1)))
        (encProd enc encNat) (encProd encNat encBits) :=
      (ComputableInPolyTime.const 0).prod (hu.comp ha)
    have htail : ComputableInPolyTime
        (fun q : α × ℕ => (pairs q.1).map fun r =>
          (r.1 + 1, F.encodeElGamalPublicKey (d q.1, r.2)))
        (encProd enc encNat) (encList (encProd encNat encBits)) := by
      let Esub := encProd F.encDesc (encProd encUnary encNat)
      have hpt : ComputableInPolyTime (fun r : F.Desc × (ℕ × ℕ) => r.2.1 + 1) Esub encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            ((ComputableInPolyTime.fst encUnary encNat).comp
              (ComputableInPolyTime.snd F.encDesc (encProd encUnary encNat)))
            (ComputableInPolyTime.const 1))
      have hpk := F.computableInPolyTime_encodeElGamalPublicKey.comp
        ((ComputableInPolyTime.fst F.encDesc (encProd encUnary encNat)).prod
          ((ComputableInPolyTime.snd encUnary encNat).comp
            (ComputableInPolyTime.snd F.encDesc (encProd encUnary encNat))))
      exact ComputableInPolyTime.mapWith (hpt.prod hpk) (hd.comp ha) (hpairs.comp ha)
    exact ((ComputableInPolyTime.cons (encProd encNat encBits)).comp
      (hhead.prod htail)).of_enc_eq fun q => by
      simp [nodes, F.encodeElGamalPublicKey_eq_encode, List.map_map, Function.comp_def]
  have hstep : ComputableInPolyTime
      (fun q : α × ℕ => F.encode (d q.1) (F.lagrangeCombine (d q.1) q.2 (nodes q.1)))
      (encProd enc encNat) encBits :=
    F.computableInPolyTime_encode_lagrangeCombine
      (hd.comp (ComputableInPolyTime.fst enc encNat))
      (ComputableInPolyTime.snd enc encNat) hnodesWords
  exact ComputableInPolyTime.mapWith hstep (ComputableInPolyTime.id') hpts

/-- `simulateViewFromExps` is computable in polynomial time when all inputs are polynomial-time. -/
theorem computableInPolyTime_simulateViewFromExps (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {params : α → ThresholdParams}
    {corrupt : α → List ℕ} {u : (a : α) → F.Carrier (d a)} {exps : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime params enc encThresholdParams)
    (hc : ComputableInPolyTime corrupt enc (encList encUnary))
    (hu : ComputableInPolyTime (fun a => F.encode (d a) (u a)) enc encBits)
    (he : ComputableInPolyTime exps enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => simulateViewFromExps F (d a) (params a) (corrupt a) (u a) (exps a)) enc
      (encAdversaryView F.Desc F.encDesc) := by
  have hfull := computableInPolyTime_fillCorruptIndices
    (by fun_prop : ComputableInPolyTime (fun a => (params a).numParties) enc encUnary)
    (by fun_prop : ComputableInPolyTime (fun a => (params a).threshold) enc encUnary) hc
  have hpairs : ComputableInPolyTime
      (fun a => (fillCorruptIndices (params a).numParties (params a).threshold (corrupt a)).zip
        (exps a)) enc (encList (encProd encUnary encNat)) :=
    (ComputableInPolyTime.zip encUnary encNat).comp (hfull.prod he)
  have hfullShares : ComputableInPolyTime
      (fun a =>
        ((fillCorruptIndices (params a).numParties (params a).threshold (corrupt a)).zip
          (exps a)).map fun q => (⟨q.1 + 1, q.2 % F.order (d a)⟩ : PartyShare)) enc
      (encList encPartyShare) := by
    let Esub := encProd F.encDesc (encProd encUnary encNat)
    have hpt : ComputableInPolyTime (fun p : F.Desc × (ℕ × ℕ) => p.2.1 + 1) Esub encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          ((ComputableInPolyTime.fst encUnary encNat).comp
            (ComputableInPolyTime.snd F.encDesc (encProd encUnary encNat)))
          (ComputableInPolyTime.const 1))
    have hrem := ComputableInPolyTime.binary_mod'
      ((ComputableInPolyTime.snd encUnary encNat).comp
        (ComputableInPolyTime.snd F.encDesc (encProd encUnary encNat)))
      (F.computableInPolyTime_order.comp
        (ComputableInPolyTime.fst F.encDesc (encProd encUnary encNat)))
    let mkShare : F.Desc × (ℕ × ℕ) → PartyShare := fun p => ⟨p.2.1 + 1, p.2.2 % F.order p.1⟩
    have hmk : ComputableInPolyTime mkShare Esub encPartyShare :=
      ComputableInPolyTime.of_enc_eq (hpt.prod hrem) fun _ => rfl
    exact ComputableInPolyTime.mapWith hmk hd hpairs
  have hcorShares : ComputableInPolyTime
      (fun a => (simulateViewFromExps F (d a) (params a) (corrupt a) (u a) (exps a)).corruptShares)
      enc (encList encPartyShare) :=
    ComputableInPolyTime.listTakeWithInput hfullShares (ComputableInPolyTime.length_list' hc)
  have hvks := computableInPolyTime_simulate_vks F hd hp hu hpairs
  have hpk : ComputableInPolyTime
      (fun a => (simulateViewFromExps F (d a) (params a) (corrupt a) (u a) (exps a)).publicKey)
      enc (encPublicKey F.Desc F.encDesc) :=
    ComputableInPolyTime.of_enc_eq (hd.prod (hp.prod (hu.prod hvks))) fun _ => rfl
  exact ComputableInPolyTime.of_enc_eq (hpk.prod hcorShares) fun _ => rfl

private theorem evalPolyMod_lt_order (F : PrimeOrderGroupFamily) (d : F.Desc) (sk : ℕ)
    (tail : List ℕ) (x : ℕ) :
    evalPolyMod (F.order d) (sk :: tail) x < F.order d := by
  unfold evalPolyMod
  rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact Nat.mod_lt _ (F.prime_order d).pos

private theorem evalPolyMod_eq_share_val (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (α : ZMod (F.order d))
    (r : Shamir.Randomness (params.shamirParams F d h)) (i : Fin params.numParties) :
    evalPolyMod (F.order d) (α.val :: (List.ofFn r).map ZMod.val) (i.val + 1) =
      (Shamir.share (params.shamirParams F d h) r α i).val := by
  have hlt := evalPolyMod_lt_order F d α.val ((List.ofFn r).map ZMod.val) (i.val + 1)
  have heq : (evalPolyMod (F.order d) (α.val :: (List.ofFn r).map ZMod.val) (i.val + 1) :
      ZMod (F.order d)) = Shamir.share (params.shamirParams F d h) r α i := by
    have hlen : ((List.ofFn r).map ZMod.val).length = params.threshold - 1 := by
      simp [ThresholdParams.shamirParams]
    have hcast := evalPolyMod_cast_eq_share F d params h α.val ((List.ofFn r).map ZMod.val) hlen i
    simpa [ThresholdParams.shamirParams, ZMod.natCast_zmod_val] using hcast
  rw [← ZMod.val_natCast_of_lt hlt, heq]

private theorem view_dealKeySharesWord_verifyKeys (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (corrupt : List ℕ)
    (hnodup : corrupt.Nodup) (hbound : ∀ i ∈ corrupt, i < params.numParties)
    (hle : corrupt.length ≤ params.threshold - 1) (α : ZMod (F.order d))
    (r : Shamir.Randomness (params.shamirParams F d h)) :
    let bundle := dealKeySharesWord F d params (α.val :: (List.ofFn r).map ZMod.val)
    let full := fillCorruptIndices params.numParties params.threshold corrupt
    let exps := full.map fun idx =>
      if hlt : idx < params.numParties then
        (Shamir.share (params.shamirParams F d h) r α ⟨idx, hlt⟩).val
      else 0
    bundle.publicKey.verifyKeys =
      (simulateViewFromExps F d params corrupt (α • F.generator d) exps).publicKey.verifyKeys := by
  intro bundle full exps
  have ht1 : 1 ≤ params.threshold := h.1
  have htn : params.threshold ≤ params.numParties := h.2.1
  have hnq : params.numParties < F.order d := h.2.2
  have hfull_len : full.length = params.threshold - 1 :=
    length_fillCorruptIndices htn hnodup hbound hle
  have hfull_nodup : full.Nodup := nodup_fillCorruptIndices hnodup
  have hfull_lt : ∀ i ∈ full, i < params.numParties := mem_fillCorruptIndices_lt hbound
  let P := params.shamirParams F d h
  let f := Shamir.Polynomial.sharingPolynomial α (Shamir.Polynomial.tailPolynomial P.threshold r)
  have hfdeg : f.degree < (0 :: full.map (· + 1)).length := by
    rw [List.length_cons, List.length_map, hfull_len]
    have hnd : f.natDegree ≤ P.threshold :=
      Shamir.Polynomial.natDegree_sharingPolynomial_le α _
        (Shamir.Polynomial.tailPolynomial_degree_lt _ r)
    exact (_root_.Polynomial.degree_le_natDegree.trans
      (WithBot.coe_le_coe.mpr hnd)).trans_lt (WithBot.coe_lt_coe.mpr (by
        change params.threshold - 1 < params.threshold - 1 + 1; omega))
  have hnodes : ((0 :: full.map (· + 1)).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup := by
    rw [List.map_cons, List.nodup_cons, List.map_map]
    refine ⟨?_, hfull_nodup.map_on fun i hi j hj hij => ?_⟩
    · simp only [List.mem_map, Function.comp_def, Nat.cast_zero]
      rintro ⟨j, hj, hz⟩
      have h1 : j + 1 < F.order d := lt_of_le_of_lt (hfull_lt j hj) hnq
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_zero] at hval; omega
    · have hi1 : i + 1 < F.order d := lt_of_le_of_lt (hfull_lt i hi) hnq
      have hj1 : j + 1 < F.order d := lt_of_le_of_lt (hfull_lt j hj) hnq
      dsimp only [Function.comp_def] at hij
      have hval := congrArg ZMod.val hij
      rw [ZMod.val_natCast_of_lt hi1, ZMod.val_natCast_of_lt hj1] at hval; omega
  have hnodesEq :
      (0, α • F.generator d) :: (full.zip exps).map (fun q =>
        (q.1 + 1, (q.2 : ZMod (F.order d)) • F.generator d)) =
        ((0 :: full.map (· + 1)).map fun (j : ℕ) =>
          (j, f.eval (j : ZMod (F.order d)) • F.generator d) : List (ℕ × F.Carrier d)) := by
    simp only [List.map_cons]
    congr 1
    · congr 1
      simp [f, Shamir.Polynomial.sharingPolynomial_eval]
    · apply List.ext_getElem (by simp [exps])
      intro k hk1 _
      have hk : k < full.length := by simpa [exps] using hk1
      have hlt : full[k] < params.numParties := hfull_lt _ (List.getElem_mem hk)
      simp only [List.getElem_map, List.getElem_zip, exps, hlt, ↓reduceDIte, ZMod.natCast_zmod_val,
        Shamir.share, f, P, ThresholdParams.shamirParams]
  apply List.ext_getElem (by simp [bundle, dealKeySharesWord, simulateViewFromExps])
  intro i hi1 _
  have hi : i < params.numParties := by simpa [bundle, dealKeySharesWord] using hi1
  simp only [bundle, dealKeySharesWord, simulateViewFromExps, List.getElem_map, List.getElem_range,
    F.encodeElGamalPublicKey_eq_encode, evalPolyMod_eq_share_val F d params h α r ⟨i, hi⟩,
    ZMod.natCast_zmod_val]
  rw [hnodesEq, F.lagrangeCombine_eval_smul d hnodes hfdeg (i + 1) (F.generator d)]
  simp only [Shamir.share, f, P, ThresholdParams.shamirParams]

/-- **Algebraic simulation identity**: the real `AdversaryView` dealt by `dealKeySharesWord` from
`(α, r)` equals `simulateViewFromExps` evaluated at `(α • g)` and the honest shares of `(α, r)` on
`fillCorruptIndices`. -/
theorem view_dealKeySharesWord_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (corrupt : List ℕ)
    (hnodup : corrupt.Nodup) (hbound : ∀ i ∈ corrupt, i < params.numParties)
    (hle : corrupt.length ≤ params.threshold - 1) (α : ZMod (F.order d))
    (r : Shamir.Randomness (params.shamirParams F d h)) :
    let bundle := dealKeySharesWord F d params (α.val :: (List.ofFn r).map ZMod.val)
    let full := fillCorruptIndices params.numParties params.threshold corrupt
    let exps := full.map fun idx =>
      if hlt : idx < params.numParties then
        (Shamir.share (params.shamirParams F d h) r α ⟨idx, hlt⟩).val
      else 0
    (⟨bundle.publicKey, corruptPartyShares bundle.shares corrupt⟩ : AdversaryView F.Desc) =
      simulateViewFromExps F d params corrupt (α • F.generator d) exps := by
  intro bundle full exps
  have htn : params.threshold ≤ params.numParties := h.2.1
  have hfull_len : full.length = params.threshold - 1 :=
    length_fillCorruptIndices htn hnodup hbound hle
  have htake : full.take corrupt.length = corrupt :=
    take_fillCorruptIndices params.numParties params.threshold corrupt
  have hjoint : bundle.publicKey.jointKey = F.encode d (α • F.generator d) := by
    simp [bundle, dealKeySharesWord, F.encodeElGamalPublicKey_eq_encode]
  have hvks :=
    view_dealKeySharesWord_verifyKeys F d params h corrupt hnodup hbound hle α r
  have hcs : corruptPartyShares bundle.shares corrupt =
      (simulateViewFromExps F d params corrupt (α • F.generator d) exps).corruptShares := by
    apply List.ext_getElem
    · dsimp only [corruptPartyShares, simulateViewFromExps, exps, full]
      simp only [List.length_map, List.length_take, List.length_zip, min_self]
      have hfull' : (fillCorruptIndices params.numParties params.threshold corrupt).length =
          params.threshold - 1 := hfull_len
      omega
    · intro k hk1 _
      have hk : k < corrupt.length := by simpa [corruptPartyShares] using hk1
      have hk_full : k < full.length := lt_of_lt_of_le hk (hle.trans hfull_len.ge)
      have hidx_eq : full[k] = corrupt[k] := by
        have h1 := congrArg (·[k]?) htake
        rw [List.getElem?_take_of_lt hk, List.getElem?_eq_getElem hk_full,
          List.getElem?_eq_getElem hk] at h1
        exact Option.some.inj h1
      have hlt : corrupt[k] < params.numParties := hbound _ (List.getElem_mem hk)
      have hsh : (corruptPartyShares bundle.shares corrupt)[k]'hk1 =
          ⟨corrupt[k] + 1,
            (Shamir.share (params.shamirParams F d h) r α ⟨corrupt[k], hlt⟩).val⟩ := by
        have hlen : bundle.shares.length = params.numParties := by simp [bundle, dealKeySharesWord]
        simp only [corruptPartyShares, List.getElem_map]
        rw [List.getD_eq_getElem _ _ (hlen ▸ hlt)]
        simp only [bundle, dealKeySharesWord, List.getElem_map, List.getElem_range]
        rw [evalPolyMod_eq_share_val F d params h α r ⟨corrupt[k], hlt⟩]
      have hrhs :
          (simulateViewFromExps F d params corrupt (α • F.generator d) exps).corruptShares[k] =
          ⟨corrupt[k] + 1,
            (Shamir.share (params.shamirParams F d h) r α ⟨corrupt[k], hlt⟩).val⟩ := by
        simp only [simulateViewFromExps, List.getElem_take, List.getElem_map, List.getElem_zip,
          exps]
        refine PartyShare.ext (congrArg (· + 1) hidx_eq) ?_
        split_ifs with hlt'
        · rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
          exact congrArg (fun j => (Shamir.share (params.shamirParams F d h) r α j).val)
            (Fin.ext hidx_eq)
        · exact absurd (hidx_eq.symm ▸ hlt) hlt'
      exact hsh.trans hrhs.symm
  exact AdversaryView.ext (PublicKey.ext rfl rfl hjoint hvks) hcs

private theorem map_shamir_share_equiv (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (α : ZMod (F.order d))
    (s : Finset (Fin params.numParties))
    (hcard : s.card ≤ (params.shamirParams F d h).threshold)
    (e : Fin (params.threshold - 1) ≃ s) :
    (PMF.uniformOfFintype (Shamir.Randomness (params.shamirParams F d h))).map
      (fun r (k : Fin (params.threshold - 1)) =>
        Shamir.share (params.shamirParams F d h) r α (e k).val) =
      PMF.uniformOfFintype (Fin (params.threshold - 1) → ZMod (F.order d)) := by
  let ePi : (s → ZMod (F.order d)) ≃ (Fin (params.threshold - 1) → ZMod (F.order d)) :=
    Equiv.piCongrLeft' (fun _ => ZMod (F.order d)) e.symm
  let : Nonempty (ZMod (F.order d)) := ⟨0⟩
  have hsh := Shamir.uniformOfFintype_map_restrict_share (params.shamirParams F d h) s hcard α
  have h1 : (fun r (k : Fin (params.threshold - 1)) =>
      Shamir.share (params.shamirParams F d h) r α (e k).val) =
      ePi ∘ (fun r (i : s) => Shamir.share (params.shamirParams F d h) r α i.val) := by
    ext r k
    simp only [Function.comp_apply, ePi, Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  rw [h1, ← PMF.map_comp, hsh]
  convert PMF.uniformOfFintype_map_equiv ePi

/-- **Exact share simulation distribution identity**: for any secret `α : ZMod (F.order d)` and
any unauthorized `Nodup` coalition, the Shamir shares on `fillCorruptIndices` induced by a
uniform `Randomness` vector have the exact uniform distribution `(Fin (t - 1) → ZMod q)`. -/
theorem map_restrict_fill_uniform (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (corrupt : List ℕ)
    (hnodup : corrupt.Nodup) (hbound : ∀ i ∈ corrupt, i < params.numParties)
    (hle : corrupt.length ≤ params.threshold - 1) (α : ZMod (F.order d)) :
    (PMF.uniformOfFintype (Shamir.Randomness (params.shamirParams F d h))).map
      (fun r =>
        (fillCorruptIndices params.numParties params.threshold corrupt).map fun idx =>
          if hlt : idx < params.numParties then
            (Shamir.share (params.shamirParams F d h) r α ⟨idx, hlt⟩).val
          else 0) =
      (PMF.uniformOfFintype (Fin (params.threshold - 1) → ZMod (F.order d))).map
        (fun y => List.ofFn fun k : Fin (params.threshold - 1) => (y k).val) := by
  let full := fillCorruptIndices params.numParties params.threshold corrupt
  have hfull_len : full.length = params.threshold - 1 :=
    length_fillCorruptIndices h.2.1 hnodup hbound hle
  have hfull_nodup : full.Nodup := nodup_fillCorruptIndices hnodup
  have hfull_lt : ∀ i ∈ full, i < params.numParties := mem_fillCorruptIndices_lt hbound
  let fullFin : List (Fin params.numParties) :=
    full.attach.map fun ⟨i, hi⟩ => ⟨i, hfull_lt i hi⟩
  have hfin_len : fullFin.length = params.threshold - 1 := by simp [fullFin, hfull_len]
  have hfin_nodup : fullFin.Nodup :=
    (List.nodup_attach.mpr hfull_nodup).map_on fun _ _ _ _ hab => Subtype.ext (Fin.mk.inj hab)
  let e : Fin (params.threshold - 1) ≃ fullFin.toFinset :=
    { toFun := fun k => ⟨fullFin[k.val]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
      invFun := fun i =>
        ⟨fullFin.idxOf i.val,
          hfin_len ▸ List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp i.property)⟩
      left_inv := fun k => Fin.ext (hfin_nodup.idxOf_getElem k.val (by omega))
      right_inv := fun i => Subtype.ext (List.getElem_idxOf _) }
  let : Nonempty (ZMod (F.order d)) := ⟨0⟩
  have heVal := map_shamir_share_equiv F d params h α fullFin.toFinset
    (by rw [List.toFinset_card_of_nodup hfin_nodup, hfin_len]; exact le_rfl) e
  have hlist (r : Shamir.Randomness (params.shamirParams F d h)) :
      (full.map fun idx =>
        if hlt : idx < params.numParties then
          (Shamir.share (params.shamirParams F d h) r α ⟨idx, hlt⟩).val
        else 0) =
        List.ofFn fun k : Fin (params.threshold - 1) =>
          (Shamir.share (params.shamirParams F d h) r α (e k).val).val := by
    apply List.ext_getElem (by simp [hfull_len])
    intro k hk1 _
    have hk : k < full.length := by simpa using hk1
    simp only [List.getElem_map, List.getElem_ofFn, e, fullFin, List.getElem_attach,
      hfull_lt _ (List.getElem_mem hk), ↓reduceDIte]
    exact congrArg (fun p => (Shamir.share (params.shamirParams F d h) r α p).val) (Fin.ext rfl)
  dsimp only [full] at hlist
  simp_rw [hlist]
  change (PMF.uniformOfFintype (Shamir.Randomness (params.shamirParams F d h))).map
      ((fun y : Fin (params.threshold - 1) → ZMod (F.order d) =>
        List.ofFn fun k => (y k).val) ∘
       (fun r (k : Fin (params.threshold - 1)) =>
         Shamir.share (params.shamirParams F d h) r α (e k).val)) = _
  rw [← PMF.map_comp, heVal]

/-! ## Ideal IND-CPA game, certified DDH reduction, and `Encryption.INDCPAOn` -/

/-- The admissibility predicate `valid` admits only group elements under `encodeMsg` for every
threshold adversary view whose public group description lies in `(setup n).support`. -/
@[expose] def AdmitsThresholdGroupElementsOn (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {Msg : Type} (encodeMsg : F.Desc → Msg → List Bool)
    (valid : ℕ → List Bool → Msg → Msg → Bool) : Prop :=
  ∀ n, ∀ d ∈ (setup n).support, ∀ (params : ThresholdParams) (jointKey : List Bool)
    (vks : List (List Bool)) (cs : List PartyShare) (m₀ m₁ : Msg),
    valid n (encAdversaryView F.Desc F.encDesc ⟨⟨d, params, jointKey, vks⟩, cs⟩) m₀ m₁ = true →
      (∃ x₀ : F.Carrier d, encodeMsg d m₀ = F.encode d x₀) ∧
        (∃ x₁ : F.Carrier d, encodeMsg d m₁ = F.encode d x₁)

/-- Every pair of bit messages encodes group elements via `F.encodeBit`, so the always-true
predicate satisfies `AdmitsThresholdGroupElementsOn`. -/
theorem admitsThresholdGroupElementsOn_encodeBit (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) :
    AdmitsThresholdGroupElementsOn F setup F.encodeBit (fun _ _ _ _ => true) :=
  fun _ d _ _ _ _ _ m₀ m₁ _ =>
    ⟨⟨F.bitElement d m₀, F.encodeBit_eq_encode_bitElement d m₀⟩,
     ⟨F.bitElement d m₁, F.encodeBit_eq_encode_bitElement d m₁⟩⟩

/-- Ideal-exponent static-corruption threshold IND-CPA experiment over `setup : ℕ → PMF F.Desc`
and `(params, corrupt)`. -/
@[expose] noncomputable def thresholdElGamalCPAGameOn (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let r ← PMF.uniformOfFintype (Fin ((params n).threshold - 1) → ZMod (F.order d))
  let coeffs := α.val :: (List.ofFn r).map ZMod.val
  let bundle := dealKeySharesWord F d (params n) coeffs
  let view : AdversaryView F.Desc :=
    ⟨bundle.publicKey, corruptPartyShares bundle.shares (corrupt n)⟩
  let viewWord := encAdversaryView F.Desc F.encDesc view
  let choice ← ProbComp.eval (adversary.choose n viewWord)
  if valid n viewWord (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
    let β ← PMF.uniformOfFintype (ZMod (F.order d))
    let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
    let ct : Ciphertext :=
      ⟨F.encode d (β • F.generator d),
        F.add (d, F.encode d ((α * β) • F.generator d), encodeMsg d m)⟩
    ProbComp.eval (adversary.guess n choice.2 (encCiphertext ct))
  else
    PMF.pure false

/-- **Certified DDH distinguisher** from a static-corruption threshold ElGamal adversary: given
a DDH challenge `(d, u, v, w)`, it samples `(params n).threshold - 1` scalar shares, interpolates
all honest verification keys in the exponent via `F.lagrangeCombine`, passes the simulated
`AdversaryView` to `adversary.choose`, and masks the challenge message using `w`. -/
@[expose] noncomputable def thresholdToDDHDistinguisher (F : PrimeOrderGroupFamily)
    (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) : F.DDHDistinguisher :=
  fun n d u v w => do
    let exps ← OracleComp.replicate ((params n).threshold - 1) (F.sampleExp n d)
    let viewWord := encAdversaryView F.Desc F.encDesc
      (simulateViewFromExps F d (params n) (corrupt n) u exps)
    let choice ← adversary.choose n viewWord
    if valid n viewWord (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice) then
      let m := if bit then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice
      let ct : Ciphertext := ⟨F.encode d v, F.add (d, F.encode d w, encodeMsg d m)⟩
      adversary.guess n choice.2 (encCiphertext ct)
    else
      pure false

private theorem isPPTOn_thresholdDDHStage1 {F : PrimeOrderGroupFamily}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) :
    IsPPTOn F.encDDHInput (encProd encBits (encChoiceOut encMsg))
      (fun x : F.DDHInput => do
        let exps ← OracleComp.replicate ((params x.secParam).threshold - 1)
          (F.sampleExp x.secParam x.groupParameters)
        let viewWord := encAdversaryView F.Desc F.encDesc
          (simulateViewFromExps F x.groupParameters (params x.secParam) (corrupt x.secParam)
            x.leftPublic exps)
        let choice ← adversary.choose x.secParam viewWord
        pure (viewWord, choice)) := by
  let E0 := F.encDDHInput
  let E1 := encProd E0 (encList encNat)
  have hn0 := F.encDDHInput_secParam_polyTime ComputableInPolyTime.id'
  have hd0 := F.encDDHInput_groupParameters_polyTime ComputableInPolyTime.id'
  have hcount : ComputableInPolyTime (fun x : F.DDHInput => (params x.secParam).threshold - 1)
      E0 encUnary :=
    ComputableInPolyTime.unary_sub'
      (encThresholdParams_threshold_polyTime (hp.comp hn0)) (ComputableInPolyTime.const 1)
  have hrep : IsPPTOn E0 (encList encNat)
      (fun x : F.DDHInput =>
        OracleComp.replicate ((params x.secParam).threshold - 1)
          (F.sampleExp x.secParam x.groupParameters)) :=
    (F.isPPTOn_sampleExp hn0 hd0).replicate hcount
  have hfst1 : ComputableInPolyTime (fun q : F.DDHInput × List ℕ => q.1) E1 E0 :=
    ComputableInPolyTime.fst E0 (encList encNat)
  have hsim : ComputableInPolyTime
      (fun q : F.DDHInput × List ℕ =>
        encAdversaryView F.Desc F.encDesc
          (simulateViewFromExps F q.1.groupParameters (params q.1.secParam)
            (corrupt q.1.secParam) q.1.leftPublic q.2))
      E1 encBits :=
    ComputableInPolyTime.encoding_comp (computableInPolyTime_simulateViewFromExps F
      (hd0.comp hfst1) (hp.comp (hn0.comp hfst1)) (hc.comp (hn0.comp hfst1))
      (F.encDDHInput_leftPublic_polyTime hfst1)
      (ComputableInPolyTime.snd E0 (encList encNat)))
  refine hrep.bind_with ?_
  have hch : IsPPTOn E1 (encChoiceOut encMsg)
      (fun q : F.DDHInput × List ℕ =>
        adversary.choose q.1.secParam
          (encAdversaryView F.Desc F.encDesc
            (simulateViewFromExps F q.1.groupParameters (params q.1.secParam)
              (corrupt q.1.secParam) q.1.leftPublic q.2))) :=
    hA.choose.on.preprocess ((hn0.comp hfst1).prod hsim)
  exact hch.bind_with
    (((hsim.comp (ComputableInPolyTime.fst E1 (encChoiceOut encMsg))).prod
      (ComputableInPolyTime.snd E1 (encChoiceOut encMsg))).isPPTOn)

private theorem isPPTOn_thresholdDDHGuess {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) (bit : Bool)
    (hfst3 : ComputableInPolyTime (fun p : F.DDHInput × List Bool × ChoiceOut Msg => p.1)
      (encProd F.encDDHInput (encProd encBits (encChoiceOut encMsg))) F.encDDHInput)
    (hst3 : ComputableInPolyTime (fun p : F.DDHInput × List Bool × ChoiceOut Msg => p.2.2.2)
      (encProd F.encDDHInput (encProd encBits (encChoiceOut encMsg))) encBits)
    (hm0 : ComputableInPolyTime (fun p : F.DDHInput × List Bool × ChoiceOut Msg => p.2.2.1.1)
      (encProd F.encDDHInput (encProd encBits (encChoiceOut encMsg))) encMsg)
    (hm1 : ComputableInPolyTime (fun p : F.DDHInput × List Bool × ChoiceOut Msg => p.2.2.1.2)
      (encProd F.encDDHInput (encProd encBits (encChoiceOut encMsg))) encMsg) :
    IsPPTOn (encProd F.encDDHInput (encProd encBits (encChoiceOut encMsg))) encBool
      (fun p : F.DDHInput × List Bool × ChoiceOut Msg =>
        let m := if bit then ChoiceOut.msg₁ p.2.2 else ChoiceOut.msg₀ p.2.2
        let ct : Ciphertext := ⟨F.encode p.1.groupParameters p.1.rightPublic,
          F.add (p.1.groupParameters, F.encode p.1.groupParameters p.1.candidateShared,
            encodeMsg p.1.groupParameters m)⟩
        adversary.guess p.1.secParam p.2.2.2 (encCiphertext ct)) := by
  let E0 := F.encDDHInput
  let E3 := encProd E0 (encProd encBits (encChoiceOut encMsg))
  have hn0 := F.encDDHInput_secParam_polyTime ComputableInPolyTime.id'
  have hd0 := F.encDDHInput_groupParameters_polyTime ComputableInPolyTime.id'
  refine hA.guess.preprocess
    (prepare := fun p : F.DDHInput × List Bool × ChoiceOut Msg =>
      (p.1.secParam, p.2.2.2, encCiphertext
        ⟨F.encode p.1.groupParameters p.1.rightPublic,
          F.add (p.1.groupParameters, F.encode p.1.groupParameters p.1.candidateShared,
            encodeMsg p.1.groupParameters (if bit then p.2.2.1.2 else p.2.2.1.1))⟩)) ?_
  have hd3 := hd0.comp hfst3
  have hv3 := F.encDDHInput_rightPublic_polyTime hfst3
  have hw3 := F.encDDHInput_candidateShared_polyTime hfst3
  have hm := hencMsg.comp
    (hd3.prod (.ite' (encC := encBool) (ComputableInPolyTime.const bit) hm1 hm0))
  have hbody := F.computableInPolyTime_add_comp hd3 hw3 hm
  have hct : ComputableInPolyTime
      (fun p : F.DDHInput × List Bool × ChoiceOut Msg =>
        (⟨F.encode p.1.groupParameters p.1.rightPublic,
          F.add (p.1.groupParameters, F.encode p.1.groupParameters p.1.candidateShared,
            encodeMsg p.1.groupParameters (if bit then p.2.2.1.2 else p.2.2.1.1))⟩ :
            Ciphertext))
      E3 encCiphertext :=
    ComputableInPolyTime.of_enc_eq (hv3.prod hbody) fun _ => rfl
  exact (hn0.comp hfst3).prod (hst3.prod hct.encoding_comp)

private theorem isPPTOn_thresholdDDHStage2 {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) (bit : Bool) :
    IsPPTOn (encProd F.encDDHInput (encProd encBits (encChoiceOut encMsg))) encBool
      (fun pair : F.DDHInput × (List Bool × ChoiceOut Msg) =>
        if valid pair.1.secParam pair.2.1 (ChoiceOut.msg₀ pair.2.2) (ChoiceOut.msg₁ pair.2.2) then
          let m := if bit then ChoiceOut.msg₁ pair.2.2 else ChoiceOut.msg₀ pair.2.2
          let ct : Ciphertext := ⟨F.encode pair.1.groupParameters pair.1.rightPublic,
            F.add (pair.1.groupParameters,
              F.encode pair.1.groupParameters pair.1.candidateShared,
              encodeMsg pair.1.groupParameters m)⟩
          adversary.guess pair.1.secParam pair.2.2.2 (encCiphertext ct)
        else pure false) := by
  let E0 := F.encDDHInput
  let E3 := encProd E0 (encProd encBits (encChoiceOut encMsg))
  have hn0 := F.encDDHInput_secParam_polyTime ComputableInPolyTime.id'
  have hfst3 : ComputableInPolyTime (fun p : F.DDHInput × List Bool × ChoiceOut Msg => p.1)
      E3 E0 :=
    ComputableInPolyTime.fst E0 (encProd encBits (encChoiceOut encMsg))
  have hsnd3 : ComputableInPolyTime (fun p : F.DDHInput × List Bool × ChoiceOut Msg => p.2)
      E3 (encProd encBits (encChoiceOut encMsg)) :=
    ComputableInPolyTime.snd E0 (encProd encBits (encChoiceOut encMsg))
  have hview3 : ComputableInPolyTime (fun p : F.DDHInput × List Bool × ChoiceOut Msg => p.2.1)
      E3 encBits :=
    (ComputableInPolyTime.fst encBits (encChoiceOut encMsg)).comp hsnd3
  have hch3 : ComputableInPolyTime (fun p : F.DDHInput × List Bool × ChoiceOut Msg => p.2.2)
      E3 (encChoiceOut encMsg) :=
    (ComputableInPolyTime.snd encBits (encChoiceOut encMsg)).comp hsnd3
  have hmsgs3 : ComputableInPolyTime (fun p : F.DDHInput × List Bool × ChoiceOut Msg => p.2.2.1)
      E3 (encProd encMsg encMsg) :=
    (ComputableInPolyTime.fst (encProd encMsg encMsg) encBits).comp hch3
  have hst3 : ComputableInPolyTime (fun p : F.DDHInput × List Bool × ChoiceOut Msg => p.2.2.2)
      E3 encBits :=
    (ComputableInPolyTime.snd (encProd encMsg encMsg) encBits).comp hch3
  have hm0 : ComputableInPolyTime (fun p : F.DDHInput × List Bool × ChoiceOut Msg => p.2.2.1.1)
      E3 encMsg :=
    (ComputableInPolyTime.fst encMsg encMsg).comp hmsgs3
  have hm1 : ComputableInPolyTime (fun p : F.DDHInput × List Bool × ChoiceOut Msg => p.2.2.1.2)
      E3 encMsg :=
    (ComputableInPolyTime.snd encMsg encMsg).comp hmsgs3
  have hguard : ComputableInPolyTime
      (fun p : F.DDHInput × List Bool × ChoiceOut Msg =>
        valid p.1.secParam p.2.1 (ChoiceOut.msg₀ p.2.2) (ChoiceOut.msg₁ p.2.2))
      E3 encBool :=
    hvalid.comp ((hn0.comp hfst3).prod (hview3.prod (hm0.prod hm1)))
  exact IsPPTOn.cond hguard (isPPTOn_thresholdDDHGuess hencMsg hA bit hfst3 hst3 hm0 hm1)
    (ComputableInPolyTime.const false).isPPTOn

/-- `thresholdToDDHDistinguisher` is uniform strict PPT whenever `params`, `corrupt`, `valid`,
`encodeMsg`, and `adversary` are efficient. -/
theorem isPPT_thresholdToDDHDistinguisher {F : PrimeOrderGroupFamily}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) (bit : Bool) :
    (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary bit).IsPPT := by
  have hbind := (isPPTOn_thresholdDDHStage1 hp hc hA).bind_with
    (second := fun x pair =>
      if valid x.secParam pair.1 (ChoiceOut.msg₀ pair.2) (ChoiceOut.msg₁ pair.2) then
        let m := if bit then ChoiceOut.msg₁ pair.2 else ChoiceOut.msg₀ pair.2
        let ct : Ciphertext := ⟨F.encode x.groupParameters x.rightPublic,
          F.add (x.groupParameters,
            F.encode x.groupParameters x.candidateShared,
            encodeMsg x.groupParameters m)⟩
        adversary.guess x.secParam pair.2.2 (encCiphertext ct)
      else pure false)
    (isPPTOn_thresholdDDHStage2 hvalid hencMsg hA bit)
  exact hbind.congr fun x => by
    simp only [thresholdToDDHDistinguisher, pmf_norm]

private noncomputable def thresholdElGamalSimGame (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let y ← PMF.uniformOfFintype (Fin ((params n).threshold - 1) → ZMod (F.order d))
  let viewWord := encAdversaryView F.Desc F.encDesc
    (simulateViewFromExps F d (params n) (corrupt n) (α • F.generator d)
      (List.ofFn fun k => (y k).val))
  let choice ← ProbComp.eval (adversary.choose n viewWord)
  if valid n viewWord (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
    let β ← PMF.uniformOfFintype (ZMod (F.order d))
    let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
    let ct : Ciphertext :=
      ⟨F.encode d (β • F.generator d),
        F.add (d, F.encode d ((α * β) • F.generator d), encodeMsg d m)⟩
    ProbComp.eval (adversary.guess n choice.2 (encCiphertext ct))
  else
    PMF.pure false

private theorem thresholdElGamalSimGame_eq_cpaGameOn (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, (params n).Valid F d) (hnodup : (corrupt n).Nodup)
    (hbound : ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : (corrupt n).length ≤ (params n).threshold - 1) :
    thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary bit n =
      thresholdElGamalSimGame F valid encodeMsg setup params corrupt adversary bit n := by
  simp only [thresholdElGamalCPAGameOn, thresholdElGamalSimGame, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  let cont (v : AdversaryView F.Desc) : Game :=
    let viewWord := encAdversaryView F.Desc F.encDesc v
    (ProbComp.eval (adversary.choose n viewWord)).bind fun choice =>
      if valid n viewWord (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
          let ct : Ciphertext := ⟨F.encode d (β • F.generator d),
            F.add (d, F.encode d ((α * β) • F.generator d), encodeMsg d m)⟩
          ProbComp.eval (adversary.guess n choice.2 (encCiphertext ct))
      else
        PMF.pure false
  let viewOfCoeffs (coeffs : List ℕ) : AdversaryView F.Desc :=
    let bundle := dealKeySharesWord F d (params n) coeffs
    ⟨bundle.publicKey, corruptPartyShares bundle.shares (corrupt n)⟩
  have h1 :
      (PMF.uniformOfFintype (Fin ((params n).threshold - 1) → ZMod (F.order d))).bind
        (fun r => cont (viewOfCoeffs (α.val :: (List.ofFn r).map ZMod.val))) =
        ((PMF.uniformOfFintype
          (Shamir.Randomness ((params n).shamirParams F d (hvalid d hd)))).map
          (fun r =>
            (fillCorruptIndices (params n).numParties (params n).threshold (corrupt n)).map
              fun idx => if hlt : idx < (params n).numParties then
                (Shamir.share ((params n).shamirParams F d (hvalid d hd)) r α ⟨idx, hlt⟩).val
              else 0)).bind fun exps =>
          cont (simulateViewFromExps F d (params n) (corrupt n) (α • F.generator d) exps) := by
    rw [PMF.bind_map]
    change (PMF.uniformOfFintype
        (Shamir.Randomness ((params n).shamirParams F d (hvalid d hd)))).bind
        (fun r : Shamir.Randomness ((params n).shamirParams F d (hvalid d hd)) =>
          cont (viewOfCoeffs (α.val :: (List.ofFn r).map ZMod.val))) = _
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    exact congrArg cont (view_dealKeySharesWord_eq F d (params n) (hvalid d hd)
      (corrupt n) hnodup hbound hle α r)
  rw [h1, map_restrict_fill_uniform F d (params n) (hvalid d hd) (corrupt n) hnodup hbound hle α,
    PMF.bind_map]
  rfl

private theorem advantage_ddhRealGame_thresholdElGamalSimGame_le (F : PrimeOrderGroupFamily)
    {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Game.advantage
      (F.ddhRealGame setup
        (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary bit) n)
      (thresholdElGamalSimGame F valid encodeMsg setup params corrupt adversary bit n) ≤
      (((params n).threshold - 1 : ℕ) : ℝ≥0) / 2 ^ n := by
  refine Game.advantage_bind_le_of_support (setup n) _ _ fun d _ => ?_
  let K (a : Fin ((params n).threshold - 1) → ZMod (F.order d)) : Game := do
    let α ← PMF.uniformOfFintype (ZMod (F.order d))
    let β ← PMF.uniformOfFintype (ZMod (F.order d))
    let viewWord := encAdversaryView F.Desc F.encDesc
      (simulateViewFromExps F d (params n) (corrupt n) (α • F.generator d)
        (List.ofFn fun k => (a k).val))
    let choice ← ProbComp.eval (adversary.choose n viewWord)
    if valid n viewWord (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
      let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
      let ct : Ciphertext := ⟨F.encode d (β • F.generator d),
        F.add (d, F.encode d ((α * β) • F.generator d), encodeMsg d m)⟩
      ProbComp.eval (adversary.guess n choice.2 (encCiphertext ct))
    else
      PMF.pure false
  refine le_of_eq_of_le (congrArg₂ Game.advantage ?_ ?_)
    (F.advantage_bind_iid_sampleExp_le n d ((params n).threshold - 1) K)
  · simp only [eval_ddhRealExperiment, thresholdToDDHDistinguisher, pmf_norm,
      ProbComp.eval_replicate_iid]
    dsimp only [K]
    pmf_swap with e α β
    simp only [simulateViewFromExps_congr_mod F d (params n) (corrupt n)
      (α • F.generator d) (List.ofFn e), List.map_ofFn, Function.comp_def, ← ZMod.val_natCast,
      apply_ite ProbComp.eval, ProbComp.eval_pure, pmf_norm]
  · simp only [PMF.iid_uniformOfFintype, pmf_norm, K]
    pmf_swap with y α choice
    split_ifs <;> simp only [PMF.bind_const]

/-- In the random DDH game, whenever `valid` admits only group elements on `setup n`, the
uniform mask `γ • g` hides both challenge messages identically. -/
theorem ddhRandomGame_thresholdToDDHDistinguisher_false_eq_true (F : PrimeOrderGroupFamily)
    {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : AdmitsThresholdGroupElementsOn F setup encodeMsg valid) :
    F.ddhRandomGame setup
        (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary false) n =
      F.ddhRandomGame setup
        (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary true) n := by
  simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup, eval_ddhRandomExperiment,
    thresholdToDDHDistinguisher, ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.msgs, ProbComp.eval_bind,
    Bool.false_eq_true, ↓reduceIte, apply_ite ProbComp.eval, ProbComp.eval_pure]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  pmf_swap with α β exps choice
  let view := simulateViewFromExps F d (params n) (corrupt n) (α • F.generator d) exps
  let viewWord := encAdversaryView F.Desc F.encDesc view
  by_cases hv : valid n viewWord choice.1.1 choice.1.2 = true
  · obtain ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩ := hsound n d hd view.publicKey.params view.publicKey.jointKey
      view.publicKey.verifyKeys view.corruptShares choice.1.1 choice.1.2 hv
    dsimp only [viewWord, view] at hv
    simp only [hv, ↓reduceIte, hx₀, hx₁, F.add_encode]
    let k x := ProbComp.eval (adversary.guess n choice.2
      (encCiphertext ⟨F.encode d (β • F.generator d), F.encode d x⟩))
    exact (F.uniform_smul_generator_add d x₀ k).trans (F.uniform_smul_generator_add d x₁ k).symm
  · dsimp only [viewWord, view] at hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- Quantitative DDH bound for the ideal-exponent threshold IND-CPA game
`thresholdElGamalCPAGameOn`. -/
theorem advantage_thresholdElGamalCPAGameOn_le (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, (params n).Valid F d) (hnodup : (corrupt n).Nodup)
    (hbound : ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : (corrupt n).length ≤ (params n).threshold - 1)
    (hsound : AdmitsThresholdGroupElementsOn F setup encodeMsg valid) :
    Game.advantage
        (thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary false n)
        (thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary true n) ≤
      Game.advantage
        (F.ddhRealGame setup
          (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary false) n)
        (F.ddhRandomGame setup
          (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary false) n) +
      Game.advantage
        (F.ddhRealGame setup
          (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary true) n)
        (F.ddhRandomGame setup
          (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary true) n) +
      2 * ((((params n).threshold - 1 : ℕ) : ℝ≥0) / 2 ^ n) := by
  rw [thresholdElGamalSimGame_eq_cpaGameOn F valid encodeMsg setup params corrupt adversary false n
      hvalid hnodup hbound hle,
    thresholdElGamalSimGame_eq_cpaGameOn F valid encodeMsg setup params corrupt adversary true n
      hvalid hnodup hbound hle]
  let rF := F.ddhRealGame setup
    (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary false) n
  let rT := F.ddhRealGame setup
    (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary true) n
  let randF := F.ddhRandomGame setup
    (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary false) n
  let randT := F.ddhRandomGame setup
    (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary true) n
  have h1 := advantage_ddhRealGame_thresholdElGamalSimGame_le F valid encodeMsg setup params corrupt
    adversary false n
  have h2 := advantage_ddhRealGame_thresholdElGamalSimGame_le F valid encodeMsg setup params corrupt
    adversary true n
  have hbound' :
      Game.advantage
          (thresholdElGamalSimGame F valid encodeMsg setup params corrupt adversary false n)
          (thresholdElGamalSimGame F valid encodeMsg setup params corrupt adversary true n) ≤
        Game.advantage rF randF + Game.advantage rT randT +
          (Game.advantage rF
            (thresholdElGamalSimGame F valid encodeMsg setup params corrupt adversary false n) +
           Game.advantage rT
            (thresholdElGamalSimGame F valid encodeMsg setup params corrupt adversary true n)) := by
    game_trans [rF, randF, randT, rT] using
      [by rw [Game.advantage_comm], le_rfl,
       ddhRandomGame_thresholdToDDHDistinguisher_false_eq_true F valid encodeMsg setup params
         corrupt adversary n hsound,
       le_rfl, le_rfl]
  calc Game.advantage _ _
      ≤ _ := hbound'
    _ ≤ Game.advantage rF randF + Game.advantage rT randT +
          ((((params n).threshold - 1 : ℕ) : ℝ≥0) / 2 ^ n +
           (((params n).threshold - 1 : ℕ) : ℝ≥0) / 2 ^ n) :=
        add_le_add le_rfl (add_le_add h1 h2)
    _ = _ := by ring

private theorem polynomiallyBounded_of_unary {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) : PolynomiallyBounded f := by
  obtain ⟨c, d, hce⟩ := hf.polyBounded_length.exists_le
  exact polynomiallyBounded_iff_le.mpr ⟨c, d, fun n => by
    simpa [encUnary_apply, List.length_replicate] using hce n⟩

/-- **Ideal-exponent threshold ElGamal IND-CPA security under `DDH`** over an arbitrary setup law
`setup : ℕ → PMF F.Desc` and polynomial-time `(params, corrupt)` with at most `threshold - 1`
corruptions. -/
theorem negligible_thresholdElGamalCPAGameOn_of_ddh {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hDDH : F.DDH setup)
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hsound : AdmitsThresholdGroupElementsOn F setup encodeMsg valid)
    (hpValid : ∀ n, ∀ d ∈ (setup n).support, (params n).Valid F d)
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1)
    {adversary : Encryption.AdversaryOf Msg} (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) :
    Negligible fun n =>
      Game.advantage
        (thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary false n)
        (thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary true n) := by
  have h0 := hDDH _ (isPPT_thresholdToDDHDistinguisher hp hc hvalid hencMsg hA false)
  have h1 := hDDH _ (isPPT_thresholdToDDHDistinguisher hp hc hvalid hencMsg hA true)
  have hpb := polynomiallyBounded_of_unary (ComputableInPolyTime.unary_sub'
    (encThresholdParams_threshold_polyTime hp) (ComputableInPolyTime.const 1))
  have herr : Negligible fun n => 2 * ((((params n).threshold - 1 : ℕ) : ℝ≥0) / 2 ^ n) :=
    hpb.negligible_div_two_pow.const_mul 2
  negligible using fun n =>
    advantage_thresholdElGamalCPAGameOn_le F valid encodeMsg setup params corrupt adversary n
      (hpValid n) (hnodup n) (hbound n) (hle n) hsound

private theorem foldl_horner_mod (q x : ℕ) :
    ∀ (l : List ℕ) (acc : ℕ),
      (l.map (· % q)).foldl (fun a c => (c + x * a) % q) acc =
        l.foldl (fun a c => (c + x * a) % q) acc
  | [], _ => rfl
  | c :: l, acc => by
    have hstep : (c % q + x * acc) % q = (c + x * acc) % q := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, hstep]
    exact foldl_horner_mod q x l _

private theorem dealKeySharesWord_congr_mod (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (a₀ : ℕ) (cs : List ℕ) :
    dealKeySharesWord F d params (a₀ :: cs) =
      dealKeySharesWord F d params (a₀ % F.order d :: cs.map (· % F.order d)) := by
  have heval (x : ℕ) :
      evalPolyMod (F.order d) (a₀ :: cs) x =
        evalPolyMod (F.order d) (a₀ % F.order d :: cs.map (· % F.order d)) x := by
    unfold evalPolyMod
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← List.map_reverse,
      foldl_horner_mod]
    simp [Nat.add_mod]
  have hsh :
      ((List.range params.numParties).map (· + 1)).map
        (fun p => (⟨p, evalPolyMod (F.order d) (a₀ :: cs) p⟩ : PartyShare)) =
      ((List.range params.numParties).map (· + 1)).map
        (fun p => (⟨p, evalPolyMod (F.order d)
          (a₀ % F.order d :: cs.map (· % F.order d)) p⟩ : PartyShare)) := by
    refine List.map_congr_left fun p _ => ?_
    simp [heval p]
  simp only [dealKeySharesWord, hsh, List.headD_cons, F.encodeElGamalPublicKey_eq_encode,
    ZMod.natCast_mod]

private theorem dealKeySharesWord_ofFn_cons (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) {m : ℕ} (a₀ : ℕ) (cs : Fin m → ℕ) :
    dealKeySharesWord F d params (List.ofFn (@Fin.cons m (fun _ => ℕ) a₀ cs)) =
      dealKeySharesWord F d params
        ((a₀ : ZMod (F.order d)).val ::
          (List.ofFn fun j : Fin m => (cs j : ZMod (F.order d))).map ZMod.val) := by
  rw [List.ofFn_succ, dealKeySharesWord_congr_mod]
  symm
  rw [dealKeySharesWord_congr_mod]
  simp only [List.map_ofFn, Function.comp_def, ZMod.val_natCast, Fin.cons_zero, Fin.cons_succ,
    Nat.mod_mod]

/-- The strict-PPT experiment `Encryption.gameOn` for
`(thresholdElGamalKeyGenProb, thresholdElGamalEncryptProb)` is within statistical distance
`((params n).threshold + 1) / 2 ^ n` of the ideal-exponent game `thresholdElGamalCPAGameOn`. -/
theorem advantage_gameOn_thresholdElGamal_le_ideal (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (hvalid : (params n).Valid F (d n)) :
    Game.advantage
      (ProbComp.eval
        (gameOn valid (thresholdElGamalKeyGenProb F d params corrupt)
          (thresholdElGamalEncryptProb F encodeMsg d) adversary bit n))
      (thresholdElGamalCPAGameOn F valid encodeMsg (fun m => PMF.pure (d m)) params corrupt
        adversary bit n) ≤
      (((params n).threshold + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
  have ht1 : 1 ≤ (params n).threshold := hvalid.1
  let m := (params n).threshold - 1
  have hm : (params n).threshold = m + 1 := (Nat.sub_add_cancel ht1).symm
  have hm2 : (params n).threshold + 1 = m + 2 := by omega
  let K (v : Fin (m + 2) → ZMod (F.order (d n))) : Game :=
    let β := v 0
    let α := v (Fin.succ 0)
    let r : Fin m → ZMod (F.order (d n)) := fun j => v j.succ.succ
    let coeffs := α.val :: (List.ofFn r).map ZMod.val
    let bundle := dealKeySharesWord F (d n) (params n) coeffs
    let view : AdversaryView F.Desc :=
      ⟨bundle.publicKey, corruptPartyShares bundle.shares (corrupt n)⟩
    let viewWord := encAdversaryView F.Desc F.encDesc view
    (ProbComp.eval (adversary.choose n viewWord)).bind fun choice =>
      if valid n viewWord (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
        let msg := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
        let ct : Ciphertext := ⟨F.encode (d n) (β • F.generator (d n)),
          F.add (d n, F.encode (d n) ((α * β) • F.generator (d n)), encodeMsg (d n) msg)⟩
        ProbComp.eval (adversary.guess n choice.2 (encCiphertext ct))
      else
        PMF.pure false
  rw [hm2]
  refine le_of_eq_of_le (congrArg₂ Game.advantage ?_ ?_)
    (F.advantage_bind_iid_sampleExp_le n (d n) (m + 2) K)
  · conv_lhs =>
      simp only [gameOn, thresholdElGamalKeyGenProb, thresholdKeyGenWord, hm,
        thresholdElGamalEncryptProb, pmf_norm, ProbComp.eval_replicate_iid,
        extractJointKeyWord_encAdversaryView]
      rw [PMF.iid]
      simp only [pmf_norm, PMF.bind_map, dealKeySharesWord_ofFn_cons]
    conv_rhs =>
      rw [PMF.iid, PMF.iid]
      simp only [pmf_norm, PMF.bind_map, Function.comp_def, K, Fin.cons_zero, Fin.cons_succ]
      rw [PMF.bind_comm]
    congr 1
    funext a₀
    pmf_swap with cs choice
    split_ifs <;> first
      | exact (PMF.bind_const _ _).symm
      | (simp only [pmf_norm]
         refine Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
         simp only [dealKeySharesWord, List.headD_cons,
           PrimeOrderGroupFamily.encodeElGamalPublicKey_eq_encode,
           PrimeOrderGroupFamily.encodeElGamalEncrypt, PrimeOrderGroupFamily.encRand,
           PrimeOrderGroupFamily.encPk, PrimeOrderGroupFamily.encMsg,
           PrimeOrderGroupFamily.smul_encode, ZMod.natCast_zmod_val, smul_smul]
         rw [mul_comm (b : ZMod (F.order (d n))) (a₀ : ZMod (F.order (d n)))])
  · conv_rhs =>
      rw [PMF.iid, PMF.iid]
      simp only [pmf_norm, PMF.bind_map, Function.comp_def, K, Fin.cons_zero, Fin.cons_succ]
      rw [PMF.bind_comm]
    simp only [thresholdElGamalCPAGameOn, pmf_norm, ← PMF.iid_uniformOfFintype]
    congr 1
    funext α
    pmf_swap with r choice
    split_ifs <;> first | rfl | exact (PMF.bind_const _ _).symm

end Cslib.Crypto.ThresholdElGamal

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Probability Turing.MultiTapeTM Cslib.Crypto.Encryption
open Cslib.Crypto.ThresholdElGamal
open scoped NNReal

/-- **Computational static-corruption `(t, n)` threshold ElGamal IND-CPA security under `DDH`**:
for any polynomial-time group description schedule `d`, polynomial-time parameters `params`,
polynomial-time corrupt coalition `corrupt` with `(corrupt n).Nodup`, entries `< numParties`, and
`(corrupt n).length ≤ threshold - 1`, polynomial-time `encodeMsg`, and polynomial-time `valid`
admitting only group elements on `d n`, `(thresholdElGamalKeyGenProb, thresholdElGamalEncryptProb)`
satisfies `Encryption.INDCPAOn valid encMsg` whenever `F.DDH (fun n => PMF.pure (d n))` holds. -/
theorem DDH.indcpaOn_thresholdElGamal {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : AdmitsThresholdGroupElementsOn F (fun n => PMF.pure (d n)) encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hpValid : ∀ n, (params n).Valid F (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    INDCPAOn valid encMsg
      (thresholdElGamalKeyGenProb F d params corrupt)
      (thresholdElGamalEncryptProb F encodeMsg d) := by
  intro adversary hA
  have hmid := negligible_thresholdElGamalCPAGameOn_of_ddh hDDH hp hc hvalid hencMsg hsound
    (fun n _ hd => by rw [PMF.mem_support_pure_iff] at hd; subst hd; exact hpValid n)
    hnodup hbound hle hA
  have hpb := polynomiallyBounded_of_unary (ComputableInPolyTime.unary_add'
    (encThresholdParams_threshold_polyTime hp) (ComputableInPolyTime.const 1))
  have herr := hpb.negligible_div_two_pow
  negligible using fun n => Game.advantage_four_hop_le
    (advantage_gameOn_thresholdElGamal_le_ideal F valid encodeMsg d params corrupt adversary false
      n (hpValid n))
    (advantage_gameOn_thresholdElGamal_le_ideal F valid encodeMsg d params corrupt adversary true
      n (hpValid n))

/-- **Bit-message specialization of `DDH.indcpaOn_thresholdElGamal`** (`Encryption.INDCPA` using
`F.encodeBit`). -/
theorem DDH.indcpa_thresholdElGamalBit {F : PrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hpValid : ∀ n, (params n).Valid F (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    INDCPA
      (thresholdElGamalKeyGenProb F d params corrupt)
      (thresholdElGamalEncryptProb F F.encodeBit d) :=
  hDDH.indcpaOn_thresholdElGamal hp hc (ComputableInPolyTime.const true)
    (admitsThresholdGroupElementsOn_encodeBit F _) F.computableInPolyTime_encodeBit
    hpValid hnodup hbound hle

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.ThresholdElGamal

open Cslib.Probability Turing.MultiTapeTM Cslib.Crypto.Encryption
open Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal NNReal

/-! ## Threshold corruption break boundary and fixed-group non-vacuity -/

/-- Explicit uniform strict-PPT adversary that decrypts challenge ciphertexts using `corruptShares`
via `partialDecryptWord` and `thresholdDecryptWord`. -/
@[expose] def corruptCoalitionBitAdversary (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) : Encryption.Adversary where
  choose _ viewWord := pure ((false, true), viewWord)
  guess n viewWord ctWord :=
    let corruptShares := decodePartyShares (dropDelimited viewWord)
    let ct : Ciphertext := ⟨undelimit ctWord, dropDelimited ctWord⟩
    let dShares := corruptShares.map fun sh =>
      partialDecryptWord F.toPrimeOrderGroupFamily (d n) sh ct
    let decWord := thresholdDecryptWord F (d n) dShares ct
    pure (decWord == F.toPrimeOrderGroupFamily.encodeBit (d n) true)

/-- `corruptCoalitionBitAdversary` is uniform strict PPT whenever `d` is polynomial-time. -/
theorem isPPT_corruptCoalitionBitAdversary (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (corruptCoalitionBitAdversary F d).IsPPT where
  choose := ((ComputableInPolyTime.const (false, true)).prod (by fun_prop)).isPPTOn
  guess := by
    have hd' : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => d p.1)
        encGuessInput F.encDesc := hd.comp (by fun_prop)
    have hcs : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => decodePartyShares (dropDelimited p.2.1))
        encGuessInput (encList encPartyShare) :=
      computableInPolyTime_decodePartyShares.comp
        (ComputableInPolyTime.dropDelimited.comp (by fun_prop))
    have hct : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          (⟨undelimit p.2.2, dropDelimited p.2.2⟩ : Ciphertext))
        encGuessInput encCiphertext :=
      ComputableInPolyTime.of_enc_eq
        ((by fun_prop : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
          undelimit p.2.2) encGuessInput encBits).prod (by fun_prop)) fun _ => rfl
    let Ep := encProd F.encDesc encCiphertext
    have hstep : ComputableInPolyTime
        (fun q : (F.Desc × Ciphertext) × PartyShare =>
          partialDecryptWord F.toPrimeOrderGroupFamily q.1.1 q.2 q.1.2)
        (encProd Ep encPartyShare) encDecryptionShare :=
      computableInPolyTime_partialDecryptWord F.toPrimeOrderGroupFamily
        ((ComputableInPolyTime.fst F.encDesc encCiphertext).comp
          (ComputableInPolyTime.fst Ep encPartyShare))
        (ComputableInPolyTime.snd Ep encPartyShare)
        ((ComputableInPolyTime.snd F.encDesc encCiphertext).comp
          (ComputableInPolyTime.fst Ep encPartyShare))
    have hdShares : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          (decodePartyShares (dropDelimited p.2.1)).map fun sh =>
            partialDecryptWord F.toPrimeOrderGroupFamily (d p.1) sh
              ⟨undelimit p.2.2, dropDelimited p.2.2⟩)
        encGuessInput (encList encDecryptionShare) :=
      ComputableInPolyTime.mapWith hstep (hd'.prod hct) hcs
    have hdec := computableInPolyTime_thresholdDecryptWord F hd' hdShares hct
    have hbit := F.toPrimeOrderGroupFamily.computableInPolyTime_encodeBit.comp
      (hd'.prod (ComputableInPolyTime.const true))
    exact (ComputableInPolyTime.beq hdec hbit).isPPTOn

private theorem thresholdDecrypt_corruptThreshold_eq_bit (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    (corrupt : List ℕ) (hnodup : corrupt.Nodup)
    (hbound : ∀ i ∈ corrupt, i < params.numParties) (hge : params.threshold ≤ corrupt.length)
    (coeffs : List ℕ) (hlen : coeffs.length = params.threshold) (b : Bool) (β : ℕ) :
    let bundle := dealKeySharesWord F.toPrimeOrderGroupFamily d params coeffs
    let ctWord := F.toPrimeOrderGroupFamily.encodeElGamalEncrypt
      (d, bundle.publicKey.jointKey, F.toPrimeOrderGroupFamily.encodeBit d b, β)
    let ct : Ciphertext := ⟨ctWord.1, ctWord.2⟩
    let dShares := (corruptPartyShares bundle.shares corrupt).map fun sh =>
      partialDecryptWord F.toPrimeOrderGroupFamily d sh ct
    thresholdDecryptWord F d dShares ct = F.toPrimeOrderGroupFamily.encodeBit d b := by
  intro bundle ctWord ct dShares
  have ht1 : 1 ≤ params.threshold := h.1
  have hc_ne : coeffs ≠ [] := by
    intro hempty; simp [hempty] at hlen; omega
  rcases List.exists_cons_of_ne_nil hc_ne with ⟨sk, rList, rfl⟩
  have hrl : rList.length = params.threshold - 1 := by simp at hlen; omega
  let P := params.shamirParams F.toPrimeOrderGroupFamily d h
  let r : Shamir.Randomness P := fun j =>
    (rList[j.val]'(by
      dsimp only [P, ThresholdParams.shamirParams] at j; exact lt_of_lt_of_eq j.isLt hrl.symm) :
      ZMod (F.order d))
  let skZ : ZMod (F.order d) := (sk : ZMod (F.order d))
  let sList : List (Fin params.numParties) :=
    corrupt.attach.map fun ⟨i, hi⟩ => ⟨i, hbound i hi⟩
  have hs : sList.Nodup :=
    (List.nodup_attach.mpr hnodup).map_on fun _ _ _ _ hab => Subtype.ext (Fin.mk.inj hab)
  have hlenS : params.threshold ≤ sList.length := by simpa [sList] using hge
  let βZ : ZMod (F.order d) := (β : ZMod (F.order d))
  let m := F.toPrimeOrderGroupFamily.bitElement d b
  have hct_eq : ct =
      ⟨F.encode d (βZ • F.generator d), F.encode d (βZ • (skZ • F.generator d) + m)⟩ := by
    have hpk : bundle.publicKey.jointKey = F.encode d (skZ • F.generator d) := by
      simp [bundle, dealKeySharesWord, PrimeOrderGroupFamily.encodeElGamalPublicKey_eq_encode, skZ]
    have hm : F.toPrimeOrderGroupFamily.encodeBit d b = F.encode d m :=
      PrimeOrderGroupFamily.encodeBit_eq_encode_bitElement _ d b
    simp only [ct, ctWord, hpk, hm, PrimeOrderGroupFamily.encodeElGamalEncrypt_encode,
      PrimeOrderGroupFamily.elGamalEncrypt, ElGamal.encrypt, smul_smul, mul_comm βZ skZ, βZ, skZ]
  have hd_eq :
      dShares = sList.map fun i =>
        (⟨i.val + 1, F.encode d
          (Protocols.SecretSharing.ThresholdElGamal.partialDecrypt (Shamir.share P r skZ i)
            (βZ • F.generator d, βZ • (skZ • F.generator d) + m))⟩ : DecryptionShare) := by
    dsimp only [dShares]
    simp_rw [hct_eq]
    apply List.ext_getElem (by simp [corruptPartyShares, sList])
    intro k hk1 _
    have hk : k < corrupt.length := by simpa [corruptPartyShares] using hk1
    have hlt : corrupt[k] < params.numParties := hbound _ (List.getElem_mem hk)
    have hsh_len : bundle.shares.length = params.numParties := by simp [bundle, dealKeySharesWord]
    have hcast :
        ((evalPolyMod (F.order d) (sk :: rList) (corrupt[k] + 1) : ℕ) : ZMod (F.order d)) =
          Shamir.share P r skZ ⟨corrupt[k], hlt⟩ :=
      evalPolyMod_cast_eq_share F.toPrimeOrderGroupFamily d params h sk rList hrl ⟨corrupt[k], hlt⟩
    simp only [corruptPartyShares, sList, List.getElem_map, List.getElem_attach]
    rw [List.getD_eq_getElem _ _ (hsh_len ▸ hlt)]
    simp only [bundle, dealKeySharesWord, List.getElem_map, List.getElem_range,
      partialDecryptWord_encode]
    congr 1
    simp only [Protocols.SecretSharing.ThresholdElGamal.partialDecrypt, hcast]
  rw [hd_eq, hct_eq,
    thresholdDecryptWord_smul F d params h r skZ m βZ hs hlenS,
    ← F.toPrimeOrderGroupFamily.encodeBit_eq_encode_bitElement]

/-- **Threshold break boundary**: whenever `corrupt n` contains at least `(params n).threshold`
distinct valid party indices, `corruptCoalitionBitAdversary` distinguishes bit `false` from bit
`true` with advantage `1` at every security parameter, refuting `Encryption.INDCPA`. -/
theorem not_thresholdINDCPA_corruptThreshold (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hvalid : ∀ n, (params n).Valid F.toPrimeOrderGroupFamily (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hge : ∀ n, (params n).threshold ≤ (corrupt n).length) :
    ¬ Encryption.INDCPA
      (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
      (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily
        F.toPrimeOrderGroupFamily.encodeBit d) := by
  intro hsec
  have hneg := hsec (corruptCoalitionBitAdversary F d) (isPPT_corruptCoalitionBitAdversary F hd)
  have hadv (n : ℕ) :
      Game.advantage
        (ProbComp.eval (gameOn (fun _ _ _ _ => true)
          (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
          (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily
            F.toPrimeOrderGroupFamily.encodeBit d)
          (corruptCoalitionBitAdversary F d) false n))
        (ProbComp.eval (gameOn (fun _ _ _ _ => true)
          (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
          (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily
            F.toPrimeOrderGroupFamily.encodeBit d)
          (corruptCoalitionBitAdversary F d) true n)) = 1 := by
    have hside (b : Bool) :
        ProbComp.eval (gameOn (fun _ _ _ _ => true)
          (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
          (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily
            F.toPrimeOrderGroupFamily.encodeBit d)
          (corruptCoalitionBitAdversary F d) b n) = PMF.pure b := by
      simp only [gameOn, corruptCoalitionBitAdversary, ChoiceOut.msg₀, ChoiceOut.msg₁,
        ChoiceOut.msgs, ite_true, pmf_norm]
      rw [← PMF.bind_const _ (PMF.pure b)]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
      supp_cases hkeys [thresholdElGamalKeyGenProb, thresholdKeyGenWord] with
        ⟨_, ⟨coeffs, hrep, rfl⟩, rfl⟩
      rw [ProbComp.mem_support_replicate_iff] at hrep
      have hdec := thresholdDecrypt_corruptThreshold_eq_bit F (d n) (params n) (hvalid n)
        (corrupt n) (hnodup n) (hbound n) (hge n) coeffs hrep.1 b
      simp only [thresholdElGamalEncryptProb, extractJointKeyWord_encAdversaryView, pmf_norm]
      simp only [encAdversaryView_apply, encProd_apply, dropDelimited_delimit_append,
        decodePartyShares_encList, encCiphertext_apply, undelimit_delimit_append, encBits_apply]
      rw [← PMF.bind_const _ (PMF.pure b)]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun β _ => ?_
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hres := hdec β
        dsimp only at hres
        rw [hres, beq_false_of_ne]
        simp only [PrimeOrderGroupFamily.encodeBit_eq_encode_bitElement]
        intro heq
        exact Bool.false_ne_true
          (F.toPrimeOrderGroupFamily.bitElement_injective (d n)
            (F.toPrimeOrderGroupFamily.encode_injective (d n) heq))
      · simp only [↓reduceIte]
        have hres := hdec β
        dsimp only at hres
        rw [hres, beq_self_eq_true]
    rw [hside false, hside true, Game.advantage_comm, Game.advantage_pure_false]
    simp [Game.succProbability]
  simp_rw [hadv] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Fixed-group non-vacuity adversary: ignores shares, selects `(false, true)`, saves `jointKey`,
and checks whether `jointKey = encode 0` and the ciphertext body equals `encodeBit true`. -/
@[expose] def zeroSecretBitAdversary (F : PrimeOrderGroupFamily) (d₀ : F.Desc) :
    Encryption.Adversary where
  choose _ viewWord := pure ((false, true), extractJointKeyWord viewWord)
  guess _ jointKeyWord ctWord :=
    pure ((jointKeyWord == F.encode d₀ 0) && (dropDelimited ctWord == F.encodeBit d₀ true))

/-- `zeroSecretBitAdversary` is uniform strict PPT. -/
theorem isPPT_zeroSecretBitAdversary (F : PrimeOrderGroupFamily) (d₀ : F.Desc) :
    (zeroSecretBitAdversary F d₀).IsPPT where
  choose := ((ComputableInPolyTime.const (false, true)).prod
    (computableInPolyTime_extractJointKeyWord.comp (by fun_prop))).isPPTOn
  guess := by
    have h1 : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => p.2.1 == F.encode d₀ 0)
        encGuessInput encBool :=
      ComputableInPolyTime.beq (by fun_prop) (ComputableInPolyTime.const _)
    have h2 : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => dropDelimited p.2.2 == F.encodeBit d₀ true)
        encGuessInput encBool :=
      ComputableInPolyTime.beq (ComputableInPolyTime.dropDelimited.comp (by fun_prop))
        (ComputableInPolyTime.const _)
    exact (ComputableInPolyTime.bool_and.comp (h1.prod h2)).isPPTOn

private theorem eval_game_zeroSecret_false (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (params₀ : ThresholdParams) (corrupt₀ : List ℕ) (n : ℕ) :
    ProbComp.eval (gameOn (fun _ _ _ _ => true)
      (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
      (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
      (zeroSecretBitAdversary F d₀) false n) = PMF.pure false := by
  simp only [gameOn, zeroSecretBitAdversary, ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.msgs,
    ite_true, pmf_norm]
  rw [← PMF.bind_const _ (PMF.pure false)]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  supp_cases hkeys [thresholdElGamalKeyGenProb, thresholdKeyGenWord] with ⟨_, ⟨coeffs, _, rfl⟩, rfl⟩
  simp only [thresholdElGamalEncryptProb, extractJointKeyWord_encAdversaryView, pmf_norm,
    encCiphertext_apply, encProd_apply, dropDelimited_delimit_append]
  rw [← PMF.bind_const _ (PMF.pure false)]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun β _ => ?_
  simp only [dealKeySharesWord, PrimeOrderGroupFamily.encodeElGamalPublicKey_eq_encode,
    PrimeOrderGroupFamily.encodeBit_eq_encode_bitElement,
    PrimeOrderGroupFamily.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
    ElGamal.encrypt, encBits_apply, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : (coeffs.headD 0 : ZMod (F.order d₀)) • F.generator d₀ = 0
  · have hne :
        (F.encode d₀ ((β : ZMod (F.order d₀)) • (coeffs.headD 0 : ZMod (F.order d₀)) •
          F.generator d₀ + F.bitElement d₀ false) == F.encode d₀ (F.bitElement d₀ true)) =
          false := by
      rw [h0, smul_zero, zero_add]
      exact beq_false_of_ne fun he => Bool.false_ne_true
        (F.bitElement_injective d₀ (F.encode_injective d₀ he))
    rw [hne, Bool.and_false]
  · have hne :
        (F.encode d₀ ((coeffs.headD 0 : ZMod (F.order d₀)) • F.generator d₀) ==
          F.encode d₀ 0) = false :=
      beq_false_of_ne ((F.encode_injective d₀).ne h0)
    rw [hne, Bool.false_and]

private theorem eval_game_zeroSecret_true (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (params₀ : ThresholdParams) (corrupt₀ : List ℕ) (ht1 : 1 ≤ params₀.threshold) (n : ℕ) :
    ProbComp.eval (gameOn (fun _ _ _ _ => true)
      (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
      (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
      (zeroSecretBitAdversary F d₀) true n) =
      (PMF.iid (ProbComp.eval (F.sampleExp n d₀)) 1).bind fun a =>
        if (a 0 : ZMod (F.order d₀)) = 0 then PMF.pure true else PMF.pure false := by
  let m := params₀.threshold - 1
  have hm : params₀.threshold = m + 1 := (Nat.sub_add_cancel ht1).symm
  simp only [gameOn, thresholdElGamalKeyGenProb, thresholdKeyGenWord, hm,
    thresholdElGamalEncryptProb, zeroSecretBitAdversary, ChoiceOut.msg₀, ChoiceOut.msg₁,
    ChoiceOut.msgs, pmf_norm, ProbComp.eval_replicate_iid, extractJointKeyWord_encAdversaryView,
    encCiphertext_apply, encProd_apply]
  conv_lhs =>
    enter [1]
    rw [PMF.iid]
  conv_rhs =>
    rw [PMF.iid, PMF.iid]
    simp only [PMF.pure_map, pmf_norm, Fin.cons_zero]
  simp only [pmf_norm, PMF.bind_map, Function.comp_def]
  congr 1
  funext a₀
  simp only [dealKeySharesWord, List.ofFn_succ, List.headD_cons, Fin.cons_zero,
    PrimeOrderGroupFamily.encodeElGamalPublicKey_eq_encode,
    PrimeOrderGroupFamily.encodeBit_eq_encode_bitElement,
    PrimeOrderGroupFamily.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
    ElGamal.encrypt]
  by_cases hz : (a₀ : ZMod (F.order d₀)) = 0
  · simp only [hz, zero_smul, smul_zero, zero_add, beq_self_eq_true, Bool.true_and,
      encBits_apply, dropDelimited_delimit_append, ite_true, pmf_norm, PMF.bind_const]
  · have hne :
        (F.encode d₀ ((a₀ : ZMod (F.order d₀)) • F.generator d₀) == F.encode d₀ 0) = false :=
      beq_false_of_ne ((F.encode_injective d₀).ne (smul_ne_zero hz (F.generator_ne_zero d₀)))
    simp only [hne, Bool.false_and, ite_true, hz, ite_false, pmf_norm, PMF.bind_const]

private theorem zeroSecret_ideal_succProbability (F : PrimeOrderGroupFamily) (d₀ : F.Desc) :
    Game.succProbability
        ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d₀))) 1).bind fun a =>
          if a 0 = 0 then PMF.pure true else PMF.pure false) =
      (F.order d₀ : ℝ≥0)⁻¹ := by
  let idealZ : Game := (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d₀))) 1).bind fun a =>
    if a 0 = 0 then PMF.pure true else PMF.pure false
  have h0 := PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod (F.order d₀))
  rw [ZMod.card] at h0
  rw [Game.succProbability, ← ENNReal.coe_inj,
    ENNReal.coe_toNNReal (idealZ.apply_ne_top _),
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr (F.prime_order d₀).ne_zero),
    ENNReal.coe_natCast, ← h0]
  simp only [idealZ, PMF.iid, PMF.pure_map, pmf_norm, Fin.cons_zero]
  refine congrArg (fun f => (PMF.uniformOfFintype (ZMod (F.order d₀))).bind f true)
    (funext fun x => ?_)
  by_cases hx : x = 0 <;> simp [hx, Ne.symm]

private theorem inv_sub_two_pow_le_zeroSecret_advantage (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (params₀ : ThresholdParams) (corrupt₀ : List ℕ) (ht1 : 1 ≤ params₀.threshold) (n : ℕ) :
    (F.order d₀ : ℝ)⁻¹ - 1 / (2 ^ n : ℝ) ≤
      Game.advantage
        (ProbComp.eval (gameOn (fun _ _ _ _ => true)
          (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
          (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
          (zeroSecretBitAdversary F d₀) false n))
        (ProbComp.eval (gameOn (fun _ _ _ _ => true)
          (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
          (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
          (zeroSecretBitAdversary F d₀) true n)) := by
  let idealZ : Game := (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d₀))) 1).bind fun a =>
    if a 0 = 0 then PMF.pure true else PMF.pure false
  have hdist :
      Game.advantage
        (ProbComp.eval (gameOn (fun _ _ _ _ => true)
          (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
          (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
          (zeroSecretBitAdversary F d₀) true n))
        idealZ ≤ (1 : ℝ≥0) / 2 ^ n := by
    rw [eval_game_zeroSecret_true F d₀ params₀ corrupt₀ ht1 n]
    simpa using F.advantage_bind_iid_sampleExp_le n d₀ 1
      (fun a => if a 0 = 0 then PMF.pure true else PMF.pure false)
  rw [eval_game_zeroSecret_false F d₀ params₀ corrupt₀ n, Game.advantage_comm,
    Game.advantage_pure_false]
  have hd := Game.coe_advantage _ idealZ ▸ (NNReal.coe_le_coe.mpr hdist)
  have hsp := (abs_sub_le_iff.mp hd).2
  have hpow2 : ((↑((1 : ℝ≥0) / 2 ^ n) : ℝ)) = 1 / (2 ^ n : ℝ) := by push_cast; rfl
  rw [zeroSecret_ideal_succProbability F d₀, NNReal.coe_inv, NNReal.coe_natCast, hpow2] at hsp
  linarith

/-- **Unconditional fixed-group non-vacuity**: for every prime-order group family `F`, every fixed
group description `d₀`, and any valid constant `(params₀, corrupt₀)` (even `corrupt₀ = []`),
static-corruption threshold ElGamal fails `Encryption.INDCPA` unconditionally because the secret
key is `0` modulo `F.order d₀` with non-negligible probability `≈ 1 / F.order d₀`. -/
theorem not_thresholdINDCPA_const (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (params₀ : ThresholdParams) (corrupt₀ : List ℕ) (hvalid : params₀.Valid F d₀) :
    ¬ Encryption.INDCPA
      (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
      (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀)) := by
  intro hsec
  have hneg := hsec (zeroSecretBitAdversary F d₀) (isPPT_zeroSecretBitAdversary F d₀)
  have hneg' : ∀ᶠ n : ℕ in Filter.atTop,
      (Game.advantage
        (ProbComp.eval (gameOn (fun _ _ _ _ => true)
          (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
          (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
          (zeroSecretBitAdversary F d₀) false n))
        (ProbComp.eval (gameOn (fun _ _ _ _ => true)
          (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
          (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
          (zeroSecretBitAdversary F d₀) true n)) : ℝ) < (2 * F.order d₀ : ℝ)⁻¹ :=
    (NNReal.tendsto_coe.mpr (by simpa using hneg 0)).eventually_lt_const
      (inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2)
        (Nat.cast_pos.mpr (F.prime_order d₀).pos)))
  have hpow : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) / (2 ^ n : ℝ) < (2 * F.order d₀ : ℝ)⁻¹ := by
    refine Filter.eventually_atTop.mpr ⟨2 * F.order d₀, fun n hn => ?_⟩
    have hgt : (2 * F.order d₀ : ℝ) < 2 ^ n := by
      have : 2 * F.order d₀ < 2 ^ n := lt_of_le_of_lt hn (Nat.lt_two_pow_self)
      exact_mod_cast this
    rw [one_div, inv_lt_inv₀ (pow_pos (by norm_num) _)
      (mul_pos (by norm_num) (Nat.cast_pos.mpr (F.prime_order d₀).pos))]
    exact hgt
  obtain ⟨n, hn1, hn2⟩ := (hneg'.and hpow).exists
  have h3 := inv_sub_two_pow_le_zeroSecret_advantage F d₀ params₀ corrupt₀ hvalid.1 n
  linarith [show (F.order d₀ : ℝ)⁻¹ - (2 * F.order d₀ : ℝ)⁻¹ = (2 * F.order d₀ : ℝ)⁻¹ by ring]

end Cslib.Crypto.ThresholdElGamal
