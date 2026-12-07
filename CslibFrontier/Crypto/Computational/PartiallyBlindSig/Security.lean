/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.ForkPass
public import CslibFrontier.Crypto.Computational.DiscreteLog
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.Negligible

/-!
# Security of Abe–Okamoto partially blind signatures over prime-order groups

This module establishes interactive signer witness indistinguishability, interactive two-session
partial blindness, computational ROM static-info EUF-CMA security under `DiscreteLog`, and two
sharp boundary refutations for the Abe–Okamoto CRYPTO 2000 partially blind Schnorr-OR signature
scheme over a `PrimeOrderGroupFamily`.

1. **Interactive signer witness indistinguishability (`pbsWitnessIndistIdealGame_eq`,
   `advantage_pbsWitnessIndistWordGame_le`)**: against any randomized adaptive distinguisher that
   chooses its challenge after seeing the signer's commitment, Mode `0` (knowing `sk • g = pk`)
   and Mode `1` (knowing `α • g = z`) produce identical distributions in the ideal scalar model
   (`0` advantage) and within `6 / 2 ^ n` with `pbsSampleSignerCoins`.
2. **Interactive two-session partial blindness (`pbsTwoSessionWordIdealView_false_eq_true`,
   `advantage_pbsTwoSessionWordGame_le`, `negligible_pbsTwoSessionWordGame`)**: for any shared
   canonical tag `z`, any messages `(m₀, m₁)`, any hash function `H`, and **any** stateful adaptive
   malicious word signer `PbsWordBlindSigner` (without requiring `ViewValid` from the signer or
   any efficiency bound on the signer or distinguisher), swapping `(m₀, m₁)` induces advantage `0`
   in the ideal blinding model and at most `16 / 2 ^ n` with `pbsSampleBlindingCoins`.
3. **Static-info ROM EUF-CMA under `DiscreteLog` (`pbsForkingAdversary`,
   `DiscreteLog.eufCma_pbsStaticInfoNativeROMScheme`)**: flipping an independent coin to embed the
   discrete-logarithm challenge `u` into either `pk` or `z`, every native oracle-PPT forger
   against `pbsStaticInfoNativeROMScheme` yields a strict-PPT solver `pbsForkingAdversary` losing
   a factor of `2` in `oneWayGame` extraction probability.
   **Scope:** this theorem covers unblinded static-info ROM EUF-CMA; concurrent poly-many
   interactive OMUF is strictly stronger and is broken under plain `DiscreteLog`
   by ROS attacks.
4. **Boundary refutations (`not_partialBlindness_diffTag`,
   `not_eufCma_pbsStaticInfo_const_group`)**: distinct session tags `(z₀ ≠ z₁)` allow distinguishing
   advantage `1`, and fixing a constant group description `d₀` refutes `ROMSignature.EUFCMA`.

## Main definitions

* `pbsWitnessIndistIdealGame`, `pbsWitnessIndistWordGame`: adaptive interactive witness
  indistinguishability games contrasting real-key (`sk • g = pk`) and dummy-tag (`α • g = z`)
  signer modes.
* `PbsWordBlindSigner`, `PbsWordBlindnessView`, `pbsTwoSessionWordIdealView`,
  `pbsTwoSessionDiffTagWordView`, `pbsTwoSessionWordView`, `pbsTwoSessionWordGame`:
  malicious-signer adaptive two-session partial blindness experiment in the word model.
* `pbsForkOutput`, `pbsForkingAdversary`: strict-PPT coin-flipped two-branch discrete-logarithm
  forking adversary and branch extractor.

## Main results

* `pbsWitnessIndistIdealGame_eq`, `advantage_pbsWitnessIndistWordGame_le`: exact (`0`) ideal
  interactive WI and `≤ 6 / 2 ^ n` distinguishing advantage with `pbsSampleSignerCoins`.
* `pbsTwoSessionWordIdealView_false_eq_true`, `closeTo_pbsTwoSessionWordView`,
  `advantage_pbsTwoSessionWordGame_le`, `negligible_pbsTwoSessionWordGame`: `0` ideal advantage,
  `≤ 16 / 2 ^ n` word advantage, and negligible interactive two-session partial blindness.
* `isPPTOn_pbsForkingAdversary`, `succProbability_eufCmaGame_pbsWordROMScheme_sampled_le`,
  `DiscreteLog.eufCma_pbsStaticInfoNativeROMScheme`: uniform strict-PPT forking reduction and
  static-info ROM EUF-CMA security of `pbsStaticInfoNativeROMScheme` under `DiscreteLog`.
* `not_partialBlindness_diffTag`, `not_eufCma_pbsStaticInfo_const_group`: boundary refutations for
  distinct session tags and fixed constant group descriptions.

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2 and 19.6.
* [D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and Blind
  Signatures*][PointchevalStern2000].
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
open Protocols.SigmaProtocol Protocols.ROMSignature
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Part 1a: Adaptive interactive signer witness indistinguishability -/

section WitnessIndistinguishability

private def signerMode0Word (d : F.Desc) (sk z : List Bool) (sc : PbsSignerCoinsWord) :
    PbsCommitPairWord × (List Bool → PbsSignerRespWord) :=
  (F.pbsSignerCommitWord d z sc, fun e => F.pbsSignerRespondWord d sk e sc)

private def signerMode1Word (d : F.Desc) (pk α : List Bool) (sc : PbsSignerCoinsWord) :
    PbsCommitPairWord × (List Bool → PbsSignerRespWord) :=
  let g := F.encode d (F.generator d)
  let q := F.order d
  let a := F.add (d, F.smul (d, ofBits sc.u, g), F.smul (d, ofBits sc.s, pk))
  let b := F.smul (d, ofBits sc.d, g)
  (⟨a, b⟩, fun e =>
    let dval := (ofBits e + (q - ofBits sc.s % q)) % q
    let s := (ofBits sc.d + (q - (dval * ofBits α) % q)) % q
    ⟨(ofBits sc.u % q).bits, (ofBits sc.s % q).bits, s.bits, dval.bits⟩)

private noncomputable def signerMode0IdealPair (d : F.Desc) (sk : ZMod (F.order d))
    (z : F.Carrier d) (p : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) :
    CommitPair (F.Carrier d) × (ZMod (F.order d) → SignerResp (F.order d)) :=
  let sc : SignerCoins (F.order d) := ⟨p.1, p.2.1, p.2.2⟩
  (signerCommit (F.generator d) z sc, fun e => signerRespond sk sc e)

private noncomputable def signerMode1IdealPair (d : F.Desc) (pk : F.Carrier d)
    (α : ZMod (F.order d)) (p : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) :
    CommitPair (F.Carrier d) × (ZMod (F.order d) → SignerResp (F.order d)) :=
  (⟨p.1 • F.generator d + p.2.1 • pk, p.2.2 • F.generator d⟩,
    fun e => ⟨p.1, p.2.1, p.2.2 - (e - p.2.1) * α, e - p.2.1⟩)

/-- Interactive signer witness-indistinguishability game in the ideal scalar model: Mode `false`
uses `sk` (`sk • g = pk`) and Mode `true` uses `α` (`α • g = z`), against an arbitrary adaptive
randomized distinguisher `(D₁, D₂)` choosing `e` after seeing `cm`. -/
noncomputable def pbsWitnessIndistIdealGame (d : F.Desc) (pk z : F.Carrier d)
    (sk α : ZMod (F.order d)) {St : Type}
    (D₁ : CommitPair (F.Carrier d) → PMF (ZMod (F.order d) × St))
    (D₂ : St → SignerResp (F.order d) → PMF Bool) (mode : Bool) : Game := do
  let p ← PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))
  let pair := if mode then signerMode1IdealPair F d pk α p else signerMode0IdealPair F d sk z p
  let query ← D₁ pair.1
  D₂ query.2 (pair.2 query.1)

/-- Word-level interactive signer witness-indistinguishability game using
`F.pbsSampleSignerCoins n d`. -/
noncomputable def pbsWitnessIndistWordGame (n : ℕ) (d : F.Desc)
    (pk z : F.Carrier d) (sk α : ZMod (F.order d)) {St : Type}
    (D₁ : PbsCommitPairWord → PMF (List Bool × St))
    (D₂ : St → PbsSignerRespWord → PMF Bool) (mode : Bool) : Game := do
  let sc ← ProbComp.eval (F.pbsSampleSignerCoins n d)
  let pair := if mode then
    signerMode1Word F d (F.encode d pk) (F.encScalar d α) sc
  else
    signerMode0Word F d (F.encScalar d sk) (F.encode d z) sc
  let query ← D₁ pair.1
  D₂ query.2 (pair.2 query.1)

private theorem signerMode0Ideal_factor (d : F.Desc) {pk z : F.Carrier d}
    {sk α : ZMod (F.order d)} (hα : α • F.generator d = z)
    {St : Type} (D₁ : CommitPair (F.Carrier d) → PMF (ZMod (F.order d) × St))
    (D₂ : St → SignerResp (F.order d) → PMF Bool) :
    F.pbsWitnessIndistIdealGame d pk z sk α D₁ D₂ false =
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun ab =>
        (D₁ ⟨ab.1 • F.generator d, ab.2 • F.generator d⟩).bind fun q =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun dv =>
            D₂ q.2 ⟨ab.1 - (q.1 - dv) * sk, q.1 - dv, ab.2 - dv * α, dv⟩ := by
  let e : (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) ≃
      ((ZMod (F.order d) × ZMod (F.order d)) × ZMod (F.order d)) :=
    { toFun := fun ⟨u, s, dv⟩ => ((u, s + dv * α), dv)
      invFun := fun ⟨⟨u, b⟩, dv⟩ => (u, b - dv * α, dv)
      left_inv := fun ⟨u, s, dv⟩ => by simp
      right_inv := fun ⟨⟨u, b⟩, dv⟩ => by simp }
  unfold pbsWitnessIndistIdealGame
  simp only [Bool.false_eq_true, ite_false, PMF.monad_bind_eq_bind]
  rw [← PMF.uniformOfFintype_map_equiv e.symm, PMF.bind_map, ← PMF.uniformOfFintype_prod,
    PMF.bind_bind]
  refine congrArg _ (funext fun ab => ?_)
  rw [PMF.bind_map]
  have hcm : ∀ dv, (signerMode0IdealPair F d sk z (e.symm (ab, dv))).1 =
      ⟨ab.1 • F.generator d, ab.2 • F.generator d⟩ := fun dv => by
    simp only [signerMode0IdealPair, signerCommit, e, Equiv.coe_fn_symm_mk]
    ext
    · simp
    · simp only [← hα]; module
  simp only [Function.comp_def, hcm]
  rw [PMF.bind_comm]
  simp only [signerMode0IdealPair, signerRespond, e, Equiv.coe_fn_symm_mk]

private theorem signerMode1Ideal_factor (d : F.Desc) {pk z : F.Carrier d}
    {sk α : ZMod (F.order d)} (hsk : sk • F.generator d = pk)
    {St : Type} (D₁ : CommitPair (F.Carrier d) → PMF (ZMod (F.order d) × St))
    (D₂ : St → SignerResp (F.order d) → PMF Bool) :
    F.pbsWitnessIndistIdealGame d pk z sk α D₁ D₂ true =
      (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun ab =>
        (D₁ ⟨ab.1 • F.generator d, ab.2 • F.generator d⟩).bind fun q =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun dv =>
            D₂ q.2 ⟨ab.1 - (q.1 - dv) * sk, q.1 - dv, ab.2 - dv * α, dv⟩ := by
  let e : (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) ≃
      ((ZMod (F.order d) × ZMod (F.order d)) × ZMod (F.order d)) :=
    { toFun := fun ⟨u₁, c₁, dv₁⟩ => ((u₁ + c₁ * sk, dv₁), c₁)
      invFun := fun ⟨⟨a, b⟩, c₁⟩ => (a - c₁ * sk, c₁, b)
      left_inv := fun ⟨u₁, c₁, dv₁⟩ => by simp
      right_inv := fun ⟨⟨a, b⟩, c₁⟩ => by simp }
  unfold pbsWitnessIndistIdealGame
  simp only [ite_true, PMF.monad_bind_eq_bind]
  rw [← PMF.uniformOfFintype_map_equiv e.symm, PMF.bind_map, ← PMF.uniformOfFintype_prod,
    PMF.bind_bind]
  refine congrArg _ (funext fun ab => ?_)
  rw [PMF.bind_map]
  have hcm : ∀ c₁, (signerMode1IdealPair F d pk α (e.symm (ab, c₁))).1 =
      ⟨ab.1 • F.generator d, ab.2 • F.generator d⟩ := fun c₁ => by
    simp only [signerMode1IdealPair, e, Equiv.coe_fn_symm_mk]
    ext
    · simp only [← hsk]; module
    · simp
  simp only [Function.comp_def, hcm]
  rw [PMF.bind_comm]
  simp only [signerMode1IdealPair, e, Equiv.coe_fn_symm_mk]
  refine congrArg _ (funext fun q => ?_)
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.subLeft q.1), PMF.bind_map]
  simp only [Function.comp_def, Equiv.subLeft_apply, sub_sub_cancel]

/-- **Ideal adaptive interactive signer witness indistinguishability**: Mode `0` (`sk • g = pk`)
and Mode `1` (`α • g = z`) give the exact same `Game` for every adaptive `(D₁, D₂)`. -/
theorem pbsWitnessIndistIdealGame_eq (d : F.Desc) {pk z : F.Carrier d}
    {sk α : ZMod (F.order d)} (hsk : sk • F.generator d = pk) (hα : α • F.generator d = z)
    {St : Type} (D₁ : CommitPair (F.Carrier d) → PMF (ZMod (F.order d) × St))
    (D₂ : St → SignerResp (F.order d) → PMF Bool) :
    F.pbsWitnessIndistIdealGame d pk z sk α D₁ D₂ false =
      F.pbsWitnessIndistIdealGame d pk z sk α D₁ D₂ true :=
  (signerMode0Ideal_factor F d hα D₁ D₂).trans (signerMode1Ideal_factor F d hsk D₁ D₂).symm

private theorem pbsWitnessIndistWordGame_closeTo_ideal (n : ℕ) (d : F.Desc)
    (pk z : F.Carrier d) (sk α : ZMod (F.order d)) {St : Type}
    (D₁ : PbsCommitPairWord → PMF (List Bool × St))
    (D₂ : St → PbsSignerRespWord → PMF Bool) (mode : Bool) :
    CloseTo (F.pbsWitnessIndistWordGame n d pk z sk α D₁ D₂ mode)
      (F.pbsWitnessIndistIdealGame d pk z sk α
        (fun cm => (D₁ (F.toPbsCommitPairWord d cm)).map fun q => (ofBits q.1, q.2))
        (fun st resp => D₂ st (F.toPbsSignerRespWord d resp)) mode)
      (3 / 2 ^ n : ℝ≥0) := by
  have h1 : F.pbsWitnessIndistIdealGame d pk z sk α
        (fun cm => (D₁ (F.toPbsCommitPairWord d cm)).map fun q => (ofBits q.1, q.2))
        (fun st resp => D₂ st (F.toPbsSignerRespWord d resp)) mode =
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        fun sc => F.toPbsSignerCoinsWord d ⟨sc.1, sc.2.1, sc.2.2⟩).bind fun scW =>
        let pair := if mode then signerMode1Word F d (F.encode d pk) (F.encScalar d α) scW
          else signerMode0Word F d (F.encScalar d sk) (F.encode d z) scW
        (D₁ pair.1).bind fun q => D₂ q.2 (pair.2 q.1) := by
    simp only [pbsWitnessIndistIdealGame, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun ⟨u, s, dv⟩ => ?_)
    cases mode
    · simp only [Bool.false_eq_true, ite_false, signerMode0IdealPair, signerMode0Word,
        F.pbsSignerCommitWord_encode, F.decodePbsSignerCoins_toWord]
      refine congrArg _ (funext fun (q : List Bool × St) => congrArg (D₂ q.2) ?_)
      simp only [toPbsSignerRespWord, pbsSignerRespondWord, signerRespond, toPbsSignerCoinsWord,
        encScalar, encNat_apply, Function.Embedding.coeFn_mk, ofBits_bits,
        PbsSignerRespWord.mk.injEq]
      refine ⟨congrArg Nat.bits ?_, congrArg Nat.bits ?_,
        congrArg Nat.bits (Nat.mod_eq_of_lt (ZMod.val_lt s)).symm,
        congrArg Nat.bits (Nat.mod_eq_of_lt (ZMod.val_lt dv)).symm⟩
      · rw [← ZMod.val_natCast]; refine congrArg ZMod.val ?_
        simp only [Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_mod,
          Nat.cast_mul, ZMod.natCast_zmod_val, ← sub_eq_add_neg]
      · rw [← ZMod.val_natCast]; refine congrArg ZMod.val ?_
        simp only [Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_zmod_val,
          ← sub_eq_add_neg]
    · simp only [ite_true, signerMode1IdealPair, signerMode1Word, toPbsCommitPairWord,
        toPbsSignerCoinsWord, F.smul_encode, F.add_encode, encScalar, encNat_apply,
        Function.Embedding.coeFn_mk, ofBits_bits, ZMod.natCast_zmod_val]
      refine congrArg _ (funext fun (q : List Bool × St) => congrArg (D₂ q.2) ?_)
      simp only [toPbsSignerRespWord, encScalar, encNat_apply, Function.Embedding.coeFn_mk,
        PbsSignerRespWord.mk.injEq]
      refine ⟨congrArg Nat.bits (Nat.mod_eq_of_lt (ZMod.val_lt u)).symm,
        congrArg Nat.bits (Nat.mod_eq_of_lt (ZMod.val_lt s)).symm,
        congrArg Nat.bits ?_, congrArg Nat.bits ?_⟩
      · rw [← ZMod.val_natCast]; refine congrArg ZMod.val ?_
        simp only [Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_mod,
          Nat.cast_mul, ZMod.natCast_zmod_val, ← sub_eq_add_neg]
      · rw [← ZMod.val_natCast]; refine congrArg ZMod.val ?_
        simp only [Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_zmod_val,
          ← sub_eq_add_neg]
  rw [pbsWitnessIndistWordGame, h1]
  exact (F.closeTo_pbsSampleSignerCoins n d).symm.bind_left _

/-- **Interactive signer witness indistinguishability**: Mode `0` (`sk • g = pk`) vs Mode `1`
(`α • g = z`) has distinguishing advantage at most `6 / 2 ^ n` with `pbsSampleSignerCoins`. -/
theorem advantage_pbsWitnessIndistWordGame_le (n : ℕ) (d : F.Desc)
    {pk z : F.Carrier d} {sk α : ZMod (F.order d)} (hsk : sk • F.generator d = pk)
    (hα : α • F.generator d = z) {St : Type}
    (D₁ : PbsCommitPairWord → PMF (List Bool × St))
    (D₂ : St → PbsSignerRespWord → PMF Bool) :
    Game.advantage (F.pbsWitnessIndistWordGame n d pk z sk α D₁ D₂ false)
        (F.pbsWitnessIndistWordGame n d pk z sk α D₁ D₂ true) ≤
      (6 / 2 ^ n : ℝ≥0) := by
  have hf := F.pbsWitnessIndistWordGame_closeTo_ideal n d pk z sk α D₁ D₂ false
  have ht := F.pbsWitnessIndistWordGame_closeTo_ideal n d pk z sk α D₁ D₂ true
  rw [F.pbsWitnessIndistIdealGame_eq d hsk hα] at hf
  have hsum : ((3 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((3 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((6 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]; congr 1; ring
  exact Game.closeTo_iff_advantage_le.mp (hsum ▸ hf.trans ht.symm)

end WitnessIndistinguishability

/-! ### Part 1b: Adaptive interactive two-session partial blindness -/

section PartialBlindness

/-- An arbitrary stateful randomized cheating signer engaging in two sequential blind-signing
sessions (`init` produces session-0 commitment, `resp0` responds to blinded challenge `e₀` and
picks session-1 commitment, `resp1` responds to blinded challenge `e₁` and final state). -/
structure PbsWordBlindSigner (G St₀ St₁ St₂ : Type) where
  /-- Initial commitment and state for session `0`. -/
  init : PMF (CommitPair G × St₀)
  /-- Response to session `0` challenge `e₀` together with session `1` commitment and state. -/
  resp0 : St₀ → List Bool → PMF (PbsSignerRespWord × CommitPair G × St₁)
  /-- Response to session `1` challenge `e₁` and final adversary state. -/
  resp1 : St₁ → List Bool → PMF (PbsSignerRespWord × St₂)

/-- Complete distinguisher view in the two-session partial blindness experiment: both blinded
challenges sent to the signer, the signer's final state, and canonical-order `(m₀, m₁)` output
signatures when both sessions satisfy `pbsViewValidWord` (or `none` on cheat/abort). -/
structure PbsWordBlindnessView (St₂ : Type) where
  /-- Blinded challenge sent in session `0`. -/
  chal₀ : List Bool
  /-- Blinded challenge sent in session `1`. -/
  chal₁ : List Bool
  /-- Final internal state of the malicious signer. -/
  st : St₂
  /-- Unblinded signatures `(sig_m₀, sig_m₁)` if both sessions pass `pbsViewValidWord`. -/
  sigs : Option (PbsSignatureWord × PbsSignatureWord)

private def wordBlindChallenge (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : CommitPair (F.Carrier d))
    (bc : BlindingCoins (F.order d)) : ZMod (F.order d) :=
  blindChallenge (fun a b z' m => ofBits (H (encPbsHashInput (F.toPbsCommitPairWord d ⟨a, b⟩,
    F.encode d z', m)))) (F.generator d) pk z msg cm bc

private def wordBlindChallengeWord (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : CommitPair (F.Carrier d))
    (bc : BlindingCoins (F.order d)) : List Bool :=
  (wordBlindChallenge F d pk z msg H cm bc).val.bits

private def wordUnblind (d : F.Desc) (resp : PbsSignerRespWord)
    (bc : BlindingCoins (F.order d)) : PbsSignatureWord :=
  F.toPbsSignatureWord d (unblind (F.decodePbsSignerResp d resp) bc)

private def wordViewValid (d : F.Desc) (pk z : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (e : List Bool) (resp : PbsSignerRespWord) : Bool :=
  F.pbsViewValidWord d (F.encode d pk) (F.encode d z) (F.toPbsCommitPairWord d cm) e resp

private theorem pbsBlindChallengeWord_eq_ideal (d : F.Desc) (eps : List Bool)
    (bcW : PbsBlindingCoinsWord) :
    F.pbsBlindChallengeWord d eps bcW =
      (((ofBits eps : ZMod (F.order d)) - (F.decodePbsBlindingCoins d bcW).t₂ -
        (F.decodePbsBlindingCoins d bcW).t₄).val).bits := by
  have hmod : (ofBits eps + (F.order d - ofBits bcW.t₂ % F.order d) +
      (F.order d - ofBits bcW.t₄ % F.order d)) % F.order d =
      ((ofBits eps : ZMod (F.order d)) - (F.decodePbsBlindingCoins d bcW).t₂ -
        (F.decodePbsBlindingCoins d bcW).t₄).val := by
    rw [← ZMod.val_natCast (n := F.order d)]
    congr 1
    simp [decodePbsBlindingCoins, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, ← sub_eq_add_neg]
  dsimp only [pbsBlindChallengeWord]
  rw [hmod]

/-- Ideal two-session adaptive partial blindness view using exact uniform blinding coins on
`ZMod (F.order d)`. -/
noncomputable def pbsTwoSessionWordIdealView (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) (b : Bool) :
    PMF (PbsWordBlindnessView St₂) := do
  let msg₀ := if b then m₁ else m₀
  let msg₁ := if b then m₀ else m₁
  let ⟨cm₀, st₀⟩ ← signer.init
  let bc₀ ← PMF.uniformOfFintype (BlindingCoins (F.order d))
  let e₀ := wordBlindChallengeWord F d pk z msg₀ H cm₀ bc₀
  let ⟨resp₀, cm₁, st₁⟩ ← signer.resp0 st₀ e₀
  let bc₁ ← PMF.uniformOfFintype (BlindingCoins (F.order d))
  let e₁ := wordBlindChallengeWord F d pk z msg₁ H cm₁ bc₁
  let ⟨resp₁, st₂⟩ ← signer.resp1 st₁ e₁
  let ok := wordViewValid F d pk z cm₀ e₀ resp₀ && wordViewValid F d pk z cm₁ e₁ resp₁
  let s₀ := wordUnblind F d resp₀ bc₀
  let s₁ := wordUnblind F d resp₁ bc₁
  return ⟨e₀, e₁, st₂, if ok then some (if b then (s₁, s₀) else (s₀, s₁)) else none⟩

/-- Real word-level two-session adaptive partial blindness view with explicit session tags
`(z₀, z₁)`, used to show both shared-tag blindness (`z₀ = z₁`) and the distinct-tag refutation. -/
noncomputable def pbsTwoSessionDiffTagWordView (n : ℕ) (d : F.Desc)
    (pk z₀ z₁ : F.Carrier d) (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) (b : Bool) :
    PMF (PbsWordBlindnessView St₂) := do
  let msg₀ := if b then m₁ else m₀
  let msg₁ := if b then m₀ else m₁
  let ⟨cm₀, st₀⟩ ← signer.init
  let bc₀ ← ProbComp.eval (F.pbsSampleBlindingCoins n d)
  let cm'₀ := F.pbsBlindCommitWord d (F.encode d pk) (F.encode d z₀)
    (F.toPbsCommitPairWord d cm₀) bc₀
  let e₀ := F.pbsBlindChallengeWord d (H (encPbsHashInput (cm'₀, F.encode d z₀, msg₀))) bc₀
  let ⟨resp₀, cm₁, st₁⟩ ← signer.resp0 st₀ e₀
  let bc₁ ← ProbComp.eval (F.pbsSampleBlindingCoins n d)
  let cm'₁ := F.pbsBlindCommitWord d (F.encode d pk) (F.encode d z₁)
    (F.toPbsCommitPairWord d cm₁) bc₁
  let e₁ := F.pbsBlindChallengeWord d (H (encPbsHashInput (cm'₁, F.encode d z₁, msg₁))) bc₁
  let ⟨resp₁, st₂⟩ ← signer.resp1 st₁ e₁
  let ok := F.pbsViewValidWord d (F.encode d pk) (F.encode d z₀)
      (F.toPbsCommitPairWord d cm₀) e₀ resp₀ &&
    F.pbsViewValidWord d (F.encode d pk) (F.encode d z₁)
      (F.toPbsCommitPairWord d cm₁) e₁ resp₁
  let s₀ := F.pbsUnblindWord d resp₀ bc₀
  let s₁ := F.pbsUnblindWord d resp₁ bc₁
  return ⟨e₀, e₁, st₂, if ok then some (if b then (s₁, s₀) else (s₀, s₁)) else none⟩

/-- Real word-level two-session adaptive partial blindness view on a shared tag `z`. -/
noncomputable def pbsTwoSessionWordView (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) (b : Bool) :
    PMF (PbsWordBlindnessView St₂) :=
  F.pbsTwoSessionDiffTagWordView n d pk z z m₀ m₁ H signer b

/-- Boolean partial-blindness distinguishing experiment for a distinguisher `D`. -/
noncomputable def pbsTwoSessionWordGame (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂)
    (D : PbsWordBlindnessView St₂ → Game) (b : Bool) : Game :=
  (F.pbsTwoSessionWordView n d pk z m₀ m₁ H signer b).bind D

private noncomputable def blindChallengeEquiv (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : CommitPair (F.Carrier d)) :
    BlindingCoins (F.order d) ≃
      (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) :=
  let x := Classical.choose (F.smul_generator_surjective d pk)
  have hx : x • F.generator d = pk := Classical.choose_spec (F.smul_generator_surjective d pk)
  let h : CommitPair (F.Carrier d) → ZMod (F.order d) := fun cm' =>
    ofBits (H (encPbsHashInput (F.toPbsCommitPairWord d cm', F.encode d z, msg)))
  { toFun := fun bc =>
      (bc.t₁ + x * bc.t₂, bc.t₃, bc.t₄, wordBlindChallenge F d pk z msg H cm bc)
    invFun := fun p =>
      let cm' : CommitPair (F.Carrier d) :=
        ⟨cm.a + p.1 • F.generator d, cm.b + p.2.1 • F.generator d + p.2.2.1 • z⟩
      let t₂ := h cm' - p.2.2.2 - p.2.2.1
      ⟨p.1 - x * t₂, t₂, p.2.1, p.2.2.1⟩
    left_inv := fun ⟨t₁, t₂, t₃, t₄⟩ => by
      have hcm : (⟨cm.a + (t₁ + x * t₂) • F.generator d,
          cm.b + t₃ • F.generator d + t₄ • z⟩ : CommitPair (F.Carrier d)) =
          blindCommit (F.generator d) pk z cm ⟨t₁, t₂, t₃, t₄⟩ := by
        ext
        · simp only [blindCommit, ← hx]; module
        · simp [blindCommit, add_assoc]
      have ht₂ : h ⟨cm.a + (t₁ + x * t₂) • F.generator d,
          cm.b + t₃ • F.generator d + t₄ • z⟩ -
          wordBlindChallenge F d pk z msg H cm ⟨t₁, t₂, t₃, t₄⟩ - t₄ = t₂ := by
        have hh : wordBlindChallenge F d pk z msg H cm ⟨t₁, t₂, t₃, t₄⟩ =
            h (blindCommit (F.generator d) pk z cm ⟨t₁, t₂, t₃, t₄⟩) - t₂ - t₄ := rfl
        rw [hcm, hh]
        ring
      ext <;> simp [ht₂]
    right_inv := fun ⟨u, t₃, t₄, e⟩ => by
      let cm' : CommitPair (F.Carrier d) :=
        ⟨cm.a + u • F.generator d, cm.b + t₃ • F.generator d + t₄ • z⟩
      let t₂ := h cm' - e - t₄
      have hcm : blindCommit (F.generator d) pk z cm ⟨u - x * t₂, t₂, t₃, t₄⟩ = cm' := by
        ext
        · simp only [blindCommit, cm', ← hx]; module
        · simp [blindCommit, cm', add_assoc]
      have he : wordBlindChallenge F d pk z msg H cm ⟨u - x * t₂, t₂, t₃, t₄⟩ = e := by
        change h (blindCommit (F.generator d) pk z cm ⟨u - x * t₂, t₂, t₃, t₄⟩) - t₂ - t₄ = e
        rw [hcm]
        dsimp only [t₂]
        ring
      refine Prod.ext (by simp) (Prod.ext rfl (Prod.ext rfl he)) }

private theorem card_blindingCoins (q : ℕ) [NeZero q] :
    (Fintype.card (BlindingCoins q) : ℝ≥0∞) = (q : ℝ≥0∞) ^ 4 := by
  have h : Fintype.card (BlindingCoins q) = q ^ 4 := by
    let e : BlindingCoins q ≃ (ZMod q × ZMod q × ZMod q × ZMod q) :=
      { toFun := fun bc => (bc.t₁, bc.t₂, bc.t₃, bc.t₄)
        invFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card]
    ring
  rw [h, Nat.cast_pow]

private theorem sum_wordBlindChallenge_eq (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : CommitPair (F.Carrier d))
    (e : ZMod (F.order d)) :
    ∑ bc : BlindingCoins (F.order d),
      (if wordBlindChallenge F d pk z msg H cm bc = e then
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc else 0) =
      (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  let eqv := blindChallengeEquiv F d pk z msg H cm
  have hmem : ∀ bc : BlindingCoins (F.order d),
      wordBlindChallenge F d pk z msg H cm bc = (eqv bc).2.2.2 := fun _ => rfl
  rw [Fintype.sum_equiv eqv _ (fun p => if p.2.2.2 = e then
      ((Fintype.card (BlindingCoins (F.order d)) : ℝ≥0∞))⁻¹ else 0) (fun bc => by
    simp [PMF.uniformOfFintype_apply, hmem])]
  simp only [Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, card_blindingCoins]
  have hq : (F.order d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  have hqtop : (F.order d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← mul_assoc, ← mul_assoc,
    show (F.order d : ℝ≥0∞) ^ 4 = (F.order d : ℝ≥0∞) ^ 3 * (F.order d : ℝ≥0∞) by ring,
    ENNReal.mul_inv (Or.inl (pow_ne_zero 3 hq)) (Or.inl (ENNReal.pow_ne_top hqtop))]
  calc (F.order d : ℝ≥0∞) * (F.order d : ℝ≥0∞) * (F.order d : ℝ≥0∞) *
        (((F.order d : ℝ≥0∞) ^ 3)⁻¹ * (F.order d : ℝ≥0∞)⁻¹)
      = ((F.order d : ℝ≥0∞) ^ 3 * ((F.order d : ℝ≥0∞) ^ 3)⁻¹) * (F.order d : ℝ≥0∞)⁻¹ := by
        ring
    _ = 1 * (F.order d : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (pow_ne_zero 3 hq) (ENNReal.pow_ne_top hqtop)]
    _ = (F.order d : ℝ≥0∞)⁻¹ := one_mul _

private theorem verify_unblind_of_viewValid (d : F.Desc) (pk z : F.Carrier d) (msg : List Bool)
    (H : List Bool → List Bool) (cm : CommitPair (F.Carrier d)) (resp : SignerResp (F.order d))
    (bc : BlindingCoins (F.order d))
    (hv : ViewValid (F.generator d) pk z cm
      (wordBlindChallenge F d pk z msg H cm bc) resp) :
    PartiallyBlindSig.verify (fun a b z' m => ofBits (H (encPbsHashInput
      (F.toPbsCommitPairWord d ⟨a, b⟩, F.encode d z', m)))) (F.generator d) pk z msg
      (unblind resp bc) := by
  have hrec : reconCommit (F.generator d) pk z (unblind resp bc) =
      blindCommit (F.generator d) pk z cm bc := by
    ext
    · simp only [reconCommit, unblind, blindCommit, hv.commitA_eq]; module
    · simp only [reconCommit, unblind, blindCommit, hv.commitB_eq]; module
  dsimp only [PartiallyBlindSig.verify]
  rw [hrec]
  simp only [unblind]
  calc (resp.c + bc.t₂) + (resp.d + bc.t₄)
      = (resp.c + resp.d) + bc.t₂ + bc.t₄ := by ring
    _ = wordBlindChallenge F d pk z msg H cm bc + bc.t₂ + bc.t₄ := by rw [hv.chal_eq]
    _ = _ := by simp only [wordBlindChallenge, blindChallenge]; ring

private def sessionAcceptsSig (d : F.Desc) (pk z : F.Carrier d) (msg : List Bool)
    (H : List Bool → List Bool) (sig : PbsSignatureWord) : Prop :=
  F.toPbsSignatureWord d (F.decodePbsSignature d sig) = sig ∧
    verify (fun a b z' m => ofBits (H (encPbsHashInput
      (F.toPbsCommitPairWord d ⟨a, b⟩, F.encode d z', m)))) (F.generator d) pk z msg
      (F.decodePbsSignature d sig)

private theorem sum_wordBlindChallenge_unblind_eq (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : CommitPair (F.Carrier d))
    (e : ZMod (F.order d)) (resp : PbsSignerRespWord)
    (hv : wordViewValid F d pk z cm e.val.bits resp = true) (sig : PbsSignatureWord) :
    ∑ bc : BlindingCoins (F.order d),
      (if wordBlindChallenge F d pk z msg H cm bc = e ∧ wordUnblind F d resp bc = sig then
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc else 0) =
      @ite ℝ≥0∞ (sessionAcceptsSig F d pk z msg H sig) (Classical.propDecidable _)
        ((F.order d : ℝ≥0∞) ^ 4)⁻¹ 0 := by
  classical
  have hvv : ViewValid (F.generator d) pk z cm e (F.decodePbsSignerResp d resp) := by
    have h0 := (F.pbsViewValidWord_eq_true_iff d pk z cm e.val.bits resp).mp hv
    simpa [ofBits_bits, ZMod.natCast_zmod_val] using h0
  by_cases hsig : sessionAcceptsSig F d pk z msg H sig
  · simp only [hsig, ↓reduceIte]
    let sig' := F.decodePbsSignature d sig
    have hinj : ∀ bc : BlindingCoins (F.order d),
        (wordBlindChallenge F d pk z msg H cm bc = e ∧ wordUnblind F d resp bc = sig) ↔
          bc = matchBlinding (F.decodePbsSignerResp d resp) sig' := fun bc => by
      constructor
      · rintro ⟨_, h2⟩
        have h3 : unblind (F.decodePbsSignerResp d resp) bc = sig' := by
          have := congrArg (F.decodePbsSignature d) h2
          simpa only [wordUnblind, decodePbsSignature_toWord, sig'] using this
        exact eq_matchBlinding_of_unblind h3
      · rintro rfl
        exact ⟨blindChallenge_matchBlinding hvv hsig.2,
          by simp [wordUnblind, unblind_matchBlinding, sig', hsig.1]⟩
    simp only [hinj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      PMF.uniformOfFintype_apply, card_blindingCoins]
  · simp only [hsig, ↓reduceIte]
    refine Finset.sum_eq_zero fun bc _ => ite_eq_right_iff.mpr fun hc => absurd hc ?_
    rintro ⟨he, rfl⟩
    apply hsig
    refine ⟨by simp [wordUnblind, decodePbsSignature_toWord], ?_⟩
    simp only [wordUnblind, decodePbsSignature_toWord]
    exact verify_unblind_of_viewValid F d pk z msg H cm (F.decodePbsSignerResp d resp) bc
      (he ▸ hvv)

private theorem sum_wordBlindChallengeWord_eq_canonical (d : F.Desc) (pk z : F.Carrier d)
    (msg : List Bool) (H : List Bool → List Bool) (cm : CommitPair (F.Carrier d)) (c : List Bool)
    (P : BlindingCoins (F.order d) → ℝ≥0∞) :
    (∑ bc : BlindingCoins (F.order d),
      if wordBlindChallengeWord F d pk z msg H cm bc = c then P bc else 0) =
    if (ofBits c : ZMod (F.order d)).val.bits = c then
      ∑ bc : BlindingCoins (F.order d),
        if wordBlindChallenge F d pk z msg H cm bc = ofBits c then P bc else 0
    else 0 := by
  by_cases h : (ofBits c : ZMod (F.order d)).val.bits = c
  · simp only [h, ↓reduceIte]
    refine Finset.sum_congr rfl fun bc _ => ?_
    have heq : (wordBlindChallengeWord F d pk z msg H cm bc = c) ↔
        (wordBlindChallenge F d pk z msg H cm bc = ofBits c) := by
      constructor
      · intro hw
        have h1 : (wordBlindChallenge F d pk z msg H cm bc : ZMod (F.order d)) = ofBits c := by
          simpa only [wordBlindChallengeWord, ofBits_bits, ZMod.natCast_zmod_val] using
            congrArg (fun l : List Bool => (ofBits l : ZMod (F.order d))) hw
        exact h1
      · intro he; simp only [wordBlindChallengeWord, he, h]
    simp [heq]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun bc _ => ite_eq_right_iff.mpr fun hw => absurd ?_ h
    have h2 : (wordBlindChallenge F d pk z msg H cm bc : ZMod (F.order d)) = ofBits c := by
      simpa only [wordBlindChallengeWord, ofBits_bits, ZMod.natCast_zmod_val] using
        congrArg (fun l : List Bool => (ofBits l : ZMod (F.order d))) hw
    rw [← h2, ← hw]; rfl

private theorem sessionPairMass_eval (d : F.Desc) (pk z : F.Carrier d)
    (ma mb : List Bool) (H : List Bool → List Bool)
    (cm₀ cm₁ : CommitPair (F.Carrier d)) (c₀ c₁ : List Bool)
    (r₀ r₁ : PbsSignerRespWord) (sa sb : PbsSignatureWord)
    (hc₀ : (ofBits c₀ : ZMod (F.order d)).val.bits = c₀)
    (hc₁ : (ofBits c₁ : ZMod (F.order d)).val.bits = c₁)
    (hv₀ : wordViewValid F d pk z cm₀ c₀ r₀ = true)
    (hv₁ : wordViewValid F d pk z cm₁ c₁ r₁ = true) :
    (∑ bc₀ : BlindingCoins (F.order d),
      if wordBlindChallenge F d pk z ma H cm₀ bc₀ = ofBits c₀ then
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
          (∑ bc₁ : BlindingCoins (F.order d),
            if wordBlindChallenge F d pk z mb H cm₁ bc₁ = ofBits c₁ then
              (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
                (if wordUnblind F d r₀ bc₀ = sa ∧ wordUnblind F d r₁ bc₁ = sb
                 then (1 : ℝ≥0∞) else 0)
            else 0)
      else 0) =
      @ite ℝ≥0∞ (sessionAcceptsSig F d pk z ma H sa) (Classical.propDecidable _)
        ((F.order d : ℝ≥0∞) ^ 4)⁻¹ 0 *
      @ite ℝ≥0∞ (sessionAcceptsSig F d pk z mb H sb) (Classical.propDecidable _)
        ((F.order d : ℝ≥0∞) ^ 4)⁻¹ 0 := by
  have hS0 := sum_wordBlindChallenge_unblind_eq F d pk z ma H cm₀ (ofBits c₀) r₀
    (hc₀.symm ▸ hv₀) sa
  have hS1 := sum_wordBlindChallenge_unblind_eq F d pk z mb H cm₁ (ofBits c₁) r₁
    (hc₁.symm ▸ hv₁) sb
  have hrw : ∀ bc₀,
      (∑ bc₁ : BlindingCoins (F.order d),
        if wordBlindChallenge F d pk z mb H cm₁ bc₁ = ofBits c₁ then
          (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
            (if wordUnblind F d r₀ bc₀ = sa ∧ wordUnblind F d r₁ bc₁ = sb
             then (1 : ℝ≥0∞) else 0)
        else 0) =
      if wordUnblind F d r₀ bc₀ = sa then
        ∑ bc₁ : BlindingCoins (F.order d),
          if wordBlindChallenge F d pk z mb H cm₁ bc₁ = ofBits c₁ ∧
              wordUnblind F d r₁ bc₁ = sb then
            (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ else 0
      else 0 := fun bc₀ => by
    by_cases hu : wordUnblind F d r₀ bc₀ = sa
    · simp only [hu, true_and, ite_true]
      refine Finset.sum_congr rfl fun bc₁ _ => ?_
      by_cases h1 : wordBlindChallenge F d pk z mb H cm₁ bc₁ = ofBits c₁ <;>
        by_cases h2 : wordUnblind F d r₁ bc₁ = sb <;> simp [h1, h2]
    · simp [hu]
  simp_rw [hrw, hS1]
  have hrw0 :
      (∑ bc₀ : BlindingCoins (F.order d),
        if wordBlindChallenge F d pk z ma H cm₀ bc₀ = ofBits c₀ then
          (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
            (if wordUnblind F d r₀ bc₀ = sa then
              @ite ℝ≥0∞ (sessionAcceptsSig F d pk z mb H sb) (Classical.propDecidable _)
                ((F.order d : ℝ≥0∞) ^ 4)⁻¹ 0 else 0)
        else 0) =
      (∑ bc₀ : BlindingCoins (F.order d),
        if wordBlindChallenge F d pk z ma H cm₀ bc₀ = ofBits c₀ ∧
            wordUnblind F d r₀ bc₀ = sa then
          (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ else 0) *
        @ite ℝ≥0∞ (sessionAcceptsSig F d pk z mb H sb) (Classical.propDecidable _)
          ((F.order d : ℝ≥0∞) ^ 4)⁻¹ 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun bc₀ _ => ?_
    by_cases h1 : wordBlindChallenge F d pk z ma H cm₀ bc₀ = ofBits c₀ <;>
      by_cases h2 : wordUnblind F d r₀ bc₀ = sa <;> simp [h1, h2]
  rw [hrw0, hS0]

private theorem sessionPairMass_neg (d : F.Desc) (pk z : F.Carrier d)
    (ma mb : List Bool) (H : List Bool → List Bool)
    (cm₀ cm₁ : CommitPair (F.Carrier d)) (c₀ c₁ : List Bool)
    (r₀ r₁ : PbsSignerRespWord) (sigs : Option (PbsSignatureWord × PbsSignatureWord))
    (swap : Bool)
    (hok : ¬(wordViewValid F d pk z cm₀ c₀ r₀ = true ∧
      wordViewValid F d pk z cm₁ c₁ r₁ = true)) :
    (∑ bc₀ : BlindingCoins (F.order d),
      if wordBlindChallenge F d pk z ma H cm₀ bc₀ = ofBits c₀ then
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
          (∑ bc₁ : BlindingCoins (F.order d),
            if wordBlindChallenge F d pk z mb H cm₁ bc₁ = ofBits c₁ then
              (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
                (if (if wordViewValid F d pk z cm₀ c₀ r₀ && wordViewValid F d pk z cm₁ c₁ r₁
                     then some (if swap then (wordUnblind F d r₁ bc₁, wordUnblind F d r₀ bc₀)
                       else (wordUnblind F d r₀ bc₀, wordUnblind F d r₁ bc₁)) else none) = sigs
                 then (1 : ℝ≥0∞) else 0)
            else 0)
      else 0) =
    match sigs with | none => (F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹ | some _ => 0 := by
  have hnot : (wordViewValid F d pk z cm₀ c₀ r₀ && wordViewValid F d pk z cm₁ c₁ r₁) = false :=
    Bool.eq_false_iff.mpr fun h => hok (Bool.and_eq_true_iff.mp h)
  simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  cases sigs with
  | none =>
    simp only [ite_true, mul_one]; simp_rw [sum_wordBlindChallenge_eq]
    have hmul : (∑ bc₀ : BlindingCoins (F.order d),
        if wordBlindChallenge F d pk z ma H cm₀ bc₀ = ofBits c₀ then
          (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ * (F.order d : ℝ≥0∞)⁻¹
        else 0) =
        (∑ bc₀ : BlindingCoins (F.order d),
          if wordBlindChallenge F d pk z ma H cm₀ bc₀ = ofBits c₀ then
            (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ else 0) *
          (F.order d : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [hmul, sum_wordBlindChallenge_eq]
  | some _ => simp only [reduceCtorEq, ↓reduceIte, mul_zero, ite_self, Finset.sum_const_zero]

private theorem sessionPairMass_factor (d : F.Desc) (pk z : F.Carrier d)
    (ma mb : List Bool) (H : List Bool → List Bool)
    (cm₀ cm₁ : CommitPair (F.Carrier d)) (c₀ c₁ : List Bool)
    (r₀ r₁ : PbsSignerRespWord) (sigs : Option (PbsSignatureWord × PbsSignatureWord))
    (swap : Bool) :
    (∑' bc₀ : BlindingCoins (F.order d), ∑' bc₁ : BlindingCoins (F.order d),
      (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
        ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
          (if wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀ ∧
              wordBlindChallengeWord F d pk z mb H cm₁ bc₁ = c₁ ∧
              (if wordViewValid F d pk z cm₀ c₀ r₀ && wordViewValid F d pk z cm₁ c₁ r₁
               then some (if swap then (wordUnblind F d r₁ bc₁, wordUnblind F d r₀ bc₀)
                 else (wordUnblind F d r₀ bc₀, wordUnblind F d r₁ bc₁)) else none) = sigs
           then (1 : ℝ≥0∞) else 0))) =
    if (ofBits c₀ : ZMod (F.order d)).val.bits = c₀ then
      if (ofBits c₁ : ZMod (F.order d)).val.bits = c₁ then
        if wordViewValid F d pk z cm₀ c₀ r₀ = true ∧
            wordViewValid F d pk z cm₁ c₁ r₁ = true then
          match sigs with
          | none => 0
          | some (s₀, s₁) =>
            @ite ℝ≥0∞ (sessionAcceptsSig F d pk z ma H (if swap then s₁ else s₀))
              (Classical.propDecidable _) ((F.order d : ℝ≥0∞) ^ 4)⁻¹ 0 *
            @ite ℝ≥0∞ (sessionAcceptsSig F d pk z mb H (if swap then s₀ else s₁))
              (Classical.propDecidable _) ((F.order d : ℝ≥0∞) ^ 4)⁻¹ 0
        else match sigs with | none => (F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹ | some _ => 0
      else 0
    else 0 := by
  simp only [tsum_fintype]
  have hinner : ∀ bc₀,
      (∑ bc₁ : BlindingCoins (F.order d),
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
          ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
            (if wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀ ∧
                wordBlindChallengeWord F d pk z mb H cm₁ bc₁ = c₁ ∧
                (if wordViewValid F d pk z cm₀ c₀ r₀ && wordViewValid F d pk z cm₁ c₁ r₁
                 then some (if swap then (wordUnblind F d r₁ bc₁, wordUnblind F d r₀ bc₀)
                   else (wordUnblind F d r₀ bc₀, wordUnblind F d r₁ bc₁)) else none) = sigs
             then (1 : ℝ≥0∞) else 0))) =
      if wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀ then
        (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
          (∑ bc₁ : BlindingCoins (F.order d),
            if wordBlindChallengeWord F d pk z mb H cm₁ bc₁ = c₁ then
              (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
                (if (if wordViewValid F d pk z cm₀ c₀ r₀ && wordViewValid F d pk z cm₁ c₁ r₁
                     then some (if swap then (wordUnblind F d r₁ bc₁, wordUnblind F d r₀ bc₀)
                       else (wordUnblind F d r₀ bc₀, wordUnblind F d r₁ bc₁)) else none) = sigs
                 then 1 else 0)
            else 0)
      else 0 := fun bc₀ => by
    by_cases h1 : wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀
    · simp only [h1, true_and, ite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bc₁ _ => ?_
      by_cases h2 : wordBlindChallengeWord F d pk z mb H cm₁ bc₁ = c₁ <;> simp [h2]
    · simp [h1]
  simp_rw [hinner, sum_wordBlindChallengeWord_eq_canonical]
  by_cases hc₀ : (ofBits c₀ : ZMod (F.order d)).val.bits = c₀
  · by_cases hc₁ : (ofBits c₁ : ZMod (F.order d)).val.bits = c₁
    · simp only [hc₀, hc₁, ↓reduceIte]
      by_cases hok : wordViewValid F d pk z cm₀ c₀ r₀ = true ∧
          wordViewValid F d pk z cm₁ c₁ r₁ = true
      · simp only [hok.1, hok.2, Bool.and_self, and_self, ↓reduceIte]
        cases sigs with
        | none =>
          simp only [reduceCtorEq, ↓reduceIte, mul_zero, ite_self, Finset.sum_const_zero]
        | some ss =>
          obtain ⟨s₀, s₁⟩ := ss
          simp only [Option.some.injEq]
          cases swap
          · simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq]
            exact sessionPairMass_eval F d pk z ma mb H cm₀ cm₁ c₀ c₁ r₀ r₁ s₀ s₁
              hc₀ hc₁ hok.1 hok.2
          · simp only [ite_true, Prod.mk.injEq]
            simp_rw [and_comm (a := wordUnblind F d r₁ _ = s₀)]
            exact sessionPairMass_eval F d pk z ma mb H cm₀ cm₁ c₀ c₁ r₀ r₁ s₁ s₀
              hc₀ hc₁ hok.1 hok.2
      · simp only [hok, ↓reduceIte]
        exact sessionPairMass_neg F d pk z ma mb H cm₀ cm₁ c₀ c₁ r₀ r₁ sigs swap hok
    · simp only [hc₁, ↓reduceIte, mul_zero, ite_self, Finset.sum_const_zero]
  · simp only [hc₀, ↓reduceIte]

private theorem sessionPairMass_symm (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool)
    (cm₀ cm₁ : CommitPair (F.Carrier d)) (c₀ c₁ : List Bool)
    (r₀ r₁ : PbsSignerRespWord) (sigs : Option (PbsSignatureWord × PbsSignatureWord)) :
    (∑' bc₀ : BlindingCoins (F.order d), ∑' bc₁ : BlindingCoins (F.order d),
      (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
        ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
          (if wordBlindChallengeWord F d pk z m₀ H cm₀ bc₀ = c₀ ∧
              wordBlindChallengeWord F d pk z m₁ H cm₁ bc₁ = c₁ ∧
              (if wordViewValid F d pk z cm₀ c₀ r₀ && wordViewValid F d pk z cm₁ c₁ r₁
               then some (wordUnblind F d r₀ bc₀, wordUnblind F d r₁ bc₁) else none) = sigs
           then (1 : ℝ≥0∞) else 0))) =
    (∑' bc₀ : BlindingCoins (F.order d), ∑' bc₁ : BlindingCoins (F.order d),
      (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
        ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
          (if wordBlindChallengeWord F d pk z m₁ H cm₀ bc₀ = c₀ ∧
              wordBlindChallengeWord F d pk z m₀ H cm₁ bc₁ = c₁ ∧
              (if wordViewValid F d pk z cm₀ c₀ r₀ && wordViewValid F d pk z cm₁ c₁ r₁
               then some (wordUnblind F d r₁ bc₁, wordUnblind F d r₀ bc₀) else none) = sigs
           then (1 : ℝ≥0∞) else 0))) := by
  have hL := sessionPairMass_factor F d pk z m₀ m₁ H cm₀ cm₁ c₀ c₁ r₀ r₁ sigs false
  have hR := sessionPairMass_factor F d pk z m₁ m₀ H cm₀ cm₁ c₀ c₁ r₀ r₁ sigs true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hL hR
  rw [hL, hR]
  cases sigs with
  | none => rfl
  | some ss => simp [mul_comm]

private theorem tsum_wordView_reorder (d : F.Desc) (pk z : F.Carrier d)
    (ma mb : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) (cm₀ : CommitPair (F.Carrier d))
    (st₀ : St₀) (c₀ c₁ : List Bool) (st₂ : St₂)
    (sigs : Option (PbsSignatureWord × PbsSignatureWord)) (swap : Bool) :
    (∑' bc₀ : BlindingCoins (F.order d), (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
      ∑' x : PbsSignerRespWord × CommitPair (F.Carrier d) × St₁,
        signer.resp0 st₀ (wordBlindChallengeWord F d pk z ma H cm₀ bc₀) x *
          ∑' bc₁ : BlindingCoins (F.order d),
            (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
              ∑' y : PbsSignerRespWord × St₂,
                signer.resp1 x.2.2 (wordBlindChallengeWord F d pk z mb H x.2.1 bc₁) y *
                  @ite ℝ≥0∞ (⟨c₀, c₁, st₂, sigs⟩ =
                    PbsWordBlindnessView.mk (wordBlindChallengeWord F d pk z ma H cm₀ bc₀)
                      (wordBlindChallengeWord F d pk z mb H x.2.1 bc₁) y.2
                      (if wordViewValid F d pk z cm₀
                          (wordBlindChallengeWord F d pk z ma H cm₀ bc₀) x.1 &&
                          wordViewValid F d pk z x.2.1
                          (wordBlindChallengeWord F d pk z mb H x.2.1 bc₁) y.1
                       then some (cond swap (wordUnblind F d y.1 bc₁, wordUnblind F d x.1 bc₀)
                         (wordUnblind F d x.1 bc₀, wordUnblind F d y.1 bc₁)) else none))
                    (Classical.propDecidable _) 1 0) =
    ∑' x : PbsSignerRespWord × CommitPair (F.Carrier d) × St₁,
      signer.resp0 st₀ c₀ x *
        ∑' y : PbsSignerRespWord × St₂, signer.resp1 x.2.2 c₁ y *
          (@ite ℝ≥0∞ (y.2 = st₂) (Classical.propDecidable _) 1 0) *
            ∑' bc₀ : BlindingCoins (F.order d), ∑' bc₁ : BlindingCoins (F.order d),
              (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
                ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
                  (if wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀ ∧
                      wordBlindChallengeWord F d pk z mb H x.2.1 bc₁ = c₁ ∧
                      (if wordViewValid F d pk z cm₀ c₀ x.1 &&
                          wordViewValid F d pk z x.2.1 c₁ y.1
                       then some (cond swap (wordUnblind F d y.1 bc₁, wordUnblind F d x.1 bc₀)
                         (wordUnblind F d x.1 bc₀, wordUnblind F d y.1 bc₁)) else none) =
                        sigs then (1 : ℝ≥0∞) else 0)) := by
  classical
  have hpt : ∀ bc₀ x bc₁ y,
      (PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
        (signer.resp0 st₀ (wordBlindChallengeWord F d pk z ma H cm₀ bc₀) x *
          ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
            (signer.resp1 x.2.2 (wordBlindChallengeWord F d pk z mb H x.2.1 bc₁) y *
              @ite ℝ≥0∞ (⟨c₀, c₁, st₂, sigs⟩ =
                  PbsWordBlindnessView.mk (wordBlindChallengeWord F d pk z ma H cm₀ bc₀)
                    (wordBlindChallengeWord F d pk z mb H x.2.1 bc₁) y.2
                    (if wordViewValid F d pk z cm₀
                        (wordBlindChallengeWord F d pk z ma H cm₀ bc₀) x.1 &&
                        wordViewValid F d pk z x.2.1
                        (wordBlindChallengeWord F d pk z mb H x.2.1 bc₁) y.1
                     then some (cond swap (wordUnblind F d y.1 bc₁, wordUnblind F d x.1 bc₀)
                       (wordUnblind F d x.1 bc₀, wordUnblind F d y.1 bc₁)) else none))
                (Classical.propDecidable _) 1 0))) =
      signer.resp0 st₀ c₀ x * (signer.resp1 x.2.2 c₁ y *
        (@ite ℝ≥0∞ (y.2 = st₂) (Classical.propDecidable _) 1 0) *
        ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₀ *
          ((PMF.uniformOfFintype (BlindingCoins (F.order d))) bc₁ *
            (if wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀ ∧
                wordBlindChallengeWord F d pk z mb H x.2.1 bc₁ = c₁ ∧
                (if wordViewValid F d pk z cm₀ c₀ x.1 && wordViewValid F d pk z x.2.1 c₁ y.1
                 then some (cond swap (wordUnblind F d y.1 bc₁, wordUnblind F d x.1 bc₀)
                   (wordUnblind F d x.1 bc₀, wordUnblind F d y.1 bc₁)) else none) = sigs
             then (1 : ℝ≥0∞) else 0)))) := by
    intro bc₀ x bc₁ y
    by_cases h0 : wordBlindChallengeWord F d pk z ma H cm₀ bc₀ = c₀
    · by_cases h1 : wordBlindChallengeWord F d pk z mb H x.2.1 bc₁ = c₁
      · by_cases hs : y.2 = st₂
        · simp only [h0, h1, hs, PbsWordBlindnessView.mk.injEq, true_and, ↓reduceIte, mul_one]
          by_cases hsig : sigs = (if wordViewValid F d pk z cm₀ c₀ x.1 &&
              wordViewValid F d pk z x.2.1 c₁ y.1
              then some (cond swap (wordUnblind F d y.1 bc₁, wordUnblind F d x.1 bc₀)
                (wordUnblind F d x.1 bc₀, wordUnblind F d y.1 bc₁)) else none)
          · simp only [hsig, ↓reduceIte]; ac_rfl
          · simp only [hsig, Ne.symm hsig, ↓reduceIte, mul_zero]
        · simp [PbsWordBlindnessView.mk.injEq, hs, Ne.symm hs]
      · simp [PbsWordBlindnessView.mk.injEq, h1, Ne.symm h1]
    · simp [PbsWordBlindnessView.mk.injEq, h0, Ne.symm h0]
  simp_rw [← ENNReal.tsum_mul_left, hpt]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  refine (tsum_congr fun bc₀ => tsum_comm).trans ?_
  rw [tsum_comm]

/-- **Exact ideal two-session adaptive partial blindness**: against any arbitrary stateful
malicious word signer (no `ViewValid` hypothesis), `pbsTwoSessionWordIdealView` has identical
distribution whether `b = false` or `b = true`. -/
theorem pbsTwoSessionWordIdealView_false_eq_true (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) :
    F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer false =
      F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer true := by
  ext ⟨c₀, c₁, st₂, sigs⟩
  simp only [pbsTwoSessionWordIdealView, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_apply, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte]
  refine tsum_congr fun ⟨cm₀, st₀⟩ => congrArg _ ?_
  dsimp only
  have hL := tsum_wordView_reorder F d pk z m₀ m₁ H signer cm₀ st₀ c₀ c₁ st₂ sigs false
  have hR := tsum_wordView_reorder F d pk z m₁ m₀ H signer cm₀ st₀ c₀ c₁ st₂ sigs true
  simp_rw [Bool.cond_false, Bool.cond_true] at hL hR
  rw [hL, hR]
  refine tsum_congr fun x => congrArg _ (tsum_congr fun y => congrArg _ ?_)
  simpa only [Bool.false_eq_true, ite_false, ite_true] using
    sessionPairMass_symm F d pk z m₀ m₁ H cm₀ x.2.1 c₀ c₁ x.1 y.1 sigs

/-- `pbsTwoSessionWordView` stays within statistical distance `8 / 2 ^ n` of
`pbsTwoSessionWordIdealView`. -/
theorem closeTo_pbsTwoSessionWordView (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂) (b : Bool) :
    CloseTo (F.pbsTwoSessionWordView n d pk z m₀ m₁ H signer b)
      (F.pbsTwoSessionWordIdealView d pk z m₀ m₁ H signer b) (8 / 2 ^ n : ℝ≥0) := by
  have hrew : ∀ (bcW : PbsBlindingCoinsWord) (msg : List Bool) (cm : CommitPair (F.Carrier d)),
      F.pbsBlindChallengeWord d (H (encPbsHashInput (F.pbsBlindCommitWord d (F.encode d pk)
        (F.encode d z) (F.toPbsCommitPairWord d cm) bcW, F.encode d z, msg))) bcW =
        wordBlindChallengeWord F d pk z msg H cm (F.decodePbsBlindingCoins d bcW) := by
    intro bcW msg cm
    rw [F.pbsBlindCommitWord_encode, pbsBlindChallengeWord_eq_ideal]
    rfl
  have heq : ∀ {α : Type} (f : BlindingCoins (F.order d) → PMF α),
      (PMF.uniformOfFintype (BlindingCoins (F.order d))).bind f =
        (F.pbsIdealBlindingCoins d).bind fun bcW => f (F.decodePbsBlindingCoins d bcW) :=
    fun f => by simp [pbsIdealBlindingCoins, PMF.bind_map, Function.comp_def]
  unfold pbsTwoSessionWordView pbsTwoSessionDiffTagWordView pbsTwoSessionWordIdealView
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hrew, F.pbsUnblindWord_eq,
    wordBlindChallengeWord, wordViewValid, wordUnblind]
  refine CloseTo.bind_right _ fun ⟨cm₀, st₀⟩ _ => ?_
  have hc₀ := (F.closeTo_pbsSampleBlindingCoins n d).symm
  have hc₁ := (F.closeTo_pbsSampleBlindingCoins n d).symm
  have hsum : ((4 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((4 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]; congr 1; ring
  rw [heq, ← hsum]
  refine hc₀.bind fun bc₀ _ => CloseTo.bind_right _ fun r₀ _ => ?_
  rw [heq]
  exact hc₁.bind_left _

/-- **Interactive two-session partial blindness**: against any arbitrary stateful adaptive
cheating signer on shared canonical `z`, swapping `(m₀, m₁)` induces advantage at most `16 / 2 ^ n`
for every distinguisher `D`. -/
theorem advantage_pbsTwoSessionWordGame_le (n : ℕ) (d : F.Desc) (pk z : F.Carrier d)
    (m₀ m₁ : List Bool) (H : List Bool → List Bool) {St₀ St₁ St₂ : Type}
    (signer : PbsWordBlindSigner (F.Carrier d) St₀ St₁ St₂)
    (D : PbsWordBlindnessView St₂ → Game) :
    Game.advantage (F.pbsTwoSessionWordGame n d pk z m₀ m₁ H signer D false)
        (F.pbsTwoSessionWordGame n d pk z m₀ m₁ H signer D true) ≤
      (16 / 2 ^ n : ℝ≥0) := by
  have hf := F.closeTo_pbsTwoSessionWordView n d pk z m₀ m₁ H signer false
  have ht := F.closeTo_pbsTwoSessionWordView n d pk z m₀ m₁ H signer true
  rw [F.pbsTwoSessionWordIdealView_false_eq_true d pk z m₀ m₁ H signer] at hf
  have hsum : ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((8 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((16 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]; congr 1; ring
  exact Game.advantage_bind_le_of_closeTo (hsum ▸ hf.trans ht.symm) D

/-- **Asymptotic interactive two-session partial blindness**: for every sequence of canonical keys,
shared tags, messages, hash functions, adaptive signers, and distinguishers, the two-session
partial blindness advantage is negligible. -/
theorem negligible_pbsTwoSessionWordGame (d : ℕ → F.Desc)
    (pk z : (n : ℕ) → F.Carrier (d n)) (m₀ m₁ : ℕ → List Bool)
    (H : ℕ → List Bool → List Bool) {St₀ St₁ St₂ : ℕ → Type}
    (signer : (n : ℕ) → PbsWordBlindSigner (F.Carrier (d n)) (St₀ n) (St₁ n) (St₂ n))
    (D : (n : ℕ) → PbsWordBlindnessView (St₂ n) → Game) :
    Negligible fun n =>
      Game.advantage
        (F.pbsTwoSessionWordGame n (d n) (pk n) (z n) (m₀ n) (m₁ n) (H n) (signer n) (D n) false)
        (F.pbsTwoSessionWordGame n (d n) (pk n) (z n) (m₀ n) (m₁ n) (H n) (signer n) (D n) true) :=
  let hbound : ∀ n, (Game.advantage (F.pbsTwoSessionWordGame n (d n) (pk n) (z n) (m₀ n) (m₁ n)
      (H n) (signer n) (D n) false) (F.pbsTwoSessionWordGame n (d n) (pk n) (z n) (m₀ n) (m₁ n)
      (H n) (signer n) (D n) true) : ℝ) ≤ 16 / 2 ^ n := fun n =>
    mod_cast F.advantage_pbsTwoSessionWordGame_le n (d n) (pk n) (z n) (m₀ n) (m₁ n) (H n)
      (signer n) (D n)
  by negligible using hbound

end PartialBlindness

/-! ### Part 2: Static-info ROM EUF-CMA under DiscreteLog -/

section ForgingAdversary

/-- Output witness extracted from two native `pbsForkPass` runs: if the fork condition holds,
`coin = false` extracts the `pk`-witness `(ω₁ - ω₂)⁻¹ (ρ₂ - ρ₁)` and `coin = true` extracts the
`z`-witness `(δ₁ - δ₂)⁻¹ (σ₂ - σ₁)`. -/
@[expose] def pbsForkOutput (d : F.Desc) (coin : Bool) (answers answers' : List (List Bool))
    (first second : ℕ × List Bool × PbsSignatureWord) : List Bool :=
  let (index, _, sig₁) := first
  let (index', _, sig₂) := second
  let q := F.order d
  if index ≠ 0 ∧ index' = index ∧ answers.getD (index - 1) [] ≠ answers'.getD (index - 1) [] then
    if coin then
      if ofBits sig₁.delta % q ≠ ofBits sig₂.delta % q then
        (extractNat q (ofBits sig₁.delta) (ofBits sig₂.sigma)
          (ofBits sig₂.delta) (ofBits sig₁.sigma)).bits
      else []
    else
      if ofBits sig₁.omega % q ≠ ofBits sig₂.omega % q then
        (extractNat q (ofBits sig₁.omega) (ofBits sig₂.rho)
          (ofBits sig₂.omega) (ofBits sig₁.rho)).bits
      else []
  else []

/-- Two-pass native execution from fixed `(n, d, pkz, coin)`. -/
private noncomputable def pbsForkPairFromKey {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) (pkz : List Bool) (coin : Bool) :
    ProbComp (List Bool) := do
  let budget := savedCoinBudget c e keyC keyD n
  let tape ← BitString.sampleList budget
  let transcripts ← OracleComp.replicate (budget + budget)
    (pbsSampledTranscript F n d pkz (width n))
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let first ← pbsForkPass F machine c e keyC keyD d ⟨n, pkz, tape, ⟨transcripts, answers⟩⟩
  let second ← pbsForkPass F machine c e keyC keyD d
    ⟨n, pkz, tape, ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩⟩
  return F.pbsForkOutput d coin answers answers' first second

/-- **The native coin-flipped two-branch forking discrete-logarithm adversary** constructed from
any replay machine `machine`. -/
noncomputable def pbsForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (d, uWord) := input
  let coinWord ← BitString.sampleList 1
  let coin := coinWord == [true]
  let β ← F.sampleExp n d
  let vWord := F.smul (d, β, F.encode d (F.generator d))
  let pkz := if coin then encPbsKeyPairWord (vWord, uWord) else encPbsKeyPairWord (uWord, vWord)
  F.pbsForkPairFromKey machine c e keyC keyD width n d pkz coin

private structure PbsForkPairKey (F : PrimeOrderGroupFamily) where
  secParam : ℕ
  desc : F.Desc
  pkz : List Bool
  coin : Bool

private enc_structure encPbsForkPairKey (F : PrimeOrderGroupFamily) : PbsForkPairKey F where
  secParam : encUnary, desc : (F.encDesc), pkz : encBits, coin : encBool

private structure PbsForkOutInput (F : PrimeOrderGroupFamily) where
  desc : F.Desc
  coin : Bool
  answers : List (List Bool)
  answers' : List (List Bool)
  index₁ : ℕ
  sig₁ : PbsSignatureWord
  index₂ : ℕ
  sig₂ : PbsSignatureWord

private enc_structure encPbsForkOutInput (F : PrimeOrderGroupFamily) : PbsForkOutInput F where
  desc : (F.encDesc), coin : encBool, answers : (encList encBits), answers' : (encList encBits),
  index₁ : encUnary, sig₁ : encPbsSignatureWord, index₂ : encUnary, sig₂ : encPbsSignatureWord

private abbrev ForkRes := ℕ × List Bool × PbsSignatureWord
private abbrev encForkRes : ForkRes ↪ List Bool :=
  encProd encUnary (encProd encBits encPbsSignatureWord)
private abbrev ForkS₁ (F : PrimeOrderGroupFamily) := PbsForkPairKey F × List Bool
private abbrev encForkS₁ (F : PrimeOrderGroupFamily) := encProd (encPbsForkPairKey F) encBits
private abbrev ForkS₂ (F : PrimeOrderGroupFamily) := ForkS₁ F × List PbsForkTranscript
private abbrev encForkS₂ (F : PrimeOrderGroupFamily) :=
  encProd (encForkS₁ F) (encList encPbsForkTranscript)
private abbrev ForkS₃ (F : PrimeOrderGroupFamily) := ForkS₂ F × List (List Bool)
private abbrev encForkS₃ (F : PrimeOrderGroupFamily) := encProd (encForkS₂ F) (encList encBits)
private abbrev ForkS₄ (F : PrimeOrderGroupFamily) := ForkS₃ F × List (List Bool)
private abbrev encForkS₄ (F : PrimeOrderGroupFamily) := encProd (encForkS₃ F) (encList encBits)
private abbrev ForkS₅ (F : PrimeOrderGroupFamily) := ForkS₄ F × ForkRes
private abbrev encForkS₅ (F : PrimeOrderGroupFamily) := encProd (encForkS₄ F) encForkRes

private def pbsForkOutputProj (x : PbsForkOutInput F) : List Bool :=
  if x.index₁ != 0 then
    if x.index₂ == x.index₁ then
      if x.answers.getD (x.index₁ - 1) [] != x.answers'.getD (x.index₁ - 1) [] then
        if x.coin then
          if ofBits x.sig₁.delta % F.order x.desc != ofBits x.sig₂.delta % F.order x.desc then
            (extractNat (F.order x.desc) (ofBits x.sig₁.delta) (ofBits x.sig₂.sigma)
              (ofBits x.sig₂.delta) (ofBits x.sig₁.sigma)).bits
          else []
        else
          if ofBits x.sig₁.omega % F.order x.desc != ofBits x.sig₂.omega % F.order x.desc then
            (extractNat (F.order x.desc) (ofBits x.sig₁.omega) (ofBits x.sig₂.rho)
              (ofBits x.sig₂.omega) (ofBits x.sig₁.rho)).bits
          else []
      else []
    else []
  else []

private theorem computableInPolyTime_pbsForkBranch :
    ComputableInPolyTime
      (fun x : (F.Desc × Bool) × PbsSignatureWord × PbsSignatureWord =>
        if x.1.2 then
          if ofBits x.2.1.delta % F.order x.1.1 != ofBits x.2.2.delta % F.order x.1.1 then
            (extractNat (F.order x.1.1) (ofBits x.2.1.delta) (ofBits x.2.2.sigma)
              (ofBits x.2.2.delta) (ofBits x.2.1.sigma)).bits
          else []
        else
          if ofBits x.2.1.omega % F.order x.1.1 != ofBits x.2.2.omega % F.order x.1.1 then
            (extractNat (F.order x.1.1) (ofBits x.2.1.omega) (ofBits x.2.2.rho)
              (ofBits x.2.2.omega) (ofBits x.2.1.rho)).bits
          else [])
      (encProd (encProd F.encDesc encBool) (encProd encPbsSignatureWord encPbsSignatureWord))
      encBits := by
  have ph := ComputableInPolyTime.fst (encProd F.encDesc encBool)
    (encProd encPbsSignatureWord encPbsSignatureWord)
  have ps := ComputableInPolyTime.snd (encProd F.encDesc encBool)
    (encProd encPbsSignatureWord encPbsSignatureWord)
  have hd := (ComputableInPolyTime.fst F.encDesc encBool).comp ph
  have hcoin := (ComputableInPolyTime.snd F.encDesc encBool).comp ph
  have hs1 := (ComputableInPolyTime.fst encPbsSignatureWord encPbsSignatureWord).comp ps
  have hs2 := (ComputableInPolyTime.snd encPbsSignatureWord encPbsSignatureWord).comp ps
  have hq := F.computableInPolyTime_order_comp hd
  have hδ1 := ComputableInPolyTime.bitsToNat.comp ((by fun_prop :
    ComputableInPolyTime PbsSignatureWord.delta encPbsSignatureWord encBits).comp hs1)
  have hδ2 := ComputableInPolyTime.bitsToNat.comp ((by fun_prop :
    ComputableInPolyTime PbsSignatureWord.delta encPbsSignatureWord encBits).comp hs2)
  have hσ1 := ComputableInPolyTime.bitsToNat.comp ((by fun_prop :
    ComputableInPolyTime PbsSignatureWord.sigma encPbsSignatureWord encBits).comp hs1)
  have hσ2 := ComputableInPolyTime.bitsToNat.comp ((by fun_prop :
    ComputableInPolyTime PbsSignatureWord.sigma encPbsSignatureWord encBits).comp hs2)
  have hω1 := ComputableInPolyTime.bitsToNat.comp ((by fun_prop :
    ComputableInPolyTime PbsSignatureWord.omega encPbsSignatureWord encBits).comp hs1)
  have hω2 := ComputableInPolyTime.bitsToNat.comp ((by fun_prop :
    ComputableInPolyTime PbsSignatureWord.omega encPbsSignatureWord encBits).comp hs2)
  have hρ1 := ComputableInPolyTime.bitsToNat.comp ((by fun_prop :
    ComputableInPolyTime PbsSignatureWord.rho encPbsSignatureWord encBits).comp hs1)
  have hρ2 := ComputableInPolyTime.bitsToNat.comp ((by fun_prop :
    ComputableInPolyTime PbsSignatureWord.rho encPbsSignatureWord encBits).comp hs2)
  have hδ := ComputableInPolyTime.natBits.comp (computableInPolyTime_extractNat hd hδ1 hσ2 hδ2 hσ1)
  have hω := ComputableInPolyTime.natBits.comp (computableInPolyTime_extractNat hd hω1 hρ2 hω2 hρ1)
  have hbrT := ComputableInPolyTime.ite ((ComputableInPolyTime.binary_mod.comp (hδ1.prod hq)).bne
    (ComputableInPolyTime.binary_mod.comp (hδ2.prod hq))) hδ (ComputableInPolyTime.const [])
  have hbrF := ComputableInPolyTime.ite ((ComputableInPolyTime.binary_mod.comp (hω1.prod hq)).bne
    (ComputableInPolyTime.binary_mod.comp (hω2.prod hq))) hω (ComputableInPolyTime.const [])
  exact ComputableInPolyTime.ite hcoin hbrT hbrF

private theorem computableInPolyTime_pbsForkOutput :
    ComputableInPolyTime
      (fun x : PbsForkOutInput F =>
        F.pbsForkOutput x.desc x.coin x.answers x.answers' (x.index₁, [], x.sig₁)
          (x.index₂, [], x.sig₂))
      (encPbsForkOutInput F) encBits := by
  have heq : (fun x : PbsForkOutInput F =>
      F.pbsForkOutput x.desc x.coin x.answers x.answers' (x.index₁, [], x.sig₁)
        (x.index₂, [], x.sig₂)) = pbsForkOutputProj F := by
    funext ⟨_, _, _, _, _, _, _, _⟩
    simp only [pbsForkOutput, pbsForkOutputProj, beq_iff_eq, bne_iff_ne]
    split_ifs <;> tauto
  rw [heq]; unfold pbsForkOutputProj
  have hd : ComputableInPolyTime (fun x : PbsForkOutInput F => x.desc)
      (encPbsForkOutInput F) F.encDesc := by fun_prop
  have hcoin : ComputableInPolyTime (fun x : PbsForkOutInput F => x.coin)
      (encPbsForkOutInput F) encBool := by fun_prop
  have hans1 : ComputableInPolyTime (fun x : PbsForkOutInput F => x.answers)
      (encPbsForkOutInput F) (encList encBits) := by fun_prop
  have hans2 : ComputableInPolyTime (fun x : PbsForkOutInput F => x.answers')
      (encPbsForkOutInput F) (encList encBits) := by fun_prop
  have hi1 : ComputableInPolyTime (fun x : PbsForkOutInput F => x.index₁)
      (encPbsForkOutInput F) encUnary := by fun_prop
  have hi2 : ComputableInPolyTime (fun x : PbsForkOutInput F => x.index₂)
      (encPbsForkOutInput F) encUnary := by fun_prop
  have hs1 : ComputableInPolyTime (fun x : PbsForkOutInput F => x.sig₁)
      (encPbsForkOutInput F) encPbsSignatureWord := by fun_prop
  have hs2 : ComputableInPolyTime (fun x : PbsForkOutInput F => x.sig₂)
      (encPbsForkOutInput F) encPbsSignatureWord := by fun_prop
  have hi := ComputableInPolyTime.unary_sub.comp (hi1.prod (ComputableInPolyTime.const 1))
  have hget := ComputableInPolyTime.listGetDWithInput hans1 hi []
  have hget' := ComputableInPolyTime.listGetDWithInput hans2 hi []
  exact ComputableInPolyTime.ite (hi1.bne (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.ite (hi2.beq hi1)
      (ComputableInPolyTime.ite (hget.bne hget')
        ((computableInPolyTime_pbsForkBranch F).comp ((hd.prod hcoin).prod (hs1.prod hs2)))
        (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const []))
    (ComputableInPolyTime.const [])

private theorem computableInPolyTime_pbsForkPassOfS2 {α : Type} {encA : α ↪ List Bool}
    {toS2 : α → ForkS₂ F} {toAns : α → List (List Bool)}
    (p2 : ComputableInPolyTime toS2 encA (encForkS₂ F))
    (pans : ComputableInPolyTime toAns encA (encList encBits)) :
    ComputableInPolyTime
      (fun x =>
        let ((key, tape), trs) := toS2 x
        (key.desc, (⟨key.secParam, key.pkz, tape, ⟨trs, toAns x⟩⟩ : PbsForkPassInput)))
      encA (encProd F.encDesc encPbsForkPassInput) := by
  have p1 := (ComputableInPolyTime.fst (encForkS₁ F) (encList encPbsForkTranscript)).comp p2
  have ptr := (ComputableInPolyTime.snd (encForkS₁ F) (encList encPbsForkTranscript)).comp p2
  have p0 := (ComputableInPolyTime.fst (encPbsForkPairKey F) encBits).comp p1
  have ptape := (ComputableInPolyTime.snd (encPbsForkPairKey F) encBits).comp p1
  have pn : ComputableInPolyTime (fun x => (toS2 x).1.1.secParam) encA encUnary := by fun_prop
  have pd : ComputableInPolyTime (fun x => (toS2 x).1.1.desc) encA F.encDesc := by fun_prop
  have ppkz : ComputableInPolyTime (fun x => (toS2 x).1.1.pkz) encA encBits := by fun_prop
  exact pd.prod (encPbsForkPassInput_mk_polyTime pn ppkz ptape
    (encPbsForkBanks_mk_polyTime ptr pans))

private theorem computableInPolyTime_pbsForkPairPrep1 :
    ComputableInPolyTime
      (fun x : ForkS₄ F =>
        let ((((key, tape), trs), ans1), _) := x
        (key.desc, (⟨key.secParam, key.pkz, tape, ⟨trs, ans1⟩⟩ : PbsForkPassInput)))
      (encForkS₄ F) (encProd F.encDesc encPbsForkPassInput) := by
  have p3 := ComputableInPolyTime.fst (encForkS₃ F) (encList encBits)
  exact computableInPolyTime_pbsForkPassOfS2 F
    ((ComputableInPolyTime.fst (encForkS₂ F) (encList encBits)).comp p3)
    ((ComputableInPolyTime.snd (encForkS₂ F) (encList encBits)).comp p3)

private theorem computableInPolyTime_pbsForkPairPrep2 :
    ComputableInPolyTime
      (fun x : ForkS₅ F =>
        let (((((key, tape), trs), ans1), ans2), first) := x
        (key.desc, (⟨key.secParam, key.pkz, tape,
          ⟨trs, ans1.take (first.1 - 1) ++ ans2.drop (first.1 - 1)⟩⟩ : PbsForkPassInput)))
      (encForkS₅ F) (encProd F.encDesc encPbsForkPassInput) := by
  have p4 := ComputableInPolyTime.fst (encForkS₄ F) encForkRes
  have pfirst := ComputableInPolyTime.snd (encForkS₄ F) encForkRes
  have p3 := (ComputableInPolyTime.fst (encForkS₃ F) (encList encBits)).comp p4
  have pans2 := (ComputableInPolyTime.snd (encForkS₃ F) (encList encBits)).comp p4
  have pans1 := (ComputableInPolyTime.snd (encForkS₂ F) (encList encBits)).comp p3
  have hidx := ComputableInPolyTime.unary_sub.comp
    (((ComputableInPolyTime.fst encUnary (encProd encBits encPbsSignatureWord)).comp pfirst).prod
      (ComputableInPolyTime.const 1))
  have hspliced := (ComputableInPolyTime.listAppend encBits).comp
    ((ComputableInPolyTime.listTakeWithInput pans1 hidx).prod
      (ComputableInPolyTime.listDropWithInput pans2 hidx))
  exact computableInPolyTime_pbsForkPassOfS2 F
    ((ComputableInPolyTime.fst (encForkS₂ F) (encList encBits)).comp p3) hspliced

private theorem computableInPolyTime_pbsForkPairOut :
    ComputableInPolyTime
      (fun x : ForkS₅ F × ForkRes =>
        let ((((((key, _), _), ans1), ans2), first), second) := x
        (⟨key.desc, key.coin, ans1, ans2, first.1, first.2.2, second.1, second.2.2⟩ :
          PbsForkOutInput F))
      (encProd (encForkS₅ F) encForkRes) (encPbsForkOutInput F) := by
  have p5 := ComputableInPolyTime.fst (encForkS₅ F) encForkRes
  have psec := ComputableInPolyTime.snd (encForkS₅ F) encForkRes
  have p4 := (ComputableInPolyTime.fst (encForkS₄ F) encForkRes).comp p5
  have pfir := (ComputableInPolyTime.snd (encForkS₄ F) encForkRes).comp p5
  have p3 := (ComputableInPolyTime.fst (encForkS₃ F) (encList encBits)).comp p4
  have pans2 := (ComputableInPolyTime.snd (encForkS₃ F) (encList encBits)).comp p4
  have p2 := (ComputableInPolyTime.fst (encForkS₂ F) (encList encBits)).comp p3
  have pans1 := (ComputableInPolyTime.snd (encForkS₂ F) (encList encBits)).comp p3
  have p1 := (ComputableInPolyTime.fst (encForkS₁ F) (encList encPbsForkTranscript)).comp p2
  have p0 := (ComputableInPolyTime.fst (encPbsForkPairKey F) encBits).comp p1
  have pd : ComputableInPolyTime (fun x => x.desc)
      (encPbsForkPairKey F) F.encDesc := by fun_prop
  have pcoin : ComputableInPolyTime (fun x => x.coin)
      (encPbsForkPairKey F) encBool := by fun_prop
  have hi1 := (ComputableInPolyTime.fst encUnary (encProd encBits encPbsSignatureWord)).comp pfir
  have hi2 := (ComputableInPolyTime.fst encUnary (encProd encBits encPbsSignatureWord)).comp psec
  have hs1 := (ComputableInPolyTime.snd encBits encPbsSignatureWord).comp
    ((ComputableInPolyTime.snd encUnary (encProd encBits encPbsSignatureWord)).comp pfir)
  have hs2 := (ComputableInPolyTime.snd encBits encPbsSignatureWord).comp
    ((ComputableInPolyTime.snd encUnary (encProd encBits encPbsSignatureWord)).comp psec)
  exact encPbsForkOutInput_mk_polyTime F (pd.comp p0) (pcoin.comp p0) pans1 pans2 hi1 hs1 hi2 hs2

private theorem isPPTOn_pbsForkPairFromKey {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encPbsForkPairKey F) encBits
      (fun key => F.pbsForkPairFromKey machine c e keyC keyD width
        key.secParam key.desc key.pkz key.coin) := by
  have hn0 : ComputableInPolyTime (fun key : PbsForkPairKey F => key.secParam)
      (encPbsForkPairKey F) encUnary := by fun_prop
  have hbudget := (computableInPolyTime_savedCoinBudget c e keyC keyD).comp hn0
  have hm := hwidth.comp hn0
  refine hbudget.sampleList.bind_with ?_
  have p1_0 := ComputableInPolyTime.fst (encPbsForkPairKey F) encBits
  have hn1 := hn0.comp p1_0
  have hd1 : ComputableInPolyTime (fun p : ForkS₁ F => p.1.desc)
      (encForkS₁ F) F.encDesc := by fun_prop
  have hpkz1 : ComputableInPolyTime (fun p : ForkS₁ F => p.1.pkz)
      (encForkS₁ F) encBits := by fun_prop
  have htr := (isPPTOn_pbsSampledTranscript F).preprocess
    (input := encForkS₁ F) (hn1.prod (hd1.prod (hpkz1.prod (hm.comp p1_0))))
  have hB1 := hbudget.comp p1_0
  refine (htr.replicate (ComputableInPolyTime.unary_add.comp (hB1.prod hB1))).bind_with ?_
  have hAns {α : Type} {encA : α ↪ List Bool} {toKey : α → PbsForkPairKey F}
      (hk : ComputableInPolyTime toKey encA (encPbsForkPairKey F)) :
      IsPPTOn encA (encList encBits)
        (fun x => OracleComp.replicate
          (savedCoinBudget c e keyC keyD (toKey x).secParam + 1)
          (BitString.sampleList (width (toKey x).secParam))) := by
    have hn : ComputableInPolyTime (fun x => (toKey x).secParam) encA encUnary := by fun_prop
    exact ((hwidth.comp hn).sampleList).replicate
      (ComputableInPolyTime.unary_add.comp
        (((computableInPolyTime_savedCoinBudget c e keyC keyD).comp hn).prod
          (ComputableInPolyTime.const 1)))
  have p2_0 := p1_0.comp (ComputableInPolyTime.fst (encForkS₁ F) (encList encPbsForkTranscript))
  refine (hAns p2_0).bind_with ?_
  have p3_0 := p2_0.comp (ComputableInPolyTime.fst (encForkS₂ F) (encList encBits))
  refine (hAns p3_0).bind_with ?_
  have hpass : IsPPTOn (encProd F.encDesc encPbsForkPassInput) encForkRes
      (fun x : F.Desc × PbsForkPassInput => pbsForkPass F machine c e keyC keyD x.1 x.2) :=
    (isPPTOn_pbsForkPass F machine c e keyC keyD).congr fun _ => rfl
  refine (hpass.preprocess (computableInPolyTime_pbsForkPairPrep1 F)).bind_with ?_
  refine (hpass.preprocess (computableInPolyTime_pbsForkPairPrep2 F)).bind_with ?_
  exact ((computableInPolyTime_pbsForkOutput F).comp
    (computableInPolyTime_pbsForkPairOut F)).isPPTOn

private theorem computableInPolyTime_pbsForkingAdversaryPrep :
    ComputableInPolyTime
      (fun p : ((ℕ × F.Desc × List Bool) × List Bool) × ℕ =>
        (⟨p.1.1.1, p.1.1.2.1,
          if p.1.2 == [true] then
            encPbsKeyPairWord
              (F.smul (p.1.1.2.1, p.2, F.encode p.1.1.2.1 (F.generator p.1.1.2.1)), p.1.1.2.2)
          else
            encPbsKeyPairWord
              (p.1.1.2.2, F.smul (p.1.1.2.1, p.2, F.encode p.1.1.2.1 (F.generator p.1.1.2.1))),
          p.1.2 == [true]⟩ : PbsForkPairKey F))
      (encProd (encProd (encProd encUnary (encProd F.encDesc encBits)) encBits) encNat)
      (encPbsForkPairKey F) := by
  let E := encProd encUnary (encProd F.encDesc encBits)
  let E₁ := encProd E encBits
  have p1 := ComputableInPolyTime.fst E₁ encNat
  have pβ := ComputableInPolyTime.snd E₁ encNat
  have p0 := (ComputableInPolyTime.fst E encBits).comp p1
  have pcoinW := (ComputableInPolyTime.snd E encBits).comp p1
  have pn := (ComputableInPolyTime.fst encUnary (encProd F.encDesc encBits)).comp p0
  have prest := (ComputableInPolyTime.snd encUnary (encProd F.encDesc encBits)).comp p0
  have pd := (ComputableInPolyTime.fst F.encDesc encBits).comp prest
  have pu := (ComputableInPolyTime.snd F.encDesc encBits).comp prest
  have hcoin := pcoinW.beq (ComputableInPolyTime.const [true])
  have hv := F.computableInPolyTime_smul_comp pd pβ (computableInPolyTime_encode_generator pd)
  have hpkz := ComputableInPolyTime.ite hcoin
    (ComputableInPolyTime.encoding_comp (output := encPbsKeyPairWord) (hv.prod pu))
    (ComputableInPolyTime.encoding_comp (output := encPbsKeyPairWord) (pu.prod hv))
  exact encPbsForkPairKey_mk_polyTime F pn pd hpkz hcoin

/-- `pbsForkingAdversary` is uniform strict PPT whenever `width` is computable in polynomial
time. -/
theorem isPPTOn_pbsForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.pbsForkingAdversary machine c e keyC keyD width input.1 input.2) := by
  let E := encProd encUnary (encProd F.encDesc encBits)
  have hfun : (fun input : ℕ × F.Desc × List Bool =>
      F.pbsForkingAdversary machine c e keyC keyD width input.1 input.2) = fun a =>
    BitString.sampleList 1 >>= fun coinWord =>
    F.sampleExp a.1 a.2.1 >>= fun β =>
    F.pbsForkPairFromKey machine c e keyC keyD width a.1 a.2.1
      (if coinWord == [true] then
        encPbsKeyPairWord (F.smul (a.2.1, β, F.encode a.2.1 (F.generator a.2.1)), a.2.2)
      else
        encPbsKeyPairWord (a.2.2, F.smul (a.2.1, β, F.encode a.2.1 (F.generator a.2.1))))
      (coinWord == [true]) := by
    funext ⟨n, d, uWord⟩; rfl
  rw [hfun]
  refine (ComputableInPolyTime.sampleList (ComputableInPolyTime.const 1)).bind_with ?_
  have hn1 := (ComputableInPolyTime.fst encUnary (encProd F.encDesc encBits)).comp
    (ComputableInPolyTime.fst E encBits)
  have hd1 := (ComputableInPolyTime.fst F.encDesc encBits).comp
    ((ComputableInPolyTime.snd encUnary (encProd F.encDesc encBits)).comp
      (ComputableInPolyTime.fst E encBits))
  refine (F.isPPTOn_sampleExp hn1 hd1).bind_with ?_
  have hprep : (fun p : ((ℕ × F.Desc × List Bool) × List Bool) × ℕ =>
      F.pbsForkPairFromKey machine c e keyC keyD width p.1.1.1 p.1.1.2.1
        (if p.1.2 == [true] then
          encPbsKeyPairWord
            (F.smul (p.1.1.2.1, p.2, F.encode p.1.1.2.1 (F.generator p.1.1.2.1)),
              p.1.1.2.2)
        else
          encPbsKeyPairWord
            (p.1.1.2.2,
              F.smul (p.1.1.2.1, p.2, F.encode p.1.1.2.1 (F.generator p.1.1.2.1))))
        (p.1.2 == [true])) =
      (fun key : PbsForkPairKey F =>
        F.pbsForkPairFromKey machine c e keyC keyD width key.secParam key.desc key.pkz key.coin) ∘
      (fun p : ((ℕ × F.Desc × List Bool) × List Bool) × ℕ =>
        (⟨p.1.1.1, p.1.1.2.1,
          if p.1.2 == [true] then
            encPbsKeyPairWord
              (F.smul (p.1.1.2.1, p.2, F.encode p.1.1.2.1 (F.generator p.1.1.2.1)),
                p.1.1.2.2)
          else
            encPbsKeyPairWord
              (p.1.1.2.2,
                F.smul (p.1.1.2.1, p.2, F.encode p.1.1.2.1 (F.generator p.1.1.2.1))),
          p.1.2 == [true]⟩ : PbsForkPairKey F)) := funext fun _ => rfl
  rw [hprep]
  exact (F.isPPTOn_pbsForkPairFromKey machine c e keyC keyD hwidth).preprocess
    (computableInPolyTime_pbsForkingAdversaryPrep F)

/-! ### The adversary's law and reduction -/

section Law

variable {F}

private theorem forkingAlgorithm_win_accepts {m q : ℕ} (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (y : F.Carrier d × F.Carrier d) (coins : A.Coins)
    (transcripts : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m ×
      PbsSignatureWord))
    (answers : Fin q → BitString m) (default : BitString m) {j : Fin q}
    (hj : (OracleComp.forkingAlgorithm default q (FiatShamir.forkingProgram
      (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A) (y, coins, transcripts) answers).1 =
      some j) :
    (F.pbsWordSigma d hm).verify y
      (OracleComp.forkingAlgorithm default q (FiatShamir.forkingProgram
        (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A)
        (y, coins, transcripts) answers).2.1.2.commitment
      (answers j)
      (OracleComp.forkingAlgorithm default q (FiatShamir.forkingProgram
        (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A)
        (y, coins, transcripts) answers).2.1.2.response = true := by
  simp only [OracleComp.forkingAlgorithm] at hj ⊢
  generalize hrun : OracleComp.runWithAnswers default (FiatShamir.forkingProgram
    (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A (y, coins, transcripts))
    (List.ofFn answers) = run at hj ⊢
  obtain ⟨⟨position, outcome⟩, queries⟩ := run
  obtain ⟨hposition, -⟩ := OracleComp.validIndex_eq_some hj
  have h := (ForkingReduction.runWithAnswers_program default
    (FiatShamir.signer (F.pbsHashPointEmbedding d))
    (FiatShamir.check (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) y)
    (FiatShamir.rejectsProgrammed (F.pbsHashPointEmbedding d) _ y) (A.forge y coins) transcripts
    (List.ofFn answers) hrun).2 j hposition
  dsimp only [FiatShamir.check] at h
  rw [← h.2.1, List.getD_ofFn] at h
  exact h.2.2

private theorem take_append_drop_forkRunWords {q m : ℕ} {M T Z Query : Type}
    (r : Option (Fin (q + 1)) × ((Option ℕ × ForkingReduction.Outcome M T (BitString m) Z) ×
      List Query))
    (answers answers' : Fin (q + 1) → BitString m) :
    ((List.ofFn answers).map List.ofFn).take ((forkRunWords r).1 - 1) ++
        ((List.ofFn answers').map List.ofFn).drop ((forkRunWords r).1 - 1) =
      (List.ofFn (Probability.Forking.splice (r.1.getD 0) answers answers')).map List.ofFn := by
  obtain ⟨index, _, _⟩ := r
  rw [Probability.Forking.ofFn_splice, List.map_append, List.map_take, List.map_drop]
  cases index <;> simp [forkRunWords, forkIndexCode]

private theorem eval_replicate_pbsSampledTranscript (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) (count : ℕ) :
    ProbComp.eval (OracleComp.replicate count
        (pbsSampledTranscript F n d (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) m)) =
      ((Probability.PMF.iid (simulateConversation (pbsSampledSimulate F n d hm) y) count).map
        List.ofFn).map (List.map (pbsTranscriptWords F d)) := by
  rw [ProbComp.eval_replicate_iid, eval_pbsSampledTranscript F n d hm y, Probability.PMF.iid_map,
    PMF.map_comp, PMF.map_comp]
  congr 1; funext xs; rw [Function.comp_apply, Function.comp_apply, List.map_ofFn]; rfl

private theorem eval_sampleList_one_eq_bool :
    (ProbComp.eval (BitString.sampleList 1)).map (fun w => w == [true]) =
      PMF.uniformOfFintype Bool := by
  let e : BitString 1 ≃ Bool :=
    { toFun := fun f => f 0
      invFun := fun b _ => b
      left_inv := fun f => funext fun i => by fin_cases i; rfl
      right_inv := fun _ => rfl }
  rw [BitString.eval_sampleList 1, BitString.uniformList, PMF.map_comp,
    ← PMF.uniformOfFintype_map_equiv e]
  refine congrArg (fun f => PMF.map f _) (funext fun b => ?_)
  have h : b 0 = true ∨ b 0 = false := Bool.eq_false_or_eq_true _
  rcases h with hb | hb <;> simp [List.ofFn_succ, e, hb]

private noncomputable def pbsBranchExtract (d : F.Desc) {m : ℕ} (_ : 2 ^ m ≤ F.order d)
    (coin : Bool) (_ : F.Carrier d × F.Carrier d) (_ : F.Carrier d × CommitPair (F.Carrier d))
    (_ : BitString m) (sigW₁ : PbsSignatureWord) (_ : BitString m) (sigW₂ : PbsSignatureWord) :
    ZMod (F.order d) ⊕ ZMod (F.order d) :=
  let s₁ := F.decodePbsSignature d sigW₁
  let s₂ := F.decodePbsSignature d sigW₂
  if coin then
    .inr (if s₁.delta ≠ s₂.delta then extractDlog s₁.sigma s₁.delta s₂.sigma s₂.delta else 0)
  else
    .inl (if s₁.omega ≠ s₂.omega then extractDlog s₁.rho s₁.omega s₂.rho s₂.omega else 0)

private theorem pbsForkOutput_eq_fork {m q : ℕ} (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (coin : Bool)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (s : (F.Carrier d × F.Carrier d) × A.Coins ×
      List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers answers' : Fin (q + 1) → BitString m) :
    let fp := FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A
    let r₁ := OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1) fp s answers
    let r₂ := OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1) fp s
      (Probability.Forking.splice (r₁.1.getD 0) answers answers')
    (let g := (ofBits (F.pbsForkOutput d coin ((List.ofFn answers).map List.ofFn)
        ((List.ofFn answers').map List.ofFn) (forkRunWords r₁) (forkRunWords r₂)) :
        ZMod (F.order d))
      if coin then (Sum.inr g : ZMod (F.order d) ⊕ ZMod (F.order d)) else Sum.inl g) =
      match r₁.1 with
      | none => if coin then Sum.inr 0 else Sum.inl 0
      | some j =>
        if r₂.1 = some j ∧ answers j ≠ answers' j then
          pbsBranchExtract d hm coin s.1 r₁.2.1.2.commitment r₁.2.1.2.challenge
            r₁.2.1.2.response r₂.2.1.2.challenge r₂.2.1.2.response
        else if coin then Sum.inr 0 else Sum.inl 0 := by
  have hfw {q' : ℕ} {M' T' Z' Q' : Type}
      (r : Option (Fin q') × ((Option ℕ × ForkingReduction.Outcome M' T' (BitString m) Z') ×
        List Q')) :
      forkRunWords r = (forkIndexCode r.1, List.ofFn r.2.1.2.challenge, r.2.1.2.response) := by
    obtain ⟨_, ⟨_, _⟩, _⟩ := r; rfl
  dsimp only
  simp only [hfw, pbsForkOutput]
  rcases hidx₁ : (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
      (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A) s
      answers).1 with _ | j
  · cases coin <;> simp [forkIndexCode, ofBits]
  · rw [Option.getD_some]
    have hget (a : Fin (q + 1) → BitString m) :
        ((List.ofFn a).map List.ofFn).getD (forkIndexCode (some j) - 1) [] = List.ofFn (a j) := by
      simp only [forkIndexCode, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_ofFn, j.isLt, dite_true, Option.map_some,
        Option.getD_some]
    simp only [hget]
    rcases hidx₂ : (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A) s
        (Probability.Forking.splice j answers answers')).1 with _ | j'
    · cases coin <;> simp [forkIndexCode, ofBits]
    · by_cases hcond : j' = j ∧ answers j ≠ answers' j
      · obtain ⟨rfl, hne⟩ := hcond
        have hne' : List.ofFn (answers j') ≠ List.ofFn (answers' j') :=
          fun h => hne (List.ofFn_injective h)
        have hlhs : forkIndexCode (some j') ≠ 0 ∧ forkIndexCode (some j') =
            forkIndexCode (some j') ∧ List.ofFn (answers j') ≠ List.ofFn (answers' j') :=
          ⟨by simp [forkIndexCode], rfl, hne'⟩
        have hrhs : some j' = some j' ∧ answers j' ≠ answers' j' := ⟨rfl, hne⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlhs), ite_eq_left_of_eq_true _ _ (eq_true hrhs)]
        have hmod : ∀ a b : ℕ, (a % F.order d ≠ b % F.order d) ↔
            ((a : ZMod (F.order d)) ≠ b) := fun a b =>
          not_congr (ZMod.natCast_eq_natCast_iff' a b (F.order d)).symm
        cases coin <;> simp only [pbsBranchExtract, Bool.false_eq_true, ite_false, ite_true,
            decodePbsSignature]
        · simp only [hmod]
          split_ifs with hω
          · simp only [ofBits_bits, extractNat_cast hω, extractDlog, eq_true hω, ↓reduceIte]
          · simp only [eq_false hω, ↓reduceIte]; simp [ofBits]
        · simp only [hmod]
          split_ifs with hδ
          · simp only [ofBits_bits, extractNat_cast hδ, extractDlog, eq_true hδ, ↓reduceIte]
          · simp only [eq_false hδ, ↓reduceIte]; simp [ofBits]
      · have hl : ¬(forkIndexCode (some j) ≠ 0 ∧ forkIndexCode (some j') = forkIndexCode (some j) ∧
            List.ofFn (answers j) ≠ List.ofFn (answers' j)) := fun ⟨_, h₂, h₃⟩ =>
          hcond ⟨Fin.ext (by simpa [forkIndexCode] using h₂), fun h => h₃ (by rw [h])⟩
        have hr : ¬(some j' = some j ∧ answers j ≠ answers' j) := fun ⟨h₁, h₂⟩ =>
          hcond ⟨Option.some_injective _ h₁, h₂⟩
        simp only [hl, hr, ite_false]
        cases coin <;> simp [ofBits]

private noncomputable def pbsForkBranchPMF (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (n : ℕ) (coin : Bool)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (Qs Qro : ℕ) (y : F.Carrier d × F.Carrier d) :
    PMF (ZMod (F.order d) ⊕ ZMod (F.order d)) :=
  (Forking.fork (FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) y)
    (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (Qro + 1)
      (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A))).map
    fun result => match result with
      | none => if coin then .inr 0 else .inl 0
      | some (_, ((_, o₁), _), ((_, o₂), _)) =>
          pbsBranchExtract d hm coin y o₁.commitment o₁.challenge o₁.response o₂.challenge
            o₂.response

private theorem map_eval_pbsForkPairFromKey {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) (hm : 2 ^ width n ≤ F.order d)
    (y : F.Carrier d × F.Carrier d) (coin : Bool) :
    (ProbComp.eval (F.pbsForkPairFromKey machine c e keyC keyD width n d
        (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coin)).map
        (fun guess =>
          let g := (ofBits guess : ZMod (F.order d))
          if coin then (Sum.inr g : ZMod (F.order d) ⊕ ZMod (F.order d)) else Sum.inl g) =
      pbsForkBranchPMF d hm n coin
        (F.pbsDecodedForger d (savedCoinForger machine (encBitString (width n))
          c e keyC keyD n))
        (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n) y := by
  simp only [pbsForkPairFromKey, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    eval_replicate_pbsSampledTranscript n d hm, ProbComp.eval_replicate_sampleList, PMF.bind_map]
  simp only [pbsForkBranchPMF, Probability.Forking.fork, Probability.Forking.onTapes,
    FiatShamir.coins, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
    PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
  refine congrArg _ (funext fun tape => congrArg _ (funext fun transcripts =>
    congrArg _ (funext fun answers => congrArg _ (funext fun answers' => ?_))))
  have hlen : savedCoinBudget c e keyC keyD n ≤ (List.ofFn transcripts).length := by simp
  rw [eval_pbsForkPass F machine c e keyC keyD n d hm y tape (List.ofFn transcripts) hlen
    answers (Classical.arbitrary _), PMF.pure_bind, take_append_drop_forkRunWords,
    eval_pbsForkPass F machine c e keyC keyD n d hm y tape (List.ofFn transcripts) hlen
    _ (Classical.arbitrary _), PMF.pure_bind]
  congr 1
  rw [pbsForkOutput_eq_fork d hm coin (F.pbsDecodedForger d (savedCoinForger machine
    (encBitString (width n)) c e keyC keyD n)) (y, tape, List.ofFn transcripts) answers answers']
  cases (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n)))
      (savedCoinBudget c e keyC keyD n + 1)
      (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
        (F.pbsDecodedForger d (savedCoinForger machine (encBitString (width n))
          c e keyC keyD n)))
      (y, tape, List.ofFn transcripts) answers).1 with
  | none => rfl
  | some j =>
    by_cases h :
        (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n)))
            (savedCoinBudget c e keyC keyD n + 1)
            (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
              (F.pbsDecodedForger d (savedCoinForger machine (encBitString (width n))
                c e keyC keyD n)))
            (y, tape, List.ofFn transcripts)
            (Forking.splice j answers answers')).1 = some j ∧
          answers j ≠ answers' j <;>
      simp [h]

private noncomputable def pbsIdealAdversaryGame {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (d : F.Desc) (n : ℕ) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let coin ← PMF.uniformOfFintype Bool
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let y := if coin then (β • F.generator d, α • F.generator d)
    else (α • F.generator d, β • F.generator d)
  let guess ← ProbComp.eval (F.pbsForkPairFromKey machine c e keyC keyD width n d
    (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coin)
  return decide ((ofBits guess : ZMod (F.order d)) = α)

private theorem closeTo_pbsIdealAdversaryGame_discreteLogGame {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (d : F.Desc) (n : ℕ) :
    CloseTo (pbsIdealAdversaryGame machine c e keyC keyD width d n)
      (F.discreteLogGame (fun _ => PMF.pure d)
        (F.pbsForkingAdversary machine c e keyC keyD width) n) (1 / 2 ^ n : ℝ≥0) := by
  have hrew : F.discreteLogGame (fun _ => PMF.pure d)
      (F.pbsForkingAdversary machine c e keyC keyD width) n =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype Bool).bind fun coin =>
          ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun β =>
            let y := if coin then (β • F.generator d, α • F.generator d)
              else (α • F.generator d, β • F.generator d)
            (ProbComp.eval (F.pbsForkPairFromKey machine c e keyC keyD width n d
              (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coin)).map fun guess =>
              decide ((ofBits guess : ZMod (F.order d)) = α) := by
    simp only [discreteLogGame, pbsForkingAdversary, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.pure_bind, ProbComp.eval_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun α => ?_)
    rw [← eval_sampleList_one_eq_bool, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun coinWord => ?_)
    simp only [Function.comp_def, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun β => ?_)
    cases coinWord == [true] <;>
      (simp only [F.smul_encode]; rw [← PMF.bind_pure_comp]; rfl)
  rw [pbsIdealAdversaryGame, hrew]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp]
  exact CloseTo.bind_right _ fun _ _ => CloseTo.bind_right _ fun _ _ =>
    (F.closeTo_uniform_sampleExp n d).bind_left _

private theorem pbsFork_pointwise_le {m q : ℕ} (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (x α : ZMod (F.order d)) (coins : A.Coins)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (answers answers' : Fin (q + 1) → BitString m) :
    let fp := FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A
    let y : F.Carrier d × F.Carrier d := (x • F.generator d, α • F.generator d)
    let r₁ := OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1) fp
      (y, coins, trs) answers
    let r₂ := OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1) fp
      (y, coins, trs) (Probability.Forking.splice (r₁.1.getD 0) answers answers')
    let ext₁ := match r₁.1 with
      | none => Sum.inl (0 : ZMod (F.order d))
      | some j => if r₂.1 = some j ∧ answers j ≠ answers' j then
          F.pbsWordExtract d hm y r₁.2.1.2.commitment r₁.2.1.2.challenge r₁.2.1.2.response
            r₂.2.1.2.challenge r₂.2.1.2.response else Sum.inl 0
    let bF := match r₁.1 with
      | none => Sum.inl (0 : ZMod (F.order d))
      | some j => if r₂.1 = some j ∧ answers j ≠ answers' j then
          pbsBranchExtract d hm false y r₁.2.1.2.commitment r₁.2.1.2.challenge
            r₁.2.1.2.response r₂.2.1.2.challenge r₂.2.1.2.response else Sum.inl 0
    let bT := match r₁.1 with
      | none => Sum.inr (0 : ZMod (F.order d))
      | some j => if r₂.1 = some j ∧ answers j ≠ answers' j then
          pbsBranchExtract d hm true y r₁.2.1.2.commitment r₁.2.1.2.challenge
            r₁.2.1.2.response r₂.2.1.2.challenge r₂.2.1.2.response else Sum.inr 0
    (if decide (F.PbsOrWitnessRel d ext₁ y) then (1 : ℝ≥0∞) else 0) ≤
      (if decide (bF = .inl x) then 1 else 0) + (if decide (bT = .inr α) then 1 else 0) := by
  dsimp only
  rcases hidx₁ : (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
      (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A)
      ((x • F.generator d, α • F.generator d), coins, trs) answers).1 with _ | j
  · simp only [PbsOrWitnessRel, (F.smul_generator_injective d).eq_iff, Sum.inl.injEq]
    exact le_self_add
  · rw [Option.getD_some]
    by_cases hcond : (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A)
        ((x • F.generator d, α • F.generator d), coins, trs)
        (Probability.Forking.splice j answers answers')).1 = some j ∧ answers j ≠ answers' j
    · simp only [hcond.1, eq_true hcond.2, and_self, ↓reduceIte, pbsWordExtract, pbsBranchExtract,
        Bool.false_eq_true]
      set r₁ := OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A)
        ((x • F.generator d, α • F.generator d), coins, trs) answers
      set r₂ := OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (q + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A)
        ((x • F.generator d, α • F.generator d), coins, trs)
        (Probability.Forking.splice j answers answers')
      set s₁ := F.decodePbsSignature d r₁.2.1.2.response
      set s₂ := F.decodePbsSignature d r₂.2.1.2.response
      by_cases hω : s₁.omega ≠ s₂.omega
      · simp only [eq_true hω, ↓reduceIte, PbsOrWitnessRel, (F.smul_generator_injective d).eq_iff,
          Sum.inl.injEq]
        by_cases hx : extractDlog s₁.rho s₁.omega s₂.rho s₂.omega = x <;> simp [hx]
      · have hv₁ := forkingAlgorithm_win_accepts d hm A _ coins trs answers _ hidx₁
        have hv₂ := forkingAlgorithm_win_accepts d hm A _ coins trs
          (Probability.Forking.splice j answers answers') _ hcond.1
        have hsp : Probability.Forking.splice j answers answers' j = answers' j := by
          simp [Probability.Forking.splice]
        rw [hsp] at hv₂
        change (F.pbsWordSigma d hm).Accepts _ _ _ _ at hv₁ hv₂
        rw [pbsWordSigma_accepts_iff] at hv₁ hv₂
        have hchal₁ : s₁.omega + s₁.delta = F.challengeEmbedding d hm (answers j) := by
          simpa [s₁, r₁] using hv₁.2.2
        have hchal₂ : s₂.omega + s₂.delta = F.challengeEmbedding d hm (answers' j) := by
          simpa [s₂, r₂] using hv₂.2.2
        have hδ : s₁.delta ≠ s₂.delta := fun h =>
          (F.challengeEmbedding d hm).injective.ne hcond.2
            (hchal₁.symm.trans ((by rw [not_not.mp hω, h] :
              s₁.omega + s₁.delta = s₂.omega + s₂.delta).trans hchal₂))
        simp only [hω, ↓reduceIte, eq_true hδ, PbsOrWitnessRel,
          (F.smul_generator_injective d).eq_iff, Sum.inr.injEq]
        by_cases hα : extractDlog s₁.sigma s₁.delta s₂.sigma s₂.delta = α <;> simp [hα]
    · simp only [hcond, ite_false, PbsOrWitnessRel, (F.smul_generator_injective d).eq_iff,
        Sum.inl.injEq]
      exact le_self_add

private theorem pbsIdealAdversaryGame_eq {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (d : F.Desc) (n : ℕ) (hm : 2 ^ width n ≤ F.order d) :
    let A := F.pbsDecodedForger d (savedCoinForger machine (encBitString (width n))
      c e keyC keyD n)
    let B := savedCoinBudget c e keyC keyD n
    pbsIdealAdversaryGame machine c e keyC keyD width d n true =
      (2 : ℝ≥0∞)⁻¹ * (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun x =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (pbsForkBranchPMF d hm n false A B B (x • F.generator d, α • F.generator d)).map
            fun g => decide (g = .inl x)) true +
      (2 : ℝ≥0∞)⁻¹ * (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun x =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (pbsForkBranchPMF d hm n true A B B (x • F.generator d, α • F.generator d)).map
            fun g => decide (g = .inr α)) true := by
  let A := F.pbsDecodedForger d (savedCoinForger machine (encBitString (width n))
    c e keyC keyD n)
  let B := savedCoinBudget c e keyC keyD n
  have hsplit : ∀ coin : Bool,
      (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          let y := if coin then (β • F.generator d, α • F.generator d)
            else (α • F.generator d, β • F.generator d)
          (ProbComp.eval (F.pbsForkPairFromKey machine c e keyC keyD width n d
            (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coin)).map fun g =>
            decide ((ofBits g : ZMod (F.order d)) = α)) =
      if coin then
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
            (pbsForkBranchPMF d hm n true A B B (x • F.generator d, α • F.generator d)).map
              fun g => decide (g = .inr α)
      else
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
            (pbsForkBranchPMF d hm n false A B B (x • F.generator d, α • F.generator d)).map
              fun g => decide (g = .inl x) := by
    intro coin; cases coin
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine congrArg _ (funext fun x => congrArg _ (funext fun α => ?_))
      have hmap := map_eval_pbsForkPairFromKey machine c e keyC keyD width n d hm
        (x • F.generator d, α • F.generator d) false
      simp only [Bool.false_eq_true, ↓reduceIte] at hmap
      rw [← hmap, PMF.map_comp]
      simp [Function.comp_def]
    · simp only [↓reduceIte]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun x => congrArg _ (funext fun α => ?_))
      have hmap := map_eval_pbsForkPairFromKey machine c e keyC keyD width n d hm
        (x • F.generator d, α • F.generator d) true
      simp only [↓reduceIte] at hmap
      rw [← hmap, PMF.map_comp]
      simp [Function.comp_def]
  simp only [pbsIdealAdversaryGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d))) (PMF.uniformOfFintype Bool)]
  rw [PMF.bind_apply]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_bool,
    Bool.false_eq_true, ↓reduceIte]
  have hfl := congrArg (· true) (hsplit false)
  have htr := congrArg (· true) (hsplit true)
  simp only [Bool.false_eq_true, ↓reduceIte, ← PMF.bind_pure_comp,
    Function.comp_def] at hfl htr ⊢
  rw [hfl, htr]

private noncomputable def pbsForkExtractBool (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    {ι α β : Type} (y : F.Carrier d × F.Carrier d)
    (res : Option (ι × ((α × ForkingReduction.Outcome (List Bool)
      (F.Carrier d × CommitPair (F.Carrier d)) (BitString m) PbsSignatureWord) × β) ×
      ((α × ForkingReduction.Outcome (List Bool) (F.Carrier d × CommitPair (F.Carrier d))
        (BitString m) PbsSignatureWord) × β))) : Bool :=
  match res with
  | none => false
  | some (_, ((_, o₁), _), ((_, o₂), _)) =>
      decide (F.PbsOrWitnessRel d (F.pbsWordExtract d hm y o₁.commitment o₁.challenge
        o₁.response o₂.challenge o₂.response) y)

private theorem fork_isSome_le_extract (n : ℕ) (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (Qs Qro : ℕ) :
    (Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (Qro + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A))).map
      Option.isSome true ≤
    (F.pbsIdealWitnessKeyGen d).bind (fun key =>
      (Forking.fork (FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
        (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (Qro + 1)
          (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A))).map
        (pbsForkExtractBool d hm key.2)) true := by
  have hfork : Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (Qro + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A)) =
      (F.pbsIdealWitnessKeyGen d).bind fun key =>
        Forking.fork (FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
          (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (Qro + 1)
            (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A)) := by
    simp only [Forking.fork, PMF.monad_bind_eq_bind, PMF.bind_bind]
  rw [hfork, PMF.map_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun key hkey => ?_
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun result hresult => ?_
  rcases result with _ | ⟨j, ⟨⟨_, o₁⟩, _⟩, ⟨⟨_, o₂⟩, _⟩⟩
  · simp [pbsForkExtractBool]
  · obtain ⟨s, hs, hpt, hne, hv₁, hv₂⟩ := ForkingReduction.exists_of_mem_support_fork
      (first := FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
      (FiatShamir.signer (F.pbsHashPointEmbedding d))
      (fun s => FiatShamir.check (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) s.1)
      (fun _ => FiatShamir.rejectsProgrammed (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) _)
      (fun s => A.forge s.1 s.2.1) (fun s => s.2.2) hresult
    simp only [FiatShamir.coins, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
    obtain ⟨_, -, _, -, rfl⟩ := hs
    have ht : o₁.commitment = o₂.commitment :=
      congrArg Prod.snd ((F.pbsHashPointEmbedding d).injective hpt)
    have hw := (F.pbsWordSigma_specialSoundness d hm).specialSoundOn
      (F.pbsIdealWitnessKeyGen d) key hkey o₁.commitment o₁.challenge o₁.response o₂.challenge
      o₂.response hne hv₁ (by rwa [ht])
    simp [pbsForkExtractBool, hw]

private theorem fork_le_two_mul_ideal {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (d : F.Desc) (n : ℕ) (hm : 2 ^ width n ≤ F.order d) :
    let A := F.pbsDecodedForger d (savedCoinForger machine (encBitString (width n))
      c e keyC keyD n)
    let B := savedCoinBudget c e keyC keyD n
    (Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm) A (B + B) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n))) (B + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A))).map
      Option.isSome true ≤
    2 * (pbsIdealAdversaryGame machine c e keyC keyD width d n true) := by
  let A := F.pbsDecodedForger d (savedCoinForger machine (encBitString (width n))
    c e keyC keyD n)
  let B := savedCoinBudget c e keyC keyD n
  refine (fork_isSome_le_extract n d hm A B B).trans ?_
  rw [pbsIdealAdversaryGame_eq machine c e keyC keyD width d n hm, ← mul_add, ← mul_assoc]
  rw [show (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 from ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_mul]
  have hbound : ∀ x α : ZMod (F.order d),
      ((Forking.fork (FiatShamir.coins (pbsSampledSimulate F n d hm) A (B + B)
          (x • F.generator d, α • F.generator d))
        (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n))) (B + 1)
          (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A))).map
        (pbsForkExtractBool d hm (x • F.generator d, α • F.generator d))) true ≤
      ((pbsForkBranchPMF d hm n false A B B (x • F.generator d, α • F.generator d)).map fun g =>
        decide (g = .inl x)) true +
      ((pbsForkBranchPMF d hm n true A B B (x • F.generator d, α • F.generator d)).map fun g =>
        decide (g = .inr α)) true := by
    intro x α
    simp only [pbsForkBranchPMF, Probability.Forking.fork, Probability.Forking.onTapes,
      FiatShamir.coins, PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_apply,
      PMF.pure_apply]
    simp_rw [← tsum_add, ← mul_add]
    simp_rw [← tsum_add, ← mul_add]
    simp_rw [← tsum_add, ← mul_add]
    simp_rw [← tsum_add, ← mul_add]
    refine tsum_le_tsum fun coins => mul_le_mul' le_rfl
      (tsum_le_tsum fun trs => mul_le_mul' le_rfl
        (tsum_le_tsum fun ans => mul_le_mul' le_rfl
          (tsum_le_tsum fun ans' => mul_le_mul' le_rfl ?_)))
    have hp := pbsFork_pointwise_le d hm A x α coins (List.ofFn trs) ans ans'
    dsimp only at hp
    have htd : ∀ (p : Prop) [Decidable p], (true = decide p) = (decide p = true) :=
      fun _ _ => propext eq_comm
    simp only [pbsForkExtractBool, htd]
    cases h1 : (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n))) (B + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A)
        ((x • F.generator d, α • F.generator d), coins, List.ofFn trs) ans).1 with
    | none => simp
    | some j =>
      by_cases h2 : (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n)))
          (B + 1) (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d)
            (F.pbsWordSigma d hm) A)
          ((x • F.generator d, α • F.generator d), coins, List.ofFn trs)
          (Forking.splice j ans ans')).1 = some j ∧ ans j ≠ ans' j
      · simpa [h1, h2] using hp
      · simp [h2]
  simp only [pbsIdealWitnessKeyGen, Function.comp_def, PMF.bind_bind, PMF.bind_map,
    PMF.bind_apply]
  simp_rw [← tsum_add, ← mul_add]
  simp_rw [← tsum_add, ← mul_add]
  dsimp only [A, B, Prod.snd] at hbound ⊢
  exact tsum_le_tsum fun x => mul_le_mul' le_rfl
    (tsum_le_tsum fun α => mul_le_mul' le_rfl (hbound x α))

/-- Concrete word-ROM EUF-CMA bound for `pbsWordROMScheme` targeting the strict-PPT simulator
`pbsSampledSimulate` and an arbitrary upper bound `succ ≠ ⊤` on the fork probability of
`FiatShamir.forkingProgram`. -/
theorem succProbability_eufCmaGame_pbsWordROMScheme_sampled_le (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) {succ : ℝ≥0∞} (hsucc : succ ≠ ⊤)
    (hfork : (Forking.fork ((F.pbsIdealWitnessKeyGen d).bind fun key =>
        FiatShamir.coins (pbsSampledSimulate F n d hm) A (Qs + Qro) key.2)
      (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString m)) (Qro + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A))).map
      Option.isSome true ≤ succ) :
    (Game.succProbability (eufCmaGame (F.pbsWordROMScheme d hm) A) : ℝ) ≤
      Qs * (Qs + Qro) / F.order d + (Qs + Qro) * (3 / 2 ^ n) + (Qro + 1) / 2 ^ m +
        √((Qro + 1) * succ.toReal) := by
  have hq : (F.order d : ℝ≥0) ≠ 0 := by exact_mod_cast (F.prime_order d).ne_zero
  have h := succProbability_eufCmaGame_le_fork_of_closeTo (P := F.pbsWordSigma d hm)
    (δ := (F.order d : ℝ≥0)⁻¹) (δsim := 3 / 2 ^ n) (F.pbsHashPointEmbedding d)
    (fun _ hkey => F.mem_support_pbsIdealWitnessKeyGen d hkey)
    (F.pbsWordSigma_specialHVZK d hm)
    (fun key _ => closeTo_simulateConversation_pbsSampledSimulate F n d hm key.2)
    (fun key _ t => by
      rw [ENNReal.coe_inv hq, ENNReal.coe_natCast]
      exact F.pbsWordSigma_commit_map_fst_le d hm key.1 key.2 t)
    A hA hsucc hfork
  simpa only [pbsWordROMScheme, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_one,
    NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat, ← div_eq_mul_inv,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h

/-- **Abe–Okamoto static-info signatures are EUF-CMA secure in the random-oracle model under
the discrete-logarithm assumption** (Abe–Okamoto CRYPTO 2000; [BonehShoup2023], Section 19.6;
[BellareNeven2006], Lemma 1).

**Scope:** this proves `ROMSignature.EUFCMA` for static-info unblinded signing on a shared public
tag `z` (`pbsStaticInfoNativeROMScheme`), not concurrent poly-many interactive OMUF (which is
strictly stronger and insecure under plain `DiscreteLog` due to ROS attacks). -/
theorem DiscreteLog.eufCma_pbsStaticInfoNativeROMScheme {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.pbsStaticInfoNativeROMScheme n (description n) (width n)) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨k, Control, hfinite, machine, c, e, keyC, keyD, -, hgame⟩ :=
    F.exists_closeTo_wordEufCmaGame_pbsStaticInfoNativeROMScheme description hdescription width hwq
      hprogram
  have hadversary := F.isPPTOn_pbsForkingAdversary machine c e keyC keyD hwidth
  have hbreak := hDL _ hadversary
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hbound : ∀ n, (Game.succProbability (wordEufCmaGame (encBitString (width n))
      (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) (program n)) : ℝ) ≤
      savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) / 2 ^ width n +
        (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) * (3 / 2 ^ n) +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          (2 * Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.pbsForkingAdversary machine c e keyC keyD width) n) + 2 / 2 ^ n)) +
        (3 * savedCoinBudget c e keyC keyD n + 2) / 2 ^ n := by
    intro n
    obtain ⟨hcall, hclose⟩ := hgame n
    have hworld := Game.coe_succProbability_le_add_of_advantage_le
      (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
    have hforgery := succProbability_eufCmaGame_pbsWordROMScheme_sampled_le n (description n)
      (hwq n) _ (F.callBounded_pbsDecodedForger (description n) hcall)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (PMF.apply_ne_top _ _))
      (fork_le_two_mul_ideal machine c e keyC keyD width (description n) n (hwq n))
    have hdl := Game.coe_succProbability_le_add_of_advantage_le
      (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp
        (closeTo_pbsIdealAdversaryGame_discreteLogGame machine c e keyC keyD width
          (description n) n)))
    have hdl2 : (2 * pbsIdealAdversaryGame machine c e keyC keyD width
        (description n) n true).toReal ≤
        2 * (Game.succProbability (F.discreteLogGame (fun k => PMF.pure (description k))
          (F.pbsForkingAdversary machine c e keyC keyD width) n) : ℝ) + 2 / 2 ^ n := by
      simp only [discreteLogGame] at hdl ⊢
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← Game.coe_succProbability_ennreal,
        ENNReal.coe_toReal]
      have h2 : (2 : ℝ) * ((1 / 2 ^ n : ℝ≥0) : ℝ) = 2 / 2 ^ n := by push_cast; ring
      linarith
    have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdl2
      (by positivity : 0 ≤ (savedCoinBudget c e keyC keyD n + 1 : ℝ)))
    have hq : (savedCoinBudget c e keyC keyD n *
        (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) : ℝ) /
          F.order (description n) ≤
        savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) / 2 ^ width n := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast hwq n
    have hδ : ((((3 * savedCoinBudget c e keyC keyD n + 2 : ℕ) : ℝ≥0) *
        (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ) =
        (3 * savedCoinBudget c e keyC keyD n + 2) / 2 ^ n := by
      push_cast; ring
    rw [hδ] at hworld
    linarith
  negligible using hbound

end Law

end ForgingAdversary

/-! ### Part 3: Boundary refutations -/

section Boundaries

/-- **Necessity of the shared tag `z₀ = z₁` for partial blindness**: if session `0` uses tag
`z₀` and session `1` uses a distinct tag `z₁ ≠ z₀`, there exist `(H, signer, D)` achieving exact
distinguishing advantage `1` at every security parameter `n`. -/
theorem not_partialBlindness_diffTag (d : F.Desc) {z₀ z₁ : F.Carrier d} (hz : z₀ ≠ z₁) :
    ∃ (pk : F.Carrier d) (m₀ m₁ : List Bool) (H : List Bool → List Bool)
      (signer : PbsWordBlindSigner (F.Carrier d) Unit Unit Unit)
      (D : PbsWordBlindnessView Unit → Game), ∀ n : ℕ,
      Game.advantage
        ((F.pbsTwoSessionDiffTagWordView n d pk z₀ z₁ m₀ m₁ H signer false).bind D)
        ((F.pbsTwoSessionDiffTagWordView n d pk z₀ z₁ m₀ m₁ H signer true).bind D) = 1 := by
  let H' : List Bool → List Bool := fun w =>
    let p := (Decoder.bits.pair Decoder.bits).decode w
    if p.2 == delimit (F.encode d z₀) then [true] else []
  let signer : PbsWordBlindSigner (F.Carrier d) Unit Unit Unit :=
    { init := PMF.pure (⟨0, 0⟩, ())
      resp0 := fun _ e => PMF.pure (⟨[], e, [], []⟩, ⟨0, 0⟩, ())
      resp1 := fun _ e => PMF.pure (⟨[], e, [], []⟩, ()) }
  let D : PbsWordBlindnessView Unit → Game := fun view =>
    PMF.pure (match view.sigs with | some (s₀, _) => F.pbsVerifyWord d s₀ [true] | none => false)
  refine ⟨0, [], [], H', signer, D, fun n => ?_⟩
  have hvalid : ∀ (zv : F.Carrier d) (e : List Bool),
      F.pbsViewValidWord d (F.encode d 0) (F.encode d zv)
        (F.toPbsCommitPairWord d ⟨0, 0⟩) e ⟨[], e, [], []⟩ = true := fun zv e => by
    rw [F.pbsViewValidWord_eq_true_iff]
    refine ⟨?_, ?_, ?_⟩ <;> simp [decodePbsSignerResp, ofBits]
  have hdec : ∀ (cmW : PbsCommitPairWord) (zv : F.Carrier d),
      ((Decoder.bits.pair Decoder.bits).decode (encPbsHashInput (cmW, F.encode d zv, []))).2 =
        delimit (F.encode d zv) := fun cmW zv => by
    rw [show encPbsHashInput (cmW, F.encode d zv, []) =
      encProd encBits encBits (encPbsCommitPairWord cmW, delimit (F.encode d zv)) by
        simp [encPbsHashInput, encProd_apply], Decoder.decode_enc]
  have hH0 : ∀ cmW, H' (encPbsHashInput (cmW, F.encode d z₀, [])) = [true] := fun cmW => by
    simp only [H', hdec, beq_self_eq_true, ↓reduceIte]
  have hH1 : ∀ cmW, H' (encPbsHashInput (cmW, F.encode d z₁, [])) = [] := fun cmW => by
    have hne : delimit (F.encode d z₁) ≠ delimit (F.encode d z₀) := fun h => by
      have h' : encProd encBits encBits (F.encode d z₁, []) =
          encProd encBits encBits (F.encode d z₀, []) := by simpa [encProd_apply] using h
      have hd1 := congrArg (fun l => ((Decoder.bits.pair Decoder.bits).decode l).1) h'
      exact hz (F.encode_injective d (by simpa only [Decoder.decode_enc] using hd1)).symm
    simp only [H', hdec, beq_iff_eq, hne, ↓reduceIte]
  have hsum : ∀ (eps : List Bool) (bcW : PbsBlindingCoinsWord),
      F.pbsVerifyWord d (F.pbsUnblindWord d ⟨[], F.pbsBlindChallengeWord d eps bcW, [], []⟩ bcW)
        [true] = decide ((ofBits eps : ZMod (F.order d)) = ofBits [true]) := fun eps bcW => by
    have hlhs : ((ofBits (F.pbsBlindChallengeWord d eps bcW) : ZMod (F.order d)) +
        ofBits bcW.t₂) + ((ofBits ([] : List Bool) : ZMod (F.order d)) + ofBits bcW.t₄) =
        ofBits eps := by rw [pbsBlindChallengeWord_cast]; simp [ofBits]; ring
    rw [Bool.eq_iff_iff, decide_eq_true_eq, F.pbsVerifyWord_eq_true_iff, F.pbsUnblindWord_eq,
      decodePbsSignature_toWord]
    simpa only [unblind, decodePbsSignerResp, decodePbsBlindingCoins] using
      iff_of_eq (congrArg (· = (ofBits [true] : ZMod (F.order d))) hlhs)
  have h01 : decide ((ofBits ([] : List Bool) : ZMod (F.order d)) = ofBits [true]) = false :=
    decide_eq_false (by simp [ofBits])
  have hT : (F.pbsTwoSessionDiffTagWordView n d 0 z₀ z₁ [] [] H' signer false).bind D =
      PMF.pure true := by
    simp only [pbsTwoSessionDiffTagWordView, signer, D, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, Bool.false_eq_true, hH0, hH1,
      hvalid, Bool.and_self, ↓reduceIte, hsum, decide_true, PMF.bind_const]
  have hF : (F.pbsTwoSessionDiffTagWordView n d 0 z₀ z₁ [] [] H' signer true).bind D =
      PMF.pure false := by
    simp only [pbsTwoSessionDiffTagWordView, signer, D, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, hH0, hH1, hvalid, Bool.and_self,
      ↓reduceIte, hsum, h01, PMF.bind_const]
  rw [hT, hF, Game.advantage]
  simp [Game.succProbability]

private noncomputable def constGroupForger (d₀ : F.Desc) (width : ℕ → ℕ)
    (n : ℕ) (pkz : List Bool) : WordOracleComp Bool (List Bool × List Bool) := do
  let (pk, z) := (Decoder.bits.pair Decoder.bits).decode pkz
  let k := ((List.range (F.order d₀)).find?
    fun i => F.smul (d₀, i, F.encode d₀ (F.generator d₀)) == pk).getD 0
  let scW : PbsSignerCoinsWord := ⟨[], [], []⟩
  let cmW := F.pbsSignerCommitWord d₀ z scW
  let eps ← List.take (width n) <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
      (true, encPbsHashInput (cmW, z, []))
  let resp := F.pbsSignerRespondWord d₀ k.bits eps scW
  return ([], encPbsSignatureWord ⟨resp.r, resp.c, resp.s, resp.d⟩)

private theorem computableInPolyTime_constGroupPrep (d₀ : F.Desc) :
    ComputableInPolyTime (fun p : ℕ × List Bool =>
      let (_, z) := (Decoder.bits.pair Decoder.bits).decode p.2
      encPbsHashInput (F.pbsSignerCommitWord d₀ z ⟨[], [], []⟩, z, []))
      (encProd encUnary encBits) encBits := by
  have hz : ComputableInPolyTime (fun p : ℕ × List Bool =>
      ((Decoder.bits.pair Decoder.bits).decode p.2).2) (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp
      ((Decoder.bits.pair Decoder.bits).computableInPolyTime.comp
        (ComputableInPolyTime.snd encUnary encBits))
  have hsc : ComputableInPolyTime (fun _ : ℕ × List Bool => (⟨[], [], []⟩ : PbsSignerCoinsWord))
      (encProd encUnary encBits) encPbsSignerCoinsWord :=
    ComputableInPolyTime.const _
  have hcm := F.computableInPolyTime_pbsSignerCommitWord (ComputableInPolyTime.const d₀) hz hsc
  exact ComputableInPolyTime.encoding_comp (output := encPbsHashInput)
    (hcm.prod (hz.prod (ComputableInPolyTime.const [])))

private theorem computableInPolyTime_constGroupFind (d₀ : F.Desc) :
    ComputableInPolyTime (fun p : ℕ × List Bool =>
      ((List.range (F.order d₀)).find? fun i =>
        F.smul (d₀, i, F.encode d₀ (F.generator d₀)) ==
          ((Decoder.bits.pair Decoder.bits).decode p.2).1).getD 0)
      (encProd encUnary encBits) encNat := by
  let E := encProd encUnary encBits
  have hdec : ComputableInPolyTime (fun p : ℕ × List Bool =>
      ((Decoder.bits.pair Decoder.bits).decode p.2).1) E encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp
      ((Decoder.bits.pair Decoder.bits).computableInPolyTime.comp
        (ComputableInPolyTime.snd encUnary encBits))
  have hpred0 := (F.computableInPolyTime_smul_comp (ComputableInPolyTime.const d₀)
    (ComputableInPolyTime.snd E encNat)
    (ComputableInPolyTime.const (F.encode d₀ (F.generator d₀)))).beq
    (hdec.comp (ComputableInPolyTime.fst E encNat))
  have hpred : ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ =>
      F.smul (d₀, p.2, F.encode d₀ (F.generator d₀)) ==
        ((Decoder.bits.pair Decoder.bits).decode p.1.2).1) (encProd E encNat) encBool := by
    simpa only [Function.comp_def] using hpred0
  have hf := ComputableInPolyTime.findWithInput
    (test := fun a i => F.smul (d₀, i, F.encode d₀ (F.generator d₀)) ==
      ((Decoder.bits.pair Decoder.bits).decode a.2).1)
    (ComputableInPolyTime.const (encOut := encList encNat) (List.range (F.order d₀)) :
      ComputableInPolyTime _ E (encList encNat))
    hpred
  exact ComputableInPolyTime.optionGetDWithInput hf (ComputableInPolyTime.const 0)

private theorem isOraclePPT_constGroupForger (d₀ : F.Desc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits) (constGroupForger F d₀ width) := by
  let E := encProd encUnary encBits
  have hq := IsOraclePPTOn.query_take true (computableInPolyTime_constGroupPrep F d₀)
    (hwidth.comp (ComputableInPolyTime.fst encUnary encBits))
  have hfind := computableInPolyTime_constGroupFind F d₀
  let houtFn : (ℕ × List Bool) → List Bool → List Bool × List Bool := fun a eps =>
    let k := ((List.range (F.order d₀)).find? fun i =>
      F.smul (d₀, i, F.encode d₀ (F.generator d₀)) ==
        ((Decoder.bits.pair Decoder.bits).decode a.2).1).getD 0
    let resp := F.pbsSignerRespondWord d₀ k.bits eps ⟨[], [], []⟩
    ([], encPbsSignatureWord ⟨resp.r, resp.c, resp.s, resp.d⟩)
  have hk : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
      (((List.range (F.order d₀)).find? fun i =>
        F.smul (d₀, i, F.encode d₀ (F.generator d₀)) ==
          ((Decoder.bits.pair Decoder.bits).decode p.1.2).1).getD 0).bits)
      (encProd E encBits) encBits :=
    ComputableInPolyTime.natBits.comp (hfind.comp (ComputableInPolyTime.fst E encBits))
  have hresp := F.computableInPolyTime_pbsSignerRespondWord (ComputableInPolyTime.const d₀) hk
    (ComputableInPolyTime.snd E encBits) (ComputableInPolyTime.const ⟨[], [], []⟩)
  have hsig : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => (houtFn p.1 p.2).2)
      (encProd E encBits) encBits :=
    ComputableInPolyTime.encoding_comp (output := encPbsSignatureWord)
      (encPbsSignatureWord_mk_polyTime
        ((by fun_prop : ComputableInPolyTime (fun r : PbsSignerRespWord => r.r)
          encPbsSignerRespWord encBits).comp hresp)
        ((by fun_prop : ComputableInPolyTime (fun r : PbsSignerRespWord => r.c)
          encPbsSignerRespWord encBits).comp hresp)
        ((by fun_prop : ComputableInPolyTime (fun r : PbsSignerRespWord => r.s)
          encPbsSignerRespWord encBits).comp hresp)
        ((by fun_prop : ComputableInPolyTime (fun r : PbsSignerRespWord => r.d)
          encPbsSignerRespWord encBits).comp hresp))
  have hout : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => houtFn p.1 p.2)
      (encProd E encBits) (encProd encBits encBits) :=
    (ComputableInPolyTime.const []).prod hsig
  have hbw := hq.bind_with (second := fun a eps => pure (houtFn a eps)) hout.isOraclePPTOn
  exact hbw.congr fun ⟨n, pkz⟩ => by
    simp only [constGroupForger, Function.comp_def, bind_pure_comp, Functor.map_map, houtFn]
    intro _ _ _
    trivial

private theorem constGroupForger_verify (d₀ : F.Desc) (x α : ZMod (F.order d₀)) (w : ℕ)
    (eps : BitString w) :
    let pk := F.encode d₀ (x • F.generator d₀)
    let z := F.encode d₀ (α • F.generator d₀)
    let k := ((List.range (F.order d₀)).find?
      fun i => F.smul (d₀, i, F.encode d₀ (F.generator d₀)) == pk).getD 0
    let resp := F.pbsSignerRespondWord d₀ k.bits (List.ofFn eps) ⟨[], [], []⟩
    let sigW : PbsSignatureWord := ⟨resp.r, resp.c, resp.s, resp.d⟩
    F.pbsReconCommitWord d₀ pk z sigW = F.pbsSignerCommitWord d₀ z ⟨[], [], []⟩ ∧
      F.pbsVerifyWord d₀ sigW (List.ofFn eps) = true := by
  intro pk z k resp sigW
  have hex : ∃ i ∈ List.range (F.order d₀),
      F.smul (d₀, i, F.encode d₀ (F.generator d₀)) = pk :=
    ⟨x.val, List.mem_range.mpr (ZMod.val_lt x), by simp [pk, F.smul_encode]⟩
  obtain ⟨i₀, hi₀⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    (let ⟨i, hi, heq⟩ := hex; ⟨i, hi, beq_iff_eq.mpr heq⟩))
  have hk : k = i₀ := by simp [k, hi₀]
  have hsk : (ofBits i₀.bits : ZMod (F.order d₀)) • F.generator d₀ = x • F.generator d₀ := by
    have h0 : F.smul (d₀, i₀, F.encode d₀ (F.generator d₀)) = pk := by
      simpa using List.find?_some hi₀
    rw [F.smul_encode] at h0
    simpa only [ofBits_bits] using F.encode_injective d₀ h0
  have h0 := F.pbsVerifyWord_unblind_honest d₀ i₀.bits (x • F.generator d₀) (α • F.generator d₀)
    hsk ⟨[], [], []⟩ ⟨[], [], [], []⟩ (List.ofFn eps)
  have hbc0 : F.pbsBlindCommitWord d₀ pk z (F.pbsSignerCommitWord d₀ z ⟨[], [], []⟩)
      ⟨[], [], [], []⟩ = F.pbsSignerCommitWord d₀ z ⟨[], [], []⟩ := by
    rw [F.pbsSignerCommitWord_encode, F.pbsBlindCommitWord_encode]
    congr 1; ext <;> simp [blindCommit, decodePbsBlindingCoins, ofBits]
  have hresp0 : F.pbsSignerRespondWord d₀ i₀.bits
      (F.pbsBlindChallengeWord d₀ (List.ofFn eps) ⟨[], [], [], []⟩) ⟨[], [], []⟩ =
      F.pbsSignerRespondWord d₀ i₀.bits (List.ofFn eps) ⟨[], [], []⟩ := by
    have hc : ofBits (F.pbsBlindChallengeWord d₀ (List.ofFn eps) ⟨[], [], [], []⟩) =
        ofBits (List.ofFn eps) % F.order d₀ := by
      simp [pbsBlindChallengeWord, ofBits]
    simp [pbsSignerRespondWord, hc, Nat.add_mod]
  have hunb : ∀ r : PbsSignerRespWord, F.pbsUnblindWord d₀ r ⟨[], [], [], []⟩ =
      ⟨(ofBits r.r % F.order d₀).bits, (ofBits r.c % F.order d₀).bits,
        (ofBits r.s % F.order d₀).bits, (ofBits r.d % F.order d₀).bits⟩ := fun r => by
    have h0b : ofBits ([] : List Bool) = 0 := rfl
    ext <;> simp [pbsUnblindWord, h0b]
  have hsig : sigW = F.pbsUnblindWord d₀ (F.pbsSignerRespondWord d₀ i₀.bits
      (F.pbsBlindChallengeWord d₀ (List.ofFn eps) ⟨[], [], [], []⟩) ⟨[], [], []⟩)
      ⟨[], [], [], []⟩ := by
    rw [hresp0, hunb]
    simp [sigW, resp, hk, pbsSignerRespondWord, ofBits_bits]
  exact ⟨hsig.symm ▸ (h0.1.trans hbc0), hsig.symm ▸ h0.2⟩

private theorem constGroupForger_route (d₀ : F.Desc) (width : ℕ → ℕ) (n : ℕ)
    (x α : ZMod (F.order d₀)) :
    let pkz := encPbsKeyPairWord (F.encode d₀ (x • F.generator d₀),
      F.encode d₀ (α • F.generator d₀))
    let q := encPbsHashInput
      (F.pbsSignerCommitWord d₀ (F.encode d₀ (α • F.generator d₀)) ⟨[], [], []⟩,
        F.encode d₀ (α • F.generator d₀), [])
    let sigOf : BitString (width n) → PbsSignatureWord := fun eps =>
      let k := ((List.range (F.order d₀)).find? fun i =>
        F.smul (d₀, i, F.encode d₀ (F.generator d₀)) ==
          F.encode d₀ (x • F.generator d₀)).getD 0
      let resp := F.pbsSignerRespondWord d₀ k.bits (List.ofFn eps) ⟨[], [], []⟩
      ⟨resp.r, resp.c, resp.s, resp.d⟩
    routeWordProgram (encBitString (width n)) (constGroupForger F d₀ width n pkz) =
      liftOracleForger ((fun eps => ([], encPbsSignatureWord (sigOf eps))) <$>
        OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (width n))) (.inr q)) := by
  intro pkz q sigOf
  unfold constGroupForger
  rw [Decoder.decode_enc (Decoder.bits.pair Decoder.bits) _]
  simp only [routeWordProgram, liftOracleForger, wordQuery, ProbOracleComp.query,
    OracleComp.sumHandler, OracleComp.interpret_map, OracleComp.interpret_query,
    bind_pure_comp, Functor.map_map]
  refine congrArg (· <$> OracleComp.query (Sum.inr (Sum.inr q))) (funext fun eps => ?_)
  have hlen : List.take (width n) (List.ofFn eps) = List.ofFn eps :=
    List.take_of_length_le (by rw [List.length_ofFn])
  simp [sigOf, hlen]

private theorem constGroupForger_complete (d₀ : F.Desc) (width : ℕ → ℕ) (n : ℕ) :
    wordEufCmaGame (encBitString (width n)) (F.pbsStaticInfoNativeROMScheme n d₀ (width n))
      (constGroupForger F d₀ width n) = PMF.pure true := by
  simp only [wordEufCmaGame, worldGame, pbsStaticInfoNativeROMScheme, PMF.monad_bind_eq_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  simp only [pbsStaticInfoEncodedROMScheme, pbsStaticInfoKeyGen, ProbComp.eval_bind,
    eval_schnorrSigKeyGen, ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_pure_iff] at hkeys
  obtain ⟨pksk, ⟨x, -, hx⟩, zk, ⟨α, -, hα⟩, hkeysEq⟩ := hkeys
  subst hx; subst hα; subst hkeysEq
  let q := encPbsHashInput
    (F.pbsSignerCommitWord d₀ (F.encode d₀ (α • F.generator d₀)) ⟨[], [], []⟩,
      F.encode d₀ (α • F.generator d₀), [])
  let sigOf : BitString (width n) → PbsSignatureWord := fun eps =>
    let k := ((List.range (F.order d₀)).find? fun i =>
      F.smul (d₀, i, F.encode d₀ (F.generator d₀)) == F.encode d₀ (x • F.generator d₀)).getD 0
    let resp := F.pbsSignerRespondWord d₀ k.bits (List.ofFn eps) ⟨[], [], []⟩
    ⟨resp.r, resp.c, resp.s, resp.d⟩
  have hrun : ProbOracleComp.runWith
      (forgerWorldImpl (F.pbsStaticInfoEncodedROMScheme d₀ (width n)
          (ProbComp.eval (F.pbsStaticInfoKeyGen n d₀))
          ((ProbComp.eval (F.pbsSampleSignerCoins n d₀)).map fun sc =>
            (ofBits sc.u, ofBits sc.s, ofBits sc.d)))
        (encPbsKeyPairWord (F.encScalar d₀ x, F.encode d₀ (α • F.generator d₀))))
      (runLoggedForger (liftOracleForger ((fun eps => ([], encPbsSignatureWord (sigOf eps))) <$>
        OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (width n))) (.inr q)))) [] =
      (PMF.uniformOfFintype (BitString (width n))).map fun eps =>
        ((([], encPbsSignatureWord (sigOf eps)), []), [(q, eps)]) := by
    simp only [runLoggedForger, liftOracleForger, forgerWorldImpl, OracleComp.interpret_map,
      OracleComp.interpret_query]
    change ((oracle (BitString (width n)) q).run []).map
        (fun p => ((([], encPbsSignatureWord (sigOf p.1)), []), p.2)) = _
    rw [run_oracle_of_lookup_eq_none rfl]
    simp only [PMF.map_bind, PMF.pure_map]; rw [← PMF.bind_pure_comp]; rfl
  rw [eval_world_worldRealize, constGroupForger_route, hrun, PMF.monad_bind_eq_bind, PMF.bind_map]
  refine (PMF.bind_congr_on_support _ _ _ fun eps _ => ?_).trans (PMF.bind_const _ _)
  obtain ⟨hrecon, hver⟩ := constGroupForger_verify F d₀ x α (width n) eps
  simp only [Function.comp_def]
  simp only [pbsStaticInfoEncodedROMScheme, Decoder.decode_enc]
  rw [hrecon]
  simp only [OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map,
    PMF.monad_map_eq_map, PMF.bind_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    List.map_nil, List.contains_nil, Bool.not_false, Bool.and_true]
  change ((oracle (BitString (width n)) q).run [(q, eps)]).bind (fun p =>
      PMF.pure (F.pbsVerifyWord d₀ (sigOf eps) (List.ofFn p.1))) = PMF.pure true
  rw [run_oracle_of_lookup_eq_some (c := eps) (by simp [List.lookup]), PMF.pure_bind]
  simpa only [sigOf] using congrArg PMF.pure hver

/-- **Necessity of an asymptotic group family for EUF-CMA**: over any fixed constant group
description `d₀`, `pbsStaticInfoNativeROMScheme` fails `ROMSignature.EUFCMA`. -/
theorem not_eufCma_pbsStaticInfo_const_group (d₀ : F.Desc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ¬ ROMSignature.EUFCMA (fun n => encBitString (width n))
        (fun n => F.pbsStaticInfoNativeROMScheme n d₀ (width n)) := by
  intro heuf
  apply not_negligible_const one_ne_zero
  refine (heuf.negligible (constGroupForger F d₀ width)
    (isOraclePPT_constGroupForger F d₀ hwidth)).congr fun n => ?_
  simp [constGroupForger_complete, Game.succProbability]

end Boundaries

end Cslib.Crypto.PrimeOrderGroupFamily
