/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingNoReissuePolyTime.InvBound
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingNoReissuePolyTime.OracleReductions
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.CommonPolyTime
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Computational.CollisionResistant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-Time Reduction Witnesses for Commit-and-Prove ACT No-Reissue Challenge Binding

Provides uniform strict-PPT and strict oracle-PPT word-level realizations, exact `PMF` law
equalities, concrete word-level bounds, and asymptotic security theorems certifying all five
assumption reductions in
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/ACT/ChallengeBindingNoReissue/Hops.lean`
over `WordActConfig`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/ACT/PolyTimeEncoding.lean`):

1. `actNoReissueSimExtAdvWord` (`actNoReissueSimExtAdv`): uniform strict oracle-PPT
   simulation-extractability adversary against `simExtractFailWordGame` (defined and certified in
   `ChallengeBindingNoReissuePolyTime.OracleReductions`).
2. `actNoReissueSigForgerWord` (`actNoReissueSigForger`): uniform strict oracle-PPT EUF-CMA
   forger against `cfg.sig.eufCmaGame` (`ChallengeBindingNoReissuePolyTime.OracleReductions`).
3. `actNoReissueTagColliderWord` (`actNoReissueTagCollider`): uniform strict-PPT tag-collision
   finder against `collisionGameFor cfg.com.keyDist` (for both 4-argument `actTagFullHash` and
   2-argument `actTagComDeltaHash`).
4. `actNoReissueComBinderWord` (`actNoReissueComBinder`): uniform strict-PPT commitment-binding
   adversary against `cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist`.
5. `actNoReissueOpenInverterWord` (`actNoReissueOpenInverter`): uniform strict-PPT blind-commitment
   opening inverter against `blindComInversionWordGame` (`CommonPolyTime.lean`), closed
   asymptotically via `negligible_blindComInversionWordGame_of_hiding_binding`.

Shared latched state encodings, invariant-backed state-growth bounds, and handlers live in
`ChallengeBindingNoReissuePolyTime.State`; the 5-term latched-state bound lives in
`ChallengeBindingNoReissuePolyTime.InvBound`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.findActNoReissueTagCollision`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueTagColliderWord`: word-level tag collider.
* `Cslib.Crypto.AnonymousToken.MintPresent.findActNoReissueComCollision`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueComBinderWord`: word-level commitment binder.
* `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueOpenInverterWord`: word-level opening
  inverter using exact dyadic slot sampling (`ProbComp.sampleDyadicIndex`).
* `Cslib.Crypto.AnonymousToken.MintPresent.actNoReissueChalBindWordGame`: word-level `G₂'`
  simulated no-reissue challenge-binding game averaged over `ck ← cfg.com.keyGen n`.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_actNoReissueTagColliderWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_actNoReissueComBinderWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPT_actNoReissueOpenInverterWord`: uniform strict-PPT
  efficiency certificates (complementing `isOraclePPT_actNoReissueSimExtAdvWord` and
  `isOraclePPT_actNoReissueSigForgerWord`).
* `Cslib.Crypto.AnonymousToken.MintPresent.eval_collisionGame_actNoReissueTagColliderWord_full_eq`,
  `eval_collisionGame_actNoReissueTagColliderWord_comDelta_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_bindingGame_actNoReissueComBinderWord_eq`,
  `eval_blindComInversionWordGame_actNoReissueOpenInverterWord_eq`:
  exact `PMF` law equalities against the typed reductions averaged over `ck ← cfg.com.keyGen n`.
* `Cslib.Crypto.AnonymousToken.MintPresent.succProbability_actNoReissueChalBindWordGame_le`:
  concrete 5-term word-level bound for `actNoReissueChalBindWordGame`.
* `Cslib.Crypto.AnonymousToken.MintPresent.negligible_actNoReissueChalBindWordGame_of_assumptions`:
  asymptotic `ACT-ChalBind-NoReissue` security from simulation-extractability, EUF-CMA, tag
  collision resistance, commitment binding, and commitment computational hiding.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`).
* [C. Patton, T. Zhang, *vole-mole*][VoleMole2026], generic commit-and-prove ACT challenge binding.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Crypto.Signature Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Reduction 3: Tag-collision finder (`actNoReissueTagColliderWord`) -/

section TagCollider

/-- Post-processing scan extracting a tag-commitment collision from a latched no-reissue run,
matching `actNoReissueTagCollider`. -/
@[expose] def findActNoReissueTagCollision (cfg : WordActConfig) (n : ℕ) (ck pk : List Bool)
    (spendExtract : WordActSpendExtractor) (st : ActNoReissueState wordActCarriers)
    (out : ACT.ChalBindOutput wordActTypes) :
    Option (ActTagPair (List Bool) (List Bool) × ActTagPair (List Bool) (List Bool)) :=
  match st.pickFresh (cfg.toTyped n ck) pk out with
  | none => none
  | some sp =>
    match spendExtract.extract n ck sp.1 sp.2 with
    | none => none
    | some w =>
      let p₂ : ActTagPair (List Bool) (List Bool) := ⟨w.c, ⟨w.isInit, w.x, sp.1.ctxIss⟩⟩
      (st.signed.find? fun p₁ =>
        actTagDistinctCom (C := wordActCarriers) p₁ p₂ &&
          decide (cfg.tag n ck p₁.c p₁.attr = cfg.tag n ck p₂.c p₂.attr)).map (·, p₂)

private theorem findActNoReissueTagCollision_distinctCom {cfg : WordActConfig} {n : ℕ}
    {ck pk : List Bool} {spendExtract : WordActSpendExtractor}
    {st : ActNoReissueState wordActCarriers} {out : ACT.ChalBindOutput wordActTypes}
    {p₁ p₂ : ActTagPair (List Bool) (List Bool)}
    (h : findActNoReissueTagCollision cfg n ck pk spendExtract st out = some (p₁, p₂)) :
    actTagDistinctCom (C := wordActCarriers) p₁ p₂ = true := by
  dsimp only [findActNoReissueTagCollision] at h
  cases hpf : st.pickFresh (cfg.toTyped n ck) pk out with
  | none => simp [hpf] at h
  | some sp =>
    simp only [hpf] at h
    cases hex : spendExtract.extract n ck sp.1 sp.2 with
    | none => simp [hex] at h
    | some w =>
      simp only [hex, Option.map_eq_some_iff] at h
      rcases h with ⟨q₁, hfind, hpair⟩
      injection hpair with h1 h2
      subst h1; subst h2
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true] at hpred
      exact hpred.1

private theorem computableInPolyTime_findActNoReissueTagCollision (cfg : WordActConfig)
    (spendExtract : WordActSpendExtractor) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × ActNoReissueState wordActCarriers ×
          ACT.ChalBindOutput wordActTypes =>
        findActNoReissueTagCollision cfg p.1 p.2.1 p.2.2.1 spendExtract p.2.2.2.1 p.2.2.2.2)
      (encProd encUnary (encProd encBits (encProd encBits
        (encProd encActNoReissueState encActChalBindOutput))))
      (encSilentOption (encProd encActTagPair encActTagPair)) := by
  let encP := encProd encUnary (encProd encBits (encProd encBits
    (encProd encActNoReissueState encActChalBindOutput)))
  let encPS := encProd encP (encProd encActSpendStmt encBits)
  let encPSW := encProd encPS encActSpendWit
  have hex : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool × ActNoReissueState wordActCarriers ×
          ACT.ChalBindOutput wordActTypes) ×
          (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × List Bool) =>
        spendExtract.extract q.1.1 q.1.2.1 q.2.1 q.2.2)
      encPS (encSilentOption encActSpendWit) := by
    dsimp only [encPS, encP]; realize_ppt
  have hfind : ComputableInPolyTime
      (fun r : ((ℕ × List Bool × List Bool × ActNoReissueState wordActCarriers ×
          ACT.ChalBindOutput wordActTypes) ×
          (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × List Bool)) ×
          ActSpendWit (List Bool) (List Bool) (List Bool) (List Bool) =>
        (r.1.1.2.2.2.1.signed.find? fun p₁ =>
          actTagDistinctCom (C := wordActCarriers) p₁
              ⟨r.2.c, ⟨r.2.isInit, r.2.x, r.1.2.1.ctxIss⟩⟩ &&
            decide (cfg.tag r.1.1.1 r.1.1.2.1 p₁.c p₁.attr =
              cfg.tag r.1.1.1 r.1.1.2.1 r.2.c ⟨r.2.isInit, r.2.x, r.1.2.1.ctxIss⟩)))
      encPSW (encSilentOption encActTagPair) :=
    ComputableInPolyTime.findWithInput (by dsimp only [encPSW, encPS, encP]; fun_prop)
      (by dsimp only [encPSW, encPS, encP]; realize_ppt)
  have hmap : ComputableInPolyTime
      (fun r : ((ℕ × List Bool × List Bool × ActNoReissueState wordActCarriers ×
          ACT.ChalBindOutput wordActTypes) ×
          (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × List Bool)) ×
          ActSpendWit (List Bool) (List Bool) (List Bool) (List Bool) =>
        (r.1.1.2.2.2.1.signed.find? fun p₁ =>
          actTagDistinctCom (C := wordActCarriers) p₁
              ⟨r.2.c, ⟨r.2.isInit, r.2.x, r.1.2.1.ctxIss⟩⟩ &&
            decide (cfg.tag r.1.1.1 r.1.1.2.1 p₁.c p₁.attr =
              cfg.tag r.1.1.1 r.1.1.2.1 r.2.c ⟨r.2.isInit, r.2.x, r.1.2.1.ctxIss⟩)).map
          (·, (⟨r.2.c, ⟨r.2.isInit, r.2.x, r.1.2.1.ctxIss⟩⟩ : ActTagPair (List Bool) (List Bool))))
      encPSW (encSilentOption (encProd encActTagPair encActTagPair)) :=
    ComputableInPolyTime.optionMapWithInput hfind (by dsimp only [encPSW, encPS, encP]; realize_ppt)
  have hinner : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool × ActNoReissueState wordActCarriers ×
          ACT.ChalBindOutput wordActTypes) ×
          (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × List Bool) =>
        match spendExtract.extract q.1.1 q.1.2.1 q.2.1 q.2.2 with
        | none => none
        | some w =>
          let p₂ : ActTagPair (List Bool) (List Bool) := ⟨w.c, ⟨w.isInit, w.x, q.2.1.ctxIss⟩⟩
          (q.1.2.2.2.1.signed.find? fun p₁ =>
            actTagDistinctCom (C := wordActCarriers) p₁ p₂ &&
              decide (cfg.tag q.1.1 q.1.2.1 p₁.c p₁.attr =
                cfg.tag q.1.1 q.1.2.1 p₂.c p₂.attr)).map (·, p₂))
      encPS (encSilentOption (encProd encActTagPair encActTagPair)) :=
    (ComputableInPolyTime.optionElimWithInput hex (ComputableInPolyTime.const none) hmap).of_enc_eq
      fun q => by cases spendExtract.extract q.1.1 q.1.2.1 q.2.1 q.2.2 <;> rfl
  exact (ComputableInPolyTime.optionElimWithInput
    (computableInPolyTime_actNoReissuePickFresh cfg)
    (ComputableInPolyTime.const none) hinner).of_enc_eq fun p => by
      dsimp only [findActNoReissueTagCollision]
      cases p.2.2.2.1.pickFresh (cfg.toTyped p.1 p.2.1) p.2.2.1 p.2.2.2.2 <;> rfl

/-- Word-level tag-collision finder realizing `actNoReissueTagCollider` against `collisionGameFor`:
runs `runActNoReissueLocalWord ... none` at `d.2` (`ck`), searches for a tag-commitment collision,
and projects any witness `(p₁, p₂)` through `proj` (returning `([], [])` on `none`). -/
@[expose] def actNoReissueTagColliderWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool)
    (proj : ActTagPair (List Bool) (List Bool) → List Bool)
    (spendExtract : WordActSpendExtractor) (A : WordActChalBindAdversary) :
    CollisionFinderFor (ℕ × List Bool) :=
  fun n d => do
    let (pk, out, st) ← runActNoReissueLocalWord cfg mode dummyNfSec dummyCtx A n d.2 none
    match findActNoReissueTagCollision cfg n d.2 pk spendExtract st out with
    | none => return ([], [])
    | some (p₁, p₂) => return (proj p₁, proj p₂)

/-- `actNoReissueTagColliderWord` is uniformly strict PPT whenever `dummyNfSec`, `dummyCtx`, and
`proj` are polynomial-time and `A` is uniform strict oracle PPT. -/
@[program_certificate]
theorem isPPTOn_actNoReissueTagColliderWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdummyNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdummyCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    {proj : ActTagPair (List Bool) (List Bool) → List Bool}
    (hproj : ComputableInPolyTime proj encActTagPair encBits)
    (spendExtract : WordActSpendExtractor)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    IsPPTOn (encProd encUnary (encProd encUnary encBits)) (encProd encBits encBits)
      (fun p =>
        actNoReissueTagColliderWord cfg mode dummyNfSec dummyCtx proj spendExtract A p.1 p.2) := by
  have _ := isPPTOn_runActNoReissueLocalWord cfg mode hdummyNf hdummyCtx hA
  have _ := computableInPolyTime_findActNoReissueTagCollision cfg spendExtract
  realize_ppt [actNoReissueTagColliderWord]

private theorem eval_actNoReissueTagCollider_eq (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (spendExtract : WordActSpendExtractor)
    (A : WordActChalBindAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp.eval (actNoReissueTagCollider (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
        (spendExtract.extract n ck) (A.toTyped n ck)) =
      (ProbComp.eval (runActNoReissueLocalWord cfg mode dummyNfSec dummyCtx A n ck none)).map
        fun ⟨pk, out, st⟩ => findActNoReissueTagCollision cfg n ck pk spendExtract st out := by
  rw [eval_runActNoReissueLocalWord_none_eq, PMF.map_comp]
  dsimp only [actNoReissueTagCollider, actNoReissueRun, actNoReissueOracle, Function.comp_def]
  simp only [ProbComp.eval_bind, ProbOracleComp.eval_runState, PMF.map_bind,
    PMF.map_comp, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨out, st⟩ _ => ?_
  have htg : (cfg.toTyped n ck).mint.tag = cfg.tag n ck := by
    simp only [WordActConfig.toTyped]
  dsimp only [findActNoReissueTagCollision, Function.comp_apply]
  cases hpf : st.pickFresh (cfg.toTyped n ck) pk out with
  | none => simp only [Option.bind_none, ProbComp.eval_pure]
  | some sp =>
    simp only [Option.bind_some]
    cases spendExtract.extract n ck sp.1 sp.2 with
    | none => simp only [Option.map_none, ProbComp.eval_pure]
    | some w =>
      simp only [Option.map_some, ProbComp.eval_pure, htg]

/-- Exact `PMF` law equality between `collisionGameFor cfg.com.keyDist (actTagFullHash cfg)
(actTagFullValid cfg)` on `actNoReissueTagColliderWord` and the `cfg.com.keyGen n`-averaged typed
`actTagCollisionExperiment` of `actNoReissueTagCollider` under `actTagDistinctCom`. -/
theorem eval_collisionGame_actNoReissueTagColliderWord_full_eq (cfg : WordActConfig)
    (mode : ACT.VerifiabilityMode) (dummyNfSec dummyCtx : ℕ → List Bool)
    (spendExtract : WordActSpendExtractor) (A : WordActChalBindAdversary) (n : ℕ) :
    collisionGameFor cfg.com.keyDist (actTagFullHash cfg) (actTagFullValid cfg)
        (actNoReissueTagColliderWord cfg mode dummyNfSec dummyCtx encActTagPair spendExtract A) n =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (actTagCollisionExperiment (C := wordActCarriers)
          (cfg.maxCredit n) (cfg.tag n ck) actTagDistinctCom
          (actNoReissueTagCollider (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) (A.toTyped n ck))) := by
  simp only [collisionGameFor, Game.withSetup, Unlinkability.WordOpeningCommitment.keyDist,
    collisionExperiment, actNoReissueTagColliderWord, actTagCollisionExperiment, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
  rw [eval_actNoReissueTagCollider_eq, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, out, st⟩ _ => ?_
  dsimp only [Function.comp_def]
  cases hfind : findActNoReissueTagCollision cfg n ck pk spendExtract st out with
  | none =>
    simp only [isCollisionFor_self, pmf_norm]
  | some pp =>
    rcases pp with ⟨p₁, p₂⟩
    have hdist : actTagDistinctCom (C := wordActCarriers) p₁ p₂ = true :=
      findActNoReissueTagCollision_distinctCom hfind
    have hcne : p₁.c ≠ p₂.c := by
      simp only [actTagDistinctCom, decide_eq_true_eq] at hdist
      exact hdist
    have hne : (encActTagPair p₁ != encActTagPair p₂) = true := by
      simp only [bne_iff_ne, ne_eq, encActTagPair.injective.eq_iff]
      intro heq
      exact hcne (congrArg ActTagPair.c heq)
    simp only [isCollisionFor, actTagFullValid, actTagFullHash,
      actTagPairDecoder.decode_enc, beq_self_eq_true, Bool.true_and, hne, hdist, pmf_norm]
    congr 1
    by_cases h1 : p₁.attr.delta ≤ cfg.maxCredit n <;>
      by_cases h2 : p₂.attr.delta ≤ cfg.maxCredit n <;>
      simp [h1, h2]

/-- Exact `PMF` law equality between `collisionGameFor cfg.com.keyDist (actTagComDeltaHash cfg)
(actTagComDeltaValid cfg)` on `actNoReissueTagColliderWord` and the `cfg.com.keyGen n`-averaged
typed `actTagCollisionExperiment` of `actNoReissueTagCollider`, whenever `cfg.tag` depends only on
`(c, attr.delta)`. -/
theorem eval_collisionGame_actNoReissueTagColliderWord_comDelta_eq (cfg : WordActConfig)
    (mode : ACT.VerifiabilityMode) (dummyNfSec dummyCtx : ℕ → List Bool)
    (spendExtract : WordActSpendExtractor) (A : WordActChalBindAdversary) (n : ℕ)
    (htag2 : ∀ ck c attr, cfg.tag n ck c attr = cfg.tag n ck c ⟨false, attr.delta, []⟩) :
    collisionGameFor cfg.com.keyDist (actTagComDeltaHash cfg) (actTagComDeltaValid cfg)
        (actNoReissueTagColliderWord cfg mode dummyNfSec dummyCtx actTagPairToComDeltaWord
          spendExtract A) n =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (actTagCollisionExperiment (C := wordActCarriers)
          (cfg.maxCredit n) (cfg.tag n ck) actTagDistinctCom
          (actNoReissueTagCollider (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) (A.toTyped n ck))) := by
  simp only [collisionGameFor, Game.withSetup, Unlinkability.WordOpeningCommitment.keyDist,
    collisionExperiment, actNoReissueTagColliderWord, actTagCollisionExperiment, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
  rw [eval_actNoReissueTagCollider_eq, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, out, st⟩ _ => ?_
  dsimp only [Function.comp_def]
  cases hfind : findActNoReissueTagCollision cfg n ck pk spendExtract st out with
  | none =>
    simp only [isCollisionFor_self, pmf_norm]
  | some pp =>
    rcases pp with ⟨p₁, p₂⟩
    have hdist : actTagDistinctCom (C := wordActCarriers) p₁ p₂ = true :=
      findActNoReissueTagCollision_distinctCom hfind
    have hcne : p₁.c ≠ p₂.c := by
      simp only [actTagDistinctCom, decide_eq_true_eq] at hdist
      exact hdist
    simp only [isCollisionFor, actTagComDeltaValid, actTagComDeltaHash,
      actTagPairToComDeltaWord, actTagComDeltaDecoder.decode_enc, beq_self_eq_true, Bool.true_and,
      hdist, ← htag2 ck p₁.c p₁.attr, ← htag2 ck p₂.c p₂.attr, pmf_norm]
    congr 1
    by_cases h1 : p₁.attr.delta ≤ cfg.maxCredit n <;>
      by_cases h2 : p₂.attr.delta ≤ cfg.maxCredit n <;>
      simp [h1, h2, hcne]

end TagCollider

/-! ### 2. Reduction 4: Commitment-binding adversary (`actNoReissueComBinderWord`) -/

section ComBinder

/-- Post-processing scan extracting a commitment-binding collision from a completed latched
no-reissue run, matching `actNoReissueComBinder`. -/
@[expose] def findActNoReissueComCollision (cfg : WordActConfig) (n : ℕ) (ck pk : List Bool)
    (dm : ActComMsg (List Bool) (List Bool)) (spendExtract : WordActSpendExtractor)
    (st : ActNoReissueState wordActCarriers) (out : ACT.ChalBindOutput wordActTypes) :
    Option (Commitment.BindingCollision
      (ActComMsg (List Bool) (List Bool)) (List Bool) (List Bool)) :=
  match st.pickFresh (cfg.toTyped n ck) pk out with
  | none => none
  | some sp =>
    match spendExtract.extract n ck sp.1 sp.2 with
    | none => none
    | some w =>
      match st.honestComs.find? (fun cr => decide (cr.1 = w.c)) with
      | none => none
      | some cr =>
        if checkActSpendRel (C := wordActCarriers) (cfg.maxCredit n) cfg.proofFreeIssue
            (cfg.deriveNf n) (actBlindComOfWord cfg.com n ck)
            (cfg.tag n ck) (cfg.sig.toScheme n) sp.1 w then
          some ⟨cr.1, dm, cr.2, ⟨w.nfSec, sp.1.ctxIss, w.t⟩, w.r⟩
        else
          some ⟨cr.1, dm, cr.2, dm, cr.2⟩

private theorem computableInPolyTime_findActNoReissueComCollision (cfg : WordActConfig)
    (spendExtract : WordActSpendExtractor) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × ActComMsg (List Bool) (List Bool) ×
          ActNoReissueState wordActCarriers × ACT.ChalBindOutput wordActTypes =>
        findActNoReissueComCollision cfg p.1 p.2.1 p.2.2.1 p.2.2.2.1 spendExtract
          p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd encUnary (encProd encBits (encProd encBits (encProd encActComMsg
        (encProd encActNoReissueState encActChalBindOutput)))))
      (encSilentOption encActBindingCollision) := by
  let encP := encProd encUnary (encProd encBits (encProd encBits (encProd encActComMsg
    (encProd encActNoReissueState encActChalBindOutput))))
  let encPS := encProd encP (encProd encActSpendStmt encBits)
  let encPSW := encProd encPS encActSpendWit
  have hpick : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × ActComMsg (List Bool) (List Bool) ×
          ActNoReissueState wordActCarriers × ACT.ChalBindOutput wordActTypes =>
        p.2.2.2.2.1.pickFresh (cfg.toTyped p.1 p.2.1) p.2.2.1 p.2.2.2.2.2)
      encP (encSilentOption (encProd encActSpendStmt encBits)) := by
    have _ := computableInPolyTime_actNoReissuePickFresh cfg
    dsimp only [encP]; realize_ppt
  have hex : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool × ActComMsg (List Bool) (List Bool) ×
          ActNoReissueState wordActCarriers × ACT.ChalBindOutput wordActTypes) ×
          (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × List Bool) =>
        spendExtract.extract q.1.1 q.1.2.1 q.2.1 q.2.2)
      encPS (encSilentOption encActSpendWit) := by
    dsimp only [encPS, encP]; realize_ppt
  have hfind : ComputableInPolyTime
      (fun r : ((ℕ × List Bool × List Bool × ActComMsg (List Bool) (List Bool) ×
          ActNoReissueState wordActCarriers × ACT.ChalBindOutput wordActTypes) ×
          (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × List Bool)) ×
          ActSpendWit (List Bool) (List Bool) (List Bool) (List Bool) =>
        r.1.1.2.2.2.2.1.honestComs.find? (fun cr => decide (cr.1 = r.2.c)))
      encPSW (encSilentOption (encProd encBits encBits)) :=
    ComputableInPolyTime.findWithInput (by dsimp only [encPSW, encPS, encP]; fun_prop)
      (by dsimp only [encPSW, encPS, encP]; realize_ppt)
  have hcrBody : ComputableInPolyTime
      (fun p : (((ℕ × List Bool × List Bool × ActComMsg (List Bool) (List Bool) ×
          ActNoReissueState wordActCarriers × ACT.ChalBindOutput wordActTypes) ×
          (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × List Bool)) ×
          ActSpendWit (List Bool) (List Bool) (List Bool) (List Bool)) ×
          (List Bool × List Bool) =>
        if checkActSpendRel (C := wordActCarriers) (cfg.maxCredit p.1.1.1.1) cfg.proofFreeIssue
            (cfg.deriveNf p.1.1.1.1) (actBlindComOfWord cfg.com p.1.1.1.1 p.1.1.1.2.1)
            (cfg.tag p.1.1.1.1 p.1.1.1.2.1) (cfg.sig.toScheme p.1.1.1.1) p.1.1.2.1 p.1.2 then
          some (⟨p.2.1, p.1.1.1.2.2.2.1, p.2.2, ⟨p.1.2.nfSec, p.1.1.2.1.ctxIss, p.1.2.t⟩,
            p.1.2.r⟩ : Commitment.BindingCollision
              (ActComMsg (List Bool) (List Bool)) (List Bool) (List Bool))
        else
          some (⟨p.2.1, p.1.1.1.2.2.2.1, p.2.2, p.1.1.1.2.2.2.1, p.2.2⟩ :
            Commitment.BindingCollision
              (ActComMsg (List Bool) (List Bool)) (List Bool) (List Bool)))
      (encProd encPSW (encProd encBits encBits)) (encSilentOption encActBindingCollision) := by
    dsimp only [encPSW, encPS, encP]; realize_ppt
  have hcr : ComputableInPolyTime
      (fun r : ((ℕ × List Bool × List Bool × ActComMsg (List Bool) (List Bool) ×
          ActNoReissueState wordActCarriers × ACT.ChalBindOutput wordActTypes) ×
          (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × List Bool)) ×
          ActSpendWit (List Bool) (List Bool) (List Bool) (List Bool) =>
        match r.1.1.2.2.2.2.1.honestComs.find? (fun cr => decide (cr.1 = r.2.c)) with
        | none => none
        | some cr =>
          if checkActSpendRel (C := wordActCarriers) (cfg.maxCredit r.1.1.1) cfg.proofFreeIssue
              (cfg.deriveNf r.1.1.1) (actBlindComOfWord cfg.com r.1.1.1 r.1.1.2.1)
              (cfg.tag r.1.1.1 r.1.1.2.1) (cfg.sig.toScheme r.1.1.1) r.1.2.1 r.2 then
            some ⟨cr.1, r.1.1.2.2.2.1, cr.2, ⟨r.2.nfSec, r.1.2.1.ctxIss, r.2.t⟩, r.2.r⟩
          else
            some ⟨cr.1, r.1.1.2.2.2.1, cr.2, r.1.1.2.2.2.1, cr.2⟩)
      encPSW (encSilentOption encActBindingCollision) :=
    (ComputableInPolyTime.optionElimWithInput hfind (ComputableInPolyTime.const none)
      hcrBody).of_enc_eq fun r => by
        cases r.1.1.2.2.2.2.1.honestComs.find? (fun cr => decide (cr.1 = r.2.c)) <;> rfl
  have hinner : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool × ActComMsg (List Bool) (List Bool) ×
          ActNoReissueState wordActCarriers × ACT.ChalBindOutput wordActTypes) ×
          (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × List Bool) =>
        match spendExtract.extract q.1.1 q.1.2.1 q.2.1 q.2.2 with
        | none => none
        | some w =>
          match q.1.2.2.2.2.1.honestComs.find? (fun cr => decide (cr.1 = w.c)) with
          | none => none
          | some cr =>
            if checkActSpendRel (C := wordActCarriers) (cfg.maxCredit q.1.1) cfg.proofFreeIssue
                (cfg.deriveNf q.1.1) (actBlindComOfWord cfg.com q.1.1 q.1.2.1)
                (cfg.tag q.1.1 q.1.2.1) (cfg.sig.toScheme q.1.1) q.2.1 w then
              some ⟨cr.1, q.1.2.2.2.1, cr.2, ⟨w.nfSec, q.2.1.ctxIss, w.t⟩, w.r⟩
            else
              some ⟨cr.1, q.1.2.2.2.1, cr.2, q.1.2.2.2.1, cr.2⟩)
      encPS (encSilentOption encActBindingCollision) :=
    (ComputableInPolyTime.optionElimWithInput hex (ComputableInPolyTime.const none) hcr).of_enc_eq
      fun q => by cases spendExtract.extract q.1.1 q.1.2.1 q.2.1 q.2.2 <;> rfl
  exact (ComputableInPolyTime.optionElimWithInput hpick (ComputableInPolyTime.const none)
    hinner).of_enc_eq fun p => by
      dsimp only [findActNoReissueComCollision]
      cases p.2.2.2.2.1.pickFresh (cfg.toTyped p.1 p.2.1) p.2.2.1 p.2.2.2.2.2 <;> rfl

/-- Word-level commitment-binding adversary realizing `actNoReissueComBinder` against
`cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist`. Extracts `ck` via `dropDelimited`,
executes `runActNoReissueLocalWord ... none`, checks `findActNoReissueComCollision`, and returns
encoded `(c, (encActComMsg m₀, r₀), (encActComMsg m₁, r₁))`. -/
@[expose] def actNoReissueComBinderWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool)
    (spendExtract : WordActSpendExtractor) (A : WordActChalBindAdversary)
    (n : ℕ) (ckWord : List Bool) :
    ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool)) := do
  let ck := dropDelimited ckWord
  let dm : ActComMsg (List Bool) (List Bool) := ⟨dummyNfSec n, dummyCtx n, 0⟩
  let (pk, out, st) ← runActNoReissueLocalWord cfg mode dummyNfSec dummyCtx A n ck none
  match findActNoReissueComCollision cfg n ck pk dm spendExtract st out with
  | some col =>
    return (col.commitment, (encActComMsg col.msg₀, col.opening₀),
      (encActComMsg col.msg₁, col.opening₁))
  | none =>
    let r₀ ← cfg.com.openSample n
    let m₀ := encActComMsg dm
    return (cfg.com.eval n ck m₀ r₀, (m₀, r₀), (m₀, r₀))

/-- `actNoReissueComBinderWord` is uniformly strict PPT (matching `CommitmentScheme.Binding`)
whenever `dummyNfSec`, `dummyCtx` are polynomial-time and `A` is uniform strict oracle PPT. -/
@[program_certificate]
theorem isPPTOn_actNoReissueComBinderWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdummyNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdummyCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    (spendExtract : WordActSpendExtractor)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    IsPPTOn (encProd encUnary encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
      (fun input =>
        actNoReissueComBinderWord cfg mode dummyNfSec dummyCtx spendExtract A input.1 input.2) := by
  have _ := isPPTOn_runActNoReissueLocalWord cfg mode hdummyNf hdummyCtx hA
  have _ := computableInPolyTime_findActNoReissueComCollision cfg spendExtract
  have _ := cfg.com.openSample_ppt
  realize_ppt [actNoReissueComBinderWord]

private theorem eval_actNoReissueComBinder_eq (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (spendExtract : WordActSpendExtractor)
    (A : WordActChalBindAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp.eval (actNoReissueComBinder (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
        (spendExtract.extract n ck) (A.toTyped n ck) ()) =
      (ProbComp.eval (runActNoReissueLocalWord cfg mode dummyNfSec dummyCtx A n ck none)).bind
        fun ⟨pk, out, st⟩ =>
          let dm : ActComMsg (List Bool) (List Bool) := ⟨dummyNfSec n, dummyCtx n, 0⟩
          match findActNoReissueComCollision cfg n ck pk dm spendExtract st out with
          | some col => PMF.pure col
          | none =>
            (ProbComp.eval (cfg.com.openSample n)).map fun r₀ =>
              ⟨(actBlindComOfWord cfg.com n ck).eval dm r₀, dm, r₀, dm, r₀⟩ := by
  rw [eval_runActNoReissueLocalWord_none_eq, PMF.bind_map]
  dsimp only [actNoReissueComBinder, actNoReissueRun, actNoReissueOracle, Function.comp_def]
  simp only [ProbComp.eval_bind, ProbOracleComp.eval_runState, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨out, st⟩ _ => ?_
  dsimp only [findActNoReissueComCollision]
  cases hpf : st.pickFresh (cfg.toTyped n ck) pk out with
  | none =>
    simp only [Option.bind_none, WordActConfig.toTyped, actBlindComOfWord,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
  | some sp =>
    simp only [Option.bind_some]
    cases hex : spendExtract.extract n ck sp.1 sp.2 with
    | none =>
      simp only [Option.map_none, WordActConfig.toTyped, actBlindComOfWord,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
    | some w =>
      simp only [Option.map_some]
      cases st.honestComs.find? (fun cr => decide (cr.1 = w.c)) with
      | none =>
        simp only [WordActConfig.toTyped, actBlindComOfWord,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
      | some cr =>
        dsimp only
        simp only [WordActConfig.toTyped]
        split_ifs with h <;> simp only [h, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

/-- Exact `PMF` law equality between `cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist` on
`actNoReissueComBinderWord` and the `cfg.com.keyGen n`-averaged typed `bindingExperiment` of
`actNoReissueComBinder`. -/
theorem eval_bindingGame_actNoReissueComBinderWord_eq (cfg : WordActConfig)
    (mode : ACT.VerifiabilityMode) (dummyNfSec dummyCtx : ℕ → List Bool)
    (spendExtract : WordActSpendExtractor) (A : WordActChalBindAdversary) (n : ℕ) :
    cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist
        (actNoReissueComBinderWord cfg mode dummyNfSec dummyCtx spendExtract A) n =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.bindingExperiment
          (actNoReissueComBinder (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) (A.toTyped n ck))) := by
  simp only [CommitmentScheme.bindingGame, CommitmentScheme.isBindingCollision,
    Unlinkability.WordOpeningCommitment.keyDist,
    Unlinkability.WordOpeningCommitment.toCommitmentScheme,
    actNoReissueComBinderWord, Commitment.Scheme.bindingExperiment,
    Commitment.Scheme.isBindingCollision, BlindCom.toCommitmentScheme,
    dropDelimited_encProd_encBits, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
  rw [eval_actNoReissueComBinder_eq, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, out, st⟩ _ => ?_
  dsimp only
  cases findActNoReissueComCollision cfg n ck pk ⟨dummyNfSec n, dummyCtx n, 0⟩
      spendExtract st out with
  | some col =>
    simp only [pmf_norm]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord,
      Bool.and_eq_true, ne_eq, encActComMsg.injective.eq_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ =>
        ⟨⟨decide_eq_true (of_decide_eq_true h1), decide_eq_true (of_decide_eq_true h2)⟩,
          decide_eq_true (of_decide_eq_true h3)⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ =>
        ⟨⟨decide_eq_true (of_decide_eq_true h1), decide_eq_true (of_decide_eq_true h2)⟩,
          decide_eq_true (of_decide_eq_true h3)⟩⟩
  | none =>
    simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord, ne_eq,
      not_true_eq_false, decide_false, Bool.false_and, PMF.bind_map, Function.comp_def,
      pmf_norm, PMF.bind_const]

end ComBinder

/-! ### 3. Reduction 5: Opening-inversion adversary (`actNoReissueOpenInverterWord`) -/

section OpenInverter

/-- Word-level blind-commitment opening inverter realizing `actNoReissueOpenInverter` against
`CommonPolyTime.blindComInversionWordGame`. Unpacks `(ck, cStar)` from `ckComWord`, draws a uniform
dyadic slot `jStar ← ProbComp.sampleDyadicIndex (Q n)` (exact uniform on `Fin (dyadicSize (Q n))`),
executes `runActNoReissueLocalWord ... (some (jStar, cStar))`, and returns the extracted opening
`w.r` (or a fresh `cfg.com.openSample n` on `none`). -/
@[expose] noncomputable def actNoReissueOpenInverterWord (cfg : WordActConfig)
    (mode : ACT.VerifiabilityMode) (dummyNfSec dummyCtx : ℕ → List Bool) (Q : ℕ → ℕ)
    (spendExtract : WordActSpendExtractor) (A : WordActChalBindAdversary)
    (n : ℕ) (ckComWord : List Bool) : ProbComp (List Bool) := do
  let ck := undelimit ckComWord
  let cStar := dropDelimited ckComWord
  let jStar ← ProbComp.sampleDyadicIndex (Q n)
  let (pk, out, st) ←
    runActNoReissueLocalWord cfg mode dummyNfSec dummyCtx A n ck (some (jStar, cStar))
  match st.pickFresh (cfg.toTyped n ck) pk out with
  | none => cfg.com.openSample n
  | some sp =>
    match spendExtract.extract n ck sp.1 sp.2 with
    | some w => return w.r
    | none => cfg.com.openSample n

/-- `actNoReissueOpenInverterWord` is uniform strict PPT (matching `CommonPolyTime.lean`) whenever
`dummyNfSec`, `dummyCtx`, and unary query bound `Q` are polynomial-time and `A` is uniform strict
oracle PPT. -/
@[program_certificate]
theorem isPPT_actNoReissueOpenInverterWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    {dummyNfSec dummyCtx : ℕ → List Bool} {Q : ℕ → ℕ}
    (hdummyNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdummyCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (spendExtract : WordActSpendExtractor)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    IsPPT encBits
      (actNoReissueOpenInverterWord cfg mode dummyNfSec dummyCtx Q spendExtract A) := by
  have _ := isPPTOn_runActNoReissueLocalWord cfg mode hdummyNf hdummyCtx hA
  have _ := computableInPolyTime_actNoReissuePickFresh cfg
  have _ := cfg.com.openSample_ppt
  have _ : IsPPTOn (encProd encUnary encBits) encUnary
      (fun p : ℕ × List Bool => ProbComp.sampleDyadicIndex (Q p.1)) :=
    isPPTOn_sampleDyadicIndex (hQ.comp (ComputableInPolyTime.fst _ _))
  realize_ppt [actNoReissueOpenInverterWord]

private lemma uniformFin_map_val_congr {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) :
    (PMF.uniformOfFintype (Fin a)).map Fin.val = (PMF.uniformOfFintype (Fin b)).map Fin.val := by
  subst h
  rfl

/-- Exact `PMF` law equality between `CommonPolyTime.blindComInversionWordGame` on
`actNoReissueOpenInverterWord` and the `cfg.com.keyGen n`-averaged typed `inversionExperiment` of
`actNoReissueOpenInverter` at slot count `dyadicSize (Q n)`. -/
theorem eval_blindComInversionWordGame_actNoReissueOpenInverterWord_eq (cfg : WordActConfig)
    (mode : ACT.VerifiabilityMode) (dummyNfSec dummyCtx : ℕ → List Bool) (Q : ℕ → ℕ)
    (spendExtract : WordActSpendExtractor) (A : WordActChalBindAdversary) (n : ℕ) :
    ProbComp.eval (blindComInversionWordGame cfg.com
        (fun m => encActComMsg ⟨dummyNfSec m, dummyCtx m, 0⟩)
        (actNoReissueOpenInverterWord cfg mode dummyNfSec dummyCtx Q spendExtract A) n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (inversionExperiment (cfg.toTyped n ck).mint.com.openSample
          ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩)
          (actNoReissueOpenInverter (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
            (dyadicSize (Q n)) (spendExtract.extract n ck) (A.toTyped n ck))) := by
  have hds : dyadicSize (Q n) = (dyadicSize (Q n) - 1) + 1 :=
    (Nat.sub_add_cancel (dyadicSize_pos (Q n))).symm
  simp only [blindComInversionWordGame, inversionExperiment, actNoReissueOpenInverterWord,
    undelimit_encProd_encBits, dropDelimited_encProd_encBits, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
  have hopen : (cfg.toTyped n ck).mint.com.openSample = cfg.com.openSample n := by
    simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord]
  have heval : (cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ =
      fun r => cfg.com.eval n ck (encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩) r := by
    simp only [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord]
  rw [hopen, heval]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  set cStar := cfg.com.eval n ck (encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩) r
  conv_rhs => rw [hds]
  dsimp only [actNoReissueOpenInverter]
  simp only [ProbComp.eval_sampleDyadicIndex, ProbComp.eval_unifFin, ProbComp.eval_bind,
    PMF.bind_bind]
  rw [uniformFin_map_val_congr hds, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  dsimp only [Function.comp_def]
  rw [eval_runActNoReissueLocalWord_some_eq, PMF.bind_bind]
  have hkg : (cfg.toTyped n ck).mint.sig.keyGen = cfg.sig.keyGen n := by
    simp only [WordActConfig.toTyped, WordSignatureScheme.toScheme_keyGen]
  rw [hkg]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  rw [PMF.bind_map]
  simp only [actNoReissueInitState]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨out, st⟩ _ => ?_
  dsimp only [Function.comp_def]
  cases hpf : st.pickFresh (cfg.toTyped n ck) pk out with
  | none => simp only [Option.bind_none, hopen]; rfl
  | some sp =>
    simp only [Option.bind_some]
    cases spendExtract.extract n ck sp.1 sp.2 with
    | none => simp only [hopen]; rfl
    | some w => rfl

end OpenInverter

/-! ### 4. Word-level game, concrete bound, and asymptotic `ACT-ChalBind-NoReissue` headline -/

section Headlines

/-- Word-level `G₂'` simulated `ACT-ChalBind-NoReissue` game at security parameter `n`, averaged
over `ck ← cfg.com.keyGen n`: all honest commitments commit to dummy message
`⟨dummyNfSec n, dummyCtx n, 0⟩` and all honest spend proofs are simulated via `cfg.spendSys`. -/
@[expose] def actNoReissueChalBindWordGame (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (A : WordActChalBindAdversary) (n : ℕ) :
    ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  let (pk, sk) ← cfg.sig.keyGen n
  let vk? : Option (List Bool) := match mode with | .pub => some pk | .priv => none
  let (out, st) ←
    ((ProbOracleComp.simulateState
        (actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
        (A.toTyped n ck pk vk?)).run ⟨[], [], [], [], []⟩).run (cfg.toTyped n ck).spendSys.simProve
  return decide (out.req.debit ≤ cfg.maxCredit n) &&
    (cfg.toTyped n ck).spendSys.verify
      ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩ out.req.proof &&
    decide (out.req.nf ∈ st.honestNullifiers ∧
      (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry wordActTypes) ∉
        st.logged)

private def cappedTypedChalBindAdv (A : WordActChalBindAdversary) (keyCap n : ℕ) (ck : List Bool) :
    ACT.ChalBindAdversary wordActTypes :=
  fun pk vk? =>
    if (encActKeyInput (ck, pk, vk?)).length ≤ keyCap then
      A.toTyped n ck pk vk?
    else
      pure ⟨⟨[], 0, [], []⟩, [], []⟩

private lemma cappedTypedChalBindAdv_eq_of_le (A : WordActChalBindAdversary) {keyCap n : ℕ}
    {ck pk : List Bool} {vk? : Option (List Bool)}
    (h : (encActKeyInput (ck, pk, vk?)).length ≤ keyCap) :
    cappedTypedChalBindAdv A keyCap n ck pk vk? = A.toTyped n ck pk vk? := by
  simp only [cappedTypedChalBindAdv, h, ↓reduceIte]

private lemma cappedTypedChalBindAdv_isQueryBounded (A : WordActChalBindAdversary)
    {keyCap n Q : ℕ} (ck : List Bool)
    (hQ : ∀ w : List Bool, w.length ≤ keyCap → (A n w).IsQueryBounded Q) :
    ∀ pk vk?, (cappedTypedChalBindAdv A keyCap n ck pk vk?).IsQueryBounded Q := by
  intro pk vk?
  dsimp only [cappedTypedChalBindAdv]
  split_ifs with h
  · have hA := hQ (encActKeyInput (ck, pk, vk?)) h
    exact hA.simulate fun (req : Unit × List Bool) => by
      have h1 : (ProbOracleComp.query (spec := ACT.chalBindReply wordActTypes)
          (actChalBindQueryDecoder.decode req.2)).IsQueryBounded 1 :=
        ProbOracleComp.IsQueryBounded.query _
      simpa only [map_eq_bind_pure_comp, Function.comp_def, Nat.add_zero] using
        h1.bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · exact OracleComp.IsCostBounded.pure _ Q

private lemma cappedTypedChalBindAdv_queriesSatisfy (A : WordActChalBindAdversary)
    {keyCap n : ℕ} (ck : List Bool)
    (hNoIssue : ∀ w : List Bool, w.length ≤ keyCap →
      (A n w).QueriesSatisfy isNotColludingIssueWord) :
    ∀ pk vk?, (cappedTypedChalBindAdv A keyCap n ck pk vk?).QueriesSatisfy isNotColludingIssue := by
  intro pk vk?
  dsimp only [cappedTypedChalBindAdv]
  split_ifs with h
  · exact queriesSatisfy_toTyped_of_isNotColludingIssueWord (hNoIssue _ h)
  · exact OracleComp.QueriesSatisfy.pure _

private lemma succProb_bind_le_add5_scale {α : Type} (μ : PMF α)
    (g g₁ g₂ g₃ g₄ g₅ : α → Game) (c : ℝ≥0)
    (h : ∀ a ∈ μ.support,
      Game.succProbability (g a) ≤
        Game.succProbability (g₁ a) + Game.succProbability (g₂ a) +
        Game.succProbability (g₃ a) + Game.succProbability (g₄ a) +
        c * Game.succProbability (g₅ a)) :
    Game.succProbability (μ.bind g) ≤
      Game.succProbability (μ.bind g₁) + Game.succProbability (μ.bind g₂) +
      Game.succProbability (μ.bind g₃) + Game.succProbability (μ.bind g₄) +
      c * Game.succProbability (μ.bind g₅) := by
  have htsum : (μ.bind g) true ≤
      (μ.bind g₁) true + (μ.bind g₂) true + (μ.bind g₃) true +
      (μ.bind g₄) true + (c : ℝ≥0∞) * (μ.bind g₅) true := by
    simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    refine Summable.tsum_le_tsum (fun a => ?_) CompleteLattice.summable CompleteLattice.summable
    by_cases ha : μ a = 0
    · simp [ha]
    · have hle := ENNReal.coe_le_coe.mpr (h a ha)
      simp only [Game.succProbability, ENNReal.coe_add, ENNReal.coe_mul,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hle
      have hmul := mul_le_mul_right hle (μ a)
      simp only [mul_add, mul_left_comm (μ a) (c : ℝ≥0∞)] at hmul
      exact hmul
  have hfin12 : (μ.bind g₁) true + (μ.bind g₂) true ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩
  have hfin123 : (μ.bind g₁) true + (μ.bind g₂) true + (μ.bind g₃) true ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin12, PMF.apply_ne_top _ _⟩
  have hfin1234 :
      (μ.bind g₁) true + (μ.bind g₂) true + (μ.bind g₃) true + (μ.bind g₄) true ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin123, PMF.apply_ne_top _ _⟩
  have hfin5 : (c : ℝ≥0∞) * (μ.bind g₅) true ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)
  have hfin :
      (μ.bind g₁) true + (μ.bind g₂) true + (μ.bind g₃) true +
        (μ.bind g₄) true + (c : ℝ≥0∞) * (μ.bind g₅) true ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin1234, hfin5⟩
  simpa only [Game.succProbability,
    ENNReal.toNNReal_add hfin1234 hfin5,
    ENNReal.toNNReal_add hfin123 (PMF.apply_ne_top _ _),
    ENNReal.toNNReal_add hfin12 (PMF.apply_ne_top _ _),
    ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ENNReal.toNNReal_mul, ENNReal.toNNReal_coe] using
    ENNReal.toNNReal_mono hfin htsum

private lemma eval_inversionExperiment_beq_congr {α β : Type} (inst₁ inst₂ : BEq β)
    (hbeq : ∀ x y : β, inst₁.beq x y = inst₂.beq x y)
    (sample : ProbComp α) (f : α → β) (A : β → ProbComp α) :
    ProbComp.eval (@inversionExperiment ProbComp _ α β inst₁ sample f A) =
      ProbComp.eval (@inversionExperiment ProbComp _ α β inst₂ sample f A) := by
  simp only [inversionExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun r' _ => ?_
  exact congrArg PMF.pure (hbeq _ _)

private lemma succProb_noReissue_simGame_congr_on_keyGen
    (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (spendExtract : WordActSpendExtractor)
    (A : WordActChalBindAdversary) {n keyCap Q : ℕ} (ck : List Bool)
    (hKeyCap : ∀ kp ∈ (ProbComp.eval (cfg.sig.keyGen n)).support,
      (encActKeyInput (ck, kp.1, match mode with | .pub => some kp.1 | .priv => none)).length ≤
        keyCap)
    (hQ : ∀ w : List Bool, w.length ≤ keyCap → (A n w).IsQueryBounded Q)
    (hNoIssue : ∀ w : List Bool, w.length ≤ keyCap →
      (A n w).QueriesSatisfy isNotColludingIssueWord) :
    Game.succProbability (ProbComp.eval (do
        let (pk, sk) ← cfg.sig.keyGen n
        let vk? : Option (List Bool) :=
          match (generalizing := false) mode with | .pub => some pk | .priv => none
        let (out, st) ←
          ((ProbOracleComp.simulateState
              (actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
              (A.toTyped n ck pk vk?)).run ⟨[], [], [], [], []⟩).run
            (cfg.toTyped n ck).spendSys.simProve
        return decide (out.req.debit ≤ cfg.maxCredit n) &&
          (cfg.toTyped n ck).spendSys.verify
            ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩ out.req.proof &&
          decide (out.req.nf ∈ st.honestNullifiers ∧
            (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry wordActTypes) ∉
              st.logged))) ≤
      Game.succProbability (ProbComp.eval
        (simExtractFailExperiment (cfg.toTyped n ck).spendSys (spendExtract.extract n ck)
          (actNoReissueSimExtAdv (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
            (A.toTyped n ck)))) +
      Game.succProbability (ProbComp.eval
        ((cfg.toTyped n ck).mint.sig.eufCmaExperiment
          (actNoReissueSigForger (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) (A.toTyped n ck)))) +
      Game.succProbability (ProbComp.eval
        (actTagCollisionExperiment (C := wordActCarriers)
          (cfg.maxCredit n) (cfg.tag n ck) actTagDistinctCom
          (actNoReissueTagCollider (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) (A.toTyped n ck)))) +
      Game.succProbability (ProbComp.eval
        ((cfg.toTyped n ck).mint.com.toCommitmentScheme.bindingExperiment
          (actNoReissueComBinder (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) (A.toTyped n ck)))) +
      (dyadicSize Q : ℝ≥0) * Game.succProbability (ProbComp.eval
        (inversionExperiment (cfg.toTyped n ck).mint.com.openSample
          ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩)
          (actNoReissueOpenInverter (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
            (dyadicSize Q) (spendExtract.extract n ck) (A.toTyped n ck)))) := by
  let Acap := cappedTypedChalBindAdv A keyCap n ck
  have hQcap : ∀ pk vk?, (Acap pk vk?).IsQueryBounded (dyadicSize Q) := fun pk vk? =>
    (cappedTypedChalBindAdv_isQueryBounded A ck hQ pk vk?).mono (lt_dyadicSize Q).le
  have hNIcap : ∀ pk vk?, (Acap pk vk?).QueriesSatisfy isNotColludingIssue :=
    cappedTypedChalBindAdv_queriesSatisfy A ck hNoIssue
  have hbound := succProb_noReissue_simGame_le (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
    (spendExtract.extract n ck) Acap hQcap hNIcap
  have hmc : (cfg.toTyped n ck).maxCredit = cfg.maxCredit n := by
    simp only [WordActConfig.toTyped]
  have htg : (cfg.toTyped n ck).mint.tag = cfg.tag n ck := by
    simp only [WordActConfig.toTyped]
  have hkg : (cfg.toTyped n ck).mint.sig.keyGen = cfg.sig.keyGen n := by
    simp only [WordActConfig.toTyped, WordSignatureScheme.toScheme_keyGen]
  cases mode with
  | pub =>
    have hcap_eq : ∀ kp ∈ (ProbComp.eval (cfg.sig.keyGen n)).support,
        Acap kp.1 (some kp.1) = A.toTyped n ck kp.1 (some kp.1) :=
      fun kp hkp => cappedTypedChalBindAdv_eq_of_le A (hKeyCap kp hkp)
    have hG :
        ProbComp.eval (do
          let (pk, sk) ← cfg.sig.keyGen n
          let (out, st) ←
            ((ProbOracleComp.simulateState
                (actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
                (A.toTyped n ck pk (some pk))).run ⟨[], [], [], [], []⟩).run
              (cfg.toTyped n ck).spendSys.simProve
          return decide (out.req.debit ≤ cfg.maxCredit n) &&
            (cfg.toTyped n ck).spendSys.verify
              ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩ out.req.proof &&
            decide (out.req.nf ∈ st.honestNullifiers ∧
              (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry wordActTypes) ∉
                st.logged)) =
        ProbComp.eval (do
          let (pk, sk) ← (cfg.toTyped n ck).mint.sig.keyGen
          let (out, st) ←
            ((ProbOracleComp.simulateState
                (actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
                (Acap pk (some pk))).run ⟨[], [], [], [], []⟩).run
              (cfg.toTyped n ck).spendSys.simProve
          return decide (out.req.debit ≤ (cfg.toTyped n ck).maxCredit) &&
            (cfg.toTyped n ck).spendSys.verify
              ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩ out.req.proof &&
            decide (out.req.nf ∈ st.honestNullifiers ∧
              (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry wordActTypes) ∉
                st.logged)) := by
      simp only [ProbComp.eval_bind, hkg, hmc]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
      rw [hcap_eq kp hkp]
    have h1 :
        ProbComp.eval (simExtractFailExperiment (cfg.toTyped n ck).spendSys
          (spendExtract.extract n ck) (actNoReissueSimExtAdv (cfg.toTyped n ck) .pub
            (dummyNfSec n) (dummyCtx n) (A.toTyped n ck))) =
        ProbComp.eval (simExtractFailExperiment (cfg.toTyped n ck).spendSys
          (spendExtract.extract n ck) (actNoReissueSimExtAdv (cfg.toTyped n ck) .pub
            (dummyNfSec n) (dummyCtx n) Acap)) := by
      simp only [simExtractFailExperiment, ProbOracleComp.runLog, actNoReissueSimExtAdv,
        ProbComp.eval_bind, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, pmf_norm, hkg]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
      rw [hcap_eq kp hkp]
    have h2 :
        ProbComp.eval ((cfg.toTyped n ck).mint.sig.eufCmaExperiment
          (actNoReissueSigForger (cfg.toTyped n ck) .pub (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) (A.toTyped n ck))) =
        ProbComp.eval ((cfg.toTyped n ck).mint.sig.eufCmaExperiment
          (actNoReissueSigForger (cfg.toTyped n ck) .pub (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) Acap)) := by
      simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, actNoReissueSigForger,
        ProbComp.eval_bind, hkg]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
      rw [hcap_eq kp hkp]
    have h3 :
        ProbComp.eval (actTagCollisionExperiment (C := wordActCarriers)
          (cfg.maxCredit n) (cfg.tag n ck) actTagDistinctCom
          (actNoReissueTagCollider (cfg.toTyped n ck) .pub (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) (A.toTyped n ck))) =
        ProbComp.eval (actTagCollisionExperiment (C := wordActCarriers)
          (cfg.toTyped n ck).maxCredit (cfg.toTyped n ck).mint.tag actTagDistinctCom
          (actNoReissueTagCollider (cfg.toTyped n ck) .pub (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) Acap)) := by
      simp only [actTagCollisionExperiment, actNoReissueTagCollider, ProbComp.eval_bind,
        PMF.bind_bind, hkg, hmc, htg]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
      rw [hcap_eq kp hkp]
    have h4 :
        ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.bindingExperiment
          (actNoReissueComBinder (cfg.toTyped n ck) .pub (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) (A.toTyped n ck))) =
        ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.bindingExperiment
          (actNoReissueComBinder (cfg.toTyped n ck) .pub (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) Acap)) := by
      simp only [Commitment.Scheme.bindingExperiment, BlindCom.toCommitmentScheme,
        actNoReissueComBinder, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        PMF.bind_bind, hkg]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
      rw [hcap_eq kp hkp]
    have h5 :
        ProbComp.eval (inversionExperiment (cfg.toTyped n ck).mint.com.openSample
          ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩)
          (actNoReissueOpenInverter (cfg.toTyped n ck) .pub (dummyNfSec n) (dummyCtx n)
            (dyadicSize Q) (spendExtract.extract n ck) (A.toTyped n ck))) =
        ProbComp.eval (inversionExperiment (cfg.toTyped n ck).mint.com.openSample
          ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩)
          (actNoReissueOpenInverter (cfg.toTyped n ck) .pub (dummyNfSec n) (dummyCtx n)
            (dyadicSize Q) (spendExtract.extract n ck) Acap)) := by
      have hds : dyadicSize Q = (dyadicSize Q - 1) + 1 :=
        (Nat.sub_add_cancel (dyadicSize_pos Q)).symm
      rw [hds]
      simp only [inversionExperiment, actNoReissueOpenInverter, ProbComp.eval_bind,
        PMF.bind_bind, hkg]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ =>
        Probability.PMF.bind_congr_on_support _ _ _ fun jStar _ =>
          Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
      rw [hcap_eq kp hkp]
    simp only [Experiment.succProbability] at hbound
    rw [eval_inversionExperiment_beq_congr instBEqOfDecidableEq List.instBEq
      (fun x y => Bool.eq_iff_iff.mpr (by
        change (@BEq.beq _ instBEqOfDecidableEq x y = true) ↔ (@BEq.beq _ List.instBEq x y = true)
        simp only [beq_iff_eq]))] at hbound
    dsimp only at hbound ⊢
    rw [hG, h1, h2, h3, h4, h5]
    dsimp only
    refine le_trans (le_of_eq ?_) hbound
    congr 1
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun kp _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    congr 2
    simp only [decide_eq_decide]
  | priv =>
    have hcap_eq : ∀ kp ∈ (ProbComp.eval (cfg.sig.keyGen n)).support,
        Acap kp.1 none = A.toTyped n ck kp.1 none :=
      fun kp hkp => cappedTypedChalBindAdv_eq_of_le A (hKeyCap kp hkp)
    have hG :
        ProbComp.eval (do
          let (pk, sk) ← cfg.sig.keyGen n
          let (out, st) ←
            ((ProbOracleComp.simulateState
                (actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
                (A.toTyped n ck pk none)).run ⟨[], [], [], [], []⟩).run
              (cfg.toTyped n ck).spendSys.simProve
          return decide (out.req.debit ≤ cfg.maxCredit n) &&
            (cfg.toTyped n ck).spendSys.verify
              ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩ out.req.proof &&
            decide (out.req.nf ∈ st.honestNullifiers ∧
              (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry wordActTypes) ∉
                st.logged)) =
        ProbComp.eval (do
          let (pk, sk) ← (cfg.toTyped n ck).mint.sig.keyGen
          let (out, st) ←
            ((ProbOracleComp.simulateState
                (actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
                (Acap pk none)).run ⟨[], [], [], [], []⟩).run
              (cfg.toTyped n ck).spendSys.simProve
          return decide (out.req.debit ≤ (cfg.toTyped n ck).maxCredit) &&
            (cfg.toTyped n ck).spendSys.verify
              ⟨pk, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩ out.req.proof &&
            decide (out.req.nf ∈ st.honestNullifiers ∧
              (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry wordActTypes) ∉
                st.logged)) := by
      simp only [ProbComp.eval_bind, hkg, hmc]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
      rw [hcap_eq kp hkp]
    have h1 :
        ProbComp.eval (simExtractFailExperiment (cfg.toTyped n ck).spendSys
          (spendExtract.extract n ck) (actNoReissueSimExtAdv (cfg.toTyped n ck) .priv
            (dummyNfSec n) (dummyCtx n) (A.toTyped n ck))) =
        ProbComp.eval (simExtractFailExperiment (cfg.toTyped n ck).spendSys
          (spendExtract.extract n ck) (actNoReissueSimExtAdv (cfg.toTyped n ck) .priv
            (dummyNfSec n) (dummyCtx n) Acap)) := by
      simp only [simExtractFailExperiment, ProbOracleComp.runLog, actNoReissueSimExtAdv,
        ProbComp.eval_bind, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, pmf_norm, hkg]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
      rw [hcap_eq kp hkp]
    have h2 :
        ProbComp.eval ((cfg.toTyped n ck).mint.sig.eufCmaExperiment
          (actNoReissueSigForger (cfg.toTyped n ck) .priv (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) (A.toTyped n ck))) =
        ProbComp.eval ((cfg.toTyped n ck).mint.sig.eufCmaExperiment
          (actNoReissueSigForger (cfg.toTyped n ck) .priv (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) Acap)) := by
      simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, actNoReissueSigForger,
        ProbComp.eval_bind, hkg]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
      rw [hcap_eq kp hkp]
    have h3 :
        ProbComp.eval (actTagCollisionExperiment (C := wordActCarriers)
          (cfg.maxCredit n) (cfg.tag n ck) actTagDistinctCom
          (actNoReissueTagCollider (cfg.toTyped n ck) .priv (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) (A.toTyped n ck))) =
        ProbComp.eval (actTagCollisionExperiment (C := wordActCarriers)
          (cfg.toTyped n ck).maxCredit (cfg.toTyped n ck).mint.tag actTagDistinctCom
          (actNoReissueTagCollider (cfg.toTyped n ck) .priv (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) Acap)) := by
      simp only [actTagCollisionExperiment, actNoReissueTagCollider, ProbComp.eval_bind,
        PMF.bind_bind, hkg, hmc, htg]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
      rw [hcap_eq kp hkp]
    have h4 :
        ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.bindingExperiment
          (actNoReissueComBinder (cfg.toTyped n ck) .priv (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) (A.toTyped n ck))) =
        ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.bindingExperiment
          (actNoReissueComBinder (cfg.toTyped n ck) .priv (dummyNfSec n) (dummyCtx n)
            (spendExtract.extract n ck) Acap)) := by
      simp only [Commitment.Scheme.bindingExperiment, BlindCom.toCommitmentScheme,
        actNoReissueComBinder, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        PMF.bind_bind, hkg]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
      rw [hcap_eq kp hkp]
    have h5 :
        ProbComp.eval (inversionExperiment (cfg.toTyped n ck).mint.com.openSample
          ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩)
          (actNoReissueOpenInverter (cfg.toTyped n ck) .priv (dummyNfSec n) (dummyCtx n)
            (dyadicSize Q) (spendExtract.extract n ck) (A.toTyped n ck))) =
        ProbComp.eval (inversionExperiment (cfg.toTyped n ck).mint.com.openSample
          ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩)
          (actNoReissueOpenInverter (cfg.toTyped n ck) .priv (dummyNfSec n) (dummyCtx n)
            (dyadicSize Q) (spendExtract.extract n ck) Acap)) := by
      have hds : dyadicSize Q = (dyadicSize Q - 1) + 1 :=
        (Nat.sub_add_cancel (dyadicSize_pos Q)).symm
      rw [hds]
      simp only [inversionExperiment, actNoReissueOpenInverter, ProbComp.eval_bind,
        PMF.bind_bind, hkg]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ =>
        Probability.PMF.bind_congr_on_support _ _ _ fun jStar _ =>
          Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => ?_
      rw [hcap_eq kp hkp]
    simp only [Experiment.succProbability] at hbound
    rw [eval_inversionExperiment_beq_congr instBEqOfDecidableEq List.instBEq
      (fun x y => Bool.eq_iff_iff.mpr (by
        change (@BEq.beq _ instBEqOfDecidableEq x y = true) ↔ (@BEq.beq _ List.instBEq x y = true)
        simp only [beq_iff_eq]))] at hbound
    dsimp only at hbound ⊢
    rw [hG, h1, h2, h3, h4, h5]
    dsimp only
    refine le_trans (le_of_eq ?_) hbound
    congr 1
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun kp _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    congr 2
    simp only [decide_eq_decide]

/-- Concrete 5-term word-level bound on `actNoReissueChalBindWordGame` in terms of all five
certified word-level reductions: simulation-extractability, EUF-CMA, tag collision resistance,
commitment binding, and dyadic-scaled blind-commitment opening inversion. -/
theorem succProbability_actNoReissueChalBindWordGame_le (cfg : WordActConfig)
    (proofBound sigBound : ℕ → ℕ → ℕ) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (Q : ℕ → ℕ)
    (spendExtract : WordActSpendExtractor) (A : WordActChalBindAdversary)
    (n keyCap : ℕ)
    (hproofBound : ∀ ck stmtWord pf,
      pf ∈ (ProbComp.eval (cfg.spendSys.simulate n ck stmtWord)).support →
        pf.length ≤ proofBound n (ck.length + stmtWord.length))
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sig.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length)
    (hKeyCap : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ kp ∈ (ProbComp.eval (cfg.sig.keyGen n)).support,
        (encActKeyInput (ck, kp.1, match mode with | .pub => some kp.1 | .priv => none)).length ≤
          keyCap)
    (hQ : ∀ w : List Bool, w.length ≤ keyCap → (A n w).IsQueryBounded (Q n))
    (hNoIssue : ∀ w : List Bool, w.length ≤ keyCap →
      (A n w).QueriesSatisfy isNotColludingIssueWord) :
    Game.succProbability (ProbComp.eval
        (actNoReissueChalBindWordGame cfg mode dummyNfSec dummyCtx A n)) ≤
      Game.succProbability (simExtractFailWordGame actSpendStmtDecoder cfg.com.keyGen
        (fun m ck => (cfg.toTyped m ck).spendSys) spendExtract.extract
        (actNoReissueSimExtAdvWord cfg proofBound mode dummyNfSec dummyCtx A) n) +
      Game.succProbability (ProbComp.eval (cfg.sig.eufCmaGame
        (actNoReissueSigForgerWord cfg sigBound mode dummyNfSec dummyCtx spendExtract A) n)) +
      Game.succProbability (collisionGameFor cfg.com.keyDist (actTagFullHash cfg)
        (actTagFullValid cfg)
        (actNoReissueTagColliderWord cfg mode dummyNfSec dummyCtx encActTagPair spendExtract A) n) +
      Game.succProbability (cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist
        (actNoReissueComBinderWord cfg mode dummyNfSec dummyCtx spendExtract A) n) +
      (dyadicSize (Q n) : ℝ≥0) * Game.succProbability (ProbComp.eval
        (blindComInversionWordGame cfg.com
          (fun m => encActComMsg ⟨dummyNfSec m, dummyCtx m, 0⟩)
          (actNoReissueOpenInverterWord cfg mode dummyNfSec dummyCtx Q spendExtract A) n)) := by
  rw [actNoReissueChalBindWordGame, ProbComp.eval_bind,
    eval_simExtractFailWordGame_actNoReissueSimExtAdvWord_eq cfg proofBound mode dummyNfSec
      dummyCtx spendExtract A n hproofBound,
    eval_eufCmaGame_actNoReissueSigForgerWord_eq cfg sigBound mode dummyNfSec dummyCtx
      spendExtract A n hsigBound,
    eval_collisionGame_actNoReissueTagColliderWord_full_eq cfg mode dummyNfSec dummyCtx
      spendExtract A n,
    eval_bindingGame_actNoReissueComBinderWord_eq cfg mode dummyNfSec dummyCtx spendExtract A n,
    eval_blindComInversionWordGame_actNoReissueOpenInverterWord_eq cfg mode dummyNfSec dummyCtx Q
      spendExtract A n]
  exact succProb_bind_le_add5_scale (ProbComp.eval (cfg.com.keyGen n)) _ _ _ _ _ _
    (dyadicSize (Q n) : ℝ≥0) fun ck hck =>
      succProb_noReissue_simGame_congr_on_keyGen cfg mode dummyNfSec dummyCtx spendExtract A ck
        (hKeyCap ck hck) hQ hNoIssue

/-- Asymptotic word-level `ACT-ChalBind-NoReissue` security for the post-ZK, post-hiding
simulated game `actNoReissueChalBindWordGame` (`G₂'`, paired with Hops 1–2 in
`ACT.ChallengeBindingPolyTime` to bound real `actChalBindWordGame`): assuming fresh-statement
simulation-extractability for `cfg.spendSys`, `cfg.sig.EUFCMA`, 4-argument tag collision resistance
(`CollisionResistantForOn`), commitment binding (`CommitmentScheme.Binding`), and commitment
computational hiding (`CommitmentScheme.ComputationalHiding`, yielding blind-commitment
opening-inversion hardness via
`CommonPolyTime.negligible_blindComInversionWordGame_of_hiding_binding`), every uniform strict
oracle-PPT adversary making zero colluding `.issue` queries wins `G₂'` with negligible
probability. -/
theorem negligible_actNoReissueChalBindWordGame_of_assumptions (cfg : WordActConfig)
    (mode : ACT.VerifiabilityMode)
    (spendExtract : WordActSpendExtractor)
    (hSimExt : Game.Indistinguishable
      (fun B n => simExtractFailWordGame actSpendStmtDecoder cfg.com.keyGen
        (fun m ck => (cfg.toTyped m ck).spendSys) spendExtract.extract B n)
      (fun _ _ => PMF.pure false)
      (IsOraclePPT (encSilentOption (encProd encActSpendStmt encBits))))
    (hEUF : cfg.sig.EUFCMA)
    (hTagCR : CollisionResistantForOn (encProd encUnary encBits) cfg.com.keyDist
      (actTagFullHash cfg) (actTagFullValid cfg))
    (hBind : cfg.com.toCommitmentScheme.Binding cfg.com.keyDist)
    (hHide : cfg.com.toCommitmentScheme.ComputationalHiding cfg.com.keyDist)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdummyNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdummyCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    (A : WordActChalBindAdversary) (hA : IsOraclePPT encActChalBindOutput A)
    (hNoIssue : ∀ n w, (A n w).QueriesSatisfy isNotColludingIssueWord) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval
        (actNoReissueChalBindWordGame cfg mode dummyNfSec dummyCtx A n)) := by
  obtain ⟨proofBound, hproofPoly, _, _, hproofLen⟩ :=
    cfg.spendSys.toWordProverSystem.exists_proof_length_bound
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := cfg.sig.toSignatureScheme.exists_sign_length_bound
  obtain ⟨cCk, dCk, hCk⟩ := cfg.com.keyGen_ppt.length_le
  obtain ⟨cKg, dKg, hKg⟩ := cfg.sig.keyGen_ppt.length_le
  obtain ⟨qC, qD, hqb⟩ := hA.on.query_bounds
  let keyCap (n : ℕ) : ℕ :=
    2 * (cCk * (n + 1) ^ dCk) + 4 * (cKg * (n + 1) ^ dKg) + 4
  let Q (n : ℕ) : ℕ := qC * (2 * n + keyCap n + 3) ^ qD
  have hKeyCap_poly : ComputableInPolyTime keyCap encUnary encUnary := by
    dsimp only [keyCap]
    fun_prop
  have hQ_poly : ComputableInPolyTime Q encUnary encUnary := by
    dsimp only [Q]
    fun_prop
  have hKeyCap_le : ∀ n, ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ kp ∈ (ProbComp.eval (cfg.sig.keyGen n)).support,
        (encActKeyInput (ck, kp.1, match mode with | .pub => some kp.1 | .priv => none)).length ≤
          keyCap n := by
    intro n ck hck kp hkp
    have h1 : ck.length ≤ cCk * (n + 1) ^ dCk := by
      simpa [encUnary_apply, encBits_apply] using hCk n ck hck
    have h2 : kp.1.length ≤ cKg * (n + 1) ^ dKg := by
      have hkg := hKg n kp hkp
      simp only [encUnary_apply, List.length_replicate, length_encProd, encBits_apply] at hkg
      omega
    dsimp only [keyCap, encActKeyInput]
    cases mode <;> enc_len [encSilentOption_none, encSilentOption_some]
  have hQ_bound : ∀ n (w : List Bool), w.length ≤ keyCap n → (A n w).IsQueryBounded (Q n) := by
    intro n w hw
    refine (hqb (n, w)).1.mono ?_
    dsimp only [Q]
    refine Nat.mul_le_mul_left qC (Nat.pow_le_pow_left ?_ qD)
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
    omega
  have hSim := Game.Indistinguishable.negligible_succProbability hSimExt
    (actNoReissueSimExtAdvWord cfg proofBound mode dummyNfSec dummyCtx A)
    (isOraclePPT_actNoReissueSimExtAdvWord cfg hproofPoly mode hdummyNf hdummyCtx hA)
  have hSig := hEUF.negligible
    (actNoReissueSigForgerWord cfg sigBound mode dummyNfSec dummyCtx spendExtract A)
    (isOraclePPT_actNoReissueSigForgerWord cfg hsigPoly mode hdummyNf hdummyCtx spendExtract hA)
  have hTag := hTagCR.negligible
    (actNoReissueTagColliderWord cfg mode dummyNfSec dummyCtx encActTagPair spendExtract A)
    (isPPTOn_actNoReissueTagColliderWord cfg mode hdummyNf hdummyCtx
      (ComputableInPolyTime.of_eq (f := encActTagPair) (encIn := encActTagPair)
        (encOut := encBits) fun _ => rfl)
      spendExtract hA)
  have hCom := hBind
    (actNoReissueComBinderWord cfg mode dummyNfSec dummyCtx spendExtract A)
    (isPPTOn_actNoReissueComBinderWord cfg mode hdummyNf hdummyCtx spendExtract hA)
  have hm₀ : ComputableInPolyTime (fun m => encActComMsg ⟨dummyNfSec m, dummyCtx m, 0⟩)
      encUnary encBits := by
    realize_ppt
  have hm₁ : ComputableInPolyTime (fun m => encActComMsg ⟨dummyNfSec m, dummyCtx m, 1⟩)
      encUnary encBits := by
    realize_ppt
  have hmne : ∀ m, encActComMsg ⟨dummyNfSec m, dummyCtx m, 0⟩ ≠
      encActComMsg ⟨dummyNfSec m, dummyCtx m, 1⟩ := by
    intro m heq
    have h := encActComMsg.injective heq
    exact Nat.zero_ne_one (congrArg ActComMsg.credit h)
  have hInv := negligible_blindComInversionWordGame_of_hiding_binding cfg.com hHide hBind
    hm₀ hm₁ hmne
    (actNoReissueOpenInverterWord cfg mode dummyNfSec dummyCtx Q spendExtract A)
    (isPPT_actNoReissueOpenInverterWord cfg mode hdummyNf hdummyCtx hQ_poly spendExtract hA)
  have hle := fun n => succProbability_actNoReissueChalBindWordGame_le cfg proofBound sigBound mode
    dummyNfSec dummyCtx Q spendExtract A n (keyCap n) (hproofLen n) (hsigLen n)
    (hKeyCap_le n) (hQ_bound n) (fun w _ => hNoIssue n w)
  negligible using hle

end Headlines

end Cslib.Crypto.AnonymousToken.MintPresent
