/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.CDHAdapter
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.CDHLoopBridge
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.CDHTargetBridge
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.OutSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindSum
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Internal Bridge from `saltedThreshOPRFHitExperiment` to `saltedThreshOPRFCDHGame`

Internal proof-scaffolding module (not re-exported by `SaltedThresholdOPRF.lean`):
reduces `saltedThreshOPRFHitExperiment` (for `0 < T` and `xDummy : X`) through `SaltedFDH` and
`CDHTargetBridge.avg_fdhTarget_le_cdhGame` to `saltedThreshOPRFCDHGame`, keeping the internal
`oprfToFdh` adapter private to the bridge so no uncertified reduction appears in a public theorem's
upper bound.

**Scope disclosure:** Internal scaffolding for intermediate conditional CDH/target-hitting
reduction steps (and their conditional `AI-ROM`, pure-ROM, and asymptotic lifts) without an
adversary efficiency class; standalone computational CDH hardness is tracked separately in `#25914`.
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.ThresholdPRF
open scoped ENNReal

section HitBridge

variable {F Party G Salt X Out State : Type}
  [Field F] [Fintype Party] [DecidableEq Party] [AddCommGroup G] [Module F G]

private def hashOutCost {Salt X G : Type} : SaltedThreshOPRFDomain Salt X G → ℕ
  | (_, .hashOut _ _) => 1
  | (_, .hashIn _) => 0

omit [DecidableEq Party] in
private theorem isCostBounded_hashOutCost_postLoop [DecidableEq X] {T : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (sk : F)
    (r : Shamir.Randomness params) (a : Salt)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) (xStar : X) :
    ∀ (rem : ℕ) (st : Option (State × (G ⊕ Out))),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) hashOutCost)
        (saltedThreshOPRFPostLoop params I g sk r a B xStar rem st) ((rem + 1) * T)
  | rem, st => by
    rw [saltedThreshOPRFPostLoop_eq]
    refine (((hB _).of_le fun q => by rcases q with _ | ⟨_, _ | _⟩ <;> simp [hashOutCost]).bind
      (m := rem * T) fun resp => ?_).mono (le_of_eq (by ring))
    cases resp with
    | guess _ | challenge _ _ => exact .pure _ _
    | eval _ x _ _ =>
      cases rem with
      | zero => exact .pure _ _
      | succ rem' =>
        by_cases hx : x = xStar
        · simp [hx, OracleComp.IsCostBounded.pure]
        · simp only [hx, ↓reduceIte]
          exact ((isCostBounded_query hashOutCost (a, .hashIn x)).bind fun _ =>
            isCostBounded_hashOutCost_postLoop params I g sk r a hB xStar rem' _).mono
              (by simp [hashOutCost])

omit [DecidableEq Party] in
private theorem isCostBounded_hashOutCost_trackLoop [Fintype Out] [Nonempty Out] [DecidableEq X]
    {T : ℕ} (params : Shamir.Params F Party) (I : Finset Party) (g : G) (sk : F)
    (r : Shamir.Randomness params) (a : Salt)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (evalLog : List X) (st : Option (State × (G ⊕ Out))),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) hashOutCost)
        (saltedThreshOPRFTrackLoop params I g false sk r a B rem evalLog st) ((rem + 2) * T)
  | rem, evalLog, st => by
    rw [saltedThreshOPRFTrackLoop_eq]
    refine (((hB _).of_le fun q => by rcases q with _ | ⟨_, _ | _⟩ <;> simp [hashOutCost]).bind
      (m := (rem + 1) * T) fun resp => ?_).mono (le_of_eq (by ring))
    cases resp with
    | guess _ => exact .pure _ _
    | challenge xStar _ =>
      by_cases hm : xStar ∈ evalLog
      · simp [oprfTrackBody, hm, OracleComp.IsCostBounded.pure]
      · simp only [oprfTrackBody, hm, ↓reduceIte, Bool.false_eq_true]
        exact ((isCostBounded_sample hashOutCost ($ᵗ Out)).bind fun _ =>
          (isCostBounded_hashOutCost_postLoop params I g sk r a hB xStar rem _).bind fun b =>
            .pure (b, some xStar) 0).mono (by omega)
    | eval _ x _ _ =>
      cases rem with
      | zero => exact .pure _ _
      | succ rem' =>
        simpa [oprfTrackBody] using ((isCostBounded_query hashOutCost (a, .hashIn x)).bind
          fun _ => isCostBounded_hashOutCost_trackLoop params I g sk r a hB rem'
            (x :: evalLog) _).mono (by simp [hashOutCost])

private theorem pmf_bind_apply_le_sum {α ι : Type} [Fintype ι]
    (μ : PMF α) (f : α → Game) (g : ι → α → Game)
    (h : ∀ a, f a true ≤ ∑ i : ι, g i a true) :
    (μ.bind f) true ≤ ∑ i : ι, (μ.bind (g i)) true := by
  simpa [Probability.PMF.bind_apply_of_forall] using
    Probability.PMF.bind_apply_le_add_sum μ f (fun _ => PMF.pure false) g true
      (fun a => by simpa using h a)

omit [DecidableEq Party] in
private theorem bfrom_hit_pmf_eq [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out]
    {P q : ℕ} (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    (B : SaltedThreshOPRFOnline F Party G Salt X Out State params I) :
    bfromGame O (saltedThreshOPRFHitExperiment params I g q) B =
      O.toPMF.bind fun H_aux => (restrictHashIn O).toPMF.bind fun H_in =>
        (PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype Salt).bind fun a =>
          (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
            (ProbComp.eval (((simulateState logHandler (saltedThreshOPRFTrackLoop params I g false
              (sk : F) r a B q [] none)).run []).run fun d =>
                pure (combineOracle H_in H_aux d))).bind fun ⟨⟨_, chal⟩, log⟩ =>
                match chal with
                | none => PMF.pure false
                | some xStar => PMF.pure (log.any fun entry =>
                    decide (entry.1 = (a, OPRFORequest.hashOut xStar
                      ((sk : F) • H_in (a, xStar))))) := by
  unfold bfromGame evalAgainstOracle saltedThreshOPRFHitExperiment
  conv_lhs => rw [← toPMF_bind_restrictHashIn_combine O]
  simp only [PMF.bind_bind, PMF.bind_map, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun H_aux => congrArg (PMF.bind _) (funext fun H_in =>
    congrArg (PMF.bind _) (funext fun sk => ?_)))
  rw [PMF.bind_comm (PMF.uniformOfFintype (Shamir.Randomness params)) (PMF.uniformOfFintype Salt)]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun r =>
    congrArg (PMF.bind _) (funext fun ⟨⟨_, chal⟩, log⟩ => ?_)))
  cases chal <;> simp [combineOracle, run_pure, run_query, ProbComp.eval_pure]

private theorem hit_trackLoop_le_sum_fdh [Fintype F]
    [DecidableEq G] [DecidableEq Salt] [DecidableEq X] [Fintype Out] [Nonempty Out]
    {q T : ℕ} (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) (g : G) (xDummy : X)
    (H_aux : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out) (H_in : Salt × X → G)
    (sk : Fˣ) (a : Salt) (r : Shamir.Randomness params)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ((ProbComp.eval (((simulateState logHandler (saltedThreshOPRFTrackLoop params I g false
      (sk : F) r a B q [] none)).run []).run fun d => pure (combineOracle H_in H_aux d))).bind
        fun ⟨⟨_, chal⟩, log⟩ => match chal with
          | none => PMF.pure false
          | some xStar => PMF.pure (log.any fun entry =>
              decide (entry.1 = (a, OPRFORequest.hashOut xStar ((sk : F) • H_in (a, xStar))))))
      true ≤
    ∑ idxOut : Fin ((q + 2) * T),
      (ProbComp.eval ((oprfPreStepToFdh params I J hIJ g H_aux idxOut.val xDummy B
        (fun l : J => Shamir.share params r (sk : F) l.val) ((sk : F) • g) a q [] [] none >>=
        fdhRealCont params I J hIJ g q H_aux idxOut.val xDummy sk a B q []).run
          fun p => pure (H_in p))) true := by
  rw [run_simulateState, show (fun q s => ((logHandler q).run s).run fun d =>
      pure (combineOracle H_in H_aux d)) = fun d l =>
      pure (combineOracle H_in H_aux d, l ++ [(d, combineOracle H_in H_aux d)]) from
      funext fun _ => funext fun _ => by simp [logHandler, StateT.run, run_query], PMF.bind_apply]
  let gIdx (idxOut : Fin ((q + 2) * T)) :
      (Bool × Option X) × List (SaltedThreshOPRFDomain Salt X G × OPRFOReply G Out) → ℝ≥0∞
    | ⟨⟨_, chal⟩, log⟩ => (match chal with
      | none => PMF.pure false
      | some xStar => PMF.pure (decide ((extractOutLog a log)[idxOut.val]? =
          some (xStar, (sk : F) • H_in (a, xStar))))) true
  refine (Probability.PMF.tsum_mul_mono_support _ (g := fun z => ∑ idxOut, gIdx idxOut z)
      fun z hz => ?_).trans ?_
  · rcases z with ⟨⟨_, _ | xStar⟩, log⟩
    · simp [gIdx]
    · have hlen : (extractOutLog a log).length ≤ (q + 2) * T := by
        simpa [extractOutLog] using measure_runState_le
          (isCostBounded_hashOutCost_trackLoop params I g (sk : F) r a hB q [] none)
          (fun d l => pure (combineOracle H_in H_aux d, l ++ [(d, combineOracle H_in H_aux d)]))
          (fun l => (extractOutLog a l).length) (fun d l _ hz' => by
            simp only [StateT.run, ProbComp.eval_pure, PMF.support_pure,
              Set.mem_singleton_iff] at hz'
            rw [congrArg Prod.snd hz', extractOutLog_append, List.length_append]
            rcases d with ⟨a', _ | ⟨_, _⟩⟩ <;> simp [extractOutLog, hashOutCost]
            split_ifs <;> simp) [] _ hz
      simpa [gIdx] using Probability.PMF.pure_le_pure_add_sum_decide (col := false) fun hhit =>
        Or.inr (exists_extractOutLog_getElem?_of_any a log xStar ((sk : F) • H_in (a, xStar))
          hlen hhit)
  · simp_rw [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_le_sum fun idxOut _ => ?_
    have hsub := ENNReal.coe_le_coe.mpr (eval_trackLoop_idx_le_fdh params I J hIJ hJ.ge g q
      H_aux idxOut.val xDummy sk r a H_in B q [] none [])
    dsimp only [Game.succProbability] at hsub
    rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), PMF.bind_apply] at hsub
    exact (le_of_eq (tsum_congr fun ⟨⟨_, chal⟩, _⟩ => by
      dsimp only [gIdx]
      cases chal <;> rfl)).trans (hsub.trans_eq (by simp [extractOutLog]))

/-- For `0 < T` and `xDummy : X`, `Pr[HitExperiment]` of an adaptive adversary making at most `T`
random-oracle queries per round reduces through `SaltedFDH` and `CDHTargetBridge` to
`saltedThreshOPRFCDHGame` without exposing the internal `oprfToFdh` adapter. -/
public theorem bfrom_hit_cdh_pos_le [Fintype F] [DecidableEq F]
    [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out]
    {P q T : ℕ} (hT : 0 < T) (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) (g : G) (hg : Function.Bijective fun k : F => k • g)
    (xDummy : X) (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
    {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedThreshOPRFHitExperiment params I g q) B) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) *
        ((P : ℝ) / (Fintype.card Salt : ℝ) +
          (((q + 1) * (3 * T) + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) +
          (((q + 1) * (3 * T) : ℕ) : ℝ) *
            (Game.succProbability (saltedThreshOPRFCDHGame params I J hIJ g q T O B) : ℝ)) := by
  have hOut_pos : (0 : ℝ) < ((q + 2) * T : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hT)
  let fdhG (idxOut : Fin ((q + 2) * T)) (H_aux) : Game := bfromGame (restrictHashIn O)
    (saltedFdhExp blsPerm q) (oprfToFdh params I J hIJ g q H_aux idxOut.val xDummy B)
  have henn : (bfromGame O (saltedThreshOPRFHitExperiment params I g q) B) true ≤
      ∑ idxOut : Fin ((q + 2) * T), (O.toPMF.bind (fdhG idxOut)) true := by
    rw [bfrom_hit_pmf_eq params I g O B]
    simp only [fdhG, bfrom_oprfToFdh_eq params I J hIJ hJ g q _ _ xDummy O B]
    exact pmf_bind_apply_le_sum O.toPMF _ _ fun H_aux =>
      pmf_bind_apply_le_sum (restrictHashIn O).toPMF _ _ fun H_in =>
        pmf_bind_apply_le_sum (PMF.uniformOfFintype Fˣ) _ _ fun sk =>
          pmf_bind_apply_le_sum (PMF.uniformOfFintype Salt) _ _ fun a =>
            pmf_bind_apply_le_sum (PMF.uniformOfFintype (Shamir.Randomness params)) _ _
              fun r => hit_trackLoop_le_sum_fdh params I J hIJ hJ g xDummy H_aux H_in sk a r hB
  have hsum : (Game.succProbability (bfromGame O (saltedThreshOPRFHitExperiment params I g q) B) :
      ℝ) ≤ ∑ idxOut, ∑ H_aux, (O.toPMF H_aux).toReal *
        (Game.succProbability (fdhG idxOut H_aux) : ℝ) := by
    have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _) henn
    rw [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _] at hr
    simpa only [Probability.PMF.bind_apply_toReal, Game.coe_succProbability] using hr
  have hinner (idxOut : Fin ((q + 2) * T)) :
      ∑ H_aux, (O.toPMF H_aux).toReal * (Game.succProbability (fdhG idxOut H_aux) : ℝ) ≤
        ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G : ℝ)) +
          (((q + 1) * (3 * T) : ℕ) : ℝ) * ∑ H_aux, (O.toPMF H_aux).toReal *
            (Game.succProbability (saltedFdhTargetInvertGame (fun pk => ⇑(blsPerm pk)) q (3 * T)
              (restrictHashIn O) (oprfToFdh params I J hIJ g q H_aux idxOut.val xDummy B)) :
              ℝ) := by
    refine (Finset.sum_le_sum fun H_aux _ => mul_le_mul_of_nonneg_left (bfrom_saltedFdh_le (q := q)
      blsPerm (restrictHashIn O) _ (isQueryBounded_oprfToFdh hT params I J hIJ g q H_aux
        idxOut.val xDummy hB)) ENNReal.toReal_nonneg).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal,
      one_mul, mul_left_comm (O.toPMF _).toReal, ← Finset.mul_sum]
  have havg := mul_le_mul_of_nonneg_left
    (avg_fdhTarget_le_cdhGame (q := q) hT params I J hIJ g hg xDummy O B) hOut_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hOut_pos.ne', one_mul] at havg
  refine (hsum.trans (((Finset.sum_le_sum fun idxOut _ => hinner idxOut).trans_eq (by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum])).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left havg (by positivity))))).trans_eq ?_
  push_cast
  ring

end HitBridge

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
