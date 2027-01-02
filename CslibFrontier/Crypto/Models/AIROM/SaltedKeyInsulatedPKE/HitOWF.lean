/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.PreLoop
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.QueryBounds
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.Linarith

/-!
# Seed-Hitting, Preimage Extraction, and Zero-Query Corollaries for Key-Insulated PKE

This module relates the blind seed-hitting experiment `kiSeedHitExp` from
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Defs` to:

* Pre-challenge / post-challenge splitting with explicit `((q + 1) * T) / |R|` loss
  (`succProbability_kiSeedHit_le_post`).
* Post-challenge preimage extraction (`succProbability_kiPostHit_le_invert`) and inclusion in full
  extraction (`succProbability_kiPostInvert_le_invert`), giving
  `succProbability_kiSeedHit_le_full_invert`.
* Exact `|Period|` reduction to the trapdoor-free single-period OWF inversion experiment
  `kiSinglePeriodOWFExp` (`succProbability_kiPostInvert_eq_card_mul_owf`).
* Exact zero-hitting at `T = 0` (`succProbability_kiSeedHit_eq_zero_of_zero_queries`) and
  unconditional `T = 0` `BF-ROM` bounds (`bfrom_kiRealIdeal_zero_le`, `bfrom_kiLR_zero_le`).
* Combined OWF `BF-ROM` corollaries (`bfrom_kiRealIdeal_le_owf`, `bfrom_kiLR_le_owf`).

**Scope disclosure (#25914):** All security bounds in this module (`bfrom_kiRealIdeal_le_owf`,
`bfrom_kiLR_le_owf`, `bfrom_kiRealIdeal_zero_le`, `bfrom_kiLR_zero_le`) are in the `(P, T)`-`BF-ROM`
(fixed `P`-bit-fixing oracle `O`), prior to presampling to `(S, T)`-`AI-ROM` (`S`-bit advice),
despite the `AIROM/` module path. `hB : forall obs, (B obs).IsQueryBounded T` is a per-step query
bound (yielding `(q + 1) * T` pre-challenge and `(q + 2) * T` total queries), not a single global
budget `T`. `kiSinglePeriodOWFExp` measures OWF inversion of the same online adversary `B` against
the same bit-fixing oracle `O` via post-challenge query-log extraction (`kiFindPreimage`), rather
than a standalone ROM OWF inverter without `O`, and for `T >= 1` no adversary efficiency class or
reduction efficiency certificate is formalized.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal

/-! ### Hit, Inversion, Split, and Zero-Query Theorems -/

section Relations

variable {Salt K Period PKt R C State Req : Type} {kLen mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype Period] [DecidableEq Period]
  [Fintype PKt] [DecidableEq PKt]
  [Fintype R] [Nonempty R] [DecidableEq R]

omit [Nonempty K] in
/-- Post-challenge seed-hitting implies post-challenge preimage extraction in `kiPostInvertExp`. -/
public theorem succProbability_kiPostHit_le_invert [DecidableEq C] {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    Game.succProbability (bfromGame O (kiPostHitExp derivePK f q) B) ≤
      Game.succProbability (bfromGame O (kiPostInvertExp derivePK f q) B) := by
  rw [Game.succProbability_le_iff_apply_true_le, Game.coe_succProbability_ennreal]
  simp only [bfromGame, evalAgainstOracle, kiPostHitExp, kiPostInvertExp,
    run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine Probability.PMF.bind_apply_mono_on_support O.toPMF true fun H _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun a _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun g _ =>
        Probability.PMF.bind_apply_mono_on_support _ true fun r _ =>
          Probability.PMF.bind_apply_mono_on_support _ true fun u _ =>
            Probability.PMF.bind_apply_mono_on_support _ true fun res _ => ?_
  cases res with
  | inl _ => exact le_rfl
  | inr p =>
    rcases p with ⟨qRem, tStar, _, st⟩
    simp only [run_bind, run_pure, run_simulateState_log, ProbComp.eval_bind, ProbComp.eval_pure]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun z _ => ?_
    have hinv_eq := congrArg (fun ν : Game => ν true)
      (eval_kiFindPreimage_eq f a (derivePK (g tStar)) (f (derivePK (g tStar)) r) H z.2
        (d := fun _ => inferInstance) (c := fun _ _ => inferInstance))
    refine (congrArg (fun b => PMF.pure b true) (any_kiHitSeed_eq a r _ z.2)).le.trans
      (le_trans ?_ hinv_eq.symm.le)
    by_cases hh : z.2.any (kiHitSeed a r) = true
    · rw [hh, kiFindPreimage_eq_true_of_any_kiHitSeed f a (derivePK (g tStar)) r z.2 hh]
    · simp [Bool.eq_false_iff.mpr hh]

omit [Nonempty K] in
/-- Post-challenge preimage extraction is bounded by full preimage extraction (`kiInvertExp`). -/
public theorem succProbability_kiPostInvert_le_invert [DecidableEq C] {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    Game.succProbability (bfromGame O (kiPostInvertExp derivePK f q) B) ≤
      Game.succProbability (bfromGame O (kiInvertExp derivePK f q) B) := by
  rw [Game.succProbability_le_iff_apply_true_le, Game.coe_succProbability_ennreal]
  simp only [bfromGame, evalAgainstOracle, kiPostInvertExp, kiInvertExp,
    run_bind, run_sample, run_simulateState_log, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine Probability.PMF.bind_apply_mono_on_support O.toPMF true fun H _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun a _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun g _ =>
        Probability.PMF.bind_apply_mono_on_support _ true fun r _ =>
          Probability.PMF.bind_apply_mono_on_support _ true fun u _ => ?_
  rw [← map_fst_eval_runLog (kiPreLoop (fun t => pure (g t)) B a (fun t => derivePK (g t)) q
      ∅ none) fun x => pure (H x)]
  simp only [runLog, runState_bind, StateT.run_bind, ProbComp.eval_bind, PMF.bind_bind,
    PMF.bind_map]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun z₁ _ => ?_
  rcases z₁ with ⟨res₁, log₁⟩
  cases res₁ with
  | inl _ => simp [runState_pure, StateT.run_pure, ProbComp.eval_pure]
  | inr w =>
    rcases w with ⟨qRem, tStar, _, st⟩
    simp only [Function.comp_def, runState_bind, StateT.run_bind, runState_pure, StateT.run_pure,
      runState_log_append, run_bind, run_simulateState_log, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun z₂ _ => ?_
    have h1 := eval_kiFindPreimage_eq f a (derivePK (g tStar)) (f (derivePK (g tStar)) r) H z₂.2
      (d := fun _ => inferInstance) (c := fun _ _ => inferInstance)
    have h2 := eval_kiFindPreimage_eq f a (derivePK (g tStar)) (f (derivePK (g tStar)) r) H
      (log₁ ++ z₂.2) (d := fun _ => inferInstance) (c := fun _ _ => inferInstance)
    refine (congrArg (fun ν : Game => ν true) h1).le.trans
      (le_trans ?_ (congrArg (fun ν : Game => ν true) h2).symm.le)
    rw [kiFindPreimage_eq_any, kiFindPreimage_eq_any, List.any_append]
    cases (log₁.any _) <;> cases (z₂.2.any _) <;> simp

private theorem pre_hit_avg_le {Salt K Period PKt R C State Req : Type} {kLen mLen T : ℕ}
    [DecidableEq Salt] [DecidableEq Period] [Fintype R] [Nonempty R] [DecidableEq R]
    (g : Period → BitString kLen)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T)
    (H : KIDomain Salt K Period PKt R → BitString kLen)
    (a : Salt) (pk : Period → PKt) (q : ℕ) :
    ((PMF.uniformOfFintype R).bind fun r =>
      (ProbComp.eval ((kiPreLoop (fun t => pure (g t)) B a pk q ∅ none).runLog
        fun x => pure (H x))).map fun z => z.2.any (kiHitSeed a r)) true ≤
      (((q + 1) * T : ℕ) : ℝ≥0∞) / (Fintype.card R : ℝ≥0∞) := by
  refine (Probability.PMF.bind_uniformOfFintype_map_true_le _ _
    ((((q + 1) * T : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card R)) fun z hz => ?_).trans_eq
      (by simp [div_eq_mul_inv])
  let seeds : List R := z.2.filterMap fun e => match e.1 with
    | Sum.inr (a', _, _, r') => if a' = a then some r' else none
    | Sum.inl _ => none
  have hpre_bd : (kiPreLoop (fun t => pure (g t)) B a pk q ∅ none).IsQueryBounded ((q + 1) * T) :=
    (isQueryBounded_kiPreLoop (c := 0) (fun _ => .pure _ 0) hB a pk q ∅ none).mono (by omega)
  refine (MeasureTheory.measure_mono fun r hr => by
    rcases (by simpa using hr) with ⟨_, _, _, _, hm, hh⟩ | ⟨a', t', pk', r', val, hm, hh⟩
    · simp [kiHitSeed] at hh
    · obtain ⟨ha, rfl⟩ := of_decide_eq_true hh
      exact List.mem_filterMap.mpr ⟨(Sum.inr (a', t', pk', r'), val), hm, by simp [ha]⟩).trans
    ((Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le seeds).trans
      (mul_le_mul_left (Nat.cast_le.mpr ((List.length_filterMap_le _ _).trans
        (hpre_bd.length_runLog_le _ z hz))) _))

omit [Nonempty K] in
/-- **Pre- / Post-Challenge Split.** Pre-challenge queries are independent of `r` and hit
`Sum.inr (a, _, _, r)` with probability at most `((q + 1) * T) / |R|`. -/
public theorem succProbability_kiSeedHit_le_post {P T : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (kiSeedHitExp derivePK f q) B) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card R : ℝ) +
        (Game.succProbability (bfromGame O (kiPostHitExp derivePK f q) B) : ℝ) := by
  have henn : bfromGame O (kiSeedHitExp derivePK f q) B true ≤
      bfromGame O (kiPostHitExp derivePK f q) B true +
        (((q + 1) * T : ℕ) : ℝ≥0∞) / (Fintype.card R : ℝ≥0∞) := by
    simp only [bfromGame, evalAgainstOracle, kiSeedHitExp, kiPostHitExp, kiBlindBody,
      run_bind, run_sample, run_pure, run_simulateState_log, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine Probability.PMF.bind_apply_le_add_const_on_support O.toPMF true fun H _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun a _ =>
        Probability.PMF.bind_apply_le_add_const_on_support _ true fun g _ => ?_
    refine (Probability.PMF.bind_apply_le_add_on_support _ true (fun r _ => ?_)).trans
      (add_le_add le_rfl (pre_hit_avg_le g hB H a (fun t => derivePK (g t)) q))
    refine Probability.PMF.bind_apply_le_add_const_on_support _ true fun u _ => ?_
    rw [← map_fst_eval_runLog (kiPreLoop (fun t => pure (g t)) B a (fun t => derivePK (g t)) q
        ∅ none) fun x => pure (H x)]
    simp only [runLog, runState_bind, StateT.run_bind, ProbComp.eval_bind, PMF.bind_bind,
      PMF.bind_map]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun ⟨res₁, log₁⟩ _ => ?_
    cases res₁ with
    | inl _ =>
      simp only [runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind,
        Function.comp_def, run_pure]
      refine (congrArg (fun b => PMF.pure b true) (any_kiHitSeed_eq a r _ log₁)).le.trans ?_
      cases log₁.any (kiHitSeed a r) <;> simp
    | inr w =>
      rcases w with ⟨qRem, tStar, _, st⟩
      simp only [Function.comp_def, runState_log_append, run_bind, run_pure,
        run_simulateState_log, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.bind_map, List.any_append]
      refine Probability.PMF.bind_apply_le_add_const_on_support _ true fun z₂ _ => ?_
      have hlor (b₁ b₂ : Bool) :
          PMF.pure (b₁ || b₂) true ≤ PMF.pure b₂ true + PMF.pure b₁ true := by
        cases b₁ <;> cases b₂ <;> simp
      refine (congrArg (fun b => PMF.pure b true) (congrArg₂ (· || ·)
        (any_kiHitSeed_eq a r _ log₁) (any_kiHitSeed_eq a r _ z₂.2))).le.trans
        ((hlor _ _).trans_eq (congrArg (· + _) (congrArg (fun b => PMF.pure b true)
          (any_kiHitSeed_eq a r _ z₂.2).symm)))
  have hfin : (((q + 1) * T : ℕ) : ℝ≥0∞) / (Fintype.card R : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, PMF.apply_ne_top _ _⟩)
    (henn.trans_eq (add_comm _ _))
  rw [ENNReal.toReal_add hfin (PMF.apply_ne_top _ _), ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast] at htr
  simpa only [Game.coe_succProbability] using htr

omit [Nonempty K] in
/-- Seed-hitting implies full preimage extraction up to the `((q + 1) * T) / |R|` pre-challenge
loss. -/
public theorem succProbability_kiSeedHit_le_full_invert [DecidableEq C] {P T : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (kiSeedHitExp derivePK f q) B) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card R : ℝ) +
        (Game.succProbability (bfromGame O (kiInvertExp derivePK f q) B) : ℝ) := by
  have h1 := succProbability_kiSeedHit_le_post O derivePK f q hB
  have h2 := NNReal.coe_le_coe.mpr (succProbability_kiPostHit_le_invert O derivePK f q B)
  have h3 := NNReal.coe_le_coe.mpr (succProbability_kiPostInvert_le_invert O derivePK f q B)
  linarith

omit [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype PKt]
  [DecidableEq K] [DecidableEq PKt] [DecidableEq R] in
private theorem kiSinglePeriodOWF_inner_eq [DecidableEq C] (derivePK : BitString kLen → PKt)
    (f : PKt → R → C) (q : ℕ) (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (H : KIDomain Salt K Period PKt R → BitString kLen) (a : Salt) (t0 : Period) :
    ((PMF.uniformOfFintype (BitString kLen)).bind fun sStar =>
      (PMF.uniformOfFintype (Period → BitString kLen)).bind fun g =>
      (PMF.uniformOfFintype R).bind fun r => (PMF.uniformOfFintype (BitString mLen)).bind fun u =>
      let pk := fun t => if t = t0 then derivePK sStar else derivePK (g t)
      (ProbComp.eval ((kiPreLoopAt g B a pk t0 q none).run fun x => pure (H x))).bind fun
        | .inl _ => PMF.pure false | .inr (qRem, _, st) => ProbComp.eval
          ((kiPostInvertTail g B a pk f t0 (derivePK sStar) r u qRem st).run fun x => pure (H x)))
    = (PMF.uniformOfFintype (Period → BitString kLen)).bind fun g =>
      (PMF.uniformOfFintype R).bind fun r => (PMF.uniformOfFintype (BitString mLen)).bind fun u =>
      (ProbComp.eval ((kiPreLoop (fun t => pure (g t)) B a (fun t => derivePK (g t)) q ∅ none).run
        fun x => pure (H x))).bind fun
        | .inr (qRem, tStar, _, st) => if tStar = t0 then ProbComp.eval ((kiPostInvertTail g B a
            (fun t => derivePK (g t)) f t0 (derivePK (g t0)) r u qRem st).run fun x => pure (H x))
            else PMF.pure false | .inl _ => PMF.pure false := by
  conv_rhs => rw [← Probability.PMF.uniformOfFintype_update t0 (γ := BitString kLen)]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun sStar => congrArg _ (funext fun g =>
    congrArg _ (funext fun r => congrArg _ (funext fun u => ?_))))
  let g' := Function.update g t0 sStar
  have hpk := funext fun t => show (if t = t0 then derivePK sStar else derivePK (g t)) =
    derivePK (g' t) by by_cases h : t = t0 <;> simp [g', h]
  have hmap := congrArg (fun ν => ν.bind fun
    | none => PMF.pure false | some (qRem, _, st) => ProbComp.eval ((kiPostInvertTail g' B a
      (fun t => derivePK (g' t)) f t0 (derivePK sStar) r u qRem st).run fun x => pure (H x)))
    (eval_kiPreLoopAt_not_mem_corr g' B a (fun t => derivePK (g' t)) t0 H q ∅
      (Finset.notMem_empty _) none).symm
  simp only [PMF.bind_map, Function.comp_def] at hmap
  rw [hpk, run_kiPreLoopAt_update_eq g sStar B a _ t0 H q none]
  exact (congrArg (PMF.bind _) (funext fun
    | .inl _ => rfl
    | .inr w => by
      simp only [kiPostInvertTail, run_bind, run_simulateState_log]
      exact congrArg (fun m => ProbComp.eval (m >>= _))
        (runState_kiPostLoop_update_eq g sStar B a _ t0 H w.1 _ []))).trans (hmap.trans
    (congrArg (PMF.bind _) (funext fun
      | .inl _ => rfl
      | .inr ⟨_, tStar, _, _⟩ => by
        dsimp only
        split_ifs with ht <;> simp_all [g', Function.update_self])))

omit [Nonempty K] in
/-- **Exact `|Period|` Single-Period OWF Reduction.** Post-challenge preimage extraction equals
`|Period|` times the trapdoor-free single-period OWF inversion probability. -/
public theorem succProbability_kiPostInvert_eq_card_mul_owf [Nonempty Period] [DecidableEq C]
    {P : ℕ} (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    (Game.succProbability (bfromGame O (kiPostInvertExp derivePK f q) B) : ℝ) =
      (Fintype.card Period : ℝ) *
        (Game.succProbability (bfromGame O (kiSinglePeriodOWFExp derivePK f q) B) : ℝ) := by
  have hmul {α : Type} (μ : PMF α) (k₁ k₂ : α → Game) (h : ∀ x, k₁ x true =
      (Fintype.card Period : ℝ≥0∞)⁻¹ * k₂ x true) :
      (μ.bind k₁) true = (Fintype.card Period : ℝ≥0∞)⁻¹ * (μ.bind k₂) true := by
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun x => by rw [h x, mul_left_comm]
  have hstep {α : Type} (μ : PMF α) (k : Period → α → Game) (c : α → Game) (hk : ∀ x,
      ((PMF.uniformOfFintype Period).bind (k · x)) true = (Fintype.card Period : ℝ≥0∞)⁻¹ *
        c x true) := (PMF.bind_comm _ μ k ▸ hmul μ _ c hk :
      ((PMF.uniformOfFintype Period).bind fun t0 => μ.bind (k t0)) true = _)
  have hgame : bfromGame O (kiSinglePeriodOWFExp derivePK f q) B true =
      (Fintype.card Period : ℝ≥0∞)⁻¹ * bfromGame O (kiPostInvertExp derivePK f q) B true := by
    simp only [bfromGame, evalAgainstOracle, kiSinglePeriodOWFExp, kiPostInvertExp,
      run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine hmul _ _ _ fun H => hmul _ _ _ fun a => ?_
    refine (congrArg (fun ν : Game => ν true) (congrArg (PMF.bind _) (funext fun t0 => Eq.trans (by
      simp only [kiPostInvertTail, run_bind, ProbComp.eval_bind]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
        congrArg _ (funext fun _ => congrArg _ (funext fun
          | .inl _ => by simp [run_pure, ProbComp.eval_pure]
          | .inr _ => by
            simp only [run_bind, ProbComp.eval_bind]
            exact congrArg (PMF.bind _) (funext fun ⟨_, log⟩ =>
              (eval_kiFindPreimage_eq f a _ _ H log).trans
                (eval_kiFindPreimage_eq f a _ _ H log).symm)))))))
      (kiSinglePeriodOWF_inner_eq derivePK f q B H a t0)))).trans ?_
    refine (hstep _ _ _ fun g => hstep _ _ _ fun r => hstep _ _ _ fun u => hstep _ _ (fun
      | .inl _ => PMF.pure false
      | .inr ⟨qRem, tStar, _, st⟩ => ProbComp.eval ((kiPostInvertTail g B a
          (fun t => derivePK (g t)) f tStar (derivePK (g tStar)) r u qRem st).run
          fun x => pure (H x))) fun
      | .inl _ => by simp [PMF.bind_const, PMF.pure_apply]
      | .inr ⟨_, tStar, _, _⟩ => (PMF.bind_apply _ _ _).trans <|
          (tsum_eq_single tStar fun _ hne => by
            simp [Ne.symm hne, PMF.pure_apply]).trans
              (by simp [PMF.uniformOfFintype_apply])).trans ?_
    refine congrArg ((Fintype.card Period : ℝ≥0∞)⁻¹ * ·) (congrArg (fun ν : Game => ν true) ?_)
    simp only [kiPostInvertTail, run_bind, ProbComp.eval_bind]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun
        | .inl _ => by simp [run_pure, ProbComp.eval_pure]
        | .inr _ => by
          simp only [run_bind, ProbComp.eval_bind]
          exact congrArg (PMF.bind _) (funext fun ⟨_, log⟩ =>
            (eval_kiFindPreimage_eq f a _ _ H log).trans
              (eval_kiFindPreimage_eq f a _ _ H log).symm)))))
  rw [Game.coe_succProbability, Game.coe_succProbability, hgame, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

omit [Nonempty K] in
/-- Any zero-query online adversary has zero hitting probability in `kiSeedHitExp`. -/
public theorem succProbability_kiSeedHit_eq_zero_of_zero_queries {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (kiSeedHitExp derivePK f q) B) = 0 := by
  have hgame : bfromGame O (kiSeedHitExp derivePK f q) B = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, kiSeedHitExp, run_bind, run_sample, run_pure,
      run_simulateState_log, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    have hz (H : KIDomain Salt K Period PKt R → BitString kLen) (a : Salt)
        (g : Period → BitString kLen) (r : R) (u : BitString mLen) :
        ((ProbComp.eval ((kiBlindBody f (fun t => pure (g t)) B q a (fun t => derivePK (g t))
          r u).runLog fun x => pure (H x))).bind fun z =>
            PMF.pure (z.2.any (kiHitSeed a r))) = PMF.pure false := by
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun z h => ?_)
        |>.trans (PMF.bind_const _ _)
      have hq : (kiBlindBody f (fun t => pure (g t)) B q a (fun t => derivePK (g t))
          r u).IsQueryBounded 0 := by
        simpa using isQueryBounded_kiBlindBody f (fun _ => .pure _ 0) hB q a _ r u
      simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hq.length_runLog_le _ z h))]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun g _ =>
          (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun r _ =>
            (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun u _ =>
              (congrArg (PMF.bind _) (funext fun z : Bool × List _ =>
                congrArg PMF.pure (any_kiHitSeed_eq a r _ z.2))).trans (hz H a g r u)).trans
            (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  simp [hgame, Game.succProbability]

/-- **Unconditional Zero-Query `BF-ROM` Real-vs-Ideal Bound.** At `T = 0`, security holds with
no hitting or OWF assumption. -/
public theorem bfrom_kiRealIdeal_zero_le {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State (BitString mLen) kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (kiRealExp derivePK f hm q) B)
      (bfromGame O (kiIdealExp derivePK f q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) := by
  have h := bfrom_kiRealIdeal_le O derivePK f hm q hB
  rw [succProbability_kiSeedHit_eq_zero_of_zero_queries O derivePK f q hB] at h
  simpa using h

/-- **Unconditional Zero-Query `BF-ROM` Left-vs-Right IND-CPA Bound.** -/
public theorem bfrom_kiLR_zero_le {P : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (kiLRExp derivePK f hm false q) B)
      (bfromGame O (kiLRExp derivePK f hm true q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) := by
  have h := bfrom_kiLR_le O derivePK f hm q hB
  rw [succProbability_kiSeedHit_eq_zero_of_zero_queries O derivePK f q hB] at h
  simpa using h

/-- **BF-ROM Real-vs-Ideal Single-Period OWF Bound.** -/
public theorem bfrom_kiRealIdeal_le_owf [Nonempty Period] [DecidableEq C] {P T : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State (BitString mLen) kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (Game.advantage (bfromGame O (kiRealExp derivePK f hm q) B)
      (bfromGame O (kiIdealExp derivePK f q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card R : ℝ) +
        (Fintype.card Period : ℝ) *
          (Game.succProbability (bfromGame O (kiSinglePeriodOWFExp derivePK f q) B) : ℝ) := by
  have h1 := bfrom_kiRealIdeal_le O derivePK f hm q hB
  have h2 := succProbability_kiSeedHit_le_post O derivePK f q hB
  have h3 := NNReal.coe_le_coe.mpr (succProbability_kiPostHit_le_invert O derivePK f q B)
  have h4 := succProbability_kiPostInvert_eq_card_mul_owf O derivePK f q B
  linarith

/-- **BF-ROM Left-vs-Right Single-Period OWF Bound.** -/
public theorem bfrom_kiLR_le_owf [Nonempty Period] [DecidableEq C] {P T : ℕ}
    (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (Game.advantage (bfromGame O (kiLRExp derivePK f hm false q) B)
      (bfromGame O (kiLRExp derivePK f hm true q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        2 * ((((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ)) +
        2 * ((((q + 1) * T : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        2 * (Fintype.card Period : ℝ) *
          (Game.succProbability (bfromGame O (kiSinglePeriodOWFExp derivePK f q) B) : ℝ) := by
  have h1 := bfrom_kiLR_le O derivePK f hm q hB
  have h2 := succProbability_kiSeedHit_le_post O derivePK f q hB
  have h3 := NNReal.coe_le_coe.mpr (succProbability_kiPostHit_le_invert O derivePK f q B)
  have h4 := succProbability_kiPostInvert_eq_card_mul_owf O derivePK f q B
  linarith

end Relations

end Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE
