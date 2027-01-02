/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Timed Commitments: Concrete `BF-ROM` Hiding Before `t` Squarings

This module proves the concrete `BF-ROM` hiding bound for the salted timed commitment of
`CslibFrontier.Crypto.Models.AIROM.SaltedTimedCommit.Defs`: against every `P`-bit-fixing oracle
and arbitrary online adversary, the real commitment to `m` is indistinguishable from a uniformly
masked commitment up to `P / (|Salt| * |G|)` plus the probability that the adversary queries the
mask point `(a, mask, x, eval x t)`.

The mask point can only be queried after computing `eval x t`, which takes `t` sequential
squarings; the random-oracle model does not capture sequentiality, so the mask-point hitting
probability is kept explicit (`saltedTcHideHitExperiment`) and bounded only under an assumed
premise (rule-2 `_of_hit_le` steps), except for zero-query adversaries (`T = 0`), where it vanishes
unconditionally.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedTcHide_le`: IND$-CPA-style `BF-ROM` hiding with explicit
  mask-point hitting term.
* `Cslib.Crypto.AIROM.bfrom_saltedTcHide_le_of_hit_le`: intermediate step under a hitting premise.
* `Cslib.Crypto.AIROM.bfrom_saltedTcHide_zero_le`: unconditional bound for zero-query adversaries.
* `Cslib.Crypto.AIROM.bfrom_saltedTcHideCpa_le_of_hit_le`: IND-CPA (two-message) form.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.PietrzakVDF (eval)
open scoped NNReal ENNReal Probability

section Helpers

variable {D R : Type}

/-- Bridge from the logged hitting check to `ProbOracleComp.predHitProb`. -/
private theorem prob_run_logAny_eq_predHitProb (H : D → R) (pred : D → Bool)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    Pr[((simulateState logHandler p).run []).run (fun q => pure (H q)) >>= fun z =>
        pure (z.2.any fun e => pred e.1)] = predHitProb H pred p := by
  have hlog := runWith_latchHandler_eq_eval_runLog (fun q => pure (H q)) (fun q _ => pred q) p
  simp only [ProbComp.eval_pure] at hlog
  rw [predHitProb, hlog, run_simulateState_log, PMF.toOuterMeasure_map_apply, ProbComp.eval_bind]
  simp only [ProbComp.eval_pure]
  have hmap : ((ProbComp.eval (p.runLog fun q => pure (H q))).bind fun z =>
      PMF.pure (z.2.any fun e => pred e.1)) =
      (ProbComp.eval (p.runLog fun q => pure (H q))).map
        (fun z : Bool × List (D × R) => z.2.any fun e => pred e.1) := rfl
  rw [hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

private theorem avg_mem_Icc [Fintype R] [Nonempty R] (f : R → ℝ)
    (hf : ∀ c, 0 ≤ f c ∧ f c ≤ 1) :
    0 ≤ (Fintype.card R : ℝ)⁻¹ * ∑ c, f c ∧ (Fintype.card R : ℝ)⁻¹ * ∑ c, f c ≤ 1 := by
  have h : (Fintype.card R : ℝ)⁻¹ * ∑ c, f c =
      ∑ c, ((PMF.uniformOfFintype R) c).toReal * f c := by
    rw [Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  rw [h]
  exact ⟨Finset.sum_nonneg fun c _ => mul_nonneg ENNReal.toReal_nonneg (hf c).left,
    Probability.PMF.sum_mul_le _ f 1 fun c => (hf c).right⟩

private theorem predHitProb_nonneg (H : D → R) (pred : D → Bool)
    (p : ProbOracleComp (fun _ : D => R) Bool) : 0 ≤ predHitProb H pred p :=
  ENNReal.toReal_nonneg

private theorem prob_mem_Icc (p : ProbComp Bool) : 0 ≤ Pr[p] ∧ Pr[p] ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩

private theorem predHitProb_eq_zero_of_isQueryBounded_zero (H : D → R) (pred : D → Bool)
    {p : ProbOracleComp (fun _ : D => R) Bool} (hp : p.IsQueryBounded 0) :
    predHitProb H pred p = 0 := by
  have h := sum_predHitProb_le (K := Unit) H (fun q => if pred q then some () else none) hp
  have heq : (fun q => decide ((if pred q then some () else none) = some ())) = pred := by
    funext q
    cases pred q
    · rfl
    · rfl
  simp only [heq, Nat.cast_zero, Finset.univ_unique, Finset.sum_singleton] at h
  exact le_antisymm h (predHitProb_nonneg _ _ _)

variable [Fintype D] [DecidableEq D] [Fintype R]

private theorem sum_toPMF_mul_update_eq [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) {pt : D}
    (hpt : pt ∉ O.fixed) (g : (D → R) → ℝ) :
    ∑ H, (O.toPMF H).toReal * g H =
      ∑ H, (O.toPMF H).toReal *
        ((Fintype.card R : ℝ)⁻¹ * ∑ r : R, g (Function.update H pt r)) := by
  conv_lhs => rw [← O.toPMF_bind_update_uniform hpt]
  rw [Probability.PMF.sum_bind_mul]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Probability.PMF.sum_map_mul, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
    div_eq_inv_mul]

private theorem abs_sum_toPMF_sub_le_one [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P)
    (u v : (D → R) → ℝ) (hu : ∀ H, 0 ≤ u H ∧ u H ≤ 1) (hv : ∀ H, 0 ≤ v H ∧ v H ≤ 1) :
    |∑ H, (O.toPMF H).toReal * (u H - v H)| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_congr rfl fun H _ => by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]).trans_le ?_
  refine Probability.PMF.sum_mul_le O.toPMF _ 1 fun H => abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [(hu H).right, (hv H).left]
  · linarith [(hu H).left, (hv H).right]

/-- Per-point resampling bound: replacing the mask `H pt` by a uniform mask changes the acceptance
probability by at most the probability of querying `pt`, unless `pt` is a fixed point. -/
private theorem abs_point_sub_le [AddCommGroup R] {P : ℕ} (O : BitFixingOracle D R P) (pt : D)
    (m : R) (F : R → ProbOracleComp (fun _ : D => R) Bool) :
    |∑ H, (O.toPMF H).toReal * (Pr[(F (m + H pt)).run fun q => pure (H q)] -
        (Fintype.card R : ℝ)⁻¹ * ∑ c : R, Pr[(F c).run fun q => pure (H q)])| ≤
      (if pt ∈ O.fixed then 1 else 0) + ∑ H, (O.toPMF H).toReal *
        ((Fintype.card R : ℝ)⁻¹ * ∑ c : R, predHitProb H (fun q => decide (q = pt)) (F c)) := by
  have hhit_nn : 0 ≤ ∑ H, (O.toPMF H).toReal *
      ((Fintype.card R : ℝ)⁻¹ * ∑ c : R, predHitProb H (fun q => decide (q = pt)) (F c)) :=
    Finset.sum_nonneg fun H _ => mul_nonneg ENNReal.toReal_nonneg
      (avg_mem_Icc _ fun c => ⟨predHitProb_nonneg _ _ _, by
        rw [predHitProb]
        exact Probability.PMF.toOuterMeasure_toReal_le_one _ _⟩).left
  split_ifs with hpt
  · have h1 := abs_sum_toPMF_sub_le_one O
      (fun H => Pr[(F (m + H pt)).run fun q => pure (H q)])
      (fun H => (Fintype.card R : ℝ)⁻¹ * ∑ c : R, Pr[(F c).run fun q => pure (H q)])
      (fun H => prob_mem_Icc _) (fun H => avg_mem_Icc _ fun c => prob_mem_Icc _)
    linarith
  rw [zero_add]
  have hre (g : R → ℝ) : (Fintype.card R : ℝ)⁻¹ * ∑ c : R, g c =
      (Fintype.card R : ℝ)⁻¹ * ∑ r : R, g (m + r) :=
    congrArg _ (Fintype.sum_equiv (Equiv.addLeft m) _ _ fun _ => rfl).symm
  have hsplit : ∑ H, (O.toPMF H).toReal * (Pr[(F (m + H pt)).run fun q => pure (H q)] -
      (Fintype.card R : ℝ)⁻¹ * ∑ c : R, Pr[(F c).run fun q => pure (H q)]) =
      ∑ H, (O.toPMF H).toReal * ((Fintype.card R : ℝ)⁻¹ * ∑ r : R,
        (Pr[(F (m + r)).run fun q => pure (Function.update H pt r q)] -
          Pr[(F (m + r)).run fun q => pure (H q)])) := by
    rw [Finset.sum_congr rfl fun H _ => mul_sub _ _ _, Finset.sum_sub_distrib,
      sum_toPMF_mul_update_eq O hpt]
    simp only [Function.update_self]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [hre fun c => Pr[(F c).run fun q => pure (H q)], ← mul_sub, ← mul_sub,
      Finset.sum_sub_distrib]
  rw [hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [hre fun c => predHitProb H (fun q => decide (q = pt)) (F c), abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun r _ => ?_)) (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact abs_run_agree_sub_le (Function.update H pt r) H (fun q => decide (q = pt))
    (fun q hq => Function.update_of_ne (of_decide_eq_false hq) _ _) (F (m + r))

/-- Two-message per-point resampling bound: replacing `m0 + H pt` by `m1 + H pt` changes the
acceptance probability by at most twice the probability of querying `pt`, unless `pt` is fixed. -/
private theorem abs_point_two_sub_le [AddCommGroup R] {P : ℕ} (O : BitFixingOracle D R P) (pt : D)
    (m₀ m₁ : R) (F : R → ProbOracleComp (fun _ : D => R) Bool) :
    |∑ H, (O.toPMF H).toReal * (Pr[(F (m₀ + H pt)).run fun q => pure (H q)] -
        Pr[(F (m₁ + H pt)).run fun q => pure (H q)])| ≤
      (if pt ∈ O.fixed then 1 else 0) + 2 * ∑ H, (O.toPMF H).toReal *
        ((Fintype.card R : ℝ)⁻¹ * ∑ c : R, predHitProb H (fun q => decide (q = pt)) (F c)) := by
  have hhit_nn : 0 ≤ ∑ H, (O.toPMF H).toReal *
      ((Fintype.card R : ℝ)⁻¹ * ∑ c : R, predHitProb H (fun q => decide (q = pt)) (F c)) :=
    Finset.sum_nonneg fun H _ => mul_nonneg ENNReal.toReal_nonneg
      (avg_mem_Icc _ fun c => ⟨predHitProb_nonneg _ _ _, by
        rw [predHitProb]
        exact Probability.PMF.toOuterMeasure_toReal_le_one _ _⟩).left
  split_ifs with hpt
  · have h1 := abs_sum_toPMF_sub_le_one O
      (fun H => Pr[(F (m₀ + H pt)).run fun q => pure (H q)])
      (fun H => Pr[(F (m₁ + H pt)).run fun q => pure (H q)])
      (fun _ => prob_mem_Icc _) (fun _ => prob_mem_Icc _)
    linarith
  have h0 := abs_point_sub_le O pt m₀ F
  have h1 := abs_point_sub_le O pt m₁ F
  rw [ite_eq_right hpt, zero_add] at h0 h1
  have hdiff : ∑ H, (O.toPMF H).toReal * (Pr[(F (m₀ + H pt)).run fun q => pure (H q)] -
        Pr[(F (m₁ + H pt)).run fun q => pure (H q)]) =
      (∑ H, (O.toPMF H).toReal * (Pr[(F (m₀ + H pt)).run fun q => pure (H q)] -
          (Fintype.card R : ℝ)⁻¹ * ∑ c : R, Pr[(F c).run fun q => pure (H q)])) -
      (∑ H, (O.toPMF H).toReal * (Pr[(F (m₁ + H pt)).run fun q => pure (H q)] -
          (Fintype.card R : ℝ)⁻¹ * ∑ c : R, Pr[(F c).run fun q => pure (H q)])) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H _ => by ring
  rw [zero_add, hdiff]
  exact (abs_sub _ _).trans (by linarith)

end Helpers

/-! ### Salt-and-Base Averages -/

section Average

variable {Salt G : Type} [Fintype Salt] [Fintype G]

/-- Uniform average over salts `a : Salt` and puzzle bases `x : G`. -/
private noncomputable def avgSG (f : Salt → G → ℝ) : ℝ :=
  (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, f a x)

private theorem avgSG_sum_sub {ι : Type} [Fintype ι] (w : ι → ℝ) (f g : Salt → G → ι → ℝ) :
    avgSG (fun a x => ∑ i, w i * f a x i) - avgSG (fun a x => ∑ i, w i * g a x i) =
      avgSG (fun a x => ∑ i, w i * (f a x i - g a x i)) := by
  simp only [avgSG, mul_sub, Finset.sum_sub_distrib]

private theorem avgSG_add (f g : Salt → G → ℝ) :
    avgSG (fun a x => f a x + g a x) = avgSG f + avgSG g := by
  simp only [avgSG, mul_add, Finset.sum_add_distrib]

private theorem abs_avgSG_le_of_le (f g : Salt → G → ℝ) (hfg : ∀ a x, |f a x| ≤ g a x) :
    |avgSG f| ≤ avgSG g := by
  rw [avgSG, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => ?_)) (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ => hfg a x)) (inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem sum_mul_avgSG {ι : Type} [Fintype ι] (w : ι → ℝ) (f : Salt → G → ι → ℝ) :
    ∑ i, w i * avgSG (fun a x => f a x i) = avgSG (fun a x => ∑ i, w i * f a x i) := by
  simp only [avgSG, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

private theorem avgSG_indicator_le [Nonempty Salt] [Nonempty G] {D : Type} (e : Salt → G → D)
    (he : ∀ a x a' x', e a x = e a' x' → a = a' ∧ x = x') (s : Finset D) [DecidablePred (· ∈ s)] :
    avgSG (fun a x => if e a x ∈ s then (1 : ℝ) else 0) ≤
      (s.card : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) := by
  classical
  have hcount : ∑ a : Salt, ∑ x : G, (if e a x ∈ s then (1 : ℝ) else 0) ≤ s.card := by
    rw [← Fintype.sum_prod_type' (fun a x => if e a x ∈ s then (1 : ℝ) else 0),
      Finset.sum_boole]
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun p => e p.1 p.2) ?_ ?_)
    · intro p hp
      exact (Finset.mem_filter.mp hp).right
    · intro p _ q _ hpq
      obtain ⟨h1, h2⟩ := he _ _ _ _ hpq
      exact Prod.ext h1 h2
  have hS : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have havg : avgSG (fun a x => if e a x ∈ s then (1 : ℝ) else 0) =
      (∑ a : Salt, ∑ x : G, (if e a x ∈ s then (1 : ℝ) else 0)) /
        ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) := by
    rw [avgSG, ← Finset.mul_sum, ← mul_assoc, ← mul_inv, div_eq_inv_mul]
  rw [havg]
  exact div_le_div_of_nonneg_right hcount (mul_pos hS hG).le

end Average

/-! ### Concrete `BF-ROM` Hiding -/

section BoundsHelpers

variable {Salt G R : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [CommGroup G]
  [Fintype G] [DecidableEq G] [Fintype R] [Nonempty R]

omit [DecidableEq Salt] [DecidableEq G] in
private theorem prob_run_saltedTcHideIdeal (B : SaltedTCHideOnline Salt G R)
    (H : SaltedTCDomain Salt G → R) :
    Pr[(saltedTcHideIdealExperiment B).run fun q => pure (H q)] =
      avgSG fun a x => (Fintype.card R : ℝ)⁻¹ * ∑ c : R,
        Pr[(B (a, ⟨x, c⟩)).run fun q => pure (H q)] := by
  simp only [saltedTcHideIdealExperiment, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  rfl

private theorem prob_run_saltedTcHideHit (t : ℕ) (B : SaltedTCHideOnline Salt G R)
    (H : SaltedTCDomain Salt G → R) :
    Pr[(saltedTcHideHitExperiment t B).run fun q => pure (H q)] =
      avgSG fun a x => (Fintype.card R : ℝ)⁻¹ * ∑ c : R,
        predHitProb H (fun q => decide (q = (a, .mask, x, eval x t))) (B (a, ⟨x, c⟩)) := by
  simp only [saltedTcHideHitExperiment, run_bind, run_sample, run_pure, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun x _ =>
    congrArg _ (Finset.sum_congr rfl fun c _ => ?_)))
  exact prob_run_logAny_eq_predHitProb H (fun q => decide (q = (a, .mask, x, eval x t))) _

omit [Nonempty Salt] [CommGroup G] in
private theorem prob_bfromGame_eq {P : ℕ} (O : BitFixingOracle (SaltedTCDomain Salt G) R P)
    (exp : ProbOracleComp (fun _ : SaltedTCDomain Salt G => R) Bool) :
    (Game.succProbability (evalAgainstOracle O.toPMF exp) : ℝ) =
      ∑ H, (O.toPMF H).toReal * Pr[exp.run fun q => pure (H q)] := by
  rw [Game.coe_succProbability, evalAgainstOracle, Probability.PMF.bind_apply_toReal]

/-- The mask-point hitting experiment never succeeds when, against every fixed oracle, no online
call ever queries its mask point. -/
private theorem bfrom_saltedTcHideHit_eq_zero_of_forall {P : ℕ} (t : ℕ)
    (O : BitFixingOracle (SaltedTCDomain Salt G) R P) {B : SaltedTCHideOnline Salt G R}
    (hB : ∀ (H : SaltedTCDomain Salt G → R) (a : Salt) (x : G) (c : R),
      predHitProb H (fun q => decide (q = (a, .mask, x, eval x t))) (B (a, ⟨x, c⟩)) = 0) :
    Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) B) = 0 := by
  have h : (Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) B) : ℝ) = 0 := by
    rw [bfromGame, prob_bfromGame_eq]
    simp only [prob_run_saltedTcHideHit, hB, Finset.sum_const_zero, mul_zero, avgSG]
  exact_mod_cast h

/-- Zero-query adversaries never hit the mask point. -/
public theorem bfrom_saltedTcHideHit_eq_zero {P : ℕ} (t : ℕ)
    (O : BitFixingOracle (SaltedTCDomain Salt G) R P) {B : SaltedTCHideOnline Salt G R}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) B) = 0 :=
  bfrom_saltedTcHideHit_eq_zero_of_forall t O fun _ _ _ _ =>
    predHitProb_eq_zero_of_isQueryBounded_zero _ _ (hB _)

end BoundsHelpers

section Bounds

variable {Salt G R : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [CommGroup G]
  [Fintype G] [DecidableEq G] [AddCommGroup R] [Fintype R]

omit [DecidableEq Salt] [DecidableEq G] [Fintype R] in
private theorem prob_run_saltedTcHideReal (t : ℕ) (m : R)
    (B : SaltedTCHideOnline Salt G R) (H : SaltedTCDomain Salt G → R) :
    Pr[(saltedTcHideRealExperiment t m B).run fun q => pure (H q)] =
      avgSG fun a x => Pr[(B (a, ⟨x, m + H (a, .mask, x, eval x t)⟩)).run fun q => pure (H q)] := by
  simp only [saltedTcHideRealExperiment, run_bind, run_sample, run_query, pure_bind,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  rfl

/-- **Concrete `BF-ROM` hiding (IND$-CPA form).** Against every `P`-bit-fixing oracle and arbitrary
online adversary `B`, the real commitment to `m` and a uniformly masked commitment are
distinguishable with advantage at most `P / (|Salt| * |G|)` plus the probability of querying the
mask point `(a, mask, x, eval x t)` in the ideal experiment. Valid for all `P` and `t`. -/
public theorem bfrom_saltedTcHide_le {P : ℕ} (t : ℕ) (m : R)
    (O : BitFixingOracle (SaltedTCDomain Salt G) R P) (B : SaltedTCHideOnline Salt G R) :
    (Game.advantage (bfromGame O (saltedTcHideRealExperiment t m) B)
      (bfromGame O saltedTcHideIdealExperiment B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) +
        Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) B) := by
  rw [Game.coe_advantage, bfromGame, bfromGame, bfromGame, prob_bfromGame_eq, prob_bfromGame_eq,
    prob_bfromGame_eq]
  simp only [prob_run_saltedTcHideReal, prob_run_saltedTcHideIdeal, prob_run_saltedTcHideHit,
    sum_mul_avgSG]
  rw [avgSG_sum_sub]
  refine (abs_avgSG_le_of_le _ _ fun a x =>
    abs_point_sub_le O (a, .mask, x, eval x t) m fun c => B (a, ⟨x, c⟩)).trans ?_
  rw [avgSG_add]
  refine add_le_add ((avgSG_indicator_le (fun a x => (a, SaltedTCTag.mask, x, eval x t))
    (fun a x a' x' h => ?_) O.fixed).trans ?_) le_rfl
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, -, h3, -⟩ := h
    exact ⟨h1, h3⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast O.card_le) (by positivity)

/-- Intermediate reduction step (not a standalone security theorem): `BF-ROM` hiding for an
arbitrary online adversary from an assumed bound `hHit` on its mask-point hitting probability. -/
public theorem bfrom_saltedTcHide_le_of_hit_le {P : ℕ} (t : ℕ) (m : R)
    (O : BitFixingOracle (SaltedTCDomain Salt G) R P) (B : SaltedTCHideOnline Salt G R) {ε : ℝ}
    (hHit : (Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) B) : ℝ) ≤ ε) :
    (Game.advantage (bfromGame O (saltedTcHideRealExperiment t m) B)
      (bfromGame O saltedTcHideIdealExperiment B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) + ε :=
  (bfrom_saltedTcHide_le t m O B).trans (add_le_add le_rfl hHit)

/-- **Unconditional zero-query `BF-ROM` hiding.** Adversaries making no oracle queries distinguish
the real commitment from a uniformly masked one with advantage at most `P / (|Salt| * |G|)`. -/
public theorem bfrom_saltedTcHide_zero_le {P : ℕ} (t : ℕ) (m : R)
    (O : BitFixingOracle (SaltedTCDomain Salt G) R P) {B : SaltedTCHideOnline Salt G R}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (saltedTcHideRealExperiment t m) B)
      (bfromGame O saltedTcHideIdealExperiment B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) := by
  simpa [bfrom_saltedTcHideHit_eq_zero t O hB] using bfrom_saltedTcHide_le t m O B

/-- Intermediate reduction step (not a standalone security theorem): two-message IND-CPA
`BF-ROM` hiding for an arbitrary online adversary from an assumed mask-point hitting bound
`hHit`. -/
public theorem bfrom_saltedTcHideCpa_le_of_hit_le {P : ℕ} (t : ℕ) (m₀ m₁ : R)
    (O : BitFixingOracle (SaltedTCDomain Salt G) R P) (B : SaltedTCHideOnline Salt G R) {ε : ℝ}
    (hHit : (Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) B) : ℝ) ≤ ε) :
    (Game.advantage (bfromGame O (saltedTcHideRealExperiment t m₀) B)
      (bfromGame O (saltedTcHideRealExperiment t m₁) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) + 2 * ε := by
  have hmain : (Game.advantage (bfromGame O (saltedTcHideRealExperiment t m₀) B)
      (bfromGame O (saltedTcHideRealExperiment t m₁) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card G : ℝ)) +
        2 * Game.succProbability (bfromGame O (saltedTcHideHitExperiment t) B) := by
    rw [Game.coe_advantage, bfromGame, bfromGame, bfromGame, prob_bfromGame_eq, prob_bfromGame_eq,
      prob_bfromGame_eq]
    simp only [prob_run_saltedTcHideReal, prob_run_saltedTcHideHit, sum_mul_avgSG]
    rw [avgSG_sum_sub]
    refine (abs_avgSG_le_of_le _ _ fun a x =>
      abs_point_two_sub_le O (a, .mask, x, eval x t) m₀ m₁ fun c => B (a, ⟨x, c⟩)).trans ?_
    rw [avgSG_add]
    have hmul : avgSG (fun a x => 2 * ∑ H, (O.toPMF H).toReal *
        ((Fintype.card R : ℝ)⁻¹ * ∑ c : R,
          predHitProb H (fun q => decide (q = (a, .mask, x, eval x t))) (B (a, ⟨x, c⟩)))) =
        2 * avgSG (fun a x => ∑ H, (O.toPMF H).toReal *
          ((Fintype.card R : ℝ)⁻¹ * ∑ c : R,
            predHitProb H (fun q => decide (q = (a, .mask, x, eval x t))) (B (a, ⟨x, c⟩)))) := by
      simp only [avgSG, ← Finset.mul_sum]
      ring
    rw [hmul]
    refine add_le_add ((avgSG_indicator_le (fun a x => (a, SaltedTCTag.mask, x, eval x t))
      (fun a x a' x' h => ?_) O.fixed).trans ?_) le_rfl
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, -, h3, -⟩ := h
      exact ⟨h1, h3⟩
    · exact div_le_div_of_nonneg_right (by exact_mod_cast O.card_le) (by positivity)
  linarith

end Bounds

end Cslib.Crypto.AIROM
