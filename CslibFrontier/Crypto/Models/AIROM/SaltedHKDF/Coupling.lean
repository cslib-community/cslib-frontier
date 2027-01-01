/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Predicate-Hit Coupling and Weighted Slice-Resampling Engine for `BF-ROM`

This module provides reusable `BF-ROM` proof infrastructure for domain-separated salted
constructions:

* `hitPred`, `abs_run_agree_sub_le`, `sum_hitPred_le`: single-predicate latching oracle coupling
  and disjoint-predicate query union bound.
* `bfrom_weighted_resample_le`: weighted average slice-resampling bound over a `BitFixingOracle`.
* `emptyOracle_toPMF_eq_uniform`: an empty `0`-bit-fixing oracle induces `uniformOracle`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Predicate-Hit Latching Coupling -/

/-- Stateful oracle answering with `H` and latching `true` whenever `pred` holds on a query. -/
@[expose] public def flagPredOracle {D R : Type} (H : D → R) (pred : D → Bool) :
    D → StateT Bool ProbComp R :=
  fun q s => pure (H q, s || pred q)

/-- Event program returning `true` iff any oracle query made by `p` satisfies `pred`. -/
@[expose] public def hitPred {D R : Type} (H : D → R) (pred : D → Bool)
    (p : ProbOracleComp (fun _ : D => R) Bool) : ProbComp Bool :=
  (ProbOracleComp.runState p (flagPredOracle H pred)).run false >>= fun vh => pure vh.2

private theorem hitPred_pure {D R : Type} (H : D → R) (pred : D → Bool) (b : Bool) :
    Pr[hitPred H pred (pure b)] = 0 := by
  simp [hitPred, runState_pure]

private theorem hitPred_true_eq_one {D R : Type} (H : D → R) (pred : D → Bool)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    Pr[(ProbOracleComp.runState p (flagPredOracle H pred)).run true >>= fun vh => pure vh.2] =
      1 := by
  induction p using OracleComp.induction with
  | pure b => simp [runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[(ProbOracleComp.runState (OracleComp.query (Sum.inl m) >>= cont)
        (flagPredOracle H pred)).run true >>= fun vh => pure vh.2] = 1
      have heq : (ProbOracleComp.runState (OracleComp.query (Sum.inl m) >>= cont)
          (flagPredOracle H pred)).run true >>= (fun vh => pure vh.2) =
        ProbComp.unifFin m >>= fun c =>
          (ProbOracleComp.runState (cont c) (flagPredOracle H pred)).run true >>=
            fun vh => pure vh.2 := by
        simp only [runState_bind]
        rfl
      rw [heq, ProbComp.probability_bind, ProbComp.eval_unifFin,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin]
      simp_rw [ih]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        div_self (by positivity)]
    | inr q =>
      change Pr[(ProbOracleComp.runState (ProbOracleComp.query q >>= cont)
        (flagPredOracle H pred)).run true >>= fun vh => pure vh.2] = 1
      rw [runState_bind, runState_query]
      have hstep : (flagPredOracle H pred q).run true = pure (H q, true) := by
        simp [flagPredOracle, StateT.run]
      change Pr[(flagPredOracle H pred q).run true >>= fun rs =>
        (ProbOracleComp.runState (cont rs.1) (flagPredOracle H pred)).run rs.2 >>=
          fun vh => pure vh.2] = 1
      rw [hstep, pure_bind]
      exact ih (H q)

private theorem prob_hitPred_inl {D R : Type} (H : D → R) (pred : D → Bool) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : D => R) Bool) :
    Pr[hitPred H pred (OracleComp.query (Sum.inl m) >>= cont)] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[hitPred H pred (cont c)] := by
  have heq : hitPred H pred (OracleComp.query (Sum.inl m) >>= cont) =
      ProbComp.unifFin m >>= fun c => hitPred H pred (cont c) := by
    simp only [hitPred, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]

private theorem prob_hitPred_inr {D R : Type} (H : D → R) (pred : D → Bool) (q : D)
    (cont : R → ProbOracleComp (fun _ : D => R) Bool) :
    Pr[hitPred H pred (OracleComp.query (Sum.inr q) >>= cont)] =
      if pred q then 1 else Pr[hitPred H pred (cont (H q))] := by
  have heq : hitPred H pred (OracleComp.query (Sum.inr q) >>= cont) =
      (flagPredOracle H pred q).run false >>= fun rs =>
        (ProbOracleComp.runState (cont rs.1) (flagPredOracle H pred)).run rs.2 >>=
          fun vh => pure vh.2 := by
    simp only [hitPred, show OracleComp.query (Sum.inr q) = ProbOracleComp.query q from rfl,
      runState_bind, runState_query]
    rfl
  rw [heq, show (flagPredOracle H pred q).run false = pure (H q, pred q) by
    simp [flagPredOracle, StateT.run], pure_bind]
  cases h : pred q
  · rfl
  · simpa [h] using hitPred_true_eq_one H pred (cont (H q))

/-- If `H1` and `H2` agree wherever `pred` is `false`, the distinguishing gap of `p` is bounded
by the probability that `p` queries a coordinate satisfying `pred` under `H2`. -/
public theorem abs_run_agree_sub_le {D R : Type} (H₁ H₂ : D → R) (pred : D → Bool)
    (hagree : ∀ q, pred q = false → H₁ q = H₂ q)
    (p : ProbOracleComp (fun _ : D => R) Bool) :
    |Pr[p.run fun x => pure (H₁ x)] - Pr[p.run fun x => pure (H₂ x)]| ≤
      Pr[hitPred H₂ pred p] := by
  induction p using OracleComp.induction with
  | pure b => simp [run_pure, hitPred_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change |Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont) fun x => pure (H₁ x)] -
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont) fun x => pure (H₂ x)]| ≤
        Pr[hitPred H₂ pred (OracleComp.query (Sum.inl m) >>= cont)]
      rw [prob_run_query_inl, prob_run_query_inl, prob_hitPred_inl, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c))
        (by positivity)
    | inr q =>
      change |Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont) fun x => pure (H₁ x)] -
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont) fun x => pure (H₂ x)]| ≤
        Pr[hitPred H₂ pred (OracleComp.query (Sum.inr q) >>= cont)]
      rw [prob_run_query_inr, prob_run_query_inr, prob_hitPred_inr]
      cases hq : pred q
      · rw [ite_eq_right Bool.false_ne_true, hagree q hq]
        exact ih (H₂ q)
      · rw [ite_eq_left rfl]
        have hadv : (Game.advantage
            (ProbComp.eval (ProbOracleComp.run (cont (H₁ q)) fun x => pure (H₁ x)))
            (ProbComp.eval (ProbOracleComp.run (cont (H₂ q)) fun x => pure (H₂ x))) : ℝ) ≤ 1 :=
          NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)
        rwa [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hadv

/-- Union bound on `sum_k Pr[hitPred H (pred k) p]` for pairwise disjoint predicates `pred k` and
a `T`-query program `p`. -/
public theorem sum_hitPred_le {D R K : Type} [Fintype K]
    (H : D → R) (pred : K → D → Bool)
    (hdisj : ∀ q, ∑ k : K, (if pred k q then (1 : ℝ) else 0) ≤ 1)
    {p : ProbOracleComp (fun _ : D => R) Bool} {T : ℕ} (hp : p.IsQueryBounded T) :
    ∑ k : K, Pr[hitPred H (pred k) p] ≤ (T : ℝ) := by
  induction hp with
  | pure b m =>
    simp_rw [hitPred_pure, Finset.sum_const_zero]
    positivity
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      simp_rw [prob_hitPred_inl H _ d cont]
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr q =>
      simp only [Sum.elim_inr]
      simp_rw [prob_hitPred_inr H _ q cont]
      have hsplit : ∑ k : K, (if pred k q then (1 : ℝ) else Pr[hitPred H (pred k) (cont (H q))]) ≤
          (∑ k : K, if pred k q then (1 : ℝ) else 0) +
            ∑ k : K, Pr[hitPred H (pred k) (cont (H q))] := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        cases pred k q
        · simp
        · simp
      have ihq := ih (H q)
      have hdq := hdisj q
      cast_linarith

/-! ### Weighted Slice-Resampling Engine -/

private theorem sum_toReal_extend_eq {D R X : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [Fintype X] [DecidableEq X]
    {P : ℕ} (O : BitFixingOracle D R P) {e : X → D} (he : Function.Injective e)
    (hfree : ∀ x : X, e x ∉ O.fixed) (g : (D → R) → ℝ) :
    ∑ H, (O.toPMF H).toReal * g H =
      ∑ H, (O.toPMF H).toReal *
        ∑ f : X → R, (uniformOracle X R f).toReal * g (Function.extend e f H) := by
  classical
  have hpmf : (O.toPMF.bind fun H => (uniformOracle X R).map fun f => Function.extend e f H) =
      O.toPMF := by
    simpa only [PMF.map, Function.comp_def, PMF.bind_pure] using
      O.toPMF_bind_bind_extend he hfree PMF.pure
  conv_lhs => rw [← hpmf]
  simp only [Probability.PMF.bind_apply_toReal, PMF.map_apply, tsum_fintype]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  trans ∑ y : D → R, ∑ f : X → R, if y = Function.extend e f H then
      (O.toPMF H).toReal * ((uniformOracle X R f).toReal * g y) else 0
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.toReal_sum fun f _ => by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hy : y = Function.extend e f H
    · simp [hy, mul_assoc]
    · simp [hy]
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_eq_single (Function.extend e f H)]
    · rw [ite_eq_left rfl]
    · intro y _ hy
      rw [ite_eq_right hy]
    · intro h
      exact absurd (Finset.mem_univ _) h

private theorem weighted_term_le {D R X : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [Fintype X] [DecidableEq X]
    {P : ℕ} (O : BitFixingOracle D R P) {e : X → D} (he : Function.Injective e)
    (realRun : (D → R) → ℝ) (blindRun hitRun : (D → R) → (X → R) → ℝ) (idealRun : (D → R) → ℝ)
    (hreal : ∀ H, 0 ≤ realRun H ∧ realRun H ≤ 1)
    (hideal : ∀ H, 0 ≤ idealRun H ∧ idealRun H ≤ 1)
    (hstep : ∀ H f, |realRun (Function.extend e f H) - blindRun H f| ≤ hitRun H f)
    (hideal_eq : ∀ H, idealRun H = ∑ f : X → R, (uniformOracle X R f).toReal * blindRun H f)
    (bad : Prop) [Decidable bad] (hfree : ¬ bad → ∀ x : X, e x ∉ O.fixed) :
    |∑ H, (O.toPMF H).toReal * (realRun H - idealRun H)| ≤
      (if bad then (1 : ℝ) else 0) +
        ∑ H, (O.toPMF H).toReal * ∑ f : X → R, (uniformOracle X R f).toReal * hitRun H f := by
  by_cases hbad : bad
  · rw [ite_eq_left hbad]
    have h1 : |∑ H, (O.toPMF H).toReal * (realRun H - idealRun H)| ≤ 1 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun H _ => by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg
          (abs_sub_le_iff.mpr ⟨by linarith [(hreal H).2, (hideal H).1],
            by linarith [(hreal H).1, (hideal H).2]⟩)).trans_eq
        (Probability.PMF.sum_toReal O.toPMF)
    have hnn : 0 ≤ ∑ H, (O.toPMF H).toReal *
        ∑ f : X → R, (uniformOracle X R f).toReal * hitRun H f :=
      Finset.sum_nonneg fun H _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun f _ => mul_nonneg ENNReal.toReal_nonneg
          ((abs_nonneg _).trans (hstep H f)))
    linarith
  · rw [ite_eq_right hbad, zero_add]
    have hrew : ∑ H, (O.toPMF H).toReal * (realRun H - idealRun H) =
        ∑ H, (O.toPMF H).toReal *
          ∑ f : X → R, (uniformOracle X R f).toReal *
            (realRun (Function.extend e f H) - blindRun H f) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [sum_toReal_extend_eq O he (hfree hbad) realRun, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun H _ => ?_
      rw [hideal_eq H, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [hrew]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hstep H f) ENNReal.toReal_nonneg

/-- Average `BF-ROM` bound for resampling an injection-indexed slice weighted by `w : PMF K`. -/
public theorem bfrom_weighted_resample_le {Salt K X D R : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle D R P) (w : PMF K) {wmax : ℝ}
    (hwmax : ∀ k : K, (w k).toReal ≤ wmax)
    (e : Salt → K → X → D) (he : ∀ a k, Function.Injective (e a k))
    (bad : Salt → Finset K)
    (hfree : ∀ a k, k ∉ bad a → ∀ x : X, e a k x ∉ O.fixed)
    (hbad_sum : ∑ a : Salt, (bad a).card ≤ P)
    (realRun : Salt → K → (D → R) → ℝ) (blindRun : Salt → (D → R) → (X → R) → ℝ)
    (hitRun : Salt → K → (D → R) → (X → R) → ℝ) (idealRun : Salt → (D → R) → ℝ)
    (hreal : ∀ a k H, 0 ≤ realRun a k H ∧ realRun a k H ≤ 1)
    (hideal : ∀ a H, 0 ≤ idealRun a H ∧ idealRun a H ≤ 1) {budget : ℝ}
    (hstep : ∀ a k H f, |realRun a k (Function.extend (e a k) f H) - blindRun a H f| ≤
      hitRun a k H f)
    (hideal_eq : ∀ a H, idealRun a H = ∑ f : X → R, (uniformOracle X R f).toReal * blindRun a H f)
    (hhit : ∀ a H f, ∑ k : K, hitRun a k H f ≤ budget) :
    |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ k : K, (w k).toReal *
        ∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H)| ≤
      (P : ℝ) * wmax / (Fintype.card Salt : ℝ) + budget * wmax := by
  classical
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hwmax_nn : 0 ≤ wmax := ENNReal.toReal_nonneg.trans (hwmax (Classical.choice ‹Nonempty K›))
  have havg (a : Salt) :
      |∑ k : K, (w k).toReal * ∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H)| ≤
        ((bad a).card : ℝ) * wmax + budget * wmax := by
    have hhit_sum : ∑ k : K, ∑ H, (O.toPMF H).toReal *
        ∑ f : X → R, (uniformOracle X R f).toReal * hitRun a k H f ≤ budget := by
      rw [Finset.sum_comm]
      have hH (H : D → R) :
          ∑ k : K, (O.toPMF H).toReal *
              ∑ f : X → R, (uniformOracle X R f).toReal * hitRun a k H f ≤
            (O.toPMF H).toReal * budget := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        refine (Finset.sum_le_sum fun f _ => ?_).trans_eq
          (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle X R), one_mul])
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hhit a H f) ENNReal.toReal_nonneg
      exact (Finset.sum_le_sum fun H _ => hH H).trans_eq
        (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul])
    calc |∑ k : K, (w k).toReal * ∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H)|
        ≤ ∑ k : K, (w k).toReal * |∑ H, (O.toPMF H).toReal * (realRun a k H - idealRun a H)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ k : K, wmax * ((if k ∈ bad a then (1 : ℝ) else 0) +
            ∑ H, (O.toPMF H).toReal *
              ∑ f : X → R, (uniformOracle X R f).toReal * hitRun a k H f) :=
          Finset.sum_le_sum fun k _ => mul_le_mul (hwmax k)
            (weighted_term_le O (he a k) (realRun a k) (blindRun a) (hitRun a k) (idealRun a)
              (hreal a k) (hideal a) (hstep a k) (hideal_eq a) (k ∈ bad a) (hfree a k))
            (abs_nonneg _) hwmax_nn
      _ = wmax * (((bad a).card : ℝ) + ∑ k : K, ∑ H, (O.toPMF H).toReal *
            ∑ f : X → R, (uniformOracle X R f).toReal * hitRun a k H f) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((bad a).card : ℝ) * wmax + budget * wmax := by nlinarith
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => havg a)) (by positivity)).trans ?_
  have hbad_r : ∑ a : Salt, ((bad a).card : ℝ) ≤ (P : ℝ) := by exact_mod_cast hbad_sum
  calc (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (((bad a).card : ℝ) * wmax + budget * wmax)
      = (∑ a : Salt, ((bad a).card : ℝ)) * wmax / (Fintype.card Salt : ℝ) + budget * wmax := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_add, inv_mul_eq_div]
        field_simp [hSalt.ne']
    _ ≤ (P : ℝ) * wmax / (Fintype.card Salt : ℝ) + budget * wmax := by gcongr

/-- A `0`-bit-fixing oracle induces the uniform random oracle distribution. -/
public theorem emptyOracle_toPMF_eq_uniform {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (vals : D → R) :
    (⟨∅, le_rfl, vals⟩ : BitFixingOracle D R 0).toPMF = uniformOracle D R := by
  classical
  let O0 : BitFixingOracle D R 0 := ⟨∅, le_rfl, vals⟩
  ext H
  have h1 := O0.toPMF_cylinder_toReal (J := Finset.univ) (by simp [O0]) H
  have hset : {G : D → R | ∀ x ∈ (Finset.univ : Finset D), G x = H x} = {H} := by
    ext G
    simp [funext_iff]
  rw [hset] at h1
  change (O0.toPMF.toOuterMeasure {H}).toReal = _ at h1
  rw [PMF.toOuterMeasure_apply_singleton, Finset.card_univ] at h1
  have h2 : (uniformOracle D R H).toReal = 1 / (Fintype.card R : ℝ) ^ Fintype.card D := by
    simp [uniformOracle]
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    (h1.trans h2.symm)

end Cslib.Crypto.AIROM
