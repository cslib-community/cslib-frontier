/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.OnlineLearning.Blackwell
public import CslibFrontier.MachineLearning.OnlineLearning.EntropicFTRL
public import CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Simplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Offline Mirror Descent and Entropic Exponentiated Gradient

Provides an original supporting formalization of deterministic offline `O(1 / √T)` **Mirror
Descent** and entropic exponentiated gradient on the simplex, built directly as clients of the
Bregman divergence and online mirror descent machinery in
`CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent`, and motivated by
[NemirovskiYudin1983] and [BeckTeboulle2003] as background literature context rather than claiming
edition-verified theorem or constant matching:

* **Ergodic iterate averaging (`Blackwell.vecAvg`, `weightedAvgIterate`)**: uniform running
  averages (reusing `Cslib.MachineLearning.OnlineLearning.Blackwell.vecAvg`) and step-weighted
  convex combinations of iterates, with feasibility preservation (`vecAvg_mem`,
  `weightedAvgIterate_mem`) and deterministic Jensen inequalities directly from the first-order
  subgradient inequality (`sub_le_avg_of_forall_add_inner_le`,
  `sub_le_weightedAvg_of_forall_add_inner_le`).
* **Offline Mirror Descent convergence**:
  - constant step size (`mirrorDescent_avg_sub_le_const`, reusing `omd_regret_le_const`);
  - horizon-tuned `O(G √(2 B / (μ T)))` rate (`mirrorDescent_avg_sub_le_tuned`, reusing
    `omd_regret_le_tuned`);
  - horizon-independent anytime `O(2 G √(D / (μ T)))` rate (`mirrorDescent_avg_sub_le_anytime`,
    reusing `omd_regret_le_sqrt`);
  - arbitrary positive step-size weighted average bound requiring no diameter bound
    (`mirrorDescent_weightedAvg_sub_le`, reusing `omd_step_le`);
  - minimum-iterate `O(G √(2 B / (μ T)))` guarantee (`exists_mirrorDescent_sub_le_tuned`).
* **Entropic Mirror Descent (Exponentiated Gradient) on the probability simplex**: embeds
  `OCO.simplex ι` into `EuclideanSpace ℝ ι` (`euclidSimplex`), identifies the Bregman divergence of
  negative Shannon entropy with KL divergence (`bregmanDiv_euclidNegEntropy_eq_kl`), proves
  `1`-strong convexity in the `ℓ¹` norm directly from Pinsker's inequality
  (`Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div`), proves that the multiplicative
  exponentiated-gradient update satisfies `IsOMDStep` (`isOMDStep_entropicMDStep`), and deduces the
  dimension-logarithmic `O(G √(2 log n / T))` rate (`entropicMirrorDescent_avg_sub_le_tuned`).

## Main definitions

* `Cslib.Algorithms.Optimization.FirstOrder.weightedAvgIterate`: step-weighted ergodic average of
  an iterate sequence (uniform averages reuse
  `Cslib.MachineLearning.OnlineLearning.Blackwell.vecAvg`).
* `Cslib.Algorithms.Optimization.FirstOrder.euclidSimplex`,
  `Cslib.Algorithms.Optimization.FirstOrder.euclidNegEntropy`,
  `Cslib.Algorithms.Optimization.FirstOrder.gradEuclidNegEntropy`,
  `Cslib.Algorithms.Optimization.FirstOrder.entropicMDStep`,
  `Cslib.Algorithms.Optimization.FirstOrder.entropicMDIterate`,
  `Cslib.Algorithms.Optimization.FirstOrder.uniformEuclidSimplex`: entropic mirror descent on the
  finite probability simplex in `EuclideanSpace ℝ ι`.

## Main results

* `Cslib.Algorithms.Optimization.FirstOrder.vecAvg_mem`,
  `Cslib.Algorithms.Optimization.FirstOrder.weightedAvgIterate_mem`,
  `Cslib.Algorithms.Optimization.FirstOrder.sub_le_avg_of_forall_add_inner_le`,
  `Cslib.Algorithms.Optimization.FirstOrder.sub_le_weightedAvg_of_forall_add_inner_le`:
  feasibility and deterministic Jensen averaging inequalities.
* `Cslib.Algorithms.Optimization.FirstOrder.mirrorDescent_avg_sub_le_const`,
  `Cslib.Algorithms.Optimization.FirstOrder.mirrorDescent_avg_sub_le_tuned`,
  `Cslib.Algorithms.Optimization.FirstOrder.mirrorDescent_avg_sub_le_anytime`,
  `Cslib.Algorithms.Optimization.FirstOrder.mirrorDescent_weightedAvg_sub_le`,
  `Cslib.Algorithms.Optimization.FirstOrder.exists_mirrorDescent_sub_le_tuned`:
  offline `O(1 / √T)` mirror descent convergence bounds.
* `Cslib.Algorithms.Optimization.FirstOrder.bregmanDiv_euclidNegEntropy_eq_kl`,
  `Cslib.Algorithms.Optimization.FirstOrder.bregmanDiv_euclidNegEntropy_ge_half_l1_sq`,
  `Cslib.Algorithms.Optimization.FirstOrder.isOMDStep_entropicMDStep`,
  `Cslib.Algorithms.Optimization.FirstOrder.entropicMirrorDescent_avg_sub_le_tuned`:
  entropic mirror descent on the simplex with `O(G √(2 log n / T))` convergence.

## References

Cited as background literature context only (this module is an original supporting formalization
rather than an edition-verified transcription of specific paper or book statements):

* [A. S. Nemirovski, D. B. Yudin, *Problem Complexity and Method Efficiency in
  Optimization*][NemirovskiYudin1983]
* [A. Beck, M. Teboulle, *Mirror Descent and Nonlinear Projected Subgradient Methods for Convex
  Optimization*][BeckTeboulle2003]
-/

public section

open Finset Real Set
open scoped RealInnerProductSpace
open Cslib.MachineLearning.OnlineLearning.Blackwell (vecAvg)
open Cslib.MachineLearning.OnlineLearning.OCO
open Cslib.Probability.PMF

namespace Cslib.Algorithms.Optimization.FirstOrder

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Ergodic iterate averaging and deterministic Jensen bounds -/

/-- Step-weighted ergodic average `(∑ t < T, w t)⁻¹ • ∑ t < T, w t • x t` of the first `T`
iterates. -/
@[expose] noncomputable def weightedAvgIterate (w : ℕ → ℝ) (x : ℕ → E) (T : ℕ) : E :=
  (∑ t ∈ range T, w t)⁻¹ • ∑ t ∈ range T, w t • x t

/-- Base case `weightedAvgIterate w x 0 = 0`. -/
@[simp, scoped grind =]
theorem weightedAvgIterate_zero (w : ℕ → ℝ) (x : ℕ → E) : weightedAvgIterate w x 0 = 0 := by
  simp [weightedAvgIterate]

/-- The uniform average `vecAvg x T` of iterates in a convex set `K` stays in `K` for `0 < T`. -/
theorem vecAvg_mem {K : Set E} (hK : Convex ℝ K) {x : ℕ → E} {T : ℕ} (hT : 0 < T)
    (hx : ∀ t < T, x t ∈ K) : vecAvg x T ∈ K := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum1 : ∑ _t ∈ range T, (T : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hTr.ne']
  have hmem := hK.sum_mem (t := range T) (w := fun _ => (T : ℝ)⁻¹) (z := x)
    (fun _ _ => by positivity) hsum1 (fun t ht => hx t (mem_range.mp ht))
  simpa only [vecAvg, smul_sum] using hmem

/-- The step-weighted average of iterates in a convex set `K` stays in `K` when weights are
nonnegative with positive sum. -/
theorem weightedAvgIterate_mem {K : Set E} (hK : Convex ℝ K) {w : ℕ → ℝ} {x : ℕ → E} {T : ℕ}
    (hw : ∀ t < T, 0 ≤ w t) (hW : 0 < ∑ t ∈ range T, w t) (hx : ∀ t < T, x t ∈ K) :
    weightedAvgIterate w x T ∈ K := by
  set W := ∑ t ∈ range T, w t
  have hsum1 : ∑ t ∈ range T, W⁻¹ * w t = 1 := by
    rw [← mul_sum, inv_mul_cancel₀ hW.ne']
  have hmem := hK.sum_mem (t := range T) (w := fun t => W⁻¹ * w t) (z := x)
    (fun t ht => mul_nonneg (inv_nonneg.mpr hW.le) (hw t (mem_range.mp ht))) hsum1
    (fun t ht => hx t (mem_range.mp ht))
  simpa only [weightedAvgIterate, smul_sum, smul_smul] using hmem

/-- Convex Jensen upper bound for `vecAvg`: if `g` is convex on `K`, `x t ∈ K` for `t < T`,
and `0 < T`, then `g (vecAvg x T) ≤ (∑ t < T, g (x t)) / T`. -/
theorem convexOn_vecAvg_le_avg {K : Set E} {g : E → ℝ} (hg : ConvexOn ℝ K g)
    {x : ℕ → E} {T : ℕ} (hT : 0 < T) (hx : ∀ t < T, x t ∈ K) :
    g (vecAvg x T) ≤ (∑ t ∈ range T, g (x t)) / (T : ℝ) := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum1 : ∑ _t ∈ range T, (T : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hTr.ne']
  have hj := hg.map_sum_le (t := range T) (w := fun _ => (T : ℝ)⁻¹) (p := x)
    (fun _ _ => by positivity) hsum1 (fun t ht => hx t (mem_range.mp ht))
  have hlhs : ∑ t ∈ range T, (T : ℝ)⁻¹ • x t = vecAvg x T := by
    rw [← smul_sum, vecAvg]
  have hrhs : ∑ t ∈ range T, (T : ℝ)⁻¹ • g (x t) = (∑ t ∈ range T, g (x t)) / (T : ℝ) := by
    simp only [smul_eq_mul]
    rw [← mul_sum, inv_mul_eq_div]
  rwa [hlhs, hrhs] at hj

/-- Concave Jensen lower bound for `vecAvg`: if `g` is concave on `K`, `x t ∈ K` for `t < T`,
and `0 < T`, then `(∑ t < T, g (x t)) / T ≤ g (vecAvg x T)`. -/
theorem avg_le_concaveOn_vecAvg {K : Set E} {g : E → ℝ} (hg : ConcaveOn ℝ K g)
    {x : ℕ → E} {T : ℕ} (hT : 0 < T) (hx : ∀ t < T, x t ∈ K) :
    (∑ t ∈ range T, g (x t)) / (T : ℝ) ≤ g (vecAvg x T) := by
  have hneg := convexOn_vecAvg_le_avg hg.neg hT hx
  simp only [Pi.neg_apply, sum_neg_distrib, neg_div] at hneg
  linarith

/-- Deterministic Jensen inequality for `vecAvg` under the first-order subgradient inequality:
`f (vecAvg x T) - f u ≤ (1 / T) * ∑ t < T, (f (x t) - f u)`. -/
theorem sub_le_avg_of_forall_add_inner_le {K : Set E} (hK : Convex ℝ K) {f : E → ℝ} {grad : E → E}
    (hsub : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b)
    {x : ℕ → E} {T : ℕ} (hT : 0 < T) (hx : ∀ t < T, x t ∈ K) (u : E) :
    f (vecAvg x T) - f u ≤ (∑ t ∈ range T, (f (x t) - f u)) / (T : ℝ) := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hj := convexOn_vecAvg_le_avg (convexOn_of_forall_add_inner_le hK hsub) hT hx
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hTr.ne']
  exact sub_le_sub_right hj (f u)

/-- Deterministic Jensen inequality for `weightedAvgIterate` under the first-order subgradient
inequality:
`f (weightedAvgIterate w x T) - f u ≤ (∑ t < T, w t * (f (x t) - f u)) / ∑ t < T, w t`. -/
theorem sub_le_weightedAvg_of_forall_add_inner_le {K : Set E} (hK : Convex ℝ K)
    {f : E → ℝ} {grad : E → E}
    (hsub : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b)
    {w : ℕ → ℝ} {x : ℕ → E} {T : ℕ}
    (hw : ∀ t < T, 0 ≤ w t) (hW : 0 < ∑ t ∈ range T, w t) (hx : ∀ t < T, x t ∈ K) (u : E) :
    f (weightedAvgIterate w x T) - f u ≤
      (∑ t ∈ range T, w t * (f (x t) - f u)) / ∑ t ∈ range T, w t := by
  set W := ∑ t ∈ range T, w t
  have hconv : ConvexOn ℝ K f := convexOn_of_forall_add_inner_le hK hsub
  have hsum1 : ∑ t ∈ range T, W⁻¹ * w t = 1 := by
    rw [← mul_sum, inv_mul_cancel₀ hW.ne']
  have hj := hconv.map_sum_le (t := range T) (w := fun t => W⁻¹ * w t) (p := x)
    (fun t ht => mul_nonneg (inv_nonneg.mpr hW.le) (hw t (mem_range.mp ht))) hsum1
    (fun t ht => hx t (mem_range.mp ht))
  have hlhs : ∑ t ∈ range T, (W⁻¹ * w t) • x t = weightedAvgIterate w x T := by
    simp only [weightedAvgIterate, smul_sum, smul_smul, W]
  have hrhs : ∑ t ∈ range T, (W⁻¹ * w t) • f (x t) = (∑ t ∈ range T, w t * f (x t)) / W := by
    simp only [smul_eq_mul, mul_assoc]
    rw [← mul_sum, inv_mul_eq_div]
  rw [hlhs, hrhs] at hj
  have hsplit : (∑ t ∈ range T, w t * (f (x t) - f u)) / W =
      (∑ t ∈ range T, w t * f (x t)) / W - f u := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, sub_div, mul_div_cancel_left₀ _ hW.ne']
  rw [hsplit]
  exact sub_le_sub_right hj (f u)

/-! ### Offline Mirror Descent `O(1 / √T)` convergence (reusing `OnlineMirrorDescent`) -/

/-- When `bregmanDiv ψ gradψ u x ≤ 0` under `μ`-strong convexity (`0 < μ`) and dual pairing,
`primal (x - u) = 0` and hence `f x - f u ≤ 0`. -/
private theorem sub_nonpos_of_bregmanDiv_nonpos {K : Set E} {ψ : E → ℝ} {gradψ : E → E}
    {primal dual : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hpair : ∀ a b : E, ⟪a, b⟫ ≤ dual a * primal b)
    (hsc : ∀ a ∈ K, ∀ b ∈ K, μ / 2 * (primal (b - a)) ^ 2 ≤ bregmanDiv ψ gradψ a b)
    {f : E → ℝ} {grad : E → E}
    (hsub : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b)
    {x u : E} (hx : x ∈ K) (hu : u ∈ K) (hB : bregmanDiv ψ gradψ u x ≤ 0) :
    f x - f u ≤ 0 := by
  have hsq : (primal (x - u)) ^ 2 ≤ 0 := by nlinarith [hsc u hu x hx]
  have hp0 : primal (x - u) = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hconv := hsub x hx u hu
  rw [← neg_sub x u, inner_neg_right] at hconv
  have hle := hpair (grad x) (x - u)
  rw [hp0, mul_zero] at hle
  linarith

/-- **Offline Mirror Descent convergence with constant step size `η > 0`**: derived directly from
`omd_regret_le_const` and ergodic averaging,
`f (vecAvg x T) - f u ≤ B / (η * T) + η * G ^ 2 / (2 * μ)`. -/
theorem mirrorDescent_avg_sub_le_const {K : Set E} (hK : Convex ℝ K)
    {ψ : E → ℝ} {gradψ : E → E} {primal dual : E → ℝ} {μ η B G : ℝ}
    (hμ : 0 < μ) (hη : 0 < η)
    (hpair : ∀ a b : E, ⟪a, b⟫ ≤ dual a * primal b)
    (hsc : ∀ a ∈ K, ∀ b ∈ K, μ / 2 * (primal (b - a)) ^ 2 ≤ bregmanDiv ψ gradψ a b)
    (f : E → ℝ) (grad : E → E) (x : ℕ → E) {T : ℕ} (hT : 0 < T) (hx0 : x 0 ∈ K)
    (hstep : ∀ t < T, IsOMDStep K gradψ η (grad (x t)) (x t) (x (t + 1)))
    (hsub : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b)
    (hdual_nn : ∀ t < T, 0 ≤ dual (grad (x t)))
    (hgrad : ∀ t < T, dual (grad (x t)) ≤ G)
    {u : E} (hu : u ∈ K) (hB : bregmanDiv ψ gradψ u (x 0) ≤ B) :
    f (vecAvg x T) - f u ≤ B / (η * (T : ℝ)) + η * G ^ 2 / (2 * μ) := by
  have hG : 0 ≤ G := (hdual_nn 0 hT).trans (hgrad 0 hT)
  have hx_mem : ∀ t < T, x t ∈ K := fun t ht =>
    match t with
    | 0 => hx0
    | s + 1 => (hstep s (by omega)).1
  have hj := sub_le_avg_of_forall_add_inner_le hK hsub hT hx_mem u
  have hreg := omd_regret_le_const hμ hη hG hpair hsc (fun _ => f) (fun _ => grad) x T hx0
    hstep (fun _ _ => hsub) hdual_nn hgrad hu hB
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine hj.trans ((div_le_div_of_nonneg_right hreg hTr.le).trans_eq ?_)
  field_simp

/-- **Offline Mirror Descent `O(1 / √T)` convergence with horizon-tuned step size**: with
`η = √(2 * μ * B) / (G * √T)`,
`f (vecAvg x T) - f u ≤ G * √(2 * B / (μ * T))`.
Derived directly from `omd_regret_le_tuned` (handling `B = 0` via `omd_step_le`). -/
theorem mirrorDescent_avg_sub_le_tuned {K : Set E} (hK : Convex ℝ K)
    {ψ : E → ℝ} {gradψ : E → E} {primal dual : E → ℝ} {μ B G : ℝ}
    (hμ : 0 < μ) (hG : 0 < G)
    (hpair : ∀ a b : E, ⟪a, b⟫ ≤ dual a * primal b)
    (hsc : ∀ a ∈ K, ∀ b ∈ K, μ / 2 * (primal (b - a)) ^ 2 ≤ bregmanDiv ψ gradψ a b)
    (f : E → ℝ) (grad : E → E) (x : ℕ → E) {T : ℕ} (hT : 0 < T) (hx0 : x 0 ∈ K)
    (hstep : ∀ t < T,
      IsOMDStep K gradψ (Real.sqrt (2 * μ * B) / (G * Real.sqrt T))
        (grad (x t)) (x t) (x (t + 1)))
    (hsub : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b)
    (hdual_nn : ∀ t < T, 0 ≤ dual (grad (x t)))
    (hgrad : ∀ t < T, dual (grad (x t)) ≤ G)
    {u : E} (hu : u ∈ K) (hB : bregmanDiv ψ gradψ u (x 0) ≤ B) :
    f (vecAvg x T) - f u ≤ G * Real.sqrt (2 * B / (μ * (T : ℝ))) := by
  have hx_mem : ∀ t < T, x t ∈ K := fun t ht =>
    match t with
    | 0 => hx0
    | s + 1 => (hstep s (by omega)).1
  have hj := sub_le_avg_of_forall_add_inner_le hK hsub hT hx_mem u
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hB_nn : 0 ≤ B :=
    (by positivity : 0 ≤ μ / 2 * (primal (x 0 - u)) ^ 2).trans ((hsc u hu (x 0) hx0).trans hB)
  rcases hB_nn.eq_or_lt with rfl | hB_pos
  · have hBt : ∀ t < T, bregmanDiv ψ gradψ u (x t) ≤ 0 := by
      intro t ht
      induction t with
      | zero => exact hB
      | succ s ih =>
        have hst := hstep s (by omega)
        simp only [mul_zero, Real.sqrt_zero, zero_div] at hst
        have hle := omd_step_le hμ le_rfl hpair hsc (hx_mem s (by omega)) hu hst
        simp only [zero_mul, zero_pow two_ne_zero, zero_div, add_zero] at hle
        linarith [ih (by omega)]
    have hsum : ∑ t ∈ range T, (f (x t) - f u) ≤ 0 := sum_nonpos fun t ht =>
      sub_nonpos_of_bregmanDiv_nonpos hμ hpair hsc hsub
        (hx_mem t (mem_range.mp ht)) hu (hBt t (mem_range.mp ht))
    exact hj.trans ((div_nonpos_of_nonpos_of_nonneg hsum hTr.le).trans_eq (by simp))
  · have hreg := omd_regret_le_tuned hμ hB_pos hG hpair hsc (fun _ => f) (fun _ => grad) x T hT hx0
      hstep (fun _ _ => hsub) hdual_nn hgrad hu hB
    refine hj.trans ((div_le_div_of_nonneg_right hreg hTr.le).trans_eq ?_)
    rw [mul_div_assoc, show 2 * B * (T : ℝ) / μ = (T : ℝ) * (2 * B / μ) by ring,
      Real.sqrt_mul_div_self hTr, div_div]

/-- **Anytime (horizon-independent) offline Mirror Descent `O(1 / √T)` convergence**:
with step sizes `η t = √(μ * D) / (G * √(t + 1))` and Bregman divergence bound `D`,
`f (vecAvg x T) - f u ≤ 2 * G * √(D / (μ * T))`.
Derived directly from `omd_regret_le_sqrt`. -/
theorem mirrorDescent_avg_sub_le_anytime {K : Set E} (hK : Convex ℝ K)
    {ψ : E → ℝ} {gradψ : E → E} {primal dual : E → ℝ} {μ D G : ℝ}
    (hμ : 0 < μ) (hG : 0 < G)
    (hpair : ∀ a b : E, ⟪a, b⟫ ≤ dual a * primal b)
    (hsc : ∀ a ∈ K, ∀ b ∈ K, μ / 2 * (primal (b - a)) ^ 2 ≤ bregmanDiv ψ gradψ a b)
    (f : E → ℝ) (grad : E → E) (x : ℕ → E) {T : ℕ} (hT : 0 < T) (hx0 : x 0 ∈ K)
    (hstep : ∀ t < T,
      IsOMDStep K gradψ (Real.sqrt (μ * D) / (G * Real.sqrt ((t : ℝ) + 1)))
        (grad (x t)) (x t) (x (t + 1)))
    (hsub : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b)
    (hdual_nn : ∀ t < T, 0 ≤ dual (grad (x t)))
    (hgrad : ∀ t < T, dual (grad (x t)) ≤ G)
    {u : E} (hu : u ∈ K) (hD : ∀ t < T, bregmanDiv ψ gradψ u (x t) ≤ D) :
    f (vecAvg x T) - f u ≤ 2 * G * Real.sqrt (D / (μ * (T : ℝ))) := by
  have hx_mem : ∀ t < T, x t ∈ K := fun t ht =>
    match t with
    | 0 => hx0
    | s + 1 => (hstep s (by omega)).1
  have hj := sub_le_avg_of_forall_add_inner_le hK hsub hT hx_mem u
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hD_nn : 0 ≤ D :=
    (by positivity : 0 ≤ μ / 2 * (primal (x 0 - u)) ^ 2).trans
      ((hsc u hu (x 0) hx0).trans (hD 0 hT))
  rcases hD_nn.eq_or_lt with rfl | hD_pos
  · have hsum : ∑ t ∈ range T, (f (x t) - f u) ≤ 0 := sum_nonpos fun t ht =>
      sub_nonpos_of_bregmanDiv_nonpos hμ hpair hsc hsub
        (hx_mem t (mem_range.mp ht)) hu (hD t (mem_range.mp ht))
    exact hj.trans ((div_nonpos_of_nonpos_of_nonneg hsum hTr.le).trans_eq (by simp))
  · have hreg := omd_regret_le_sqrt hμ hD_pos hG hpair hsc (fun _ => f) (fun _ => grad) x T hx0
      hstep (fun _ _ => hsub) hdual_nn hgrad hu hD
    refine hj.trans ((div_le_div_of_nonneg_right hreg hTr.le).trans_eq ?_)
    rw [mul_div_assoc, show D * (T : ℝ) / μ = (T : ℝ) * (D / μ) by ring,
      Real.sqrt_mul_div_self hTr, div_div]

/-- **Step-weighted offline Mirror Descent bound for arbitrary positive step sizes**: requires only
an initial Bregman divergence bound `bregmanDiv ψ gradψ u (x 0) ≤ B` (no diameter bound on `K`),
giving `f (weightedAvgIterate η x T) - f u ≤`
`(B + ∑ t < T, η t ^ 2 * dual (grad (x t)) ^ 2 / (2 * μ)) / ∑ t < T, η t`.
Derived directly from `omd_step_le`. -/
theorem mirrorDescent_weightedAvg_sub_le {K : Set E} (hK : Convex ℝ K)
    {ψ : E → ℝ} {gradψ : E → E} {primal dual : E → ℝ} {μ B : ℝ}
    (hμ : 0 < μ)
    (hpair : ∀ a b : E, ⟪a, b⟫ ≤ dual a * primal b)
    (hsc : ∀ a ∈ K, ∀ b ∈ K, μ / 2 * (primal (b - a)) ^ 2 ≤ bregmanDiv ψ gradψ a b)
    (f : E → ℝ) (grad : E → E) (η : ℕ → ℝ) (x : ℕ → E) {T : ℕ} (hT : 0 < T)
    (hη_pos : ∀ t < T, 0 < η t) (hx0 : x 0 ∈ K)
    (hstep : ∀ t < T, IsOMDStep K gradψ (η t) (grad (x t)) (x t) (x (t + 1)))
    (hsub : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b)
    {u : E} (hu : u ∈ K) (hB : bregmanDiv ψ gradψ u (x 0) ≤ B) :
    f (weightedAvgIterate η x T) - f u ≤
      (B + ∑ t ∈ range T, η t ^ 2 * (dual (grad (x t))) ^ 2 / (2 * μ)) /
        ∑ t ∈ range T, η t := by
  have hx_mem : ∀ t ≤ T, x t ∈ K := fun t ht =>
    match t with
    | 0 => hx0
    | s + 1 => (hstep s (by omega)).1
  have hW : 0 < ∑ t ∈ range T, η t :=
    sum_pos (fun t ht => hη_pos t (mem_range.mp ht)) (nonempty_range_iff.mpr hT.ne')
  have hj := sub_le_weightedAvg_of_forall_add_inner_le hK hsub
    (fun t ht => (hη_pos t ht).le) hW (fun t ht => hx_mem t ht.le) u
  have hper : ∀ t ∈ range T,
      η t * (f (x t) - f u) ≤
        (bregmanDiv ψ gradψ u (x t) - bregmanDiv ψ gradψ u (x (t + 1))) +
          η t ^ 2 * (dual (grad (x t))) ^ 2 / (2 * μ) := by
    intro t ht
    have hlt := mem_range.mp ht
    have hconv := hsub (x t) (hx_mem t hlt.le) u hu
    rw [← neg_sub (x t) u, inner_neg_right] at hconv
    have h1 : η t * (f (x t) - f u) ≤ η t * ⟪grad (x t), x t - u⟫ :=
      mul_le_mul_of_nonneg_left (by linarith) (hη_pos t hlt).le
    exact h1.trans (omd_step_le hμ (hη_pos t hlt).le hpair hsc (hx_mem t hlt.le) hu (hstep t hlt))
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, sum_range_sub' (fun t => bregmanDiv ψ gradψ u (x t)) T] at hsum
  have hBT : 0 ≤ bregmanDiv ψ gradψ u (x T) :=
    (by positivity : 0 ≤ μ / 2 * (primal (x T - u)) ^ 2).trans (hsc u hu (x T) (hx_mem T le_rfl))
  have htot : ∑ t ∈ range T, η t * (f (x t) - f u) ≤
      B + ∑ t ∈ range T, η t ^ 2 * (dual (grad (x t))) ^ 2 / (2 * μ) := by
    linarith
  exact hj.trans (div_le_div_of_nonneg_right htot hW.le)

/-- **Best-iterate offline Mirror Descent `O(1 / √T)` guarantee**: without forming the ergodic
average, some iterate `t < T` attains `f (x t) - f u ≤ G * √(2 * B / (μ * T))`. -/
theorem exists_mirrorDescent_sub_le_tuned {K : Set E}
    {ψ : E → ℝ} {gradψ : E → E} {primal dual : E → ℝ} {μ B G : ℝ}
    (hμ : 0 < μ) (hG : 0 < G)
    (hpair : ∀ a b : E, ⟪a, b⟫ ≤ dual a * primal b)
    (hsc : ∀ a ∈ K, ∀ b ∈ K, μ / 2 * (primal (b - a)) ^ 2 ≤ bregmanDiv ψ gradψ a b)
    (f : E → ℝ) (grad : E → E) (x : ℕ → E) {T : ℕ} (hT : 0 < T) (hx0 : x 0 ∈ K)
    (hstep : ∀ t < T,
      IsOMDStep K gradψ (Real.sqrt (2 * μ * B) / (G * Real.sqrt T))
        (grad (x t)) (x t) (x (t + 1)))
    (hsub : ∀ a ∈ K, ∀ b ∈ K, f a + ⟪grad a, b - a⟫ ≤ f b)
    (hdual_nn : ∀ t < T, 0 ≤ dual (grad (x t)))
    (hgrad : ∀ t < T, dual (grad (x t)) ≤ G)
    {u : E} (hu : u ∈ K) (hB : bregmanDiv ψ gradψ u (x 0) ≤ B) :
    ∃ t < T, f (x t) - f u ≤ G * Real.sqrt (2 * B / (μ * (T : ℝ))) := by
  have hB_nn : 0 ≤ B :=
    (by positivity : 0 ≤ μ / 2 * (primal (x 0 - u)) ^ 2).trans ((hsc u hu (x 0) hx0).trans hB)
  rcases hB_nn.eq_or_lt with rfl | hB_pos
  · exact ⟨0, hT, (sub_nonpos_of_bregmanDiv_nonpos hμ hpair hsc hsub hx0 hu hB).trans_eq (by simp)⟩
  · have hne : (range T).Nonempty := nonempty_range_iff.mpr hT.ne'
    obtain ⟨t, ht_mem, ht_min⟩ := exists_min_image (range T) (fun s => f (x s) - f u) hne
    refine ⟨t, mem_range.mp ht_mem, ?_⟩
    have hreg := omd_regret_le_tuned hμ hB_pos hG hpair hsc (fun _ => f) (fun _ => grad) x T hT hx0
      hstep (fun _ _ => hsub) hdual_nn hgrad hu hB
    have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hlow : (T : ℝ) * (f (x t) - f u) ≤ ∑ s ∈ range T, (f (x s) - f u) := by
      calc (T : ℝ) * (f (x t) - f u) = ∑ _s ∈ range T, (f (x t) - f u) := by
            rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ ∑ s ∈ range T, (f (x s) - f u) := sum_le_sum fun s hs => ht_min s hs
    have hdiv : f (x t) - f u ≤ G * Real.sqrt (2 * B * (T : ℝ) / μ) / (T : ℝ) := by
      rw [le_div_iff₀ hTr, mul_comm]
      exact hlow.trans hreg
    refine hdiv.trans_eq ?_
    rw [mul_div_assoc, show 2 * B * (T : ℝ) / μ = (T : ℝ) * (2 * B / μ) by ring,
      Real.sqrt_mul_div_self hTr, div_div]

end General

/-! ### Entropic Mirror Descent (Exponentiated Gradient) on the simplex -/

section EntropicSimplex

variable {ι : Type*} [Fintype ι]

/-- The finite probability simplex embedded in `EuclideanSpace ℝ ι`, coinciding with
`OCO.simplex ι` via `WithLp.ofLp`. -/
@[expose] def euclidSimplex (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Strictly positive interior of `euclidSimplex ι`. -/
@[expose] def posEuclidSimplex (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {p | (∀ i, 0 < p i) ∧ ∑ i, p i = 1}

/-- `euclidSimplex ι` is convex. -/
theorem convex_euclidSimplex : Convex ℝ (euclidSimplex ι) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hp.2, hq.2,
    mul_one, hab]

/-- Negative Shannon entropy in nats on `EuclideanSpace ℝ ι`, reusing `OCO.negEntropy`. -/
@[expose] noncomputable def euclidNegEntropy (p : EuclideanSpace ℝ ι) : ℝ :=
  negEntropy p.ofLp

/-- Gradient map `i ↦ log (p i) + 1` of `euclidNegEntropy` on positive simplex points. -/
@[expose] noncomputable def gradEuclidNegEntropy (p : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => Real.log (p i) + 1

/-- The Bregman divergence generated by `(euclidNegEntropy, gradEuclidNegEntropy)` equals the
Kullback–Leibler divergence `∑ i, p i * log (p i / q i)` whenever `p ∈ euclidSimplex ι` and
`q ∈ posEuclidSimplex ι`. -/
theorem bregmanDiv_euclidNegEntropy_eq_kl {p q : EuclideanSpace ℝ ι}
    (hp : p ∈ euclidSimplex ι) (hq : q ∈ posEuclidSimplex ι) :
    bregmanDiv euclidNegEntropy gradEuclidNegEntropy p q =
      ∑ i, p i * Real.log (p i / q i) := by
  rw [bregmanDiv, euclidNegEntropy, euclidNegEntropy, negEntropy_def, negEntropy_def,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hsum_diff : ∑ i, (p i - q i) = 0 := by
    rw [sum_sub_distrib, hp.2, hq.2, sub_self]
  have hterm : ∀ i : ι,
      p i * Real.log (p i / q i) =
        p i * Real.log (p i) - q i * Real.log (q i) -
          (p i - q i) * (Real.log (q i) + 1) + (p i - q i) := by
    intro i
    rcases (hp.1 i).eq_or_lt with hp0 | hp_pos
    · rw [← hp0]
      simp only [zero_mul, zero_sub]
      ring
    · rw [Real.log_div hp_pos.ne' (hq.1 i).ne']
      ring
  calc (∑ i, p i * Real.log (p i)) - (∑ i, q i * Real.log (q i)) -
        ∑ i, (p - q) i * (gradEuclidNegEntropy q) i
      = ∑ i, (p i * Real.log (p i) - q i * Real.log (q i) -
          (p i - q i) * (Real.log (q i) + 1)) := by
        simp only [sum_sub_distrib, PiLp.sub_apply, gradEuclidNegEntropy]
    _ = ∑ i, (p i * Real.log (p i) - q i * Real.log (q i) -
          (p i - q i) * (Real.log (q i) + 1) + (p i - q i)) := by
        rw [sum_add_distrib, hsum_diff, add_zero]
    _ = ∑ i, p i * Real.log (p i / q i) :=
        sum_congr rfl fun i _ => (hterm i).symm

/-- **`1`-strong convexity of entropic Bregman divergence in the `ℓ¹` norm** via Pinsker's
inequality (`Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div`):
`(1 / 2) * (∑ i, |q i - p i|) ^ 2 ≤ bregmanDiv euclidNegEntropy gradEuclidNegEntropy p q`. -/
theorem bregmanDiv_euclidNegEntropy_ge_half_l1_sq {p q : EuclideanSpace ℝ ι}
    (hp : p ∈ euclidSimplex ι) (hq : q ∈ posEuclidSimplex ι) :
    (1 / 2 : ℝ) * (∑ i, |q i - p i|) ^ 2 ≤
      bregmanDiv euclidNegEntropy gradEuclidNegEntropy p q := by
  have hp_nn : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := hp
  have hq_nn : (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 := ⟨fun i => (hq.1 i).le, hq.2⟩
  let P : PMF ι := ofRealWeights (w := fun i => p i) hp_nn
  let Q : PMF ι := ofRealWeights (w := fun i => q i) hq_nn
  have hsupp : P.support ⊆ Q.support := fun i _ =>
    (mem_support_ofRealWeights_iff hq_nn i).mpr (hq.1 i)
  have hpinsker := two_mul_dist_sq_le_sum_mul_log_div hsupp
  have hdist : dist P Q = (∑ i, |q i - p i|) / 2 := by
    rw [Cslib.Probability.PMF.dist_eq]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [P, Q, ofRealWeights_toReal, abs_sub_comm]
  have hkl : ∑ i, (P i).toReal * Real.log ((P i).toReal / (Q i).toReal) =
      bregmanDiv euclidNegEntropy gradEuclidNegEntropy p q := by
    rw [bregmanDiv_euclidNegEntropy_eq_kl hp hq]
    refine sum_congr rfl fun i _ => ?_
    simp only [P, Q, ofRealWeights_toReal]
  rw [hdist, hkl] at hpinsker
  linarith [show 2 * ((∑ i, |q i - p i|) / 2) ^ 2 = (1 / 2 : ℝ) * (∑ i, |q i - p i|) ^ 2 by ring]

/-- Uniform distribution on `euclidSimplex ι` for `[Nonempty ι]`. -/
@[expose] noncomputable def uniformEuclidSimplex (ι : Type*) [Fintype ι] : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun _ => (Fintype.card ι : ℝ)⁻¹

/-- `uniformEuclidSimplex ι` lies in `posEuclidSimplex ι` when `[Nonempty ι]`. -/
theorem uniformEuclidSimplex_mem_pos [Nonempty ι] :
    uniformEuclidSimplex ι ∈ posEuclidSimplex ι := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ => inv_pos.mpr hcard, ?_⟩
  simp only [uniformEuclidSimplex, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']

/-- Any point in `euclidSimplex ι` witnesses `Nonempty ι` (since its coordinates sum to `1`). -/
private theorem nonempty_of_mem_euclidSimplex {p : EuclideanSpace ℝ ι}
    (hp : p ∈ euclidSimplex ι) : Nonempty ι := by
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.mp h
  have hsum := hp.2
  simp at hsum

/-- The KL divergence from any `u ∈ euclidSimplex ι` to `uniformEuclidSimplex ι` is at most
`log (Fintype.card ι)`. -/
theorem bregmanDiv_euclidNegEntropy_uniform_le {u : EuclideanSpace ℝ ι}
    (hu : u ∈ euclidSimplex ι) :
    bregmanDiv euclidNegEntropy gradEuclidNegEntropy u (uniformEuclidSimplex ι) ≤
      Real.log (Fintype.card ι) := by
  have : Nonempty ι := nonempty_of_mem_euclidSimplex hu
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [bregmanDiv_euclidNegEntropy_eq_kl hu uniformEuclidSimplex_mem_pos]
  have hterm : ∀ i : ι,
      u i * Real.log (u i / (uniformEuclidSimplex ι) i) =
        u i * Real.log (u i) + u i * Real.log (Fintype.card ι) := by
    intro i
    rcases (hu.1 i).eq_or_lt with hu0 | hu_pos
    · rw [← hu0]
      simp
    · change u i * Real.log (u i / (Fintype.card ι : ℝ)⁻¹) = _
      rw [div_inv_eq_mul, Real.log_mul hu_pos.ne' hcard.ne']
      ring
  simp_rw [hterm]
  rw [sum_add_distrib, ← sum_mul, hu.2, one_mul]
  have hneg : ∑ i, u i * Real.log (u i) ≤ 0 := by
    have h := negEntropy_nonpos (p := u.ofLp) hu
    simpa only [negEntropy_def] using h
  linarith

/-- One **entropic mirror descent (exponentiated gradient)** step on the simplex:
`x' i = x i * exp (-η * g i) / ∑ j, x j * exp (-η * g j)`. -/
@[expose] noncomputable def entropicMDStep (η : ℝ) (g x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i =>
    (x i * Real.exp (-(η * g i))) / ∑ j, x j * Real.exp (-(η * g j))

/-- An `entropicMDStep` from a strictly positive simplex point stays in `posEuclidSimplex ι`. -/
theorem entropicMDStep_mem_pos (η : ℝ) (g : EuclideanSpace ℝ ι)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ posEuclidSimplex ι) :
    entropicMDStep η g x ∈ posEuclidSimplex ι := by
  have : Nonempty ι := nonempty_of_mem_euclidSimplex ⟨fun i => (hx.1 i).le, hx.2⟩
  have hZ : 0 < ∑ j : ι, x j * Real.exp (-(η * g j)) :=
    sum_pos (fun j _ => mul_pos (hx.1 j) (Real.exp_pos _)) univ_nonempty
  refine ⟨fun i => div_pos (mul_pos (hx.1 i) (Real.exp_pos _)) hZ, ?_⟩
  change (∑ i, (x i * Real.exp (-(η * g i))) / ∑ j, x j * Real.exp (-(η * g j))) = 1
  rw [← sum_div, div_self hZ.ne']

/-- **Exact `IsOMDStep` characterization of exponentiated gradient**: `entropicMDStep η g x`
satisfies `IsOMDStep (euclidSimplex ι) gradEuclidNegEntropy η g x (entropicMDStep η g x)` for
every `x ∈ posEuclidSimplex ι`. -/
theorem isOMDStep_entropicMDStep (η : ℝ) (g : EuclideanSpace ℝ ι)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ posEuclidSimplex ι) :
    IsOMDStep (euclidSimplex ι) gradEuclidNegEntropy η g x (entropicMDStep η g x) := by
  have : Nonempty ι := nonempty_of_mem_euclidSimplex ⟨fun i => (hx.1 i).le, hx.2⟩
  have hx' := entropicMDStep_mem_pos η g hx
  refine ⟨⟨fun i => (hx'.1 i).le, hx'.2⟩, fun u hu => ?_⟩
  set Z := ∑ j : ι, x j * Real.exp (-(η * g j))
  have hZ : 0 < Z := sum_pos (fun j _ => mul_pos (hx.1 j) (Real.exp_pos _)) univ_nonempty
  have hcoord : ∀ i : ι,
      (η • g + (gradEuclidNegEntropy (entropicMDStep η g x) - gradEuclidNegEntropy x)) i =
        -Real.log Z := by
    intro i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, gradEuclidNegEntropy]
    change η * g i + ((Real.log ((x i * Real.exp (-(η * g i))) / Z) + 1) -
      (Real.log (x i) + 1)) = -Real.log Z
    rw [Real.log_div (mul_pos (hx.1 i) (Real.exp_pos _)).ne' hZ.ne',
      Real.log_mul (hx.1 i).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hzero : ∑ i : ι, (u - entropicMDStep η g x) i *
      (η • g + (gradEuclidNegEntropy (entropicMDStep η g x) - gradEuclidNegEntropy x)) i = 0 := by
    simp_rw [hcoord, ← sum_mul, PiLp.sub_apply, sum_sub_distrib, hu.2, hx'.2, sub_self, zero_mul]
  linarith

/-- Iterates of **entropic mirror descent (exponentiated gradient)** on `euclidSimplex ι` starting
from `uniformEuclidSimplex ι` with constant step size `η`. -/
@[expose] noncomputable def entropicMDIterate (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (η : ℝ) : ℕ → EuclideanSpace ℝ ι
  | 0 => uniformEuclidSimplex ι
  | t + 1 => entropicMDStep η (grad (entropicMDIterate grad η t)) (entropicMDIterate grad η t)

/-- Base case of `entropicMDIterate`. -/
@[simp, scoped grind =]
theorem entropicMDIterate_zero (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (η : ℝ) :
    entropicMDIterate grad η 0 = uniformEuclidSimplex ι := rfl

/-- Step recurrence of `entropicMDIterate`. -/
@[simp, scoped grind =]
theorem entropicMDIterate_succ (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (η : ℝ) (t : ℕ) :
    entropicMDIterate grad η (t + 1) =
      entropicMDStep η (grad (entropicMDIterate grad η t)) (entropicMDIterate grad η t) := rfl

/-- Every iterate of `entropicMDIterate` lies in `posEuclidSimplex ι`. -/
theorem entropicMDIterate_mem_pos [Nonempty ι] (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (η : ℝ) (t : ℕ) : entropicMDIterate grad η t ∈ posEuclidSimplex ι := by
  induction t with
  | zero => exact uniformEuclidSimplex_mem_pos
  | succ m ih => exact entropicMDStep_mem_pos η _ ih

/-- Single-step Bregman progress bound for `entropicMDStep` on `euclidSimplex ι`:
under `ℓ∞`-bounded subgradient `∀ i, |g i| ≤ G` and `0 ≤ η`,
`η * (f x - f u) ≤ B_ψ(u, x) - B_ψ(u, entropicMDStep η g x) + η ^ 2 * G ^ 2 / 2`. -/
theorem entropicMDStep_sub_le {η G : ℝ} (hη : 0 ≤ η)
    {f : EuclideanSpace ℝ ι → ℝ} {x u g : EuclideanSpace ℝ ι}
    (hx : x ∈ posEuclidSimplex ι) (hu : u ∈ euclidSimplex ι)
    (hconv : f x + ⟪g, u - x⟫ ≤ f u) (hgrad : ∀ i, |g i| ≤ G) :
    η * (f x - f u) ≤
      bregmanDiv euclidNegEntropy gradEuclidNegEntropy u x -
        bregmanDiv euclidNegEntropy gradEuclidNegEntropy u (entropicMDStep η g x) +
        η ^ 2 * G ^ 2 / 2 := by
  have : Nonempty ι := nonempty_of_mem_euclidSimplex hu
  let primal : EuclideanSpace ℝ ι → ℝ := fun v => ∑ i, |v i|
  let dual : EuclideanSpace ℝ ι → ℝ := fun a => univ.sup' univ_nonempty (fun i => |a i|)
  have hpair : ⟪g, x - entropicMDStep η g x⟫ ≤ dual g * primal (x - entropicMDStep η g x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    calc ∑ i, (x - entropicMDStep η g x) i * g i
        ≤ ∑ i, |(x - entropicMDStep η g x) i * g i| := sum_le_sum fun i _ => le_abs_self _
      _ = ∑ i, |g i| * |(x - entropicMDStep η g x) i| :=
          sum_congr rfl fun i _ => by rw [abs_mul, mul_comm]
      _ ≤ ∑ i, dual g * |(x - entropicMDStep η g x) i| := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (le_sup' (fun j => |g j|) (mem_univ i)) (abs_nonneg _)
      _ = dual g * primal (x - entropicMDStep η g x) := by rw [← mul_sum]
  have hx' := entropicMDStep_mem_pos η g hx
  have hstep := omd_adaptive_step_le (K := euclidSimplex ι) (ψ := euclidNegEntropy)
    (gradψ := gradEuclidNegEntropy) (primal := primal) (dual := fun _ => η * dual g) hu
    (by
      rw [real_inner_smul_left, mul_assoc]
      exact mul_le_mul_of_nonneg_left hpair hη)
    (by
      have hp := bregmanDiv_euclidNegEntropy_ge_half_l1_sq ⟨fun i => (hx'.1 i).le, hx'.2⟩ hx
      simpa only [primal, PiLp.sub_apply] using hp)
    (isOMDStep_entropicMDStep η g hx)
  rw [real_inner_smul_left] at hstep
  rw [← neg_sub x u, inner_neg_right] at hconv
  have h1 : η * (f x - f u) ≤ η * ⟪g, x - u⟫ := mul_le_mul_of_nonneg_left (by linarith) hη
  have hdual_le : dual g ≤ G := sup'_le univ_nonempty _ fun i _ => hgrad i
  have hdual_nn : 0 ≤ dual g :=
    (abs_nonneg _).trans (le_sup' (fun j => |g j|) (mem_univ (Classical.arbitrary ι)))
  have hsq : (η * dual g) ^ 2 ≤ η ^ 2 * G ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdual_nn hdual_le 2) (sq_nonneg η)
  linarith

/-- Constant-step offline **Entropic Mirror Descent** convergence on `euclidSimplex ι`:
for any `η > 0` and `T > 0`,
`f (vecAvg (entropicMDIterate grad η) T) - f u ≤ log (card ι) / (η * T) + η * G ^ 2 / 2`. -/
theorem entropicMirrorDescent_avg_sub_le_const {η G : ℝ} (hη : 0 < η)
    (f : EuclideanSpace ℝ ι → ℝ) (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hsub : ∀ a ∈ euclidSimplex ι, ∀ b ∈ euclidSimplex ι, f a + ⟪grad a, b - a⟫ ≤ f b)
    (hgrad : ∀ x ∈ euclidSimplex ι, ∀ i, |grad x i| ≤ G)
    {u : EuclideanSpace ℝ ι} (hu : u ∈ euclidSimplex ι) {T : ℕ} (hT : 0 < T) :
    f (vecAvg (entropicMDIterate grad η) T) - f u ≤
      Real.log (Fintype.card ι) / (η * (T : ℝ)) + η * G ^ 2 / 2 := by
  have : Nonempty ι := nonempty_of_mem_euclidSimplex hu
  have hpos_x : ∀ t, entropicMDIterate grad η t ∈ posEuclidSimplex ι :=
    entropicMDIterate_mem_pos grad η
  have hmem_x : ∀ t, entropicMDIterate grad η t ∈ euclidSimplex ι := fun t =>
    ⟨fun i => ((hpos_x t).1 i).le, (hpos_x t).2⟩
  have hj := sub_le_avg_of_forall_add_inner_le convex_euclidSimplex hsub hT
    (fun t _ => hmem_x t) u
  have hsum := sum_le_sum (s := range T) fun t _ =>
    entropicMDStep_sub_le hη.le (hpos_x t) hu (hsub _ (hmem_x t) u hu) (hgrad _ (hmem_x t))
  simp_rw [← entropicMDIterate_succ] at hsum
  rw [← mul_sum, sum_add_distrib,
    sum_range_sub' (fun t => bregmanDiv euclidNegEntropy gradEuclidNegEntropy u
      (entropicMDIterate grad η t)) T,
    sum_const, card_range, nsmul_eq_mul] at hsum
  have hBT : 0 ≤ bregmanDiv euclidNegEntropy gradEuclidNegEntropy u (entropicMDIterate grad η T) :=
    (by positivity : 0 ≤ (1 / 2 : ℝ) * (∑ i, |(entropicMDIterate grad η T) i - u i|) ^ 2).trans
      (bregmanDiv_euclidNegEntropy_ge_half_l1_sq hu (hpos_x T))
  have hB0 : bregmanDiv euclidNegEntropy gradEuclidNegEntropy u (entropicMDIterate grad η 0) ≤
      Real.log (Fintype.card ι) := bregmanDiv_euclidNegEntropy_uniform_le hu
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have havg : (∑ t ∈ range T, (f (entropicMDIterate grad η t) - f u)) / (T : ℝ) ≤
      Real.log (Fintype.card ι) / (η * (T : ℝ)) + η * G ^ 2 / 2 := by
    have hmul : η * (T : ℝ) * ((∑ t ∈ range T, (f (entropicMDIterate grad η t) - f u)) / (T : ℝ)) ≤
        η * (T : ℝ) * (Real.log (Fintype.card ι) / (η * (T : ℝ)) + η * G ^ 2 / 2) := by
      rw [mul_assoc η (T : ℝ), mul_div_cancel₀ _ hTr.ne', mul_add,
        mul_div_cancel₀ _ (mul_pos hη hTr).ne']
      linarith
    exact le_of_mul_le_mul_left hmul (mul_pos hη hTr)
  exact hj.trans havg

/-- **Entropic Mirror Descent `O(G √(2 log n / T))` convergence on the probability simplex**:
for convex `f` on `euclidSimplex ι` with `ℓ∞`-bounded subgradients
`∀ x ∈ euclidSimplex ι, ∀ i, |grad x i| ≤ G` (`0 < G`), and tuned step size
`η = √(2 * log (card ι)) / (G * √T)`, the ergodic average over `T > 0` steps satisfies
`f (vecAvg (entropicMDIterate grad η) T) - f u ≤ G * √(2 * log (card ι) / T)`. -/
theorem entropicMirrorDescent_avg_sub_le_tuned
    {G : ℝ} (hG : 0 < G)
    (f : EuclideanSpace ℝ ι → ℝ) (grad : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hsub : ∀ a ∈ euclidSimplex ι, ∀ b ∈ euclidSimplex ι, f a + ⟪grad a, b - a⟫ ≤ f b)
    (hgrad : ∀ x ∈ euclidSimplex ι, ∀ i, |grad x i| ≤ G)
    {u : EuclideanSpace ℝ ι} (hu : u ∈ euclidSimplex ι) {T : ℕ} (hT : 0 < T) :
    let η := Real.sqrt (2 * Real.log (Fintype.card ι)) / (G * Real.sqrt (T : ℝ))
    f (vecAvg (entropicMDIterate grad η) T) - f u ≤
      G * Real.sqrt (2 * Real.log (Fintype.card ι) / (T : ℝ)) := by
  intro η
  have : Nonempty ι := nonempty_of_mem_euclidSimplex hu
  rcases Nat.eq_or_lt_of_le (Fintype.card_pos (α := ι)) with h1 | hcard
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    have hmem : vecAvg (entropicMDIterate grad η) T ∈ euclidSimplex ι :=
      vecAvg_mem convex_euclidSimplex hT fun t _ =>
        ⟨fun i => ((entropicMDIterate_mem_pos grad η t).1 i).le,
          (entropicMDIterate_mem_pos grad η t).2⟩
    have heq : vecAvg (entropicMDIterate grad η) T = u := by
      ext i
      have h1' : ∑ j : ι, (vecAvg (entropicMDIterate grad η) T) j =
          (vecAvg (entropicMDIterate grad η) T) i := Fintype.sum_subsingleton _ i
      have h2' : ∑ j : ι, u j = u i := Fintype.sum_subsingleton _ i
      linarith [hmem.2, hu.2]
    rw [heq, sub_self, ← h1]
    simp
  have hlog_pos : 0 < Real.log (Fintype.card ι) := Real.log_pos (by exact_mod_cast hcard)
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hη_pos : 0 < η := by positivity
  have hbase := entropicMirrorDescent_avg_sub_le_const hη_pos f grad hsub hgrad hu hT
  refine hbase.trans_eq ?_
  have hsq1 : Real.log (Fintype.card ι) / (η * (T : ℝ)) =
      G * Real.sqrt (2 * Real.log (Fintype.card ι) / (T : ℝ)) / 2 := by
    dsimp only [η]
    rw [Real.sqrt_div (by positivity)]
    have hsqL : Real.sqrt (2 * Real.log (Fintype.card ι)) ^ 2 = 2 * Real.log (Fintype.card ι) :=
      Real.sq_sqrt (by positivity)
    have hsqT : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hTr.le
    have hneL : Real.sqrt (2 * Real.log (Fintype.card ι)) ≠ 0 := by positivity
    have hneT : Real.sqrt (T : ℝ) ≠ 0 := by positivity
    field_simp
    rw [hsqT, show Real.log (Fintype.card ι) * 2 = 2 * Real.log (Fintype.card ι) by ring, hsqL]
  have hsq2 : η * G ^ 2 / 2 = G * Real.sqrt (2 * Real.log (Fintype.card ι) / (T : ℝ)) / 2 := by
    dsimp only [η]
    rw [Real.sqrt_div (by positivity)]
    have hneT : Real.sqrt (T : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hsq1, hsq2]
  ring

end EntropicSimplex

end Cslib.Algorithms.Optimization.FirstOrder
