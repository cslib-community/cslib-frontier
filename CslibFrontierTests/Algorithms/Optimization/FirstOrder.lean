/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Optimization.FirstOrder.FrankWolfe
import CslibFrontier.Algorithms.Optimization.FirstOrder.NesterovAGD
import CslibFrontier.Algorithms.Optimization.FirstOrder.PlotkinShmoysTardos
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Checked tests for first-order convex optimization and MWU LP feasibility

External-`module` tests exercising positive, negative, and boundary behavior of all five modules in
`CslibFrontier.Algorithms.Optimization.FirstOrder`:

* `SmoothConvex` and `NesterovAGD`:
  - calculus descent bridge (`isLSmoothOn_univ_of_hasGradientAt_lipschitzWith`) and strong convexity
    bridge (`StrongConvexOn.add_inner_add_le_of_hasGradientAt`) on `x ↦ x ^ 2`;
  - convex-domain descent bridge (`isLSmoothOn_of_hasGradientWithinAt_lipschitzOnWith`) on
    `x ↦ x ^ 3 / 6` over `[0, 1]` (not globally smooth on `ℝ`);
  - anisotropic 2D Euclidean quadratic `f(x₀, x₁) = (1 / 2) x₀² + 2 x₁²` (`μ = 1, L = 4, κ = 4,
    √κ = 2, β = 1 / 3`) comparing vanilla gradient descent, Nesterov AGD, polynomial-weight AGD,
    and strongly convex Nesterov AGD;
  - negative and boundary checks (`¬ IsLSmoothOn`, step-size overshoot, `μ ≤ L`, `T = 0`).
* `FrankWolfe`:
  - smooth quadratic `(x - 1) ^ 2 / 2` over `[0, 2]` with exact extreme-point LMO, verifying
    compactness LMO existence, `HasCurvatureBound` from `IsLSmoothOn`, `O(L D² / T)` primal rate,
    `O(C / T)` observable duality gap, convex-hull sparsity, and negative `¬ IsExactLMO`.
* `MirrorDescent`:
  - projected Euclidean offline Mirror Descent on `[0, 1]` (`mirrorDescent_avg_sub_le_tuned`,
    `mirrorDescent_weightedAvg_sub_le`, `exists_mirrorDescent_sub_le_tuned`);
  - Entropic Mirror Descent (Exponentiated Gradient) on `euclidSimplex (Fin 2)` verifying KL
    Bregman identification, Pinsker `ℓ¹` strong convexity, `isOMDStep_entropicMDStep`,
    `O(G √(2 log 2 / T))` convergence, and simplex membership boundary.
* `PlotkinShmoysTardos`:
  - non-trivial extreme-point oracles on `[0, 1]` where no individual oracle answer satisfies both
    constraints simultaneously, verifying `pst_covering_lp`, `pst_packing_lp`, and both branches
    (`approxFeasible` and `infeasible` with dual certificate) of `pstAdaptiveRun_spec`.
-/

-- External test file uses file-local `private` helpers for concrete test witnesses.
set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Optimization.FirstOrder

open Set
open scoped RealInnerProductSpace
open Cslib.Algorithms.Optimization.FirstOrder
open Cslib.MachineLearning.OnlineLearning.Blackwell (vecAvg)

/-! ### 1D calculus bridges: global `x ↦ x ^ 2` and bounded-domain `x ↦ x ^ 3 / 6` -/

private theorem hasGradientAt_sq (x : ℝ) : HasGradientAt (fun t : ℝ => t ^ 2) (2 * x) x :=
  (by
    convert hasDerivAt_pow 2 x using 1
    norm_num : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x).hasGradientAt

private theorem lipschitzWith_two_mul : LipschitzWith 2 (fun x : ℝ => 2 * x) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat, ← mul_sub, abs_mul, abs_of_pos two_pos]

/-- Global calculus descent lemma + `StrongConvexOn` bridge on `x ↦ x ^ 2` (`μ = L = 2`). -/
example :
    IsLSmoothOn Set.univ 2 (fun x : ℝ => x ^ 2) (fun x : ℝ => 2 * x) ∧
      (∀ x y : ℝ, x ^ 2 + ⟪2 * x, y - x⟫ + 2 / 2 * ‖y - x‖ ^ 2 ≤ y ^ 2) := by
  refine ⟨?_, ?_⟩
  · simpa only [NNReal.coe_ofNat] using
      isLSmoothOn_univ_of_hasGradientAt_lipschitzWith hasGradientAt_sq lipschitzWith_two_mul
  · intro x y
    have hsc : StrongConvexOn Set.univ 2 (fun t : ℝ => t ^ 2) := by
      have h := strongConvexOn_mul_norm_sq (F := ℝ) convex_univ 1
      simpa only [one_mul, mul_one, Real.norm_eq_abs, sq_abs] using h
    exact hsc.add_inner_add_le_of_hasGradientAt (mem_univ x) (mem_univ y) (hasGradientAt_sq x)

/-- Domain-restricted descent lemma on `x ↦ x ^ 3 / 6` over `[0, 1]` (smooth with `L = 1` on
`[0, 1]`, even though its second derivative `x` is unbounded on `ℝ`). -/
example :
    IsLSmoothOn (Icc (0 : ℝ) 1) 1 (fun x : ℝ => x ^ 3 / 6) (fun x : ℝ => x ^ 2 / 2) := by
  have hgrad : ∀ x ∈ Icc (0 : ℝ) 1,
      HasGradientWithinAt (fun t : ℝ => t ^ 3 / 6) (x ^ 2 / 2) (Icc (0 : ℝ) 1) x := by
    intro x _
    have hd : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (x ^ 2 / 2) x := by
      have h1 := (hasDerivAt_pow 3 x).mul_const (1 / 6 : ℝ)
      convert h1 using 1
      · funext t
        ring
      · ring
    exact hasGradientWithinAt_iff_hasFDerivWithinAt.mpr
      hd.hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have hlip : LipschitzOnWith 1 (fun x : ℝ => x ^ 2 / 2) (Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have hfac : a ^ 2 / 2 - b ^ 2 / 2 = ((a + b) / 2) * (a - b) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by linarith [ha.1, hb.1])]
    nlinarith [ha.2, hb.2, abs_nonneg (a - b)]
  simpa only [NNReal.coe_one] using
    isLSmoothOn_of_hasGradientWithinAt_lipschitzOnWith (convex_Icc 0 1) hgrad hlip

/-! ### Anisotropic 2D Euclidean quadratic (`μ = 1, L = 4, κ = 4, √κ = 2, β = 1 / 3`) -/

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def quad2 (x : Vec2) : ℝ :=
  (1 / 2 : ℝ) * x 0 ^ 2 + 2 * x 1 ^ 2

private noncomputable def quad2Grad (x : Vec2) : Vec2 :=
  WithLp.toLp 2 ![x 0, 4 * x 1]

private noncomputable def quad2Start : Vec2 :=
  WithLp.toLp 2 ![2, 1]

private theorem quad2_inner_grad (x d : Vec2) :
    ⟪quad2Grad x, d⟫ = x 0 * d 0 + 4 * x 1 * d 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  simp only [quad2Grad, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem quad2_smooth : IsLSmoothOn Set.univ 4 quad2 quad2Grad := by
  intro x _ y _
  have hinner := quad2_inner_grad x (y - x)
  have hnorm : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  simp only [PiLp.sub_apply] at hinner
  rw [hinner, hnorm]
  dsimp only [quad2]
  nlinarith [sq_nonneg (y 0 - x 0)]

private theorem quad2_strongConvex :
    ∀ x y : Vec2, quad2 x + ⟪quad2Grad x, y - x⟫ + 1 / 2 * ‖y - x‖ ^ 2 ≤ quad2 y := by
  intro x y
  have hinner := quad2_inner_grad x (y - x)
  have hnorm : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  simp only [PiLp.sub_apply] at hinner
  rw [hinner, hnorm]
  dsimp only [quad2]
  nlinarith [sq_nonneg (y 1 - x 1)]

private theorem quad2_convex :
    ∀ x y : Vec2, quad2 x + ⟪quad2Grad x, y - x⟫ ≤ quad2 y := fun x y => by
  have h := quad2_strongConvex x y
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by positivity
  linarith

private theorem quad2_start_norm_sq : ‖quad2Start - 0‖ ^ 2 = 5 := by
  rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [quad2Start, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private theorem quad2_start_val : quad2 quad2Start = 4 := by
  simp only [quad2, quad2Start, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private theorem quad2_zero_val : quad2 0 = 0 := by
  simp [quad2]

private theorem quad2Grad_zero : quad2Grad 0 = 0 := by
  ext i
  fin_cases i <;> simp [quad2Grad]

/-- On `quad2` (`μ = 1, L = 4`), vanilla GD with `η = 1 / 4` satisfies both `O(1 / T)` (`10 / T`)
and `(3 / 4) ^ T * 4`, while Nesterov AGD satisfies `40 / (T + 1) ^ 2`, polynomial-weight AGD
satisfies `40 / (T * (T + 3))`, and strongly convex Nesterov AGD achieves `(1 / 2) ^ T * (13 / 2)`
and 2-step `(1 / 3) ^ T * (13 / 2)`. -/
example (T : ℕ) (hT : 0 < T) :
    quad2 (gdIterate quad2Grad (1 / 4) quad2Start T) ≤ 10 / (T : ℝ) ∧
      quad2 (gdIterate quad2Grad (1 / 4) quad2Start T) ≤ (3 / 4 : ℝ) ^ T * 4 ∧
      quad2 (nesterovAGD quad2Grad 4 quad2Start T) ≤ 40 / ((T : ℝ) + 1) ^ 2 ∧
      quad2 (nesterovPolyAGD quad2Grad 4 quad2Start T) ≤ 40 / ((T : ℝ) * ((T : ℝ) + 3)) ∧
      quad2 (nesterovSCAGD quad2Grad 1 4 quad2Start T) ≤ (1 / 2 : ℝ) ^ T * (13 / 2) ∧
      quad2 (nesterovSCAGD quad2Grad 1 4 quad2Start (2 * T)) ≤ (1 / 3 : ℝ) ^ T * (13 / 2) := by
  have hgd1 := gdIterate_convergence_inv_le (L := 4) (by norm_num) quad2_smooth quad2_convex
    quad2Start 0 hT
  have hgd2 := gdIterate_strongConvex_linear_rate (μ := 1) (L := 4) (by norm_num) (by norm_num)
    quad2_smooth quad2_strongConvex quad2Start 0 T
  have hnag := nesterovAGD_convergence_le (L := 4) (by norm_num) quad2_smooth quad2_convex
    quad2Start 0 hT
  have hpoly := nesterovPolyAGD_convergence_le (L := 4) (by norm_num) quad2_smooth quad2_convex
    quad2Start 0 hT
  have hsc1 := nesterovSCAGD_linear_rate (μ := 1) (L := 4) (by norm_num) (by norm_num)
    quad2_smooth quad2_strongConvex quad2Start 0 T
  have hsc2 := nesterovSCAGD_two_step_kappa_rate (μ := 1) (L := 4) (by norm_num) (by norm_num)
    quad2_smooth quad2_strongConvex quad2Start 0 T
  have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_four : Real.sqrt (4 / 1 : ℝ) = 2 := by
    rw [div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [quad2_zero_val, quad2_start_norm_sq, sub_zero] at hgd1 hnag hpoly
  rw [quad2_zero_val, quad2_start_val, sub_zero] at hgd2
  rw [quad2_zero_val, quad2_start_val, quad2_start_norm_sq, sub_zero, hsqrt_quarter] at hsc1
  rw [quad2_zero_val, quad2_start_val, quad2_start_norm_sq, sub_zero, hsqrt_four] at hsc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hgd1.trans_eq ?_
    ring
  · refine hgd2.trans_eq ?_
    ring
  · refine hnag.trans_eq ?_
    ring
  · refine hpoly.trans_eq ?_
    ring
  · refine hsc1.trans_eq ?_
    ring
  · refine hsc2.trans_eq ?_
    ring

/-- Exact `β = 1 / 3` momentum check for strongly convex Nesterov AGD on `quad2` (`μ = 1, L = 4`),
plus stationary-point bound `((4 + 1) / 2) * (1 / 2) ^ k * 5 = (25 / 2) * (1 / 2) ^ k`. -/
example (k : ℕ) :
    nesterovSCAGDQuery quad2Grad 1 4 quad2Start (k + 1) =
        nesterovSCAGD quad2Grad 1 4 quad2Start (k + 1) +
          (1 / 3 : ℝ) •
            (nesterovSCAGD quad2Grad 1 4 quad2Start (k + 1) -
              nesterovSCAGD quad2Grad 1 4 quad2Start k) ∧
      quad2 (nesterovSCAGD quad2Grad 1 4 quad2Start k) ≤ (25 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
  have hmom := (nesterovSCAGD_momentum_eq quad2Grad (μ := 1) (L := 4)
    (by norm_num) (by norm_num) quad2Start k).2
  have hdist := nesterovSCAGD_linear_rate_of_grad_eq_zero (μ := 1) (L := 4)
    (by norm_num) (by norm_num) quad2_smooth quad2_strongConvex quad2Start quad2Grad_zero k
  have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_four : Real.sqrt (4 / 1 : ℝ) = 2 := by
    rw [div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt_four] at hmom
  rw [quad2_zero_val, quad2_start_norm_sq, sub_zero, hsqrt_quarter] at hdist
  refine ⟨?_, ?_⟩
  · convert hmom using 2
    norm_num
  · linarith

/-- Exact rational evaluation of `nesterovPolyAGD` after `T = 1` step on `quad2`:
starting from `(2, 1)` with `L = 4`, step `0` has `y₀ = (2, 1)`, `∇f(y₀) = (2, 4)`, so
`x₁ = (2, 1) - (1 / 4) • (2, 4) = (3 / 2, 0)` with `f(x₁) = 9 / 8 < 4 = f(x₀)`. -/
example :
    nesterovPolyAGD quad2Grad 4 quad2Start 1 = WithLp.toLp 2 ![3 / 2, 0] ∧
      quad2 (nesterovPolyAGD quad2Grad 4 quad2Start 1) = 9 / 8 := by
  have hx1 : nesterovPolyAGD quad2Grad 4 quad2Start 1 = WithLp.toLp 2 ![3 / 2, 0] := by
    ext i
    simp only [nesterovPolyAGD, agdState_succ, agdStep_x, agdCoupling, agdWeightSum_zero,
      agdWeightSum_succ, agdState_zero_x, agdState_zero_z, nesterovPolyWeight]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, quad2Start, quad2Grad, Matrix.cons_val_zero]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, quad2Start, quad2Grad, Matrix.cons_val_one]
      norm_num
  refine ⟨hx1, ?_⟩
  rw [hx1]
  simp only [quad2, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-! ### Negative and boundary witnesses -/

/-- `f(x) = 2 * x ^ 2` fails `IsLSmoothOn Set.univ 1 f (fun x => 4 * x)` (its true smoothness
constant is `4`). -/
example : ¬ IsLSmoothOn Set.univ 1 (fun x : ℝ => 2 * x ^ 2) (fun x : ℝ => 4 * x) := by
  intro h
  have h01 := h 0 (mem_univ 0) 1 (mem_univ 1)
  norm_num at h01

/-- Step-size overshoot boundary: for `f(x) = x ^ 2` (`L = 2`), step size `η = 2 > 2 / L` increases
the objective (`f (x₁) = 9 > 1 = f (x₀)`), showing the `L * η ≤ 2` guard in `gdIterate_step_le`
is necessary. -/
example :
    (gdIterate (fun x : ℝ => 2 * x) 2 (1 : ℝ) 1) ^ 2 = 9 ∧
      (1 : ℝ) ^ 2 < (gdIterate (fun x : ℝ => 2 * x) 2 (1 : ℝ) 1) ^ 2 := by
  have h1 : gdIterate (fun x : ℝ => 2 * x) 2 (1 : ℝ) 1 = -3 := by
    simp only [gdIterate_succ, gdIterate_zero, smul_eq_mul]
    norm_num
  rw [h1]
  norm_num

/-- Condition-number obstruction: no function on `ℝ` can be simultaneously `4`-strongly convex
and `1`-smooth (`mu_le_L_of_strongConvex_isLSmooth`). -/
example (f grad : ℝ → ℝ)
    (hsc : ∀ x y : ℝ, f x + ⟪grad x, y - x⟫ + 4 / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (hsm : IsLSmoothOn Set.univ 1 f grad) : False := by
  have hle := mu_le_L_of_strongConvex_isLSmooth (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    zero_ne_one (hsc 0 1) hsm
  norm_num at hle

/-- Co-coercivity, `L = 0` Lipschitz-gradient converse (`norm_grad_sub_le` on the non-constant
affine function `x ↦ 3 * x + 1`), PL inequality, and comparator-unrestricted
`nesterovSCAGD_exp_rate` concrete checks. -/
example :
    1 / 4 * ‖quad2Grad quad2Start - quad2Grad 0‖ ^ 2 ≤
        ⟪quad2Grad quad2Start - quad2Grad 0, quad2Start - 0⟫ ∧
      quad2 quad2Start - quad2 0 ≤ 1 / (2 * 1) * ‖quad2Grad quad2Start‖ ^ 2 ∧
      ‖(3 : ℝ) - 3‖ ≤ (0 : ℝ) * ‖(1 : ℝ) - 0‖ ∧
      quad2 (nesterovSCAGD quad2Grad 1 4 0 1) - quad2 quad2Start ≤
        Real.exp (-Real.sqrt (1 / 4 : ℝ) * 1) *
          (quad2 0 - quad2 quad2Start + 1 / 2 * ‖(0 : Vec2) - quad2Start‖ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact quad2_smooth.cocoercive_inner_le (by norm_num) quad2_convex quad2Start 0
  · exact pl_ineq_of_strongConvex (by norm_num) (quad2_strongConvex quad2Start 0)
  · exact IsLSmoothOn.norm_grad_sub_le (L := 0) (f := fun x : ℝ => 3 * x + 1)
      (grad := fun _ => (3 : ℝ))
      (fun x _ y _ => by
        simp only [RCLike.inner_apply, conj_trivial]
        linarith)
      (fun a b => by
        simp only [RCLike.inner_apply, conj_trivial]
        linarith) 1 0
  · simpa only [Nat.cast_one] using
      nesterovSCAGD_exp_rate (μ := 1) (L := 4) (by norm_num) (by norm_num)
        quad2_smooth quad2_strongConvex 0 quad2Start 1

/-! ### Frank–Wolfe on `[0, 2]` with extreme-point LMO -/

private noncomputable def fwObj (x : ℝ) : ℝ := (x - 1) ^ 2 / 2
private def fwGrad (x : ℝ) : ℝ := x - 1
private noncomputable def fwLMO (x : ℝ) : ℝ := if 0 ≤ x - 1 then 0 else 2

private theorem fwObj_smooth : IsLSmoothOn (Icc (0 : ℝ) 2) 1 fwObj fwGrad := by
  intro x _ y _
  simp only [fwObj, fwGrad, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  nlinarith

private theorem fwObj_convex :
    ∀ a ∈ Icc (0 : ℝ) 2, ∀ b ∈ Icc (0 : ℝ) 2, fwObj a + ⟪fwGrad a, b - a⟫ ≤ fwObj b := by
  intro a _ b _
  simp only [fwObj, fwGrad, RCLike.inner_apply, conj_trivial]
  nlinarith [sq_nonneg (b - a)]

private theorem fwLMO_exact (x : ℝ) : IsExactLMO (Icc (0 : ℝ) 2) (fwGrad x) (fwLMO x) := by
  dsimp only [fwLMO, fwGrad]
  split_ifs with h
  · refine ⟨⟨le_rfl, by norm_num⟩, fun y hy => ?_⟩
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [hy.1]
  · refine ⟨⟨by norm_num, le_rfl⟩, fun y hy => ?_⟩
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [hy.2]

/-- Smooth Frank–Wolfe on `f(x) = (x - 1) ^ 2 / 2` over `[0, 2]` (`L = 1, D = 2, C = 4`):
primal `O(L D² / T)` convergence `≤ 8 / (T + 2)`, observable duality gap `≤ 40 / (T + 2)`,
iterate sparsity in `convexHull ℝ`, and compactness LMO existence. -/
example (T : ℕ) (hT : 2 ≤ T) :
    fwObj (fwIterate fwLMO fwHarmonicStep 2 T) ≤ 8 / ((T : ℝ) + 2) ∧
      (∃ t < T, fwDualityGap fwGrad (fwIterate fwLMO fwHarmonicStep 2 t)
          (fwLMO (fwIterate fwLMO fwHarmonicStep 2 t)) ≤ 40 / ((T : ℝ) + 2)) ∧
      fwIterate fwLMO fwHarmonicStep 2 T ∈
        convexHull ℝ ((fun j => fwLMO (fwIterate fwLMO fwHarmonicStep 2 j)) '' {j : ℕ | j < T}) ∧
      (∀ g : ℝ, ∃ s, IsExactLMO (Icc (0 : ℝ) 2) g s) := by
  have hK : Convex ℝ (Icc (0 : ℝ) 2) := convex_Icc 0 2
  have hD : ∀ x ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) 2, ‖x - y‖ ≤ 2 := fun x hx y hy => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hC : HasCurvatureBound (Icc (0 : ℝ) 2) fwObj fwGrad (1 * 2 ^ 2) :=
    hasCurvatureBound_of_isLSmoothOn_diam hK zero_le_one fwObj_smooth hD
  have hconv := fw_convergence_le_of_isLSmoothOn hK zero_le_one fwObj_smooth hD fwObj_convex
    (x₀ := 2) (u := 1) ⟨by norm_num, le_rfl⟩ ⟨zero_le_one, by norm_num⟩
    (fun k => fwLMO_exact _) (by omega : 0 < T)
  have hgap := exists_fwDualityGap_le hK hC fwObj_convex
    (x₀ := 2) ⟨by norm_num, le_rfl⟩ (fun k => fwLMO_exact _) hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : fwObj 1 = 0 := by norm_num [fwObj]
    rw [h1, sub_zero] at hconv
    linarith
  · rcases hgap with ⟨t, ht, hgt⟩
    refine ⟨t, ht, hgt.trans_eq ?_⟩
    ring
  · exact fwIterate_mem_convexHull (2 : ℝ) fwHarmonicStep_zero fwHarmonicStep_mem_Icc
      (by omega : 0 < T)
  · intro g
    exact exists_isExactLMO_of_isCompact (K := Icc (0 : ℝ) 2) ⟨0, le_rfl, by norm_num⟩
      isCompact_Icc g

/-- Negative witness: choosing endpoint `2` when gradient is `+1` violates `IsExactLMO` on
`[0, 2]`. -/
example : ¬ IsExactLMO (Icc (0 : ℝ) 2) (1 : ℝ) 2 := by
  intro h
  have h0 := h.2 0 ⟨le_rfl, by norm_num⟩
  simp only [RCLike.inner_apply, conj_trivial] at h0
  linarith

/-! ### Offline Mirror Descent: Euclidean and Entropic (Simplex) -/

private noncomputable def proj01 (z : ℝ) : ℝ := max 0 (min 1 z)

private noncomputable def mdEuclidIter (η : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => proj01 (mdEuclidIter η t - η * 1)

private theorem isOMDStep_proj01 {η x g : ℝ} :
    Cslib.MachineLearning.OnlineLearning.OCO.IsOMDStep (Icc (0 : ℝ) 1) id η g x
      (proj01 (x - η * g)) := by
  refine ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun w hw => ?_⟩
  simp only [id, RCLike.inner_apply, conj_trivial, smul_eq_mul, proj01]
  by_cases h1 : x - η * g ≤ 0
  · have hm : max 0 (min 1 (x - η * g)) = 0 := by
      rw [min_eq_right (by linarith), max_eq_left h1]
    rw [hm]
    nlinarith [hw.1]
  · by_cases h2 : 1 ≤ x - η * g
    · have hm : max 0 (min 1 (x - η * g)) = 1 := by
        rw [min_eq_left h2, max_eq_right zero_le_one]
      rw [hm]
      nlinarith [hw.2]
    · have hm : max 0 (min 1 (x - η * g)) = x - η * g := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hm]
      nlinarith

/-- Offline Euclidean Mirror Descent on `f(x) = x` over `[0, 1]` (`μ = 1, B = 1 / 2, G = 1`):
verifies `mirrorDescent_avg_sub_le_tuned`, `mirrorDescent_weightedAvg_sub_le`, and
`exists_mirrorDescent_sub_le_tuned` with exact rate `1 / √T`. -/
example (T : ℕ) (hT : 0 < T) :
    let η := Real.sqrt (2 * 1 * (1 / 2 : ℝ)) / (1 * Real.sqrt (T : ℝ))
    vecAvg (mdEuclidIter η) T ≤ Real.sqrt (1 / (T : ℝ)) ∧
      weightedAvgIterate (fun _ => η) (mdEuclidIter η) T ≤
        (1 / 2 + (T : ℝ) * (η ^ 2 / 2)) / ((T : ℝ) * η) ∧
      (∃ t < T, mdEuclidIter η t ≤ Real.sqrt (1 / (T : ℝ))) := by
  intro η
  have hpair : ∀ a b : ℝ, ⟪a, b⟫ ≤ ‖a‖ * ‖b‖ := fun a b => real_inner_le_norm a b
  have hsc : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      (1 : ℝ) / 2 * ‖b - a‖ ^ 2 ≤
        Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv
          (fun z : ℝ => ‖z‖ ^ 2 / 2) id a b := by
    intro a _ b _
    rw [Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv_sq_norm_half, norm_sub_rev a b]
    exact le_of_eq (by ring)
  have hB : Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv
      (fun z : ℝ => ‖z‖ ^ 2 / 2) id (0 : ℝ) (mdEuclidIter η 0) ≤ 1 / 2 := by
    rw [Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv_sq_norm_half]
    simp only [mdEuclidIter, zero_sub, norm_neg, norm_one, one_pow]
    linarith
  have hsub : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a + ⟪(1 : ℝ), b - a⟫ ≤ b := by
    intro a _ b _
    simp only [RCLike.inner_apply, conj_trivial]
    linarith
  have hη_pos : 0 < η := by
    dsimp only [η]
    positivity
  have havg := mirrorDescent_avg_sub_le_tuned (convex_Icc 0 1) zero_lt_one zero_lt_one
    hpair hsc id (fun _ => (1 : ℝ)) (mdEuclidIter η) hT ⟨zero_le_one, le_rfl⟩
    (fun _ _ => isOMDStep_proj01) hsub (fun _ _ => norm_nonneg _)
    (fun _ _ => by simp) ⟨le_rfl, zero_le_one⟩ hB
  have hwt := mirrorDescent_weightedAvg_sub_le (convex_Icc 0 1) zero_lt_one hpair hsc
    id (fun _ => (1 : ℝ)) (fun _ => η) (mdEuclidIter η) hT (fun _ _ => hη_pos)
    ⟨zero_le_one, le_rfl⟩ (fun _ _ => isOMDStep_proj01) hsub ⟨le_rfl, zero_le_one⟩ hB
  have hbest := exists_mirrorDescent_sub_le_tuned zero_lt_one zero_lt_one
    hpair hsc id (fun _ => (1 : ℝ)) (mdEuclidIter η) hT ⟨zero_le_one, le_rfl⟩
    (fun _ _ => isOMDStep_proj01) hsub (fun _ _ => norm_nonneg _)
    (fun _ _ => by simp) ⟨le_rfl, zero_le_one⟩ hB
  simp only [id, sub_zero, one_mul, norm_one, one_pow, mul_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at havg hwt hbest
  refine ⟨?_, hwt, ?_⟩
  · refine havg.trans_eq ?_
    congr 1
    ring
  · rcases hbest with ⟨t, ht, htb⟩
    refine ⟨t, ht, htb.trans_eq ?_⟩
    congr 1
    ring

private noncomputable def linSimplexObj (p : Vec2) : ℝ := p 0 + 3 * p 1
private noncomputable def linSimplexGrad (_ : Vec2) : Vec2 := WithLp.toLp 2 ![1, 3]
private noncomputable def simplexE0 : Vec2 := WithLp.toLp 2 ![1, 0]

private theorem simplexE0_mem : simplexE0 ∈ euclidSimplex (Fin 2) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [simplexE0]
  · simp [Fin.sum_univ_two, simplexE0]

/-- **Entropic Mirror Descent (Exponentiated Gradient)** on `euclidSimplex (Fin 2)` for
`f(p) = p 0 + 3 * p 1` (`G = 3`): verifies exact KL divergence `log 2`, Pinsker `ℓ¹` strong
convexity (`1 / 2 ≤ log 2`), OMD step optimality, `O(3 √(2 log 2 / T))` convergence, and a
negative simplex-membership witness. -/
example (T : ℕ) (hT : 0 < T) :
    let η := Real.sqrt (2 * Real.log (Fintype.card (Fin 2))) / (3 * Real.sqrt (T : ℝ))
    linSimplexObj (vecAvg (entropicMDIterate linSimplexGrad η) T) - 1 ≤
        3 * Real.sqrt (2 * Real.log 2 / (T : ℝ)) ∧
      Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv euclidNegEntropy gradEuclidNegEntropy
          simplexE0 (uniformEuclidSimplex (Fin 2)) = Real.log 2 ∧
      (1 / 2 : ℝ) ≤ Real.log 2 ∧
      WithLp.toLp 2 ![-1, 2] ∉ euclidSimplex (Fin 2) := by
  intro η
  have hsub : ∀ a ∈ euclidSimplex (Fin 2), ∀ b ∈ euclidSimplex (Fin 2),
      linSimplexObj a + ⟪linSimplexGrad a, b - a⟫ ≤ linSimplexObj b := by
    intro a _ b _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp only [linSimplexObj, linSimplexGrad, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  have hgrad : ∀ x ∈ euclidSimplex (Fin 2), ∀ i : Fin 2, |linSimplexGrad x i| ≤ 3 := by
    intro _ _ i
    fin_cases i <;> simp [linSimplexGrad]
  have hent := entropicMirrorDescent_avg_sub_le_tuned (ι := Fin 2)
    (by norm_num : (0 : ℝ) < 3) linSimplexObj linSimplexGrad hsub hgrad simplexE0_mem hT
  have hkl : Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv euclidNegEntropy
      gradEuclidNegEntropy simplexE0 (uniformEuclidSimplex (Fin 2)) = Real.log 2 := by
    rw [bregmanDiv_euclidNegEntropy_eq_kl simplexE0_mem uniformEuclidSimplex_mem_pos,
      Fin.sum_univ_two]
    simp only [simplexE0, uniformEuclidSimplex, Fintype.card_fin, Nat.cast_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, div_inv_eq_mul]
  have hpinsker := bregmanDiv_euclidNegEntropy_ge_half_l1_sq simplexE0_mem
    uniformEuclidSimplex_mem_pos
  rw [hkl, Fin.sum_univ_two] at hpinsker
  simp only [uniformEuclidSimplex, simplexE0, Fintype.card_fin, Nat.cast_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hpinsker
  norm_num at hpinsker
  refine ⟨?_, hkl, hpinsker, ?_⟩
  · have hf0 : linSimplexObj simplexE0 = 1 := by simp [linSimplexObj, simplexE0]
    rw [hf0] at hent
    dsimp only [η]
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using hent
  · intro hmem
    have h0 := hmem.1 0
    simp only [Matrix.cons_val_zero] at h0
    linarith

/-! ### Plotkin–Shmoys–Tardos LP feasibility with non-trivial extreme-point oracles -/

private def pstCoverC : Fin 2 → ℝ → ℝ
  | 0, x => 2 * x
  | 1, x => 2 * (1 - x)

private def pstFeasA : Fin 2 → ℝ → ℝ
  | 0, x => 2 * x - 1
  | 1, x => 1 - 2 * x

private noncomputable def pstInfeasA : Fin 2 → ℝ → ℝ
  | 0, x => x - 3 / 4
  | 1, x => 1 / 4 - x

private noncomputable def pstVertexOracle (p : Fin 2 → ℝ) : Option ℝ :=
  if p 1 ≤ p 0 then some 1 else some 0

private noncomputable def pstInfeasOracle (p : Fin 2 → ℝ) : Option ℝ :=
  if 0 ≤ p 0 * (1 / 4) + p 1 * (-3 / 4) then some 1
  else if 0 ≤ p 0 * (-3 / 4) + p 1 * (1 / 4) then some 0
  else none

private theorem concaveOn_pstFeasA (i : Fin 2) : ConcaveOn ℝ (Icc (0 : ℝ) 1) (pstFeasA i) := by
  refine ⟨convex_Icc 0 1, fun u _ v _ α β _ _ hαβ => ?_⟩
  fin_cases i
  · simp only [pstFeasA, smul_eq_mul]
    nlinarith
  · simp only [pstFeasA, smul_eq_mul]
    nlinarith

private theorem concaveOn_pstInfeasA (i : Fin 2) : ConcaveOn ℝ (Icc (0 : ℝ) 1) (pstInfeasA i) := by
  refine ⟨convex_Icc 0 1, fun u _ v _ α β _ _ hαβ => ?_⟩
  fin_cases i
  · simp only [pstInfeasA, smul_eq_mul]
    nlinarith
  · simp only [pstInfeasA, smul_eq_mul]
    nlinarith

/-- **Plotkin–Shmoys–Tardos adaptive dichotomy (feasible branch)**: with extreme-point oracle
returning only `0` or `1` (neither of which satisfies both `2 x - 1 ≥ 0` and `1 - 2 x ≥ 0`),
`pstAdaptiveRun` over `T = ⌈8 * log 2 / ε²⌉₊` rounds returns `approxFeasible x̄` with
`x̄ ∈ [0, 1]` and `|2 * x̄ - 1| ≤ ε`. -/
example {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 2) :
    let T := ⌈8 * 1 * 1 * Real.log (Fintype.card (Fin 2)) / ε ^ 2⌉₊
    match pstAdaptiveRun pstFeasA 1 (ε / (4 * 1)) pstVertexOracle T with
    | PSTOutcome.approxFeasible xbar => xbar ∈ Icc (0 : ℝ) 1 ∧ ∀ i : Fin 2, -ε ≤ pstFeasA i xbar
    | PSTOutcome.infeasible _ => False := by
  intro T
  have hspec := pstAdaptiveRun_spec (P := Icc (0 : ℝ) 1) (a := pstFeasA) (ℓ := 1) (ρ := 1) (ε := ε)
    (hm := le_rfl) concaveOn_pstFeasA zero_lt_one le_rfl hε (by linarith)
    pstVertexOracle
    (fun p x _ _ hopt => by
      dsimp only [pstVertexOracle] at hopt
      split_ifs at hopt with hle
      · injection hopt with hx
        subst hx
        refine ⟨⟨zero_le_one, le_rfl⟩, fun i => ?_, ?_⟩
        · fin_cases i <;> simp [pstFeasA] <;> norm_num
        · rw [Fin.sum_univ_two]
          simp only [pstFeasA]
          linarith
      · injection hopt with hx
        subst hx
        refine ⟨⟨le_rfl, zero_le_one⟩, fun i => ?_, ?_⟩
        · fin_cases i <;> simp [pstFeasA]
        · rw [Fin.sum_univ_two]
          simp only [pstFeasA]
          linarith)
    (fun p _ _ hopt => by
      dsimp only [pstVertexOracle] at hopt
      split_ifs at hopt)
  dsimp only at hspec
  cases hrun : pstAdaptiveRun pstFeasA 1 (ε / (4 * 1)) pstVertexOracle T with
  | approxFeasible xbar =>
    rw [hrun] at hspec
    exact hspec
  | infeasible p =>
    rw [hrun] at hspec
    exact hspec.2.2 ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun i => by
      fin_cases i <;> simp [pstFeasA]⟩

/-- **Plotkin–Shmoys–Tardos adaptive dichotomy (infeasible branch)**: on the infeasible system
`x ≥ 3 / 4 ∧ x ≤ 1 / 4` over `[0, 1]` with `ε = 1 / 5`, `pstAdaptiveRun` returns `infeasible p`
certifying `¬ ∃ x ∈ [0, 1], ∀ i, 0 ≤ pstInfeasA i x`. -/
example :
    let T := ⌈8 * 1 * 1 * Real.log (Fintype.card (Fin 2)) / (1 / 5 : ℝ) ^ 2⌉₊
    match pstAdaptiveRun pstInfeasA 1 ((1 / 5 : ℝ) / (4 * 1)) pstInfeasOracle T with
    | PSTOutcome.approxFeasible _ => False
    | PSTOutcome.infeasible p =>
        (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ¬ ∃ x ∈ Icc (0 : ℝ) 1, ∀ i, 0 ≤ pstInfeasA i x := by
  intro T
  have hspec := pstAdaptiveRun_spec (P := Icc (0 : ℝ) 1) (a := pstInfeasA) (ℓ := 1) (ρ := 1)
    (ε := 1 / 5) (hm := le_rfl) concaveOn_pstInfeasA zero_lt_one le_rfl
    (by norm_num) (by norm_num) pstInfeasOracle
    (fun p x _ _ hopt => by
      dsimp only [pstInfeasOracle] at hopt
      split_ifs at hopt with h1 h2
      · injection hopt with hx
        subst hx
        refine ⟨⟨zero_le_one, le_rfl⟩, fun i => ?_, ?_⟩
        · fin_cases i <;> simp [pstInfeasA] <;> norm_num
        · rw [Fin.sum_univ_two]
          simp only [pstInfeasA]
          linarith
      · injection hopt with hx
        subst hx
        refine ⟨⟨le_rfl, zero_le_one⟩, fun i => ?_, ?_⟩
        · fin_cases i <;> simp [pstInfeasA] <;> norm_num
        · rw [Fin.sum_univ_two]
          simp only [pstInfeasA]
          linarith)
    (fun p _ _ hopt x hx => by
      dsimp only [pstInfeasOracle] at hopt
      split_ifs at hopt with h1 h2
      rw [Fin.sum_univ_two]
      simp only [pstInfeasA]
      have hlt1 : p 0 * (1 / 4) + p 1 * (-3 / 4) < 0 := not_le.mp h1
      have hlt2 : p 0 * (-3 / 4) + p 1 * (1 / 4) < 0 := not_le.mp h2
      have hlin : p 0 * (x - 3 / 4) + p 1 * (1 / 4 - x) =
          x * (p 0 * (1 / 4) + p 1 * (-3 / 4)) +
            (1 - x) * (p 0 * (-3 / 4) + p 1 * (1 / 4)) := by ring
      rw [hlin]
      rcases hx.1.eq_or_lt with h0 | hpos
      · rw [← h0]
        linarith
      · nlinarith [hx.2])
  dsimp only at hspec
  cases hrun : pstAdaptiveRun pstInfeasA 1 ((1 / 5 : ℝ) / (4 * 1)) pstInfeasOracle T with
  | infeasible p =>
    rw [hrun] at hspec
    exact hspec
  | approxFeasible xbar =>
    rw [hrun] at hspec
    have h0 := hspec.2 0
    have h1 := hspec.2 1
    simp only [pstInfeasA] at h0 h1
    linarith

/-- **Fractional Covering LP (`pst_covering_lp`) and Fractional Packing LP (`pst_packing_lp`)**
in `O(ρ log m / ε²)` rounds (linear in `ρ = 2`) for constraints `2 x` and `2 (1 - x)` with unit
targets `b i = 1` over `[0, 1]`. -/
example {ε : ℝ} {T : ℕ} (hε : 0 < ε) (hε' : ε ≤ 1) (hT0 : 0 < T)
    (hTcov : 8 * 2 * Real.log (Fintype.card (Fin 2)) ≤ ε ^ 2 * (T : ℝ))
    (hTpack : 16 * 2 * Real.log (Fintype.card (Fin 2)) ≤ ε ^ 2 * (T : ℝ)) :
    let xCov : ℕ → ℝ := fun _ => 1 / 2
    (vecAvg xCov T ∈ Icc (0 : ℝ) 1 ∧
        ∀ i : Fin 2, (1 - ε) * 1 ≤ pstCoverC i (vecAvg xCov T)) ∧
      (vecAvg xCov T ∈ Icc (0 : ℝ) 1 ∧
        ∀ i : Fin 2, pstCoverC i (vecAvg xCov T) ≤ (1 + ε) * 1) := by
  intro xCov
  have hconc : ∀ i : Fin 2, ConcaveOn ℝ (Icc (0 : ℝ) 1) (pstCoverC i) := fun i =>
    ⟨convex_Icc 0 1, fun u _ v _ α β _ _ hαβ => by
      fin_cases i <;> simp only [pstCoverC, smul_eq_mul] <;> nlinarith⟩
  have hconv : ∀ i : Fin 2, ConvexOn ℝ (Icc (0 : ℝ) 1) (pstCoverC i) := fun i =>
    ⟨convex_Icc 0 1, fun u _ v _ α β _ _ hαβ => by
      fin_cases i <;> simp only [pstCoverC, smul_eq_mul] <;> nlinarith⟩
  have hcov := pst_covering_lp (P := Icc (0 : ℝ) 1) (c := pstCoverC) (b := fun _ => (1 : ℝ))
    (x := xCov) (ρ := 2) (ε := ε) (T := T) (convex_Icc 0 1) hconc (fun _ => zero_lt_one)
    (by norm_num) hε hε' hT0 hTcov (fun _ _ => ⟨by norm_num, by norm_num⟩)
    (fun _ _ i => by
      fin_cases i
      · simp [pstCoverC, xCov]
      · simp only [pstCoverC, xCov]
        norm_num)
    (fun _ _ i => by
      fin_cases i
      · simp only [pstCoverC, xCov]
        norm_num
      · simp only [pstCoverC, xCov]
        norm_num)
    (fun _ _ => by
      rw [Fin.sum_univ_two]
      simp only [pstCoverC, xCov]
      norm_num)
  have hpack := pst_packing_lp (P := Icc (0 : ℝ) 1) (c := pstCoverC) (b := fun _ => (1 : ℝ))
    (x := xCov) (ρ := 2) (ε := ε) (T := T) (convex_Icc 0 1) hconv (fun _ => zero_lt_one)
    (by norm_num) hε hε' hT0 hTpack (fun _ _ => ⟨by norm_num, by norm_num⟩)
    (fun _ _ i => by
      fin_cases i
      · simp [pstCoverC, xCov]
      · simp only [pstCoverC, xCov]
        norm_num)
    (fun _ _ i => by
      fin_cases i
      · simp only [pstCoverC, xCov]
        norm_num
      · simp only [pstCoverC, xCov]
        norm_num)
    (fun _ _ => by
      rw [Fin.sum_univ_two]
      simp only [pstCoverC, xCov]
      norm_num)
  exact ⟨hcov, hpack⟩

/-- Boundary checks for weakened hypotheses: `m = 0` in `sum_Ico_fwHarmonicStep_mul_gap_le`
(without `hC0`, `u`, or `hmin`), `B = 0` in `mirrorDescent_avg_sub_le_tuned`, and the singleton
simplex `Fin 1` in `entropicMirrorDescent_avg_sub_le_tuned`. -/
example (T : ℕ) (hT : 0 < T) :
    (∑ k ∈ Finset.Ico 0 (2 * 0),
        fwHarmonicStep k *
          fwDualityGap fwGrad (fwIterate fwLMO fwHarmonicStep 2 k)
            (fwLMO (fwIterate fwLMO fwHarmonicStep 2 k)) ≤
        4 * (1 * 2 ^ 2) / ((0 : ℕ) + 2)) ∧
      (vecAvg (mdEuclidIter (Real.sqrt (2 * 1 * 0) / (1 * Real.sqrt (T : ℝ)))) T - 1 ≤
        1 * Real.sqrt (2 * 0 / (1 * (T : ℝ)))) ∧
      (let η := Real.sqrt (2 * Real.log (Fintype.card (Fin 1))) / (1 * Real.sqrt (T : ℝ))
       (vecAvg (entropicMDIterate (fun _ : EuclideanSpace ℝ (Fin 1) => WithLp.toLp 2 ![1]) η) T) 0 -
         (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0 ≤
         1 * Real.sqrt (2 * Real.log (Fintype.card (Fin 1)) / (T : ℝ))) := by
  have hK : Convex ℝ (Icc (0 : ℝ) 2) := convex_Icc 0 2
  have hD : ∀ x ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) 2, ‖x - y‖ ≤ 2 := fun x hx y hy => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hC : HasCurvatureBound (Icc (0 : ℝ) 2) fwObj fwGrad (1 * 2 ^ 2) :=
    hasCurvatureBound_of_isLSmoothOn_diam hK zero_le_one fwObj_smooth hD
  refine ⟨sum_Ico_fwHarmonicStep_mul_gap_le hK hC fwObj_convex ⟨by norm_num, le_rfl⟩
      (fun k => fwLMO_exact _) 0, ?_, ?_⟩
  · exact mirrorDescent_avg_sub_le_tuned (convex_Icc 0 1) zero_lt_one zero_lt_one
      (fun a b : ℝ => real_inner_le_norm a b)
      (fun a _ b _ => by
        rw [Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv_sq_norm_half, norm_sub_rev a b]
        exact le_of_eq (by ring))
      id (fun _ => (1 : ℝ)) (mdEuclidIter _) hT ⟨zero_le_one, le_rfl⟩
      (fun _ _ => isOMDStep_proj01)
      (fun a _ b _ => by
        simp only [id, RCLike.inner_apply, conj_trivial]
        linarith)
      (fun _ _ => norm_nonneg _) (fun _ _ => by simp) ⟨zero_le_one, le_rfl⟩
      (by
        rw [Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv_sq_norm_half]
        simp [mdEuclidIter])
  · exact entropicMirrorDescent_avg_sub_le_tuned (ι := Fin 1) zero_lt_one
      (fun p => p 0) (fun _ => WithLp.toLp 2 ![1])
      (fun a _ b _ => by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero]
        linarith)
      (fun _ _ i => by
        fin_cases i
        simp)
      ⟨fun i => by fin_cases i; simp, by simp⟩ hT

end CslibFrontierTests.Algorithms.Optimization.FirstOrder
