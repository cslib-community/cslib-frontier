/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.MarkovBrothersHigher.Algebra
public import CslibFrontier.Foundations.Analysis.MarkovBrothersHigher.Interlacing
import Mathlib.Tactic.NormNum

/-!
# Higher-order Markov brothers' inequality: checked client instances

An ordinary `module` client exercising the public theorems of
`CslibFrontier.Foundations.Analysis.MarkovBrothersHigher.Interlacing` and
`CslibFrontier.Foundations.Analysis.MarkovBrothersHigher.Algebra` on concrete polynomials and
parameters to witness non-vacuity of their hypotheses:

* `T_3''(X) = 24 X` has its unique root at `γ 0 = 0 ∈ (-1, 1)`, so
  `abs_eval_iterate_derivative_le_outer` applies at `d = 3`, `k = 1`, `p = X ^ 3`, `x = 1 / 2`.
* `abs_eval_iterate_derivative_le_at_extrema` and `abs_eval_iterate_derivative_self_le` apply on
  `p = X ^ 3` and `p = X ^ 2`.
* `interior_markov_algebra_bound` applies at the minimal valid pair `d = 5`, `k = 2`.
-/

public section

namespace CslibFrontierTests.MarkovBrothersHigher

open Polynomial Real
open Cslib.Analysis.MarkovBrothersHigher

private theorem abs_eval_X_pow_le_one {n : ℕ} (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |(X ^ n : ℝ[X]).eval y| ≤ 1 := by
  rw [eval_pow, eval_X, abs_pow]
  exact pow_le_one₀ (abs_nonneg y) (abs_le.mpr hy)

private theorem T_three_deriv2_eval_zero :
    (derivative^[2] (Chebyshev.T ℝ 3)).eval 0 = 0 := by
  have hT3 : Chebyshev.T ℝ 3 = 4 * X ^ 3 - 3 * X := by
    have h := Chebyshev.T_add_two ℝ (1 : ℤ)
    have hT2 : Chebyshev.T ℝ 2 = 2 * X ^ 2 - 1 := by
      simpa using Chebyshev.T_two ℝ
    norm_num at h
    rw [h, hT2]
    ring
  rw [hT3]
  simp [Function.iterate_succ_apply', derivative_pow]

/-- Checked instance of `abs_eval_iterate_derivative_le_outer` at `d = 3`, `k = 1`, `p = X ^ 3`,
`γ = ![0]`, `x = 1 / 2 ∈ [0, 1]`. -/
theorem outer_X_cube_half : |(derivative^[1] (X ^ 3 : ℝ[X])).eval (1 / 2)| ≤
    (derivative^[1] (Chebyshev.T ℝ 3)).eval 1 :=
  abs_eval_iterate_derivative_le_outer (d := 3) (k := 1) le_rfl (by omega)
    (by simp) abs_eval_X_pow_le_one
    (γ := fun _ : Fin 1 ↦ (0 : ℝ))
    (fun i j h ↦ absurd h (by omega))
    (fun _ ↦ by norm_num)
    (fun _ ↦ T_three_deriv2_eval_zero)
    (by norm_num) (by norm_num)

/-- Checked instance of `abs_eval_iterate_derivative_le_at_extrema` at `d = 3`, `k = 1`,
`p = X ^ 3`. -/
theorem extrema_X_cube_one : |(derivative^[1] (X ^ 3 : ℝ[X])).eval 1| ≤
    (derivative^[1] (Chebyshev.T ℝ 3)).eval 1 :=
  (abs_eval_iterate_derivative_le_at_extrema (d := 3) (k := 1) (by omega)
    (by simp) abs_eval_X_pow_le_one).1

/-- Checked instance of `abs_eval_iterate_derivative_self_le` at `d = 2`, `p = X ^ 2`. -/
theorem self_X_sq (x : ℝ) : |(derivative^[2] (X ^ 2 : ℝ[X])).eval x| ≤
    (derivative^[2] (Chebyshev.T ℝ 2)).eval 1 :=
  abs_eval_iterate_derivative_self_le (d := 2) (by simp) abs_eval_X_pow_le_one x

/-- Checked instance of `interior_markov_algebra_bound` at the minimal pair `d = 5`, `k = 2`. -/
theorem interior_algebra_five_two :
    let R : ℝ := √(((5 : ℝ) + 2) / ((5 : ℝ) - 2))
    let b : ℝ := (2 : ℝ) / √((5 : ℝ) ^ 2 - (2 : ℝ) ^ 2)
    let s : ℝ := √((2 : ℝ) * ((2 : ℝ) + 1)) / (5 : ℝ)
    let sin_lb : ℝ := s * (1 - 5 / (4 * (5 : ℝ) ^ 2)) + √(1 - s ^ 2) * (3 / (2 * (5 : ℝ)))
    ((2 : ℕ).factorial : ℝ) * R ^ 5 / (b * sin_lb) ^ 2 ≤
      (derivative^[2] (Chebyshev.T ℝ 5)).eval 1 :=
  interior_markov_algebra_bound (d := 5) (k := 2) le_rfl (by omega)

end CslibFrontierTests.MarkovBrothersHigher
