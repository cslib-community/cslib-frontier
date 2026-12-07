/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.InteriorEhlichZeller
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Interior Ehlich–Zeller Bound at Linear Grid Density

Ordinary-`module` client tests exercising `Polynomial.abs_eval_le_coarse_of_forall_nat` and
`Polynomial.abs_eval_le_two_mul_of_forall_nat_interior` on boundary (`d = 0, N = 0`), linear
(`d = 1, N = 10` and `N = 320`), and non-integer interior quadratic (`d = 2, N = 640, x₀ = 320.5`)
witnesses.
-/

namespace CslibFrontierTests.Foundations.Analysis.InteriorEhlichZeller

/-- Degenerate `d = 0, N = 0` boundary witness for both public bounds. -/
example : |(Polynomial.C (3 : ℝ)).eval (0 : ℝ)| ≤ 2 * (3 : ℝ) :=
  Polynomial.abs_eval_le_two_mul_of_forall_nat_interior (d := 0) (N := 0) (p := Polynomial.C 3)
    (x₀ := 0) (by simp) (by norm_num) (B := 3) (fun _ _ => by norm_num)
    ⟨by norm_num, by norm_num⟩

/-- Non-constant linear witness (`d = 1, N = 10`) at a non-integer point `x = 5 / 2` for
`Polynomial.abs_eval_le_coarse_of_forall_nat`. -/
example : |(Polynomial.X : Polynomial ℝ).eval (5 / 2 : ℝ)| ≤
    (1 + 1 : ℝ) * (5 / 2 : ℝ) ^ 1 * (10 : ℝ) := by
  simpa using Polynomial.abs_eval_le_coarse_of_forall_nat (d := 1) (N := 10) (p := Polynomial.X)
    (x := 5 / 2) (by simp) (by norm_num) (B := 10)
    (fun k hk => by
      simp only [Polynomial.eval_X, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      exact_mod_cast hk)
    ⟨by norm_num, by norm_num⟩

/-- Non-constant linear witness (`d = 1, N = 320, x₀ = 160`) for
`Polynomial.abs_eval_le_two_mul_of_forall_nat_interior`. -/
example : |(Polynomial.X : Polynomial ℝ).eval (160 : ℝ)| ≤ 2 * (320 : ℝ) :=
  Polynomial.abs_eval_le_two_mul_of_forall_nat_interior (d := 1) (N := 320)
    (p := Polynomial.X) (x₀ := 160) (by simp) (by norm_num) (B := 320)
    (fun k hk => by
      simp only [Polynomial.eval_X, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      exact_mod_cast hk)
    ⟨by norm_num, by norm_num⟩

/-- Non-integer interior quadratic witness (`d = 2, N = 640, x₀ = 641 / 2`) for
`Polynomial.abs_eval_le_two_mul_of_forall_nat_interior`, applying the bound to
`p(x) = x^2 - 640 * x` bounded by `320^2 = 102400` on `{0, …, 640}`. -/
example : |(Polynomial.X ^ 2 - Polynomial.C (640 : ℝ) * Polynomial.X).eval (641 / 2 : ℝ)| ≤
    2 * (102400 : ℝ) := by
  refine Polynomial.abs_eval_le_two_mul_of_forall_nat_interior (d := 2) (N := 640)
    (p := Polynomial.X ^ 2 - Polynomial.C 640 * Polynomial.X) (x₀ := 641 / 2) ?_ (by norm_num)
    (B := 102400) (fun k hk => ?_) ⟨by norm_num, by norm_num⟩
  · exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk640 : (k : ℝ) ≤ 640 := by exact_mod_cast hk
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((k : ℝ) - 320)]

end CslibFrontierTests.Foundations.Analysis.InteriorEhlichZeller
