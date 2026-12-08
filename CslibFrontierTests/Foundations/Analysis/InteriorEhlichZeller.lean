/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.CoppersmithRivlin
import CslibFrontier.Foundations.Analysis.InteriorEhlichZeller
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Interior Ehlich–Zeller, Coppersmith–Rivlin, and Interval Bernstein Bounds

Ordinary-`module` client tests exercising `Polynomial.abs_eval_le_coarse_of_forall_nat`,
`Polynomial.abs_eval_le_two_mul_of_forall_nat_interior`,
`Polynomial.sqrt_mul_abs_eval_derivative_le_Icc`,
`Polynomial.abs_eval_le_exp_coppersmith_rivlin`,
`Polynomial.abs_eval_le_eight_thirds_of_interior`, and
`Polynomial.mul_mul_sq_le_of_deriv_at_interior` on concrete and boundary witnesses.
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

/-- Interval Bernstein inequality on `[0, 2]` at midpoint `x = 1` for `X²`, plus degenerate `a = b`
boundary witness. -/
example :
    Real.sqrt ((1 - 0) * (2 - 1)) *
        |(Polynomial.derivative (Polynomial.X ^ 2 : Polynomial ℝ)).eval 1| ≤
      (2 : ℕ) * (4 : ℝ) ∧
    Real.sqrt ((1 - 1) * (1 - 1)) *
        |(Polynomial.derivative (Polynomial.X : Polynomial ℝ)).eval 1| ≤
      (1 : ℕ) * (1 : ℝ) := by
  refine ⟨Polynomial.sqrt_mul_abs_eval_derivative_le_Icc (n := 2) (a := 0) (b := 2) (M := 4)
    (by simp) (fun y hy => ?_) ⟨by norm_num, by norm_num⟩,
    Polynomial.sqrt_mul_abs_eval_derivative_le_Icc (n := 1) (a := 1) (b := 1) (M := 1)
    (by simp) (fun y hy => by
      have h1 : y = 1 := le_antisymm hy.2 hy.1
      simp [h1]) ⟨le_rfl, le_rfl⟩⟩
  simp only [Polynomial.eval_pow, Polynomial.eval_X, abs_of_nonneg (sq_nonneg y)]
  nlinarith [hy.1, hy.2]

/-- Coppersmith–Rivlin global bound on `[0, 225]` (`15 * q ≤ d`) and at the `d = n < 15 * q`
boundary (`d = 1, n = 1, q = 1, x = 1 / 2`) for `X`. -/
example :
    |(Polynomial.X : Polynomial ℝ).eval 100| ≤ Real.exp (120 * (1 : ℝ)) * 225 ∧
    |(Polynomial.X : Polynomial ℝ).eval (1 / 2 : ℝ)| ≤ Real.exp (120 * (1 : ℝ)) * 1 := by
  refine ⟨?_, ?_⟩
  · have h := Polynomial.abs_eval_le_exp_coppersmith_rivlin (q := 1) (d := 15) (n := 225)
      (p := Polynomial.X) (Polynomial.natDegree_X_le.trans (by norm_num))
      (by norm_num) (by norm_num) (B := 225) (fun j hj => by
        rw [Polynomial.eval_X, abs_of_nonneg (Nat.cast_nonneg j)]
        exact_mod_cast hj)
      (x := 100) ⟨by norm_num, by norm_num⟩
    simpa only [Nat.cast_one] using h
  · have h := Polynomial.abs_eval_le_exp_coppersmith_rivlin (q := 1) (d := 1) (n := 1)
      (p := Polynomial.X) Polynomial.natDegree_X_le
      (by norm_num) (by norm_num) (B := 1) (fun j hj => by
        rw [Polynomial.eval_X, abs_of_nonneg (Nat.cast_nonneg j)]
        exact_mod_cast hj)
      (x := 1 / 2) ⟨by norm_num, by norm_num⟩
    simpa only [Nat.cast_one] using h

/-- Generalized interior Ehlich–Zeller bound at the `k = 0` boundary, small `k = 1`, and the
`k = n` boundary. -/
example :
    |(Polynomial.C (1 : ℝ)).eval 0| ≤ (8 / 3 : ℝ) * 1 ∧
    |(Polynomial.X : Polynomial ℝ).eval (1 / 2 : ℝ)| ≤ (8 / 3 : ℝ) * 1_000_000 ∧
    |(Polynomial.C (1 : ℝ)).eval 1_000_000| ≤ (8 / 3 : ℝ) * 1 :=
  ⟨Polynomial.abs_eval_le_eight_thirds_of_interior (n := 0) (k := 0) (d := 0)
    (p := Polynomial.C 1) (by simp only [Polynomial.natDegree_C, le_refl])
    (by norm_num) (B := 1) (fun _ _ => by simp only [Polynomial.eval_C]; norm_num)
    (x₀ := 0) ⟨by norm_num, by norm_num⟩,
  Polynomial.abs_eval_le_eight_thirds_of_interior (n := 1_000_000) (k := 1) (d := 1)
    (p := Polynomial.X) Polynomial.natDegree_X_le
    (by norm_num) (B := 1_000_000) (fun j hj => by
      rw [Polynomial.eval_X, abs_of_nonneg (Nat.cast_nonneg j)]
      exact_mod_cast hj)
    (x₀ := 1 / 2) ⟨by norm_num, by norm_num⟩,
  Polynomial.abs_eval_le_eight_thirds_of_interior (n := 2_000_000) (k := 2_000_000) (d := 2_000)
    (p := Polynomial.C 1) (by simp only [Polynomial.natDegree_C]; norm_num)
    (by norm_num) (B := 1) (fun _ _ => by simp only [Polynomial.eval_C]; norm_num)
    (x₀ := 1_000_000) ⟨by norm_num, by norm_num⟩⟩

example : |(Polynomial.X : Polynomial ℝ).eval 2_000_000| ≤ (8 / 3 : ℝ) * 4_000_000 :=
  Polynomial.abs_eval_le_eight_thirds_of_interior (n := 4_000_000) (k := 2_000_000) (d := 1_000)
    (p := Polynomial.X) (Polynomial.natDegree_X_le.trans (by norm_num))
    (by norm_num) (B := 4_000_000) (fun j hj => by
      rw [Polynomial.eval_X, abs_of_nonneg (Nat.cast_nonneg j)]
      exact_mod_cast hj)
    (x₀ := 2_000_000) ⟨by norm_num, by norm_num⟩

/-- Interior derivative-degree inequality at `2 * k = n + 2` (`n = 2, k = 2`), boundary `n = 0`,
and boundary `δ = 0`. -/
example : (2 : ℝ) * (2 : ℝ) * (1 : ℝ) ^ 2 ≤ 6_000_000 * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 := by
  have h := Polynomial.mul_mul_sq_le_of_deriv_at_interior (n := 2) (k := 2) (d := 1)
    (p := Polynomial.X) Polynomial.natDegree_X_le
    (B := 2) (δ := 1) (ξ := 1) (by norm_num) (by norm_num)
    (fun j hj => by
      rw [Polynomial.eval_X, abs_of_nonneg (Nat.cast_nonneg j)]
      exact_mod_cast hj)
    ⟨by norm_num, by norm_num⟩
    (by simp only [Polynomial.derivative_X, Polynomial.eval_one, abs_one, le_refl])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

example : (0 : ℝ) * (1 : ℝ) * (1 : ℝ) ^ 2 ≤ 6_000_000 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 ∧
    (4 : ℝ) * (2 : ℝ) * (0 : ℝ) ^ 2 ≤ 6_000_000 * (1 : ℝ) ^ 2 * (0 : ℝ) ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h := Polynomial.mul_mul_sq_le_of_deriv_at_interior (n := 0) (k := 1) (d := 1)
      (p := Polynomial.X) Polynomial.natDegree_X_le
      (B := 1) (δ := 1) (ξ := 0) (by norm_num) (by norm_num)
      (fun j hj => by
        rw [Nat.le_zero.mp hj, Nat.cast_zero, Polynomial.eval_X, abs_zero]
        norm_num)
      ⟨by norm_num, by norm_num⟩
      (by simp only [Polynomial.derivative_X, Polynomial.eval_one, abs_one, le_refl])
    simpa only [Nat.cast_zero, Nat.cast_one] using h
  · have h := Polynomial.mul_mul_sq_le_of_deriv_at_interior (n := 4) (k := 2) (d := 0)
      (p := Polynomial.C 1) (by simp)
      (B := 1) (δ := 0) (ξ := 2) le_rfl (by norm_num)
      (fun _ _ => by simp) ⟨by norm_num, by norm_num⟩ (by simp)
    simpa only [Nat.cast_ofNat, Nat.cast_zero] using h

end CslibFrontierTests.Foundations.Analysis.InteriorEhlichZeller
