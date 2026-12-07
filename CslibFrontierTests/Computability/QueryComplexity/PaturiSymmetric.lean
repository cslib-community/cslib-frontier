/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.QueryComplexity.PaturiSymmetric
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.QueryComplexity.PaturiSymmetric`

Non-vacuous concrete and boundary witnesses covering symmetrization bridges, the Coppersmith–Rivlin
global bound, generalized interior Ehlich–Zeller, the univariate derivative lower-bound core,
`transitionParam` (including constant and threshold profiles), Paturi's lower/upper/two-sided
bounds, and `Cslib.threshold` / `Cslib.majority` specializations.
-/

namespace Cslib.QueryComplexity.PaturiSymmetricTests

open scoped NNReal
open Polynomial Real
open Cslib.BitString
open Cslib.QueryComplexity.PaturiSymmetric

/-! ### 1. Symmetrization bridges -/

example : approxDegree (1 / 2 : ℝ≥0) (Cslib.threshold 4 2) = 0 := by
  have hle := approxDegree_le_of_univariate_approx
    (f := Cslib.threshold 4 2) (a := fun k => decide (2 ≤ k))
    (fun _ => rfl) (D := 0) (ε := (1 / 2 : ℝ≥0)) (q := C (1 / 2 : ℝ))
    (by simp only [natDegree_C]; exact le_refl 0)
    (fun k _ => by
      simp only [eval_C]
      cases decide (2 ≤ k) <;> norm_num [bitVal])
  exact Nat.eq_zero_of_le_zero hle

example : ∃ q : ℝ[X], q.natDegree ≤ approxDegree (1 / 3 : ℝ≥0) (Cslib.threshold 4 2) ∧
    ∀ k : ℕ, k ≤ 4 → |q.eval (k : ℝ) - bitVal ℝ (decide (2 ≤ k))| ≤ ((1 / 3 : ℝ≥0) : ℝ) :=
  exists_univariate_approx_of_isSymmetric (f := Cslib.threshold 4 2)
    (a := fun k => decide (2 ≤ k)) (fun _ => rfl) (1 / 3 : ℝ≥0)

/-! ### 2. Coppersmith–Rivlin, generalized interior Ehlich–Zeller, and derivative core -/

example : |(X : ℝ[X]).eval 100| ≤ Real.exp (120 * (1 : ℝ)) * 225 := by
  have h := abs_eval_le_exp_coppersmith_rivlin (q := 1) (d := 15) (n := 225) (p := X)
    (natDegree_X_le.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (B := 225) (fun j hj => by
      rw [eval_X, abs_of_nonneg (Nat.cast_nonneg j)]
      exact_mod_cast hj)
    (x := 100) ⟨by norm_num, by norm_num⟩
  simpa only [Nat.cast_one] using h

example : |(C (1 : ℝ)).eval 2_000_000| ≤ (8 / 3 : ℝ) * 1 :=
  abs_eval_le_eight_thirds_of_interior (n := 4_000_000) (k := 2_000_000) (d := 2_000) (p := C 1)
    (by simp only [natDegree_C]; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (B := 1) (fun _ _ => by simp only [eval_C]; norm_num)
    (x₀ := 2_000_000) ⟨by norm_num, by norm_num⟩

example : |(X : ℝ[X]).eval 2_000_000| ≤ (8 / 3 : ℝ) * 4_000_000 :=
  abs_eval_le_eight_thirds_of_interior (n := 4_000_000) (k := 2_000_000) (d := 1_000) (p := X)
    (natDegree_X_le.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    (B := 4_000_000) (fun j hj => by
      rw [eval_X, abs_of_nonneg (Nat.cast_nonneg j)]
      exact_mod_cast hj)
    (x₀ := 2_000_000) ⟨by norm_num, by norm_num⟩

example : (4 : ℝ) * (2 : ℝ) * (1 : ℝ) ^ 2 ≤ 6_000_000 * (4 : ℝ) ^ 2 * (1 : ℝ) ^ 2 := by
  have h := mul_mul_sq_le_of_deriv_at_interior (n := 4) (k := 2) (d := 1) (p := X) natDegree_X_le
    (by norm_num) (by norm_num) (B := 4) (δ := 1) (ξ := 2) (by norm_num) (by norm_num)
    (fun j hj => by
      rw [eval_X, abs_of_nonneg (Nat.cast_nonneg j)]
      exact_mod_cast hj)
    ⟨by norm_num, by norm_num⟩
    (by simp only [derivative_X, eval_one, abs_one, le_refl])
  simpa only [Nat.cast_ofNat, Nat.cast_one] using h

/-! ### 3. Transition parameter and Paturi two-sided characterizations -/

example : transitionParam 10 (fun _ => false) = 0 := by
  simp [transitionParam]

example : transitionParam 10 (fun j => decide (3 ≤ j)) = 3 ∧
    2 * transitionParam 10 (fun j => decide (3 ≤ j)) ≤ 11 :=
  ⟨by rw [transitionParam_threshold (by norm_num) (by norm_num)]; norm_num,
    two_mul_transitionParam_le 10 _⟩

example : Real.sqrt (100 : ℝ) / 10000 ≤ (approxDegree (1 / 3) (Cslib.threshold 100 1) : ℝ) ∧
    (approxDegree (1 / 3) (Cslib.threshold 100 1) : ℝ) ≤ 20 * Real.sqrt (100 : ℝ) := by
  have h := approxDegree_threshold_tight (n := 100) (t := 1) (by norm_num) (by norm_num)
  have hmin : ((min 1 (100 - 1 + 1) : ℕ) : ℝ) = 1 := by norm_num
  rw [hmin, mul_one] at h
  exact h

example : Real.sqrt (100 : ℝ) / 10000 ≤ (approxDegree (1 / 3) (Cslib.threshold 100 100) : ℝ) ∧
    (approxDegree (1 / 3) (Cslib.threshold 100 100) : ℝ) ≤ 20 * Real.sqrt (100 : ℝ) := by
  have h := approxDegree_threshold_tight (n := 100) (t := 100) (by norm_num) (by norm_num)
  have hmin : ((min 100 (100 - 100 + 1) : ℕ) : ℝ) = 1 := by norm_num
  rw [hmin, mul_one] at h
  exact h

example : (1 : ℝ) ≤ (approxDegree (1 / 3) (Cslib.majority 20_000) : ℝ) ∧
    (approxDegree (1 / 3) (Cslib.majority 20_000) : ℝ) ≤ 400_000 := by
  have h := approxDegree_majority_tight (n := 20_000) (by norm_num)
  norm_num at h
  exact ⟨by exact_mod_cast h.left, by exact_mod_cast h.right⟩

example : ((1 - 2 * (1 / 4 : ℝ)) / (2500 * (1 + (1 / 4 : ℝ)))) *
      Real.sqrt ((10 : ℝ) * (transitionParam 10 (fun j => decide (3 ≤ j)) : ℝ)) ≤
      (approxDegree (1 / 4 : ℝ≥0) (Cslib.threshold 10 3) : ℝ) ∧
    (approxDegree (1 / 4 : ℝ≥0) (Cslib.threshold 10 3) : ℝ) ≤
      Real.sqrt (120 * (10 : ℝ) * (transitionParam 10 (fun j => decide (3 ≤ j)) : ℝ) /
        (1 / 4 : ℝ)) := by
  have h := paturi_approxDegree_tight (f := Cslib.threshold 10 3)
    (a := fun j => decide (3 ≤ j)) (fun _ => rfl) (ε := (1 / 4 : ℝ≥0))
    (by norm_num) (by norm_num)
  have hε : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  simpa only [hε, Nat.cast_ofNat] using h

end Cslib.QueryComplexity.PaturiSymmetricTests
