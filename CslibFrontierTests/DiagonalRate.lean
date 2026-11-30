/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Foundations.Geometry.DiagonalRate

/-! Tests for the diagonal rate of points in a ball: the cube maximum in the plane, the width of a
degenerate base patch, the mean absolute deviation of `∑ |g_i|`, and the ball bound for one site
and for eight sites. -/

public section

namespace CslibFrontierTests.DiagonalRate

open Cslib.DiagonalRate ProbabilityTheory MeasureTheory Real Finset

-- In the plane, the largest inner product with the square `{-1, 1}²` and the origin is
-- `|g₀| + |g₁|`.
example (g : Fin 2 → ℝ) :
    (cube 2 1).sup' (cube_nonempty 2 1) (fun v => ∑ i, g i * v i) = |g 0| + |g 1| := by
  rw [sup'_cube zero_le_one, one_mul, Fin.sum_univ_two]

-- The cube of side `0` is the origin, of mean width `0`.
example (j : ℕ) : meanWidth ((cube j 0).image lift) = 0 := by
  rw [meanWidth_image_lift_cube le_rfl, zero_mul, mul_zero]

-- `∑_{i < 4} |g_i|` deviates from its mean `4 𝔼|G|` by at most `2` on average.
example : ∫ g, |∑ i, |g i| - 4 * ∫ x, |x| ∂gaussianReal 0 1| ∂gaussianPi 4 ≤ 2 := by
  have h := integral_abs_sum_abs_sub_le 4
  rw [show √((4 : ℕ) : ℝ) = 2 by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]] at h
  exact_mod_cast h

variable {Y E : Type*} [MetricSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq (WithLp 2 (Y × E))] {δ : Finset (WithLp 2 (Y × E)) → ℝ}

-- One site at distance at most `r` from the centre has diagonal rate at most `r`.
example (hδ : Axioms δ) (hE : ∀ k, Nonempty (EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E))
    (hY : ∀ a b : Y, ∃ γ : ℝ → Y, γ 0 = a ∧ γ (dist a b) = b ∧
      ∀ s ∈ Set.Icc 0 (dist a b), ∀ s' ∈ Set.Icc 0 (dist a b), dist (γ s) (γ s') = |s - s'|)
    {o a : Y} {r : ℝ} (ha : dist o a ≤ r) :
    δ {WithLp.toLp 2 (a, (0 : E))} ≤ r := by
  have h := hδ.le_of_dist_le hE hY (A := {a}) (by simpa using ha) (by simp)
  simpa using h

-- Eight sites in a ball of radius `r`: the bound `r (2 √(π log 8) + 1)`.
example (hδ : Axioms δ) (hE : ∀ k, Nonempty (EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E))
    (hY : ∀ a b : Y, ∃ γ : ℝ → Y, γ 0 = a ∧ γ (dist a b) = b ∧
      ∀ s ∈ Set.Icc 0 (dist a b), ∀ s' ∈ Set.Icc 0 (dist a b), dist (γ s) (γ s') = |s - s'|)
    {o : Y} {r : ℝ} {A : Finset Y} (hA : ∀ a ∈ A, dist o a ≤ r) (h8 : #A = 8) :
    δ (A.image fun a => WithLp.toLp 2 (a, (0 : E))) ≤ r * (2 * √(π * log 8) + 1) := by
  have h := hδ.le_of_dist_le hE hY hA (by omega)
  rwa [h8, Nat.cast_ofNat] at h

end CslibFrontierTests.DiagonalRate
