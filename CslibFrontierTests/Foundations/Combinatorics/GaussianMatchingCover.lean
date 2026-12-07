/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.GaussianMatchingCover
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.GaussianMatchingCover`

Concrete client witnesses exercising `IsVertexDisjointMatching` (both a valid matching and a
non-disjoint counterexample), `matchedVertices`, certified Gaussian tail/window bounds
(`phiBarOne_gt`, `phiBarOne_lt_half`, `centralGaussProb_ge_taylor`), the degenerate antipodal
`p = -x` boundary of `stdGaussian_pair_window_ge`, and concrete `2 × 2` PSD Gram factorization
(`exists_inner_eq_of_posSemidef`).
-/

namespace CslibFrontierTests.Foundations.Combinatorics.GaussianMatchingCover

open Cslib.GaussianMatchingCover
open scoped Matrix RealInnerProductSpace

/-- Valid vertex-disjoint matching on `Fin 4` alongside a counterexample sharing a vertex. -/
example :
    IsVertexDisjointMatching ({((0 : Fin 4), (1 : Fin 4)), (2, 3)} : Finset (Fin 4 × Fin 4)) ∧
    ¬ IsVertexDisjointMatching ({((0 : Fin 4), (1 : Fin 4)), (1, 2)} : Finset (Fin 4 × Fin 4)) ∧
    (matchedVertices ({((0 : Fin 4), (1 : Fin 4)), (2, 3)} : Finset (Fin 4 × Fin 4))).card = 4 := by
  refine ⟨?_, ?_, by decide⟩
  · unfold IsVertexDisjointMatching
    decide
  · unfold IsVertexDisjointMatching
    decide

/-- Non-trivial quantitative window bounds for `phiBarOne` and `centralGaussProb 1`. -/
example : (158655 : ℝ) / 1000000 < phiBarOne ∧ phiBarOne < 1 / 2 ∧
    (1 / 2 : ℝ) < centralGaussProb 1 := by
  refine ⟨phiBarOne_gt, phiBarOne_lt_half, ?_⟩
  have ht := centralGaussProb_ge_taylor (t := 1) zero_le_one
  have hs := sqrt_two_div_pi_gt
  nlinarith

/-- Antipodal boundary `p = -x` of `stdGaussian_pair_window_ge` in `ℝ¹`, where `‖p + x‖ = 0`. -/
example :
    let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (2 : ℝ))
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (-2 : ℝ))
    phiBarOne * centralGaussProb (1 / 1) ≤
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 1))).real
        {z | (1 : ℝ) ≤ ⟪p, z⟫ ∧ ⟪x, z⟫ ≤ -(1 : ℝ)} := by
  intro p x
  have hp : ‖p‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [p]
    norm_num
  have hx : ‖x‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x]
    norm_num
  have hpx : ‖p - x‖ ^ 2 = 16 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [p, x]
    norm_num
  exact stdGaussian_pair_window_ge p x (by linarith) zero_lt_one (by linarith) zero_lt_one
    (by linarith)

/-- Concrete `2 × 2` real PSD Gram matrix `![![2, 1], ![1, 2]]` factors into inner products. -/
example :
    ∃ y : Fin 2 → EuclideanSpace ℝ (Fin 2),
      ⟪y 0, y 0⟫ = 2 ∧ ⟪y 0, y 1⟫ = 1 ∧ ⟪y 1, y 1⟫ = 2 := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
  have hH : G.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    fin_cases i <;> fin_cases j <;> rfl
  have hpsd : ∀ c : Fin 2 → ℝ, 0 ≤ dotProduct c (G *ᵥ c) := fun c => by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, G, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (c 0 + c 1), sq_nonneg (c 0), sq_nonneg (c 1)]
  obtain ⟨y, hy⟩ := exists_inner_eq_of_posSemidef hH hpsd
  exact ⟨y, by simpa [G] using hy 0 0, by simpa [G] using hy 0 1, by simpa [G] using hy 1 1⟩

end CslibFrontierTests.Foundations.Combinatorics.GaussianMatchingCover
