/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.BernoulliMatrix
import Mathlib.Tactic.NormNum

/-!
# Tests for Bernoulli Distributions on `ZMod 2` and Random Binary Matrices

Concrete witness checks for `BernoulliMatrix` under a strict `module` import.
-/

namespace CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.BernoulliMatrix

open Cslib.Circuits.Linear.MatroidGirthLB

/-- `zmodSign`, `one_sub_two_mul_pow_le_exp`, and `bernoulliDist` expectations on `p = 1 / 4`. -/
example :
    zmodSign 0 = 1 ∧ zmodSign ((1 : ZMod 2) + 1) = zmodSign 1 * zmodSign 1 ∧
      (1 - 2 * (1 / 4 : ℝ)) ^ 2 ≤ Real.exp (-2 * (1 / 4 : ℝ) * (2 : ℝ)) ∧
      (bernoulliDist (1 / 4 : ℝ) (by norm_num) (by norm_num)).expect
        (fun x => if x ≠ 0 then (1 : ℝ) else 0) = 1 / 4 ∧
      (bernoulliDist (1 / 4 : ℝ) (by norm_num) (by norm_num)).expect zmodSign = 1 / 2 := by
  refine ⟨by simp only [zmodSign, ↓reduceIte], zmodSign_add 1 1,
    one_sub_two_mul_pow_le_exp (by norm_num) 2,
    bernoulliDist_expect_ne_zero (1 / 4) (by norm_num) (by norm_num), ?_⟩
  rw [bernoulliDist_expect_zmodSign]; norm_num

/-- Fourier bias, tail bound, and point-mass bias on `b = ![1, 0]` and `p = 1 / 4`. -/
example :
    let b : Fin 2 → ZMod 2 := ![1, 0]
    (bernoulliVecDist 2 (1 / 4 : ℝ) (by norm_num) (by norm_num)).expect
        (fun r => zmodSign (dotProduct r b)) = (1 / 2 : ℝ) ∧
      (bernoulliVecDist 2 (1 / 4 : ℝ) (by norm_num) (by norm_num)).prob
        (fun r => dotProduct r b + 0 = 1) ≤ (3 / 4 : ℝ) ∧
      (bernoulliMatrixDist 2 2 (1 / 4 : ℝ) (by norm_num) (by norm_num)).expect
        (fun A => (matrixNNZ A : ℝ)) = 1 ∧
      (bernoulliMatrixDist 2 2 (1 / 4 : ℝ) (by norm_num) (by norm_num)).prob
        (fun A => (hammingWeight (A.mulVec b + 0) : ℝ) ≤ 1) ≤
          Real.exp (1 * Real.log 2 - 2 * ((1 - (1 - 2 * (1 / 4 : ℝ)) ^ hammingWeight b) / 2) / 2) ∧
      (bernoulliMatrixDist 2 2 (1 / 4 : ℝ) (by norm_num) (by norm_num)).prob
        (fun A => A.mulVec b + 0 = 0) ≤
          ((1 + (1 - 2 * (1 / 4 : ℝ)) ^ hammingWeight b) / 2) ^ 2 := by
  intro b
  have hwt : hammingWeight b = 1 := by rw [hammingWeight_eq_card_filter]; decide
  have h1 := bernoulliVecDist_expect_zmodSign_dotProduct (k := 2) (p := 1 / 4)
    (by norm_num) (by norm_num) b
  have h2 := bernoulliVecDist_prob_dotProduct_eq (k := 2) (p := 1 / 4)
    (by norm_num) (by norm_num) b 0 1
  rw [hwt] at h1 h2; norm_num at h1 h2
  refine ⟨h1, h2, by rw [bernoulliMatrixDist_expect_nnz]; norm_num,
    bernoulliMatrixDist_prob_weight_le (m := 2) (k := 2) (p := 1 / 4)
      (by norm_num) (by norm_num) b 0 1,
    bernoulliMatrixDist_prob_eq_vec (m := 2) (k := 2) (p := 1 / 4)
      (by norm_num) (by norm_num) b 0 0⟩

end CslibFrontierTests.Computability.Circuit.Linear.MatroidGirthLB.BernoulliMatrix
