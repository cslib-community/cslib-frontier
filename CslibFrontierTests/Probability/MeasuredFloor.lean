/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests for the measured noise-floor test)

import CslibFrontier.Probability.Distinguishing.MeasuredFloor

/-!
# A measured noise floor: an instance

Two samples per trace with noise covariance `K = [[2, 1], [1, 2]]` (eigenvalues `1` and `3`), the
same on the test bench and in the attack. The floor test asks for `σ² = 1` with margin `q = 3` on
`4` noise-only records, so noise below the floor passes with probability at most
`(3 e⁻²)² ≤ 1/4`. With `25` attack traces whose means differ by at most `1/10` per trace, every
event of the released record has advantage at most `1/4`.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp Set

namespace Cslib.Probability.MeasuredFloorTest

/-- Four records with sample second-moment matrix `16 I` pass the test at `q = 3`, `σ² = 1`
(threshold `12 I`). -/
example : ![![4, 0], ![0, 4], 0, 0] ∈ floorAccept (m := 4) (d := 2) 3 1 := by
  rw [mem_floorAccept]
  intro v
  simp [Fin.sum_univ_succ, dotProduct]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Records that vanish along the second coordinate fail the test, whatever their size along the
first: the direction `v = (0, 1)` sees no noise. -/
example : ![![4, 0], 0, 0, 0] ∉ floorAccept (m := 4) (d := 2) 3 1 := by
  rw [mem_floorAccept]
  intro h
  have := h ![0, 1]
  norm_num [Fin.sum_univ_succ, dotProduct] at this

/-- Four noise-only test records gate `25` attack traces: advantage at most `1/4`. -/
example {s₀ s₁ : Fin 25 → Fin 2 → ℝ} (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ (1 / 10) ^ 2)
    (B : Set ((Fin 4 → Fin 2 → ℝ) × (Fin 25 → Fin 2 → ℝ))) :
    |((Measure.pi fun _ : Fin 4 => (multivariateGaussian 0 !![2, 1; 1, 2]).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) !![2, 1; 1, 2]).map ofLp)).real
          (B ∩ floorAccept 3 1 ×ˢ univ) -
        ((Measure.pi fun _ : Fin 4 => (multivariateGaussian 0 !![2, 1; 1, 2]).map ofLp).prod
          (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) !![2, 1; 1, 2]).map ofLp)).real
          (B ∩ floorAccept 3 1 ×ˢ univ)| ≤
      1 / 4 := by
  -- `K - I` is the outer product of `(1, 1)` with itself.
  have hK : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    have h : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) =
        vecMulVec ![1, 1] (star ![1, 1]) + 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [vecMulVec]
    rw [h]
    exact (posSemidef_vecMulVec_self_star _).add PosSemidef.one
  -- `3 e⁻² ≤ 1/2`, from `e ≥ 1 + 1 + 1/2`.
  have he : 3 * Real.exp (1 - 3) ≤ 1 / 2 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (x := 1) zero_le_one
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [show (1 : ℝ) - 3 = -2 by norm_num, Real.exp_neg, h2, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    nlinarith
  refine (abs_measureReal_floorAccept_prod_sub_le hK (fun _ => by rw [sub_self]; exact .zero)
    (by norm_num) one_pos hs B).trans (max_le ?_ ?_)
  · rw [show ((25 : ℕ) : ℝ) * (1 / 10) ^ 2 / (4 * 1) = (1 / 4) ^ 2 by norm_num]
    exact (Real.sqrt_sq (by norm_num)).le
  · have h0 : 0 ≤ 3 * Real.exp (1 - 3) := by positivity
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt h0]
    calc (3 * Real.exp (1 - 3)) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ h0 he 2
      _ = 1 / 4 := by norm_num

end Cslib.Probability.MeasuredFloorTest
