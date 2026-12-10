/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests for the block-gated health test)

import CslibFrontier.Probability.Distinguishing.HealthTest
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A health test with block-gated release: an instance

One sample per trace (`d = 1`), noise variance `2` at the tap, the same in the test windows and in
the attack. Each block starts with a window of `92` noise-only samples, tested against the floor
`σ² = 1` with margin `q = 2`: noise below the floor passes a window with probability at most
`β = (2 e⁻¹)^46 ≤ 2⁻²⁰`. Each block then leaks `4` traces whose means differ by at most `2⁻¹⁰`, so
`ε = 2⁻¹⁰`, and `16` blocks have advantage at most `16 · 2⁻¹⁰ = 1/64`.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp Set Real

namespace Cslib.Probability.HealthTestTest

/-- Ninety-two samples per window give `β ≤ 2⁻²⁰` at margin `q = 2`. -/
theorem sqrt_two_mul_exp_pow_le : √(2 * exp (1 - 2)) ^ 92 ≤ (1 / 2) ^ 20 := by
  have h0 : 0 ≤ 2 * exp (1 - 2) := by positivity
  have he : 2 * exp (1 - 2) ≤ 2 / 2.7182818 := by
    rw [show (1 : ℝ) - 2 = -1 by norm_num, exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith [Real.exp_one_gt_d9])
  rw [show (92 : ℕ) = 2 * 46 from rfl, pow_mul, sq_sqrt h0]
  exact (pow_le_pow_left₀ h0 he 46).trans (by norm_num)

/-- Sixteen health-tested blocks of four traces: advantage at most `1/64`. -/
example {s₀ s₁ : Fin 16 → Fin 4 → Fin 1 → ℝ}
    (hs : ∀ i j, ∑ k, (s₀ i j k - s₁ i j k) ^ 2 ≤ (1 / 1024) ^ 2)
    (E : Set (Fin 16 → (Fin 92 → Fin 1 → ℝ) × ((Fin 4 → Fin 1 → ℝ) ⊕ Unit))) :
    |(Measure.pi fun i =>
          ((Measure.pi fun _ : Fin 92 => (multivariateGaussian 0 !![2]).map ofLp).prod
            (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ i j)) !![2]).map ofLp)).map
            (gate (floorAccept 2 1))).real E -
        (Measure.pi fun i =>
          ((Measure.pi fun _ : Fin 92 => (multivariateGaussian 0 !![2]).map ofLp).prod
            (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ i j)) !![2]).map ofLp)).map
            (gate (floorAccept 2 1))).real E| ≤
      1 / 64 := by
  have hK : (!![2] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
    have h : (!![2] : Matrix (Fin 1) (Fin 1) ℝ) = (2 : ℝ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [h]
    exact PosSemidef.one.smul (by norm_num)
  refine (abs_measureReal_pi_map_gate_floorAccept_sub_le (fun _ => hK)
    (fun _ _ => by rw [sub_self]; exact .zero) one_le_two one_pos hs E).trans ?_
  have hε : √((4 : ℕ) * (1 / 1024) ^ 2 / (4 * 1)) = 1 / 1024 := by
    rw [show ((4 : ℕ) : ℝ) * (1 / 1024) ^ 2 / (4 * 1) = (1 / 1024) ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  rw [hε, max_eq_left (sqrt_two_mul_exp_pow_le.trans (by norm_num))]
  norm_num

end Cslib.Probability.HealthTestTest
