/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Probability.RandomMatrix.WignerSemicircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for `Cslib.Probability.RandomMatrix.WignerSemicircle`

Strict-`module` client checks exercising the Wigner semicircle density, Catalan even moments and
vanishing odd moments, Stieltjes transform closed forms and bounds, semicircle CDF boundary and
bulk growth estimates, and classical semicircle quantiles.
-/

public section

namespace CslibFrontierTests.Probability.RandomMatrix.WignerSemicircle

open Cslib.Probability.RandomMatrix MeasureTheory Real

/-- Density boundary values at `±2`, exterior vanishing, peak at `0`, and bulk lower bound on
`[-1, 1]`. -/
theorem density_boundaries_and_bulk :
    wignerSemicircleDensity (-2) = 0 ∧
    wignerSemicircleDensity 2 = 0 ∧
    wignerSemicircleDensity 3 = 0 ∧
    wignerSemicircleDensity 0 = π⁻¹ ∧
    √3 / (2 * π) ≤ wignerSemicircleDensity (1 / 2) := by
  refine ⟨wignerSemicircleDensity_eq_zero (by norm_num),
    wignerSemicircleDensity_eq_zero (by norm_num),
    wignerSemicircleDensity_eq_zero (by norm_num), ?_, ?_⟩
  · have hsqrt : √(4 - (0 : ℝ) ^ 2) = 2 := by
      rw [show (4 : ℝ) - 0 ^ 2 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    simp only [wignerSemicircleDensity, abs_zero, show (0 : ℝ) ≤ 2 by norm_num, ↓reduceIte, hsqrt]
    field_simp [pi_ne_zero]
  · have hbulk := wignerSemicircleDensity_bulk_lower_bound (κ := 1) (x := 1 / 2)
      (by norm_num) (by norm_num)
    simpa [show (1 : ℝ) * (4 - 1) = 3 by norm_num] using hbulk

/-- First five even moments `1, 1, 2, 5, 14` (Catalan numbers `C_0` through `C_4`) and vanishing
odd moments `1, 3, 5` of `wignerSemicircleDensity`. -/
theorem catalan_and_odd_moments :
    (∫ x, wignerSemicircleDensity x) = 1 ∧
    (∫ x, x ^ 2 * wignerSemicircleDensity x) = 1 ∧
    (∫ x, x ^ 4 * wignerSemicircleDensity x) = 2 ∧
    (∫ x, x ^ 6 * wignerSemicircleDensity x) = 5 ∧
    (∫ x, x ^ 8 * wignerSemicircleDensity x) = 14 ∧
    (∫ x, x * wignerSemicircleDensity x) = 0 ∧
    (∫ x, x ^ 3 * wignerSemicircleDensity x) = 0 ∧
    (∫ x, x ^ 5 * wignerSemicircleDensity x) = 0 := by
  refine ⟨integral_wignerSemicircleDensity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [catalan_one] using integral_pow_even_mul_wignerSemicircleDensity 1
  · have hc : catalan 2 = 2 := by
      rw [catalan_eq_centralBinom_div]
      decide
    simpa [hc] using integral_pow_even_mul_wignerSemicircleDensity 2
  · have hc : catalan 3 = 5 := by
      rw [catalan_eq_centralBinom_div]
      decide
    simpa [hc] using integral_pow_even_mul_wignerSemicircleDensity 3
  · have hc : catalan 4 = 14 := by
      rw [catalan_eq_centralBinom_div]
      decide
    simpa [hc] using integral_pow_even_mul_wignerSemicircleDensity 4
  · simpa using integral_pow_odd_mul_wignerSemicircleDensity 0
  · simpa using integral_pow_odd_mul_wignerSemicircleDensity 1
  · simpa using integral_pow_odd_mul_wignerSemicircleDensity 2

/-- Closed-form evaluation `semicircleStieltjes (2 * i) = (√2 - 1) * i` and
`semicircleStieltjes i = ((√5 - 1) / 2) * i` via `eq_semicircleStieltjes_of_quadratic`, together
with upper-half-plane bounds. -/
theorem stieltjes_closed_forms_and_bounds :
    semicircleStieltjes (2 * Complex.I) = ((√2 - 1 : ℝ) : ℂ) * Complex.I ∧
    semicircleStieltjes Complex.I = (((√5 - 1) / 2 : ℝ) : ℂ) * Complex.I ∧
    ‖semicircleStieltjes (2 * Complex.I)‖ ≤ (2 : ℝ)⁻¹ ∧
    0 < (semicircleStieltjes Complex.I).im := by
  refine ⟨?_, ?_, ?_, semicircleStieltjes_im_pos (by simp)⟩
  · symm
    refine eq_semicircleStieltjes_of_quadratic (by simp) ?_ ?_
    · have h2 : (1 : ℝ) < √2 := by
        rw [← sqrt_one]
        exact sqrt_lt_sqrt (by norm_num) (by norm_num)
      simp [h2]
    · have hsq : ((√2 : ℂ)) ^ 2 = 2 := by exact_mod_cast sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      push_cast
      calc (((√2 : ℂ) - 1) * Complex.I) ^ 2 +
              2 * Complex.I * (((√2 : ℂ) - 1) * Complex.I) + 1
          = -(((√2 : ℂ)) ^ 2 - 2) := by
            linear_combination (((√2 : ℂ)) ^ 2 - 1) * Complex.I_sq
        _ = 0 := by
            rw [hsq]
            ring
  · symm
    refine eq_semicircleStieltjes_of_quadratic (by simp) ?_ ?_
    · have h5 : (1 : ℝ) < √5 := by
        rw [← sqrt_one]
        exact sqrt_lt_sqrt (by norm_num) (by norm_num)
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero]
      linarith
    · have hsq : ((√5 : ℂ)) ^ 2 = 5 := by exact_mod_cast sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
      push_cast
      calc ((((√5 : ℂ) - 1) / 2) * Complex.I) ^ 2 +
              Complex.I * ((((√5 : ℂ) - 1) / 2) * Complex.I) + 1
          = -(1 / 4 : ℂ) * (((√5 : ℂ)) ^ 2 - 5) := by
            linear_combination ((((√5 : ℂ)) ^ 2 - 1) / 4) * Complex.I_sq
        _ = 0 := by
            rw [hsq]
            ring
  · simpa using norm_semicircleStieltjes_le (z := 2 * Complex.I) (by simp)

/-- CDF boundary values, median, strict monotonicity on `[-2, 2]`, and quantitative bulk growth
across `[-1, 1]`. -/
theorem cdf_boundaries_and_bulk_growth :
    semicircleCDF (-3) = 0 ∧
    semicircleCDF (-2) = 0 ∧
    semicircleCDF 0 = 1 / 2 ∧
    semicircleCDF 2 = 1 ∧
    semicircleCDF 5 = 1 ∧
    semicircleCDF (-1) < semicircleCDF 1 ∧
    √3 / π ≤ semicircleCDF 1 - semicircleCDF (-1) := by
  refine ⟨semicircleCDF_eq_zero_of_le (by norm_num),
    semicircleCDF_eq_zero_of_le le_rfl,
    semicircleCDF_zero,
    semicircleCDF_eq_one_of_ge le_rfl,
    semicircleCDF_eq_one_of_ge (by norm_num),
    strictMonoOn_semicircleCDF (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have hbulk := semicircleCDF_sub_ge_bulk (κ := 1) (a := -1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsimp : √(1 * (4 - 1)) / (2 * π) * (1 - (-1 : ℝ)) = √3 / π := by
    rw [show (1 : ℝ) * (4 - 1) = 3 by norm_num]
    field_simp [pi_ne_zero]
    ring
  linarith

/-- The classical median location of an odd-sized spectrum `Fin (2 * n + 1)` is `0`, and quantiles
for `m = 3` are strictly ordered across `(-2, 0)` and `(0, 2)`. -/
theorem classical_quantiles_median_and_order (n : ℕ) :
    semicircleQuantile (2 * n + 1) ⟨n, by omega⟩ = 0 ∧
    -2 < semicircleQuantile 3 ⟨0, by omega⟩ ∧
    semicircleQuantile 3 ⟨0, by omega⟩ < 0 ∧
    0 < semicircleQuantile 3 ⟨2, by omega⟩ ∧
    semicircleQuantile 3 ⟨2, by omega⟩ < 2 := by
  have hmed : ∀ k : ℕ, semicircleQuantile (2 * k + 1) ⟨k, by omega⟩ = 0 := fun k =>
    (eq_semicircleQuantile_of_semicircleCDF_eq (by
      rw [semicircleCDF_zero]
      push_cast
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne])).symm
  have hmid3 : semicircleQuantile 3 ⟨1, by omega⟩ = 0 := hmed 1
  have h01 : (⟨0, by omega⟩ : Fin 3) < ⟨1, by omega⟩ := by decide
  have h12 : (⟨1, by omega⟩ : Fin 3) < ⟨2, by omega⟩ := by decide
  refine ⟨hmed n,
    (semicircleQuantile_mem_Ioo (m := 3) ⟨0, by omega⟩).1,
    hmid3 ▸ strictMono_semicircleQuantile 3 h01,
    hmid3 ▸ strictMono_semicircleQuantile 3 h12,
    (semicircleQuantile_mem_Ioo (m := 3) ⟨2, by omega⟩).2⟩

end CslibFrontierTests.Probability.RandomMatrix.WignerSemicircle
