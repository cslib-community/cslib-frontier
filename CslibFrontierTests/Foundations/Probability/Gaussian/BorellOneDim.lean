/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Probability.Gaussian.BorellOneDim
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Tests for the unconditional Borell Isoperimetric Theorem

Concrete instances of the theorems of
`CslibFrontier.Foundations.Probability.Gaussian.BorellOneDim` at `ρ = 1/2`, where
`Λ_ρ(1/2, 1/2) = 1/3`:

1. the Two-Function Borell inequality in dimensions `1` and `3`, with no hypothesis;
2. the two-set inequality for sets of Gaussian volume `1/2` in `ℝ²`, with the bound `1/3`, and a
   half-plane witnessing that the volume hypotheses are satisfiable;
3. Borell's Isoperimetric Theorem for `[0, 1]`-valued functions of mean `1/2` on `ℝ²`, with the
   bound `1/3`, instantiated on the indicator of the half-plane.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Probability.Gaussian.BorellOneDim

open MeasureTheory ProbabilityTheory Real Set

/-- The standard Gaussian measure on `ℝ²`. -/
noncomputable abbrev γ2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 => gaussianReal 0 1

/-- The half-plane `{z | z 0 ≤ 0}`. -/
abbrev halfPlane : Set (Fin 2 → ℝ) := {z | z 0 ≤ 0}

example : TwoFunctionBorellInequality (1 / 2) (Fin 1) :=
  twoFunctionBorellInequality_fin_one (by norm_num) (by norm_num)

example : TwoFunctionBorellInequality (1 / 2) (Fin 3) :=
  twoFunctionBorellInequality_of_nonneg (by norm_num) (by norm_num) _

/-- `arccos (1 / 2) = π / 3`. -/
theorem arccos_one_half : arccos (1 / 2) = π / 3 := by
  rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]

/-- `Λ_{1/2}(1/2, 1/2) = 1/3`. -/
theorem gaussianQuadrant_half : gaussianQuadrant (1 / 2) (1 / 2) (1 / 2) = 1 / 3 := by
  rw [gaussianQuadrant_half_half (by norm_num [abs_of_pos]), arccos_one_half]
  field_simp
  ring

theorem measurableSet_halfPlane : MeasurableSet halfPlane :=
  measurableSet_le (measurable_pi_apply 0) measurable_const

/-- The half-plane has Gaussian volume `1/2`. -/
theorem measureReal_halfPlane : γ2.real halfPlane = 1 / 2 := by
  have he : Measurable fun z : Fin 2 → ℝ => z 0 := measurable_pi_apply 0
  rw [show halfPlane = (fun z : Fin 2 → ℝ => z 0) ⁻¹' Iic 0 from rfl,
    ← map_measureReal_apply he measurableSet_Iic, (measurePreserving_eval _ 0).map_eq,
    ← cdf_eq_real, cdf_gaussianReal_zero_zero one_ne_zero, one_div]

/-- The two-set Borell inequality at `ρ = 1/2`: two sets of Gaussian volume `1/2` in `ℝ²` are
hit simultaneously by a `1/2`-correlated pair with probability at most `1/3`. -/
theorem measureReal_prod_le_one_third {A B : Set (Fin 2 → ℝ)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hvA : γ2.real A = 1 / 2) (hvB : γ2.real B = 1 / 2) :
    (correlatedGaussianPi (Fin 2) (1 / 2)).real (A ×ˢ B) ≤ 1 / 3 := by
  have h := twoSetBorellInequality_iff.1
    (twoSetBorellInequality_of_nonneg (ρ := 1 / 2) (by norm_num) (by norm_num) (Fin 2)) A B hA hB
  rwa [hvA, hvB, gaussianQuadrant_half] at h

/-- The hypotheses of `measureReal_prod_le_one_third` hold for the half-plane. -/
example : (correlatedGaussianPi (Fin 2) (1 / 2)).real (halfPlane ×ˢ halfPlane) ≤ 1 / 3 :=
  measureReal_prod_le_one_third measurableSet_halfPlane measurableSet_halfPlane
    measureReal_halfPlane measureReal_halfPlane

/-- Borell's Isoperimetric Theorem at `ρ = 1/2`: a `[0, 1]`-valued function of mean `1/2` on
`ℝ²` has Gaussian noise stability at most `1/3`. -/
theorem gaussianNoiseStability_le_one_third {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f)
    (hf01 : ∀ z, f z ∈ Icc 0 1) (hmean : ∫ z, f z ∂γ2 = 1 / 2) :
    gaussianNoiseStability (1 / 2) f ≤ 1 / 3 := by
  have h := gaussianNoiseStability_le_gaussianQuadrant (ρ := 1 / 2) (by norm_num) (by norm_num)
    hf hf01
  rwa [hmean, gaussianQuadrant_half] at h

theorem indicator_halfPlane_mem_Icc (z : Fin 2 → ℝ) :
    halfPlane.indicator (1 : (Fin 2 → ℝ) → ℝ) z ∈ Icc (0 : ℝ) 1 := by
  by_cases hz : z ∈ halfPlane <;> simp [hz]

theorem integral_indicator_halfPlane :
    ∫ z, halfPlane.indicator (1 : (Fin 2 → ℝ) → ℝ) z ∂γ2 = 1 / 2 := by
  rw [integral_indicator_one measurableSet_halfPlane, measureReal_halfPlane]

/-- The hypotheses of `gaussianNoiseStability_le_one_third` hold for the indicator of the
half-plane. -/
example : gaussianNoiseStability (1 / 2) (halfPlane.indicator (1 : (Fin 2 → ℝ) → ℝ)) ≤ 1 / 3 :=
  gaussianNoiseStability_le_one_third (measurable_one.indicator measurableSet_halfPlane)
    indicator_halfPlane_mem_Icc integral_indicator_halfPlane

/-- The mean-`1/2` form of Borell's theorem, on the same witness. -/
example : gaussianNoiseStability (1 / 2) (halfPlane.indicator (1 : (Fin 2 → ℝ) → ℝ)) ≤
    1 / 2 - arccos (1 / 2) / (2 * π) :=
  gaussianNoiseStability_le_of_integral_eq_half (by norm_num) (by norm_num)
    (measurable_one.indicator measurableSet_halfPlane) indicator_halfPlane_mem_Icc
    integral_indicator_halfPlane

/-- The almost-everywhere form of Borell's theorem, on the same witness. -/
example : gaussianNoiseStability (1 / 2) (halfPlane.indicator (1 : (Fin 2 → ℝ) → ℝ)) ≤
    gaussianQuadrant (1 / 2) (1 / 2) (1 / 2) := by
  have h := gaussianNoiseStability_le_gaussianQuadrant_of_ae (ρ := 1 / 2) (by norm_num)
    (by norm_num) (measurable_one.indicator measurableSet_halfPlane).aestronglyMeasurable
    (ae_of_all _ indicator_halfPlane_mem_Icc)
  rwa [integral_indicator_halfPlane] at h

end CslibFrontierTests.Foundations.Probability.Gaussian.BorellOneDim
