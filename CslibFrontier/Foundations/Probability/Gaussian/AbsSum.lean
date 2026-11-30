/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.PosPartTail
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Sums of absolute values of independent standard Gaussians

For independent standard Gaussians `g_1, …, g_j`, the sum `S = ∑ |g_i|` has mean `j m`, where
`m = 𝔼 |G| > 0` (`ProbabilityTheory.integral_sum_abs_pi`,
`ProbabilityTheory.integral_abs_gaussianReal_pos`), and variance at most `j`, since each `|g_i|`
has second moment `1`. So `𝔼 |S - j m| ≤ √j` (`ProbabilityTheory.integral_abs_sum_abs_sub_le`):
`S / j` concentrates at `m`. With `r = t / (j m)`, `r S` is the largest inner product of `g` with
the vertices of the cube `{-r, r}^j`, so this cube is a finite set on which the Gaussian maximum
concentrates at `t`, as the proof of [OpenAI, Lemma 2.2][OpenAI2026HamiltonianPermanent] needs.

## Main results

* `ProbabilityTheory.integral_sq_gaussianReal`: `𝔼 G² = 1`.
* `ProbabilityTheory.integral_abs_gaussianReal_pos`: `𝔼 |G| > 0`.
* `ProbabilityTheory.integral_sum_abs_pi`: `𝔼 ∑ |g_i| = j 𝔼 |G|`.
* `ProbabilityTheory.integral_abs_sum_abs_sub_le`: `𝔼 |∑ |g_i| - j 𝔼 |G|| ≤ √j`.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

/-- The expected positive part of a standard Gaussian is the peak density. -/
theorem integral_posPart_gaussianReal :
    ∫ x, max x 0 ∂gaussianReal 0 1 = gaussianPDFReal 0 1 0 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_Ioi_mul_gaussianPDFReal 0,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show x ∈ Ioi 0 from hx), max_eq_left hx.le, mul_comm]
  · rw [indicator_of_notMem (show x ∉ Ioi 0 from hx), max_eq_right (not_lt.1 hx), mul_zero]

/-- **The second moment of a standard Gaussian** is `1`. -/
theorem integral_sq_gaussianReal : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  rw [variance_id_gaussianReal] at h
  simp only [Pi.pow_apply, id] at h
  rw [integral_id_gaussianReal] at h
  simpa using h.symm

theorem integrable_abs_gaussianReal : Integrable (fun x => |x|) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs

/-- **The mean absolute value of a standard Gaussian is positive.** -/
theorem integral_abs_gaussianReal_pos : 0 < ∫ x, |x| ∂gaussianReal 0 1 := by
  have h0 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  rw [← integral_posPart_gaussianReal] at h0
  refine h0.trans_le (integral_mono ?_ integrable_abs_gaussianReal fun x => ?_)
  · exact ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).pos_part
  · exact max_le (le_abs_self x) (abs_nonneg x)

variable (j : ℕ)

/-- `j` independent standard Gaussians. -/
noncomputable abbrev gaussianPi : Measure (Fin j → ℝ) :=
  Measure.pi fun _ : Fin j => gaussianReal 0 1

/-- **The mean of `∑ |g_i|`** is `j 𝔼 |G|`. -/
theorem integral_sum_abs_pi :
    ∫ g, ∑ i, |g i| ∂gaussianPi j = j * ∫ x, |x| ∂gaussianReal 0 1 := by
  rw [integral_finsetSum _ fun i _ =>
    (integrable_comp_eval (μ := fun _ : Fin j => gaussianReal 0 1) integrable_abs_gaussianReal)]
  simp_rw [integral_comp_eval (μ := fun _ : Fin j => gaussianReal 0 1)
    continuous_abs.aestronglyMeasurable]
  simp

/-- **Concentration of `∑ |g_i|`**: its mean absolute deviation from `j 𝔼 |G|` is at most `√j`. -/
theorem integral_abs_sum_abs_sub_le :
    ∫ g, |∑ i, |g i| - j * ∫ x, |x| ∂gaussianReal 0 1| ∂gaussianPi j ≤ √j := by
  set S : (Fin j → ℝ) → ℝ := fun g => ∑ i, |g i|
  have hmem1 : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).abs
  have hS : MemLp S 2 (gaussianPi j) := by
    have h := memLp_finsetSum' (μ := gaussianPi j) (Finset.univ : Finset (Fin j))
      (f := fun i (g : Fin j → ℝ) => |g i|)
      fun i _ => hmem1.comp_measurePreserving (measurePreserving_eval _ i)
    convert h using 1
    funext g
    simp [S]
  -- The variance of `S` is at most `j`.
  have hvar : variance S (gaussianPi j) ≤ j := by
    have := variance_sum_pi (μ := fun _ : Fin j => gaussianReal 0 1)
      (X := fun _ x => |x|) fun _ => hmem1
    have hS' : (∑ i : Fin j, fun ω : Fin j → ℝ => |ω i|) = S := by
      funext g; simp [S]
    rw [hS'] at this
    rw [this]
    have h1 : variance (fun x : ℝ => |x|) (gaussianReal 0 1) ≤ 1 := by
      refine (variance_le_expectation_sq continuous_abs.aestronglyMeasurable).trans ?_
      simp only [Pi.pow_apply, sq_abs]
      exact integral_sq_gaussianReal.le
    calc ∑ _i : Fin j, variance (fun x : ℝ => |x|) (gaussianReal 0 1) ≤ ∑ _i : Fin j, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => h1
      _ = j := by simp
  -- The mean absolute deviation is at most the standard deviation.
  have hmean : ∫ g, S g ∂gaussianPi j = j * ∫ x, |x| ∂gaussianReal 0 1 := integral_sum_abs_pi j
  set Z : (Fin j → ℝ) → ℝ := fun g => |S g - j * ∫ x, |x| ∂gaussianReal 0 1|
  have hZ : MemLp Z 2 (gaussianPi j) := (hS.sub (memLp_const _)).abs
  have hZsq : ∫ g, Z g ^ 2 ∂gaussianPi j = variance S (gaussianPi j) := by
    rw [variance_eq_integral hS.aestronglyMeasurable.aemeasurable, hmean]
    simp [Z, sq_abs]
  have hnn := variance_nonneg Z (gaussianPi j)
  rw [variance_eq_sub hZ] at hnn
  have hsq : (∫ g, Z g ∂gaussianPi j) ^ 2 ≤ j := by
    have : ∫ g, (Z ^ 2) g ∂gaussianPi j = ∫ g, Z g ^ 2 ∂gaussianPi j := rfl
    rw [this, hZsq] at hnn
    linarith
  calc ∫ g, Z g ∂gaussianPi j ≤ |∫ g, Z g ∂gaussianPi j| := le_abs_self _
    _ = √((∫ g, Z g ∂gaussianPi j) ^ 2) := (sqrt_sq_eq_abs _).symm
    _ ≤ √j := sqrt_le_sqrt hsq

end ProbabilityTheory
