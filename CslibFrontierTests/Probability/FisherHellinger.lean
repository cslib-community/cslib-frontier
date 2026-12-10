/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Divergence.FisherHellinger

/-!
# The Fisher-information trace bound: the Gaussian check

For Gaussian noise of variance `v`, the Fisher information is `1 / v`
(`Cslib.Probability.fisherInformation_gaussianPDFReal`), so the trace bound
`Cslib.Probability.abs_measureReal_withDensity_prod_sub_le` on `N` samples, each shifted by at
most `a`, is `√(N a² / (4 v))`: the bound that
`Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le` (`Probability/Distinguishing`) obtains
from the Kullback–Leibler divergence for one sample per trace.
-/

set_option linter.privateModule false

namespace Cslib.Probability.FisherHellingerTests

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **The Gaussian check.** Gaussian noise of variance `v ≠ 0` on `N` samples whose means differ by
at most `a` gives advantage at most `√(N a² / (4 v))`. -/
theorem gaussian_abs_measureReal_withDensity_prod_sub_le {N : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {m₀ m₁ : Fin N → ℝ} {a : ℝ} (hs : ∀ i, (m₀ i - m₁ i) ^ 2 ≤ a ^ 2)
    {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    |(volume.withDensity fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (x i - m₀ i))).real A -
        (volume.withDensity fun x =>
          ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (x i - m₁ i))).real A| ≤
      √(N * a ^ 2 / (4 * v)) := by
  refine (abs_measureReal_withDensity_prod_sub_le (f := fun _ => gaussianPDFReal 0 v)
    (fun _ x => gaussianPDFReal_nonneg 0 v x) (fun _ => integrable_gaussianPDFReal 0 v)
    (fun _ => integral_gaussianPDFReal_eq_one 0 hv)
    (fun _ => absolutelyContinuousOnInterval_sqrt_gaussianPDFReal 0 v)
    (fun _ => integrable_deriv_sqrt_gaussianPDFReal_sq 0 hv) m₀ m₁ hA).trans ?_
  have hv' : (0 : ℝ) < v := by positivity
  simp only [fisherInformation_gaussianPDFReal 0 hv]
  rw [show √(N * a ^ 2 / (4 * v)) = √(N * a ^ 2 / v) / 2 by
    rw [show (4 : ℝ) * v = v * 2 ^ 2 by ring, ← div_div, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by norm_num)]]
  gcongr
  calc ∑ i, (v : ℝ)⁻¹ * (m₀ i - m₁ i) ^ 2 ≤ ∑ _i : Fin N, (v : ℝ)⁻¹ * a ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (by positivity)
    _ = N * a ^ 2 / v := by simp; ring

/-- The numbers: with `v = 1`, `N = 4` samples and shifts of at most `1/2`, every test has
advantage at most `1/2`. -/
example {m₀ m₁ : Fin 4 → ℝ} (hs : ∀ i, (m₀ i - m₁ i) ^ 2 ≤ (1 / 2) ^ 2)
    {A : Set (Fin 4 → ℝ)} (hA : MeasurableSet A) :
    |(volume.withDensity fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i - m₀ i))).real A -
        (volume.withDensity fun x =>
          ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i - m₁ i))).real A| ≤ 1 / 2 := by
  refine (gaussian_abs_measureReal_withDensity_prod_sub_le one_ne_zero hs hA).trans_eq ?_
  rw [show ((4 : ℕ) : ℝ) * (1 / 2) ^ 2 / (4 * ((1 : ℝ≥0) : ℝ)) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- A `module` client with an ordinary import can bound and unfold `fisherInformation` for a
density of its own: the constant zero function has Fisher information `0`. -/
example : 0 ≤ fisherInformation (fun _ => 0) ∧ fisherInformation (fun _ => 0) = 0 := by
  refine ⟨fisherInformation_nonneg _, ?_⟩
  simp [fisherInformation_def]

end Cslib.Probability.FisherHellingerTests
