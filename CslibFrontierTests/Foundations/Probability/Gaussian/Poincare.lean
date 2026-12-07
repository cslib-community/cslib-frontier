/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Probability.Gaussian.Poincare

/-!
# Tests for `CslibFrontier.Foundations.Probability.Gaussian.Poincare`

Concrete witnesses exercising the bounded-gradient multivariate Gaussian Poincaré inequality
(`integral_sub_mean_sq_le_of_hasFDerivAt_stdGaussian`), the smooth-max `L²` Gaussian Poincaré
inequality (`integral_sub_mean_sq_sup'_inner_le`), and the finite-maximum expectation bound
(`integral_sup'_inner_stdGaussian_le`).
-/

namespace CslibFrontierTests.Foundations.Probability.Gaussian.Poincare

open MeasureTheory ProbabilityTheory Cslib.Probability.Gaussian
open scoped RealInnerProductSpace

/-- Concrete instantiation of `integral_sub_mean_sq_le_of_hasFDerivAt_stdGaussian` on the linear
coordinate functional `z ↦ ⟪e₀, z⟫` in `ℝ¹` (`L = 1`, `Var ≤ 1`). -/
example :
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    ∫ z, (⟪e₀, z⟫ - ∫ y, ⟪e₀, y⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) ≤ 1 := by
  intro e₀
  have he : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  have h := integral_sub_mean_sq_le_of_hasFDerivAt_stdGaussian
    (f := fun z => ⟪e₀, z⟫) (grad := fun _ => e₀) (L := 1) zero_le_one
    (fun x => (innerSL ℝ e₀).hasFDerivAt) continuous_const (fun _ => he.le)
  simpa only [one_pow] using h

/-- Concrete instantiation of `integral_sub_mean_sq_sup'_inner_le` and
`integral_sup'_inner_stdGaussian_le` on the antipodal pair `{e₀, -e₀}` in `ℝ¹`
(`max(Z₀, -Z₀) = |Z₀|`: variance `≤ 1` and mean `≤ √(2 log 2)`). -/
example :
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    let v : Bool → EuclideanSpace ℝ (Fin 1) := fun b => if b then e₀ else -e₀
    let S : Finset Bool := Finset.univ
    let hS : S.Nonempty := ⟨true, Finset.mem_univ true⟩
    (∫ z, (S.sup' hS (fun w => ⟪v w, z⟫) -
        ∫ y, S.sup' hS (fun w => ⟪v w, y⟫) ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) ≤ 1) ∧
    (∫ z, S.sup' hS (fun w => ⟪v w, z⟫) ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) ≤
      Real.sqrt (2 * Real.log 2)) := by
  intro e₀ v S hS
  have he : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  have hv_norm : ∀ w ∈ S, ‖v w‖ ≤ 1 := fun w _ => by
    cases w <;> simp [v, he]
  have hv_sq : ∀ w ∈ S, ‖v w‖ ^ 2 ≤ 1 := fun w _ => by
    cases w <;> simp [v, he]
  refine ⟨?_, ?_⟩
  · simpa only [one_pow] using integral_sub_mean_sq_sup'_inner_le hS v zero_le_one hv_norm
  · have h := integral_sup'_inner_stdGaussian_le hS v zero_le_one hv_sq
    have hcard : (S.card : ℝ) = 2 := by decide +kernel
    simpa only [mul_one, hcard] using h

end CslibFrontierTests.Foundations.Probability.Gaussian.Poincare
