/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Invariance
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.BooleanAnalysis.CentralLimit

/-!
# Discontinuity of divergence under weak convergence

The normalized sum of independent uniform signs converges weakly to a standard Gaussian,
yet the divergence in each direction stays infinite. Thus either argument alone can
break continuity even at a pair of identical laws.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Remark 4.5, p. 78.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Cslib.BitString Filter
open scoped Topology ENNReal

namespace Cslib.Probability

/-- The law of a sum of independent fair signs divided by the square root of their number.
The empty sum has law concentrated at zero. -/
@[expose] noncomputable def normalizedSignSum (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(Measure.pi (fun _ : Fin n => rademacher)).map (fun z => (Real.sqrt n)⁻¹ * ∑ i, z i),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

/-- Weak convergence in the central limit theorem for the uniform cube. -/
theorem tendsto_normalizedSignSum :
    Tendsto normalizedSignSum atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g => ?_
  apply (tendsto_expect_inv_sqrt_mul_sum_signVal g).congr
  intro n
  simp only [normalizedSignSum, ProbabilityMeasure.coe_mk]
  rw [integral_map (by fun_prop) g.continuous.aestronglyMeasurable, integral_pi_rademacher]

/-- At every finite stage the two laws are mutually singular, giving infinite divergence
in both directions (Remark 4.5). -/
theorem klDiv_normalizedSignSum_gaussianReal (n : ℕ) :
    klDiv (normalizedSignSum n) (gaussianReal 0 1) = ⊤ ∧
      klDiv (gaussianReal 0 1) (normalizedSignSum n) = ⊤ := by
  let f (x : Fin n → Bool) := (Real.sqrt n)⁻¹ * ∑ i, signVal (x i)
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hg : gaussianReal 0 1 (Set.range f) = 0 := (Set.finite_range f).countable.measure_zero _
  have hs : MeasurableSet (Set.range f) := (Set.finite_range f).measurableSet
  have hz : (normalizedSignSum n : Measure ℝ) (Set.range f)ᶜ = 0 := by
    classical
    suffices h : (normalizedSignSum n : Measure ℝ).real (Set.range f)ᶜ = 0 by
      simpa [Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top] using h
    simp only [normalizedSignSum, ProbabilityMeasure.coe_mk]
    rw [map_measureReal_apply (by fun_prop) hs.compl, measureReal_pi_rademacher
      (hs.compl.preimage (by fun_prop))]
    have h (x : Fin n → Bool) : (Real.sqrt n)⁻¹ * ∑ i, signVal (x i) ∈ Set.range f := ⟨x, rfl⟩
    simp [h]
  constructor
  · apply klDiv_of_not_ac
    intro h
    rw [measure_compl hs (measure_ne_top _ _), h hg, measure_univ] at hz
    simp at hz
  · apply klDiv_of_not_ac
    intro h
    simpa [measure_compl hs (measure_ne_top _ _), hg] using h hz

/-- Neither argument of divergence is weakly continuous at the standard Gaussian
when the other argument is fixed to the same law. -/
theorem not_continuousAt_klDiv_gaussianReal :
    let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
    ¬ ContinuousAt (fun μ : ProbabilityMeasure ℝ => klDiv (μ : Measure ℝ) γ) γ ∧
      ¬ ContinuousAt (fun μ : ProbabilityMeasure ℝ => klDiv (γ : Measure ℝ) μ) γ := by
  intro γ
  have discontinuous (f : ProbabilityMeasure ℝ → ℝ≥0∞) (hγ : f γ = 0)
      (hf : ∀ n, f (normalizedSignSum n) = ⊤) : ¬ ContinuousAt f γ := by
    intro h
    have he := tendsto_nhds_unique (h.tendsto.comp tendsto_normalizedSignSum)
      (tendsto_const_nhds.congr fun n => (hf n).symm)
    simp [hγ] at he
  exact ⟨discontinuous _ (klDiv_self _) fun n => (klDiv_normalizedSignSum_gaussianReal n).1,
    discontinuous _ (klDiv_self _) fun n => (klDiv_normalizedSignSum_gaussianReal n).2⟩

end Cslib.Probability
