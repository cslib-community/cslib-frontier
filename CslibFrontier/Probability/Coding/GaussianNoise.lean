/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Additive Gaussian noise

One real channel use adds an independent Gaussian draw. Precomposing with a
measurable encoder allows inputs that depend on earlier channel outputs.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 48, Example 3.3.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Add independent centered Gaussian noise of variance `v` to the input. -/
noncomputable def gaussianNoise (v : ℝ≥0) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map fun z => z.1 + z.2

instance (v : ℝ≥0) : IsMarkovKernel (gaussianNoise v) :=
  Kernel.IsMarkovKernel.map _ measurable_add

/-- The conditional mean is the input and the conditional variance is fixed. -/
theorem gaussianNoise_apply (v : ℝ≥0) (x : ℝ) :
    gaussianNoise v x = gaussianReal x v := by
  rw [gaussianNoise, Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_add (by fun_prop)]
  exact (gaussianReal_map_const_add x).trans (by rw [zero_add])

/-- With zero noise variance the observation is a noiseless copy. -/
@[simp] theorem gaussianNoise_zero : gaussianNoise 0 = Kernel.id := by
  ext x : 1
  rw [gaussianNoise_apply, gaussianReal_zero_var, Kernel.id_apply]

/-- The output is the convolution of the input with the independent noise. -/
theorem gaussianNoise_comp (v : ℝ≥0) (μ : Measure ℝ) [SFinite μ] :
    gaussianNoise v ∘ₘ μ = μ ∗ gaussianReal 0 v := by
  rw [gaussianNoise, ← Measure.map_comp _ _ measurable_add, ← Measure.compProd_eq_comp_prod,
    Measure.compProd_const]
  rfl

/-- Independent Gaussian noise preserves identifiability of the input law,
since its characteristic function never vanishes. -/
theorem gaussianNoise_comp_injective {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (v : ℝ≥0) (h : gaussianNoise v ∘ₘ μ = gaussianNoise v ∘ₘ ν) :
    μ = ν := by
  rw [gaussianNoise_comp, gaussianNoise_comp] at h
  refine Measure.ext_of_charFun ?_
  ext t
  have ht := congrArg (fun P => charFun P t) h
  simp only [charFun_conv, charFun_gaussianReal] at ht
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) ht

/-- Adding independent Gaussian noise preserves a Gaussian input's mean and adds variances. -/
theorem gaussianNoise_comp_gaussianReal (v : ℝ≥0) (m : ℝ) (s : ℝ≥0) :
    gaussianNoise v ∘ₘ gaussianReal m s = gaussianReal m (s + v) := by
  rw [gaussianNoise_comp]
  exact gaussianReal_conv_gaussianReal.trans (by rw [add_zero])

end Cslib.Probability
