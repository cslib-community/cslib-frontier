/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral Properties of Measure-Preserving Markov Kernels

Provides general Bochner-integral identities for Markov kernels realized via a measure-preserving
transport map `Φ : α × β → α` with `MeasurePreserving Φ (μ.prod ν) μ` on arbitrary probability
spaces `(α, μ)` and `(β, ν)`:

* `Cslib.ForMathlib.ProbabilityTheory.integral_kernel_eq`: mass conservation
  `∫ u, ∫ y, f (Φ (u, y)) ∂ν ∂μ = ∫ u, f u ∂μ` on any `Integrable f μ`.
* `Cslib.ForMathlib.ProbabilityTheory.kernel_sub_ae`: almost-everywhere linearity on differences
  for `Integrable a μ` and `Integrable b μ`.
-/

public section

open MeasureTheory

namespace Cslib.ForMathlib.ProbabilityTheory

/-- Mass conservation of a measure-preserving Markov kernel on any `Integrable f μ`. -/
theorem integral_kernel_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Φ : α × β → α} (hΦ : MeasurePreserving Φ (μ.prod ν) μ) {f : α → ℝ} (hf : Integrable f μ) :
    ∫ u, ∫ y, f (Φ (u, y)) ∂ν ∂μ = ∫ u, f u ∂μ :=
  (integral_prod (f ∘ Φ) (hΦ.integrable_comp_of_integrable hf)).symm.trans <|
    (integral_map hΦ.aemeasurable (hΦ.map_eq.symm ▸ hf.1)).symm.trans (by rw [hΦ.map_eq])

/-- Almost-everywhere linearity on differences for a measure-preserving Markov kernel. -/
theorem kernel_sub_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Φ : α × β → α} (hΦ : MeasurePreserving Φ (μ.prod ν) μ)
    {a b : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) :
    (fun u => ∫ y, (a - b) (Φ (u, y)) ∂ν) =ᵐ[μ]
      fun u => (∫ y, a (Φ (u, y)) ∂ν) - ∫ y, b (Φ (u, y)) ∂ν :=
  ((hΦ.integrable_comp_of_integrable ha).prod_right_ae.and
    (hΦ.integrable_comp_of_integrable hb).prod_right_ae).mono fun _ ⟨h1, h2⟩ => integral_sub h1 h2

end Cslib.ForMathlib.ProbabilityTheory
