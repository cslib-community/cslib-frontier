/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/InformationTheory/KullbackLeibler/ChainRule.lean`)

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# The Kullback–Leibler divergence of mixtures with a common mixing law

Let `π` be a finite measure on an index space `α` and `κ`, `η` finite kernels from `α` to `β`,
where `α` is countable or `β` is countably generated
(`MeasurableSpace.CountableOrCountablyGenerated α β`, which covers `β = ℝ` and `β = Fin d → ℝ`
for any `α`). The divergence between the joint laws `π ⊗ₘ κ` and `π ⊗ₘ η` is the average of the
conditional divergences, `∫⁻ a, klDiv (κ a) (η a) ∂π`
(`Cslib.Probability.klDiv_compProd_right_eq_lintegral`). This is the integral form of the
conditional divergence that Mathlib's chain rule `InformationTheory.klDiv_compProd_eq_add`
leaves as a TODO.

Forgetting the index is a measurable map, so by the data processing inequality
`InformationTheory.klDiv_map_le` the mixtures `κ ∘ₘ π` and `η ∘ₘ π` are at most as far apart:
`klDiv (κ ∘ₘ π) (η ∘ₘ π) ≤ ∫⁻ a, klDiv (κ a) (η a) ∂π`
(`Cslib.Probability.klDiv_comp_le_lintegral`). This is the convexity of the divergence in the
pair of its arguments, for mixtures with the same weights.

## Main results

* `Cslib.Probability.klDiv_compProd_right_eq_lintegral`: the divergence of joint laws with the
  same first marginal is the average conditional divergence.
* `Cslib.Probability.klDiv_comp_le_lintegral`: joint convexity for mixtures with a common
  mixing law.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  [MeasurableSpace.CountableOrCountablyGenerated α β]

/-- **Conditional Kullback–Leibler divergence**: for finite kernels `κ`, `η`, the divergence
between `π ⊗ₘ κ` and `π ⊗ₘ η` is `∫⁻ a, klDiv (κ a) (η a) ∂π`. -/
theorem klDiv_compProd_right_eq_lintegral (π : Measure α) [IsFiniteMeasure π]
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    klDiv (π ⊗ₘ κ) (π ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂π := by
  by_cases h_ac : ∀ᵐ a ∂π, κ a ≪ η a
  · have hac : π ⊗ₘ κ ≪ π ⊗ₘ η := Measure.absolutelyContinuous_compProd_right_iff.mpr h_ac
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    calc ∫⁻ p, ENNReal.ofReal (klFun ((π ⊗ₘ κ).rnDeriv (π ⊗ₘ η) p).toReal) ∂(π ⊗ₘ η)
        = ∫⁻ p, ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(π ⊗ₘ η) := by
          refine lintegral_congr_ae ?_
          filter_upwards [rnDeriv_measure_compProd_right π κ η] with p hp
          rw [hp]
      _ = ∫⁻ a, ∫⁻ b, ENNReal.ofReal (klFun (κ.rnDeriv η a b).toReal) ∂(η a) ∂π :=
          Measure.lintegral_compProd (by fun_prop)
      _ = ∫⁻ a, klDiv (κ a) (η a) ∂π := by
          refine lintegral_congr_ae ?_
          filter_upwards [h_ac] with a ha
          rw [klDiv_eq_lintegral_klFun_of_ac ha]
          refine lintegral_congr_ae ?_
          filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
          rw [hb]
  · rw [klDiv_of_not_ac (by rwa [Measure.absolutelyContinuous_compProd_right_iff]), eq_comm,
      ← top_le_iff]
    rw [ae_iff] at h_ac
    have hmeas : MeasurableSet {a | ¬κ a ≪ η a} :=
      (Kernel.measurableSet_absolutelyContinuous κ η).compl
    calc (⊤ : ℝ≥0∞) = ∫⁻ a, {a | ¬κ a ≪ η a}.indicator (fun _ => ⊤) a ∂π := by
          rw [lintegral_indicator_const hmeas, ENNReal.top_mul h_ac]
      _ ≤ ∫⁻ a, klDiv (κ a) (η a) ∂π := by
          refine lintegral_mono fun a => ?_
          by_cases ha : ¬κ a ≪ η a
          · rw [Set.indicator_of_mem (s := {a | ¬κ a ≪ η a}) ha, klDiv_of_not_ac ha]
          · rw [Set.indicator_of_notMem (s := {a | ¬κ a ≪ η a}) ha]
            exact bot_le

/-- **Joint convexity of the Kullback–Leibler divergence** for mixtures of finite kernels with a
common mixing law: `klDiv (κ ∘ₘ π) (η ∘ₘ π) ≤ ∫⁻ a, klDiv (κ a) (η a) ∂π`. -/
theorem klDiv_comp_le_lintegral (π : Measure α) [IsFiniteMeasure π] (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] :
    klDiv (κ ∘ₘ π) (η ∘ₘ π) ≤ ∫⁻ a, klDiv (κ a) (η a) ∂π := by
  rw [← Measure.snd_compProd, ← Measure.snd_compProd, ← klDiv_compProd_right_eq_lintegral]
  exact klDiv_map_le _ _ measurable_snd

end Cslib.Probability
