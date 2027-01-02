/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy.Kernel
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.ToMeasure

/-!
# Fano's inequality for a stochastic decoder

Conditioning on the observation leaves at most the uncertainty remaining
after decoding. The decoded value and the target have a finite joint law,
so the discrete Fano inequality applies to their identity estimator.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 3.12 (3.18), p. 57.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Fano's inequality in bits for a finite source, an arbitrary measurable
observation and a randomized decoder. The error event uses the joint law of
the source and the decoded value. -/
theorem kernelConditionalEntropy_le_fano [Fintype X] [StandardBorelSpace X] [Nonempty X]
    (π : Measure X) [IsProbabilityMeasure π]
    (K : Kernel X Y) [IsMarkovKernel K] (L : Kernel Y X) [IsMarkovKernel L] :
    let e := (π ⊗ₘ (L ∘ₖ K)).real {z | z.1 ≠ z.2}
    kernelConditionalEntropy (K ∘ₘ π) (K†π) ≤ ENNReal.ofReal
      (Real.binEntropy e / Real.log 2 + e * Real.logb 2 (Fintype.card X - 1)) := by
  refine (kernelConditionalEntropy_le_posterior_comp π K L).trans ?_
  rw [kernelConditionalEntropy_compProd,
    PMF.extendedConditionalEntropy_eq_ofReal]
  apply ENNReal.ofReal_le_ofReal
  have h := PMF.conditionalEntropy_le_binEntropy_add_mul_logb
    (((L ∘ₖ K) ∘ₘ π) ⊗ₘ (L ∘ₖ K)†π).toPMF id
  have hd : MeasurableSet {z : X × X | id z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [← PMF.measureReal_toMeasure_eq_toOuterMeasure, Measure.toPMF_toMeasure,
    show (((L ∘ₖ K) ∘ₘ π) ⊗ₘ (L ∘ₖ K)†π).real {z | id z.1 ≠ z.2} =
      ((π ⊗ₘ (L ∘ₖ K)).map Prod.swap).real {z | id z.1 ≠ z.2} from
      congrArg (fun ρ : Measure (X × X) => ρ.real {z | id z.1 ≠ z.2})
      (compProd_posterior_eq_map_swap (κ := L ∘ₖ K) (μ := π)),
    map_measureReal_apply measurable_swap hd] at h
  rw [show Prod.swap ⁻¹' {z : X × X | id z.1 ≠ z.2} = {z | z.1 ≠ z.2} by
    ext; simp [ne_comm]] at h
  exact h

end Cslib.Probability
