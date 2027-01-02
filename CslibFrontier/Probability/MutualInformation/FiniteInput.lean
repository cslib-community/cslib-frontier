/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Probability.MutualInformation.SaddlePoint
import CslibFrontier.Probability.MutualInformation.MixtureContinuity
import CslibFrontier.Probability.MutualInformation.Projection
import CslibFrontier.Probability.ChangeOfMeasure
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Capacity for finite inputs and arbitrary outputs

The simplex is compact and mutual information is continuous in the input
masses. Every maximizing distribution gives full mass to the inputs farthest
from its output in KL divergence.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Finite X] [MeasurableSingletonClass X] (κ : Kernel X Y) [IsMarkovKernel κ]

/-- A finite nonempty input alphabet suffices for capacity attainment, without
any assumptions on the output space. -/
theorem exists_isMaxOn_measureMutualInfo [Nonempty X] :
    ∃ P : Measure X, IsProbabilityMeasure P ∧
      IsMaxOn (fun Q => measureMutualInfo (Q ⊗ₘ κ)) {Q | IsProbabilityMeasure Q} P := by
  classical
  let := Fintype.ofFinite X
  let S := {w : X → ℝ≥0∞ | ∑ i, w i = 1}
  have : CompactSpace S := isCompact_iff_compactSpace.mp
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).isCompact
  let μ := fun w : S => Measure.sum fun x => w.val x • Measure.dirac x
  have hp (w : S) : IsProbabilityMeasure (μ w) := by
    constructor
    simpa only [S, mem_ofPred_eq, μ, Measure.sum_apply_of_countable, smul_apply, measure_univ,
      smul_eq_mul, mul_one, tsum_fintype] using w.property
  have hs (P : Measure X) [IsProbabilityMeasure P] : ∃ w, μ w = P := by
    have he := Measure.sum_smul_dirac P
    refine ⟨⟨fun x => P {x}, ?_⟩, he⟩
    simpa only [S, mem_ofPred_eq, Measure.sum_apply_of_countable, smul_apply, measure_univ,
      smul_eq_mul, mul_one, tsum_fintype] using congrArg (fun Q : Measure X => Q univ) he
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨u, _⟩ := hs (Measure.dirac x)
  have hc := continuous_measureMutualInfo_finite_input κ μ fun x => by
    simp only [μ, Measure.sum_smul_dirac_singleton]
    exact (continuous_apply x).comp continuous_subtypeVal
  obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMaxOn ⟨u, mem_univ _⟩ hc.continuousOn
  refine ⟨μ w, hp w, ?_⟩
  intro P hP
  have : IsProbabilityMeasure P := hP
  obtain ⟨v, rfl⟩ := hs P
  exact hw (mem_univ v)

/-- [PolyanskiyWu2025], CUP prepublication 2024-08-16, Corollary 5.7, pp. 96–97.
At any maximizing input, the largest row divergence to its output equals
capacity and every input symbol of positive mass attains it. -/
theorem isGreatest_klDiv_of_isMaxOn (P : Measure X) [IsProbabilityMeasure P]
    (hmax : IsMaxOn (fun Q => measureMutualInfo (Q ⊗ₘ κ)) {Q | IsProbabilityMeasure Q} P) :
    IsGreatest (Set.range fun x => klDiv (κ x) (κ ∘ₘ P)) (measureMutualInfo (P ⊗ₘ κ)) ∧
    ∀ x, P {x} ≠ 0 → klDiv (κ x) (κ ∘ₘ P) = measureMutualInfo (P ⊗ₘ κ) := by
  let := Fintype.ofFinite X
  let d := fun x => klDiv (κ x) (κ ∘ₘ P)
  have hS : Convex ℝ≥0∞ {Q : Measure X | IsProbabilityMeasure Q} := by
    intro Q hQ R hR a b _ _ hab
    have : IsProbabilityMeasure Q := hQ
    have : IsProbabilityMeasure R := hR
    exact ⟨by simp [hab]⟩
  have he : ∫⁻ x, d x ∂P = measureMutualInfo (P ⊗ₘ κ) := by
    exact (lintegral_klDiv_eq_measureMutualInfo_add P (κ ∘ₘ P) κ).trans
      (by rw [klDiv_self, add_zero])
  have hb (x : X) : d x ≤ measureMutualInfo (P ⊗ₘ κ) := by
    have h := (saddlePoint_lintegral_klDiv κ hS (fun _ h => h) (P := P)
      (show IsProbabilityMeasure P by infer_instance) hmax (Q := Measure.dirac x)
      (show IsProbabilityMeasure (Measure.dirac x) by infer_instance) (κ ∘ₘ P)).1
    rw [lintegral_dirac] at h
    exact h.trans_eq he
  have hf : (∫⁻ x, d x ∂P) ≠ ⊤ := by
    rw [lintegral_fintype]
    refine ENNReal.sum_ne_top.mpr fun x _ => ?_
    by_cases hx : P {x} = 0
    · simp [hx]
    have h := klDiv_comp_right_le (Measure.dirac x) P κ
    rw [Measure.dirac_bind κ.measurable] at h
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top (klDiv_dirac_ne_top hx) h) (measure_ne_top _ _)
  have ha := ae_eq_of_ae_le_of_lintegral_le (ae_of_all P hb) hf
    measurable_const.aemeasurable (by simp [he])
  obtain ⟨x, hx⟩ := ha.exists
  exact ⟨⟨⟨x, hx⟩, by rintro _ ⟨y, rfl⟩; exact hb y⟩, ae_iff_of_countable.mp ha⟩

end Cslib.Probability
