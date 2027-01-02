/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import CslibFrontier.Probability.MutualInformation.Projection
import CslibFrontier.Probability.MutualInformation.Kemperman
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# The saddle point of a channel

At finite capacity the golden formula identifies the optimal output
from Kemperman's theorem with the output of any maximizing input.
At infinite capacity both sides follow directly from the golden formula.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, §5.2, pp. 94–95.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountableOrCountablyGenerated X Y]
  (κ : Kernel X Y) [IsMarkovKernel κ] {S : Set (Measure X)}
  (hS : Convex ℝ≥0∞ S) (hp : ∀ P ∈ S, IsProbabilityMeasure P)
  {P : Measure X} (hP : P ∈ S)
  (hmax : IsMaxOn (fun μ => measureMutualInfo (μ ⊗ₘ κ)) S P)

include hS hp hP hmax

/-- Theorem 5.4. At any maximizing input in a convex family of probability laws,
its output minimizes the average divergence, and holding that output fixed the
same input maximizes the average divergence. This includes infinite capacity. -/
theorem saddlePoint_lintegral_klDiv {Q : Measure X} (hQ : Q ∈ S)
    (R : Measure Y) [IsProbabilityMeasure R] :
    (∫⁻ x, klDiv (κ x) (κ ∘ₘ P) ∂Q) ≤ ∫⁻ x, klDiv (κ x) (κ ∘ₘ P) ∂P ∧
    (∫⁻ x, klDiv (κ x) (κ ∘ₘ P) ∂P) ≤ ∫⁻ x, klDiv (κ x) R ∂P := by
  have := hp P hP
  have := hp Q hQ
  rw [lintegral_klDiv_eq_measureMutualInfo_add P, klDiv_self, add_zero,
    lintegral_klDiv_eq_measureMutualInfo_add P]
  refine ⟨?_, le_self_add⟩
  let C := measureMutualInfo (P ⊗ₘ κ)
  by_cases hc : C = ⊤
  · exact le_top.trans_eq hc.symm
  have he : C = ⨆ A : S, measureMutualInfo (A.val ⊗ₘ κ) :=
    le_antisymm (le_iSup_of_le (⟨P, hP⟩ : S) le_rfl) (iSup_le fun A => hmax A.property)
  obtain ⟨T, hT, _⟩ := existsUnique_capacityOutput κ hS hp hc ⟨P, hP⟩ he
  have hb (A : S) : (∫⁻ x, klDiv (κ x) T ∂A.val) ≤ C :=
    (le_iSup (fun B : S => ∫⁻ x, klDiv (κ x) T ∂B.val) A).trans_eq hT
  have heq := le_antisymm (hb ⟨P, hP⟩) ((isLeast_lintegral_klDiv P κ).2
    ⟨T, inferInstance, rfl⟩)
  have ho := ((lintegral_klDiv_eq_measureMutualInfo_iff P (T : Measure Y) κ).mp heq).resolve_left hc
  rw [ho]
  exact hb ⟨Q, hQ⟩

/-- Corollary 5.5. Every feasible output is dominated by the optimal output
at finite capacity, with divergence bounded by the capacity. -/
theorem klDiv_output_le_of_isMaxOn {Q : Measure X} (hQ : Q ∈ S)
    (hc : measureMutualInfo (P ⊗ₘ κ) ≠ ⊤) :
    klDiv (κ ∘ₘ Q) (κ ∘ₘ P) ≤ measureMutualInfo (P ⊗ₘ κ) ∧ (κ ∘ₘ Q) ≪ (κ ∘ₘ P) := by
  have := hp P hP
  have := hp Q hQ
  have h := (saddlePoint_lintegral_klDiv κ hS hp hP hmax hQ (κ ∘ₘ P)).1
  rw [lintegral_klDiv_eq_measureMutualInfo_add, lintegral_klDiv_eq_measureMutualInfo_add,
    klDiv_self, add_zero] at h
  have he := le_add_self.trans h
  exact ⟨he, (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top hc he)).1⟩

/-- Corollary 5.5. At finite capacity all maximizing inputs have the same output. -/
theorem output_eq_of_isMaxOn {Q : Measure X} (hQ : Q ∈ S)
    (hopt : IsMaxOn (fun μ => measureMutualInfo (μ ⊗ₘ κ)) S Q)
    (hc : measureMutualInfo (P ⊗ₘ κ) ≠ ⊤) : κ ∘ₘ Q = κ ∘ₘ P := by
  have := hp P hP
  have := hp Q hQ
  have h := (saddlePoint_lintegral_klDiv κ hS hp hP hmax hQ (κ ∘ₘ P)).1
  rw [lintegral_klDiv_eq_measureMutualInfo_add P, klDiv_self, add_zero] at h
  have he : measureMutualInfo (Q ⊗ₘ κ) = measureMutualInfo (P ⊗ₘ κ) :=
    le_antisymm (hmax hQ) (hopt hP)
  have hl := (isLeast_lintegral_klDiv Q κ).2
    (show _ from ⟨κ ∘ₘ P, inferInstance, rfl⟩)
  exact ((lintegral_klDiv_eq_measureMutualInfo_iff Q (κ ∘ₘ P) κ).mp
    (le_antisymm (h.trans_eq he.symm) hl)).resolve_left (he ▸ hc)

/-- Corollary 5.6. The minimum over reference laws of the worst feasible
conditional divergence equals the maximum information. The output of a
maximizer attains the minimum, even at infinite capacity. -/
theorem iSup_lintegral_klDiv_output_eq_of_isMaxOn :
    (⨆ Q ∈ S, ∫⁻ x, klDiv (κ x) (κ ∘ₘ P) ∂Q) = measureMutualInfo (P ⊗ₘ κ) := by
  have := hp P hP
  have he := lintegral_klDiv_eq_measureMutualInfo_add P (κ ∘ₘ P) κ
  rw [klDiv_self, add_zero] at he
  refine le_antisymm (iSup_le fun Q => iSup_le fun hQ => ?_)
    (le_iSup_of_le P (le_iSup_of_le hP he.ge))
  exact (saddlePoint_lintegral_klDiv κ hS hp hP hmax hQ (κ ∘ₘ P)).1.trans_eq he

omit hS hp hP hmax in
/-- [PolyanskiyWu2025], CUP prepublication 2024-08-16, Corollary 5.8, p. 97.
Capacity is bounded by information radius, which is bounded by the KL diameter.
No maximizing input or minimizing reference is required. -/
theorem capacity_le_radius_le_diameter [Nonempty X] :
    (⨆ P : ProbabilityMeasure X, measureMutualInfo ((P : Measure X) ⊗ₘ κ)) ≤
      ⨅ R : ProbabilityMeasure Y, ⨆ x, klDiv (κ x) (R : Measure Y) ∧
    (⨅ R : ProbabilityMeasure Y, ⨆ x, klDiv (κ x) (R : Measure Y)) ≤
      ⨆ x, ⨆ y, klDiv (κ x) (κ y) := by
  constructor
  · exact le_iInf fun R => (isLeast_iSup_klDiv κ rfl).2 ⟨R, rfl⟩
  obtain ⟨y⟩ := ‹Nonempty X›
  refine iInf_le_of_le (⟨κ y, inferInstance⟩ : ProbabilityMeasure Y) (iSup_le fun x => ?_)
  exact le_iSup_of_le x (le_iSup_of_le y le_rfl)

end Cslib.Probability
