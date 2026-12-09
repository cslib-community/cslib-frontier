/-
Copyright (c) 2026 Karn Seth, Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/Integral/Lebesgue/Add.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Double counting a finite family of sets

For a finite family of measurable sets `B i` (`i ∈ I`), the multiplicity
`z ↦ #{i ∈ I | z ∈ B i}`, the number of sets containing `z`, is measurable
(`MeasureTheory.measurable_card_filter_mem`) and its integral is `∑ i ∈ I, μ (B i)`
(`MeasureTheory.lintegral_card_filter_mem`). Consequently, if the sets lie in `T` and every point
of `T` lies in at most `q` of them, then `∑ i ∈ I, μ (B i) ≤ q · μ T`
(`MeasureTheory.sum_measure_le_mul_measure_of_card_le`).

## Main results

* `MeasureTheory.measurable_card_filter_mem`: the multiplicity is measurable.
* `MeasureTheory.lintegral_card_filter_mem`: the integral of the multiplicity is the sum of the
  measures.
* `MeasureTheory.sum_measure_le_mul_measure_of_card_le`: the sum of the measures is at most the
  maximal multiplicity times the measure of a set containing them all.
-/

public section

namespace MeasureTheory

open scoped ENNReal
open Finset

variable {α ι : Type*} {I : Finset ι} {B : ι → Set α} [∀ z i, Decidable (z ∈ B i)]

/-- The multiplicity of a point in a finite family of sets is the sum of the indicators. -/
private theorem natCast_card_filter_mem_eq_sum_indicator (z : α) :
    (#{i ∈ I | z ∈ B i} : ℝ≥0∞) = ∑ i ∈ I, (B i).indicator 1 z := by
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : z ∈ B i <;> simp [h]

variable [MeasurableSpace α]

/-- The multiplicity `z ↦ #{i ∈ I | z ∈ B i}` of a finite family of measurable sets is
measurable. -/
theorem measurable_card_filter_mem (hB : ∀ i ∈ I, MeasurableSet (B i)) :
    Measurable fun z => (#{i ∈ I | z ∈ B i} : ℝ≥0∞) := by
  simp only [natCast_card_filter_mem_eq_sum_indicator]
  exact Finset.measurable_sum I fun i hi => measurable_one.indicator (hB i hi)

/-- **Double counting.** The integral of the multiplicity `z ↦ #{i ∈ I | z ∈ B i}` of a finite
family of measurable sets is the sum of their measures. -/
theorem lintegral_card_filter_mem (μ : Measure α) (hB : ∀ i ∈ I, MeasurableSet (B i)) :
    ∫⁻ z, (#{i ∈ I | z ∈ B i} : ℝ≥0∞) ∂μ = ∑ i ∈ I, μ (B i) := by
  simp only [natCast_card_filter_mem_eq_sum_indicator]
  rw [lintegral_finsetSum _ fun i hi => measurable_one.indicator (hB i hi)]
  exact sum_congr rfl fun i hi => lintegral_indicator_one (hB i hi)

/-- If finitely many measurable sets `B i` lie in a measurable set `T` and every point of `T` lies
in at most `q` of them, then their measures sum to at most `q · μ T`. -/
theorem sum_measure_le_mul_measure_of_card_le (μ : Measure α)
    (hB : ∀ i ∈ I, MeasurableSet (B i)) {T : Set α} (hT : MeasurableSet T)
    (hBT : ∀ i ∈ I, B i ⊆ T) {q : ℕ} (hq : ∀ z ∈ T, #{i ∈ I | z ∈ B i} ≤ q) :
    ∑ i ∈ I, μ (B i) ≤ q * μ T := by
  rw [← lintegral_card_filter_mem μ hB, ← lintegral_indicator_const hT]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ T
  · rw [Set.indicator_of_mem hz]
    exact_mod_cast hq z hz
  · rw [Set.indicator_of_notMem hz, nonpos_iff_eq_zero, Nat.cast_eq_zero, card_eq_zero,
      filter_eq_empty_iff]
    exact fun i hi hzi => hz (hBT i hi hzi)

end MeasureTheory
