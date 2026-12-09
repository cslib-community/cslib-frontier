/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/Measure/Typeclasses/Probability.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real

/-!
# Union bounds for real-valued measures

The probabilistic method finds an outcome that avoids a family of bad events by checking that
their probabilities sum to less than one. Under a probability measure, an event of probability
below one misses some outcome (`MeasureTheory.exists_notMem_of_measureReal_lt_one`), so the union
bound gives an outcome outside every event `A i`, `i ∈ s`, once `∑ i ∈ s, P(A i) < 1`
(`MeasureTheory.exists_forall_notMem_of_sum_le`). For quantitative tail bounds under any measure or
outer measure, `MeasureTheory.measure_le_add` and `MeasureTheory.measure_le_card_mul` bound `μ E`
from a pointwise cover of `E`; `MeasureTheory.measureReal_le_card_mul` gives the uniform finite
union bound for `μ.real`. None of these statements needs measurability.

## Main results

* `MeasureTheory.measure_le_add`, `MeasureTheory.measure_le_card_mul`: binary and uniform finite
  union bounds for any `OuterMeasureClass` (including `Measure` and `PMF.toOuterMeasure`).
* `MeasureTheory.exists_notMem_of_measureReal_lt_one`: an event of probability below one misses
  some outcome.
* `MeasureTheory.exists_forall_notMem_of_sum_le`: the union bound, as the existence of an outcome
  that avoids every event.
* `MeasureTheory.measureReal_le_card_mul`: uniform finite union bound for `μ.real`.
-/

public section

open Set

namespace MeasureTheory

section OuterMeasureClass

variable {α ι F : Type*} [FunLike F (Set α) ENNReal] [OuterMeasureClass F α]

/-- **Binary union bound**: if every point of `E` belongs to `s` or `t`, then `μ E ≤ μ s + μ t`. -/
theorem measure_le_add (μ : F) {E s t : Set α} (hsub : ∀ x ∈ E, x ∈ s ∨ x ∈ t) :
    μ E ≤ μ s + μ t :=
  (measure_mono (show E ⊆ s ∪ t from fun x hx => hsub x hx)).trans (measure_union_le s t)

/-- **Uniform finite union bound**: if each `B i` (`i ∈ J`) has measure at most `c` and every
point of `E` belongs to some `B i`, then `μ E ≤ J.card * c`. -/
theorem measure_le_card_mul (μ : F) (J : Finset ι) {B : ι → Set α} {E : Set α} {c : ENNReal}
    (hB : ∀ i ∈ J, μ (B i) ≤ c) (hsub : ∀ x ∈ E, ∃ i ∈ J, x ∈ B i) : μ E ≤ J.card * c :=
  ((measure_mono fun x hx => let ⟨_, hi, hxi⟩ := hsub x hx; Set.mem_biUnion hi hxi).trans
    (measure_biUnion_finset_le J B)).trans <|
    (Finset.sum_le_card_nsmul J _ c hB).trans_eq (nsmul_eq_mul _ _)

end OuterMeasureClass

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Under a probability measure, an event of probability below one misses some outcome. -/
theorem exists_notMem_of_measureReal_lt_one {s : Set Ω} (h : P.real s < 1) : ∃ ω, ω ∉ s := by
  by_contra! hall
  simp [eq_univ_of_forall hall] at h

/-- **The union bound.** Under a probability measure, if the events `A i`, `i ∈ s`, have
probabilities at most `b i` and `∑ i ∈ s, b i < 1`, some outcome avoids all of them. -/
theorem exists_forall_notMem_of_sum_le {s : Finset ι} {A : ι → Set Ω} {b : ι → ℝ}
    (hA : ∀ i ∈ s, P.real (A i) ≤ b i) (hb : ∑ i ∈ s, b i < 1) : ∃ ω, ∀ i ∈ s, ω ∉ A i := by
  obtain ⟨ω, hω⟩ := exists_notMem_of_measureReal_lt_one
    (((measureReal_biUnion_finset_le s A).trans (Finset.sum_le_sum hA)).trans_lt hb)
  exact ⟨ω, fun i hi h => hω (mem_biUnion hi h)⟩

/-- **Uniform finite union bound for `μ.real`**: if every outcome in `E` belongs to some bad event
`B i` (`i ∈ J`) and each `B i` has measure at most `c`, then `μ.real E ≤ J.card * c`. -/
theorem measureReal_le_card_mul (μ : Measure Ω) [IsFiniteMeasure μ] (J : Finset ι)
    (B : ι → Set Ω) {E : Set Ω} {c : ℝ}
    (hsub : ∀ x ∈ E, ∃ i ∈ J, x ∈ B i) (hB : ∀ i ∈ J, μ.real (B i) ≤ c) :
    μ.real E ≤ J.card * c :=
  ((measureReal_mono (fun x hx => let ⟨_, hi, hxi⟩ := hsub x hx; Set.mem_biUnion hi hxi)
    (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le J B)).trans <|
    (Finset.sum_le_card_nsmul J _ c hB).trans_eq (nsmul_eq_mul _ _)

end MeasureTheory
