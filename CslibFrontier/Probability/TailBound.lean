/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.MeasureTheory.Measure.Real
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Uniform finite union bounds for tail estimates

Helper lemmas packaging the standard union-bound step that turns per-event probability bounds into a
bound on a covered failure event, without intermediate `Set.ext` / `Finset.sum_const` /
`ENNReal.toReal_le_add` plumbing.

## Main results

* `MeasureTheory.measureReal_le_card_mul`: uniform finite union bound for `μ.real`.
* `Cslib.Probability.PMF.toOuterMeasure_toReal_le_card_mul`: uniform finite union bound for
  `(p.toOuterMeasure ·).toReal`.
* `Cslib.Probability.PMF.toOuterMeasure_toReal_le_add`: binary union bound for
  `(p.toOuterMeasure ·).toReal`.
-/

public section

namespace MeasureTheory

/-- **Uniform finite union bound for `μ.real`**: if every outcome in `E` belongs to some bad event
`B i` (`i ∈ J`) and each `B i` has probability at most `c`, then `μ.real E ≤ J.card * c`. -/
theorem measureReal_le_card_mul {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (J : Finset ι) (B : ι → Set Ω) {E : Set Ω} {c : ℝ}
    (hsub : ∀ x ∈ E, ∃ i ∈ J, x ∈ B i) (hB : ∀ i ∈ J, μ.real (B i) ≤ c) :
    μ.real E ≤ J.card * c :=
  ((measureReal_mono (fun x hx => let ⟨_, hi, hxi⟩ := hsub x hx; Set.mem_biUnion hi hxi)
    (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le J B)).trans <|
    (Finset.sum_le_card_nsmul J _ c hB).trans_eq (nsmul_eq_mul _ _)

end MeasureTheory

namespace Cslib.Probability.PMF

/-- **Uniform finite union bound for real-valued `PMF` probabilities**: if every outcome in `E`
belongs to some bad event `B i` (`i ∈ J`) and each `B i` has probability at most `c`, then
`(p.toOuterMeasure E).toReal ≤ J.card * c`. -/
theorem toOuterMeasure_toReal_le_card_mul {α ι : Type*} (p : PMF α) (J : Finset ι)
    (B : ι → Set α) {E : Set α} {c : ℝ} (hsub : ∀ x ∈ E, ∃ i ∈ J, x ∈ B i)
    (hB : ∀ i ∈ J, (p.toOuterMeasure (B i)).toReal ≤ c) :
    (p.toOuterMeasure E).toReal ≤ J.card * c :=
  ((ENNReal.toReal_mono (toOuterMeasure_ne_top p _)
    (p.toOuterMeasure.mono fun x hx =>
      let ⟨_, hi, hxi⟩ := hsub x hx; Set.mem_biUnion hi hxi)).trans
    (toOuterMeasure_toReal_biUnion_finset_le p J B)).trans <|
    (Finset.sum_le_card_nsmul J _ c hB).trans_eq (nsmul_eq_mul _ _)

/-- **Binary union bound for real-valued `PMF` probabilities**: if `E` is covered by `s` and `t`,
then `(p.toOuterMeasure E).toReal ≤ (p.toOuterMeasure s).toReal + (p.toOuterMeasure t).toReal`. -/
theorem toOuterMeasure_toReal_le_add {α : Type*} (p : PMF α) {E s t : Set α}
    (hsub : ∀ x ∈ E, x ∈ s ∨ x ∈ t) :
    (p.toOuterMeasure E).toReal ≤ (p.toOuterMeasure s).toReal + (p.toOuterMeasure t).toReal :=
  (ENNReal.toReal_mono (toOuterMeasure_ne_top p _)
    (p.toOuterMeasure.mono (s₁ := E) (s₂ := s ∪ t) hsub)).trans <|
    ENNReal.toReal_le_add (MeasureTheory.measure_union_le s t)
      (toOuterMeasure_ne_top p s) (toOuterMeasure_ne_top p t)

end Cslib.Probability.PMF
