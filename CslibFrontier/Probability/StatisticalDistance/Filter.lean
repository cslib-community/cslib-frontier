/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.PMF.Event

/-!
# Statistical closeness under conditioning (`PMF.filter`)

Any distribution `μ : PMF α` is within statistical distance `ε` (`CloseTo`) of its conditioned
distribution `μ.filter s hs` whenever the complement `sᶜ` has probability at most `ε`.

## Main results

* `Cslib.Probability.closeTo_self_filter_of_le`: closeness of `μ` to `μ.filter s hs`.
-/

public section

open scoped ENNReal

namespace Cslib.Probability

/-- Any distribution `μ` is within statistical distance `ε` (`CloseTo`) of `μ` conditioned on `s`,
whenever `μ.toOuterMeasure sᶜ ≤ ε`. -/
theorem closeTo_self_filter_of_le {α : Type*} (μ : PMF α) (s : Set α)
    (hs : ∃ a ∈ s, a ∈ μ.support) {ε : ℝ≥0∞} (hle : μ.toOuterMeasure sᶜ ≤ ε) :
    CloseTo μ (μ.filter s hs) ε := by
  refine (CloseTo.of_one_sub_mul_le (ε := μ.toOuterMeasure sᶜ) fun a => ?_).mono hle
  have hsum : μ.toOuterMeasure s + μ.toOuterMeasure sᶜ = 1 :=
    PMF.toOuterMeasure_add_compl_ennreal μ s
  have h1sub : 1 - μ.toOuterMeasure sᶜ = μ.toOuterMeasure s := by
    rw [← hsum, ENNReal.add_sub_cancel_right (PMF.toOuterMeasure_ne_top μ _)]
  have hs0 : μ.toOuterMeasure s ≠ 0 := by
    obtain ⟨a, ha, has⟩ := hs
    rw [ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
    exact ⟨a, has, ha⟩
  rw [h1sub, PMF.filter_apply, ← PMF.toOuterMeasure_apply]
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha, ← mul_assoc, mul_comm (μ.toOuterMeasure s) (μ a), mul_assoc,
      ENNReal.mul_inv_cancel hs0 (PMF.toOuterMeasure_ne_top μ _), mul_one]
  · simp [ha]

end Cslib.Probability
