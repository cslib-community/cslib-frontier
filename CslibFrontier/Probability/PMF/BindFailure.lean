/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind

/-!
# Failure of a continuation after a bad first stage

After a random first stage `p`, a continuation `kernel` reaches `event` with probability at most
the probability that the first stage is bad plus a bound on reaching `event` from its supported
good outcomes. This is `toOuterMeasure_bind_failure_le` stated for the bad set instead of its
complement; it replaces the recurring split of `∑' a, p a * (kernel a).toOuterMeasure event` into
`bad.indicator 1 a + error`.

## Main results

* `Cslib.Probability.PMF.toOuterMeasure_bind_le_of_good`: compare two two-stage experiments guarded
  by a good first-stage predicate, paying the bad first-stage mass and continuation slack.
* `Cslib.Probability.PMF.toOuterMeasure_bind_le_add_of_le`: compare two continuations off a bad
  first-stage event, retaining their pointwise slack.
* `Cslib.Probability.PMF.toOuterMeasure_bind_le_add`: the failure bound for a bad first stage.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {α β : Type*}

/-- A continuation reaches `event` with probability at most that of a bad first stage plus
`error`, when every supported good first-stage outcome leads to `event` with probability at most
`error`. -/
theorem toOuterMeasure_bind_le_add (p : PMF α) (kernel : α → PMF β) (bad : Set α)
    (event : Set β) (error : ℝ≥0∞)
    (hstep : ∀ a ∈ p.support, a ∉ bad → (kernel a).toOuterMeasure event ≤ error) :
    (p.bind kernel).toOuterMeasure event ≤ p.toOuterMeasure bad + error := by
  simpa only [compl_compl] using toOuterMeasure_bind_failure_le p kernel badᶜ event error hstep

/-- Compare two randomized two-stage experiments `μ.bind f` and `ν.bind g` guarded by a good
first-stage predicate `good`. On supported good first-stage outcomes `x`, assume `μ x ≤ ν x` and
`(f x).toOuterMeasure a ≤ (g x).toOuterMeasure b + δ`; outside `good`, pay the mass of
`{x | ¬good x}` under `μ`. -/
theorem toOuterMeasure_bind_le_of_good {γ : Type*} (μ ν : PMF α) (f : α → PMF β) (g : α → PMF γ)
    (a : Set β) (b : Set γ) (good : α → Prop) (δ : ℝ≥0∞)
    (hfirst : ∀ x ∈ μ.support, good x → μ x ≤ ν x)
    (hcont : ∀ x ∈ μ.support, good x → (f x).toOuterMeasure a ≤ (g x).toOuterMeasure b + δ) :
    (μ.bind f).toOuterMeasure a ≤
      (ν.bind g).toOuterMeasure b + δ + μ.toOuterMeasure {x | ¬good x} := by
  classical
  simp only [PMF.toOuterMeasure_bind_apply]
  calc
    ∑' x, μ x * (f x).toOuterMeasure a
      ≤ ∑' x, (ν x * (g x).toOuterMeasure b + μ x * δ + {x | ¬good x}.indicator μ x) := by
          refine tsum_le_tsum fun x => ?_
          by_cases hg : good x
          · by_cases hx : x ∈ μ.support
            · have h1 := mul_le_mul_of_nonneg_left (a := μ x) (hcont x hx hg) zero_le
              have h2 := mul_le_mul_of_nonneg_right (a := (g x).toOuterMeasure b)
                (hfirst x hx hg) zero_le
              rw [mul_add] at h1
              exact h1.trans ((add_le_add h2 le_rfl).trans le_self_add)
            · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
          · rw [Set.indicator_of_mem hg]
            exact (mul_le_of_le_one_right zero_le (toOuterMeasure_le_one _ _)).trans le_add_self
    _ = (∑' x, ν x * (g x).toOuterMeasure b) + δ + μ.toOuterMeasure {x | ¬good x} := by
          rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            PMF.toOuterMeasure_apply]

/-- Compare two randomized continuations after the same first stage. On supported outcomes
outside `bad`, pay the pointwise slack `δ`; outside that guarantee, pay the mass of `bad`. -/
theorem toOuterMeasure_bind_le_add_of_le {γ : Type*} (μ : PMF α) (f : α → PMF β) (g : α → PMF γ)
    (a : Set β) (b : Set γ) (bad : Set α) (δ : ℝ≥0∞)
    (h : ∀ x ∈ μ.support, x ∉ bad → (f x).toOuterMeasure a ≤ (g x).toOuterMeasure b + δ) :
    (μ.bind f).toOuterMeasure a ≤ (μ.bind g).toOuterMeasure b + δ + μ.toOuterMeasure bad := by
  simpa only [not_not, Set.ofPred_mem_eq] using
    toOuterMeasure_bind_le_of_good μ μ f g a b (· ∉ bad) δ (fun _ _ _ => le_rfl) h

end Cslib.Probability.PMF
