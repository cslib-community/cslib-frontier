/-
Copyright (c) 2026 Samuel Schlesinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Renfei Zhou
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Init
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Event

/-!
# Pushforward events, complements, and support calculus for discrete distributions

Direct event-probability identities for `PMF.toOuterMeasure` complementing
`CslibFrontier.Probability.PMF.Event`:

* **Pushforward masses as fiber events**: `(p.map f) b = p.toOuterMeasure {a | f a = b}`
  (`map_apply_eq_toOuterMeasure`), with decidable-predicate forms (`map_decide_apply_true`,
  `map_decide_apply_false`) and support-restricted upper bounds (`map_apply_le_toOuterMeasure`).
* **Complementation**: explicit subtraction laws `p.toOuterMeasure sᶜ = 1 - p.toOuterMeasure s`
  (`toOuterMeasure_compl`) and `(p.toOuterMeasure sᶜ).toReal = 1 - (p.toOuterMeasure s).toReal`
  (`toOuterMeasure_toReal_compl`), together with failure-to-success inversion bounds
  (`one_sub_le_toOuterMeasure_compl`, `one_sub_le_toOuterMeasure_of_compl_le`).
* **Support-conditioned event calculus**: congruence (`toOuterMeasure_congr_on_support`),
  real-valued monotonicity (`toOuterMeasure_toReal_mono_on_support`), and vanishing
  (`toOuterMeasure_eq_zero_of_forall_notMem_support`) depending only on `p.support`.

## Main results

* `Cslib.Probability.PMF.map_apply_eq_toOuterMeasure`,
  `Cslib.Probability.PMF.map_decide_apply_true`,
  `Cslib.Probability.PMF.map_decide_apply_false`,
  `Cslib.Probability.PMF.map_apply_le_toOuterMeasure`: pushforward point masses via preimage events.
* `Cslib.Probability.PMF.toOuterMeasure_compl`,
  `Cslib.Probability.PMF.one_sub_le_toOuterMeasure_compl`,
  `Cslib.Probability.PMF.one_sub_le_toOuterMeasure_of_compl_le`,
  `Cslib.Probability.PMF.toOuterMeasure_toReal_compl`: complementation and failure-to-success
  inversion.
* `Cslib.Probability.PMF.toOuterMeasure_congr_on_support`,
  `Cslib.Probability.PMF.toOuterMeasure_toReal_mono_on_support`,
  `Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support`: support-restricted
  event congruence, monotonicity, and vanishing.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {α β : Type*}

/-- The pushforward point mass `(p.map f) b` equals the probability of the fiber `{a | f a = b}`. -/
theorem map_apply_eq_toOuterMeasure (p : PMF α) (f : α → β) (b : β) :
    (p.map f) b = p.toOuterMeasure {a | f a = b} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

/-- Pushing forward a decidable predicate evaluates `true` to the event probability. -/
theorem map_decide_apply_true (p : PMF α) (P : α → Prop) [DecidablePred P] :
    (p.map fun a => decide (P a)) true = p.toOuterMeasure {a | P a} := by
  rw [map_apply_eq_toOuterMeasure]
  simp only [decide_eq_true_eq]

/-- Pushing forward a decidable predicate evaluates `false` to the negated event probability. -/
theorem map_decide_apply_false (p : PMF α) (P : α → Prop) [DecidablePred P] :
    (p.map fun a => decide (P a)) false = p.toOuterMeasure {a | ¬ P a} := by
  rw [map_apply_eq_toOuterMeasure]
  simp only [decide_eq_false_iff_not]

/-- A pushforward point mass `(p.map f) b` is bounded by `p.toOuterMeasure s` whenever every
supported preimage of `b` lies in `s`. -/
theorem map_apply_le_toOuterMeasure (p : PMF α) (f : α → β) (b : β) {s : Set α}
    (h : ∀ a ∈ p.support, f a = b → a ∈ s) :
    (p.map f) b ≤ p.toOuterMeasure s := by
  rw [map_apply_eq_toOuterMeasure]
  exact p.toOuterMeasure_mono fun a ⟨hf, hs⟩ => h a hs hf

/-- The probability of a complement event is `1 - p.toOuterMeasure s`. -/
theorem toOuterMeasure_compl (p : PMF α) (s : Set α) :
    p.toOuterMeasure sᶜ = 1 - p.toOuterMeasure s := by
  rw [← toOuterMeasure_add_compl_ennreal p s,
    ENNReal.add_sub_cancel_left (toOuterMeasure_ne_top p s)]

/-- Complementary lower bound for discrete `PMF` outer measure: if `p.toOuterMeasure s ≤ δ`, then
`1 - δ ≤ p.toOuterMeasure sᶜ`. -/
theorem one_sub_le_toOuterMeasure_compl (p : PMF α) (s : Set α) {δ : ℝ≥0∞}
    (hδ : p.toOuterMeasure s ≤ δ) :
    1 - δ ≤ p.toOuterMeasure sᶜ := by
  rw [toOuterMeasure_compl]
  exact tsub_le_tsub_left hδ 1

/-- If the complement event has probability at most `δ`, then the event has probability at least
`1 - δ`. -/
theorem one_sub_le_toOuterMeasure_of_compl_le (p : PMF α) (s : Set α) {δ : ℝ≥0∞}
    (hδ : p.toOuterMeasure sᶜ ≤ δ) :
    1 - δ ≤ p.toOuterMeasure s := by
  simpa only [compl_compl] using one_sub_le_toOuterMeasure_compl p sᶜ hδ

/-- In real-valued probabilities, the complement event has probability
`1 - (p.toOuterMeasure s).toReal`. -/
theorem toOuterMeasure_toReal_compl (p : PMF α) (s : Set α) :
    (p.toOuterMeasure sᶜ).toReal = 1 - (p.toOuterMeasure s).toReal :=
  eq_sub_of_add_eq' (toOuterMeasure_toReal_add_compl p s)

/-- Events agreeing on the support of `p` have equal probability. -/
theorem toOuterMeasure_congr_on_support (p : PMF α) {s t : Set α}
    (h : ∀ a ∈ p.support, a ∈ s ↔ a ∈ t) :
    p.toOuterMeasure s = p.toOuterMeasure t :=
  p.toOuterMeasure_apply_eq_of_inter_support_eq <| Set.ext fun a => and_congr_left (h a)

/-- Support-restricted monotonicity for real-valued event probabilities, without a finiteness side
condition. -/
theorem toOuterMeasure_toReal_mono_on_support (p : PMF α) {s t : Set α}
    (h : ∀ a ∈ p.support, a ∈ s → a ∈ t) :
    (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure t).toReal :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top p t)
    (p.toOuterMeasure_mono fun a ⟨hs, hsupp⟩ => h a hsupp hs)

/-- An event disjoint from the support of `p` has probability zero. -/
theorem toOuterMeasure_eq_zero_of_forall_notMem_support (p : PMF α) {s : Set α}
    (h : ∀ a ∈ p.support, a ∉ s) :
    p.toOuterMeasure s = 0 :=
  (PMF.toOuterMeasure_apply_eq_zero_iff p s).mpr (Set.disjoint_left.mpr h)

end Cslib.Probability.PMF
