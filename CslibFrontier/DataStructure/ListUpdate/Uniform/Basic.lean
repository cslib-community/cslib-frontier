/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.ListUpdate.MoveToFront
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# List update with uniform swap cost: the cost model

In the uniform cost model of [Basiak et al.][BasiakEtAl2025] a request to `r` is served in the
current list and costs the position of `r` there. Afterwards the list may be rearranged, and every
swap of two neighbouring items costs `1`, also when the requested item moves forward.

## Relation to `ListUpdate.problem`

`ListUpdate.stepCost s r s'` charges the position of `r` in the *new* list `s'` plus the inversions
between `s` and `s'`. Moving the requested item forward is therefore free in effect: move-to-front
pays `s.idxOf r + 1` (`stepCost_moveToFront`). Here `uniformStepCost s r s'` charges the position
of `r` in the *old* list `s` plus the inversions, and move-to-front pays `2 * s.idxOf r + 1`
(`uniformStepCost_moveToFront`). Arrangements and inversions are those of
`CslibFrontier.DataStructure.ListUpdate.Basic`.

## Main definitions

* `Uniform.uniformStepCost`, `Uniform.uniformProblem`: the cost model as an `Online.Problem`.
* `Uniform.byKey`: the arrangement that sorts the items by integer keys.

## Main results

* `uniformStepCost_moveToFront`: the cost of moving the requested item to the front.
* `validSchedule_replicate`, `length_le_scheduleCost`: every request sequence has a valid offline
  schedule, and every valid schedule pays at least `1` per request.
* `idxOf_byKey_lt`, `byKey_eq`: sorting by keys gives the order of the keys.

## References

* [M. Basiak et al., *A 3.3904-Competitive Online Algorithm for List Update with Uniform
  Costs*][BasiakEtAl2025]
-/

public section

namespace Cslib.DataStructure.ListUpdate.Uniform

open Finset Cslib.DataStructure.Online

variable {α : Type}

/-- Cost of serving `r` in the list `s` and then rearranging `s` to `s'`: the 1-based position of
`r` in `s` plus one for every swap of neighbouring items. -/
@[expose] def uniformStepCost [Fintype α] [DecidableEq α] (s : List α) (r : α) (s' : List α) :
    Nat :=
  (s.idxOf r + 1) + inversions s s'

/-- List update with uniform swap cost as an `Online.Problem`. -/
abbrev uniformProblem (α : Type) [Fintype α] [DecidableEq α] : Problem where
  State := List α
  Req := α
  ValidInit := IsArrangement
  ValidStep s _ s' := IsArrangement s ∧ IsArrangement s'
  stepCost := uniformStepCost

/-- Moving the requested item to the front costs almost twice its position, while it costs
`l.idxOf r + 1` in `ListUpdate.problem`. -/
theorem uniformStepCost_moveToFront [Fintype α] [DecidableEq α] {l : List α}
    (hl : IsArrangement l) (r : α) :
    uniformStepCost l r (moveToFront r l) = 2 * l.idxOf r + 1 := by
  have h := stepCost_moveToFront hl r
  have h0 : (moveToFront r l).idxOf r = 0 := by simp [moveToFront]
  rw [stepCost, h0] at h
  rw [uniformStepCost]
  omega

/-- Keeping the list unchanged is a valid offline schedule for every request sequence. -/
theorem validSchedule_replicate [Fintype α] [DecidableEq α] {s : List α} (hs : IsArrangement s)
    (reqs : List α) :
    (uniformProblem α).ValidSchedule s reqs (List.replicate reqs.length s) := by
  induction reqs with
  | nil => trivial
  | cons r rs ih => exact ⟨⟨hs, hs⟩, ih⟩

/-- Every valid schedule pays at least `1` per request. -/
theorem length_le_scheduleCost [Fintype α] [DecidableEq α] {s : List α} {reqs : List α}
    {states : List (List α)} (hv : (uniformProblem α).ValidSchedule s reqs states) :
    reqs.length ≤ (uniformProblem α).scheduleCost s reqs states := by
  induction hv using Problem.ValidSchedule.induction (P := uniformProblem α) with
  | nil => exact Nat.zero_le _
  | cons s r rs s' ss _ _ ih =>
    change rs.length + 1 ≤ uniformStepCost s r s' + (uniformProblem α).scheduleCost s' rs ss
    rw [uniformStepCost]
    omega

/-! ### Positions and inversions as sums -/

/-- The position of an item is the number of items in front of it. -/
theorem idxOf_eq_sum [Fintype α] [DecidableEq α] {l : List α} (hl : IsArrangement l) (x : α) :
    ((l.idxOf x : ℕ) : ℝ) = ∑ y, if l.idxOf y < l.idxOf x then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, card_filter_idxOf_lt hl x]

/-- The inversion count as a double sum. -/
theorem inversions_eq_sum [Fintype α] [DecidableEq α] (l l' : List α) :
    ((inversions l l' : ℕ) : ℝ) = ∑ x, ∑ y,
      if l.idxOf x < l.idxOf y ∧ l'.idxOf y < l'.idxOf x then (1 : ℝ) else 0 := by
  rw [inversions, inversionSet, ← Finset.sum_product', Finset.sum_boole]
  rfl

/-- A double sum of terms that vanish away from the row and the column of `z`. -/
theorem sum_cross [Fintype α] (D : α → α → ℝ) (z : α)
    (h0 : ∀ x y, x ≠ z → y ≠ z → D x y = 0) (hz : D z z = 0) :
    ∑ x, ∑ y, D x y = ∑ y, (D z y + D y z) := by
  classical
  have h : ∀ x y, D x y = (if x = z then D z y else 0) + (if y = z then D x z else 0) := by
    intro x y
    by_cases hx : x = z <;> by_cases hy : y = z
    · subst hx; subst hy; simp [hz]
    · subst hx; simp [hy]
    · subst hy; simp [hx]
    · simp [hx, hy, h0 x y hx hy]
  calc ∑ x, ∑ y, D x y
      = ∑ x, ∑ y, ((if x = z then D z y else 0) + (if y = z then D x z else 0)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h x y
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
        congr 1
        rw [Finset.sum_comm]
        simp

/-! ### Arrangements from integer keys -/

/-- The items sorted by their keys, smallest key first. -/
noncomputable def byKey [Fintype α] (f : α → ℤ) : List α :=
  (Finset.univ : Finset α).toList.mergeSort fun x y => decide (f x ≤ f y)

theorem isArrangement_byKey [Fintype α] (f : α → ℤ) : IsArrangement (byKey f) := by
  have hp : (byKey f).Perm (Finset.univ : Finset α).toList := List.mergeSort_perm _ _
  exact ⟨hp.nodup_iff.2 (Finset.nodup_toList _),
    fun x => hp.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ x))⟩

/-- For distinct keys, positions in `byKey f` are ordered as the keys. -/
theorem idxOf_byKey_lt [Fintype α] [DecidableEq α] {f : α → ℤ} (hf : Function.Injective f)
    (x y : α) : (byKey f).idxOf x < (byKey f).idxOf y ↔ f x < f y := by
  have hl := isArrangement_byKey f
  have hs : (byKey f).Pairwise fun a b => decide (f a ≤ f b) = true :=
    List.pairwise_mergeSort (fun a b c h₁ h₂ => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have key : ∀ a b : α, (byKey f).idxOf a < (byKey f).idxOf b → f a < f b := by
    intro a b hab
    have h := List.pairwise_iff_getElem.1 hs _ _ (List.idxOf_lt_length_iff.2 (hl.2 a))
      (List.idxOf_lt_length_iff.2 (hl.2 b)) hab
    simp only [List.getElem_idxOf, decide_eq_true_eq] at h
    refine lt_of_le_of_ne h fun he => ?_
    rw [hf he] at hab
    exact lt_irrefl _ hab
  refine ⟨key x y, fun h => ?_⟩
  rcases lt_trichotomy ((byKey f).idxOf x) ((byKey f).idxOf y) with h₁ | h₁ | h₁
  · exact h₁
  · rw [hl.idxOf_inj.1 h₁] at h
    exact absurd h (lt_irrefl _)
  · exact absurd h (lt_asymm (key y x h₁))

/-- Two arrangements with the same comparisons are equal. -/
theorem arrangement_ext [DecidableEq α] {l l' : List α}
    (hl : IsArrangement l) (hl' : IsArrangement l')
    (h : ∀ x y, l.idxOf x < l.idxOf y ↔ l'.idxOf x < l'.idxOf y) : l = l' := by
  have : Fintype α := ⟨l.toFinset, fun x => List.mem_toFinset.2 (hl.2 x)⟩
  have hpos : ∀ x, l.idxOf x = l'.idxOf x := fun x => by
    rw [← card_filter_idxOf_lt hl x, ← card_filter_idxOf_lt hl' x]
    simp only [h]
  refine List.ext_getElem (hl.length_eq.trans hl'.length_eq.symm) fun i h₁ h₂ => ?_
  have h₃ : l'.idxOf l[i] = i := by rw [← hpos, hl.1.idxOf_getElem]
  have h₄ := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (hl'.2 l[i]))
  simp only [h₃] at h₄
  exact h₄.symm

/-- Keys that are ordered as the positions in `l` give back `l`. -/
theorem byKey_eq [Fintype α] [DecidableEq α] {l : List α} (hl : IsArrangement l) {f : α → ℤ}
    (hf : Function.Injective f) (h : ∀ x y, f x < f y ↔ l.idxOf x < l.idxOf y) : byKey f = l :=
  arrangement_ext (isArrangement_byKey f) hl fun x y =>
    (idxOf_byKey_lt hf x y).trans (h x y)

end Cslib.DataStructure.ListUpdate.Uniform
