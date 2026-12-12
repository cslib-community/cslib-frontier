/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Cover
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Saturation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Minimum variable degree versus deficiency

In positive dimension, suppose every declared coordinate has degree at least
a positive integer `d < 2^(a+1)`. A minimal cover then has at least `n + d - a` cells.
Saturate the cover and split a variable of least degree on the side deleting more rows.
If this deletes `p` rows, the new degree target is `max 1 (d - p)`. It is at most half
the original target, rounded up, and it stays positive even at the last split.

## Main results

* `IsMinimalCover.degree_bound` bounds all finite minimal covers.
* `IsMinimalCover.exists_degree_le_log` and `IsMinimalCover.pointCount_le_log` give
  logarithmic bounds on minimum variable degree and singleton cell count.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset PartialAssignment Function

variable {ι : Type*} {P : Finset (PartialAssignment ι)} {D : PartialAssignment ι}

private theorem degree_split (P : Finset (PartialAssignment ι)) (i : ι) :
    (P.filter fun ρ => ρ i = some false).card + (P.filter fun ρ => ρ i = some true).card =
      degree P i := by
  simp only [degree, Finset.card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun ρ _ => by cases ρ i with
    | none => simp
    | some b => cases b <;> simp

private theorem degree_loss (P : Finset (PartialAssignment ι)) (i : ι) (b : Bool) (j : ι) :
    degree P j ≤ degree (P.filter fun ρ => ρ i ≠ some b) j +
      (P.filter fun ρ => ρ i = some b).card := by
  rw [degree, degree, filter_filter]
  simp only [Finset.card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro ρ hρ
  by_cases hi : ρ i = some b <;> by_cases hj : ρ j = none <;> simp [hi, hj]

/-- A free coordinate used in a minimal cover must occur with both signs. -/
theorem IsMinimalOn.both_signs (h : IsMinimalOn P D) {i : ι} (hi : D i = none)
    (hp : 0 < degree P i) (b : Bool) :
    0 < (P.filter fun ρ => ρ i = some b).card := by
  classical
  obtain ⟨ρ, hr⟩ := card_pos.mp hp
  obtain ⟨hr, hn⟩ := mem_filter.mp hr
  by_cases he : ρ i = some b
  · exact card_pos.mpr ⟨ρ, mem_filter.mpr ⟨hr, he⟩⟩
  obtain ⟨x, hx, _, hu⟩ := h.witness ρ hr
  let y := update x i b
  have hy : D.Agrees y := by
    intro j c hj
    have hne : j ≠ i := by rintro rfl; simp [hi] at hj
    exact (update_of_ne hne ..).trans (hx _ _ hj)
  obtain ⟨σ, hs, hb⟩ := h.covers y hy
  apply card_pos.mpr
  refine ⟨σ, mem_filter.mpr ⟨hs, ?_⟩⟩
  by_cases hfree : σ i = none
  · have hax : σ.Agrees x := by
      intro j c hj
      have hne : j ≠ i := by rintro rfl; simp [hfree] at hj
      exact (update_of_ne hne ..).symm.trans (hb _ _ hj)
    exact (hn ((hu _ hs hax) ▸ hfree)).elim
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hfree
  exact hc.trans (congrArg some ((hb _ _ hc).symm.trans (update_self ..)))

private theorem larger_side (h : IsMinimalOn P D) {i : ι} (hi : D i = none)
    (hp : 0 < degree P i) :
    ∃ b : Bool, let p := (P.filter fun ρ => ρ i = some (!b)).card
                degree P i ≤ 2 * p ∧ p < degree P i := by
  have hf := h.both_signs hi hp false
  have ht := h.both_signs hi hp true
  have he := degree_split P i
  rcases le_total (P.filter fun ρ => ρ i = some false).card
      (P.filter fun ρ => ρ i = some true).card with hl | hl
  · exact ⟨false, by simp only [Bool.not_false]; omega⟩
  · exact ⟨true, by simp only [Bool.not_true]; omega⟩

variable [Fintype ι]

private theorem relative_bound {P : Finset (PartialAssignment ι)} {D : PartialAssignment ι}
    (h : IsMinimalOn P D) {a d : ℕ} (hd : 0 < d)
    (hm : d ≤ P.card) (ha : d < 2 ^ (a + 1)) (hg : ∀ i ∈ D.free, d ≤ degree P i) :
    D.free.card + d ≤ P.card + a := by
  classical
  by_cases h0 : D.free = ∅
  · simp only [h0, card_empty]; omega
  obtain ⟨Q, hQ, hc, hle⟩ := h.exists_saturated
  obtain ⟨i, hi, hmin⟩ := exists_min_image D.free (degree Q) (ne_empty_iff_nonempty.mp h0)
  have hdi := (hg i hi).trans (hle i)
  obtain ⟨b, hb⟩ := larger_side hQ.toIsMinimalOn (mem_free.mp hi) (hd.trans_le hdi)
  let p := (Q.filter fun ρ => ρ i = some (!b)).card
  let R := Q.filter fun ρ => ρ i ≠ some (!b)
  change degree Q i ≤ 2 * p ∧ p < degree Q i at hb
  have hp : R.card + p = Q.card := by
    rw [add_comm]
    exact card_filter_add_card_filter_not (s := Q) (fun ρ => ρ i = some (!b))
  have hr : IsMinimalOn R (update D i (some b)) := hQ.restrict (mem_free.mp hi) b
  have he : (PartialAssignment.free (update D i (some b))).card + 1 = D.free.card := by
    rw [free_update, card_erase_add_one hi]
  have hdg : ∀ j ∈ (PartialAssignment.free (update D i (some b))), max 1 (d - p) ≤ degree R j := by
    rw [free_update]
    intro j hj
    have h1 := hmin j (mem_of_mem_erase hj)
    have h2 : degree Q j ≤ degree R j + p := degree_loss Q i (!b) j
    omega
  have hl : max 1 (d - p) ≤ R.card := by
    have := card_pos.mpr hr.nonempty
    omega
  have hh : max 1 (d - p) < 2 ^ (a - 1 + 1) := by
    rw [pow_succ] at ha
    cases a with
    | zero => simp at ha ⊢; omega
    | succ a =>
      rw [Nat.add_sub_cancel]
      have := Nat.one_lt_pow (Nat.succ_ne_zero a) (by decide : 1 < 2)
      omega
  have ih := relative_bound hr (by omega : 0 < max 1 (d - p)) hl hh hdg
  by_cases ha0 : a = 0
  · subst a
    have hd1 : d < 2 := by simpa using ha
    omega
  omega
termination_by D.free.card
decreasing_by omega

/-- A lower bound on every degree forces a lower bound on deficiency. -/
theorem IsMinimalCover.degree_bound [Nonempty ι] (h : IsMinimalCover P) {a d : ℕ}
    (hd : 0 < d) (ha : d < 2 ^ (a + 1)) (hg : ∀ i, d ≤ degree P i) :
    Fintype.card ι + d ≤ P.card + a := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hm := (hg i).trans (degree_le_card P i)
  simpa using relative_bound h hd hm ha (fun j _ => hg j)

/-- Some variable in a minimal cover of deficiency at most `k` has degree at most
`k + 1 + ⌊log₂ k⌋`. -/
theorem IsMinimalCover.exists_degree_le_log [Nonempty ι] (h : IsMinimalCover P) {k : ℕ}
    (hk : P.card ≤ Fintype.card ι + k) : ∃ i, degree P i ≤ k + 1 + Nat.log 2 k := by
  by_contra! hgt
  let a := Nat.log 2 k
  have hpow : k + 1 + a + 1 < 2 ^ (a + 1 + 1) := by
    have he : k < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by decide) k
    have := Nat.lt_two_pow_self (n := a + 1)
    rw [pow_succ]
    omega
  have := h.degree_bound (by omega) hpow hgt
  omega

/-- The degree bound caps the point count for every minimal cover of deficiency at most `k`. -/
theorem IsMinimalCover.pointCount_le_log [DecidableEq ι] (h : IsMinimalCover P) {k : ℕ}
    (hk : P.card ≤ Fintype.card ι + k) :
    pointCount P ≤ k + 1 + Nat.log 2 k := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have := card_filter_le P (fun ρ => ρ.free = ∅)
    rw [Fintype.card_eq_zero] at hk
    unfold pointCount
    omega
  | inr hn =>
    obtain ⟨i, hi⟩ := h.exists_degree_le_log hk
    exact (pointCount_le_degree P i).trans hi

end Cslib.BitString.SubcubePartition
