/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.ListUpdate.Uniform.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Pairwise preferences and the lower bound for offline schedules

For two items `x` and `y` the preference `pf x y` is `1` if the two-item problem of `x` and `y` is
cheaper so far when it ends with `x` in front, `0` if both orders cost the same, and `-1`
otherwise. A request moves every preference of the requested item one step towards it. The sum of
the optima of all pairs is a lower bound for the cost of every offline schedule: `lag` counts the
pairs whose order in the offline list is not the preferred one.

## Main definitions

* `Uniform.pfNext`, `Uniform.PfGood`: update and invariant of the preferences.
* `Uniform.inc`: growth of the sum of the pair optima at a request.
* `Uniform.lag`: number of pairs whose order in a list is worse than the preferred one.

## Main results

* `lag_move`, `lag_serve`: a rearrangement and a request change the lag by at most their cost.
* `costFrom_add_le`: a potential that pays for every step within `c * inc` gives the ratio `c`
  against every offline schedule.

## References

* [M. Basiak et al., *A 3.3904-Competitive Online Algorithm for List Update with Uniform
  Costs*][BasiakEtAl2025]
-/

@[expose] public section

namespace Cslib.DataStructure.ListUpdate.Uniform

open Finset Cslib.DataStructure.Online

variable {α : Type}

/-- Preferences after a request to `z`: every preference moves one step towards `z`. -/
def pfNext [DecidableEq α] (pf : α → α → ℤ) (z x y : α) : ℤ :=
  if x = z then (if y = z then 0 else min 1 (pf z y + 1))
  else if y = z then max (-1) (pf x z - 1) else pf x y

/-- Preferences are antisymmetric with values in `{-1, 0, 1}`. -/
structure PfGood (pf : α → α → ℤ) : Prop where
  /-- Exchanging the items negates the preference. -/
  anti : ∀ x y, pf y x = -pf x y
  /-- Preferences are at most `1`. -/
  ub : ∀ x y, pf x y ≤ 1

theorem PfGood.next [DecidableEq α] {pf : α → α → ℤ} (h : PfGood pf) (z : α) :
    PfGood (pfNext pf z) := by
  constructor
  · intro x y
    have h1 := h.anti x y
    have h2 := h.anti z y
    have h3 := h.anti x z
    unfold pfNext
    split_ifs <;> omega
  · intro x y
    have h1 := h.ub x y
    have h2 := h.ub x z
    have h3 := h.ub z y
    unfold pfNext
    split_ifs <;> omega

/-- Growth of the sum of the pair optima at a request to `z`. -/
noncomputable def inc [Fintype α] (pf : α → α → ℤ) (z : α) : ℝ :=
  ∑ y, if pf y z = 1 then (1 : ℝ) else 0

/-- Number of pairs whose order in `l` is worse than the preferred one. -/
noncomputable def lag [Fintype α] [DecidableEq α] (l : List α) (pf : α → α → ℤ) : ℝ :=
  ∑ x, ∑ y, if l.idxOf x < l.idxOf y ∧ pf y x = 1 then (1 : ℝ) else 0

theorem lag_nonneg [Fintype α] [DecidableEq α] (l : List α) (pf : α → α → ℤ) : 0 ≤ lag l pf :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- A rearrangement raises the lag by at most the number of swaps. -/
theorem lag_move [Fintype α] [DecidableEq α] {l : List α} (hl : IsArrangement l) (l' : List α)
    (pf : α → α → ℤ) : lag l' pf ≤ lag l pf + inversions l l' := by
  rw [inversions_comm, inversions_eq_sum, lag, lag, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy; simp
  have hne : l.idxOf x ≠ l.idxOf y := fun h => hxy (hl.idxOf_inj.1 h)
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- One request, served in the list `l`: the pair optima grow by at most the access cost plus the
decrease of the lag. -/
theorem lag_serve [Fintype α] [DecidableEq α] {l : List α} (hl : IsArrangement l)
    {pf : α → α → ℤ} (hp : PfGood pf) (z : α) :
    inc pf z + lag l (pfNext pf z) ≤ lag l pf + (l.idxOf z : ℕ) := by
  have hzz : pf z z = 0 := by have := hp.anti z z; omega
  have h := sum_cross (fun x y =>
    (if l.idxOf x < l.idxOf y ∧ pfNext pf z y x = 1 then (1 : ℝ) else 0)
    - (if l.idxOf x < l.idxOf y ∧ pf y x = 1 then (1 : ℝ) else 0)) z
    (by intro x y hx hy; simp [pfNext, hx, hy]) (by simp)
  simp only [Finset.sum_sub_distrib] at h
  have h' : ∑ y, (((if l.idxOf z < l.idxOf y ∧ pfNext pf z y z = 1 then (1 : ℝ) else 0)
      - (if l.idxOf z < l.idxOf y ∧ pf y z = 1 then (1 : ℝ) else 0))
      + ((if l.idxOf y < l.idxOf z ∧ pfNext pf z z y = 1 then (1 : ℝ) else 0)
      - (if l.idxOf y < l.idxOf z ∧ pf z y = 1 then (1 : ℝ) else 0))
      + (if pf y z = 1 then (1 : ℝ) else 0))
      ≤ ∑ y, if l.idxOf y < l.idxOf z then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : y = z
    · subst hy; simp [hzz]
    have hne : l.idxOf y ≠ l.idxOf z := fun h => hy (hl.idxOf_inj.1 h)
    have h1 := hp.anti z y
    have h2 := hp.ub z y
    have h3 := hp.ub y z
    have hc : pf z y = -1 ∨ pf z y = 0 ∨ pf z y = 1 := by omega
    rcases hc with hc | hc | hc <;> rw [hc] at h1 <;> rcases lt_or_gt_of_ne hne with ho | ho <;>
      simp [pfNext, hy, h1, hc, ho, not_lt_of_gt ho]
  rw [idxOf_eq_sum hl, inc]
  unfold lag
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h h' ⊢
  linarith

/-- **Telescoping.** Let every step of the online strategy `A` cost at most the decrease of the
potential `Φ` plus `c` times the growth of the pair optima. Then `A` pays at most `c` times the cost
of every offline schedule, up to the initial potential and lag. The term `(c - 1) * reqs.length`
says that the bound also holds when a request costs the number of items in front of it. -/
theorem costFrom_add_le [Fintype α] [DecidableEq α] (A : DetStrategy (uniformProblem α)) {c : ℝ}
    (hc : 0 ≤ c) (Φ : A.Mem → ℝ) (pf : A.Mem → α → α → ℤ)
    (hΦ : ∀ m, A.ValidMem m → 0 ≤ Φ m) (hpf : ∀ m, A.ValidMem m → PfGood (pf m))
    (hnext : ∀ m z, pf (A.step m z) = pfNext (pf m) z)
    (hstep : ∀ m z, A.ValidMem m →
      (((A.project m : List α).idxOf z : ℕ) : ℝ)
        + inversions (A.project m : List α) (A.project (A.step m z)) + Φ (A.step m z)
        ≤ Φ m + c * inc (pf m) z)
    {s : List α} (hs : IsArrangement s) {reqs : List α} {states : List (List α)}
    (hv : (uniformProblem α).ValidSchedule s reqs states) {m : A.Mem} (hm : A.ValidMem m) :
    (A.costFrom m reqs : ℝ) + (c - 1) * reqs.length
      ≤ Φ m + c * ((uniformProblem α).scheduleCost s reqs states + lag s (pf m)) := by
  induction hv using Problem.ValidSchedule.induction (P := uniformProblem α) generalizing m with
  | nil s =>
    have h₁ := hΦ m hm
    have h₂ := mul_nonneg hc (lag_nonneg s (pf m))
    have e₁ : A.costFrom m [] = 0 := A.costFrom_nil m
    have e₂ : (uniformProblem α).scheduleCost s [] [] = 0 := rfl
    rw [e₁, e₂, List.length_nil]
    push_cast
    linarith
  | cons s z rs s' ss h _ ih =>
    have h₁ := hstep m z hm
    have h₂ := lag_serve h.1 (hpf m hm) z
    have h₃ := lag_move h.1 s' (pfNext (pf m) z)
    have h₄ := ih h.2 (A.valid_step z hm).1
    rw [hnext] at h₄
    have e₁ : A.costFrom m (z :: rs) = ((A.project m : List α).idxOf z + 1)
        + inversions (A.project m : List α) (A.project (A.step m z))
        + A.costFrom (A.step m z) rs := rfl
    have e₂ : (uniformProblem α).scheduleCost s (z :: rs) (s' :: ss)
        = (s.idxOf z + 1) + inversions s s' + (uniformProblem α).scheduleCost s' rs ss := rfl
    have h₅ := mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hc
    rw [e₁, e₂, List.length_cons]
    push_cast
    linarith

/-- The initial preferences: every item is preferred over the items behind it. -/
def startPf [DecidableEq α] (l : List α) (x y : α) : ℤ :=
  if x = y then 0 else if l.idxOf x < l.idxOf y then 1 else -1

theorem startPf_good [DecidableEq α] {l : List α} (hl : IsArrangement l) :
    PfGood (startPf l) := by
  constructor
  · intro x y
    by_cases h : x = y
    · subst h; simp [startPf]
    · have h₁ : l.idxOf x ≠ l.idxOf y := fun e => h (hl.idxOf_inj.1 e)
      simp only [startPf, h, Ne.symm h, ite_false]
      split_ifs <;> omega
  · intro x y
    simp only [startPf]
    split_ifs <;> omega

theorem lag_startPf [Fintype α] [DecidableEq α] (l : List α) : lag l (startPf l) = 0 := by
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
    ite_eq_right_iff.2 fun h => absurd h ?_
  rintro ⟨h₁, h₂⟩
  by_cases e : y = x
  · simp [startPf, e] at h₂
  · simp [startPf, e, not_lt_of_gt h₁] at h₂

end Cslib.DataStructure.ListUpdate.Uniform
