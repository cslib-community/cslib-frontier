/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Fin.Basic

/-!
# Run heads of a sorted key array

The first slot of a run can be detected using only its predecessor.
When the keys are monotone, the run heads have distinct keys and each
key present in the array has a head at or before every occurrence.

## Main results

`exists_head` and `head_unique` give one run head for each key in a monotone array.
-/

public section

namespace Cslib.PRAM.SortedRuns

variable {k : ℕ} {α : Type*}

/-- Predecessor in the same index type, with index zero unchanged. -/
@[expose] def previous (i : Fin k) : Fin k :=
  ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

/-- The first slot of any consecutive sequence of equal keys. -/
@[expose] def IsHead (key : Fin k → α) (i : Fin k) : Prop :=
  i.val = 0 ∨ key (previous i) ≠ key i

instance [DecidableEq α] (key : Fin k → α) (i : Fin k) : Decidable (IsHead key i) :=
  inferInstanceAs (Decidable (_ = 0 ∨ _ ≠ _))

/-- Follow equal predecessors back to the head of the current run. -/
theorem exists_head (key : Fin k → α) (i : Fin k) :
    ∃ j ≤ i, IsHead key j ∧ key j = key i := by
  by_cases head : IsHead key i
  · exact ⟨i, le_rfl, head, rfl⟩
  obtain ⟨nz, eq⟩ := not_or.mp head
  obtain ⟨j, le, hj, hjk⟩ := exists_head key (previous i)
  exact ⟨j, le.trans (Nat.sub_le _ _), hj, hjk.trans (not_ne_iff.mp eq)⟩
termination_by i.val
decreasing_by exact Nat.sub_lt (Nat.pos_of_ne_zero nz) Nat.one_pos

private theorem not_head_of_earlier [PartialOrder α] {key : Fin k → α} (sorted : Monotone key)
    {i j : Fin k} (lt : i < j) (eq : key i = key j) : ¬ IsHead key j := by
  have hl : i ≤ previous j := by
    change i.val ≤ j.val - 1
    change i.val < j.val at lt
    omega
  have hr : previous j ≤ j := Nat.sub_le _ _
  rintro (zero | different)
  · change i.val < j.val at lt
    omega
  · exact different (le_antisymm (sorted hr) (eq ▸ sorted hl))

/-- Two run heads of a monotone array have the same key only when they coincide. -/
theorem head_unique [PartialOrder α] {key : Fin k → α} (sorted : Monotone key)
    {i j : Fin k} (hi : IsHead key i) (hj : IsHead key j) (eq : key i = key j) : i = j := by
  rcases lt_trichotomy i j with lt | equal | gt
  · exact (not_head_of_earlier sorted lt eq hj).elim
  · exact equal
  · exact (not_head_of_earlier sorted gt eq.symm hi).elim

end Cslib.PRAM.SortedRuns
