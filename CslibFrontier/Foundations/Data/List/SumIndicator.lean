/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.List.Nodup

/-!
# Sums of indicators over lists

Indicator sums over duplicate-free lists evaluate a single-element indicator directly
(`List.sum_map_ite_eq_of_nodup`), specializing to `List.range n` (`List.sum_map_range_ite_eq`).
A condition that does not depend on the element comes out of the sum (`List.sum_map_ite_and`).

## Main results

* `List.sum_map_ite_eq_of_nodup`: the indicator of `a` sums over a duplicate-free list `l` to
  `f a` when `a ∈ l`, and to `0` otherwise.
* `List.sum_map_range_ite_eq`: the indicator of `i₀` sums to `b` over `List.range n` when
  `i₀ < n`, and to `0` otherwise.
* `List.sum_map_ite_and`: a constant conjunct of an indicator comes out of the sum.
-/

public section

namespace List

/-- The indicator of a single element sums over a duplicate-free list `l` to `f a` when `a ∈ l`,
and to `0` otherwise. -/
theorem sum_map_ite_eq_of_nodup {α M : Type*} [DecidableEq α] [AddZeroClass M] {l : List α}
    (hl : l.Nodup) (a : α) (f : α → M) :
    (l.map fun x => if x = a then f x else 0).sum = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, ih hl.2, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa; simp [hl.1]
    · simp [hxa, Ne.symm hxa]

variable {M : Type*} [AddCommMonoid M]

/-- The indicator of a single index sums over `List.range n` to `b` when the index is below `n`,
and to `0` otherwise. -/
theorem sum_map_range_ite_eq (n i₀ : ℕ) (b : M) :
    ((List.range n).map fun i => if i = i₀ then b else 0).sum = if i₀ < n then b else 0 := by
  simp only [sum_map_ite_eq_of_nodup List.nodup_range, List.mem_range]

/-- A conjunct of an indicator that does not depend on the element comes out of the sum. -/
theorem sum_map_ite_and {α : Type*} (l : List α) (P : Prop) [Decidable P] (Q : α → Prop)
    [DecidablePred Q] (b : M) :
    (l.map fun a => if P ∧ Q a then b else 0).sum =
      if P then (l.map fun a => if Q a then b else 0).sum else 0 := by
  by_cases hP : P <;> simp [hP]

end List
