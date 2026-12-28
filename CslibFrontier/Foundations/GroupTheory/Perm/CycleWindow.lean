/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.Doubling
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
import CslibFrontier.Foundations.GroupTheory.Perm.CyclePeriod
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Pointer doubling along the cycles of a permutation

Read a permutation `f` of a finite type as a family of circular lists: the list of `x` is
its cycle, and the length of the list is the period of `x`. A window of pointer doubling
(`Cslib.Doubling.window`) that is at least as long as the period covers the whole cycle.
So the least of the next `2 ^ r` successors of `x`, `ahead f r x`, is the least point of
the cycle of `x` whenever the period is at most `2 ^ r`.

## Main definitions

* `Cslib.ForMathlib.Equiv.Perm.CycleWindow.ahead`: the least of the next `2 ^ r` successors.

## Main results

* `Cslib.ForMathlib.Equiv.Perm.CycleWindow.isLeast_ahead`:
  `ahead` is the least point of a cycle with period at most `2 ^ r`.
* `Cslib.ForMathlib.Equiv.Perm.CycleWindow.ahead_eq_of_sameCycle`: on such a cycle, `ahead`
  is the same for all points.
-/

public section

namespace Cslib.ForMathlib.Equiv.Perm

open Function _root_.Equiv _root_.Equiv.Perm

variable {α : Type*} [Finite α] {f : Perm α}

omit [Finite α] in
/-- The iterates of a point are in its cycle. -/
theorem sameCycle_iterate (f : Perm α) (x : α) (k : ℕ) : f.SameCycle x (f^[k] x) :=
  ⟨k, by rw [zpow_natCast, iterate_eq_pow]⟩

variable (f)

/-- The first `N` iterates of `x` are its cycle when `N` is at least the period of `x`. -/
theorem image_iterate_Iio (x : α) {N : ℕ} (h : minimalPeriod f x ≤ N) :
    (fun k => f^[k] x) '' Set.Iio N = {y | f.SameCycle x y} := by
  ext y
  constructor
  · rintro ⟨k, -, rfl⟩
    exact sameCycle_iterate f x k
  · intro hy
    obtain ⟨k, hk, rfl⟩ :=
      SameCycle.exists_iterate_lt_minimalPeriod hy (f.injective.mem_periodicPts x)
    exact ⟨k, hk.trans_le h, rfl⟩

end Cslib.ForMathlib.Equiv.Perm

namespace Cslib.ForMathlib.Equiv.Perm.CycleWindow

open Function Cslib.Doubling _root_.Equiv _root_.Equiv.Perm

variable {α : Type*} [Finite α] (f : Perm α)

variable [LinearOrder α]

/-- The least of the next `2 ^ r` successors of `x`, as pointer doubling with `min`
computes it. -/
@[expose] def ahead (r : ℕ) (x : α) : α :=
  window min f f r x

omit [Finite α] in
private theorem isLeast_ahead_image (r : ℕ) (x : α) :
    IsLeast ((fun k => f^[k + 1] x) '' Set.Iio (2 ^ r)) (ahead f r x) := by
  have himg : (fun k => f^[k + 1] x) '' Set.Iio (2 ^ r) =
      (fun k => f (f^[k] x)) '' Set.Iio (2 ^ r) :=
    Set.image_congr fun k _ => iterate_succ_apply' f k x
  rw [himg]
  exact isLeast_window_min f f r x

omit [Finite α] in
/-- `ahead f r x` is in the cycle of `x`. -/
theorem sameCycle_ahead (r : ℕ) (x : α) : f.SameCycle x (ahead f r x) := by
  obtain ⟨k, -, hk⟩ := (isLeast_ahead_image f r x).1
  exact hk ▸ sameCycle_iterate f x (k + 1)

variable {f}

/-- On a cycle with period at most `2 ^ r`, `ahead` is the least point. -/
theorem isLeast_ahead {r : ℕ} {x : α} (h : minimalPeriod f x ≤ 2 ^ r) :
    IsLeast {y | f.SameCycle x y} (ahead f r x) := by
  have himg : (fun k => f^[k + 1] x) '' Set.Iio (2 ^ r) = {y | f.SameCycle x y} := by
    have := image_iterate_Iio f (f x) (N := 2 ^ r)
      (by rwa [minimalPeriod_apply (f.injective.mem_periodicPts x)])
    simp only [← iterate_succ_apply, sameCycle_apply_left] at this
    exact this
  exact himg ▸ isLeast_ahead_image f r x

/-- On a cycle with period at most `2 ^ r`, `ahead` is the same for all points. -/
theorem ahead_eq_of_sameCycle {r : ℕ} {x y : α} (h : minimalPeriod f x ≤ 2 ^ r)
    (hxy : f.SameCycle x y) : ahead f r y = ahead f r x := by
  refine (isLeast_ahead (by rwa [← SameCycle.minimalPeriod_eq hxy])).unique ?_
  have hset : {z | f.SameCycle y z} = {z | f.SameCycle x z} :=
    Set.ext fun z => ⟨hxy.trans, hxy.symm.trans⟩
  exact hset ▸ isLeast_ahead h

end Cslib.ForMathlib.Equiv.Perm.CycleWindow
