/-
Copyright (c) 2026 Davide Paglieri, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/BigOperators/Intervals.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Interval sum and factorial product bounds

Telescoping and factorial-product identities over finite integer intervals `Finset.Ico` and
`Finset.range`:

* `Finset.sum_Ico_inv_sq_le`: telescoping Basel-tail bound
  `∑ k ∈ Ico a b, 1 / (k : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1)` for `2 ≤ a`.
* `Finset.prod_Ico_sub_eq_factorial`: `∏ j ∈ Ico (r + 1) m, (j - r) = (m - 1 - r)!`.
* `Finset.prod_abs_sub_range_eq_factorial`: integer-grid Lagrange denominator identity
  `∏ j ∈ (range m).erase r, |(r : ℝ) - j| = r! * (m - 1 - r)!` for `r < m`.

## Main results

* `Finset.sum_Ico_inv_sq_le`: telescoping inverse-square tail bound over `Ico a b`.
* `Finset.prod_Ico_sub_eq_factorial`, `Finset.prod_abs_sub_range_eq_factorial`: factorial
  identities for integer-grid distance products.
-/

public section

namespace Finset

open scoped BigOperators

/-- Telescoping tail bound for the inverse-square sum: for `2 ≤ a`,
`∑ k ∈ Ico a b, 1 / (k : ℝ) ^ 2 ≤ 1 / (a - 1)`. -/
theorem sum_Ico_inv_sq_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ k ∈ Ico a b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  rcases le_or_gt a b with hab | hba
  · have hterm : ∀ k ∈ Ico a b,
        (1 : ℝ) / ((k : ℝ) ^ 2) ≤ -(1 / (((k + 1 : ℕ) : ℝ) - 1) - 1 / ((k : ℝ) - 1)) := by
      intro k hk
      have hk_ge : 2 ≤ k := le_trans ha (mem_Ico.mp hk).left
      push_cast
      rw [add_sub_cancel_right, neg_sub, div_sub_div _ _ (by cast_linarith) (by cast_linarith),
        div_le_div_iff₀ (by positivity) (by cast_nlinarith only [hk_ge])]
      cast_nlinarith only [hk_ge]
    have htel : ∑ k ∈ Ico a b, -(1 / (((k + 1 : ℕ) : ℝ) - 1) - 1 / ((k : ℝ) - 1)) =
        1 / ((a : ℝ) - 1) - 1 / ((b : ℝ) - 1) := by
      rw [sum_neg_distrib, sum_Ico_sub (fun k : ℕ => 1 / ((k : ℝ) - 1)) hab, neg_sub]
    have hnonneg : (0 : ℝ) ≤ 1 / ((b : ℝ) - 1) :=
      div_nonneg zero_le_one (by cast_linarith only [ha, hab])
    linarith [sum_le_sum hterm]
  · rw [Ico_eq_empty_of_le hba.le, sum_empty]
    exact div_nonneg zero_le_one (by cast_linarith only [ha])

/-- Product of integer distances above `r` in `Ico (r + 1) m`:
`∏ j ∈ Ico (r + 1) m, (j - r) = (m - 1 - r)!`. -/
theorem prod_Ico_sub_eq_factorial (r m : ℕ) :
    ∏ j ∈ Ico (r + 1) m, (j - r) = (m - 1 - r).factorial := by
  rw [prod_Ico_eq_prod_range, Nat.sub_sub, add_comm 1 r, ← prod_range_add_one_eq_factorial]
  exact prod_congr rfl fun k _ => by omega

private theorem prod_range_sub_eq_factorial (r : ℕ) :
    ∏ j ∈ range r, (r - j) = r.factorial := by
  rw [← prod_range_add_one_eq_factorial, ← prod_range_reflect]
  exact prod_congr rfl fun j hj => by
    have := mem_range.mp hj
    omega

/-- Product of distances from `r` to all other integers in `{0, …, m - 1}`:
`∏ j ∈ (range m).erase r, |r - j| = r! * (m - 1 - r)!` for `r < m`. -/
theorem prod_abs_sub_range_eq_factorial {m r : ℕ} (hr : r < m) :
    ∏ j ∈ (range m).erase r, |(r : ℝ) - (j : ℝ)| =
      (r.factorial : ℝ) * ((m - 1 - r).factorial : ℝ) := by
  have hsplit : (range m).erase r = range r ∪ Ico (r + 1) m := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range r) (Ico (r + 1) m) :=
    disjoint_left.mpr fun j h1 h2 => by rw [mem_range] at h1; rw [mem_Ico] at h2; omega
  rw [hsplit, prod_union hdisj]
  have h1 : ∏ j ∈ range r, |(r : ℝ) - (j : ℝ)| = (r.factorial : ℝ) := by
    rw [prod_congr rfl (fun j hj => by
        have hle : j ≤ r := le_of_lt (mem_range.mp hj)
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)), ← Nat.cast_sub hle] :
        ∀ j ∈ range r, |(r : ℝ) - (j : ℝ)| = ((r - j : ℕ) : ℝ)),
      ← Nat.cast_prod, prod_range_sub_eq_factorial]
  have h2 : ∏ j ∈ Ico (r + 1) m, |(r : ℝ) - (j : ℝ)| = ((m - 1 - r).factorial : ℝ) := by
    rw [prod_congr rfl (fun j hj => by
        have hle : r ≤ j := by have := (mem_Ico.mp hj).left; omega
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)),
          ← Nat.cast_sub hle] :
        ∀ j ∈ Ico (r + 1) m, |(r : ℝ) - (j : ℝ)| = ((j - r : ℕ) : ℝ)),
      ← Nat.cast_prod, prod_Ico_sub_eq_factorial]
  rw [h1, h2]

end Finset
