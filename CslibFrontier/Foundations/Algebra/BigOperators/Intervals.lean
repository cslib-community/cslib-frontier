/-
Copyright (c) 2026 Davide Paglieri, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval sum and factorial product bounds

Telescoping and factorial-product identities over finite integer intervals `Finset.Ico` and
`Finset.range`:

* `Finset.sum_Ico_inv_sq_le`: telescoping Basel-tail bound
  `∑ k ∈ Ico a b, 1 / (k : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1)` for `2 ≤ a`.
* `Finset.sum_inv_sq_le_two`: Basel partial-sum bound `∑ d ∈ s, 1 / (d : ℝ) ^ 2 ≤ 2` for any
  `s : Finset ℕ` of positive naturals.
* `Finset.sum_Icc_half_pow`: geometric closed form `∑ k ∈ Icc 1 n, (1 / 2) ^ k = 1 - (1 / 2) ^ n`.
* `Finset.prod_Ico_sub_eq_factorial`: `∏ j ∈ Ico (r + 1) m, (j - r) = (m - 1 - r)!`.
* `Finset.prod_abs_sub_range_eq_factorial`: integer-grid Lagrange denominator identity
  `∏ j ∈ (range m).erase r, |(r : ℝ) - j| = r! * (m - 1 - r)!` for `r < m`.
* `Finset.prod_abs_sq_sub_Ico_eq_factorial`: quadratic-grid Lagrange denominator identity
  `2 * r ^ 2 * ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) ^ 2 - j ^ 2| = (d - r)! * (d + r)!`
  for `1 ≤ r ≤ d`.
* `Nat.factorial_sq_le_sub_mul_add`: factorial monotonicity
  `d! * d! ≤ (d - r)! * (d + r)!` for `r ≤ d`.

## Main results

* `Finset.sum_Ico_inv_sq_le`, `Finset.sum_inv_sq_le_two`, `Finset.sum_Icc_half_pow`: telescoping
  inverse-square tail, finite-set, and geometric half-power sum bounds.
* `Finset.prod_Ico_sub_eq_factorial`, `Finset.prod_abs_sub_range_eq_factorial`,
  `Finset.prod_abs_sq_sub_Ico_eq_factorial`: factorial identities for integer-grid and
  quadratic-grid distance products.
* `Nat.factorial_sq_le_sub_mul_add`: `d! * d! ≤ (d - r)! * (d + r)!` for `r ≤ d`.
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

/-- Basel partial-sum bound: for any finite set `s` of positive naturals,
`∑ d ∈ s, 1 / (d : ℝ) ^ 2 ≤ 2`. -/
theorem sum_inv_sq_le_two {s : Finset ℕ} (hs : ∀ d ∈ s, 1 ≤ d) :
    ∑ d ∈ s, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 := by
  set M := s.sup id + 1
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun d hd =>
    mem_Ico.mpr ⟨hs d hd, Nat.lt_succ_of_le (Finset.le_sup (f := id) hd)⟩) fun _ _ _ =>
      by positivity) ?_
  by_cases hM : M ≤ 1
  · rw [Ico_eq_empty (by omega), sum_empty]
    norm_num
  · rw [sum_eq_sum_Ico_succ_bot (by omega : 1 < M)]
    have htail := Finset.sum_Ico_inv_sq_le (a := 2) (b := M) (le_refl 2)
    norm_num at htail ⊢
    linarith

/-- Exact geometric closed form `∑ k ∈ Icc 1 n, (1 / 2 : ℝ) ^ k = 1 - (1 / 2 : ℝ) ^ n`. -/
theorem sum_Icc_half_pow (n : ℕ) :
    ∑ k ∈ Icc 1 n, (1 / 2 : ℝ) ^ k = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hI : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hI, sum_insert (by simp), ih, pow_succ]
    ring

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

/-- Quadratic-grid Lagrange denominator identity: for `1 ≤ r ≤ d`,
`2 * r ^ 2 * ∏ j ∈ (Ico 1 (d + 1)).erase r, |r ^ 2 - j ^ 2| = (d - r)! * (d + r)!`. -/
theorem prod_abs_sq_sub_Ico_eq_factorial {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    2 * (r : ℝ) ^ 2 * ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| =
      ((d - r).factorial : ℝ) * ((d + r).factorial : ℝ) := by
  have hfac : ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) ^ 2 - (j : ℝ) ^ 2| =
      (∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) - (j : ℝ)|) *
        ∏ j ∈ (Ico 1 (d + 1)).erase r, ((j : ℝ) + (r : ℝ)) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by
      rw [show (r : ℝ) ^ 2 - (j : ℝ) ^ 2 = ((r : ℝ) - (j : ℝ)) * ((j : ℝ) + (r : ℝ)) by ring,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + (r : ℝ))]
  have hsub : (r : ℝ) * ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) - (j : ℝ)| =
      (r.factorial : ℝ) * ((d - r).factorial : ℝ) := by
    have hins : insert 0 ((Ico 1 (d + 1)).erase r) = (range (d + 1)).erase r := by
      ext j; simp only [mem_insert, mem_erase, mem_Ico, mem_range]; omega
    have h0 : (0 : ℕ) ∉ (Ico 1 (d + 1)).erase r := by simp only [mem_erase, mem_Ico]; omega
    have h1 := prod_abs_sub_range_eq_factorial (show r < d + 1 by omega)
    rw [Nat.add_sub_cancel] at h1
    rw [← h1, ← hins, prod_insert h0, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg r)]
  have hadd : (r.factorial : ℝ) * ((2 * (r : ℝ)) *
        ∏ j ∈ (Ico 1 (d + 1)).erase r, ((j : ℝ) + (r : ℝ))) = ((d + r).factorial : ℝ) := by
    have hmul : (2 * (r : ℝ)) * ∏ j ∈ (Ico 1 (d + 1)).erase r, ((j : ℝ) + (r : ℝ)) =
        ∏ j ∈ Ico 1 (d + 1), ((j : ℝ) + (r : ℝ)) := by
      rw [show (2 * (r : ℝ)) = (r : ℝ) + (r : ℝ) by ring]
      exact mul_prod_erase (Ico 1 (d + 1)) (fun j => (j : ℝ) + (r : ℝ))
        (mem_Ico.mpr ⟨hr1, by omega⟩)
    rw [hmul, prod_congr rfl fun j _ => (Nat.cast_add j r).symm,
      prod_Ico_add' (fun k : ℕ => (k : ℝ)) 1 (d + 1) r, add_comm 1 r,
      show d + 1 + r = d + r + 1 by omega,
      show (r.factorial : ℝ) = ∏ k ∈ Ico 1 (r + 1), (k : ℝ) by
        rw [← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial],
      prod_Ico_consecutive (fun k => (k : ℝ)) (by omega) (by omega),
      ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
  have hmul_r : (r.factorial : ℝ) * (2 * (r : ℝ) ^ 2 *
      ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) ^ 2 - (j : ℝ) ^ 2|) =
      (r.factorial : ℝ) * (((d - r).factorial : ℝ) * ((d + r).factorial : ℝ)) := by
    rw [hfac, show (r.factorial : ℝ) * (2 * (r : ℝ) ^ 2 * ((∏ j ∈ (Ico 1 (d + 1)).erase r,
        |(r : ℝ) - (j : ℝ)|) * ∏ j ∈ (Ico 1 (d + 1)).erase r, ((j : ℝ) + (r : ℝ)))) =
        ((r : ℝ) * ∏ j ∈ (Ico 1 (d + 1)).erase r, |(r : ℝ) - (j : ℝ)|) *
        ((r.factorial : ℝ) * (2 * (r : ℝ) * ∏ j ∈ (Ico 1 (d + 1)).erase r, ((j : ℝ) + (r : ℝ))))
      by ring, hsub, hadd]
    ring
  exact mul_left_cancel₀ (by positivity : (r.factorial : ℝ) ≠ 0) hmul_r

end Finset

namespace Nat

/-- Factorial monotonicity around a midpoint: `d! * d! ≤ (d - r)! * (d + r)!` for `r ≤ d`. -/
theorem factorial_sq_le_sub_mul_add {d r : ℕ} (hrd : r ≤ d) :
    d.factorial * d.factorial ≤ (d - r).factorial * (d + r).factorial := by
  induction r with
  | zero => simp only [Nat.sub_zero, Nat.add_zero, le_refl]
  | succ k ih =>
    have hsub : (d - k).factorial = (d - k) * (d - (k + 1)).factorial := by
      rw [show d - k = (d - (k + 1)) + 1 by omega, Nat.factorial_succ]
    have hadd : (d + (k + 1)).factorial = (d + k + 1) * (d + k).factorial := by
      rw [show d + (k + 1) = (d + k) + 1 by omega, Nat.factorial_succ]
    refine le_trans (ih (by omega)) ?_
    rw [hsub, hadd]
    calc (d - k) * (d - (k + 1)).factorial * (d + k).factorial
        = (d - k) * ((d - (k + 1)).factorial * (d + k).factorial) := by ring
      _ ≤ (d + k + 1) * ((d - (k + 1)).factorial * (d + k).factorial) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (d - (k + 1)).factorial * ((d + k + 1) * (d + k).factorial) := by ring

end Nat
