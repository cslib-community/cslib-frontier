/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Univariate Bernstein majority amplification polynomial

Defines the degree-`(2 m + 1)` univariate Bernstein majority polynomial
`Cslib.BitString.majPoly m = ∑_{j = m + 1}^{2 m + 1} C(2 m + 1, j) X^j (1 - X)^{2 m + 1 - j}`
and its basic properties: degree bound, symmetry `B_m(u) + B_m(1 - u) = 1`, `[0, 1]` range on
`[0, 1]`, and sharp exponential tail bound `B_m(u) ≤ u * (4 u (1 - u)) ^ m` on `[0, 1 / 2]`.

## Main definitions

* `Cslib.BitString.majPoly`: degree-`2 m + 1` univariate Bernstein majority polynomial.

## Main results

* `Cslib.BitString.natDegree_majPoly_le`: `(majPoly m).natDegree ≤ 2 * m + 1`.
* `Cslib.BitString.eval_majPoly_add_one_sub`: `(majPoly m).eval u + (majPoly m).eval (1 - u) = 1`.
* `Cslib.BitString.eval_majPoly_nonneg`, `Cslib.BitString.eval_majPoly_le_one`:
  `0 ≤ (majPoly m).eval u ≤ 1` for `u ∈ [0, 1]`.
* `Cslib.BitString.eval_majPoly_le_of_le_half`: exponential tail bound on `[0, 1 / 2]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BitString

open Finset Polynomial

/-- The univariate Bernstein majority polynomial of degree `2 m + 1`:
`B_m(u) = ∑_{j = m + 1}^{2 m + 1} C(2 m + 1, j) u^j (1 - u)^{2 m + 1 - j}`. -/
@[expose] noncomputable def majPoly (m : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
    C ((Nat.choose (2 * m + 1) j : ℝ)) * X ^ j * (1 - X) ^ (2 * m + 1 - j)

theorem natDegree_majPoly_le (m : ℕ) : (majPoly m).natDegree ≤ 2 * m + 1 := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
  have hj_le : j ≤ 2 * m + 1 := (mem_Icc.mp hj).2
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (C (Nat.choose (2 * m + 1) j : ℝ) * X ^ j).natDegree ≤ j :=
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le j)
  have h2 : ((1 - X : ℝ[X]) ^ (2 * m + 1 - j)).natDegree ≤ 2 * m + 1 - j := by
    refine Polynomial.natDegree_pow_le.trans ?_
    have h1x : (1 - X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    nlinarith
  omega

private theorem sum_Icc_eq_sum_range_rev (m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1), f j =
      ∑ k ∈ range (m + 1), f (2 * m + 1 - k) := by
  refine Finset.sum_bij (fun j _ => 2 * m + 1 - j)
    (fun j hj => mem_range.mpr (by have := mem_Icc.mp hj; omega))
    (fun a ha b hb h => by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
    (fun k hk => ⟨2 * m + 1 - k, mem_Icc.mpr ⟨by have := mem_range.mp hk; omega, by omega⟩,
      by have := mem_range.mp hk; omega⟩)
    (fun j hj => by have := mem_Icc.mp hj; congr 1; omega)

private theorem sum_range_add_sum_Icc (m : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ range (m + 1), f k) + (∑ j ∈ Finset.Icc (m + 1) (2 * m + 1), f j) =
      ∑ k ∈ range (2 * m + 2), f k := by
  rw [← Finset.sum_union]
  · congr 1; ext k; simp only [mem_union, mem_range, mem_Icc]; omega
  · rw [Finset.disjoint_left]
    intro k hk1 hk2; have := mem_range.mp hk1; have := mem_Icc.mp hk2; omega

theorem eval_majPoly_add_one_sub (m : ℕ) (u : ℝ) :
    (majPoly m).eval u + (majPoly m).eval (1 - u) = 1 := by
  simp only [majPoly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_one,
    eval_X, sub_sub_cancel]
  have hflip :
      ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
          (Nat.choose (2 * m + 1) j : ℝ) * (1 - u) ^ j * u ^ (2 * m + 1 - j) =
        ∑ k ∈ range (m + 1),
          (Nat.choose (2 * m + 1) k : ℝ) * u ^ k * (1 - u) ^ (2 * m + 1 - k) := by
    rw [sum_Icc_eq_sum_range_rev]
    refine sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ 2 * m + 1 := by have := mem_range.mp hk; omega
    rw [Nat.choose_symm hk_le, show 2 * m + 1 - (2 * m + 1 - k) = k by omega]; ring
  rw [hflip, add_comm, sum_range_add_sum_Icc]
  have hbin := add_pow u (1 - u) (2 * m + 1)
  rw [add_sub_cancel, one_pow] at hbin
  conv_rhs => rw [hbin]
  refine sum_congr rfl fun k _ => by ring

theorem eval_majPoly_nonneg (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (majPoly m).eval u := by
  simp only [majPoly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_one,
    eval_X]
  exact sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _)) (pow_nonneg (by linarith) _)

theorem eval_majPoly_le_one (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (majPoly m).eval u ≤ 1 := by
  have h1 := eval_majPoly_add_one_sub m u
  have h2 := eval_majPoly_nonneg m (u := 1 - u) (by linarith) (by linarith)
  linarith

/-- Sharp exponential tail bound for `majPoly m` on `[0, 1 / 2]`:
`B_m(u) ≤ u * (4 * u * (1 - u)) ^ m`. -/
theorem eval_majPoly_le_of_le_half (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (majPoly m).eval u ≤ u * (4 * u * (1 - u)) ^ m := by
  simp only [majPoly, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_one,
    eval_X]
  have h1u : u ≤ 1 - u := by linarith
  have h1u_nn : 0 ≤ 1 - u := by linarith
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc (m + 1) (2 * m + 1)) :
      u ^ j * (1 - u) ^ (2 * m + 1 - j) ≤ u * (u * (1 - u)) ^ m := by
    have hjm : m + 1 ≤ j := (mem_Icc.mp hj).1
    have hjle : j ≤ 2 * m + 1 := (mem_Icc.mp hj).2
    have hsplit : u ^ j = u * u ^ m * u ^ (j - (m + 1)) := by
      have he : j = 1 + m + (j - (m + 1)) := by omega
      conv_lhs => rw [he]
      simp only [pow_add, pow_one]
    calc u ^ j * (1 - u) ^ (2 * m + 1 - j)
        = (u * u ^ m) * (u ^ (j - (m + 1)) * (1 - u) ^ (2 * m + 1 - j)) := by
          rw [hsplit]
          ring
      _ ≤ (u * u ^ m) * ((1 - u) ^ (j - (m + 1)) * (1 - u) ^ (2 * m + 1 - j)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 h1u _) (pow_nonneg h1u_nn _))
            (mul_nonneg hu0 (pow_nonneg hu0 _))
      _ = u * (u * (1 - u)) ^ m := by
          rw [← pow_add, show j - (m + 1) + (2 * m + 1 - j) = m by omega, mul_pow]
          ring
  have hsum_choose :
      ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1), (Nat.choose (2 * m + 1) j : ℝ) = (4 : ℝ) ^ m := by
    have hsymm :
        ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1), (Nat.choose (2 * m + 1) j : ℝ) =
          ∑ k ∈ range (m + 1), (Nat.choose (2 * m + 1) k : ℝ) := by
      rw [sum_Icc_eq_sum_range_rev]
      refine sum_congr rfl fun k hk => ?_
      rw [Nat.choose_symm (by have := mem_range.mp hk; omega)]
    have htot :
        (∑ k ∈ range (m + 1), (Nat.choose (2 * m + 1) k : ℝ)) +
        (∑ j ∈ Finset.Icc (m + 1) (2 * m + 1), (Nat.choose (2 * m + 1) j : ℝ)) =
          (2 : ℝ) ^ (2 * m + 1) := by
      rw [sum_range_add_sum_Icc]
      have h := Nat.sum_range_choose (2 * m + 1)
      cast_linarith
    have h2pow : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
      rw [pow_succ', pow_mul]
      norm_num
    linarith
  calc ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
          (Nat.choose (2 * m + 1) j : ℝ) * u ^ j * (1 - u) ^ (2 * m + 1 - j)
      = ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
          (Nat.choose (2 * m + 1) j : ℝ) * (u ^ j * (1 - u) ^ (2 * m + 1 - j)) :=
        sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ ≤ ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
          (Nat.choose (2 * m + 1) j : ℝ) * (u * (u * (1 - u)) ^ m) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hterm j hj) (Nat.cast_nonneg _)
    _ = (4 : ℝ) ^ m * (u * (u * (1 - u)) ^ m) := by rw [← sum_mul, hsum_choose]
    _ = u * (4 * u * (1 - u)) ^ m := by rw [mul_left_comm, ← mul_pow, ← mul_assoc]

end Cslib.BitString
