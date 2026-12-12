/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Digit sums in arbitrary base

## Main results

* `Nat.sum_digits_eq_mod_add_div` splits off the least significant digit in any base.
* `Nat.sum_digits_mul_pow` removes trailing zero digits.
* `Nat.sum_digits_pow` evaluates the digit sum of a power of the base.
* `Nat.sum_digits_sum_le` bounds the digit sum of a sum by the sum of the
  individual digit sums.
-/

public section

namespace Nat

open Finset

variable {p : ℕ}

/-- Splitting off the least significant digit decomposes the digit sum in any base. -/
theorem sum_digits_eq_mod_add_div (p x : ℕ) :
    (digits p x).sum = x % p + (digits p (x / p)).sum := by
  match p with
  | 0 => cases x <;> simp
  | 1 => simp [Nat.mod_one]
  | p + 2 =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [digits_def' (by omega) (pos_of_ne_zero hx), List.sum_cons]

/-- Multiplying by a power of the base does not affect the digit sum. -/
theorem sum_digits_mul_pow (hp : 0 < p) (x j : ℕ) :
    (digits p (x * p ^ j)).sum = (digits p x).sum := by
  rcases (Nat.succ_le_of_lt hp).eq_or_lt with rfl | hp
  · simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [mul_comm, digits_base_pow_mul hp (pos_of_ne_zero hx)]
  simp

/-- A power of a positive base has digit sum one. -/
theorem sum_digits_pow (hp : 0 < p) (n : ℕ) : (digits p (p ^ n)).sum = 1 := by
  rcases (Nat.succ_le_of_lt hp).eq_or_lt with rfl | hp'
  · simp
  simpa [digits_of_lt p 1 one_ne_zero hp'] using sum_digits_mul_pow hp 1 n

/-- Carrying in a sum can only decrease the digit sum, in any base. -/
theorem sum_digits_sum_le {ι : Type*} (p : ℕ) (S : Finset ι) (f : ι → ℕ) :
    (digits p (∑ i ∈ S, f i)).sum ≤ ∑ i ∈ S, (digits p (f i)).sum := by
  match p with
  | 0 =>
    have h0 (x : ℕ) : (digits 0 x).sum = x := by cases x <;> simp
    simp [h0]
  | 1 => simp
  | p + 2 =>
    set b := p + 2
    have hb : 1 < b := by omega
    let M := Nat.log b (∑ i ∈ S, f i) + 1
    have hdiv (k : ℕ) : ∑ i ∈ S, f i / b ^ (k + 1) ≤ (∑ i ∈ S, f i) / b ^ (k + 1) := by
      rw [Nat.le_div_iff_mul_le (pow_pos (by omega) _), sum_mul]
      exact sum_le_sum fun i _ => Nat.div_mul_le_self _ _
    have hsum : ∑ i ∈ S, ∑ k ∈ range (Nat.log b (f i) + 1), f i / b ^ (k + 1) ≤
        ∑ k ∈ range M, (∑ i ∈ S, f i) / b ^ (k + 1) := by
      calc
        _ = ∑ i ∈ S, ∑ k ∈ range M, f i / b ^ (k + 1) := by
          refine sum_congr rfl fun i hi => sum_subset (range_mono ?_) fun k _ hk => ?_
          · exact Nat.succ_le_succ
              (Nat.log_mono_right (single_le_sum (fun _ _ => Nat.zero_le _) hi))
          · exact Nat.div_eq_of_lt ((Nat.lt_pow_succ_log_self hb (f i)).trans_le
              (Nat.pow_le_pow_right (by omega) (by simp only [mem_range] at hk; omega)))
        _ = ∑ k ∈ range M, ∑ i ∈ S, f i / b ^ (k + 1) := sum_comm
        _ ≤ _ := sum_le_sum fun k _ => hdiv k
    have hle := Nat.mul_le_mul_left (b - 1) hsum
    rw [mul_sum, sub_one_mul_sum_log_div_pow_eq_sub_sum_digits] at hle
    have hlhs : (∑ i ∈ S, (b - 1) * ∑ k ∈ range (Nat.log b (f i) + 1), f i / b ^ (k + 1)) +
        ∑ i ∈ S, (digits b (f i)).sum = ∑ i ∈ S, f i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sub_one_mul_sum_log_div_pow_eq_sub_sum_digits, Nat.sub_add_cancel (digit_sum_le b _)]
    have := digit_sum_le b (∑ i ∈ S, f i)
    omega

end Nat
