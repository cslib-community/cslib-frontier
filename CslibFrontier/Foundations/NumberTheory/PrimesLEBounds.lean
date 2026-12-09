/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.Chebyshev

/-!
# Elementary natural-number prime-counting bounds

Pure natural-number cardinality bounds on `Nat.primesLE`, the finset of primes at most a given
cutoff, derived from Mathlib's Chebyshev `Nat.lcmUpto` factorization and binomial lower bound.

## Main results

* `Nat.primesLE_card_le`: `#(Nat.primesLE m) ≤ m` for every `m : ℕ`.
* `Nat.le_log_mul_primesLE_card`: `m ≤ (Nat.log 2 m + 1) * (#(Nat.primesLE m) + 1)` for every
  `m : ℕ`.
* `Nat.le_primesLE_card_mul_log`: at least `w` primes lie below
  `(w + 1) * (2 * Nat.log 2 (w + 1) + 4)` for every `w : ℕ`.
-/

public section

open Finset

namespace Nat

/-- There are at most `m` primes less than or equal to `m`. -/
theorem primesLE_card_le (m : ℕ) : #(Nat.primesLE m) ≤ m := by
  rw [Nat.primesLE_eq_filter_Icc_one]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Elementary natural-number prime-counting lower bound in terms of `Nat.log 2`. -/
theorem le_log_mul_primesLE_card (m : ℕ) :
    m ≤ (Nat.log 2 m + 1) * (#(Nat.primesLE m) + 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact Nat.zero_le _
  · have hpow : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self one_lt_two m
    have hlcm : Nat.lcmUpto m ≤ (2 ^ (Nat.log 2 m + 1)) ^ #(Nat.primesLE m) := by
      rw [Nat.lcmUpto_eq_prod_pow_log]
      exact Finset.prod_le_pow_card _ _ _ fun p _ =>
        (Nat.pow_log_le_self p hm).trans hpow.le
    have h2 : 2 ^ m ≤ 2 ^ ((Nat.log 2 m + 1) * (#(Nat.primesLE m) + 1)) := calc
      2 ^ m ≤ (m + 1) * Nat.lcmUpto m := Chebyshev.two_pow_le_mul_lcmUpto m
      _ ≤ 2 ^ (Nat.log 2 m + 1) * (2 ^ (Nat.log 2 m + 1)) ^ #(Nat.primesLE m) :=
        Nat.mul_le_mul hpow hlcm
      _ = 2 ^ ((Nat.log 2 m + 1) * (#(Nat.primesLE m) + 1)) := by
        rw [← pow_mul, ← pow_add, mul_add, mul_one, add_comm]
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp h2

/-- Explicit threshold `(w + 1) * (2 * Nat.log 2 (w + 1) + 4)` containing at least `w` primes. -/
theorem le_primesLE_card_mul_log (w : ℕ) :
    w ≤ #(Nat.primesLE ((w + 1) * (2 * Nat.log 2 (w + 1) + 4))) := by
  set L := Nat.log 2 (w + 1)
  set m := (w + 1) * (2 * L + 4)
  have hm_ne : m ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero w) (Nat.succ_ne_zero _)
  have h2L : 2 * L + 4 ≤ 2 ^ (L + 3) := calc
    2 * L + 4 = 2 * (L + 2) := by omega
    _ ≤ 2 * 2 ^ (L + 2) := Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self (n := L + 2)).le
    _ = 2 ^ (L + 3) := by rw [← pow_succ']
  have hm_lt : m < 2 ^ (2 * L + 4) := calc
    m < 2 ^ (L + 1) * (2 * L + 4) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self one_lt_two (w + 1)) (Nat.succ_pos _)
    _ ≤ 2 ^ (L + 1) * 2 ^ (L + 3) := Nat.mul_le_mul_left _ h2L
    _ = 2 ^ (2 * L + 4) := by rw [← pow_add]; congr 1; omega
  have hlog : Nat.log 2 m + 1 ≤ 2 * L + 4 := (Nat.log_lt_iff_lt_pow one_lt_two hm_ne).mpr hm_lt
  have hbound : (2 * L + 4) * (w + 1) ≤ (2 * L + 4) * (#(Nat.primesLE m) + 1) := calc
    (2 * L + 4) * (w + 1) = m := Nat.mul_comm _ _
    _ ≤ (Nat.log 2 m + 1) * (#(Nat.primesLE m) + 1) := Nat.le_log_mul_primesLE_card m
    _ ≤ (2 * L + 4) * (#(Nat.primesLE m) + 1) := Nat.mul_le_mul_right _ hlog
  exact Nat.succ_le_succ_iff.mp (Nat.le_of_mul_le_mul_left hbound (Nat.succ_pos _))

end Nat
