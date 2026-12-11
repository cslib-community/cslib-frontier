/-
Copyright (c) 2026 Samuel Schlesinger, Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Mayank Rathee
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Nat/Log.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size

/-!
# Ceiling logarithms of powers

Encoding an `m`-tuple over an alphabet of size `n` in base `b` uses `⌈log_b (n ^ m)⌉` digits, which
is at most `m · ⌈log_b n⌉` (`Nat.clog_pow_le_mul`), the cost of encoding each coordinate separately.

## Main results

* `Nat.clog_pow_le_mul`: `⌈log_b (n ^ m)⌉ ≤ m · ⌈log_b n⌉`.
* `Nat.clog_mul_le`: `⌈log_b (a * c)⌉ ≤ ⌈log_b a⌉ + ⌈log_b c⌉`.
* `Nat.clog_succ_le`: `⌈log_b (n + 1)⌉ ≤ ⌈log_b n⌉ + 1`.
* `Nat.clog_le_self`: `⌈log_b n⌉ ≤ n`.
* `Nat.clog_add_one_le_of_le_div`: `⌈log_b t⌉ + 1 ≤ ⌈log_b n⌉` when `t ≤ (n + b - 1) / b`.
* `Nat.clog_two_eq_size_pred`: `⌈log₂ n⌉ = (n - 1).size`.
-/

public section

namespace Nat

/-- Ceiling logarithm of an `m`-th power: `⌈log_b (n ^ m)⌉ ≤ m · ⌈log_b n⌉`. -/
theorem clog_pow_le_mul (b n m : ℕ) : clog b (n ^ m) ≤ m * clog b n := by
  rcases le_or_gt b 1 with hb | hb
  · rw [clog_of_left_le_one hb, clog_of_left_le_one hb, Nat.mul_zero]
  · refine clog_le_of_le_pow ?_
    calc n ^ m ≤ (b ^ clog b n) ^ m := Nat.pow_le_pow_left (le_pow_clog hb n) m
      _ = b ^ (m * clog b n) := by rw [← Nat.pow_mul, Nat.mul_comm]

/-- Subadditivity of ceiling logarithm over multiplication:
`⌈log_b (a * c)⌉ ≤ ⌈log_b a⌉ + ⌈log_b c⌉`. -/
theorem clog_mul_le (b a c : ℕ) : clog b (a * c) ≤ clog b a + clog b c := by
  rcases le_or_gt b 1 with hb | hb
  · rw [clog_of_left_le_one hb]
    exact Nat.zero_le _
  · refine (clog_le_iff_le_pow hb).mpr ?_
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (le_pow_clog hb a) (le_pow_clog hb c)

/-- Incrementing the argument increases the ceiling logarithm by at most `1`:
`⌈log_b (n + 1)⌉ ≤ ⌈log_b n⌉ + 1`. -/
theorem clog_succ_le (b n : ℕ) : clog b (n + 1) ≤ clog b n + 1 := by
  rcases le_or_gt b 1 with hb | hb
  · rw [clog_of_left_le_one hb]
    exact Nat.zero_le _
  · refine (clog_le_iff_le_pow hb).mpr ?_
    have h1 := le_pow_clog hb n
    have h2 : 1 ≤ b ^ clog b n := Nat.one_le_pow _ _ (by omega)
    rw [Nat.pow_succ']
    calc n + 1 ≤ b ^ clog b n + b ^ clog b n := Nat.add_le_add h1 h2
      _ = 2 * b ^ clog b n := (Nat.two_mul _).symm
      _ ≤ b * b ^ clog b n := Nat.mul_le_mul_right _ hb

/-- Ceiling logarithm is bounded by its argument: `⌈log_b n⌉ ≤ n`. -/
theorem clog_le_self (b n : ℕ) : clog b n ≤ n := by
  rcases le_or_gt b 1 with hb | hb
  · rw [clog_of_left_le_one hb]
    exact Nat.zero_le n
  · refine (clog_le_iff_le_pow hb).mpr ?_
    exact n.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb n)

/-- One-step ceiling-logarithm division bound: for `1 < b` and `1 < n`, if
`t ≤ (n + b - 1) / b`, then `⌈log_b t⌉ + 1 ≤ ⌈log_b n⌉`. -/
theorem clog_add_one_le_of_le_div {b n t : ℕ} (hb : 1 < b) (hn : 1 < n)
    (ht : t ≤ (n + b - 1) / b) : clog b t + 1 ≤ clog b n := by
  rw [clog_of_one_lt hb hn]
  exact Nat.add_le_add_right (clog_mono_right b ht) 1

/-- Binary ceiling logarithm equals the binary length of the predecessor:
`⌈log₂ n⌉ = (n - 1).size`. -/
theorem clog_two_eq_size_pred (n : ℕ) : clog 2 n = (n - 1).size := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    apply le_antisymm
    · rw [clog_le_iff_le_pow (by decide)]
      have h := Nat.lt_size_self (n + 1)
      change n + 2 ≤ 2 ^ (n + 1).size
      omega
    · rw [Nat.size_le]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_pow_clog (by decide) (n + 2))

end Nat
