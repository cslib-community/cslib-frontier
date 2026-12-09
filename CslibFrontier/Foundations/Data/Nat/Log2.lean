/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Nat/Log.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-!
# Elementary inequalities for `Nat.log2`

Basic monotonicity, additive, doubling, and squaring inequalities for the floor binary logarithm
`Nat.log2`, shared across space-bounded simulation and time–space separation modules.

## Main results

* `Nat.log2_mono_le`: monotonicity `a ≤ b → Nat.log2 a ≤ Nat.log2 b`.
* `Nat.log2_add_le_sum`: subadditivity `Nat.log2 (u + v) ≤ Nat.log2 u + Nat.log2 v + 1`.
* `Nat.log2_two_mul_le`: doubling bound `Nat.log2 (2 * u) ≤ Nat.log2 u + 1`.
* `Nat.log2_le_two_mul_log2_add_one`: squaring bound `m ≤ k ^ 2 → Nat.log2 m ≤ 2 * Nat.log2 k + 1`
  for `1 ≤ k`.
* `Nat.log2_add_two_of_exp_bound`: logarithmic bound from `L ≤ (n + 2) * (C * 2 ^ (e * w))`.
* `Nat.lt_two_pow_log2_add`: `m < 2 ^ k * (L + 1) → m < 2 ^ (Nat.log2 L + 1 + k)`.
-/

public section

namespace Nat

/-- `Nat.log2` is monotone. -/
theorem log2_mono_le {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

/-- The floor binary logarithm of a sum is at most the sum of the logarithms plus one. -/
theorem log2_add_le_sum (u v : ℕ) : Nat.log2 (u + v) ≤ Nat.log2 u + Nat.log2 v + 1 := by
  rcases Nat.eq_zero_or_pos (u + v) with h | h
  · simp [h]
  · refine Nat.le_of_lt_succ ((Nat.log2_lt h.ne').mpr ?_)
    have hu : u < 2 ^ (Nat.log2 u + 1) := Nat.lt_log2_self
    have hv : v < 2 ^ (Nat.log2 v + 1) := Nat.lt_log2_self
    have h1 : 2 ^ (Nat.log2 u + 1) ≤ 2 ^ (Nat.log2 u + Nat.log2 v + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (Nat.log2 v + 1) ≤ 2 ^ (Nat.log2 u + Nat.log2 v + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc u + v < 2 ^ (Nat.log2 u + 1) + 2 ^ (Nat.log2 v + 1) := Nat.add_lt_add hu hv
      _ ≤ 2 ^ (Nat.log2 u + Nat.log2 v + 1) + 2 ^ (Nat.log2 u + Nat.log2 v + 1) :=
        Nat.add_le_add h1 h2
      _ = 2 ^ (Nat.log2 u + Nat.log2 v + 1 + 1) := by rw [pow_succ]; ring

/-- Doubling a natural number increases `Nat.log2` by at most one. -/
theorem log2_two_mul_le (u : ℕ) : Nat.log2 (2 * u) ≤ Nat.log2 u + 1 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · refine Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr ?_)
    calc 2 * u < 2 * 2 ^ (Nat.log2 u + 1) :=
          Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by omega)
      _ = 2 ^ (Nat.log2 u + 1 + 1) := by rw [← pow_succ']

/-- If `m ≤ k ^ 2` with `1 ≤ k`, then `Nat.log2 m ≤ 2 * Nat.log2 k + 1`. -/
theorem log2_le_two_mul_log2_add_one {m k : ℕ} (hk : 1 ≤ k) (hm : m ≤ k ^ 2) :
    Nat.log2 m ≤ 2 * Nat.log2 k + 1 := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have hpow := Nat.log_mono_right (b := 2) hm
  have hlt : k ^ 2 < 2 ^ (2 * Nat.log 2 k + 2) := by
    have hk_lt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self one_lt_two k
    calc k ^ 2 < (2 ^ (Nat.log 2 k + 1)) ^ 2 := Nat.pow_lt_pow_left hk_lt (by norm_num)
      _ = 2 ^ (2 * Nat.log 2 k + 2) := by rw [← pow_mul]; ring_nf
  exact hpow.trans (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (pow_ne_zero 2 (by omega)) hlt))

/-- Logarithmic bound for `L + 2` given an exponential upper bound
`L ≤ (n + 2) * (C * 2 ^ (e * w))`. -/
theorem log2_add_two_of_exp_bound {L n C e w : ℕ}
    (h : L ≤ (n + 2) * (C * 2 ^ (e * w))) :
    Nat.log2 (L + 2) ≤ Nat.log2 (n + 2) + (C + 2).size + e * w + 2 := by
  have hL2 : L + 2 ≤ (n + 2) * ((C + 2) * 2 ^ (e * w)) := by
    have hmul : 2 ≤ (n + 2) * (2 * 2 ^ (e * w)) :=
      calc 2 ≤ 1 * (2 * 1) := by decide
        _ ≤ (n + 2) * (2 * 2 ^ (e * w)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 2 Nat.one_le_two_pow)
    calc L + 2 ≤ (n + 2) * (C * 2 ^ (e * w)) + 2 := Nat.add_le_add_right h 2
      _ ≤ (n + 2) * (C * 2 ^ (e * w)) + (n + 2) * (2 * 2 ^ (e * w)) := Nat.add_le_add_left hmul _
      _ = (n + 2) * ((C + 2) * 2 ^ (e * w)) := by ring
  have hlt : (n + 2) * ((C + 2) * 2 ^ (e * w)) <
      2 ^ (Nat.log2 (n + 2) + 1 + (C + 2).size + e * w) := by
    have h1 : n + 2 < 2 ^ (Nat.log2 (n + 2) + 1) := Nat.lt_log2_self
    have h2 : C + 2 < 2 ^ (C + 2).size := Nat.lt_size_self _
    calc (n + 2) * ((C + 2) * 2 ^ (e * w))
        < 2 ^ (Nat.log2 (n + 2) + 1) * (2 ^ (C + 2).size * 2 ^ (e * w)) :=
          Nat.mul_lt_mul'' h1 (Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _))
      _ = 2 ^ (Nat.log2 (n + 2) + 1 + (C + 2).size + e * w) := by
          rw [← pow_add, ← pow_add, ← Nat.add_assoc]
  have hlt2 : L + 2 < 2 ^ (Nat.log2 (n + 2) + (C + 2).size + e * w + 2) :=
    lt_of_le_of_lt hL2 (hlt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  have hlog := (Nat.log2_lt (by omega : L + 2 ≠ 0)).mpr hlt2
  omega

/-- Any `m < 2 ^ k * (L + 1)` satisfies `m < 2 ^ (Nat.log2 L + 1 + k)`. -/
theorem lt_two_pow_log2_add {m L k : ℕ} (hm : m < 2 ^ k * (L + 1)) :
    m < 2 ^ (Nat.log2 L + 1 + k) := by
  calc m < 2 ^ k * (L + 1) := hm
    _ ≤ 2 ^ k * 2 ^ (Nat.log2 L + 1) := Nat.mul_le_mul_left _ Nat.lt_log2_self
    _ = 2 ^ (Nat.log2 L + 1 + k) := by rw [Nat.mul_comm, ← pow_add]

end Nat
