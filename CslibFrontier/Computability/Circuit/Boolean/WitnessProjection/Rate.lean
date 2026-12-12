/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Powerset
import CslibFrontier.Foundations.Data.Finset.Markov
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Balancing the costs of witness projection

The split between individual affine systems and the low-degree remainder gives two
small-subset counts. Weight each subset of size `i` by `z⁻ⁱ`, choosing different rational
values of `z` for the two counts. Raising the estimates to the common denominator `5462`
reduces the rate comparisons to integer inequalities. This original calculation includes
rounding and one extra affine condition. The resulting exponential rate
`3679 / 5462` is less than `0.673563`.

## Main results

* `Cslib.Circuits.Boolean.WitnessProjection.balance_le` bounds the sum of the point,
  affine-system and monomial counts by `15 * 2 ^ ⌈3679 k / 5462⌉`.
* `Cslib.Circuits.Boolean.WitnessProjection.balance_le_of_dim_le` improves this to
  `11 * 2 ^ ⌈2867 k / 4351⌉` when the ordinary dimension is at most `k`.
-/

namespace Cslib.Circuits.Boolean.WitnessProjection

open Finset

/-- The two dimensions and radii have different slopes and rounding errors.
The first integer comparison controls the slope, the second the rounding loss. -/
private theorem card_le_rate {n r k t m e C : ℕ} (a b Q P c d : ℕ)
    (ht : e * k ≤ t * m) (hm : m ≠ 0) (ha : 0 < a) (hab : a ≤ b)
    (hcert : (a + b) ^ Q * b ^ P ≤ 2 ^ e * (b ^ Q * a ^ P))
    (hcost : (a + b) ^ c * b ^ d ≤ C * (b ^ c * a ^ d))
    (hn : n * m ≤ c * m + Q * k) (hr : r * m ≤ d * m + P * k) :
    #{S : Finset (Fin n) | #S ≤ r} ≤ C * 2 ^ t := by
  have hb := ha.trans_le hab
  let z := (b : ℚ) / a
  let w := z⁻¹ + 1
  have hz : 1 ≤ z := (one_le_div₀ (by positivity : (0 : ℚ) < a)).mpr (by exact_mod_cast hab)
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hw : 1 ≤ w := le_add_of_nonneg_left (by positivity : 0 ≤ z⁻¹)
  have hmass : (#{S : Finset (Fin n) | #S ≤ r} : ℚ) ≤ w ^ n * z ^ r := by
    have hsum := Fintype.sum_pow_mul_eq_add_pow (Fin n) z⁻¹ 1
    simp only [one_pow, mul_one, Fintype.card_fin] at hsum
    unfold w
    rw [← div_le_iff₀ (by positivity : 0 < z ^ r), div_eq_mul_inv, ← inv_pow, ← hsum]
    exact card_filter_mul_le_sum _ _ _ (fun _ _ => by positivity) fun S _ hS =>
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hz) hS
  have ratio (u v L : ℕ) (h : (a + b) ^ u * b ^ v ≤ L * (b ^ u * a ^ v)) :
      w ^ u * z ^ v ≤ (L : ℚ) := by
    unfold w z
    rw [inv_div, div_add_one (by positivity), div_pow, div_pow, div_mul_div_comm,
      div_le_iff₀ (by positivity)]
    exact_mod_cast h
  have h₁ := ratio _ _ _ hcert
  have h₂ := ratio _ _ _ hcost
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h₁
  suffices h : w ^ n * z ^ r ≤ (C : ℚ) * 2 ^ t by exact_mod_cast hmass.trans h
  apply le_of_pow_le_pow_left₀ hm (by positivity)
  calc
    _ = w ^ (n * m) * z ^ (r * m) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ w ^ (c * m + Q * k) * z ^ (d * m + P * k) := by gcongr
    _ = (w ^ c * z ^ d) ^ m * (w ^ Q * z ^ P) ^ k := by
      simp only [pow_add, pow_mul, mul_pow]
      rw [mul_mul_mul_comm]
    _ ≤ (C : ℚ) ^ m * (2 ^ e) ^ k := by gcongr
    _ ≤ _ := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two ht) (by positivity)

/-- With `t = ⌈3679 k / 5462⌉` and `j = ⌈967 k / 5462⌉`, the three counts for witness projection
are jointly at most `15 * 2 ^ t` whenever the ordinary dimension is at most `2*k+1-t`. -/
public theorem balance_le {k D : ℕ} (hD : D ≤ 2 * k + 1 - (3679 * k + 5461) / 5462) :
    let t := (3679 * k + 5461) / 5462
    let j := (967 * k + 5461) / 5462
    2 ^ t + #{S : Finset (Fin k) | #S ≤ j} + #{S : Finset (Fin D) | #S ≤ k + 1 - t - j} ≤
      15 * 2 ^ t := by
  intro t j
  have ht : 3679 * k ≤ t * 5462 := by omega
  have hsmall : #{S : Finset (Fin k) | #S ≤ j} ≤ 5 * 2 ^ t :=
    card_le_rate 967 4495 5462 967 0 1 ht (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by omega) (by omega)
  have hrest : #{S : Finset (Fin D) | #S ≤ k + 1 - t - j} ≤ 9 * 2 ^ t :=
    card_le_rate 816 6429 7245 816 1 1 ht (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by omega) (by omega)
  omega

/-- If the ordinary dimension is at most `k`, the same weight works for both counts.
Taking `t = ⌈2867 k / 4351⌉` and `j = ⌈742 k / 4351⌉` balances the two radii and gives
an exponential rate below `0.658929`. -/
public theorem balance_le_of_dim_le {k D : ℕ} (hD : D ≤ k) :
    let t := (2867 * k + 4350) / 4351
    let j := (742 * k + 4350) / 4351
    2 ^ t + #{S : Finset (Fin k) | #S ≤ j} + #{S : Finset (Fin D) | #S ≤ k + 1 - t - j} ≤
      11 * 2 ^ t := by
  intro t j
  have ht : 2867 * k ≤ t * 4351 := by omega
  have h {n r : ℕ} (hn : n ≤ k) (hr : r * 4351 ≤ 4351 + 742 * k) :
      #{S : Finset (Fin n) | #S ≤ r} ≤ 5 * 2 ^ t :=
    card_le_rate 742 3609 4351 742 0 1 ht (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide)
      (by simpa only [zero_mul, zero_add, mul_comm k] using Nat.mul_le_mul_right 4351 hn) hr
  have hsmall := h (r := j) le_rfl (by omega)
  have hrest := h (r := k + 1 - t - j) hD (by omega)
  omega

end Cslib.Circuits.Boolean.WitnessProjection
