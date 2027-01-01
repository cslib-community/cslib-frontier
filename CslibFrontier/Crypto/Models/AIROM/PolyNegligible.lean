/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shared Polynomial-Budget Asymptotic Lift for `AI-ROM` Security Proofs

This low-fan-out module provides `Cslib.Crypto.AIROM.negligible_of_airom_poly`, which lifts
conditional `BF-ROM` presampling bounds at the polynomial-factor bit-fixing budget family
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (tExp n + 1)` (with slack `n + 1`) to
`Cslib.Crypto.Negligible` via `Cslib.Crypto.negligible_iff_eventually_le_inv_pow`, handling both
`S n = 0` and `1 ≤ S n`.
-/

namespace Cslib.Crypto.AIROM

open scoped NNReal

/-- Lift conditional `(S n, tExp n)`-`AI-ROM` presampling bounds at the polynomial-factor
bit-fixing budget family `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (tExp n + 1)` (and slack
`n + 1`) to `Negligible adv`. Handles both `S n = 0` (via `hzero`) and `1 ≤ S n` (via `hpos`)
with arbitrary constant factor `c`, polynomially bounded experiment query count `tExp`, and
group/seed space factor `rCard`. -/
public theorem negligible_of_airom_poly
    {S tExp saltCard rCard : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0} {adv : ℕ → ℝ≥0} {c : ℝ≥0}
    (htExp : PolynomiallyBounded tExp)
    (hSR : Negligible fun n => (S n : ℝ≥0) / ((saltCard n : ℝ≥0) * (rCard n : ℝ≥0)))
    (hε : ∀ d, Negligible (ε d))
    (hzero : ∀ d, ∀ᶠ n in Filter.atTop, S n = 0 → (adv n : ℝ) ≤ (c : ℝ) * (ε d n : ℝ))
    (hpos : ∀ d, ∀ᶠ n in Filter.atTop, 1 ≤ S n →
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (tExp n + 1)
      (adv n : ℝ) ≤ (P : ℝ) / ((saltCard n : ℝ) * (rCard n : ℝ)) + (c : ℝ) * (ε d n : ℝ) +
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((tExp n + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible adv := by
  refine negligible_iff_eventually_le_inv_pow.mpr fun k => ?_
  let poly : ℕ → ℕ := fun n => (n + 1) ^ (k + 1) * (n + 2) * (tExp n + 1)
  have hpoly : PolynomiallyBounded poly := by fun_prop
  let rem : ℕ → ℝ≥0 := fun n =>
    (poly n : ℝ≥0) * ((S n : ℝ≥0) / ((saltCard n : ℝ≥0) * (rCard n : ℝ≥0))) +
      c * ε k n + ((2 : ℝ≥0) ^ (n + 1))⁻¹
  have hrem2 : Negligible fun n => 2 * rem n := by
    have hk := hε k
    simpa only [Nat.cast_ofNat, Pi.add_apply] using
      (((hSR.polynomiallyBounded_mul hpoly).add (by negligible)).add
        (by negligible)).polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  filter_upwards [hzero k, hpos k, negligible_iff_eventually_le_inv_pow.mp hrem2 k,
    Filter.eventually_ge_atTop 3] with n hz hp hrem hn3
  have hrem_r : 2 * (rem n : ℝ) ≤ 1 / (n : ℝ) ^ k := by exact_mod_cast hrem
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < n)) k
  apply NNReal.coe_le_coe.mp
  push_cast
  by_cases hS : S n = 0
  · have hc_le : (c : ℝ) * (ε k n : ℝ) ≤ (rem n : ℝ) := by
      simpa only [NNReal.coe_mul] using NNReal.coe_le_coe.mpr
        (le_trans (le_add_of_nonneg_left zero_le) (le_add_of_nonneg_right zero_le) :
          c * ε k n ≤ rem n)
    linarith [hz hS, show (0 : ℝ) ≤ 1 / (n : ℝ) ^ k by positivity]
  · have hbd := hp (Nat.one_le_iff_ne_zero.mpr hS)
    dsimp only at hbd
    set P : ℕ := (n + 1) ^ (k + 1) * (S n + n + 1) * (tExp n + 1)
    have ht1 : (P : ℝ) / ((saltCard n : ℝ) * (rCard n : ℝ)) ≤
        (poly n : ℝ) * ((S n : ℝ) / ((saltCard n : ℝ) * (rCard n : ℝ))) := by
      have hP_le : (P : ℝ) ≤ (poly n : ℝ) * (S n : ℝ) := by
        dsimp only [P, poly]
        push_cast
        have hS1 : (1 : ℝ) ≤ (S n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS
        have h1 : (S n : ℝ) + (n : ℝ) + 1 ≤ ((n : ℝ) + 2) * (S n : ℝ) := by nlinarith
        nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 1) * ((tExp n : ℝ) + 1) by positivity]
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hP_le (by positivity)
    have hden_ge : 4 * (n : ℝ) ^ k ≤ (n + 1 : ℝ) ^ (k + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast (by omega : 4 ≤ n + 1))
        (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k) (by positivity) (by positivity)
    have hcancel : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        ((tExp n + 1 : ℕ) : ℝ) / (P : ℝ) = 2 * Real.log 2 / ((n + 1 : ℝ) ^ (k + 1)) := by
      dsimp only [P]
      push_cast
      field_simp [show ((S n : ℝ) + ((n : ℝ) + 1)) ≠ 0 by positivity,
        show ((tExp n : ℝ) + 1) ≠ 0 by positivity]
      ring
    have ht3 : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((tExp n + 1 : ℕ) : ℝ) /
        (P : ℝ) ≤ (1 / 2) * (1 / (n : ℝ) ^ k) :=
      hcancel.le.trans <|
        (div_le_div_of_nonneg_right (show 2 * Real.log 2 ≤ 2 by
          linarith [Real.log_le_sub_one_of_pos two_pos]) (by positivity)).trans <|
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge).trans_eq (by ring)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hbd
    simp only [rem, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat] at hrem_r
    linarith

end Cslib.Crypto.AIROM
