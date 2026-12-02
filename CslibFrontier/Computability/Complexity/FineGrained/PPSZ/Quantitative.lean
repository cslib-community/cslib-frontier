/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.GeneralK
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Quantitative bounds on the PPSZ forcing probability

This module proves explicit non-asymptotic bounds on the PPSZ limit constant `mu k / (k - 1)` and
the depth-`d` forcing integral `qbar k d` of
`CslibFrontier.Computability.Complexity.FineGrained.PPSZ.GeneralK`:

* `pi_sq_div_six_mul_le_mu_div`: `π ^ 2 / (6 k) ≤ mu k / (k - 1)` for `k ≥ 2`, by termwise
  comparison of `mu_div_eq_tsum` with `∑_{j ≥ 1} 1 / j ^ 2 = π ^ 2 / 6` [Paturi, Pudlák, Saks,
  and Zane, Section 5, proof of Theorem 6 (p. 363)][PaturiPudlakSaksZane2005].
* `mu_div_sub_qbar_le_three_div_mul`: `mu k / (k - 1) - qbar k d ≤ 3 / (d (k - 1))` for `k ≥ 3`
  and `d ≥ 1` (original sharper constant), obtained by splitting `∫₀¹ (R k - Q k d)` at the
  critical threshold `r_c = (k - 2) / (k - 1)` with exponential decay
  `exp (-(d (k - 1) / 2) (r_c - r))` on `[0, r_c)` and Bernoulli decay `((k - 1) (1 - r)) ^ d` on
  `[r_c, 1]`.
* `mu_div_sub_qbar_le_eps`: `mu k / (k - 1) - qbar k d ≤ 3 / ((d - 1) (k - 2) + 2)` for `k ≥ 3`
  and `d ≥ 1`, the exact quantitative rate `ε_k^(d)` of
  [Paturi, Pudlák, Saks, and Zane, Section 3, Lemma 8 (p. 351)][PaturiPudlakSaksZane2005].
* `mu_div_sub_qbar_le` and `pi_sq_sub_le_qbar`: the uniform `k ≥ 2`, `d ≥ 1` bounds
  `mu k / (k - 1) - qbar k d ≤ 6 / (d k)` and `π ^ 2 / (6 k) - 6 / (d k) ≤ qbar k d` (including
  `k = 2`, where `mu 2 = 1` and `qbar 2 d = 1 - 1 / (d + 1)`; the explicit constant `6 / (d k)` is
  original).

## Main results

* `Cslib.Complexity.PPSZ.pi_sq_div_six_mul_le_mu_div`: `π ^ 2 / (6 k) ≤ mu k / (k - 1)` for `k ≥ 2`.
* `Cslib.Complexity.PPSZ.mu_div_sub_qbar_le_three_div_mul`:
  `mu k / (k - 1) - qbar k d ≤ 3 / (d (k - 1))` for `k ≥ 3`, `d ≥ 1`.
* `Cslib.Complexity.PPSZ.mu_div_sub_qbar_le_eps`:
  `mu k / (k - 1) - qbar k d ≤ 3 / ((d - 1) (k - 2) + 2)` for `k ≥ 3`, `d ≥ 1` (PPSZ Lemma 8).
* `Cslib.Complexity.PPSZ.mu_div_sub_qbar_le`: `mu k / (k - 1) - qbar k d ≤ 6 / (d k)` for `k ≥ 2`,
  `d ≥ 1`.
* `Cslib.Complexity.PPSZ.pi_sq_sub_le_qbar`: `π ^ 2 / (6 k) - 6 / (d k) ≤ qbar k d` for `k ≥ 2`,
  `d ≥ 1`.

## References

* [R. Paturi, P. Pudlák, M. E. Saks, F. Zane, *An improved exponential-time algorithm for
  k-SAT*][PaturiPudlakSaksZane2005]
-/

public section

namespace Cslib.Complexity.PPSZ

open Finset Filter MeasureTheory Set

variable {k d : ℕ}

/-- **Asymptotic lower bound on `μ_k / (k - 1)`**
[Paturi, Pudlák, Saks, and Zane, Section 5, proof of Theorem 6 (p. 363)][PaturiPudlakSaksZane2005]:
`π ^ 2 / (6 k) ≤ mu k / (k - 1)` for all `k ≥ 2`. -/
theorem pi_sq_div_six_mul_le_mu_div (hk : 2 ≤ k) :
    Real.pi ^ 2 / (6 * k) ≤ mu k / ((k : ℝ) - 1) := by
  rw [mu_div_eq_tsum hk]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hzeta : HasSum (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have hscaled : HasSum (fun j : ℕ => (1 : ℝ) / (k * ((j : ℝ) + 1) ^ 2))
      (Real.pi ^ 2 / (6 * k)) := by
    simpa only [← div_eq_inv_mul, div_div, mul_comm (k : ℝ)] using hzeta.mul_left (k : ℝ)⁻¹
  have hsum_rhs : Summable fun j : ℕ =>
      1 / (((j : ℝ) + 1) * (((k : ℝ) - 1) * ((j : ℝ) + 1) + 1)) := by
    refine ((summable_mu hk).div_const ((k : ℝ) - 1)).congr fun j => ?_
    have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
    rw [div_div]
    congr 1
    field_simp
  rw [← hscaled.tsum_eq]
  refine hscaled.summable.tsum_le_tsum (fun j => one_div_le_one_div_of_le ?_ ?_) hsum_rhs
  · exact mul_pos (by positivity) (by nlinarith [j.cast_nonneg (α := ℝ)])
  · nlinarith [j.cast_nonneg (α := ℝ)]

/-- Elementary sum-of-powers inequality `m ^ 2 * a ^ (m - 1) ≤ (∑ j < m, a ^ j) ^ 2` for `a ≥ 0`
and `m ≥ 1`. -/
private theorem sq_mul_pow_le_geom_sum_sq (m : ℕ) (hm : 1 ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    (m : ℝ) ^ 2 * a ^ (m - 1) ≤ (∑ j ∈ range m, a ^ j) ^ 2 := by
  have hpair (p q : ℕ) (hpq : p + q = 2 * (m - 1)) : 2 * a ^ (m - 1) ≤ a ^ p + a ^ q := by
    wlog hle : p ≤ q generalizing p q
    · simpa only [add_comm (a ^ q)] using this q p (add_comm q p ▸ hpq) (le_of_not_ge hle)
    set r := m - 1 - p
    have hid : a ^ p + a ^ q - 2 * a ^ (m - 1) = a ^ p * (1 - a ^ r) ^ 2 := by
      rw [show q = p + r * 2 by omega, show m - 1 = p + r by omega, pow_add, pow_mul, pow_add]
      ring
    linarith [show 0 ≤ a ^ p * (1 - a ^ r) ^ 2 by positivity]
  have hsq : (∑ j ∈ range m, a ^ j) ^ 2 =
      ∑ i ∈ range m, ∑ j ∈ range m, a ^ (i + (m - 1 - j)) := by
    simp_rw [pow_add, ← sum_mul_sum, sq, sum_range_reflect (fun j => a ^ j) m]
  have h2 : 2 * ((m : ℝ) ^ 2 * a ^ (m - 1)) ≤ 2 * (∑ j ∈ range m, a ^ j) ^ 2 :=
    calc 2 * ((m : ℝ) ^ 2 * a ^ (m - 1))
        = ∑ _i ∈ range m, ∑ _j ∈ range m, 2 * a ^ (m - 1) := by
          simp only [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ range m, ∑ j ∈ range m, (a ^ (i + (m - 1 - j)) + a ^ (j + (m - 1 - i))) :=
          sum_le_sum fun i hi => sum_le_sum fun j hj =>
            hpair _ _ (by have := mem_range.mp hi; have := mem_range.mp hj; omega)
      _ = 2 * (∑ j ∈ range m, a ^ j) ^ 2 := by
          simp_rw [sum_add_distrib]
          rw [← hsq, sum_comm, ← hsq, two_mul]
  linarith

/-- For `a ∈ [0, 1]` and `m ≥ 1`, `∑ j < m, (1 - a ^ j) ≤ (m - 1) (1 - a) ∑ j < m, a ^ j`. -/
private theorem sum_one_sub_pow_le (m : ℕ) (hm : 1 ≤ m) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∑ j ∈ range m, (1 - a ^ j) ≤ ((m : ℝ) - 1) * (1 - a) * ∑ j ∈ range m, a ^ j := by
  have hterm : ∀ j ∈ range m, 1 - a ^ j ≤ (1 - a) * ∑ i ∈ range m, a ^ i := fun j hj => by
    rw [show 1 - a ^ j = (1 - a) * ∑ i ∈ range j, a ^ i by linarith [geom_sum_mul_neg a j]]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hj).le) fun _ _ _ => by positivity)
      (sub_nonneg.mpr ha1)
  rw [← add_sum_erase _ _ (mem_range.mpr hm), pow_zero, sub_self, zero_add]
  refine (sum_le_card_nsmul _ _ _ fun j hj => hterm j (mem_of_mem_erase hj)).trans_eq ?_
  rw [card_erase_of_mem (mem_range.mpr hm), card_range, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one,
    mul_assoc]

/-- Pointwise convergence bound on `[r_c, 1]`: `1 - Q k d r ≤ ((k - 1) (1 - r)) ^ d`. -/
private theorem one_sub_Q_le (hk : 3 ≤ k) {r : ℝ}
    (hr0 : ((k : ℝ) - 2) / ((k : ℝ) - 1) ≤ r) (hr1 : r ≤ 1) (d : ℕ) :
    1 - Q k d r ≤ (((k : ℝ) - 1) * (1 - r)) ^ d := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hr_mem : r ∈ Icc (0 : ℝ) 1 :=
    ⟨le_trans (div_nonneg (by linarith) (by linarith)) hr0, hr1⟩
  induction d with
  | zero => rw [Q_zero, sub_zero, pow_zero]
  | succ d ih =>
    rw [Q_succ]
    set q := Q k d r
    have hq : q ∈ Icc (0 : ℝ) 1 := Q_mem_Icc hr_mem
    have hbern := one_add_mul_le_pow
      (show (-2 : ℝ) ≤ -(1 - r) * (1 - q) by nlinarith [hq.1, hq.2, hr_mem.1, hr_mem.2]) (k - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one,
      show 1 + -(1 - r) * (1 - q) = r + (1 - r) * q by ring] at hbern
    calc 1 - (r + (1 - r) * q) ^ (k - 1)
        ≤ ((k : ℝ) - 1) * (1 - r) * (1 - q) := by linarith
      _ ≤ ((k : ℝ) - 1) * (1 - r) * (((k : ℝ) - 1) * (1 - r)) ^ d :=
          mul_le_mul_of_nonneg_left ih (by nlinarith)
      _ = (((k : ℝ) - 1) * (1 - r)) ^ (d + 1) := (pow_succ' ..).symm

/-- Pointwise convergence bound on `[0, r_c)`:
`R k r - Q k d r ≤ exp (-(d (k - 1) / 2) (r_c - r))`. -/
private theorem R_sub_Q_le_exp (hk : 3 ≤ k) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < ((k : ℝ) - 2) / ((k : ℝ) - 1)) (d : ℕ) :
    R k r - Q k d r ≤
      Real.exp (-((d : ℝ) * ((k : ℝ) - 1) / 2 * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r))) := by
  set m : ℕ := k - 1
  have hm1 : 1 ≤ m := by omega
  have hmcast : (m : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hr_mem : r ∈ Icc (0 : ℝ) 1 :=
    ⟨hr0, hr.le.trans ((div_le_one (by linarith)).mpr (by linarith))⟩
  have hR_lt : R k r < 1 := R_lt_one hk hr0 hr
  set a : ℝ := r + (1 - r) * R k r
  have ha_pow : a ^ m = R k r := R_eq hr_mem
  have ha0 : 0 ≤ a := (add_one_sub_mul_mem_Icc hr_mem (R_mem_Icc hr_mem)).1
  have ha1 : a < 1 := by_contra fun h => hR_lt.not_ge (ha_pow ▸ one_le_pow₀ (le_of_not_gt h))
  set A : ℝ := ∑ j ∈ range m, a ^ j
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one <| by
    simpa only [pow_zero] using
      single_le_sum (fun j _ => pow_nonneg ha0 j) (mem_range.mpr hm1)
  have h1rA : (1 - r) * A = 1 := by
    have hgeom : (1 - a) * A = 1 - a ^ m := by linarith [geom_sum_mul_neg a m]
    have hrel : (1 - r) * (1 - a ^ m) = 1 - a := by rw [ha_pow]; ring
    nlinarith
  set lam : ℝ := m * a ^ (m - 1) * (1 - r)
  have hlam0 : 0 ≤ lam := mul_nonneg (by positivity) (sub_nonneg.mpr hr_mem.2)
  -- induction on `t`: `R k r - Q k t r ≤ lam ^ t`
  have hRQ (t : ℕ) : R k r - Q k t r ≤ lam ^ t := by
    induction t with
    | zero => rw [Q_zero, sub_zero, pow_zero]; exact hR_lt.le
    | succ t ih =>
      rw [Q_succ]
      set b : ℝ := r + (1 - r) * Q k t r
      have hb0 : 0 ≤ b := (add_one_sub_mul_mem_Icc hr_mem (Q_mem_Icc hr_mem)).1
      have hba : b ≤ a := by nlinarith [Q_le_R (k := k) hr_mem t, hr_mem.2]
      have hsum : ∑ j ∈ range m, a ^ j * b ^ (m - 1 - j) ≤ m * a ^ (m - 1) := by
        refine (sum_le_card_nsmul _ _ _ fun j hj => ?_).trans_eq
          (by rw [card_range, nsmul_eq_mul])
        calc a ^ j * b ^ (m - 1 - j)
            ≤ a ^ j * a ^ (m - 1 - j) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hba _) (pow_nonneg ha0 j)
          _ = a ^ (m - 1) := by
              rw [← pow_add, Nat.add_sub_cancel' (by have := mem_range.mp hj; omega)]
      calc R k r - b ^ m
          = (a - b) * ∑ j ∈ range m, a ^ j * b ^ (m - 1 - j) := by
            rw [← ha_pow]; linarith [geom_sum₂_mul a b m]
        _ ≤ (a - b) * (m * a ^ (m - 1)) := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hba)
        _ = lam * (R k r - Q k t r) := by simp only [a, b, lam]; ring
        _ ≤ lam ^ (t + 1) := (mul_le_mul_of_nonneg_left ih hlam0).trans_eq (pow_succ' ..).symm
  -- bound `lam ^ 2 ≤ a ^ (m - 1) ≤ exp (-(m (r_c - r)))`
  have hlam_sq : lam ^ 2 ≤ a ^ (m - 1) := by
    refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hA_pos)
    have hlamA : lam * A = m * a ^ (m - 1) := by
      calc (m : ℝ) * a ^ (m - 1) * (1 - r) * A = m * a ^ (m - 1) * ((1 - r) * A) := by ring
        _ = m * a ^ (m - 1) := by rw [h1rA, mul_one]
    calc lam ^ 2 * A ^ 2 = (lam * A) ^ 2 := (mul_pow ..).symm
      _ = (m : ℝ) ^ 2 * a ^ (m - 1) * a ^ (m - 1) := by rw [hlamA]; ring
      _ ≤ a ^ (m - 1) * A ^ 2 :=
        (mul_le_mul_of_nonneg_right (sq_mul_pow_le_geom_sum_sq m hm1 ha0)
          (pow_nonneg ha0 _)).trans_eq (mul_comm _ _)
  have hrc : (m : ℝ) * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r) ≤ ((m : ℝ) - 1) * (1 - a) := by
    have h1 := sum_one_sub_pow_le m hm1 ha0 ha1.le
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
    refine le_of_mul_le_mul_right ?_ hA_pos
    have hlhs : (m : ℝ) * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r) * A = m - A := by
      have heq : (m : ℝ) * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r) = m * (1 - r) - 1 := by
        rw [← hmcast, show (k : ℝ) - 2 = (m : ℝ) - 1 by linarith]
        field_simp
        ring
      rw [heq]
      nlinarith [h1rA]
    rwa [hlhs]
  have hlam_exp : lam ^ 2 ≤ Real.exp (-((m : ℝ) * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r))) := by
    have ha_exp : a ≤ Real.exp (-(1 - a)) := by
      simpa only [show -(1 - a) = a - 1 by ring, sub_add_cancel] using Real.add_one_le_exp (a - 1)
    refine hlam_sq.trans ((pow_le_pow_left₀ ha0 ha_exp (m - 1)).trans ?_)
    rw [← Real.exp_natCast_mul, Nat.cast_sub hm1, Nat.cast_one]
    exact Real.exp_le_exp.mpr (by linarith)
  set E := Real.exp (-((d : ℝ) * ((k : ℝ) - 1) / 2 * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r)))
  have hsq : (lam ^ d) ^ 2 ≤ E ^ 2 :=
    calc (lam ^ d) ^ 2 = (lam ^ 2) ^ d := by rw [← pow_mul, mul_comm d 2, pow_mul]
      _ ≤ (Real.exp (-((m : ℝ) * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r)))) ^ d :=
          pow_le_pow_left₀ (sq_nonneg lam) hlam_exp d
      _ = E ^ 2 := by
          simp only [E, ← Real.exp_natCast_mul, hmcast]; congr 1; push_cast; ring
  exact (hRQ d).trans (le_of_sq_le_sq hsq (Real.exp_nonneg _))

/-- Helper integral `∫ r in a..1, (c * (1 - r)) ^ d = (c * (1 - a)) ^ (d + 1) / (c * (d + 1))`
for `c > 0`. -/
private theorem integral_mul_one_sub_pow {a c : ℝ} (hc : 0 < c) (d : ℕ) :
    ∫ r in a..1, (c * (1 - r)) ^ d = (c * (1 - a)) ^ (d + 1) / (c * (d + 1)) := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hderiv : ∀ r ∈ Set.uIcc a 1,
      HasDerivAt (fun x : ℝ => -((c * (1 - x)) ^ (d + 1) / (c * ((d : ℝ) + 1))))
        ((c * (1 - r)) ^ d) r := fun r _ => by
    have h0 : HasDerivAt (fun x : ℝ => c * (1 - x)) (-c) r := by
      simpa using ((hasDerivAt_id' r).const_sub 1).const_mul c
    have h := ((h0.pow (d + 1)).div_const (c * ((d : ℝ) + 1))).neg
    convert h using 1
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a 1)]
  simp [zero_pow (Nat.succ_ne_zero d)]

/-- **Sharper quantitative rate for `qbar k d` (`k ≥ 3`)** (original constant `3 / (d (k - 1))`,
strengthening [Paturi, Pudlák, Saks, and Zane, Lemma 8 (p. 351)][PaturiPudlakSaksZane2005]):
for all `k ≥ 3` and `d ≥ 1`, `mu k / (k - 1) - qbar k d ≤ 3 / (d (k - 1))`. -/
theorem mu_div_sub_qbar_le_three_div_mul (hk : 3 ≤ k) (hd : 1 ≤ d) :
    mu k / ((k : ℝ) - 1) - qbar k d ≤ 3 / (d * ((k : ℝ) - 1)) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  set rc : ℝ := ((k : ℝ) - 2) / ((k : ℝ) - 1)
  have hrc0 : 0 ≤ rc := div_nonneg (by linarith) hm_pos.le
  have hrc1 : rc ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
  have hint_R : IntervalIntegrable (R k) volume 0 1 :=
    (continuousOn_R hk).intervalIntegrable_of_Icc zero_le_one
  have hint_Q : IntervalIntegrable (Q k d) volume 0 1 := (continuous_Q k d).intervalIntegrable 0 1
  have hsub : IntervalIntegrable (fun r => R k r - Q k d r) volume 0 1 := hint_R.sub hint_Q
  have hint_0rc : IntervalIntegrable (fun r => R k r - Q k d r) volume 0 rc :=
    hsub.mono_set (by
      rw [Set.uIcc_of_le hrc0, Set.uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hrc1)
  have hint_rc1 : IntervalIntegrable (fun r => R k r - Q k d r) volume rc 1 :=
    hsub.mono_set (by
      rw [Set.uIcc_of_le hrc1, Set.uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hrc0 le_rfl)
  have hsplit : mu k / ((k : ℝ) - 1) - qbar k d =
      (∫ r in (0 : ℝ)..rc, (R k r - Q k d r)) + ∫ r in rc..1, (R k r - Q k d r) := by
    rw [← integral_R (by omega), qbar, ← intervalIntegral.integral_sub hint_R hint_Q,
      intervalIntegral.integral_add_adjacent_intervals hint_0rc hint_rc1]
  -- `[0, rc]`: bounded by `∫ exp (-(c (rc - r))) ≤ 1 / c = 2 / (d (k - 1))`
  set c : ℝ := d * ((k : ℝ) - 1) / 2
  have hc_pos : 0 < c := by positivity
  have hA : ∫ r in (0 : ℝ)..rc, (R k r - Q k d r) ≤ 2 / (d * ((k : ℝ) - 1)) := by
    have hrhs : IntervalIntegrable (fun r => Real.exp (-(c * (rc - r)))) volume 0 rc :=
      Continuous.intervalIntegrable (by fun_prop) 0 rc
    have hle : ∫ r in (0 : ℝ)..rc, (R k r - Q k d r) ≤
        ∫ r in (0 : ℝ)..rc, Real.exp (-(c * (rc - r))) := by
      refine intervalIntegral.integral_mono_ae_restrict hrc0 hint_0rc hrhs ?_
      have hne : ∀ᵐ r ∂volume, r ≠ rc := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with r hrne hrI
      exact R_sub_Q_le_exp hk hrI.1 (lt_of_le_of_ne hrI.2 hrne) d
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) rc,
        HasDerivAt (fun x => c⁻¹ * Real.exp (-(c * (rc - x))))
          (Real.exp (-(c * (rc - r)))) r := fun r _ => by
      have h1 : HasDerivAt (fun x : ℝ => -(c * (rc - x))) c r := by
        convert ((hasDerivAt_id' r).const_mul c).sub_const (c * rc) using 1
        · ext x; ring
        · ring
      convert h1.exp.const_mul c⁻¹ using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hrhs] at hle
    simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one, sub_zero] at hle
    refine hle.trans ?_
    have : c⁻¹ * Real.exp (-(c * rc)) ≥ 0 := by positivity
    calc c⁻¹ - c⁻¹ * Real.exp (-(c * rc)) ≤ c⁻¹ := by linarith
      _ = 2 / (d * ((k : ℝ) - 1)) := by simp only [c]; field_simp
  -- `[rc, 1]`: bounded by `∫ ((k - 1) (1 - r)) ^ d = 1 / ((k - 1) (d + 1)) ≤ 1 / (d (k - 1))`
  have hB : ∫ r in rc..1, (R k r - Q k d r) ≤ 1 / (d * ((k : ℝ) - 1)) := by
    have hle : ∫ r in rc..1, (R k r - Q k d r) ≤ ∫ r in rc..1, (((k : ℝ) - 1) * (1 - r)) ^ d :=
      intervalIntegral.integral_mono_on hrc1 hint_rc1
        (Continuous.intervalIntegrable (by fun_prop) rc 1) fun r hr => by
          rw [R_eq_one hk hr.1 hr.2]; exact one_sub_Q_le hk hr.1 hr.2 d
    rw [integral_mul_one_sub_pow hm_pos d,
      show ((k : ℝ) - 1) * (1 - rc) = 1 by simp only [rc]; field_simp; ring, one_pow] at hle
    exact hle.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  linarith [show 2 / ((d : ℝ) * ((k : ℝ) - 1)) + 1 / (d * ((k : ℝ) - 1)) =
    3 / (d * ((k : ℝ) - 1)) by ring]

/-- **PPSZ forcing-rate bound (Lemma 8)**
[Paturi, Pudlák, Saks, and Zane, Section 3, Lemma 8 (p. 351) and Section 1 (p. 343)]
[PaturiPudlakSaksZane2005]: for all `k ≥ 3` and `d ≥ 1`,
`mu k / (k - 1) - qbar k d ≤ ε_k^(d)` where `ε_k^(d) = 3 / ((d - 1) (k - 2) + 2)`. -/
theorem mu_div_sub_qbar_le_eps (hk : 3 ≤ k) (hd : 1 ≤ d) :
    mu k / ((k : ℝ) - 1) - qbar k d ≤ 3 / (((d : ℝ) - 1) * ((k : ℝ) - 2) + 2) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine (mu_div_sub_qbar_le_three_div_mul hk hd).trans ?_
  gcongr
  · nlinarith
  · linarith

/-- Closed form `Q 2 d r = 1 - (1 - r) ^ d`. -/
private theorem Q_two (d : ℕ) (r : ℝ) : Q 2 d r = 1 - (1 - r) ^ d := by
  induction d with
  | zero => simp [Q_zero]
  | succ d ih => rw [Q_succ, ih]; norm_num; ring

/-- Exact value `mu 2 = 1`. -/
private theorem mu_two : mu 2 = 1 := by
  have hint := integral_R (k := 2) le_rfl
  norm_num at hint
  rw [← hint]
  have hcongr : ∫ r in (0 : ℝ)..1, R 2 r = ∫ _r in (0 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ r ∂volume, r ≠ (0 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with r hr0 hr
    rw [uIoc_of_le zero_le_one] at hr
    have hlim : Tendsto (fun d => Q 2 d r) atTop (nhds (1 - 0)) := by
      simp_rw [Q_two]
      exact tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hr.2]) (by linarith [hr.1]))
    rw [sub_zero] at hlim
    exact tendsto_nhds_unique (tendsto_Q ⟨hr.1.le, hr.2⟩) hlim
  simpa using hcongr

/-- **Uniform quantitative convergence rate for `qbar k d` (`k ≥ 2`)** (original explicit constant
`6 / (d k)`, extending `mu_div_sub_qbar_le_three_div_mul` to `k = 2`): for all `k ≥ 2` and `d ≥ 1`,
`mu k / (k - 1) - qbar k d ≤ 6 / (d k)`. -/
theorem mu_div_sub_qbar_le (hk : 2 ≤ k) (hd : 1 ≤ d) :
    mu k / ((k : ℝ) - 1) - qbar k d ≤ 6 / ((d : ℝ) * k) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hq2 : qbar 2 d = 1 - 1 / ((d : ℝ) + 1) := by
      rw [qbar, funext (Q_two d), intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      simpa using integral_mul_one_sub_pow (a := 0) (c := 1) zero_lt_one d
    rw [mu_two, hq2, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, div_one, sub_sub_cancel,
      Nat.cast_ofNat]
    exact (one_div_le_one_div_of_le hd_pos (by linarith)).trans
      ((div_le_div_iff₀ hd_pos (by positivity)).mpr (by linarith))
  · have hk3' : 3 ≤ k := hk3
    have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk3'
    have hk_pos : (0 : ℝ) < k := by linarith
    refine (mu_div_sub_qbar_le_three_div_mul hk3' hd).trans ?_
    rw [div_le_div_iff₀ (mul_pos hd_pos (by linarith)) (mul_pos hd_pos hk_pos)]
    nlinarith

/-- **Explicit lower bound on `qbar k d` (`k ≥ 2`)** (original explicit form combining
`pi_sq_div_six_mul_le_mu_div` and `mu_div_sub_qbar_le`): for all `k ≥ 2` and `d ≥ 1`,
`π ^ 2 / (6 k) - 6 / (d k) ≤ qbar k d`. -/
theorem pi_sq_sub_le_qbar (hk : 2 ≤ k) (hd : 1 ≤ d) :
    Real.pi ^ 2 / (6 * k) - 6 / ((d : ℝ) * k) ≤ qbar k d := by
  linarith [pi_sq_div_six_mul_le_mu_div hk, mu_div_sub_qbar_le hk hd]

end Cslib.Complexity.PPSZ
