/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Rate Regime Analytics for Folded Reed–Solomon Proximity Gaps

Analytic parameter bounds for iterated kernel shrinkage (IKS) in the low-rate regime of Folded
Reed–Solomon codes: polynomial error numerators in `n` and `r^(m + 1)`, strict separation beyond
the Johnson bound, and exact analytic dominance of the IKS exponent over point sampling.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.frs_low_rate_poly_error`: in the low-rate regime `k ≤ n / q₀`,
  the Guruswami–Wang and IKS preconditions hold with polynomial error numerator
  `errIKS n k s r t Δ m ≤ Δ * n^3 * r^(m + 1)`.
* `Cslib.Code.FoldedRSProximityGaps.frs_low_rate_beyond_johnson`: the parameter regime of
  `frs_low_rate_poly_error` lies strictly beyond the Johnson bound `(t / n)^2 < k / (s * n)`.
* `Cslib.Code.FoldedRSProximityGaps.iks_exponent_dominates_pts`: exact analytic exponent dominance
  `R * Real.log (1 / R) < 1 - R` on `(0, 1)`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

/-- Arithmetic bound on `errIKS` in the low-rate parameter regime. -/
private lemma errIKS_low_rate_bound {m n k s r t Δ : ℕ}
    (hr4 : 4 ≤ r) (hrn : r ≤ n) (hkn : k ≤ n) (ht2 : 2 ≤ t) (htn : t ≤ n)
    (hs_sub : s - r + 1 = r + 1)
    (hsig_ge : 3 / (r : ℝ) ^ m ≤ sigmaIKS n k s r t m) :
    errIKS n k s r t Δ m ≤ (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) ^ (m + 1) := by
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
  have hnR : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := le_trans hrR hnR
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hrm_pos : (0 : ℝ) < (r : ℝ) ^ m := pow_pos hr_pos m
  have hΔ : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
  set dZ : ℝ := (gwDZ n k s r Δ : ℝ)
  set BZ : ℝ := (gwBZ n k s r Δ : ℝ)
  have hdZ_nn : 0 ≤ dZ := Nat.cast_nonneg _
  have hdZ_le : dZ ≤ (5 / 4 : ℝ) * (Δ : ℝ) * (n : ℝ) * (r : ℝ) := by
    have h1 : gwDZ n k s r Δ ≤ Δ * (n * (r + 1)) := by
      unfold gwDZ; rw [hs_sub]; exact Nat.mul_le_mul_left Δ (Nat.min_le_left _ _)
    have h1R : dZ ≤ (Δ : ℝ) * ((n : ℝ) * ((r : ℝ) + 1)) := by
      change (gwDZ n k s r Δ : ℝ) ≤ _; exact_mod_cast h1
    have hr54 : (r : ℝ) + 1 ≤ (5 / 4 : ℝ) * (r : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr54 (le_of_lt hn_pos)) hΔ
    linarith
  have hkdZ_le : (k : ℝ) * dZ ≤ (5 / 4 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 2 * (r : ℝ) := by
    have hkR : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    have h1 := mul_le_mul hkR hdZ_le hdZ_nn (le_of_lt hn_pos)
    linarith [show (n : ℝ) * ((5 / 4 : ℝ) * (Δ : ℝ) * (n : ℝ) * (r : ℝ)) =
      (5 / 4 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 2 * (r : ℝ) by ring]
  have hBZ_eq : BZ = (k : ℝ) * dZ + (Δ : ℝ) := by unfold BZ dZ gwBZ; push_cast; rfl
  have hnt_le : ((n - t + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show n - t + 1 ≤ n by omega)
  have hnum_le : (k : ℝ) * dZ + ((n - t + 1 : ℕ) : ℝ) * BZ ≤
      2 * (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) := by
    have hBZ_nn : 0 ≤ BZ := Nat.cast_nonneg _
    have h1 : ((n - t + 1 : ℕ) : ℝ) * BZ ≤ (n : ℝ) * BZ :=
      mul_le_mul_of_nonneg_right hnt_le hBZ_nn
    have hn54 : (n : ℝ) + 1 ≤ (5 / 4 : ℝ) * (n : ℝ) := by linarith
    have hkdZ_nn : 0 ≤ (k : ℝ) * dZ := mul_nonneg (Nat.cast_nonneg _) hdZ_nn
    have h2 : ((n : ℝ) + 1) * ((k : ℝ) * dZ) ≤
        ((5 / 4 : ℝ) * (n : ℝ)) * ((5 / 4 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 2 * (r : ℝ)) :=
      mul_le_mul hn54 hkdZ_le hkdZ_nn (by linarith)
    have hnsq : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc (16 : ℝ) = 4 * 4 := by norm_num
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul hn4 hn4 (by norm_num) (le_of_lt hn_pos)
        _ = (n : ℝ) ^ 2 := (sq _).symm
    have hn2r : (64 : ℝ) ≤ (n : ℝ) ^ 2 * (r : ℝ) := by
      calc (64 : ℝ) = 16 * 4 := by norm_num
        _ ≤ (n : ℝ) ^ 2 * (r : ℝ) := mul_le_mul hnsq hrR (by norm_num) (sq_nonneg _)
    have h3 : (n : ℝ) * (Δ : ℝ) ≤ (1 / 64 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) := by
      have hc : 0 ≤ (n : ℝ) * (Δ : ℝ) / 64 :=
        div_nonneg (mul_nonneg (le_of_lt hn_pos) hΔ) (by norm_num)
      have hm := mul_le_mul_of_nonneg_left hn2r hc
      linarith [show (n : ℝ) * (Δ : ℝ) / 64 * 64 = (n : ℝ) * (Δ : ℝ) by ring,
        show (n : ℝ) * (Δ : ℝ) / 64 * ((n : ℝ) ^ 2 * (r : ℝ)) =
          (1 / 64 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) by ring]
    have h4 : ((5 / 4 : ℝ) * (n : ℝ)) * ((5 / 4 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 2 * (r : ℝ)) =
        (25 / 16 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) := by ring
    have hdn3r_nn : 0 ≤ (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) := by positivity
    rw [hBZ_eq] at h1 ⊢
    linarith [show (k : ℝ) * dZ + (n : ℝ) * ((k : ℝ) * dZ + (Δ : ℝ)) =
      ((n : ℝ) + 1) * ((k : ℝ) * dZ) + (n : ℝ) * (Δ : ℝ) by ring]
  have hdiv_le : ((k : ℝ) * dZ + ((n - t + 1 : ℕ) : ℝ) * BZ) / sigmaIKS n k s r t m ≤
      (2 / 3 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) ^ (m + 1) := by
    have h3rm_pos : (0 : ℝ) < 3 / (r : ℝ) ^ m := div_pos (by norm_num) hrm_pos
    have hnum_nn : (0 : ℝ) ≤ 2 * (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) := by positivity
    calc ((k : ℝ) * dZ + ((n - t + 1 : ℕ) : ℝ) * BZ) / sigmaIKS n k s r t m
        ≤ (2 * (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ)) / (3 / (r : ℝ) ^ m) :=
          div_le_div₀ hnum_nn hnum_le h3rm_pos hsig_ge
      _ = (2 / 3 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) ^ (m + 1) := by
          rw [pow_succ, div_div_eq_mul_div]; ring
  have hrm_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ m := one_le_pow₀ (by linarith)
  have hkdZ_le2 : (k : ℝ) * dZ ≤ (5 / 16 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) ^ (m + 1) := by
    have h1 : (5 / 4 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 2 * (r : ℝ) ≤
        (5 / 16 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) := by
      have hc : 0 ≤ (5 / 16 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 2 * (r : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hn4 hc
      linarith
    have h2 : (5 / 16 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) ≤
        (5 / 16 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) ^ (m + 1) := by
      have hc : 0 ≤ (5 / 16 : ℝ) * (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hrm_ge1 hc
      rw [pow_succ (r : ℝ) m, mul_comm ((r : ℝ) ^ m) (r : ℝ)]
      linarith
    linarith
  have herr_eq : errIKS n k s r t Δ m =
      (k : ℝ) * dZ + ((k : ℝ) * dZ + ((n - t + 1 : ℕ) : ℝ) * BZ) / sigmaIKS n k s r t m := by
    unfold errIKS dZ BZ
    push_cast [Nat.cast_sub htn]
    rfl
  rw [herr_eq]
  have hdn3rm_nn : 0 ≤ (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) ^ (m + 1) := by positivity
  linarith

/-- Helper with abstract `r, s, t` parameters to keep `frs_low_rate_poly_error` fast. -/
private lemma frs_low_rate_poly_error_aux {m q0 n k Δ r s t : ℕ}
    (hm : 2 ≤ m) (hq0 : 2 ≤ q0) (hn : q0 ^ m ≤ n) (hk1 : 1 ≤ k) (hk : k * q0 ≤ n)
    (hr_def : r = q0 ^ m) (hs_def : s = 2 * r) (ht_def : t = (2 * n + r - 1) / r) :
    k - 1 ≤ n * (s - r + 1) ∧ gwD0 n k s r ≤ (s - r + 1) * t ∧ t ≤ n ∧
      (gwDMax k r : ℝ) * (MStar k s (gwDMax k r)) ^ m < (t : ℝ) ^ m ∧
      errIKS n k s r t Δ m ≤ (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) ^ (m + 1) := by
  have hr4 : 4 ≤ r := by
    rw [hr_def]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ q0 ^ 2 := Nat.pow_le_pow_left hq0 2
      _ ≤ q0 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hrn : r ≤ n := hr_def ▸ hn
  have hs_sub : s - r + 1 = r + 1 := by omega
  have hkn : k ≤ n := by nlinarith
  have hrt_ge : 2 * n ≤ r * t := by
    rw [ht_def]
    have h1 := Nat.div_add_mod (2 * n + r - 1) r
    have h2 := Nat.mod_lt (2 * n + r - 1) (show 0 < r by omega)
    omega
  have hrt_le : r * t ≤ 2 * n + r - 1 := by rw [ht_def]; exact Nat.mul_div_le _ _
  have ht_ge2 : 2 ≤ t := by
    have : r * 2 ≤ r * t := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (show 0 < r by omega)
  have h1 : k - 1 ≤ n * (s - r + 1) := by
    rw [hs_sub]
    calc k - 1 ≤ n := by omega
      _ ≤ n * (r + 1) := Nat.le_mul_of_pos_right n (by omega)
  have h2 : gwD0 n k s r ≤ (s - r + 1) * t := by
    rw [hs_sub]
    unfold gwD0 gwD1
    rw [hs_sub]
    set q := (n * (r + 1) + 1 - k) / (r + 1)
    have hdiv_le : q * (r + 1) ≤ n * (r + 1) + 1 - k := Nat.div_mul_le_self _ _
    have hk_le_nr : k ≤ n * (r + 1) + 1 := by nlinarith
    have hD0_mul : (q + k) * (r + 1) ≤ 2 * n * (r + 1) := by
      have h1' : q * (r + 1) + k ≤ n * (r + 1) + 1 := by omega
      have h2' : k * r ≤ n * r := Nat.mul_le_mul_right r hkn
      have h3' : 1 ≤ n := by omega
      nlinarith
    have hD0_le : q + 1 + k - 1 ≤ 2 * n := by
      have : q + k ≤ 2 * n := Nat.le_of_mul_le_mul_right hD0_mul (by omega)
      omega
    have h2n_le : 2 * n ≤ (r + 1) * t := by
      have : r * (2 * n) ≤ r * ((r + 1) * t) := by
        calc r * (2 * n) ≤ r * (r * t) := Nat.mul_le_mul_left r hrt_ge
          _ ≤ r * ((r + 1) * t) := Nat.mul_le_mul_left r (Nat.mul_le_mul_right t (by omega))
      exact Nat.le_of_mul_le_mul_left this (by omega)
    omega
  have h3 : t ≤ n := by
    have : r * t ≤ r * n := by
      have : 2 * n + r - 1 ≤ 4 * n := by omega
      have : 4 * n ≤ r * n := Nat.mul_le_mul_right n hr4
      omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
  have hnR : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
  have hq0R : (2 : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast hq0
  have hrt_geR : 2 * (n : ℝ) ≤ (r : ℝ) * (t : ℝ) := by exact_mod_cast hrt_ge
  have hk_q0R : (k : ℝ) * (q0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hM_nn : 0 ≤ MStar k s (gwDMax k r) := MStar_nonneg (by omega)
  have hM_lt : MStar k s (gwDMax k r) < (t : ℝ) / (2 * (q0 : ℝ)) := by
    have hr_posR : (0 : ℝ) < (r : ℝ) := by linarith
    have hsR : (s : ℝ) = 2 * (r : ℝ) := by exact_mod_cast hs_def
    have hs_posR : (0 : ℝ) < (s : ℝ) := by linarith
    have hM_lt_kr : MStar k s (gwDMax k r) < (k : ℝ) / (r : ℝ) := by
      unfold MStar
      have hd_pos : 1 ≤ gwDMax k r := by unfold gwDMax; omega
      have hne : ¬ (gwDMax k r = 0 ∨ k = 0) := by omega
      simp only [hne, ↓reduceIte]
      apply max_lt
      · rw [div_lt_div_iff₀ hs_posR hr_posR]
        have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        nlinarith
      · have hd_le_r1 : gwDMax k r ≤ r - 1 := Nat.min_le_left _ _
        have hden_gt : (r : ℝ) < (s : ℝ) - (gwDMax k r : ℝ) + 1 := by
          have : (gwDMax k r : ℝ) ≤ (r : ℝ) - 1 := by
            have := Nat.cast_le (α := ℝ).mpr hd_le_r1
            rw [Nat.cast_sub (by omega)] at this; simpa using this
          linarith
        have hden_pos : (0 : ℝ) < (s : ℝ) - (gwDMax k r : ℝ) + 1 := by linarith
        rw [div_lt_div_iff₀ hden_pos hr_posR]
        have hd_posR : (1 : ℝ) ≤ (gwDMax k r : ℝ) := by exact_mod_cast hd_pos
        have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        nlinarith
    have hkr_le : (k : ℝ) / (r : ℝ) ≤ (t : ℝ) / (2 * (q0 : ℝ)) := by
      rw [div_le_div_iff₀ hr_posR (by linarith : (0 : ℝ) < 2 * (q0 : ℝ))]
      nlinarith
    exact lt_of_lt_of_le hM_lt_kr hkr_le
  have hdmax_lt : (gwDMax k r : ℝ) < (r : ℝ) := by
    have : gwDMax k r < r := by unfold gwDMax; omega
    exact_mod_cast this
  have hdmax_pos : (0 : ℝ) < (gwDMax k r : ℝ) := by
    have : 0 < gwDMax k r := by unfold gwDMax; omega
    exact_mod_cast this
  have h2m : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hpow_bound : (gwDMax k r : ℝ) * (MStar k s (gwDMax k r)) ^ m < (t : ℝ) ^ m / 4 := by
    have hpow_lt : (MStar k s (gwDMax k r)) ^ m < ((t : ℝ) / (2 * (q0 : ℝ))) ^ m :=
      pow_lt_pow_left₀ hM_lt hM_nn (by omega)
    have hr_pow : (r : ℝ) = (q0 : ℝ) ^ m := by exact_mod_cast hr_def
    have hq0_pos : (0 : ℝ) < (q0 : ℝ) := by linarith
    have hrhs_nn : (0 : ℝ) ≤ ((t : ℝ) / (2 * (q0 : ℝ))) ^ m := by positivity
    calc (gwDMax k r : ℝ) * (MStar k s (gwDMax k r)) ^ m
        < (gwDMax k r : ℝ) * ((t : ℝ) / (2 * (q0 : ℝ))) ^ m :=
          mul_lt_mul_of_pos_left hpow_lt hdmax_pos
      _ ≤ (r : ℝ) * ((t : ℝ) / (2 * (q0 : ℝ))) ^ m :=
          mul_le_mul_of_nonneg_right (le_of_lt hdmax_lt) hrhs_nn
      _ = (q0 : ℝ) ^ m * ((t : ℝ) ^ m / ((2 : ℝ) ^ m * (q0 : ℝ) ^ m)) := by
          rw [hr_pow, div_pow, mul_pow]
      _ = (t : ℝ) ^ m / (2 : ℝ) ^ m := by
          have hq0m : (q0 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [hq0m]
      _ ≤ (t : ℝ) ^ m / 4 :=
          div_le_div_of_nonneg_left (pow_nonneg (le_of_lt ht_pos) m) (by norm_num) h2m
  have h4 : (gwDMax k r : ℝ) * (MStar k s (gwDMax k r)) ^ m < (t : ℝ) ^ m := by
    have htm_pos : (0 : ℝ) < (t : ℝ) ^ m := pow_pos ht_pos m
    linarith
  have hsig_ge : 3 / (r : ℝ) ^ m ≤ sigmaIKS n k s r t m := by
    have hr_posR : (0 : ℝ) < (r : ℝ) := by linarith
    have hn_posR : (0 : ℝ) < (n : ℝ) := by linarith
    have hrm_pos : (0 : ℝ) < (r : ℝ) ^ m := pow_pos hr_posR m
    unfold sigmaIKS
    have hnum : (3 / 4 : ℝ) * (t : ℝ) ^ m ≤
        (t : ℝ) ^ m - (gwDMax k r : ℝ) * (MStar k s (gwDMax k r)) ^ m := by
      linarith
    have htn : (2 / (r : ℝ)) ^ m ≤ ((t : ℝ) / (n : ℝ)) ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_div_iff₀ hr_posR hn_posR]
      linarith
    have h1 : (3 / 4 : ℝ) * ((t : ℝ) / (n : ℝ)) ^ m ≤
        ((t : ℝ) ^ m - (gwDMax k r : ℝ) * (MStar k s (gwDMax k r)) ^ m) / (n : ℝ) ^ m := by
      rw [div_pow, mul_div_assoc']
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have h2 : 3 / (r : ℝ) ^ m ≤ (3 / 4 : ℝ) * (2 / (r : ℝ)) ^ m := by
      rw [div_pow, div_le_iff₀ hrm_pos]
      have : (3 / 4 : ℝ) * ((2 : ℝ) ^ m / (r : ℝ) ^ m) * (r : ℝ) ^ m =
          (3 / 4 : ℝ) * (2 : ℝ) ^ m := by
        field_simp [ne_of_gt hrm_pos]
      rw [this]; linarith
    exact h2.trans ((mul_le_mul_of_nonneg_left htn (by norm_num)).trans h1)
  exact ⟨h1, h2, h3, h4, errIKS_low_rate_bound hr4 hrn hkn ht_ge2 h3 hs_sub hsig_ge⟩

/-- Polynomial error `≤ Δ * n^3 * r^(m+1)` in the low-rate regime `k ≤ n / q₀`. -/
theorem frs_low_rate_poly_error {m q0 n k Δ : ℕ}
    (hm : 2 ≤ m) (hq0 : 2 ≤ q0) (hn : q0 ^ m ≤ n) (hk1 : 1 ≤ k) (hk : k * q0 ≤ n) :
    let r := q0 ^ m
    let s := 2 * r
    let t := (2 * n + r - 1) / r
    k - 1 ≤ n * (s - r + 1) ∧ gwD0 n k s r ≤ (s - r + 1) * t ∧ t ≤ n ∧
      (gwDMax k r : ℝ) * (MStar k s (gwDMax k r)) ^ m < (t : ℝ) ^ m ∧
      errIKS n k s r t Δ m ≤ (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) ^ (m + 1) :=
  frs_low_rate_poly_error_aux hm hq0 hn hk1 hk rfl rfl rfl

/-- The low-rate regime of `frs_low_rate_poly_error` lies strictly beyond the Johnson bound. -/
theorem frs_low_rate_beyond_johnson {m q0 n k : ℕ}
    (hm : 2 ≤ m) (hq0 : 2 ≤ q0) (hn : q0 ^ m ≤ n)
    (hklo : n ≤ 2 * q0 * k) (hgap : 36 < q0 ^ (m - 1)) :
    let r := q0 ^ m
    let s := 2 * r
    let t := (2 * n + r - 1) / r
    ((t : ℝ) / (n : ℝ)) ^ 2 < (k : ℝ) / ((s : ℝ) * (n : ℝ)) := by
  intro r s t
  have hr_def : r = q0 ^ m := rfl
  have hs_def : s = 2 * r := rfl
  have ht_def : t = (2 * n + r - 1) / r := rfl
  have hrn : r ≤ n := hr_def ▸ hn
  have hr_pos : 0 < r := hr_def ▸ Nat.pow_pos (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hr_pos hrn)
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hrt_lt : r * t < 3 * n := by
    rw [ht_def]
    have h1 := Nat.mul_div_le (2 * n + r - 1) r
    omega
  have hrt_ltR : (r : ℝ) * (t : ℝ) < 3 * (n : ℝ) := by exact_mod_cast hrt_lt
  have htn_lt : (t : ℝ) / (n : ℝ) < 3 / (r : ℝ) := by
    rw [div_lt_div_iff₀ hn_pos hr_posR]; linarith
  have htn_sq : ((t : ℝ) / (n : ℝ)) ^ 2 < 9 / (r : ℝ) ^ 2 := by
    have hsq := pow_lt_pow_left₀ htn_lt (by positivity) (by norm_num : 2 ≠ 0)
    have h9 : (3 / (r : ℝ)) ^ 2 = 9 / (r : ℝ) ^ 2 := by ring
    rwa [h9] at hsq
  have hR_ge : 1 / (4 * (q0 : ℝ) * (r : ℝ)) ≤ (k : ℝ) / ((s : ℝ) * (n : ℝ)) := by
    have hsR : (s : ℝ) = 2 * (r : ℝ) := by exact_mod_cast (rfl : s = 2 * r)
    rw [hsR, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (n : ℝ) ≤ 2 * (q0 : ℝ) * (k : ℝ) := by exact_mod_cast hklo
    nlinarith
  have hstrict : 9 / (r : ℝ) ^ 2 < 1 / (4 * (q0 : ℝ) * (r : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hgapR : (36 : ℝ) < (q0 : ℝ) ^ (m - 1) := by exact_mod_cast hgap
    have hr_eq : (r : ℝ) = (q0 : ℝ) * (q0 : ℝ) ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      have : r = q0 * q0 ^ (m - 1) := by
        change q0 ^ m = q0 * q0 ^ (m - 1)
        conv_lhs => rw [hm1, pow_succ']
      exact_mod_cast this
    have h36 : 36 * (q0 : ℝ) < (r : ℝ) := by
      rw [hr_eq]; nlinarith [show (0 : ℝ) < q0 by positivity]
    nlinarith
  exact lt_trans htn_sq (lt_of_lt_of_le hstrict hR_ge)

/-- Exact analytic exponent dominance `R * log (1 / R) < 1 - R` on `(0, 1)`. -/
theorem iks_exponent_dominates_pts {R : ℝ} (h0 : 0 < R) (h1 : R < 1) :
    R * Real.log (1 / R) < 1 - R := by
  have hinv_pos : 0 < 1 / R := by positivity
  have hinv_ne1 : 1 / R ≠ 1 := by
    intro heq
    have : 1 = R := by rw [div_eq_iff (ne_of_gt h0), one_mul] at heq; exact heq
    linarith
  have hlog := Real.log_lt_sub_one_of_pos hinv_pos hinv_ne1
  have hmul := mul_lt_mul_of_pos_left hlog h0
  have hrhs : R * (1 / R - 1) = 1 - R := by field_simp [ne_of_gt h0]
  linarith

end Cslib.Code.FoldedRSProximityGaps
