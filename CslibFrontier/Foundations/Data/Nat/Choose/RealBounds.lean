/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib `Analysis/SpecialFunctions/Log/Base.lean` or cslib)

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-valued and logarithmic bounds on binomial coefficients

Exponential, power, and base-2 logarithmic bounds on binomial coefficients and partial binomial
sums over `ℝ`, proved from elementary generating-function arguments and natural-number scaling
inequalities in `CslibFrontier.Foundations.Data.Nat.Choose`.

## Main results

* `Cslib.Choose.RealBounds.sum_choose_le_exp_mul_pow`: Chernoff-style partial-sum upper bound
  `∑_{j ≤ e} C(q, j) ≤ exp (q / T) * T ^ e` for `1 ≤ T`.
* `Cslib.Choose.RealBounds.sum_choose_le_exp_one_mul_div_pow`,
  `Cslib.Choose.RealBounds.choose_le_exp_mul_div_pow`: `(e * q / k) ^ k` upper bounds on partial
  sums and single binomial coefficients.
* `Cslib.Choose.RealBounds.sum_choose_le_two_pow_div_add_one`: integer-budget geometric bound
  `∑_{j ≤ ⌊Γ * N / M⌋} C(C * N, j) ≤ 2 ^ (N / B + 1)`.
* `Cslib.Choose.RealBounds.le_mul_logb_of_two_pow_le_sum_choose_sq`,
  `Cslib.Choose.RealBounds.mul_rpow_le_of_two_pow_le_sum_choose_sq`: logarithmic and exponential
  inversions of `2 ^ m ≤ (∑_{j ≤ e} C(q, j)) ^ 2`.
* `Cslib.Choose.RealBounds.div_pow_le_choose`,
  `Cslib.Choose.RealBounds.mul_logb_div_le_logb_choose`,
  `Cslib.Choose.RealBounds.logb_choose_le_mul_logb_exp_mul_div`: two-sided `(N / k) ^ k` and
  `(e * N / k) ^ k` bounds and their base-2 logarithms.
* `Cslib.Choose.RealBounds.logb_add_choose_le`,
  `Cslib.Choose.RealBounds.log_add_choose_le_two_mul_sqrt`: logarithmic bounds for
  `C(n + m, m)` and `C(m + n, n)`.
* `Cslib.Choose.RealBounds.logb_choose_sub_logb_choose_sub_le`,
  `Cslib.Choose.RealBounds.logb_choose_sub_logb_sub_three_mul_choose_sub_le`: base-2 logarithmic
  loss under shrinking the ground set (and subset size).
* `Cslib.Choose.RealBounds.exists_one_le_and_mul_pow_le_pow`: eventual exponential dominance
  `C * α ^ d ≤ r ^ α` for `1 < r`.
-/

public section

open Finset

namespace Cslib.Choose.RealBounds

/-- Generating-function upper bound on a partial binomial sum: for any `1 ≤ T`,
`∑_{j ≤ e} C(q, j) ≤ exp (q / T) * T ^ e`. -/
theorem sum_choose_le_exp_mul_pow (q e : ℕ) (T : ℝ) (hT : 1 ≤ T) :
    (∑ j ∈ Finset.range (e + 1), (q.choose j : ℝ)) ≤ Real.exp (q / T) * T ^ e := by
  have hTpos : 0 < T := by linarith
  have hterm : ∀ j ∈ range (e + 1),
      (q.choose j : ℝ) ≤ T ^ e * ((1 / T) ^ j * (q.choose j : ℝ)) := by
    intro j hj
    have hje : j ≤ e := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpow : T ^ j ≤ T ^ e := pow_le_pow_right₀ hT hje
    have h1 : (1 : ℝ) ≤ T ^ e * (1 / T) ^ j := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos hTpos j)]
      exact hpow
    calc (q.choose j : ℝ) = 1 * (q.choose j : ℝ) := (one_mul _).symm
      _ ≤ (T ^ e * (1 / T) ^ j) * (q.choose j : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = T ^ e * ((1 / T) ^ j * (q.choose j : ℝ)) := by ring
  have hsum : ∑ j ∈ range (e + 1), (1 / T) ^ j * (q.choose j : ℝ) ≤ (1 / T + 1) ^ q := by
    calc ∑ j ∈ range (e + 1), (1 / T) ^ j * (q.choose j : ℝ)
        ≤ ∑ j ∈ range (q + 1 + (e + 1)), (1 / T) ^ j * (q.choose j : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
            (fun _ _ _ => by positivity)
      _ = ∑ j ∈ range (q + 1), (1 / T) ^ j * (q.choose j : ℝ) := by
          rw [sum_range_add]
          have h0 : ∑ j ∈ range (e + 1),
              (1 / T) ^ (q + 1 + j) * (q.choose (q + 1 + j) : ℝ) = 0 :=
            sum_eq_zero fun j _ => by simp [Nat.choose_eq_zero_of_lt (by omega : q < q + 1 + j)]
          rw [h0, add_zero]
      _ = (1 / T + 1) ^ q := by
          rw [add_pow]
          refine sum_congr rfl fun j _ => ?_
          simp
  have hexp : (1 / T + 1) ^ q ≤ Real.exp (q / T) := by
    calc (1 / T + 1) ^ q ≤ (Real.exp (1 / T)) ^ q :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / T)) q
      _ = Real.exp (q * (1 / T)) := (Real.exp_natCast_mul q (1 / T)).symm
      _ = Real.exp (q / T) := by rw [mul_one_div]
  calc ∑ j ∈ range (e + 1), (q.choose j : ℝ)
      ≤ ∑ j ∈ range (e + 1), T ^ e * ((1 / T) ^ j * (q.choose j : ℝ)) := sum_le_sum hterm
    _ = T ^ e * ∑ j ∈ range (e + 1), (1 / T) ^ j * (q.choose j : ℝ) := (mul_sum _ _ _).symm
    _ ≤ T ^ e * (1 / T + 1) ^ q := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ T ^ e * Real.exp (q / T) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.exp (q / T) * T ^ e := mul_comm _ _

/-- Standard `(e * q / k) ^ k` upper bound on a partial binomial sum for `e ≤ q`. -/
theorem sum_choose_le_exp_one_mul_div_pow {q e : ℕ} (heq : e ≤ q) :
    (∑ j ∈ Finset.range (e + 1), (q.choose j : ℝ)) ≤ (Real.exp 1 * q / e) ^ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (lt_of_lt_of_le he heq)
  have hT : (1 : ℝ) ≤ (q : ℝ) / e := (one_le_div heR).mpr (Nat.cast_le.mpr heq)
  have h := sum_choose_le_exp_mul_pow q e ((q : ℝ) / e) hT
  have hdiv : (q : ℝ) / ((q : ℝ) / e) = (e : ℝ) * 1 := by field_simp
  rw [hdiv, Real.exp_natCast_mul, ← mul_pow, ← mul_div_assoc] at h
  exact h

/-- For all `n k : ℕ`, `C(n, k) ≤ (e * n / k) ^ k`. -/
theorem choose_le_exp_mul_div_pow (n k : ℕ) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  rcases le_or_gt k n with hkn | hnk
  · have hmem : k ∈ range (k + 1) := mem_range.mpr (Nat.lt_succ_self k)
    exact (single_le_sum (fun _ _ => Nat.cast_nonneg _) hmem).trans
      (sum_choose_le_exp_one_mul_div_pow hkn)
  · rw [Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero]
    positivity

/-- Real-exponent geometric upper bound on `∑_{j ≤ ⌊Γ * N / M⌋} C(C * N, j)` under an integer
logarithmic budget `B * Γ * ⌈log₂ (4 * C * M)⌉ ≤ M`. -/
private theorem sum_choose_le_two_rpow_div {C Γ M B : ℕ} (hC : 4 ≤ C) (hΓ : 4 ≤ Γ)
    (hM : Γ ≤ M) (hB : 1 ≤ B) (hbudget : B * Γ * Nat.clog 2 (4 * C * M) ≤ M)
    (N : ℕ) :
    (∑ j ∈ Finset.range (Γ * N / M + 1), ((C * N).choose j : ℝ)) ≤ (2 : ℝ) ^ ((N : ℝ) / B) := by
  set e := Γ * N / M
  set K := Nat.clog 2 (4 * C * M)
  rcases Nat.eq_zero_or_pos e with he0 | hepos
  · simp only [he0, zero_add, range_one, sum_singleton, Nat.choose_zero_right, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hMpos : 0 < M := lt_of_lt_of_le (by omega) hM
  have hMe : M * e ≤ Γ * N := Nat.mul_div_le (Γ * N) M
  have heN : e ≤ N := by
    have : M * e ≤ M * N := hMe.trans (Nat.mul_le_mul_right N hM)
    exact Nat.le_of_mul_le_mul_left this hMpos
  have heq : e ≤ C * N := heN.trans (Nat.le_mul_of_pos_left N (by omega))
  have hGN : Γ * N < M * (e + 1) := by
    simpa [e, Nat.mul_comm] using Nat.lt_mul_div_succ (Γ * N) hMpos
  have h2N : 2 * N ≤ M * e := by
    have h4N : 4 * N ≤ Γ * N := Nat.mul_le_mul_right N hΓ
    have h2Me : M * (e + 1) ≤ 2 * (M * e) := by
      have : M * (e + 1) ≤ M * (2 * e) := Nat.mul_le_mul_left M (by omega)
      linarith
    omega
  have hbase : Real.exp 1 * ((C * N : ℕ) : ℝ) / (e : ℝ) ≤ (2 : ℝ) ^ K := by
    have heR : (0 : ℝ) < e := Nat.cast_pos.mpr hepos
    have hexp : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have hclog : (4 * C * M : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (4 * C * M)
    have h2NR : (2 : ℝ) * N ≤ (M : ℝ) * e := by exact_mod_cast h2N
    have hle : Real.exp 1 * ((C * N : ℕ) : ℝ) / (e : ℝ) ≤ 4 * C * M := by
      rw [div_le_iff₀ heR, Nat.cast_mul]
      have hCN : (0 : ℝ) ≤ C * N := by positivity
      calc Real.exp 1 * ((C : ℝ) * N)
          ≤ 4 * ((C : ℝ) * N) := mul_le_mul_of_nonneg_right hexp hCN
        _ = 2 * (C : ℝ) * (2 * N) := by ring
        _ ≤ 2 * (C : ℝ) * ((M : ℝ) * e) := mul_le_mul_of_nonneg_left h2NR (by positivity)
        _ ≤ 4 * (C : ℝ) * (M : ℝ) * e := by nlinarith
    exact hle.trans hclog
  have hKe : B * (K * e) ≤ N := by
    have h1 : Γ * (B * (K * e)) = B * Γ * K * e := by ring
    have h2 : B * Γ * K * e ≤ Γ * N := (Nat.mul_le_mul_right e hbudget).trans hMe
    exact Nat.le_of_mul_le_mul_left (h1.symm ▸ h2) (by omega)
  have hKeR : ((K * e : ℕ) : ℝ) ≤ (N : ℝ) / (B : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hB)]
    have : ((K * e * B : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by linarith)
    simpa [Nat.cast_mul] using this
  calc ∑ j ∈ range (e + 1), ((C * N).choose j : ℝ)
      ≤ (Real.exp 1 * ((C * N : ℕ) : ℝ) / (e : ℝ)) ^ e := sum_choose_le_exp_one_mul_div_pow heq
    _ ≤ ((2 : ℝ) ^ K) ^ e := pow_le_pow_left₀ (by positivity) hbase e
    _ = (2 : ℝ) ^ (K * e) := (pow_mul (2 : ℝ) K e).symm
    _ = (2 : ℝ) ^ ((K * e : ℕ) : ℝ) := (Real.rpow_natCast (2 : ℝ) (K * e)).symm
    _ ≤ (2 : ℝ) ^ ((N : ℝ) / B) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hKeR

/-- Natural-number geometric upper bound on `∑_{j ≤ ⌊Γ * N / M⌋} C(C * N, j)` under an integer
logarithmic budget `B * Γ * ⌈log₂ (4 * C * M)⌉ ≤ M`. -/
theorem sum_choose_le_two_pow_div_add_one {C Γ M B : ℕ} (hC : 4 ≤ C) (hΓ : 4 ≤ Γ)
    (hM : Γ ≤ M) (hB : 1 ≤ B) (hbudget : B * Γ * Nat.clog 2 (4 * C * M) ≤ M)
    (N : ℕ) :
    ∑ j ∈ Finset.range (Γ * N / M + 1), (C * N).choose j ≤ 2 ^ (N / B + 1) := by
  have hreal := sum_choose_le_two_rpow_div hC hΓ hM hB hbudget N
  have hdiv : (N : ℝ) / (B : ℝ) ≤ ((N / B + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hB)]
    have hlt : N < (N / B + 1) * B := by
      simpa [Nat.mul_comm] using Nat.lt_mul_div_succ N hB
    exact_mod_cast hlt.le
  have hpow : (2 : ℝ) ^ ((N : ℝ) / B) ≤ ((2 ^ (N / B + 1) : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ ((N : ℝ) / B)
        ≤ (2 : ℝ) ^ ((N / B + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
      _ = ((2 ^ (N / B + 1) : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          norm_cast
  have hcast : ((∑ j ∈ range (Γ * N / M + 1), (C * N).choose j : ℕ) : ℝ) ≤
      ((2 ^ (N / B + 1) : ℕ) : ℝ) := by
    simpa [Nat.cast_sum] using hreal.trans hpow
  exact_mod_cast hcast

/-- Base-2 logarithmic consequence of `2 ^ m ≤ (∑_{j ≤ e} C(q, j)) ^ 2`. -/
theorem le_mul_logb_of_two_pow_le_sum_choose_sq {m q e : ℕ} (heq : e ≤ q)
    (h : 2 ^ m ≤ (∑ j ∈ Finset.range (e + 1), q.choose j) ^ 2) :
    (m : ℝ) / 2 ≤ e * Real.logb 2 (Real.exp 1 * q / e) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [zero_add, range_one, sum_singleton, Nat.choose_zero_right, one_pow] at h
    have hm : m = 0 := by
      by_contra hne
      have : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp [hm]
  have hS : (∑ j ∈ range (e + 1), (q.choose j : ℝ)) ≤ (Real.exp 1 * q / e) ^ e :=
    sum_choose_le_exp_one_mul_div_pow heq
  have hpow : (2 : ℝ) ^ m ≤ (Real.exp 1 * q / e) ^ (2 * e) := by
    have hR : (2 : ℝ) ^ m ≤ (∑ j ∈ range (e + 1), (q.choose j : ℝ)) ^ 2 := by
      exact_mod_cast h
    calc (2 : ℝ) ^ m ≤ (∑ j ∈ range (e + 1), (q.choose j : ℝ)) ^ 2 := hR
      _ ≤ ((Real.exp 1 * q / e) ^ e) ^ 2 :=
          pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _) hS 2
      _ = (Real.exp 1 * q / e) ^ (2 * e) := by rw [← pow_mul, mul_comm e 2]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at hlog
  push_cast at hlog
  linarith

/-- Exponential inversion of `2 ^ m ≤ (∑_{j ≤ e} C(q, j)) ^ 2`, giving a lower bound on `q`. -/
theorem mul_rpow_le_of_two_pow_le_sum_choose_sq {m q e : ℕ} (heq : e ≤ q)
    (h : 2 ^ m ≤ (∑ j ∈ Finset.range (e + 1), q.choose j) ^ 2) :
    e / Real.exp 1 * (2 : ℝ) ^ ((m : ℝ) / (2 * e)) ≤ q := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (lt_of_lt_of_le he heq)
  have hlog := le_mul_logb_of_two_pow_le_sum_choose_sq heq h
  have hdiv : (m : ℝ) / (2 * e) ≤ Real.logb 2 (Real.exp 1 * q / e) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hrpow : (2 : ℝ) ^ ((m : ℝ) / (2 * e)) ≤ Real.exp 1 * q / e := by
    calc (2 : ℝ) ^ ((m : ℝ) / (2 * e))
        ≤ (2 : ℝ) ^ Real.logb 2 (Real.exp 1 * q / e) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
      _ = Real.exp 1 * q / e :=
          Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  calc (e : ℝ) / Real.exp 1 * (2 : ℝ) ^ ((m : ℝ) / (2 * e))
      ≤ (e : ℝ) / Real.exp 1 * (Real.exp 1 * q / e) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = q := by field_simp

/-- Lower bound `(N / k) ^ k ≤ C(N, k)` for `k ≤ N`. -/
theorem div_pow_le_choose {N k : ℕ} (hk : k ≤ N) :
    ((N : ℝ) / (k : ℝ)) ^ k ≤ (N.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  have hnat : N ^ k ≤ N.choose k * k ^ k := by
    simpa [Nat.choose_self] using Nat.choose_mul_pow_le hk k
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  rw [div_pow, div_le_iff₀ (pow_pos hkR k)]
  exact_mod_cast hnat

/-- Base-2 logarithmic lower bound `k * log₂ (N / k) ≤ log₂ C(N, k)` for `1 ≤ k ≤ N`. -/
theorem mul_logb_div_le_logb_choose {N k : ℕ} (hk₀ : 1 ≤ k) (hk : k ≤ N) :
    (k : ℝ) * Real.logb 2 ((N : ℝ) / (k : ℝ)) ≤ Real.logb 2 (N.choose k) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk₀
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le hk₀ hk)
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (pow_pos (div_pos hNR hkR) k) (div_pow_le_choose hk)
  rwa [Real.logb_pow] at h

/-- Base-2 logarithmic upper bound `log₂ C(N, k) ≤ k * log₂ (e * N / k)` for `k ≤ N`. -/
theorem logb_choose_le_mul_logb_exp_mul_div {N k : ℕ} (hk : k ≤ N) :
    Real.logb 2 (N.choose k) ≤ (k : ℝ) * Real.logb 2 (Real.exp 1 * (N : ℝ) / (k : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  have hpos : (0 : ℝ) < (N.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos (choose_le_exp_mul_div_pow N k)
  rwa [Real.logb_pow] at h

/-- Base-2 logarithmic upper bound `log₂ C(n + m, m) ≤ 3 * m + m * log₂ (n / m)` for `1 ≤ m ≤ n`. -/
theorem logb_add_choose_le {n m : ℕ} (hm₀ : 1 ≤ m) (hmn : m ≤ n) :
    Real.logb 2 ((n + m).choose m) ≤ 3 * (m : ℝ) + (m : ℝ) * Real.logb 2 ((n : ℝ) / (m : ℝ)) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm₀
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hm₀ hmn)
  have hle : Real.exp 1 * ((n + m : ℕ) : ℝ) / (m : ℝ) ≤
      (2 : ℝ) ^ (3 : ℕ) * ((n : ℝ) / (m : ℝ)) := by
    have hexp : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have hnm : ((n + m : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : n + m ≤ 2 * n := by omega
      exact_mod_cast this
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hmR]
    calc Real.exp 1 * ((n + m : ℕ) : ℝ)
        ≤ 4 * (2 * (n : ℝ)) := mul_le_mul hexp hnm (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (3 : ℕ) * (n : ℝ) := by ring
  have hlog : Real.logb 2 (Real.exp 1 * ((n + m : ℕ) : ℝ) / (m : ℝ)) ≤
      3 + Real.logb 2 ((n : ℝ) / (m : ℝ)) := by
    calc Real.logb 2 (Real.exp 1 * ((n + m : ℕ) : ℝ) / (m : ℝ))
        ≤ Real.logb 2 ((2 : ℝ) ^ (3 : ℕ) * ((n : ℝ) / (m : ℝ))) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
      _ = Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) + Real.logb 2 ((n : ℝ) / (m : ℝ)) :=
          Real.logb_mul (by positivity) (by positivity)
      _ = 3 + Real.logb 2 ((n : ℝ) / (m : ℝ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          norm_num
  calc Real.logb 2 ((n + m).choose m)
      ≤ (m : ℝ) * Real.logb 2 (Real.exp 1 * ((n + m : ℕ) : ℝ) / (m : ℝ)) :=
        logb_choose_le_mul_logb_exp_mul_div (Nat.le_add_left m n)
    _ ≤ (m : ℝ) * (3 + Real.logb 2 ((n : ℝ) / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 3 * (m : ℝ) + (m : ℝ) * Real.logb 2 ((n : ℝ) / (m : ℝ)) := by ring

/-- Natural-logarithm bound `log C(m + n, n) ≤ 2 * √(m * n)` for all `m n : ℕ`. -/
theorem log_add_choose_le_two_mul_sqrt (m n : ℕ) :
    Real.log ((m + n).choose n) ≤ 2 * √(m * n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set x : ℝ := √n / √m
  have hx : 0 < x := div_pos (Real.sqrt_pos.mpr hnR) (Real.sqrt_pos.mpr hmR)
  have hterm : ((m + n).choose n : ℝ) * x ^ n ≤ (x + 1) ^ (m + n) := by
    rw [add_pow]
    have hmem : n ∈ range (m + n + 1) := mem_range.mpr (by omega)
    simpa [mul_comm, one_pow] using
      single_le_sum (f := fun j => x ^ j * (1 : ℝ) ^ (m + n - j) * ((m + n).choose j : ℝ))
        (fun _ _ => by positivity) hmem
  have hbound : ((m + n).choose n : ℝ) ≤ (x + 1) ^ m * (x⁻¹ + 1) ^ n := by
    rw [← le_div_iff₀ (pow_pos hx n)] at hterm
    have hdiv : (x + 1) / x = x⁻¹ + 1 := by
      field_simp
      ring
    calc ((m + n).choose n : ℝ)
        ≤ (x + 1) ^ (m + n) / x ^ n := hterm
      _ = (x + 1) ^ m * ((x + 1) / x) ^ n := by rw [pow_add, mul_div_assoc, ← div_pow]
      _ = (x + 1) ^ m * (x⁻¹ + 1) ^ n := by rw [hdiv]
  have hexp : ((m + n).choose n : ℝ) ≤ Real.exp (2 * √(m * n)) := by
    have hsum : (m : ℝ) * x + (n : ℝ) * x⁻¹ = 2 * √(m * n) := by
      have hmul : ∀ a b : ℝ, 0 < a → a * (√b / √a) = √a * √b := fun a b ha => by
        calc a * (√b / √a) = (√a * √a) * (√b / √a) := by rw [Real.mul_self_sqrt ha.le]
          _ = √a * √b := by field_simp
      rw [Real.sqrt_mul hmR.le]
      simp only [x, inv_div]
      linarith [hmul m n hmR, hmul n m hnR]
    calc ((m + n).choose n : ℝ)
        ≤ (x + 1) ^ m * (x⁻¹ + 1) ^ n := hbound
      _ ≤ (Real.exp x) ^ m * (Real.exp x⁻¹) ^ n :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) m)
            (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x⁻¹) n)
            (by positivity) (by positivity)
      _ = Real.exp ((m : ℝ) * x + (n : ℝ) * x⁻¹) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      _ = Real.exp (2 * √(m * n)) := by rw [hsum]
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left n m)))).mpr hexp

/-- Shrinking the ground set by `d` decreases `log₂ C(U, k)` by at most `k` when `k ≤ U - d` and
`2 * d + k ≤ U + 1`. -/
theorem logb_choose_sub_logb_choose_sub_le {U d k : ℕ} (hk : k ≤ U - d) (h : 2 * d + k ≤ U + 1) :
    Real.logb 2 (U.choose k) - Real.logb 2 ((U - d).choose k) ≤ (k : ℝ) := by
  have hnat : U.choose k ≤ 2 ^ k * (U - d).choose k := Nat.choose_le_two_pow_mul_choose_sub hk h
  have hreal : (U.choose k : ℝ) ≤ (2 : ℝ) ^ k * ((U - d).choose k : ℝ) := by exact_mod_cast hnat
  have hposU : (0 : ℝ) < (U.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hposD : (0 : ℝ) < ((U - d).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hposU hreal
  rw [Real.logb_mul (by positivity) hposD.ne', Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  linarith

/-- Simultaneously shrinking `U` by `3 * m` and `n` by `m` decreases `log₂ C(U, n)` by at most
`m * log₂ (U / n) + 5 * m` when `3 * n ≤ U` and `1 ≤ m ≤ n`. -/
theorem logb_choose_sub_logb_sub_three_mul_choose_sub_le {U n m : ℕ}
    (hU : 3 * n ≤ U) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    Real.logb 2 (U.choose n) - Real.logb 2 ((U - 3 * m).choose (n - m)) ≤
      (m : ℝ) * Real.logb 2 ((U : ℝ) / (n : ℝ)) + 5 * (m : ℝ) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hm1 hmn)
  have hUR : (0 : ℝ) < U := Nat.cast_pos.mpr (by omega)
  have hposUn : (0 : ℝ) < (U.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hposnm : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hposUm : (0 : ℝ) < (U.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hposM : (0 : ℝ) < ((U - m).choose (n - m) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hposS : (0 : ℝ) < ((U - 3 * m).choose (n - m) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hident : Real.logb 2 (U.choose n) + Real.logb 2 (n.choose m) =
      Real.logb 2 (U.choose m) + Real.logb 2 ((U - m).choose (n - m)) := by
    have hmul : (U.choose n : ℝ) * (n.choose m : ℝ) =
        (U.choose m : ℝ) * ((U - m).choose (n - m) : ℝ) := by
      exact_mod_cast Nat.choose_mul (n := U) (k := n) (s := m) hmn
    have := congrArg (Real.logb 2) hmul
    rwa [Real.logb_mul hposUn.ne' hposnm.ne', Real.logb_mul hposUm.ne' hposM.ne'] at this
  have hshrink : Real.logb 2 ((U - m).choose (n - m)) -
      Real.logb 2 ((U - 3 * m).choose (n - m)) ≤ 2 * (m : ℝ) := by
    have hnat := Nat.choose_le_two_pow_mul_choose_sub_of_two_mul_le
      (N := U - m) (d := 2 * m) (k := n - m) (by omega) (by omega)
    rw [show U - m - 2 * m = U - 3 * m by omega] at hnat
    have hreal : ((U - m).choose (n - m) : ℝ) ≤
        (2 : ℝ) ^ (2 * m) * ((U - 3 * m).choose (n - m) : ℝ) := by exact_mod_cast hnat
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hposM hreal
    rw [Real.logb_mul (by positivity) hposS.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    push_cast at hlog
    linarith
  have hlow := mul_logb_div_le_logb_choose hm1 hmn
  have hup := logb_choose_le_mul_logb_exp_mul_div (by omega : m ≤ U)
  have hdiff : Real.logb 2 (Real.exp 1 * (U : ℝ) / (m : ℝ)) - Real.logb 2 ((n : ℝ) / (m : ℝ)) ≤
      Real.logb 2 ((U : ℝ) / (n : ℝ)) + 3 := by
    have hratio : (Real.exp 1 * (U : ℝ) / (m : ℝ)) / ((n : ℝ) / (m : ℝ)) =
        Real.exp 1 * ((U : ℝ) / (n : ℝ)) := by field_simp
    have hexp : Real.logb 2 (Real.exp 1) ≤ 3 := by
      have hle : Real.exp 1 ≤ (2 : ℝ) ^ (3 : ℕ) := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (Real.exp_pos 1) hle
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
      norm_num at h
      exact h
    rw [← Real.logb_div (by positivity) (by positivity), hratio,
      Real.logb_mul (Real.exp_pos 1).ne' (by positivity)]
    linarith
  have hmul_diff : (m : ℝ) * (Real.logb 2 (Real.exp 1 * (U : ℝ) / (m : ℝ)) -
      Real.logb 2 ((n : ℝ) / (m : ℝ))) ≤ (m : ℝ) * (Real.logb 2 ((U : ℝ) / (n : ℝ)) + 3) :=
    mul_le_mul_of_nonneg_left hdiff hmR.le
  linarith

/-- Eventual exponential dominance: for any `C : ℝ`, `d : ℕ`, and `1 < r`, there exists `α ≥ 1`
with `C * α ^ d ≤ r ^ α`. -/
theorem exists_one_le_and_mul_pow_le_pow (C : ℝ) (d : ℕ) {r : ℝ} (hr : 1 < r) :
    ∃ α : ℕ, 1 ≤ α ∧ C * (α : ℝ) ^ d ≤ r ^ α := by
  rcases le_or_gt C 0 with hC | hC
  · refine ⟨1, le_rfl, ?_⟩
    simp only [Nat.cast_one, one_pow, mul_one, pow_one]
    linarith
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ d / r ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d hr
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ d / r ^ n ≤ 1 / C :=
    htend.eventually (ge_mem_nhds (one_div_pos.mpr hC))
  obtain ⟨α, hα1, hle⟩ := ((Filter.eventually_ge_atTop 1).and hev).exists
  refine ⟨α, hα1, ?_⟩
  have hrpos : 0 < r ^ α := pow_pos (by linarith) α
  have h1 : (α : ℝ) ^ d ≤ (1 / C) * r ^ α := (div_le_iff₀ hrpos).mp hle
  have h2 := mul_le_mul_of_nonneg_left h1 hC.le
  calc C * (α : ℝ) ^ d ≤ C * (1 / C * r ^ α) := h2
    _ = r ^ α := by field_simp

end Cslib.Choose.RealBounds
