/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.IteratedDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact level-`k` and size-width Fourier `L₁` bounds for width-`w` DNFs

This module derives the sharp width-`w` DNF upper bounds from the one-step term-deletion recurrence
of `CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.IteratedDeriv`:

* **Theorem 2(1)**: `Φ(1 - φ; z) ≤ 1` for every width-`w` DNF `φ` (`w ≥ 1`) and
  `0 ≤ z ≤ 2 ^ (1 / w) - 1`, whence `∑_{k=1}^n Λ_k(1 - φ) (2 ^ (1 / w) - 1) ^ k ≤ Pr[φ = 1]`.
* **Theorem 2(2)**: defining the integer sequence `b_k(w)` (`Cslib.BitString.dnfGrowthCoeff`) by
  `b_0(w) = 1` and `b_m(w) = ∑_{a=1}^{min(w, m)} C(w, a) b_{m-a}(w)`, every width-`w` DNF (`w ≥ 1`)
  and every `k ≥ 1` satisfies
  `L_{1,k}(1 - φ) ≤ Λ_k(1 - φ) ≤ b_k(w) · Pr[φ = 1] ≤ (2 ^ (1 / w) - 1) ^ (-k) · Pr[φ = 1] ≤
  (w / ln 2) ^ k · Pr[φ = 1]` (with strict `<` whenever `Pr[φ = 1] > 0`).
* **Theorem 2(4)**: `p`-biased extensions for monotone and general width-`w` DNFs, including
  `L_{1,k}^{(p)}(1 - φ) ≤ b_k(w) · ((1 - p) / p) ^ (k / 2) · Pr_{μ_p}[φ = 1]` for monotone
  width-`w` DNFs and `k ≥ 1`.
* **Theorem 4(1) (upper bound)**: `‖(1 - φ)^‖₁ ≤ Φ(1 - φ; 1) ≤ (2 (1 - 2 ^ (-w))) ^ s` for
  size-`s`, width-`w` DNFs (`w ≥ 1`). On the spectral norm `‖·‖₁` alone this also follows from
  submultiplicativity (`Cslib.BitString.sum_abs_fourierCoeff_mul_le`); here it follows from the
  stronger iterated-derivative bound `Φ(1 - φ; 1) ≤ (2 (1 - 2 ^ (-w))) ^ s`.

## Main definitions

* `Cslib.BitString.dnfGrowthCoeff`: the integer sequence `b_k(w)`.

## Main results

* `Cslib.BitString.dnfGrowthCoeff_one_width`, `Cslib.BitString.dnfGrowthCoeff_at_one`,
  `Cslib.BitString.two_mul_dnfGrowthCoeff_at_two`, `Cslib.BitString.dnfGrowthCoeff_two_add_two`:
  exact values and Pell recurrence for `b_k(w)`.
* `Cslib.BitString.dnfGrowthCoeff_le_inv_rpow`, `Cslib.BitString.dnfGrowthCoeff_lt_inv_rpow`,
  `Cslib.BitString.inv_two_rpow_sub_one_lt_div_log_two`: comparisons against
  `(2 ^ (1 / w) - 1) ^ (-k)` and `(w / ln 2) ^ k`.
* `Cslib.BitString.derivGenFun_dnf_le_one_of_width_le`,
  `Cslib.BitString.sum_orderTotalInfluence_dnf_mul_rpow_le`: Theorem 2(1).
* `Cslib.BitString.orderTotalInfluence_dnf_le_dnfGrowthCoeff`,
  `Cslib.BitString.fourierLevelL1_dnf_le_dnfGrowthCoeff`,
  `Cslib.BitString.fourierLevelL1_dnf_le_inv_rpow`,
  `Cslib.BitString.fourierLevelL1_dnf_le_div_log_two`,
  `Cslib.BitString.fourierLevelL1_dnf_lt_div_log_two`,
  `Cslib.BitString.fourierLevelL1_signVal_dnf_le_two_mul_dnfGrowthCoeff`: Theorem 2(2).
* `Cslib.BitString.biasedDerivGenFun_dnf_le_one_of_monotone_width_le`,
  `Cslib.BitString.biasedDerivGenFun_dnf_le_one_of_width_le`,
  `Cslib.BitString.biasedOrderTotalInfluence_dnf_le_dnfGrowthCoeff_of_monotone`,
  `Cslib.BitString.biasedFourierLevelL1_dnf_le_dnfGrowthCoeff_of_monotone`: Theorem 2(4).
* `Cslib.BitString.derivGenFun_one_dnf_le_of_width_le`,
  `Cslib.BitString.sum_abs_fourierCoeff_dnf_le_of_width_le`: Theorem 4(1) upper bound.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
-/

public section

namespace Cslib.BitString

open Finset Function Logic.PL
open scoped BigOperators

/-! ### Sharp polynomial-potential sequence `b_k(w)` -/

/-- The integer sequence `b_k(w)` defined by `b_0(w) = 1` and
`b_m(w) = ∑_{a=1}^{min(w, m)} C(w, a) b_{m - a}(w)` for `m ≥ 1`.
It is the exact coefficient `[z^k] (2 - (1 + z)^w)⁻¹`. -/
@[expose] def dnfGrowthCoeff (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 =>
    (Icc 1 (min w (m + 1))).attach.sum fun a =>
      have : m + 1 - a.val < m + 1 := by
        have ha : 1 ≤ a.val := (mem_Icc.1 a.property).1
        omega
      Nat.choose w a.val * dnfGrowthCoeff w (m + 1 - a.val)
termination_by m => m

@[simp] theorem dnfGrowthCoeff_zero (w : ℕ) : dnfGrowthCoeff w 0 = 1 := by
  rw [dnfGrowthCoeff]

/-- Recurrence equation for `dnfGrowthCoeff w m` for `1 ≤ m`. -/
theorem dnfGrowthCoeff_eq_sum (w : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    dnfGrowthCoeff w m = ∑ a ∈ Icc 1 (min w m), Nat.choose w a * dnfGrowthCoeff w (m - a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [dnfGrowthCoeff]
  exact Finset.sum_attach (Icc 1 (min w (k + 1)))
    (fun a => Nat.choose w a * dnfGrowthCoeff w (k + 1 - a))

/-- At width `w = 1`, `b_k(1) = 1` for all `k`. -/
theorem dnfGrowthCoeff_one_width (k : ℕ) : dnfGrowthCoeff 1 k = 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [dnfGrowthCoeff_eq_sum 1 (Nat.succ_pos m)]
    have hmin : min 1 (m + 1) = 1 := min_eq_left (Nat.succ_le_succ (Nat.zero_le m))
    rw [hmin, Icc_self, sum_singleton, Nat.choose_self, one_mul, Nat.succ_sub_one]
    exact ih

/-- At level `k = 1`, `b_1(w) = w`. -/
theorem dnfGrowthCoeff_at_one (w : ℕ) : dnfGrowthCoeff w 1 = w := by
  rw [dnfGrowthCoeff_eq_sum w le_rfl]
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · rw [min_eq_right hw, Icc_self, sum_singleton, Nat.choose_one_right, Nat.sub_self,
      dnfGrowthCoeff_zero, mul_one]

/-- At level `k = 2`, `2 * b_2(w) = 3 * w ^ 2 - w`. -/
theorem two_mul_dnfGrowthCoeff_at_two (w : ℕ) : 2 * dnfGrowthCoeff w 2 = 3 * w ^ 2 - w := by
  rcases w with _ | _ | w
  · simp [dnfGrowthCoeff]
  · simp [dnfGrowthCoeff_one_width]
  · rw [dnfGrowthCoeff_eq_sum (w + 2) (by omega)]
    have hmin : min (w + 2) 2 = 2 := min_eq_right (by omega)
    rw [hmin, show Icc 1 2 = ({1, 2} : Finset ℕ) by decide, sum_pair (by decide)]
    simp only [Nat.choose_one_right, show 2 - 1 = 1 by rfl, dnfGrowthCoeff_at_one,
      Nat.sub_self, dnfGrowthCoeff_zero, mul_one, Nat.choose_two_right]
    have hdvd : 2 ∣ (w + 2) * (w + 2 - 1) := (Nat.even_mul_pred_self (w + 2)).two_dvd
    have h2 : 2 * ((w + 2) * (w + 2 - 1) / 2) = (w + 2) * (w + 2 - 1) := Nat.mul_div_cancel' hdvd
    zify [show 1 ≤ w + 2 by omega, show w + 2 ≤ 3 * (w + 2) ^ 2 by nlinarith] at h2 ⊢
    linarith

/-- At width `w = 2`, `b_k(2)` satisfies the Pell recurrence
`b_{k+2}(2) = 2 b_{k+1}(2) + b_k(2)`. -/
theorem dnfGrowthCoeff_two_add_two (k : ℕ) :
    dnfGrowthCoeff 2 (k + 2) = 2 * dnfGrowthCoeff 2 (k + 1) + dnfGrowthCoeff 2 k := by
  rw [dnfGrowthCoeff_eq_sum 2 (by omega)]
  have hmin : min 2 (k + 2) = 2 := min_eq_left (by omega)
  rw [hmin, show Icc 1 2 = ({1, 2} : Finset ℕ) by decide, sum_pair (by decide)]
  simp only [Nat.choose_one_right, Nat.choose_self, one_mul, Nat.add_sub_cancel]
  rfl

/-- `0 < 2 ^ (1 / w) - 1` for `1 ≤ w`. -/
theorem two_rpow_inv_sub_one_pos {w : ℕ} (hw : 1 ≤ w) :
    (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / w) - 1 := by
  have hw' : (0 : ℝ) < w := Nat.cast_pos.2 hw
  have h : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / w) :=
    Real.one_lt_rpow one_lt_two (div_pos one_pos hw')
  linarith

/-- `(1 + (2 ^ (1 / w) - 1)) ^ w = 2` for `1 ≤ w`. -/
theorem one_add_two_rpow_inv_sub_one_pow {w : ℕ} (hw : 1 ≤ w) :
    (1 + ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)) ^ w = 2 := by
  have hw' : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    one_div_mul_cancel hw', Real.rpow_one]

/-- Shared tail bound `∑_{a=1}^{min(w, m)} C(w, a) z_w ^ (-(m - a)) ≤ z_w ^ (-m)`. -/
private theorem sum_choose_mul_inv_rpow_le {w : ℕ} (hw : 1 ≤ w) (m : ℕ) :
    ∑ a ∈ Icc 1 (min w m),
        (Nat.choose w a : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)⁻¹ ^ (m - a) ≤
      ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)⁻¹ ^ m := by
  set z : ℝ := (2 : ℝ) ^ ((1 : ℝ) / w) - 1
  have hz : 0 < z := two_rpow_inv_sub_one_pos hw
  have hpow : (1 + z) ^ w = 2 := one_add_two_rpow_inv_sub_one_pow hw
  calc ∑ a ∈ Icc 1 (min w m), (Nat.choose w a : ℝ) * z⁻¹ ^ (m - a)
      = z⁻¹ ^ m * ∑ a ∈ Icc 1 (min w m), (Nat.choose w a : ℝ) * z ^ a := by
        rw [mul_sum]
        refine sum_congr rfl fun a ha => ?_
        have ham : a ≤ m := (mem_Icc.1 ha).2.trans (min_le_right _ _)
        rw [inv_pow, inv_pow]
        have hpow_m : z ^ m = z ^ a * z ^ (m - a) := by
          rw [← pow_add, Nat.add_sub_cancel' ham]
        rw [hpow_m]
        have hza : z ^ a ≠ 0 := pow_ne_zero a hz.ne'
        have hzma : z ^ (m - a) ≠ 0 := pow_ne_zero (m - a) hz.ne'
        field_simp
    _ ≤ z⁻¹ ^ m * ∑ a ∈ Icc 1 w, (Nat.choose w a : ℝ) * z ^ a := by
        refine mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (min_le_left w m))
            fun _ _ _ => by positivity) (by positivity)
    _ = z⁻¹ ^ m := by
        have hbin : ∑ a ∈ Icc 1 w, (Nat.choose w a : ℝ) * z ^ a = (1 + z) ^ w - 1 := by
          have hfull : (1 + z) ^ w = ∑ a ∈ range (w + 1), (Nat.choose w a : ℝ) * z ^ a := by
            rw [add_comm, add_pow]
            refine sum_congr rfl fun a _ => by rw [one_pow, mul_one, mul_comm]
          rw [hfull, sum_range_eq_add_Ico _ (Nat.succ_pos w), Nat.choose_zero_right,
            pow_zero, Nat.cast_one, mul_one, add_sub_cancel_left]
          congr 1
        rw [hbin, hpow]
        ring

/-- `b_k(w) ≤ (2 ^ (1 / w) - 1) ^ (-k)` for all `w ≥ 1` and `k ≥ 0`. -/
theorem dnfGrowthCoeff_le_inv_rpow {w : ℕ} (hw : 1 ≤ w) (k : ℕ) :
    (dnfGrowthCoeff w k : ℝ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)⁻¹ ^ k := by
  induction k using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [dnfGrowthCoeff_eq_sum w hm, Nat.cast_sum]
      calc ∑ a ∈ Icc 1 (min w m), ((Nat.choose w a * dnfGrowthCoeff w (m - a) : ℕ) : ℝ)
          ≤ ∑ a ∈ Icc 1 (min w m),
              (Nat.choose w a : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)⁻¹ ^ (m - a) := by
            refine sum_le_sum fun a ha => ?_
            rw [Nat.cast_mul]
            exact mul_le_mul_of_nonneg_left
              (ih (m - a) (by have := (mem_Icc.1 ha).1; omega)) (Nat.cast_nonneg _)
        _ ≤ ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)⁻¹ ^ m := sum_choose_mul_inv_rpow_le hw m

/-- For `w ≥ 2`, `(1 + 1 / w) ^ w > 2`, hence `w < (2 ^ (1 / w) - 1)⁻¹`. -/
private theorem lt_inv_two_rpow_sub_one {w : ℕ} (hw : 2 ≤ w) :
    (w : ℝ) < ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)⁻¹ := by
  have hw0 : (0 : ℝ) < w := Nat.cast_pos.2 (by omega)
  have hz : 0 < (2 : ℝ) ^ ((1 : ℝ) / w) - 1 := two_rpow_inv_sub_one_pos (by omega)
  rw [lt_inv_comm₀ hw0 hz]
  have hstrict : (2 : ℝ) < (1 + (w : ℝ)⁻¹) ^ w := by
    rw [add_comm, add_pow]
    have hsub : ({0, 1, 2} : Finset ℕ) ⊆ range (w + 1) := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      simp only [mem_range]; omega
    have h012 : (∑ a ∈ ({0, 1, 2} : Finset ℕ), ((w : ℝ)⁻¹) ^ a * 1 ^ (w - a) * Nat.choose w a) ≤
        ∑ a ∈ range (w + 1), ((w : ℝ)⁻¹) ^ a * 1 ^ (w - a) * Nat.choose w a :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have heval :
        ∑ a ∈ ({0, 1, 2} : Finset ℕ), ((w : ℝ)⁻¹) ^ a * 1 ^ (w - a) * Nat.choose w a =
          2 + ((w : ℝ) - 1) / (2 * w) := by
      rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        pow_one, Nat.choose_one_right, Nat.choose_two_right]
      have hcast : ((w * (w - 1) / 2 : ℕ) : ℝ) = (w : ℝ) * ((w : ℝ) - 1) / 2 := by
        have hdvd : 2 ∣ w * (w - 1) := (Nat.even_mul_pred_self w).two_dvd
        have hmul : 2 * (w * (w - 1) / 2) = w * (w - 1) := Nat.mul_div_cancel' hdvd
        have h1 : 1 ≤ w := by omega
        have hZ : (2 : ℤ) * (w * (w - 1) / 2 : ℕ) = (w : ℤ) * ((w : ℤ) - 1) := by
          zify [h1] at hmul ⊢; exact hmul
        have hR : (2 : ℝ) * ((w * (w - 1) / 2 : ℕ) : ℝ) = (w : ℝ) * ((w : ℝ) - 1) := by
          exact_mod_cast hZ
        linarith
      rw [hcast]
      field_simp [hw0.ne']
      ring
    have hpos : (0 : ℝ) < ((w : ℝ) - 1) / (2 * w) := by
      have hw1 : (1 : ℝ) < w := by exact_mod_cast (by omega : 1 < w)
      exact div_pos (by linarith) (by positivity)
    linarith
  have hpow : (1 + ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)) ^ w < (1 + (w : ℝ)⁻¹) ^ w := by
    rwa [one_add_two_rpow_inv_sub_one_pow (by omega)]
  have hlt : 1 + ((2 : ℝ) ^ ((1 : ℝ) / w) - 1) < 1 + (w : ℝ)⁻¹ := by
    by_contra hge
    push Not at hge
    exact hpow.not_ge (pow_le_pow_left₀ (by positivity) hge w)
  linarith

/-- Strict inequality `b_k(w) < (2 ^ (1 / w) - 1) ^ (-k)` for all `w ≥ 2` and `k ≥ 1`. -/
theorem dnfGrowthCoeff_lt_inv_rpow {w k : ℕ} (hw : 2 ≤ w) (hk : 1 ≤ k) :
    (dnfGrowthCoeff w k : ℝ) < ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)⁻¹ ^ k := by
  induction k using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_lt_of_le hk with rfl | hm2
    · rw [dnfGrowthCoeff_at_one, pow_one]
      exact lt_inv_two_rpow_sub_one hw
    · rw [dnfGrowthCoeff_eq_sum w hk, Nat.cast_sum]
      have h1mem : 1 ∈ Icc 1 (min w m) := mem_Icc.2 ⟨le_rfl, le_min (by omega) hk⟩
      have hstrict_sum :
          ∑ a ∈ Icc 1 (min w m), ((Nat.choose w a * dnfGrowthCoeff w (m - a) : ℕ) : ℝ) <
          ∑ a ∈ Icc 1 (min w m),
            (Nat.choose w a : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)⁻¹ ^ (m - a) := by
        refine sum_lt_sum (fun a _ => ?_) ⟨1, h1mem, ?_⟩
        · rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left
            (dnfGrowthCoeff_le_inv_rpow (by omega) (m - a)) (Nat.cast_nonneg _)
        · rw [Nat.cast_mul, Nat.choose_one_right]
          exact mul_lt_mul_of_pos_left
            (ih (m - 1) (by omega) (by omega)) (Nat.cast_pos.2 (by omega))
      exact hstrict_sum.trans_le (sum_choose_mul_inv_rpow_le (by omega) m)

/-- Elementary bound `(2 ^ (1 / w) - 1)⁻¹ < w / ln 2` for all `w ≥ 1`. -/
theorem inv_two_rpow_sub_one_lt_div_log_two {w : ℕ} (hw : 1 ≤ w) :
    ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)⁻¹ < (w : ℝ) / Real.log 2 := by
  have hw' : (0 : ℝ) < w := Nat.cast_pos.2 hw
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hz : 0 < (2 : ℝ) ^ ((1 : ℝ) / w) - 1 := two_rpow_inv_sub_one_pos hw
  have hx_pos : 0 < Real.log 2 / w := div_pos hlog hw'
  have hexp : Real.log 2 / w + 1 < Real.exp (Real.log 2 / w) :=
    Real.add_one_lt_exp hx_pos.ne'
  have hrpow : Real.exp (Real.log 2 / w) = (2 : ℝ) ^ ((1 : ℝ) / w) := by
    rw [Real.rpow_def_of_pos two_pos, mul_one_div]
  rw [hrpow] at hexp
  have h1 : Real.log 2 / w < (2 : ℝ) ^ ((1 : ℝ) / w) - 1 := by linarith
  rw [inv_lt_comm₀ hz (div_pos hw' hlog), inv_div]
  exact h1

/-! ### Shared polynomial-potential nonpositivity lemma -/

/-- For any nonnegative sequence `f : ℕ → ℝ` and any `t ≤ w`, the re-indexed potential increment
using `c j = b_{k-j}(w)` is nonpositive. -/
private theorem sum_dnfGrowthCoeff_step_nonpos {w k t : ℕ} (htw : t ≤ w)
    {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ j ∈ range (k + 1), (dnfGrowthCoeff w (k - j) : ℝ) *
      ((∑ a ∈ Icc 1 (min t j), (Nat.choose t a : ℝ) * f (j - a)) - f j) ≤ 0 := by
  let c : ℕ → ℝ := fun j => (dnfGrowthCoeff w (k - j) : ℝ)
  have hreindex :
      ∑ j ∈ range (k + 1), c j *
        ∑ a ∈ Icc 1 (min t j), (Nat.choose t a : ℝ) * f (j - a) =
      ∑ i ∈ range (k + 1),
        (∑ a ∈ Icc 1 (min t (k - i)), (Nat.choose t a : ℝ) * c (i + a)) * f i := by
    simp_rw [mul_sum]
    trans ∑ j ∈ range (k + 1), ∑ i ∈ range (k + 1),
        if 1 ≤ j - i ∧ j - i ≤ t ∧ i < j then
          c j * ((Nat.choose t (j - i) : ℝ) * f i)
        else 0
    · refine sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
      rw [← sum_filter]
      refine Finset.sum_bij (fun a _ => j - a) ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨ha1, ham⟩ := mem_Icc.1 ha
        have hat : a ≤ t := ham.trans (min_le_left _ _)
        have haj : a ≤ j := ham.trans (min_le_right _ _)
        exact mem_filter.2 ⟨mem_range.2 (by omega), by omega, by omega, by omega⟩
      · intro a₁ ha₁ a₂ ha₂ h
        have := (mem_Icc.1 ha₁).2.trans (min_le_right _ _)
        have := (mem_Icc.1 ha₂).2.trans (min_le_right _ _)
        omega
      · intro i hi
        obtain ⟨_, h1, h2, h3⟩ := mem_filter.1 hi
        exact ⟨j - i, mem_Icc.2 ⟨by omega, le_min (by omega) (by omega)⟩, by omega⟩
      · intro a ha
        have haj : a ≤ j := (mem_Icc.1 ha).2.trans (min_le_right _ _)
        rw [Nat.sub_sub_self haj]
    · rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
      rw [sum_mul, ← sum_filter]
      refine Finset.sum_bij (fun j _ => j - i) ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨hj', h1, h2, h3⟩ := mem_filter.1 hj
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj')
        exact mem_Icc.2 ⟨h1, le_min h2 (by omega)⟩
      · intro j₁ hj₁ j₂ hj₂ h
        have := (mem_filter.1 hj₁).2.2.2
        have := (mem_filter.1 hj₂).2.2.2
        omega
      · intro a ha
        obtain ⟨ha1, ham⟩ := mem_Icc.1 ha
        have hat : a ≤ t := ham.trans (min_le_left _ _)
        have haki : a ≤ k - i := ham.trans (min_le_right _ _)
        exact ⟨i + a, mem_filter.2 ⟨mem_range.2 (by omega),
          by omega, by omega, by omega⟩, by omega⟩
      · intro j hj
        have hij : i < j := (mem_filter.1 hj).2.2.2
        rw [Nat.add_sub_cancel' hij.le]
        ring
  calc ∑ j ∈ range (k + 1), c j *
        ((∑ a ∈ Icc 1 (min t j), (Nat.choose t a : ℝ) * f (j - a)) - f j)
      = (∑ j ∈ range (k + 1), c j *
          ∑ a ∈ Icc 1 (min t j), (Nat.choose t a : ℝ) * f (j - a)) -
        ∑ i ∈ range (k + 1), c i * f i := by
        simp_rw [mul_sub, sum_sub_distrib]
    _ = ∑ i ∈ range (k + 1),
          ((∑ a ∈ Icc 1 (min t (k - i)), (Nat.choose t a : ℝ) * c (i + a)) - c i) * f i := by
        rw [hreindex, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => by ring
    _ ≤ 0 := by
        refine sum_nonpos fun i hi => ?_
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (hf i)
        have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
        rcases eq_or_lt_of_le hik with rfl | hilt
        · simp [c]
        · have hki : 1 ≤ k - i := by omega
          have hle :
              ∑ a ∈ Icc 1 (min t (k - i)), (Nat.choose t a : ℝ) * c (i + a) ≤
              ∑ a ∈ Icc 1 (min w (k - i)), (Nat.choose w a : ℝ) * c (i + a) := by
            calc ∑ a ∈ Icc 1 (min t (k - i)), (Nat.choose t a : ℝ) * c (i + a)
                ≤ ∑ a ∈ Icc 1 (min t (k - i)), (Nat.choose w a : ℝ) * c (i + a) :=
                  sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
                    (Nat.cast_le.2 (Nat.choose_le_choose a htw)) (Nat.cast_nonneg _)
              _ ≤ ∑ a ∈ Icc 1 (min w (k - i)), (Nat.choose w a : ℝ) * c (i + a) :=
                  sum_le_sum_of_subset_of_nonneg
                    (Icc_subset_Icc_right (min_le_min_right _ htw))
                    fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have heq_rec :
              ∑ a ∈ Icc 1 (min w (k - i)), (Nat.choose w a : ℝ) * c (i + a) = c i := by
            simp only [c]
            rw [dnfGrowthCoeff_eq_sum w hki, Nat.cast_sum]
            refine sum_congr rfl fun a _ => by rw [Nat.cast_mul, Nat.sub_add_eq]
          linarith

/-! ### Theorem 2 (Width-`w` DNFs: uniform and `p`-biased) -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Helper: a consistent term of width `0` evaluates to `true` everywhere. -/
private theorem term_eval_eq_true_of_width_zero {t : Term ι} (hc : t.consistent = true)
    (ht0 : t.width = 0) (x : ι → Bool) : Term.eval x t = true := by
  rw [term_eval_eq_true_iff_agree hc]
  intro i hi
  have hempty : termVars t = ∅ := card_eq_zero.1 ht0
  rw [hempty] at hi
  exact absurd hi (notMem_empty i)

omit [Fintype ι] in
/-- Generic strong-length induction for bounding a functional `F` on DNFs satisfying a
tail-hereditary property `P` by `C * B ^ φ.length`. -/
private theorem dnf_induction_pow_bound {P : DNF ι → Prop}
    (hP_tail : ∀ t rest, P (t :: rest) → P rest)
    {F : ((ι → Bool) → ℝ) → ℝ} {C B : ℝ} (hC0 : 0 ≤ C) (hB1 : 1 ≤ B)
    (hF_one : F (fun _ => 1) ≤ C) (hF_zero : F (fun _ => 0) ≤ C)
    (hF_step : ∀ (t : Term ι) (rest : DNF ι), P (t :: rest) →
      t.consistent = true → 0 < t.width →
      (∀ ψ, ψ.length < (t :: rest).length → P ψ →
        F (fun x => 1 - bitVal ℝ (DNF.eval x ψ)) ≤ C * B ^ ψ.length) →
      F (fun x => 1 - bitVal ℝ (DNF.eval x (t :: rest))) ≤ C * B ^ (t :: rest).length)
    {φ : DNF ι} (hP : P φ) :
    F (fun x => 1 - bitVal ℝ (DNF.eval x φ)) ≤ C * B ^ φ.length := by
  induction hn : φ.length using Nat.strongRecOn generalizing φ with
  | ind s ih =>
    subst hn
    cases φ with
    | nil =>
      have hnil : (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x ([] : DNF ι))) = fun _ => 1 := by
        funext x; simp [DNF.eval_nil, bitVal_false]
      rw [hnil, List.length_nil, pow_zero, mul_one]
      exact hF_one
    | cons t rest =>
      by_cases hc : t.consistent = true
      · rcases Nat.eq_zero_or_pos t.width with ht0 | htpos
        · have hzero : (fun x => 1 - bitVal ℝ (DNF.eval x (t :: rest))) = fun _ => 0 := by
            funext x
            simp [DNF.eval_cons, term_eval_eq_true_of_width_zero hc ht0 x, bitVal_true]
          rw [hzero]
          exact hF_zero.trans (le_mul_of_one_le_right hC0 (one_le_pow₀ hB1))
        · exact hF_step t rest hP hc htpos fun ψ hlen hψ => ih ψ.length hlen hψ rfl
      · have heq : (fun x => 1 - bitVal ℝ (DNF.eval x (t :: rest))) =
            fun x => 1 - bitVal ℝ (DNF.eval x rest) := by
          funext x
          have htf : Term.eval x t = false :=
            Bool.eq_false_iff.2 fun h => hc (Term.consistent_of_eval h)
          simp only [DNF.eval_cons, htf, Bool.false_or]
        rw [heq]
        have hrest := ih rest.length (Nat.lt_succ_self _) (hP_tail t rest hP) rfl
        exact hrest.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (Nat.le_succ _)) hC0)

omit [Fintype ι] in
/-- Generic polynomial-potential bound for any nonnegative hierarchy `Λ` obeying the
one-term subcube-contraction recurrence on width-`w` DNFs. -/
private theorem dnf_orderTotalInfluence_le_dnfGrowthCoeff_of_step {w k : ℕ} (hk : 1 ≤ k)
    {P : DNF ι → Prop} (hP_tail : ∀ t rest, P (t :: rest) → P rest)
    (hP_width : ∀ φ, P φ → ∀ t ∈ φ, t.width ≤ w)
    {Λ : ((ι → Bool) → ℝ) → ℕ → ℝ}
    (hΛ_nn : ∀ h j, 0 ≤ Λ h j)
    (hΛ_one_zero : Λ (fun _ => 1) 0 = 1)
    (hΛ_one_pos : ∀ {j}, 0 < j → Λ (fun _ => 1) j = 0)
    (hΛ_zero : ∀ j, Λ (fun _ => 0) j = 0)
    (hΛ_step : ∀ (t : Term ι) (rest : DNF ι), P (t :: rest) →
      t.consistent = true → 0 < t.width →
      ∃ (gY : (ι → Bool) → ℝ) (cStep : ℝ), 0 ≤ cStep ∧ ∀ j,
        Λ (fun x => 1 - bitVal ℝ (DNF.eval x (t :: rest))) j ≤
          Λ (fun x => 1 - bitVal ℝ (DNF.eval x rest)) j - cStep * Λ gY j +
            cStep * ∑ a ∈ Icc 1 (min t.width j),
              (Nat.choose t.width a : ℝ) * Λ gY (j - a))
    {φ : DNF ι} (hP : P φ) :
    Λ (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤
      (dnfGrowthCoeff w k : ℝ) * (1 - Λ (fun x => 1 - bitVal ℝ (DNF.eval x φ)) 0) := by
  let c : ℕ → ℝ := fun j => (dnfGrowthCoeff w (k - j) : ℝ)
  let Ψ : ((ι → Bool) → ℝ) → ℝ := fun h => ∑ j ∈ range (k + 1), c j * Λ h j
  have hΨ_one : Ψ (fun _ : ι → Bool => 1) ≤ (dnfGrowthCoeff w k : ℝ) := by
    change ∑ j ∈ range (k + 1), c j * Λ (fun _ : ι → Bool => 1) j ≤ _
    rw [sum_eq_single 0]
    · simp only [c, Nat.sub_zero, hΛ_one_zero, mul_one, le_refl]
    · intro j _ hj0
      rw [hΛ_one_pos (Nat.pos_of_ne_zero hj0), mul_zero]
    · simp
  have hΨ_zero : Ψ (fun _ : ι → Bool => 0) ≤ (dnfGrowthCoeff w k : ℝ) := by
    have h0 : Ψ (fun _ : ι → Bool => 0) = 0 :=
      sum_eq_zero fun j _ => by rw [hΛ_zero j, mul_zero]
    rw [h0]
    exact Nat.cast_nonneg _
  have hΨ_le := dnf_induction_pow_bound hP_tail (F := Ψ)
    (C := (dnfGrowthCoeff w k : ℝ)) (B := 1) (Nat.cast_nonneg _) le_rfl hΨ_one hΨ_zero
    (fun t rest hPt hc htpos ih => by
      obtain ⟨gY, cStep, hcStep, hrec⟩ := hΛ_step t rest hPt hc htpos
      have htw : t.width ≤ w := hP_width (t :: rest) hPt t List.mem_cons_self
      have hsum : Ψ (fun x => 1 - bitVal ℝ (DNF.eval x (t :: rest))) ≤
          Ψ (fun x => 1 - bitVal ℝ (DNF.eval x rest)) + cStep *
            ∑ j ∈ range (k + 1), c j *
              ((∑ a ∈ Icc 1 (min t.width j), (Nat.choose t.width a : ℝ) * Λ gY (j - a)) -
                Λ gY j) := by
        simp only [Ψ]
        rw [mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        have hj := hrec j
        have hcj : 0 ≤ c j := Nat.cast_nonneg _
        nlinarith
      have hnonpos := sum_dnfGrowthCoeff_step_nonpos (k := k) htw (f := Λ gY) (hΛ_nn gY)
      have hrest := ih rest (Nat.lt_succ_self _) (hP_tail t rest hPt)
      rw [one_pow, mul_one] at hrest ⊢
      nlinarith) hP
  rw [one_pow, mul_one] at hΨ_le
  have hsub : ({0, k} : Finset ℕ) ⊆ range (k + 1) := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    simp only [mem_range]; omega
  have hsplit :
      c 0 * Λ (fun x => 1 - bitVal ℝ (DNF.eval x φ)) 0 +
      c k * Λ (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤
        Ψ (fun x => 1 - bitVal ℝ (DNF.eval x φ)) := by
    calc c 0 * Λ (fun x => 1 - bitVal ℝ (DNF.eval x φ)) 0 +
          c k * Λ (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k
        = ∑ j ∈ ({0, k} : Finset ℕ), c j * Λ (fun x => 1 - bitVal ℝ (DNF.eval x φ)) j := by
          rw [sum_pair (by omega : (0 : ℕ) ≠ k)]
      _ ≤ Ψ (fun x => 1 - bitVal ℝ (DNF.eval x φ)) :=
          sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
            mul_nonneg (Nat.cast_nonneg _) (hΛ_nn _ _)
  have hc0 : c 0 = (dnfGrowthCoeff w k : ℝ) := by simp [c]
  have hck : c k = 1 := by simp [c]
  rw [hc0, hck, one_mul] at hsplit
  linarith

/-- **Sharp generating-function bound for width-`w` DNFs** (Theorem 2, Part 1):
for every width-`w` DNF `φ` (`w ≥ 1`) and every `0 ≤ z ≤ 2 ^ (1 / w) - 1`,
`Φ(1 - φ; z) ≤ 1`. -/
theorem derivGenFun_dnf_le_one_of_width_le {w : ℕ} (hw : 1 ≤ w) {φ : DNF ι}
    (hwidth : ∀ t ∈ φ, t.width ≤ w) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ (2 : ℝ) ^ ((1 : ℝ) / w) - 1) :
    derivGenFun (fun x => 1 - bitVal ℝ (DNF.eval x φ)) z ≤ 1 := by
  have h := dnf_induction_pow_bound
    (P := fun ψ : DNF ι => ∀ t ∈ ψ, t.width ≤ w)
    (fun t _ hψ u hu => hψ u (List.mem_cons_of_mem t hu))
    (F := fun g => derivGenFun g z) (C := 1) (B := 1) zero_le_one le_rfl
    (by rw [derivGenFun_one]) (by rw [derivGenFun_zero]; exact zero_le_one)
    (fun t rest hPt hc _ ih => by
      have hrec := derivGenFun_dnf_cons_le hc rest hz0
      have hfactor : (1 + z) ^ t.width - 2 ≤ 0 := by
        have h1 : (1 + z) ^ t.width ≤ (1 + z) ^ w :=
          pow_le_pow_right₀ (by linarith) (hPt t List.mem_cons_self)
        have h2 : (1 + z) ^ w ≤ (1 + ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)) ^ w :=
          pow_le_pow_left₀ (by linarith) (by linarith) w
        rw [one_add_two_rpow_inv_sub_one_pow hw] at h2
        linarith
      have hterm_le :
          (2⁻¹ : ℝ) ^ t.width * ((1 + z) ^ t.width - 2) *
            derivGenFun (fun x => 1 - bitVal ℝ
              (DNF.eval x (dnfRestrict (termVars t) (t.force (fun _ => false)) rest))) z ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hfactor) (derivGenFun_nonneg hz0 _)
      have hrest := ih rest (Nat.lt_succ_self _) (fun u hu => hPt u (List.mem_cons_of_mem t hu))
      rw [one_pow, mul_one] at hrest ⊢
      linarith) hwidth
  simpa only [one_pow, mul_one] using h

/-- Subtracting the `k = 0` term from Theorem 2(1) gives
`∑_{k=1}^n Λ_k(1 - φ) (2 ^ (1 / w) - 1) ^ k ≤ Pr[φ = 1]`. -/
theorem sum_orderTotalInfluence_dnf_mul_rpow_le {w : ℕ} (hw : 1 ≤ w) {φ : DNF ι}
    (hwidth : ∀ t ∈ φ, t.width ≤ w) :
    ∑ k ∈ Icc 1 (Fintype.card ι),
        orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k *
          ((2 : ℝ) ^ ((1 : ℝ) / w) - 1) ^ k ≤
      𝔼 x, bitVal ℝ (DNF.eval x φ) := by
  have h1 := derivGenFun_dnf_le_one_of_width_le hw hwidth
    (two_rpow_inv_sub_one_pos hw).le le_rfl
  rw [derivGenFun, sum_range_eq_add_Ico _ (Nat.succ_pos _), pow_zero, mul_one,
    orderTotalInfluence_zero_of_nonneg (fun x => by cases DNF.eval x φ <;> norm_num [bitVal])] at h1
  have hIcc : Ico 1 (Fintype.card ι + 1) = Icc 1 (Fintype.card ι) := by
    ext k; simp only [mem_Ico, mem_Icc]; omega
  rw [hIcc] at h1
  have hexp : 𝔼 x, (1 - bitVal ℝ (DNF.eval x φ)) = 1 - 𝔼 x, bitVal ℝ (DNF.eval x φ) := by
    rw [expect_sub_distrib, expect_const univ_nonempty]
  linarith

/-- **Sharp finite-`(w, k)` polynomial-potential bound** (Theorem 2, Part 2):
for every width-`w` DNF `φ` and every `k ≥ 1`,
`Λ_k(1 - φ) ≤ b_k(w) · Pr[φ = 1]`. -/
theorem orderTotalInfluence_dnf_le_dnfGrowthCoeff {w k : ℕ} (hk : 1 ≤ k)
    {φ : DNF ι} (hwidth : ∀ t ∈ φ, t.width ≤ w) :
    orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤
      (dnfGrowthCoeff w k : ℝ) * 𝔼 x, bitVal ℝ (DNF.eval x φ) := by
  have h := dnf_orderTotalInfluence_le_dnfGrowthCoeff_of_step (w := w) hk
    (P := fun ψ : DNF ι => ∀ t ∈ ψ, t.width ≤ w)
    (fun t _ hψ u hu => hψ u (List.mem_cons_of_mem t hu))
    (fun _ hψ => hψ)
    (Λ := orderTotalInfluence) orderTotalInfluence_nonneg
    (by simp [orderTotalInfluence_zero_of_nonneg (fun _ => zero_le_one)])
    (fun hj => by rw [← biasedOrderTotalInfluence_one_half, biasedOrderTotalInfluence_const 1 hj])
    (fun j => by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [orderTotalInfluence_zero_of_nonneg (fun _ => le_rfl)]
      · rw [← biasedOrderTotalInfluence_one_half, biasedOrderTotalInfluence_const 0 hj])
    (fun t rest _ hc _ =>
      ⟨fun x => 1 - bitVal ℝ
          (DNF.eval x (dnfRestrict (termVars t) (t.force (fun _ => false)) rest)),
        (2⁻¹ : ℝ) ^ t.width, by positivity, fun j => orderTotalInfluence_dnf_cons_le hc rest j⟩)
    hwidth
  have h0 : orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x φ)) 0 =
      1 - 𝔼 x, bitVal ℝ (DNF.eval x φ) := by
    rw [orderTotalInfluence_zero_of_nonneg (fun x => by cases DNF.eval x φ <;> norm_num [bitVal]),
      expect_sub_distrib, expect_const univ_nonempty]
  rw [h0, sub_sub_cancel] at h
  exact h

/-- Sharp finite-`(w, k)` Fourier `L_{1,k}` bound: `L_{1,k}(1 - φ) ≤ b_k(w) · Pr[φ = 1]`. -/
theorem fourierLevelL1_dnf_le_dnfGrowthCoeff {w k : ℕ} (hk : 1 ≤ k)
    {φ : DNF ι} (hwidth : ∀ t ∈ φ, t.width ≤ w) :
    fourierLevelL1 (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤
      (dnfGrowthCoeff w k : ℝ) * 𝔼 x, bitVal ℝ (DNF.eval x φ) :=
  (fourierLevelL1_le_orderTotalInfluence _ k).trans
    (orderTotalInfluence_dnf_le_dnfGrowthCoeff hk hwidth)

/-- Sharp exponential-base Fourier `L_{1,k}` bound:
`L_{1,k}(1 - φ) ≤ (2 ^ (1 / w) - 1) ^ (-k) · Pr[φ = 1]`. -/
theorem fourierLevelL1_dnf_le_inv_rpow {w k : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k)
    {φ : DNF ι} (hwidth : ∀ t ∈ φ, t.width ≤ w) :
    fourierLevelL1 (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤
      ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)⁻¹ ^ k * 𝔼 x, bitVal ℝ (DNF.eval x φ) := by
  refine (fourierLevelL1_dnf_le_dnfGrowthCoeff hk hwidth).trans ?_
  exact mul_le_mul_of_nonneg_right (dnfGrowthCoeff_le_inv_rpow hw k)
    (expect_nonneg fun x _ => by cases DNF.eval x φ <;> norm_num [bitVal])

/-- Unconditional sharp constant bound `L_{1,k}(1 - φ) ≤ (w / ln 2) ^ k · Pr[φ = 1]`. -/
theorem fourierLevelL1_dnf_le_div_log_two {w k : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k)
    {φ : DNF ι} (hwidth : ∀ t ∈ φ, t.width ≤ w) :
    fourierLevelL1 (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤
      ((w : ℝ) / Real.log 2) ^ k * 𝔼 x, bitVal ℝ (DNF.eval x φ) := by
  refine (fourierLevelL1_dnf_le_inv_rpow hw hk hwidth).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.2 (two_rpow_inv_sub_one_pos hw).le)
      (inv_two_rpow_sub_one_lt_div_log_two hw).le k)
    (expect_nonneg fun x _ => by cases DNF.eval x φ <;> norm_num [bitVal])

/-- Strict bound `L_{1,k}(1 - φ) < (w / ln 2) ^ k · Pr[φ = 1]` whenever `Pr[φ = 1] > 0`. -/
theorem fourierLevelL1_dnf_lt_div_log_two {w k : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k)
    {φ : DNF ι} (hwidth : ∀ t ∈ φ, t.width ≤ w) (hpos : 0 < 𝔼 x, bitVal ℝ (DNF.eval x φ)) :
    fourierLevelL1 (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k <
      ((w : ℝ) / Real.log 2) ^ k * 𝔼 x, bitVal ℝ (DNF.eval x φ) := by
  refine (fourierLevelL1_dnf_le_inv_rpow hw hk hwidth).trans_lt ?_
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ (inv_two_rpow_sub_one_lt_div_log_two hw)
      (inv_nonneg.2 (two_rpow_inv_sub_one_pos hw).le) (by omega)) hpos

/-- `±1`-valued version of Theorem 2(2): `L_{1,k}(signVal ∘ φ) ≤ 2 · b_k(w) · Pr[φ = 1]`. -/
theorem fourierLevelL1_signVal_dnf_le_two_mul_dnfGrowthCoeff {w k : ℕ} (hk : 1 ≤ k)
    {φ : DNF ι} (hwidth : ∀ t ∈ φ, t.width ≤ w) :
    fourierLevelL1 (fun x => signVal (DNF.eval x φ)) k ≤
      2 * ((dnfGrowthCoeff w k : ℝ) * 𝔼 x, bitVal ℝ (DNF.eval x φ)) := by
  rw [fourierLevelL1_signVal_eq_two_mul_bitVal _ hk, ← fourierLevelL1_one_sub _ hk]
  exact mul_le_mul_of_nonneg_left (fourierLevelL1_dnf_le_dnfGrowthCoeff hk hwidth) zero_le_two

/-! ### `p`-Biased width-`w` DNF bounds (Theorem 2, Part 4) -/

/-- **`p`-biased generating-function bound for monotone width-`w` DNFs** (Theorem 2, Part 4):
`Φ_p(1 - φ; √(p / (1 - p)) (2 ^ (1 / w) - 1)) ≤ 1`. -/
theorem biasedDerivGenFun_dnf_le_one_of_monotone_width_le {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {w : ℕ} (hw : 1 ≤ w) {φ : DNF ι} (hmono : DNF.IsMonotone φ) (hwidth : ∀ t ∈ φ, t.width ≤ w) :
    biasedDerivGenFun p (fun x => 1 - bitVal ℝ (DNF.eval x φ))
      (√(p / (1 - p)) * ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)) ≤ 1 := by
  set z : ℝ := √(p / (1 - p)) * ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)
  have hq : 0 < 1 - p := by linarith
  have hz0 : 0 ≤ z := mul_nonneg (Real.sqrt_nonneg _) (two_rpow_inv_sub_one_pos hw).le
  have hz_cancel : z * √((1 - p) / p) = (2 : ℝ) ^ ((1 : ℝ) / w) - 1 := by
    simp only [z]
    rw [mul_right_comm, ← Real.sqrt_mul (div_nonneg hp.le hq.le)]
    have : p / (1 - p) * ((1 - p) / p) = 1 := by field_simp [hp.ne', hq.ne']
    rw [this, Real.sqrt_one, one_mul]
  have h := dnf_induction_pow_bound
    (P := fun ψ : DNF ι => DNF.IsMonotone ψ ∧ ∀ t ∈ ψ, t.width ≤ w)
    (fun t _ hψ => ⟨fun u hu => hψ.left u (List.mem_cons_of_mem t hu),
      fun u hu => hψ.right u (List.mem_cons_of_mem t hu)⟩)
    (F := fun g => biasedDerivGenFun p g z) (C := 1) (B := 1) zero_le_one le_rfl
    (by rw [biasedDerivGenFun_one]) (by rw [biasedDerivGenFun_zero]; exact zero_le_one)
    (fun t rest hPt hc _ ih => by
      have hforce_true (i : ι) (hi : i ∈ termVars t) : t.force (fun _ => false) i = true := by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
        rw [Term.force_of_mem hl hc, hPt.left t List.mem_cons_self l hl]
      have hfun : (fun x => 1 - bitVal ℝ (DNF.eval x (t :: rest))) =
          fun x => (if ∀ i ∈ termVars t, x i = true then (0 : ℝ) else 1) *
            (1 - bitVal ℝ (DNF.eval x rest)) := by
        funext x
        rw [complement_bitVal_cons hc rest x]
        congr 1
        exact if_congr (forall₂_congr fun i hi => by rw [hforce_true i hi]) rfl rfl
      have hrec := biasedDerivGenFun_subcube_mul_le hp hp1 hz0 (termVars t) (fun _ => true)
        (fun x => 1 - bitVal ℝ (DNF.eval x rest))
      rw [← hfun] at hrec
      have hfilt_t : ((termVars t).filter fun _ => true = true) = termVars t := by ext i; simp
      have hfilt_f : ((termVars t).filter fun _ => true = false) = ∅ := by ext i; simp
      rw [hfilt_t, hfilt_f, card_empty, pow_zero, pow_zero, mul_one, mul_one,
        card_termVars, hz_cancel] at hrec
      have hfac : (1 + ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)) ^ t.width - 2 ≤ 0 := by
        have h1 : (1 + ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)) ^ t.width ≤
            (1 + ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)) ^ w :=
          pow_le_pow_right₀ (by linarith [two_rpow_inv_sub_one_pos hw])
            (hPt.right t List.mem_cons_self)
        rw [one_add_two_rpow_inv_sub_one_pow hw] at h1
        linarith
      have hterm : p ^ t.width * ((1 + ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)) ^ t.width - 2) *
          biasedDerivGenFun p
            (fun y => 1 - bitVal ℝ
              (DNF.eval ((termVars t).piecewise (fun _ => true) y) rest)) z ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp.le _) hfac)
          (biasedDerivGenFun_nonneg hp.le hp1.le hz0 _)
      have hrest := ih rest (Nat.lt_succ_self _)
        ⟨fun u hu => hPt.left u (List.mem_cons_of_mem t hu),
         fun u hu => hPt.right u (List.mem_cons_of_mem t hu)⟩
      rw [one_pow, mul_one] at hrest ⊢
      linarith) ⟨hmono, hwidth⟩
  simpa only [one_pow, mul_one] using h

/-- **`p`-biased generating-function bound for general (non-monotone) width-`w` DNFs**
(Theorem 2, Part 4): `Φ_p(1 - φ; min(√(p / (1 - p)), √((1 - p) / p)) (2 ^ (1 / w) - 1)) ≤ 1`. -/
theorem biasedDerivGenFun_dnf_le_one_of_width_le {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {w : ℕ} (hw : 1 ≤ w) {φ : DNF ι} (hwidth : ∀ t ∈ φ, t.width ≤ w) :
    biasedDerivGenFun p (fun x => 1 - bitVal ℝ (DNF.eval x φ))
      (min (√(p / (1 - p))) (√((1 - p) / p)) * ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)) ≤ 1 := by
  set m : ℝ := min (√(p / (1 - p))) (√((1 - p) / p))
  set z : ℝ := m * ((2 : ℝ) ^ ((1 : ℝ) / w) - 1)
  have hq : 0 < 1 - p := by linarith
  have hm0 : 0 ≤ m := le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hz0 : 0 ≤ z := mul_nonneg hm0 (two_rpow_inv_sub_one_pos hw).le
  have hprod_sqrt : √(p / (1 - p)) * √((1 - p) / p) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hp.le hq.le)]
    have : p / (1 - p) * ((1 - p) / p) = 1 := by field_simp [hp.ne', hq.ne']
    rw [this, Real.sqrt_one]
  have hz_pos_fac : 1 + z * √((1 - p) / p) ≤ (2 : ℝ) ^ ((1 : ℝ) / w) := by
    have h1 : z * √((1 - p) / p) ≤ (2 : ℝ) ^ ((1 : ℝ) / w) - 1 := by
      calc m * ((2 : ℝ) ^ ((1 : ℝ) / w) - 1) * √((1 - p) / p)
          = (m * √((1 - p) / p)) * ((2 : ℝ) ^ ((1 : ℝ) / w) - 1) := by ring
        _ ≤ (√(p / (1 - p)) * √((1 - p) / p)) * ((2 : ℝ) ^ ((1 : ℝ) / w) - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
              (two_rpow_inv_sub_one_pos hw).le
        _ = (2 : ℝ) ^ ((1 : ℝ) / w) - 1 := by rw [hprod_sqrt, one_mul]
    linarith
  have hz_neg_fac : 1 + z * √(p / (1 - p)) ≤ (2 : ℝ) ^ ((1 : ℝ) / w) := by
    have h1 : z * √(p / (1 - p)) ≤ (2 : ℝ) ^ ((1 : ℝ) / w) - 1 := by
      calc m * ((2 : ℝ) ^ ((1 : ℝ) / w) - 1) * √(p / (1 - p))
          = (m * √(p / (1 - p))) * ((2 : ℝ) ^ ((1 : ℝ) / w) - 1) := by ring
        _ ≤ (√((1 - p) / p) * √(p / (1 - p))) * ((2 : ℝ) ^ ((1 : ℝ) / w) - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
              (two_rpow_inv_sub_one_pos hw).le
        _ = (2 : ℝ) ^ ((1 : ℝ) / w) - 1 := by
            rw [mul_comm (√((1 - p) / p)), hprod_sqrt, one_mul]
    linarith
  have h := dnf_induction_pow_bound
    (P := fun ψ : DNF ι => ∀ t ∈ ψ, t.width ≤ w)
    (fun t _ hψ u hu => hψ u (List.mem_cons_of_mem t hu))
    (F := fun g => biasedDerivGenFun p g z) (C := 1) (B := 1) zero_le_one le_rfl
    (by rw [biasedDerivGenFun_one]) (by rw [biasedDerivGenFun_zero]; exact zero_le_one)
    (fun t rest hPt hc _ ih => by
      set σ₀ := t.force (fun _ => false)
      have hfun : (fun x => 1 - bitVal ℝ (DNF.eval x (t :: rest))) =
          fun x => (if ∀ i ∈ termVars t, x i = σ₀ i then (0 : ℝ) else 1) *
            (1 - bitVal ℝ (DNF.eval x rest)) := funext (complement_bitVal_cons hc rest)
      have hrec := biasedDerivGenFun_subcube_mul_le hp hp1 hz0 (termVars t) σ₀
        (fun x => 1 - bitVal ℝ (DNF.eval x rest))
      rw [← hfun] at hrec
      set tpos := #((termVars t).filter fun i => σ₀ i = true)
      set tneg := #((termVars t).filter fun i => σ₀ i = false)
      have hsum_t : tpos + tneg = t.width := by
        have := card_filter_add_card_filter_not (s := termVars t) (fun i => σ₀ i = true)
        have hfilt : ((termVars t).filter fun i => ¬ σ₀ i = true) =
            (termVars t).filter fun i => σ₀ i = false := by ext i; simp
        rw [hfilt, card_termVars] at this
        exact this
      have hfac :
          (1 + z * √((1 - p) / p)) ^ tpos * (1 + z * √(p / (1 - p))) ^ tneg - 2 ≤ 0 := by
        have h1 : (1 + z * √((1 - p) / p)) ^ tpos ≤ ((2 : ℝ) ^ ((1 : ℝ) / w)) ^ tpos :=
          pow_le_pow_left₀ (by positivity) hz_pos_fac tpos
        have h2 : (1 + z * √(p / (1 - p))) ^ tneg ≤ ((2 : ℝ) ^ ((1 : ℝ) / w)) ^ tneg :=
          pow_le_pow_left₀ (by positivity) hz_neg_fac tneg
        have h3 : ((2 : ℝ) ^ ((1 : ℝ) / w)) ^ tpos * ((2 : ℝ) ^ ((1 : ℝ) / w)) ^ tneg ≤ 2 := by
          rw [← pow_add, hsum_t]
          have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / w) :=
            by linarith [two_rpow_inv_sub_one_pos hw]
          calc ((2 : ℝ) ^ ((1 : ℝ) / w)) ^ t.width
              ≤ ((2 : ℝ) ^ ((1 : ℝ) / w)) ^ w :=
                pow_le_pow_right₀ hbase (hPt t List.mem_cons_self)
            _ = 2 := by simpa only [add_sub_cancel] using one_add_two_rpow_inv_sub_one_pow hw
        have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith
      have hterm : p ^ tpos * (1 - p) ^ tneg *
          ((1 + z * √((1 - p) / p)) ^ tpos * (1 + z * √(p / (1 - p))) ^ tneg - 2) *
          biasedDerivGenFun p
            (fun y => 1 - bitVal ℝ (DNF.eval ((termVars t).piecewise σ₀ y) rest)) z ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg hq.le _)) hfac)
          (biasedDerivGenFun_nonneg hp.le hp1.le hz0 _)
      have hrest := ih rest (Nat.lt_succ_self _) (fun u hu => hPt u (List.mem_cons_of_mem t hu))
      rw [one_pow, mul_one] at hrest ⊢
      linarith) hwidth
  simpa only [one_pow, mul_one] using h

/-- **`p`-biased polynomial-potential bound for monotone width-`w` DNFs** (Theorem 2, Part 4):
for all `k ≥ 1`,
`Λ_k^{(p)}(1 - φ) ≤ b_k(w) · ((1 - p) / p)^{k / 2} · Pr_{μ_p}[φ = 1]`. -/
theorem biasedOrderTotalInfluence_dnf_le_dnfGrowthCoeff_of_monotone
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {w k : ℕ} (hk : 1 ≤ k)
    {φ : DNF ι} (hmono : DNF.IsMonotone φ) (hwidth : ∀ t ∈ φ, t.width ≤ w) :
    biasedOrderTotalInfluence p (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤
      (dnfGrowthCoeff w k : ℝ) * (√((1 - p) / p)) ^ k *
        bernoulliAverage p (fun x => bitVal ℝ (DNF.eval x φ)) := by
  have hq : 0 < 1 - p := by linarith
  set α : ℝ := √(p / (1 - p))
  have hα_pos : 0 < α := Real.sqrt_pos.2 (div_pos hp hq)
  have hα_inv : α * √((1 - p) / p) = 1 := by
    simp only [α]
    rw [← Real.sqrt_mul (div_nonneg hp.le hq.le)]
    have : p / (1 - p) * ((1 - p) / p) = 1 := by field_simp [hp.ne', hq.ne']
    rw [this, Real.sqrt_one]
  let Λtilde : ((ι → Bool) → ℝ) → ℕ → ℝ := fun h j => α ^ j * biasedOrderTotalInfluence p h j
  have hbound := dnf_orderTotalInfluence_le_dnfGrowthCoeff_of_step (w := w) hk
    (P := fun ψ : DNF ι => DNF.IsMonotone ψ ∧ ∀ t ∈ ψ, t.width ≤ w)
    (fun t _ hψ => ⟨fun u hu => hψ.left u (List.mem_cons_of_mem t hu),
      fun u hu => hψ.right u (List.mem_cons_of_mem t hu)⟩)
    (fun _ hψ => hψ.right)
    (Λ := Λtilde)
    (fun h j => mul_nonneg (pow_nonneg hα_pos.le j)
      (biasedOrderTotalInfluence_nonneg hp.le hp1.le h j))
    (by simp [Λtilde, biasedOrderTotalInfluence_zero_of_nonneg p (fun _ => zero_le_one),
          bernoulliAverage_const])
    (fun hj => by simp [Λtilde, biasedOrderTotalInfluence_const 1 hj])
    (fun j => by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [Λtilde, biasedOrderTotalInfluence_zero_of_nonneg p (fun _ => le_rfl),
          bernoulliAverage_const]
      · simp [Λtilde, biasedOrderTotalInfluence_const 0 hj])
    (fun t rest hPt hc _ => by
      set g' := fun x => 1 - bitVal ℝ (DNF.eval x rest)
      set gY := fun x => g' ((termVars t).piecewise (fun _ => true) x)
      have hforce_true (i : ι) (hi : i ∈ termVars t) : t.force (fun _ => false) i = true := by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
        rw [Term.force_of_mem hl hc, hPt.left t List.mem_cons_self l hl]
      have hfun : (fun x => 1 - bitVal ℝ (DNF.eval x (t :: rest))) =
          fun x => (if ∀ i ∈ termVars t, x i = true then (0 : ℝ) else 1) * g' x := by
        funext x
        rw [complement_bitVal_cons hc rest x]
        congr 1
        exact if_congr (forall₂_congr fun i hi => by rw [hforce_true i hi]) rfl rfl
      refine ⟨gY, p ^ t.width, pow_nonneg hp.le _, fun j => ?_⟩
      have hrec := biasedOrderTotalInfluence_monotone_subcube_mul_le hp hp1 (termVars t) g' j
      rw [← hfun, card_termVars] at hrec
      have hmul := mul_le_mul_of_nonneg_left hrec (pow_nonneg hα_pos.le j)
      refine hmul.trans_eq ?_
      simp only [Λtilde, mul_add, mul_sub, mul_sum]
      have hsum_eq :
          ∑ a ∈ Icc 1 (min t.width j),
            α ^ j * (p ^ t.width * ((Nat.choose t.width a : ℝ) * (√((1 - p) / p)) ^ a *
              biasedOrderTotalInfluence p gY (j - a))) =
          ∑ a ∈ Icc 1 (min t.width j),
            p ^ t.width * ((Nat.choose t.width a : ℝ) *
              (α ^ (j - a) * biasedOrderTotalInfluence p gY (j - a))) := by
        refine sum_congr rfl fun a ha => ?_
        have haj : a ≤ j := (mem_Icc.1 ha).2.trans (min_le_right _ _)
        have hαpow : α ^ j * (√((1 - p) / p)) ^ a = α ^ (j - a) := by
          have hsplit : α ^ j = α ^ (j - a) * α ^ a := by
            rw [← pow_add, Nat.sub_add_cancel haj]
          rw [hsplit, mul_assoc, ← mul_pow, hα_inv, one_pow, mul_one]
        calc α ^ j * (p ^ t.width * ((Nat.choose t.width a : ℝ) * (√((1 - p) / p)) ^ a *
                biasedOrderTotalInfluence p gY (j - a)))
            = p ^ t.width * ((Nat.choose t.width a : ℝ) *
                ((α ^ j * (√((1 - p) / p)) ^ a) *
                  biasedOrderTotalInfluence p gY (j - a))) := by ring
          _ = _ := by rw [hαpow]
      change α ^ j * biasedOrderTotalInfluence p g' j -
          α ^ j * (p ^ t.width * biasedOrderTotalInfluence p gY j) +
          ∑ i ∈ Icc 1 (min t.width j),
            α ^ j * (p ^ t.width * ((Nat.choose t.width i : ℝ) * (√((1 - p) / p)) ^ i *
              biasedOrderTotalInfluence p gY (j - i))) = _
      rw [hsum_eq]
      ring) ⟨hmono, hwidth⟩
  have h0 : Λtilde (fun x => 1 - bitVal ℝ (DNF.eval x φ)) 0 =
      1 - bernoulliAverage p (fun x => bitVal ℝ (DNF.eval x φ)) := by
    dsimp only [Λtilde]
    rw [pow_zero, one_mul,
      biasedOrderTotalInfluence_zero_of_nonneg p
        (fun x => by cases DNF.eval x φ <;> norm_num [bitVal]),
      bernoulliAverage_sub, bernoulliAverage_const]
  rw [h0, sub_sub_cancel] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (pow_nonneg (Real.sqrt_nonneg ((1 - p) / p)) k)
  have hcancel : (√((1 - p) / p)) ^ k * α ^ k = 1 := by
    rw [← mul_pow, mul_comm, hα_inv, one_pow]
  calc biasedOrderTotalInfluence p (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k
      = ((√((1 - p) / p)) ^ k * α ^ k) *
          biasedOrderTotalInfluence p (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k := by
        rw [hcancel, one_mul]
    _ = (√((1 - p) / p)) ^ k * Λtilde (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k := by
        simp only [Λtilde]; ring
    _ ≤ (√((1 - p) / p)) ^ k *
          ((dnfGrowthCoeff w k : ℝ) * bernoulliAverage p (fun x => bitVal ℝ (DNF.eval x φ))) := hmul
    _ = (dnfGrowthCoeff w k : ℝ) * (√((1 - p) / p)) ^ k *
          bernoulliAverage p (fun x => bitVal ℝ (DNF.eval x φ)) := by ring

/-- **`p`-biased `L_{1,k}` bound for monotone width-`w` DNFs** (Theorem 2, Part 4, for `k ≥ 1`). -/
theorem biasedFourierLevelL1_dnf_le_dnfGrowthCoeff_of_monotone
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {w k : ℕ} (hk : 1 ≤ k)
    {φ : DNF ι} (hmono : DNF.IsMonotone φ) (hwidth : ∀ t ∈ φ, t.width ≤ w) :
    biasedFourierLevelL1 p (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤
      (dnfGrowthCoeff w k : ℝ) * (√((1 - p) / p)) ^ k *
        bernoulliAverage p (fun x => bitVal ℝ (DNF.eval x φ)) :=
  (biasedFourierLevelL1_le_biasedOrderTotalInfluence hp.le hp1.le _ k).trans
    (biasedOrderTotalInfluence_dnf_le_dnfGrowthCoeff_of_monotone hp hp1 hk hmono hwidth)

/-! ### Exact size-width total derivative-norm and spectral-norm bound (Theorem 4, Part 1) -/

/-- **Exact size-width total derivative-norm bound** (Theorem 4, Part 1):
for every size-`s`, width-`w` DNF `φ` (`w ≥ 1`),
`Φ(1 - φ; 1) = ∑_{k=0}^n Λ_k(1 - φ) ≤ (2 - 2 ^ (1 - w)) ^ s = (2 * (1 - 2 ^ (-w))) ^ s`. -/
theorem derivGenFun_one_dnf_le_of_width_le {w : ℕ} (hw : 1 ≤ w) {φ : DNF ι}
    (hwidth : ∀ t ∈ φ, t.width ≤ w) :
    derivGenFun (fun x => 1 - bitVal ℝ (DNF.eval x φ)) 1 ≤
      (2 * (1 - (2⁻¹ : ℝ) ^ w)) ^ φ.length := by
  have hbase_ge1 : (1 : ℝ) ≤ 2 * (1 - (2⁻¹ : ℝ) ^ w) := by
    have : (2⁻¹ : ℝ) ^ w ≤ (2⁻¹ : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
    norm_num at this
    linarith
  have h := dnf_induction_pow_bound
    (P := fun ψ : DNF ι => ∀ t ∈ ψ, t.width ≤ w)
    (fun t _ hψ u hu => hψ u (List.mem_cons_of_mem t hu))
    (F := fun g => derivGenFun g 1) (C := 1) (B := 2 * (1 - (2⁻¹ : ℝ) ^ w))
    zero_le_one hbase_ge1
    (by rw [derivGenFun_one]) (by rw [derivGenFun_zero]; exact zero_le_one)
    (fun t rest hPt hc _ ih => by
      have hrec := derivGenFun_dnf_cons_le hc rest zero_le_one
      have hcoeff : (2⁻¹ : ℝ) ^ t.width * ((1 + 1) ^ t.width - 2) ≤ 1 - 2 * (2⁻¹ : ℝ) ^ w := by
        have heq : (2⁻¹ : ℝ) ^ t.width * ((1 + 1) ^ t.width - 2) = 1 - 2 * (2⁻¹ : ℝ) ^ t.width := by
          rw [show (1 + 1 : ℝ) = 2 by norm_num, mul_sub, ← mul_pow,
            inv_mul_cancel₀ two_ne_zero, one_pow, mul_comm ((2⁻¹ : ℝ) ^ t.width) 2]
        rw [heq]
        have hpow : (2⁻¹ : ℝ) ^ w ≤ (2⁻¹ : ℝ) ^ t.width :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (hPt t List.mem_cons_self)
        linarith
      have hrest := ih rest (Nat.lt_succ_self _) (fun u hu => hPt u (List.mem_cons_of_mem t hu))
      set φY := dnfRestrict (termVars t) (t.force (fun _ => false)) rest
      have hφY_len : φY.length ≤ rest.length := length_dnfRestrict_le _ _ _
      have hφY_w : ∀ u ∈ φY, u.width ≤ w := fun u hu => by
        obtain ⟨v, hv, huv⟩ := width_le_of_mem_dnfRestrict hu
        exact huv.trans (hPt v (List.mem_cons_of_mem t hv))
      have hφY : derivGenFun (fun x => 1 - bitVal ℝ (DNF.eval x φY)) 1 ≤
          (2 * (1 - (2⁻¹ : ℝ) ^ w)) ^ rest.length := by
        have h1 := ih φY (Nat.lt_succ_of_le hφY_len) hφY_w
        rw [one_mul] at h1
        exact h1.trans (pow_le_pow_right₀ hbase_ge1 hφY_len)
      have hterm : (2⁻¹ : ℝ) ^ t.width * ((1 + 1) ^ t.width - 2) *
          derivGenFun (fun x => 1 - bitVal ℝ (DNF.eval x φY)) 1 ≤
          (1 - 2 * (2⁻¹ : ℝ) ^ w) * (2 * (1 - (2⁻¹ : ℝ) ^ w)) ^ rest.length :=
        (mul_le_mul_of_nonneg_right hcoeff (derivGenFun_nonneg zero_le_one _)).trans
          (mul_le_mul_of_nonneg_left hφY (by linarith))
      rw [one_mul] at hrest ⊢
      rw [List.length_cons, pow_succ']
      linarith) hwidth
  simpa only [one_mul] using h

/-- **Size-width total Fourier `L₁` bound**: `‖(1 - φ)^‖₁ ≤ (2 (1 - 2 ^ (-w))) ^ s`.
On `‖·‖₁` alone, this bound also follows from spectral-norm submultiplicativity
(`sum_abs_fourierCoeff_mul_le`); here it is derived as an immediate corollary of the stronger
iterated-derivative bound `derivGenFun_one_dnf_le_of_width_le`. -/
theorem sum_abs_fourierCoeff_dnf_le_of_width_le {w : ℕ} (hw : 1 ≤ w) {φ : DNF ι}
    (hwidth : ∀ t ∈ φ, t.width ≤ w) :
    ∑ S, |fourierCoeff (fun x => 1 - bitVal ℝ (DNF.eval x φ)) S| ≤
      (2 * (1 - (2⁻¹ : ℝ) ^ w)) ^ φ.length :=
  (sum_abs_fourierCoeff_le_derivGenFun_one _).trans
    (derivGenFun_one_dnf_le_of_width_le hw hwidth)

end Cslib.BitString
