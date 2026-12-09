/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.IteratedDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.BooleanAnalysis.Influence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp level-`k` Fourier `L₁` bounds for size-`s` DNFs

This module derives the exact sharp level-`k` Fourier `L₁` and `k`-th order total influence upper
bounds for arbitrary-width size-`s` DNFs (Theorem 3, Parts 1–2) from the master one-step
term-deletion recurrence of
`CslibFrontier.Foundations.BooleanAnalysis.DNFFourierGrowth.IteratedDeriv`:

* **Theorem 3(1)**: for every real `β > 1` and every DNF `φ`,
  `Φ(1 - φ; 2 ^ (1 / β) - 1) ≤ (1 + M(β)) ^ φ.length`, where
  `M(β) = 2 ^ (1 - β) / β * (1 - 1 / β) ^ (β - 1)` (`Cslib.BitString.sizeGenFunSlack`).
* **Theorem 3(2a)**: for `1 ≤ k ≤ φ.length`,
  `L_{1,k}(1 - φ) ≤ Λ_k(1 - φ) ≤ (log₂(4 s / k) / ln 2) ^ k`.
* **Theorem 3(2b)**: for every DNF `φ` and every `k : ℕ`,
  `L_{1,k}(1 - φ) ≤ Λ_k(1 - φ) ≤ 2 ^ φ.length`.
* **Theorem 3(2c)** (universal bound): combining the `k = 1` first-satisfied-term entropy bound
  (`Cslib.BitString.orderTotalInfluence_dnf_one_le_entropy`) with Parts 2a–2b yields, for all
  `1 ≤ φ.length` and `1 ≤ k`,
  `L_{1,k}(1 - φ) ≤ Λ_k(1 - φ) ≤ (log₂(2 s) / ln 2) ^ k` and
  `L_{1,k}(signVal ∘ φ) ≤ 2 (log₂(2 s) / ln 2) ^ k`.

## Main definitions

* `Cslib.BitString.sizeGenFunSlack`: the slack factor
  `M(β) = 2 ^ (1 - β) / β * (1 - 1 / β) ^ (β - 1)`.

## Main results

* `Cslib.BitString.derivGenFun_dnf_le_of_size`: Theorem 3(1).
* `Cslib.BitString.orderTotalInfluence_dnf_le_of_size_ge`,
  `Cslib.BitString.fourierLevelL1_dnf_le_of_size_ge`: Theorem 3(2a).
* `Cslib.BitString.derivGenFun_dnf_one_le_two_pow_size`,
  `Cslib.BitString.orderTotalInfluence_dnf_le_two_pow_size`,
  `Cslib.BitString.fourierLevelL1_dnf_le_two_pow_size`: Theorem 3(2b).
* `Cslib.BitString.orderTotalInfluence_dnf_one_le_entropy`: level-`1` entropy bound for size-`s`
  DNFs (`s ≥ 2`).
* `Cslib.BitString.orderTotalInfluence_dnf_le_log_two_mul_size`,
  `Cslib.BitString.fourierLevelL1_dnf_le_log_two_mul_size`,
  `Cslib.BitString.fourierLevelL1_signVal_dnf_le_two_mul_log_two_mul_size`: universal size-`s`
  bounds for all `s ≥ 1`, `k ≥ 1`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [A. Tal, *Tight bounds on the Fourier spectrum of AC⁰*][Tal2017]
-/

public section

namespace Cslib.BitString

open Finset Function Logic.PL
open scoped BigOperators

/-! ### Slack function `M(β)` and analytic inequalities -/

/-- The slack factor `M(β) = 2 ^ (1 - β) / β * (1 - 1 / β) ^ (β - 1)` appearing in the universal
generating-function bound `Φ(1 - φ; 2 ^ (1 / β) - 1) ≤ (1 + M(β)) ^ s` for size-`s` DNFs. -/
@[expose] noncomputable def sizeGenFunSlack (β : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - β) / β * (1 - 1 / β) ^ (β - 1)

/-- For `1 < β`, the slack factor `sizeGenFunSlack β` is strictly positive. -/
private theorem sizeGenFunSlack_pos {β : ℝ} (hβ : 1 < β) : 0 < sizeGenFunSlack β := by
  have hβ0 : 0 < β := by linarith
  have h1β : 0 < 1 - 1 / β := sub_pos.2 ((div_lt_one hβ0).2 hβ)
  exact mul_pos (div_pos (Real.rpow_pos_of_pos two_pos _) hβ0) (Real.rpow_pos_of_pos h1β _)

/-- For `1 < β` and `0 < x`, `x ^ (-β) * (x - 2) ≤ sizeGenFunSlack β`. -/
private theorem rpow_neg_mul_sub_two_le_sizeGenFunSlack {β x : ℝ} (hβ : 1 < β) (hx : 0 < x) :
    x ^ (-β) * (x - 2) ≤ sizeGenFunSlack β := by
  have hM : 0 < sizeGenFunSlack β := sizeGenFunSlack_pos hβ
  by_cases hx2 : x ≤ 2
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx.le _) (by linarith)).trans hM.le
  · push Not at hx2
    have hβ0 : 0 < β := by linarith
    have hβ1 : 0 < β - 1 := by linarith
    have hx2' : 0 < x - 2 := by linarith
    have h1β : 0 < 1 - 1 / β := sub_pos.2 ((div_lt_one hβ0).2 hβ)
    set a := β * (x - 2) / x
    set b := 2 * β / ((β - 1) * x)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hlog_a : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha
    have hlog_b : Real.log b ≤ b - 1 := Real.log_le_sub_one_of_pos hb
    have hrhs_zero : (a - 1) + (β - 1) * (b - 1) = 0 := by
      simp only [a, b]
      field_simp [hβ1.ne', hx.ne']
      ring
    have hsum_nonpos : Real.log a + (β - 1) * Real.log b ≤ 0 := by
      nlinarith
    have hab_le_one : a * b ^ (β - 1) ≤ 1 := by
      have hexp := Real.exp_le_exp.2 hsum_nonpos
      rw [Real.exp_zero, Real.exp_add, Real.exp_log ha, mul_comm (β - 1),
        ← Real.rpow_def_of_pos hb] at hexp
      exact hexp
    have hprod_eq : a * b ^ (β - 1) * sizeGenFunSlack β = x ^ (-β) * (x - 2) := by
      have hb_div : b = (2 * (β / (β - 1))) / x := by
        simp only [b]
        field_simp [hβ1.ne', hx.ne']
      have hb_rpow :
          b ^ (β - 1) = (2 : ℝ) ^ (β - 1) * (β / (β - 1)) ^ (β - 1) / x ^ (β - 1) := by
        rw [hb_div, Real.div_rpow (by positivity) hx.le,
          Real.mul_rpow two_pos.le (by positivity)]
      have htwo : (2 : ℝ) ^ (β - 1) * (2 : ℝ) ^ (1 - β) = 1 := by
        rw [← Real.rpow_add two_pos, show (β - 1) + (1 - β) = 0 by ring, Real.rpow_zero]
      have hratio : (β / (β - 1)) ^ (β - 1) * (1 - 1 / β) ^ (β - 1) = 1 := by
        rw [← Real.mul_rpow (by positivity) h1β.le]
        have h1 : β / (β - 1) * (1 - 1 / β) = 1 := by
          field_simp [hβ0.ne', hβ1.ne']
        rw [h1, Real.one_rpow]
      have hxpow : x * x ^ (β - 1) = x ^ β := by
        calc x * x ^ (β - 1)
            = x ^ (1 : ℝ) * x ^ (β - 1) := by rw [Real.rpow_one]
          _ = x ^ (1 + (β - 1)) := (Real.rpow_add hx 1 (β - 1)).symm
          _ = x ^ β := by ring_nf
      have hxpos : 0 < x ^ (β - 1) := Real.rpow_pos_of_pos hx _
      have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos hx _
      rw [hb_rpow, sizeGenFunSlack, Real.rpow_neg hx.le]
      calc a * ((2 : ℝ) ^ (β - 1) * (β / (β - 1)) ^ (β - 1) / x ^ (β - 1)) *
            ((2 : ℝ) ^ (1 - β) / β * (1 - 1 / β) ^ (β - 1))
          = ((x - 2) / (x * x ^ (β - 1))) *
            ((2 : ℝ) ^ (β - 1) * (2 : ℝ) ^ (1 - β)) *
            ((β / (β - 1)) ^ (β - 1) * (1 - 1 / β) ^ (β - 1)) := by
              simp only [a]
              field_simp [hβ0.ne', hx.ne', hxpos.ne']
        _ = (x ^ β)⁻¹ * (x - 2) := by
              rw [hxpow, htwo, hratio, mul_one, mul_one, div_eq_inv_mul]
    calc x ^ (-β) * (x - 2)
        = a * b ^ (β - 1) * sizeGenFunSlack β := hprod_eq.symm
      _ ≤ 1 * sizeGenFunSlack β := mul_le_mul_of_nonneg_right hab_le_one hM.le
      _ = sizeGenFunSlack β := one_mul _

/-- Specialization of `rpow_neg_mul_sub_two_le_sizeGenFunSlack` to `x = 2 ^ (t / β)`. -/
private theorem step_coeff_le_sizeGenFunSlack {β : ℝ} (hβ : 1 < β) (t : ℕ) :
    (2⁻¹ : ℝ) ^ t * ((1 + ((2 : ℝ) ^ (1 / β) - 1)) ^ t - 2) ≤ sizeGenFunSlack β := by
  have hβ0 : 0 < β := by linarith
  set x : ℝ := (2 : ℝ) ^ ((t : ℝ) / β)
  have hx : 0 < x := Real.rpow_pos_of_pos two_pos _
  have h1z : (1 + ((2 : ℝ) ^ (1 / β) - 1)) ^ t = x := by
    rw [add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    congr 1
    field_simp [hβ0.ne']
  have hinv : (2⁻¹ : ℝ) ^ t = x ^ (-β) := by
    rw [← Real.rpow_mul two_pos.le]
    have hexp : (t : ℝ) / β * (-β) = -(t : ℝ) := by
      field_simp [hβ0.ne']
    rw [hexp, Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
  rw [h1z, hinv]
  exact rpow_neg_mul_sub_two_le_sizeGenFunSlack hβ hx

/-- For `2 ≤ β`, `(1 - 1 / β) ^ (β - 1) ≤ 1 / 2`. -/
private theorem one_sub_inv_rpow_le_half {β : ℝ} (hβ : 2 ≤ β) :
    (1 - 1 / β) ^ (β - 1) ≤ 1 / 2 := by
  have hβ0 : 0 < β := by linarith
  have hy : 0 < β - 1 := by linarith
  have h1β : 0 < 1 - 1 / β := sub_pos.2 ((div_lt_one hβ0).2 (by linarith))
  set y := β - 1
  set t := 1 / y
  set w := 1 + t
  have ht0 : 0 < t := div_pos zero_lt_one hy
  have ht1 : t ≤ 1 := (div_le_one hy).2 (by linarith)
  have hw : 0 < w := by positivity
  have h1 : Real.log (1 / w) ≤ 1 / w - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (2 / w) ≤ 2 / w - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hcomb : (1 - t) * Real.log (1 / w) + t * Real.log (2 / w) ≤ 0 := by
    have hzero : (1 - t) * (1 / w - 1) + t * (2 / w - 1) = 0 := by
      simp only [w]
      field_simp [hw.ne']
      ring
    nlinarith
  have hlog1 : Real.log (1 / w) = -Real.log w := by
    rw [Real.log_div one_ne_zero hw.ne', Real.log_one, zero_sub]
  have hlog2 : Real.log (2 / w) = Real.log 2 - Real.log w :=
    Real.log_div two_ne_zero hw.ne'
  rw [hlog1, hlog2] at hcomb
  have htlog : t * Real.log 2 ≤ Real.log w := by linarith
  have hylog : Real.log 2 ≤ y * Real.log w := by
    have hmul := mul_le_mul_of_nonneg_left htlog hy.le
    have hyt : y * t = 1 := by
      simp only [t]
      field_simp [hy.ne']
    rwa [← mul_assoc, hyt, one_mul] at hmul
  have hwinv : 1 - 1 / β = w⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have hy' : β - 1 ≠ 0 := by linarith
    simp only [w, t, y]
    field_simp [hβ0.ne', hy']
    ring
  have hexp_le : Real.log (1 - 1 / β) * (β - 1) ≤ Real.log (1 / 2) := by
    rw [hwinv, Real.log_inv, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
    nlinarith
  have hexp := Real.exp_le_exp.2 hexp_le
  rw [← Real.rpow_def_of_pos h1β, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at hexp
  exact hexp

/-- Elementary bound `1 / 2 < Real.log 2`. -/
private theorem half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have h1 : (1 : ℝ) / 2 < (Real.exp (1 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    linarith
  have h2 : Real.exp (1 / 2) < 2 := by
    have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos (1 / 2))
    rw [inv_mul_cancel₀ (Real.exp_pos (1 / 2)).ne'] at hmul
    linarith
  exact (Real.lt_log_iff_exp_lt two_pos).2 h2

/-- Analytic bound `exp(1 / (4 β)) / (2 ^ (1 / β) - 1) < β / ln 2` for all `β > 0`. -/
private theorem exp_quarter_div_two_rpow_sub_one_lt {β : ℝ} (hβ : 0 < β) :
    Real.exp (1 / (4 * β)) / ((2 : ℝ) ^ (1 / β) - 1) < β / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set x := Real.log 2 / β
  set u := x / 2
  have hx : 0 < x := div_pos hlog2 hβ
  have hu : 0 < u := half_pos hx
  have hquarter : 1 / (4 * β) < u := by
    have hlt := half_lt_log_two
    simp only [u, x]
    rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum := Real.sum_le_exp_of_nonneg hu.le 3
  have hE : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at hsum
    norm_num [Nat.factorial] at hsum
    linarith
  have hquad : 2 * u * Real.exp u < Real.exp u ^ 2 - 1 := by
    have h1 : 1 + u ^ 2 / 2 ≤ Real.exp u - u := by linarith
    have hsq : (1 + u ^ 2 / 2) ^ 2 ≤ (Real.exp u - u) ^ 2 := by nlinarith
    have hu4 : 0 < u ^ 4 := pow_pos hu 4
    nlinarith
  have hrpow : (2 : ℝ) ^ (1 / β) = Real.exp u ^ 2 := by
    rw [Real.rpow_def_of_pos two_pos, sq, ← Real.exp_add]
    congr 1
    simp only [u, x]
    ring
  have hz : 0 < (2 : ℝ) ^ (1 / β) - 1 := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (1 / β) := Real.one_lt_rpow one_lt_two (by positivity)
    linarith
  have hnum : x * Real.exp (1 / (4 * β)) < (2 : ℝ) ^ (1 / β) - 1 := by
    have hexp_lt : Real.exp (1 / (4 * β)) < Real.exp u := Real.exp_lt_exp.2 hquarter
    calc x * Real.exp (1 / (4 * β))
        < x * Real.exp u := mul_lt_mul_of_pos_left hexp_lt hx
      _ = 2 * u * Real.exp u := by simp only [u]; ring
      _ < Real.exp u ^ 2 - 1 := hquad
      _ = (2 : ℝ) ^ (1 / β) - 1 := by rw [hrpow]
  rw [div_lt_div_iff₀ hz hlog2]
  have hmul := mul_lt_mul_of_pos_left hnum hβ
  have hbx : β * x = Real.log 2 := by
    simp only [x]
    field_simp [hβ.ne']
  calc Real.exp (1 / (4 * β)) * Real.log 2
      = β * (x * Real.exp (1 / (4 * β))) := by
        rw [← mul_assoc, hbx, mul_comm]
    _ < β * ((2 : ℝ) ^ (1 / β) - 1) := hmul

/-! ### Helper for extracting level-`k` influence from `derivGenFun` -/

/-- For any `z ≥ 0` and any `k : ℕ`, `Λ_k(g) * z ^ k ≤ Φ(g; z)`. -/
private theorem orderTotalInfluence_mul_pow_le_derivGenFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    orderTotalInfluence g k * z ^ k ≤ derivGenFun g z := by
  by_cases hk : k ≤ Fintype.card ι
  · exact single_le_sum
      (f := fun m => orderTotalInfluence g m * z ^ m)
      (fun m _ => mul_nonneg (orderTotalInfluence_nonneg g m) (pow_nonneg hz m))
      (mem_range.2 (Nat.lt_succ_of_le hk))
  · push Not at hk
    rw [orderTotalInfluence_eq_zero_of_card_lt g hk, zero_mul]
    exact derivGenFun_nonneg hz g

/-! ### Theorem 3, Parts 1–2 (Size-`s` DNF bounds) -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Shared size-induction bound for the generating function: if the one-term slack coefficient
`(2⁻¹)^w * ((1 + z)^w - 2)` is uniformly bounded by `M ≥ 0`, then `Φ(1 - φ; z) ≤ (1 + M)^|φ|`. -/
private theorem derivGenFun_dnf_le_one_add_pow_length {z M : ℝ} (hz0 : 0 ≤ z) (hM0 : 0 ≤ M)
    (hstep : ∀ w : ℕ, (2⁻¹ : ℝ) ^ w * ((1 + z) ^ w - 2) ≤ M) (φ : DNF ι) :
    derivGenFun (fun x => 1 - bitVal ℝ (DNF.eval x φ)) z ≤ (1 + M) ^ φ.length := by
  have h1M : 1 ≤ 1 + M := by linarith
  induction hn : φ.length using Nat.strongRecOn generalizing φ with
  | ind s ih =>
    cases φ with
    | nil =>
      subst hn
      have hnil : (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x ([] : DNF ι))) = fun _ => 1 := by
        funext x; simp only [DNF.eval_nil, bitVal_false, sub_zero]
      rw [hnil, derivGenFun_one, List.length_nil, pow_zero]
    | cons t rest =>
      subst hn
      have hrest := ih rest.length (by simp) rest rfl
      by_cases hc : t.consistent = true
      · set rest' := dnfRestrict (termVars t) (t.force (fun _ => false)) rest
        have hlen' : rest'.length ≤ rest.length := length_dnfRestrict_le _ _ rest
        have hrec := derivGenFun_dnf_cons_le hc rest hz0
        have hrest' : derivGenFun (fun x => 1 - bitVal ℝ (DNF.eval x rest')) z ≤
            (1 + M) ^ rest.length :=
          (ih rest'.length (by rw [List.length_cons]; omega) rest' rfl).trans
            (pow_le_pow_right₀ h1M hlen')
        have hmul :
            (2⁻¹ : ℝ) ^ t.width * ((1 + z) ^ t.width - 2) *
              derivGenFun (fun x => 1 - bitVal ℝ (DNF.eval x rest')) z ≤
            M * (1 + M) ^ rest.length :=
          (mul_le_mul_of_nonneg_right (hstep t.width) (derivGenFun_nonneg hz0 _)).trans
            (mul_le_mul_of_nonneg_left hrest' hM0)
        rw [List.length_cons, pow_succ]
        linarith
      · have heq : (fun x => 1 - bitVal ℝ (DNF.eval x (t :: rest))) =
            fun x => 1 - bitVal ℝ (DNF.eval x rest) :=
          funext fun x => by
            simp only [DNF.eval_cons, Bool.eq_false_iff.2 fun h => hc (Term.consistent_of_eval h),
              Bool.false_or]
        rw [heq]
        exact hrest.trans (pow_le_pow_right₀ h1M (Nat.le_succ _))

/-- **Universal generating-function bound for size-`s` DNFs** (Theorem 3, Part 1):
for every real `β > 1` and every DNF `φ`,
`Φ(1 - φ; 2 ^ (1 / β) - 1) ≤ (1 + sizeGenFunSlack β) ^ φ.length`. -/
theorem derivGenFun_dnf_le_of_size {β : ℝ} (hβ : 1 < β) (φ : DNF ι) :
    derivGenFun (fun x => 1 - bitVal ℝ (DNF.eval x φ)) ((2 : ℝ) ^ (1 / β) - 1) ≤
      (1 + sizeGenFunSlack β) ^ φ.length := by
  have hβ0 : 0 < β := by linarith
  have hz0 : 0 ≤ (2 : ℝ) ^ (1 / β) - 1 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / β) := (Real.one_lt_rpow one_lt_two (by positivity)).le
    linarith
  exact derivGenFun_dnf_le_one_add_pow_length hz0 (sizeGenFunSlack_pos hβ).le
    (step_coeff_le_sizeGenFunSlack hβ) φ

/-- **Sharp level-`k` `k`-th order total influence bound for size-`s` DNFs when `1 ≤ k ≤ s`**
(Theorem 3, Part 2a):
`Λ_k(1 - φ) ≤ (log₂(4 s / k) / ln 2) ^ k`. -/
theorem orderTotalInfluence_dnf_le_of_size_ge (φ : DNF ι) {k : ℕ} (hk : 1 ≤ k)
    (hks : k ≤ φ.length) :
    orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤
      (Real.logb 2 (4 * (φ.length : ℝ) / k) / Real.log 2) ^ k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hs0 : (0 : ℝ) < φ.length := Nat.cast_pos.2 (hk.trans hks)
  have hksR : (k : ℝ) ≤ φ.length := Nat.cast_le.2 hks
  have harg : (4 : ℝ) ≤ 4 * (φ.length : ℝ) / k := by
    rw [le_div_iff₀ hk0]
    linarith
  have harg_pos : (0 : ℝ) < 4 * (φ.length : ℝ) / k := by positivity
  set β : ℝ := Real.logb 2 (4 * (φ.length : ℝ) / k)
  have hβ2 : 2 ≤ β := by
    rw [Real.le_logb_iff_rpow_le one_lt_two harg_pos]
    norm_num
    exact harg
  have hβ1 : 1 < β := by linarith
  have hβ0 : 0 < β := by linarith
  have h2β : (2 : ℝ) ^ β = 4 * (φ.length : ℝ) / k :=
    Real.rpow_logb two_pos one_lt_two.ne' harg_pos
  have h2sub : (2 : ℝ) ^ (1 - β) = (k : ℝ) / (2 * (φ.length : ℝ)) := by
    rw [Real.rpow_sub two_pos, Real.rpow_one, h2β]
    field_simp [hk0.ne', hs0.ne']
    ring
  have hsM : (φ.length : ℝ) * sizeGenFunSlack β ≤ (k : ℝ) / (4 * β) := by
    rw [sizeGenFunSlack, h2sub]
    have hhalf := one_sub_inv_rpow_le_half hβ2
    have hcoeff : (φ.length : ℝ) * ((k : ℝ) / (2 * (φ.length : ℝ)) / β) = (k : ℝ) / (2 * β) := by
      field_simp [hs0.ne', hβ0.ne']
    calc (φ.length : ℝ) * ((k : ℝ) / (2 * (φ.length : ℝ)) / β * (1 - 1 / β) ^ (β - 1))
        = (φ.length : ℝ) * ((k : ℝ) / (2 * (φ.length : ℝ)) / β) * (1 - 1 / β) ^ (β - 1) := by
            ring
      _ = (k : ℝ) / (2 * β) * (1 - 1 / β) ^ (β - 1) := by rw [hcoeff]
      _ ≤ (k : ℝ) / (2 * β) * (1 / 2) := mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = (k : ℝ) / (4 * β) := by ring
  set z : ℝ := (2 : ℝ) ^ (1 / β) - 1
  have hz : 0 < z := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (1 / β) := Real.one_lt_rpow one_lt_two (by positivity)
    linarith
  have hgen := derivGenFun_dnf_le_of_size hβ1 φ
  have hextract :=
    orderTotalInfluence_mul_pow_le_derivGenFun (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k hz.le
  have hpow_le : (1 + sizeGenFunSlack β) ^ φ.length ≤ (Real.exp (1 / (4 * β))) ^ k := by
    have hM0 : 0 ≤ sizeGenFunSlack β := (sizeGenFunSlack_pos hβ1).le
    calc (1 + sizeGenFunSlack β) ^ φ.length
        ≤ (Real.exp (sizeGenFunSlack β)) ^ φ.length :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (sizeGenFunSlack β)]) _
      _ = Real.exp ((φ.length : ℝ) * sizeGenFunSlack β) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp ((k : ℝ) / (4 * β)) := Real.exp_le_exp.2 hsM
      _ = Real.exp ((k : ℝ) * (1 / (4 * β))) := by ring_nf
      _ = (Real.exp (1 / (4 * β))) ^ k := Real.exp_natCast_mul _ _
  have hdiv : orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤
      (Real.exp (1 / (4 * β)) / z) ^ k := by
    rw [div_pow, le_div_iff₀ (pow_pos hz k)]
    exact hextract.trans (hgen.trans hpow_le)
  exact hdiv.trans
    (pow_le_pow_left₀ (by positivity) (exp_quarter_div_two_rpow_sub_one_lt hβ0).le k)

/-- **Sharp level-`k` Fourier `L₁` bound for size-`s` DNFs when `1 ≤ k ≤ s`**
(Theorem 3, Part 2a):
`L_{1,k}(1 - φ) ≤ (log₂(4 s / k) / ln 2) ^ k`. -/
theorem fourierLevelL1_dnf_le_of_size_ge (φ : DNF ι) {k : ℕ} (hk : 1 ≤ k)
    (hks : k ≤ φ.length) :
    fourierLevelL1 (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤
      (Real.logb 2 (4 * (φ.length : ℝ) / k) / Real.log 2) ^ k :=
  (fourierLevelL1_le_orderTotalInfluence _ k).trans
    (orderTotalInfluence_dnf_le_of_size_ge φ hk hks)

/-- At `z = 1`, the generating function satisfies `Φ(1 - φ; 1) ≤ 2 ^ φ.length`. -/
theorem derivGenFun_dnf_one_le_two_pow_size (φ : DNF ι) :
    derivGenFun (fun x => 1 - bitVal ℝ (DNF.eval x φ)) 1 ≤ (2 : ℝ) ^ φ.length := by
  have h := derivGenFun_dnf_le_one_add_pow_length (z := 1) (M := 1) zero_le_one zero_le_one
    (fun w => by
      have hmul : (2⁻¹ : ℝ) ^ w * (1 + (1 : ℝ)) ^ w = 1 := by
        rw [← mul_pow]; norm_num
      have hnonneg : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ w * 2 := by positivity
      linarith) φ
  simpa only [show (1 + 1 : ℝ) = 2 by norm_num] using h

/-- **Exponential-in-size `k`-th order total influence bound** (Theorem 3, Part 2b):
for every DNF `φ` and every `k : ℕ`, `Λ_k(1 - φ) ≤ 2 ^ φ.length`. -/
theorem orderTotalInfluence_dnf_le_two_pow_size (φ : DNF ι) (k : ℕ) :
    orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤ (2 : ℝ) ^ φ.length := by
  have h := orderTotalInfluence_mul_pow_le_derivGenFun
    (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k zero_le_one
  rw [one_pow, mul_one] at h
  exact h.trans (derivGenFun_dnf_one_le_two_pow_size φ)

/-- **Exponential-in-size level-`k` Fourier `L₁` bound** (Theorem 3, Part 2b):
for every DNF `φ` and every `k : ℕ`, `L_{1,k}(1 - φ) ≤ 2 ^ φ.length`. -/
theorem fourierLevelL1_dnf_le_two_pow_size (φ : DNF ι) (k : ℕ) :
    fourierLevelL1 (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤ (2 : ℝ) ^ φ.length :=
  (fourierLevelL1_le_orderTotalInfluence _ k).trans
    (orderTotalInfluence_dnf_le_two_pow_size φ k)

/-! ### Level-1 entropy bound and universal size-`s` bounds -/

/-- `Λ_1(1 - f) = I[f] / 2` equals the expected sensitivity of `f` restricted to `f x = true`. -/
private theorem orderTotalInfluence_one_eq_expect_true_sensitivity (f : (ι → Bool) → Bool) :
    orderTotalInfluence (fun x => 1 - bitVal ℝ (f x)) 1 =
      𝔼 x, if f x = true then (#{i : ι | f (update x i (!x i)) ≠ f x} : ℝ) else 0 := by
  rw [orderTotalInfluence_one_complement_bitVal, totalInfluence, sum_div]
  have hcoord (i : ι) :
      influence i (fun x => signVal (f x)) / 2 =
        𝔼 x, if f x = true ∧ f (update x i (!x i)) ≠ f x then (1 : ℝ) else 0 := by
    rw [influence_signVal]
    let e : (ι → Bool) ≃ (ι → Bool) :=
      { toFun := fun x => update x i (!x i)
        invFun := fun x => update x i (!x i)
        left_inv := fun x => by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        right_inv := fun x => by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj] }
    have hsplit (x : ι → Bool) :
        (if f (update x i (!x i)) = f x then (0 : ℝ) else 1) =
          (if f x = true ∧ f (update x i (!x i)) ≠ f x then (1 : ℝ) else 0) +
          (if f x = false ∧ f (update x i (!x i)) ≠ f x then (1 : ℝ) else 0) := by
      cases f x <;> cases f (update x i (!x i)) <;> norm_num
    have hsymm :
        𝔼 x, (if f x = false ∧ f (update x i (!x i)) ≠ f x then (1 : ℝ) else 0) =
          𝔼 x, (if f x = true ∧ f (update x i (!x i)) ≠ f x then (1 : ℝ) else 0) := by
      refine Fintype.expect_equiv e _ _ fun x => ?_
      have hee : update (update x i (!x i)) i (!(update x i (!x i) i)) = x := e.left_inv x
      change (if f x = false ∧ f (update x i (!x i)) ≠ f x then (1 : ℝ) else 0) =
        if f (update x i (!x i)) = true ∧
            f (update (update x i (!x i)) i (!(update x i (!x i) i))) ≠
            f (update x i (!x i)) then (1 : ℝ) else 0
      rw [hee]
      cases f x <;> cases f (update x i (!x i)) <;> norm_num
    simp_rw [hsplit]
    rw [expect_add_distrib, hsymm]
    ring
  simp_rw [hcoord]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  by_cases hx : f x = true
  · rw [ite_eq_left hx]
    have hrew (i : ι) :
        (if f x = true ∧ f (update x i (!x i)) ≠ f x then (1 : ℝ) else 0) =
          if f (update x i (!x i)) ≠ f x then (1 : ℝ) else 0 := by
      simp only [hx, true_and]
    simp_rw [hrew]
    rw [sum_boole]
  · rw [ite_eq_right hx]
    exact sum_eq_zero fun i _ => ite_eq_right fun h => hx h.left

/-- If `x` satisfies a term `t ∈ φ`, then every sensitive coordinate of `φ` at `x` occurs in `t`,
so the sensitivity of `φ` at `x` is at most `t.width`. -/
private theorem card_sensitive_le_term_width {φ : DNF ι} {t : Term ι} (htφ : t ∈ φ)
    {x : ι → Bool} (htx : Term.eval x t = true) :
    #{i : ι | DNF.eval (update x i (!x i)) φ ≠ DNF.eval x φ} ≤ t.width := by
  rw [← card_termVars]
  refine card_le_card fun i hi => ?_
  have hne : DNF.eval (update x i (!x i)) φ ≠ DNF.eval x φ := (mem_filter.1 hi).right
  by_contra hnot
  have hxtrue : DNF.eval x φ = true := (DNF.eval_eq_true_iff x φ).2 ⟨t, htφ, htx⟩
  have hflip_t : Term.eval (update x i (!x i)) t = true := by
    rw [Term.eval_eq_true_iff]
    intro l hl
    have hli : l.fst ≠ i := fun h =>
      hnot (List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, h⟩))
    rw [update_of_ne hli]
    exact (Term.eval_eq_true_iff x t).1 htx l hl
  have hflipt : DNF.eval (update x i (!x i)) φ = true :=
    (DNF.eval_eq_true_iff _ φ).2 ⟨t, htφ, hflip_t⟩
  exact hne (hflipt.trans hxtrue.symm)

/-- Tangent upper bound for the entropy function: for any `u ≥ 0` and `c > 0`,
`-(u * ln u) ≤ c - u - u * ln c`. -/
private theorem neg_mul_log_le_tangent {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) :
    -(u * Real.log u) ≤ c - u - u * Real.log c := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp only [zero_mul, neg_zero, sub_zero]
    exact hc.le
  · have hlog : Real.log (c / u) ≤ c / u - 1 := Real.log_le_sub_one_of_pos (div_pos hc hu_pos)
    rw [Real.log_div hc.ne' hu_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    have hcu : u * (c / u - 1) = c - u := by
      field_simp [hu_pos.ne']
    rw [hcu] at hmul
    linarith

/-- Elementary bound `Real.log 2 ≤ 1`. -/
private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos two_pos]

/-- Concavity / tangent entropy bound: if `s ≥ 1`, `p_j ≥ 0` for `j < s`, and `∑ p_j ≤ 1`, then
`∑ -(p_j * ln p_j) / ln 2 ≤ log₂(2 s) / ln 2`. -/
private theorem sum_neg_mul_log_div_le_logb_div {s : ℕ} (hs : 1 ≤ s) (p : ℕ → ℝ)
    (hp : ∀ j ∈ range s, 0 ≤ p j) (hsum : ∑ j ∈ range s, p j ≤ 1) :
    ∑ j ∈ range s, -(p j * Real.log (p j)) / Real.log 2 ≤
      Real.logb 2 (2 * (s : ℝ)) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  set c : ℝ := (s : ℝ)⁻¹
  have hc : 0 < c := inv_pos.2 hs0
  set μ : ℝ := ∑ j ∈ range s, p j
  have hμ0 : 0 ≤ μ := sum_nonneg hp
  have htan : ∑ j ∈ range s, -(p j * Real.log (p j)) ≤ 1 - μ + μ * Real.log s := by
    calc ∑ j ∈ range s, -(p j * Real.log (p j))
        ≤ ∑ j ∈ range s, (c - p j - p j * Real.log c) :=
          sum_le_sum fun j hj => neg_mul_log_le_tangent (hp j hj) hc
      _ = (∑ _j ∈ range s, c) - (∑ j ∈ range s, p j) - (∑ j ∈ range s, p j) * Real.log c := by
          simp only [sum_sub_distrib, sum_mul]
      _ = (s : ℝ) * (s : ℝ)⁻¹ - μ - μ * (-Real.log s) := by
          rw [sum_const, card_range, nsmul_eq_mul, Real.log_inv]
      _ = 1 - μ + μ * Real.log s := by
          rw [mul_inv_cancel₀ hs0.ne']
          ring
  set B : ℝ := Real.logb 2 (2 * (s : ℝ))
  have hB1 : 1 ≤ B := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
    linarith
  have hBlog : Real.log s ≤ B := by
    simp only [B, Real.logb]
    rw [le_div_iff₀ hlog2]
    have hlogs_nn : 0 ≤ Real.log s := Real.log_nonneg hs1
    have hlogs_le : Real.log s ≤ Real.log (2 * (s : ℝ)) :=
      Real.log_le_log hs0 (by linarith)
    nlinarith [log_two_le_one]
  have hlin : 1 - μ + μ * Real.log s ≤ B := by
    nlinarith
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (htan.trans hlin) hlog2.le

private theorem firstTermPart_disjoint_and_biUnion (φ : DNF ι) :
    let part : ℕ → Finset (ι → Bool) := fun j =>
      univ.filter fun x => Term.eval x (φ.getD j []) = true ∧ DNF.eval x (φ.take j) = false
    Set.PairwiseDisjoint (↑(range φ.length) : Set ℕ) part ∧
      (univ.filter fun x : ι → Bool => DNF.eval x φ = true) = (range φ.length).biUnion part := by
  intro part
  have hgetD {k : ℕ} (hk : k < φ.length) : φ.getD k [] = φ[k]'hk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  refine ⟨?_, ?_⟩
  · have hlt {a b : ℕ} (ha : a < φ.length) (hab : a < b) {x : ι → Bool}
        (hxa : x ∈ part a) (hxb : x ∈ part b) : False := by
      have ha_take : a < (φ.take b).length := by rw [List.length_take]; exact lt_min hab ha
      have hmem : φ.getD a [] ∈ φ.take b := by
        rw [hgetD ha, ← List.getElem_take (h := ha_take)]; exact List.getElem_mem ha_take
      have htrue : DNF.eval x (φ.take b) = true :=
        (DNF.eval_eq_true_iff x _).2 ⟨_, hmem, (mem_filter.1 hxa).2.1⟩
      have hfalse : DNF.eval x (φ.take b) = false := (mem_filter.1 hxb).2.2
      rw [htrue] at hfalse; exact Bool.noConfusion hfalse
    intro j₁ hj₁ j₂ hj₂ hne
    rw [mem_coe, mem_range] at hj₁ hj₂
    exact Finset.disjoint_left.2 fun x hx₁ hx₂ =>
      (lt_or_gt_of_ne hne).elim (fun h => hlt hj₁ h hx₁ hx₂) (fun h => hlt hj₂ h hx₂ hx₁)
  · ext x
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, part]
    constructor
    · intro hx
      obtain ⟨t, htφ, htx⟩ := (DNF.eval_eq_true_iff x φ).1 hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 htφ
      have hex : ∃ j, j < φ.length ∧ Term.eval x (φ.getD j []) = true := ⟨i, hi, by rwa [hgetD hi]⟩
      classical
      let j₀ := Nat.find hex
      have hj₀ := Nat.find_spec hex
      refine ⟨j₀, hj₀.1, hj₀.2, Bool.eq_false_iff.2 fun htake => ?_⟩
      obtain ⟨u, hu, hux⟩ := (DNF.eval_eq_true_iff x _).1 htake
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hu
      rw [List.length_take] at hm
      have hml := (lt_min_iff.1 hm).2
      rw [List.getElem_take, ← hgetD hml] at hux
      exact Nat.find_min hex (lt_min_iff.1 hm).1 ⟨hml, hux⟩
    · rintro ⟨j, hj, htx, _⟩
      exact (DNF.eval_eq_true_iff x φ).2 ⟨_, by rw [hgetD hj]; exact List.getElem_mem hj, htx⟩

private theorem prob_mul_width_le_neg_mul_log_div {p : ℝ} (hp : 0 ≤ p) {w : ℕ}
    (hle : p * (2 : ℝ) ^ w ≤ 1) :
    p * (w : ℝ) ≤ -(p * Real.log p) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  · have hlog : Real.log (p * (2 : ℝ) ^ w) ≤ 0 :=
      (Real.log_le_log (by positivity) hle).trans_eq Real.log_one
    rw [Real.log_mul hp_pos.ne' (by positivity), Real.log_pow] at hlog
    have hw_le : (w : ℝ) ≤ -Real.log p / Real.log 2 := (le_div_iff₀ hlog2).2 (by linarith)
    calc p * (w : ℝ) ≤ p * (-Real.log p / Real.log 2) := mul_le_mul_of_nonneg_left hw_le hp_pos.le
      _ = -(p * Real.log p) / Real.log 2 := by ring

/-- **Level-1 entropy bound for size-`s` DNFs** (`s ≥ 2`):
`Λ_1(1 - φ) = I[φ] / 2 ≤ log₂(2 s) / ln 2`. -/
theorem orderTotalInfluence_dnf_one_le_entropy (φ : DNF ι) (hs : 2 ≤ φ.length) :
    orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x φ)) 1 ≤
      Real.logb 2 (2 * (φ.length : ℝ)) / Real.log 2 := by
  obtain ⟨hdisj, hunion⟩ := firstTermPart_disjoint_and_biUnion φ
  let part : ℕ → Finset (ι → Bool) := fun j =>
    univ.filter fun x => Term.eval x (φ.getD j []) = true ∧ DNF.eval x (φ.take j) = false
  set N : ℝ := (2 : ℝ) ^ Fintype.card ι
  have hN_pos : 0 < N := by positivity
  have hcard_univ : (#(univ : Finset (ι → Bool)) : ℝ) = N := by
    simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, N]
  let p : ℕ → ℝ := fun j => (#(part j) : ℝ) / N
  have hp_nn : ∀ j ∈ range φ.length, 0 ≤ p j := fun j _ => by positivity
  have hp_sum : ∑ j ∈ range φ.length, p j ≤ 1 := by
    simp only [p]
    rw [← sum_div, div_le_one hN_pos, ← Nat.cast_sum, ← card_biUnion hdisj, ← hunion, ← hcard_univ]
    exact_mod_cast card_le_univ _
  have hp_width (j : ℕ) (hj : j ∈ range φ.length) :
      p j * ((φ.getD j []).width : ℝ) ≤ -(p j * Real.log (p j)) / Real.log 2 := by
    set t := φ.getD j []
    refine prob_mul_width_le_neg_mul_log_div (hp_nn j hj) ?_
    have hsub : part j ⊆ univ.filter fun x : ι → Bool => Term.eval x t = true :=
      fun x hx => mem_filter.2 ⟨mem_univ x, (mem_filter.1 hx).2.1⟩
    have hcard_le : (#(part j) : ℝ) ≤ (2 : ℝ) ^ (Fintype.card ι - t.width) := by
      exact_mod_cast (card_le_card hsub).trans (Term.card_filter_eval_le t)
    simp only [p]
    rw [div_mul_eq_mul_div, div_le_one hN_pos]
    calc (#(part j) : ℝ) * (2 : ℝ) ^ t.width
        ≤ (2 : ℝ) ^ (Fintype.card ι - t.width) * (2 : ℝ) ^ t.width :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = N := by
          rw [← pow_add, Nat.sub_add_cancel (show t.width ≤ Fintype.card ι from card_le_univ _)]
  have hexp_le :
      orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x φ)) 1 ≤
        ∑ j ∈ range φ.length, p j * ((φ.getD j []).width : ℝ) := by
    rw [orderTotalInfluence_one_eq_expect_true_sensitivity, expect_eq_sum_div_card, hcard_univ,
      ← sum_filter, hunion, sum_biUnion hdisj, sum_div]
    refine sum_le_sum fun j hj => ?_
    have hjlt : j < φ.length := mem_range.1 hj
    have hmem : φ.getD j [] ∈ φ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
      exact List.getElem_mem hjlt
    have hpart_le :
        ∑ x ∈ part j, (#{i : ι | DNF.eval (update x i (!x i)) φ ≠ DNF.eval x φ} : ℝ) ≤
          (#(part j) : ℝ) * ((φ.getD j []).width : ℝ) := by
      calc ∑ x ∈ part j, (#{i : ι | DNF.eval (update x i (!x i)) φ ≠ DNF.eval x φ} : ℝ)
          ≤ ∑ _x ∈ part j, ((φ.getD j []).width : ℝ) := sum_le_sum fun x hx =>
            Nat.cast_le.2 (card_sensitive_le_term_width hmem (mem_filter.1 hx).2.1)
        _ = (#(part j) : ℝ) * ((φ.getD j []).width : ℝ) := by rw [sum_const, nsmul_eq_mul]
    exact (div_le_div_of_nonneg_right hpart_le hN_pos.le).trans_eq (by
      simp only [p, div_mul_eq_mul_div])
  exact hexp_le.trans ((sum_le_sum hp_width).trans
    (sum_neg_mul_log_div_le_logb_div (by omega) p hp_nn hp_sum))

/-- A single-term DNF satisfies `Λ_k(1 - [t]) ≤ 1` for every `k ≥ 1`. -/
private theorem orderTotalInfluence_dnf_singleton_le_one (t : Term ι) {k : ℕ} (hk : 1 ≤ k) :
    orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x [t])) k ≤ 1 := by
  have hconst_le (m : ℕ) : orderTotalInfluence (fun _ : ι → Bool => (1 : ℝ)) m ≤ 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [orderTotalInfluence_zero_of_nonneg (fun _ => zero_le_one), expect_const univ_nonempty]
    · rw [← biasedOrderTotalInfluence_one_half, biasedOrderTotalInfluence_const 1 hm]
      exact zero_le_one
  have hconst_zero : orderTotalInfluence (fun _ : ι → Bool => (1 : ℝ)) k = 0 := by
    rw [← biasedOrderTotalInfluence_one_half, biasedOrderTotalInfluence_const 1 hk]
  by_cases hc : t.consistent = true
  · have hrec := orderTotalInfluence_dnf_cons_le hc ([] : DNF ι) k
    have hnil : (fun x : ι → Bool => 1 - bitVal ℝ (DNF.eval x ([] : DNF ι))) = fun _ => 1 := by
      funext x
      simp only [DNF.eval_nil, bitVal_false, sub_zero]
    have hrest_nil : dnfRestrict (termVars t) (t.force (fun _ => false)) ([] : DNF ι) = [] := rfl
    rw [hrest_nil, hnil, hconst_zero, mul_zero, sub_zero, zero_add] at hrec
    have hsum_le :
        ∑ a ∈ Icc 1 (min t.width k),
          (Nat.choose t.width a : ℝ) * orderTotalInfluence (fun _ : ι → Bool => (1 : ℝ)) (k - a) ≤
        (2 : ℝ) ^ t.width := by
      calc ∑ a ∈ Icc 1 (min t.width k),
            (Nat.choose t.width a : ℝ) *
              orderTotalInfluence (fun _ : ι → Bool => (1 : ℝ)) (k - a)
          ≤ ∑ a ∈ Icc 1 (min t.width k), (Nat.choose t.width a : ℝ) :=
            sum_le_sum fun a _ => by
              have hle := hconst_le (k - a)
              nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose t.width a)]
        _ ≤ ∑ a ∈ range (t.width + 1), (Nat.choose t.width a : ℝ) :=
            sum_le_sum_of_subset_of_nonneg
              (fun a ha => mem_range.2 (Nat.lt_succ_of_le
                ((mem_Icc.1 ha).right.trans (min_le_left _ _))))
              fun _ _ _ => Nat.cast_nonneg _
        _ = (2 : ℝ) ^ t.width := by
            rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    calc orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x [t])) k
        ≤ (2⁻¹ : ℝ) ^ t.width * (2 : ℝ) ^ t.width :=
          hrec.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  · have ht_false (x : ι → Bool) : Term.eval x t = false :=
      Bool.eq_false_iff.2 fun h => hc (Term.consistent_of_eval h)
    have heq : (fun x => 1 - bitVal ℝ (DNF.eval x [t])) = fun _ => 1 := by
      funext x
      simp only [DNF.eval_cons, DNF.eval_nil, ht_false x, Bool.false_or, bitVal_false, sub_zero]
    rw [heq, hconst_zero]
    exact zero_le_one

/-- **Universal sharp level-`k` `k`-th order total influence bound for size-`s` DNFs**
(Theorem 3, Part 2): for all `φ` with `1 ≤ φ.length` and all `1 ≤ k`,
`Λ_k(1 - φ) ≤ (log₂(2 s) / ln 2) ^ k`. -/
theorem orderTotalInfluence_dnf_le_log_two_mul_size (φ : DNF ι) {k : ℕ}
    (hs : 1 ≤ φ.length) (hk : 1 ≤ k) :
    orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤
      (Real.logb 2 (2 * (φ.length : ℝ)) / Real.log 2) ^ k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases Nat.eq_or_lt_of_le hs with hs1 | hs2
  · obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hs1.symm
    have hbase : (1 : ℝ) ≤ Real.logb 2 (2 * (([t] : DNF ι).length : ℝ)) / Real.log 2 := by
      rw [List.length_singleton, Nat.cast_one, mul_one, Real.logb_self_eq_one one_lt_two,
        one_le_div hlog2]
      exact log_two_le_one
    calc orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x [t])) k
        ≤ 1 := orderTotalInfluence_dnf_singleton_le_one t hk
      _ = (1 : ℝ) ^ k := (one_pow k).symm
      _ ≤ (Real.logb 2 (2 * (([t] : DNF ι).length : ℝ)) / Real.log 2) ^ k :=
          pow_le_pow_left₀ zero_le_one hbase k
  · rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · simpa only [pow_one] using orderTotalInfluence_dnf_one_le_entropy φ hs2
    · by_cases hks : k ≤ φ.length
      · refine (orderTotalInfluence_dnf_le_of_size_ge φ hk hks).trans ?_
        have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
        have hs0 : (0 : ℝ) < φ.length := Nat.cast_pos.2 hs
        have harg_pos : (0 : ℝ) < 4 * (φ.length : ℝ) / k := by positivity
        have harg_le : 4 * (φ.length : ℝ) / k ≤ 2 * (φ.length : ℝ) := by
          rw [div_le_iff₀ hk0]
          have hk2R : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk2
          nlinarith
        have hlog_nn : 0 ≤ Real.logb 2 (4 * (φ.length : ℝ) / k) := by
          rw [Real.logb_nonneg_iff one_lt_two harg_pos, le_div_iff₀ hk0]
          have hksR : (k : ℝ) ≤ φ.length := Nat.cast_le.2 hks
          linarith
        have hlog_le :
            Real.logb 2 (4 * (φ.length : ℝ) / k) ≤ Real.logb 2 (2 * (φ.length : ℝ)) :=
          Real.logb_le_logb_of_le one_lt_two harg_pos harg_le
        exact pow_le_pow_left₀ (div_nonneg hlog_nn hlog2.le)
          (div_le_div_of_nonneg_right hlog_le hlog2.le) k
      · push Not at hks
        have hbase : (2 : ℝ) ≤ Real.logb 2 (2 * (φ.length : ℝ)) / Real.log 2 := by
          have hs2R : (2 : ℝ) ≤ φ.length := Nat.ofNat_le_cast.2 hs2
          have hlog4 : (2 : ℝ) ≤ Real.logb 2 (2 * (φ.length : ℝ)) := by
            rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
            norm_num
            linarith
          rw [le_div_iff₀ hlog2]
          nlinarith [log_two_le_one]
        calc orderTotalInfluence (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k
            ≤ (2 : ℝ) ^ φ.length := orderTotalInfluence_dnf_le_two_pow_size φ k
          _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hks.le
          _ ≤ (Real.logb 2 (2 * (φ.length : ℝ)) / Real.log 2) ^ k :=
              pow_le_pow_left₀ zero_le_two hbase k

/-- **Universal sharp level-`k` Fourier `L₁` bound for size-`s` DNFs** (Theorem 3, Part 2):
for all `φ` with `1 ≤ φ.length` and all `1 ≤ k`,
`L_{1,k}(1 - φ) ≤ (log₂(2 s) / ln 2) ^ k`. -/
theorem fourierLevelL1_dnf_le_log_two_mul_size (φ : DNF ι) {k : ℕ}
    (hs : 1 ≤ φ.length) (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => 1 - bitVal ℝ (DNF.eval x φ)) k ≤
      (Real.logb 2 (2 * (φ.length : ℝ)) / Real.log 2) ^ k :=
  (fourierLevelL1_le_orderTotalInfluence _ k).trans
    (orderTotalInfluence_dnf_le_log_two_mul_size φ hs hk)

/-- **`±1`-valued universal sharp level-`k` Fourier `L₁` bound for size-`s` DNFs**
(Theorem 3, Part 2): for all `φ` with `1 ≤ φ.length` and all `1 ≤ k`,
`L_{1,k}(signVal ∘ φ) ≤ 2 · (log₂(2 s) / ln 2) ^ k`. -/
theorem fourierLevelL1_signVal_dnf_le_two_mul_log_two_mul_size (φ : DNF ι) {k : ℕ}
    (hs : 1 ≤ φ.length) (hk : 1 ≤ k) :
    fourierLevelL1 (fun x => signVal (DNF.eval x φ)) k ≤
      2 * (Real.logb 2 (2 * (φ.length : ℝ)) / Real.log 2) ^ k := by
  rw [fourierLevelL1_signVal_eq_two_mul_bitVal _ hk,
    ← fourierLevelL1_one_sub (fun x => bitVal ℝ (DNF.eval x φ)) hk]
  exact mul_le_mul_of_nonneg_left (fourierLevelL1_dnf_le_log_two_mul_size φ hs hk) zero_le_two

end Cslib.BitString
