/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gevrey Derivative Bounds for Smooth Transition Functions and Logarithmic Ratios

This module establishes explicit Gevrey-type higher-derivative estimates for the flat cutoff glue
`expNegInvGlue`, the standard smooth step function `Real.smoothTransition`, and bivariate
logarithmic ratios `(u, v) ↦ σ (Real.log u - Real.log v)` on `(0, ∞) × (0, ∞)`.

## Main definitions

* `Cslib.Analysis.Calculus.logDerivCoeff`: coefficients `c_{n,j}` in the
  Faà di Bruno expansion `(d^n / dx^n) φ(log x) = x^{-n} ∑_{j=0}^n c_{n,j} φ^{(j)}(log x)`.
* `Cslib.Analysis.Calculus.rDeriv`: mixed partial derivative
  `∂_u^n ∂_v^m σ(log u - log v)`.

## Main results

* `Cslib.Analysis.Calculus.abs_iteratedDeriv_expNegInvGlue_le`:
  `|iteratedDeriv n expNegInvGlue x| ≤ (2 * max n 1) ^ (3 * n)`.
* `Cslib.Analysis.Calculus.abs_iteratedDeriv_smoothTransition_le`:
  `|iteratedDeriv n Real.smoothTransition x| ≤ (16 * exp 2 * max n 1) ^ (4 * n)`.
* `Cslib.Analysis.Calculus.iteratedDeriv_comp_log`:
  closed-form derivative expansion for `φ ∘ Real.log` on `(0, ∞)`.
* `Cslib.Analysis.Calculus.abs_rDeriv_le`:
  mixed derivative bound for `σ(log u - log v)` from a 1D Gevrey-4 derivative bound on `σ`.
-/

public section

namespace Cslib.Analysis.Calculus

open Polynomial Real Filter Set
open scoped BigOperators Topology Nat

/-! ### Gevrey Derivative Bounds for `expNegInvGlue` and `Real.smoothTransition` -/

private noncomputable def expNegInvGluePoly : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => Polynomial.X ^ 2 * (expNegInvGluePoly k - Polynomial.derivative (expNegInvGluePoly k))

private theorem iteratedDeriv_expNegInvGlue (n : ℕ) (x : ℝ) :
    iteratedDeriv n expNegInvGlue x = (expNegInvGluePoly n).eval x⁻¹ * expNegInvGlue x := by
  induction n generalizing x with
  | zero => simp [expNegInvGluePoly]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n expNegInvGlue =
        fun y ↦ (expNegInvGluePoly n).eval y⁻¹ * expNegInvGlue y := funext ih
    rw [hfun]
    exact (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (expNegInvGluePoly n) x).deriv

private theorem natDegree_expNegInvGluePoly_le (k : ℕ) :
    (expNegInvGluePoly k).natDegree ≤ 2 * k := by
  induction k with
  | zero => simp [expNegInvGluePoly]
  | succ k ih =>
    rw [expNegInvGluePoly]
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X_pow]
    have hd : (expNegInvGluePoly k - Polynomial.derivative (expNegInvGluePoly k)).natDegree ≤
        2 * k :=
      (natDegree_sub_le _ _).trans (max_le ih ((natDegree_derivative_le _).trans
        ((Nat.sub_le _ _).trans ih)))
    omega

private noncomputable def polyL1 (P : ℝ[X]) : ℝ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|

private theorem polyL1_nonneg (P : ℝ[X]) : 0 ≤ polyL1 P :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem abs_eval_le_polyL1 (P : ℝ[X]) (t : ℝ) :
    |P.eval t| ≤ polyL1 P * (max 1 |t|) ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, polyL1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [abs_mul, abs_pow]
  have h1 : 1 ≤ max (1 : ℝ) |t| := le_max_left _ _
  have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hpow : |t| ^ i ≤ (max 1 |t|) ^ P.natDegree :=
    (pow_le_pow_left₀ (abs_nonneg t) (le_max_right _ _) i).trans
      (pow_le_pow_right₀ h1 hi_le)
  exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

private theorem polyL1_X_sq_mul_le (Q : ℝ[X]) : polyL1 (Polynomial.X ^ 2 * Q) ≤ polyL1 Q := by
  rw [polyL1, polyL1]
  have hcongr : ∀ i ∈ Finset.range ((Polynomial.X ^ 2 * Q).natDegree + 1),
      |(Polynomial.X ^ 2 * Q).coeff i| =
        if 2 ≤ i then |Q.coeff (i - 2)| else 0 := fun i _ ↦ by
    by_cases h2 : 2 ≤ i
    · have hi : i = (i - 2) + 2 := by omega
      conv_lhs => rw [hi]
      rw [Polynomial.coeff_X_pow_mul]
      simp [h2]
    · simp only [h2, ↓reduceIte]
      have hlt : i < 2 := Nat.lt_of_not_le h2
      rw [Polynomial.coeff_X_pow_mul']
      simp [hlt]
  rw [Finset.sum_congr rfl hcongr]
  have hdeg : (Polynomial.X ^ 2 * Q).natDegree ≤ 2 + Q.natDegree := by
    refine natDegree_mul_le.trans ?_; rw [natDegree_X_pow]
  let S := Finset.range (2 + Q.natDegree + 1)
  have hsub : Finset.range ((Polynomial.X ^ 2 * Q).natDegree + 1) ⊆ S :=
    Finset.range_mono (by omega)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
    split_ifs <;> positivity).trans ?_
  have hbi : ∑ i ∈ S, (if 2 ≤ i then |Q.coeff (i - 2)| else 0) =
      ∑ j ∈ Finset.range (Q.natDegree + 1), |Q.coeff j| := by
    have hsplit : ∑ i ∈ S, (if 2 ≤ i then |Q.coeff (i - 2)| else 0) =
        ∑ i ∈ S.filter (2 ≤ ·), |Q.coeff (i - 2)| := by
      rw [Finset.sum_filter]
    rw [hsplit]
    refine Finset.sum_bij (fun i _ ↦ i - 2)
      (fun i hi ↦ Finset.mem_range.2 (by
        have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1; omega))
      (fun i₁ h₁ i₂ h₂ he ↦ by
        have h1 := (Finset.mem_filter.1 h₁).2
        have h2 := (Finset.mem_filter.1 h₂).2
        omega)
      (fun j hj ↦ ⟨j + 2, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
        have hj' := Finset.mem_range.1 hj; omega), by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  exact hbi.le

private theorem polyL1_sub_le (P Q : ℝ[X]) : polyL1 (P - Q) ≤ polyL1 P + polyL1 Q := by
  let N := max P.natDegree Q.natDegree + 1
  have hsub0 : Finset.range ((P - Q).natDegree + 1) ⊆ Finset.range N :=
    Finset.range_mono (Nat.add_le_add_right (natDegree_sub_le P Q) 1)
  have hsub1 : Finset.range (P.natDegree + 1) ⊆ Finset.range N :=
    Finset.range_mono (Nat.add_le_add_right (le_max_left _ _) 1)
  have hsub2 : Finset.range (Q.natDegree + 1) ⊆ Finset.range N :=
    Finset.range_mono (Nat.add_le_add_right (le_max_right _ _) 1)
  calc
    polyL1 (P - Q)
      ≤ ∑ i ∈ Finset.range N, |(P - Q).coeff i| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun _ _ _ ↦ abs_nonneg _
    _ ≤ ∑ i ∈ Finset.range N, (|P.coeff i| + |Q.coeff i|) :=
          Finset.sum_le_sum fun i _ ↦ by rw [Polynomial.coeff_sub]; exact abs_sub _ _
    _ = (∑ i ∈ Finset.range N, |P.coeff i|) + ∑ i ∈ Finset.range N, |Q.coeff i| :=
          Finset.sum_add_distrib
    _ = polyL1 P + polyL1 Q := by
          congr 1 <;> refine (Finset.sum_subset ‹_› fun i hi hni ↦ ?_).symm <;>
            simp only [Finset.mem_range, not_lt] at hni <;>
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hni, abs_zero]

private theorem polyL1_derivative_le (P : ℝ[X]) :
    polyL1 (Polynomial.derivative P) ≤ (P.natDegree : ℝ) * polyL1 P := by
  rw [polyL1, polyL1, Finset.mul_sum]
  have hbi : ∀ i ∈ Finset.range ((Polynomial.derivative P).natDegree + 1),
      |(Polynomial.derivative P).coeff i| ≤
        if i + 1 < P.natDegree + 1 then (P.natDegree : ℝ) * |P.coeff (i + 1)| else 0 := by
    intro i _
    rw [Polynomial.coeff_derivative, abs_mul]
    by_cases hlt : i + 1 < P.natDegree + 1
    · simp only [hlt, ↓reduceIte]
      have hle : |(i : ℝ) + 1| ≤ P.natDegree := by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast (by omega : i + 1 ≤ P.natDegree)
      calc
        |P.coeff (i + 1)| * |(i : ℝ) + 1| = |(i : ℝ) + 1| * |P.coeff (i + 1)| := mul_comm _ _
        _ ≤ (P.natDegree : ℝ) * |P.coeff (i + 1)| :=
          mul_le_mul_of_nonneg_right (by simpa [Nat.cast_add, Nat.cast_one] using hle)
            (abs_nonneg _)
    · simp only [hlt, ↓reduceIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), abs_zero, zero_mul]
  refine (Finset.sum_le_sum hbi).trans ?_
  have hsub : Finset.range ((Polynomial.derivative P).natDegree + 1) ⊆
      Finset.range (P.natDegree + 1) :=
    Finset.range_mono (by have := natDegree_derivative_le P; omega)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
    split_ifs <;> positivity).trans ?_
  calc
    ∑ i ∈ Finset.range (P.natDegree + 1),
        (if i + 1 < P.natDegree + 1 then (P.natDegree : ℝ) * |P.coeff (i + 1)| else 0)
      ≤ ∑ i ∈ Finset.range P.natDegree, (P.natDegree : ℝ) * |P.coeff (i + 1)| := by
          rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
          · simp [h0]
          · rw [Finset.sum_range_succ]
            simp only [lt_self_iff_false, ↓reduceIte, add_zero]
            refine (Finset.sum_congr rfl fun i hi ↦ ?_).le
            have hi' := Finset.mem_range.1 hi
            simp [show i + 1 < P.natDegree + 1 by omega]
    _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), (P.natDegree : ℝ) * |P.coeff j| := by
          rw [Finset.sum_range_succ']
          linarith [mul_nonneg (Nat.cast_nonneg P.natDegree) (abs_nonneg (P.coeff 0))]

private theorem polyL1_expNegInvGluePoly_le (k : ℕ) :
    polyL1 (expNegInvGluePoly k) ≤ (2 * max (k : ℝ) 1) ^ k := by
  induction k with
  | zero => simp [expNegInvGluePoly, polyL1]
  | succ k ih =>
    have hk_le : (2 * max (k : ℝ) 1) ^ k ≤ (2 * max ((k + 1 : ℕ) : ℝ) 1) ^ k := by
      refine pow_le_pow_left₀ (by positivity) ?_ k
      refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) (by norm_num)
      exact_mod_cast Nat.le_succ k
    have hcoeff : 1 + 2 * (k : ℝ) ≤ 2 * max ((k + 1 : ℕ) : ℝ) 1 := by
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ max ((k + 1 : ℕ) : ℝ) 1 := le_max_left _ _
      push_cast at h1 ⊢
      linarith
    have hstep1 : polyL1 (expNegInvGluePoly (k + 1)) ≤
        polyL1 (expNegInvGluePoly k) +
          ((expNegInvGluePoly k).natDegree : ℝ) * polyL1 (expNegInvGluePoly k) := by
      calc
        polyL1 (expNegInvGluePoly (k + 1))
          = polyL1 (Polynomial.X ^ 2 *
              (expNegInvGluePoly k - Polynomial.derivative (expNegInvGluePoly k))) := rfl
        _ ≤ polyL1 (expNegInvGluePoly k - Polynomial.derivative (expNegInvGluePoly k)) :=
            polyL1_X_sq_mul_le _
        _ ≤ polyL1 (expNegInvGluePoly k) + polyL1 (Polynomial.derivative (expNegInvGluePoly k)) :=
            polyL1_sub_le _ _
        _ ≤ polyL1 (expNegInvGluePoly k) +
              ((expNegInvGluePoly k).natDegree : ℝ) * polyL1 (expNegInvGluePoly k) :=
            add_le_add (le_refl _) (polyL1_derivative_le _)
    have hdeg : ((expNegInvGluePoly k).natDegree : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast natDegree_expNegInvGluePoly_le k
    have hstep2 : (1 + ((expNegInvGluePoly k).natDegree : ℝ)) * polyL1 (expNegInvGluePoly k) ≤
        (1 + 2 * (k : ℝ)) * (2 * max (k : ℝ) 1) ^ k :=
      mul_le_mul (by linarith) ih (polyL1_nonneg _) (by positivity)
    calc
      polyL1 (expNegInvGluePoly (k + 1))
        ≤ (1 + ((expNegInvGluePoly k).natDegree : ℝ)) * polyL1 (expNegInvGluePoly k) := by
            linarith
      _ ≤ (1 + 2 * (k : ℝ)) * (2 * max (k : ℝ) 1) ^ k := hstep2
      _ ≤ (2 * max ((k + 1 : ℕ) : ℝ) 1) * (2 * max ((k + 1 : ℕ) : ℝ) 1) ^ k :=
            mul_le_mul hcoeff hk_le (by positivity) (by positivity)
      _ = (2 * max ((k + 1 : ℕ) : ℝ) 1) ^ (k + 1) := by rw [pow_succ']

/-- Explicit Gevrey derivative bound on `expNegInvGlue`:
`|iteratedDeriv n expNegInvGlue x| ≤ (2 * max n 1) ^ (3 * n)` for all `n` and `x`. -/
theorem abs_iteratedDeriv_expNegInvGlue_le (n : ℕ) (x : ℝ) :
    |iteratedDeriv n expNegInvGlue x| ≤ (2 * max (n : ℝ) 1) ^ (3 * n) := by
  rw [iteratedDeriv_expNegInvGlue]
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx, mul_zero, abs_zero]
    positivity
  rw [abs_mul, abs_of_nonneg (expNegInvGlue.nonneg x)]
  have hexp_eq : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.2 hx]
  rw [hexp_eq]
  have h1 := abs_eval_le_polyL1 (expNegInvGluePoly n) x⁻¹
  have hL1 := polyL1_expNegInvGluePoly_le n
  have hdeg := natDegree_expNegInvGluePoly_le n
  have hmax : (max 1 |x⁻¹|) ^ (expNegInvGluePoly n).natDegree ≤ (max 1 x⁻¹) ^ (2 * n) := by
    rw [abs_of_pos (inv_pos.2 hx)]
    exact pow_le_pow_right₀ (le_max_left _ _) hdeg
  have htail : (max 1 x⁻¹) ^ (2 * n) * Real.exp (-x⁻¹) ≤ (2 * max (n : ℝ) 1) ^ (2 * n) := by
    rcases le_or_gt x⁻¹ 1 with hxinv | hxinv
    · rw [max_eq_left hxinv, one_pow, one_mul, Real.exp_neg]
      have hexp1 : (1 : ℝ) ≤ Real.exp x⁻¹ := Real.one_le_exp (inv_nonneg.2 hx.le)
      refine (inv_le_one_of_one_le₀ hexp1).trans ?_
      exact one_le_pow₀ (by linarith [le_max_right (n : ℝ) 1])
    · rw [max_eq_right hxinv.le]
      have hdiv := Real.pow_div_factorial_le_exp x⁻¹ (inv_nonneg.2 hx.le) (2 * n)
      have hmul : x⁻¹ ^ (2 * n) * Real.exp (-x⁻¹) ≤ ((2 * n)! : ℝ) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have hfac_pos : (0 : ℝ) < ((2 * n)! : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
        have h1' := mul_le_mul_of_nonneg_right hdiv hfac_pos.le
        rw [div_mul_cancel₀ _ hfac_pos.ne'] at h1'
        exact h1'.trans_eq (mul_comm _ _)
      have hfac_le : ((2 * n)! : ℝ) ≤ (2 * max (n : ℝ) 1) ^ (2 * n) := by
        have hnat : (2 * n)! ≤ (2 * max n 1) ^ (2 * n) := by
          refine (Nat.factorial_le_pow (2 * n)).trans ?_
          exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (le_max_left n 1)) _
        have hcast : ((2 * n)! : ℝ) ≤ (2 * ((max n 1 : ℕ) : ℝ)) ^ (2 * n) := by
          exact_mod_cast hnat
        refine hcast.trans_eq ?_
        congr 1; simp [Nat.cast_max]
      exact hmul.trans hfac_le
  calc
    |(expNegInvGluePoly n).eval x⁻¹| * Real.exp (-x⁻¹)
      ≤ (polyL1 (expNegInvGluePoly n) * (max 1 |x⁻¹|) ^ (expNegInvGluePoly n).natDegree) *
          Real.exp (-x⁻¹) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ ((2 * max (n : ℝ) 1) ^ n * (max 1 x⁻¹) ^ (2 * n)) * Real.exp (-x⁻¹) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hL1 hmax (by positivity) (by positivity))
            (Real.exp_pos _).le
    _ = (2 * max (n : ℝ) 1) ^ n * ((max 1 x⁻¹) ^ (2 * n) * Real.exp (-x⁻¹)) := by ring
    _ ≤ (2 * max (n : ℝ) 1) ^ n * (2 * max (n : ℝ) 1) ^ (2 * n) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (2 * max (n : ℝ) 1) ^ (3 * n) := by
          rw [← pow_add, show n + 2 * n = 3 * n by ring]

private noncomputable def smoothDenom (x : ℝ) : ℝ := expNegInvGlue x + expNegInvGlue (1 - x)

private theorem smoothDenom_ge (x : ℝ) : Real.exp (-2) ≤ smoothDenom x := by
  have hval : expNegInvGlue (1 / 2 : ℝ) = Real.exp (-2) := by
    simp [expNegInvGlue]
  dsimp [smoothDenom]
  rcases le_or_gt (1 / 2 : ℝ) x with hx | hx
  · calc
      Real.exp (-2) = expNegInvGlue (1 / 2) := hval.symm
      _ ≤ expNegInvGlue x := expNegInvGlue.monotone hx
      _ ≤ expNegInvGlue x + expNegInvGlue (1 - x) :=
          le_add_of_nonneg_right (expNegInvGlue.nonneg _)
  · calc
      Real.exp (-2) = expNegInvGlue (1 / 2) := hval.symm
      _ ≤ expNegInvGlue (1 - x) := expNegInvGlue.monotone (by linarith)
      _ ≤ expNegInvGlue x + expNegInvGlue (1 - x) :=
          le_add_of_nonneg_left (expNegInvGlue.nonneg _)

private theorem abs_iteratedDeriv_smoothDenom_le (m : ℕ) (x : ℝ) :
    |iteratedDeriv m smoothDenom x| ≤ 2 * (2 * max (m : ℝ) 1) ^ (3 * m) := by
  have hf1 : ContDiff ℝ (⊤ : ℕ∞) expNegInvGlue := expNegInvGlue.contDiff
  have hf2 : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ expNegInvGlue (1 - t)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have hadd : iteratedDeriv m smoothDenom x =
      iteratedDeriv m expNegInvGlue x + iteratedDeriv m (fun t ↦ expNegInvGlue (1 - t)) x :=
    iteratedDeriv_fun_add (hf1.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
      (hf2.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  have hcomp : iteratedDeriv m (fun t ↦ expNegInvGlue (1 - t)) x =
      (-1 : ℝ) ^ m * iteratedDeriv m expNegInvGlue (1 - x) := by
    simp [iteratedDeriv_comp_const_sub, smul_eq_mul]
  rw [hadd, hcomp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  linarith [abs_iteratedDeriv_expNegInvGlue_le m x, abs_iteratedDeriv_expNegInvGlue_le m (1 - x)]

private theorem choose_le_pow (n m : ℕ) : (n.choose m : ℝ) ≤ (n : ℝ) ^ m := by
  have hnat : n.choose m ≤ n ^ m := by
    calc
      n.choose m ≤ n.choose m * m ! := Nat.le_mul_of_pos_right _ (Nat.factorial_pos m)
      _ = m ! * n.choose m := mul_comm _ _
      _ = n.descFactorial m := (Nat.descFactorial_eq_factorial_mul_choose n m).symm
      _ ≤ n ^ m := Nat.descFactorial_le_pow n m
  exact_mod_cast hnat

/-- Explicit Gevrey derivative bound on `Real.smoothTransition`:
`|iteratedDeriv n Real.smoothTransition x| ≤ (16 * exp 2 * max n 1) ^ (4 * n)`
for all `n : ℕ` and `x : ℝ`. -/
theorem abs_iteratedDeriv_smoothTransition_le :
    ∀ (n : ℕ) (x : ℝ),
      |iteratedDeriv n Real.smoothTransition x| ≤ (16 * Real.exp 2 * max (n : ℝ) 1) ^ (4 * n) := by
  let B : ℝ := 16 * Real.exp 2
  have hexp2_ge1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hB_pos : 0 < B := by positivity
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [iteratedDeriv_zero, mul_zero, pow_zero, abs_of_nonneg (Real.smoothTransition.nonneg x)]
      exact Real.smoothTransition.le_one x
    have hf1 : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    have hf2 : ContDiff ℝ (⊤ : ℕ∞) smoothDenom :=
      expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
    have hmul_eq : Real.smoothTransition * smoothDenom = expNegInvGlue := by
      ext t
      simp only [Pi.mul_apply, Real.smoothTransition, smoothDenom]
      exact div_mul_cancel₀ _ (Real.smoothTransition.pos_denom t).ne'
    have hleib : iteratedDeriv n expNegInvGlue x =
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * iteratedDeriv i Real.smoothTransition x *
            iteratedDeriv (n - i) smoothDenom x := by
      rw [← hmul_eq]
      exact iteratedDeriv_fun_mul (hf1.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
        (hf2.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul,
      iteratedDeriv_zero] at hleib
    have hden_pos : 0 < smoothDenom x := Real.smoothTransition.pos_denom x
    have h_iso : iteratedDeriv n Real.smoothTransition x * smoothDenom x =
        iteratedDeriv n expNegInvGlue x -
          ∑ i ∈ Finset.range n, (n.choose i : ℝ) * iteratedDeriv i Real.smoothTransition x *
            iteratedDeriv (n - i) smoothDenom x := by linarith
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hmax_n : max (n : ℝ) 1 = (n : ℝ) := max_eq_left hn_ge1
    have hnum_bound : |iteratedDeriv n Real.smoothTransition x| * smoothDenom x ≤
        Real.exp (-2) * (B * (n : ℝ)) ^ (4 * n) := by
      rw [← abs_of_pos hden_pos, ← abs_mul, h_iso]
      refine (abs_sub _ _).trans ?_
      have hterm1 : |iteratedDeriv n expNegInvGlue x| ≤
          (1 / 2 : ℝ) * Real.exp (-2) * (B * (n : ℝ)) ^ (4 * n) := by
        have h1 := abs_iteratedDeriv_expNegInvGlue_le n x
        rw [hmax_n] at h1
        have h2pow : ((2 * (n : ℝ)) ^ (3 * n)) ≤ (8 * (n : ℝ) ^ 4) ^ n := by
          calc
            (2 * (n : ℝ)) ^ (3 * n) = ((2 * (n : ℝ)) ^ 3) ^ n := pow_mul _ 3 n
            _ = (8 * (n : ℝ) ^ 3) ^ n := by rw [mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num]
            _ ≤ (8 * (n : ℝ) ^ 4) ^ n :=
                pow_le_pow_left₀ (by positivity)
                  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn_ge1 (by norm_num))
                    (by norm_num)) n
        have h8B : (8 : ℝ) ^ n ≤ (1 / 2 : ℝ) * Real.exp (-2) * B ^ (4 * n) := by
          have hrec_base : (1 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (-2) * (2 * Real.exp 2) := by
            have he : Real.exp (-2) * Real.exp 2 = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            nlinarith
          have hB1 : 8 ^ n ≤ (1 / 2 : ℝ) * Real.exp (-2) * B ^ n := by
            have hB_eq : B = 8 * (2 * Real.exp 2) := by dsimp [B]; ring
            rw [hB_eq, mul_pow]
            have hpow_ge : 2 * Real.exp 2 ≤ (2 * Real.exp 2) ^ n :=
              le_self_pow₀ (by linarith) hn.ne'
            calc
              (8 : ℝ) ^ n = 8 ^ n * 1 := (mul_one _).symm
              _ ≤ 8 ^ n * ((1 / 2 : ℝ) * Real.exp (-2) * (2 * Real.exp 2) ^ n) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  linarith [mul_le_mul_of_nonneg_left hpow_ge
                    (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.exp (-2))]
              _ = (1 / 2 : ℝ) * Real.exp (-2) * (8 ^ n * (2 * Real.exp 2) ^ n) := by ring
          have hB_pow : B ^ n ≤ B ^ (4 * n) :=
            pow_le_pow_right₀ (by linarith [show 16 ≤ B by dsimp [B]; linarith]) (by omega)
          exact hB1.trans (mul_le_mul_of_nonneg_left hB_pow (by positivity))
        calc
          |iteratedDeriv n expNegInvGlue x|
            ≤ (2 * (n : ℝ)) ^ (3 * n) := h1
          _ ≤ (8 * (n : ℝ) ^ 4) ^ n := h2pow
          _ = 8 ^ n * ((n : ℝ) ^ 4) ^ n := mul_pow _ _ _
          _ ≤ ((1 / 2 : ℝ) * Real.exp (-2) * B ^ (4 * n)) * ((n : ℝ) ^ 4) ^ n :=
              mul_le_mul_of_nonneg_right h8B (by positivity)
          _ = (1 / 2 : ℝ) * Real.exp (-2) * (B * (n : ℝ)) ^ (4 * n) := by
              rw [mul_pow, ← pow_mul, mul_comm 4 n, pow_mul]; ring
      have hterm2 : |∑ i ∈ Finset.range n,
          (n.choose i : ℝ) * iteratedDeriv i Real.smoothTransition x *
            iteratedDeriv (n - i) smoothDenom x| ≤
          (1 / 2 : ℝ) * Real.exp (-2) * (B * (n : ℝ)) ^ (4 * n) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hstep_i : ∀ i ∈ Finset.range n,
            |(n.choose i : ℝ) * iteratedDeriv i Real.smoothTransition x *
                iteratedDeriv (n - i) smoothDenom x| ≤
              2 * (8 / B ^ 4) ^ (n - i) * (B * (n : ℝ)) ^ (4 * n) := by
          intro i hi
          have hi_lt : i < n := Finset.mem_range.1 hi
          have hchoose : (n.choose i : ℝ) ≤ (n : ℝ) ^ (n - i) := by
            rw [← Nat.choose_symm hi_lt.le]; exact choose_le_pow n (n - i)
          have hih := ih i hi_lt x
          have hih' : |iteratedDeriv i Real.smoothTransition x| ≤ (B * (n : ℝ)) ^ (4 * i) := by
            refine hih.trans (pow_le_pow_left₀ (by positivity) ?_ _)
            have hmi : max (i : ℝ) 1 ≤ (n : ℝ) := max_le (by exact_mod_cast hi_lt.le) hn_ge1
            exact mul_le_mul_of_nonneg_left hmi hB_pos.le
          have hden_m := abs_iteratedDeriv_smoothDenom_le (n - i) x
          have hm1 : (1 : ℝ) ≤ ((n - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - i)
          have hmax_m : max ((n - i : ℕ) : ℝ) 1 = ((n - i : ℕ) : ℝ) := max_eq_left hm1
          rw [hmax_m] at hden_m
          have hden_n : |iteratedDeriv (n - i) smoothDenom x| ≤
              2 * 8 ^ (n - i) * (n : ℝ) ^ (3 * (n - i)) := by
            refine hden_m.trans ?_
            have h23 : (2 * ((n - i : ℕ) : ℝ)) ^ (3 * (n - i)) ≤
                8 ^ (n - i) * (n : ℝ) ^ (3 * (n - i)) := by
              calc
                (2 * ((n - i : ℕ) : ℝ)) ^ (3 * (n - i))
                  = ((2 * ((n - i : ℕ) : ℝ)) ^ 3) ^ (n - i) := pow_mul _ 3 (n - i)
                _ = 8 ^ (n - i) * (((n - i : ℕ) : ℝ) ^ 3) ^ (n - i) := by
                    rw [mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num, mul_pow]
                _ = 8 ^ (n - i) * ((n - i : ℕ) : ℝ) ^ (3 * (n - i)) := by rw [← pow_mul]
                _ ≤ 8 ^ (n - i) * (n : ℝ) ^ (3 * (n - i)) :=
                    mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n i) _)
                      (by positivity)
            linarith
          have hpow_split : (n : ℝ) ^ (n - i) * (B * (n : ℝ)) ^ (4 * i) *
              (n : ℝ) ^ (3 * (n - i)) =
              (1 / B ^ 4) ^ (n - i) * (B * (n : ℝ)) ^ (4 * n) := by
            have hni : 4 * i + 4 * (n - i) = 4 * n := by omega
            have h34 : (n - i) + 3 * (n - i) = 4 * (n - i) := by omega
            have hB_ne : B ≠ 0 := hB_pos.ne'
            calc
              (n : ℝ) ^ (n - i) * (B * (n : ℝ)) ^ (4 * i) * (n : ℝ) ^ (3 * (n - i))
                = (B * (n : ℝ)) ^ (4 * i) * ((n : ℝ) ^ (n - i) * (n : ℝ) ^ (3 * (n - i))) := by
                  ring
              _ = (B * (n : ℝ)) ^ (4 * i) * (n : ℝ) ^ (4 * (n - i)) := by rw [← pow_add, h34]
              _ = (1 / B ^ (4 * (n - i))) *
                    ((B * (n : ℝ)) ^ (4 * i) * (B * (n : ℝ)) ^ (4 * (n - i))) := by
                  rw [mul_pow]; field_simp [hB_ne]; ring
              _ = (1 / B ^ 4) ^ (n - i) * (B * (n : ℝ)) ^ (4 * n) := by
                  rw [← pow_add, hni, one_div_pow, pow_mul B 4 (n - i)]
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          calc
            (n.choose i : ℝ) * |iteratedDeriv i Real.smoothTransition x| *
                |iteratedDeriv (n - i) smoothDenom x|
              ≤ (n : ℝ) ^ (n - i) * (B * (n : ℝ)) ^ (4 * i) *
                  (2 * 8 ^ (n - i) * (n : ℝ) ^ (3 * (n - i))) := by
                  refine mul_le_mul (mul_le_mul hchoose hih' (abs_nonneg _) (by positivity))
                    hden_n (abs_nonneg _) (by positivity)
            _ = 2 * 8 ^ (n - i) * ((n : ℝ) ^ (n - i) * (B * (n : ℝ)) ^ (4 * i) *
                  (n : ℝ) ^ (3 * (n - i))) := by ring
            _ = 2 * 8 ^ (n - i) * ((1 / B ^ 4) ^ (n - i) * (B * (n : ℝ)) ^ (4 * n)) := by
                rw [hpow_split]
            _ = 2 * (8 / B ^ 4) ^ (n - i) * (B * (n : ℝ)) ^ (4 * n) := by
                rw [← mul_assoc, mul_assoc 2, ← mul_pow, mul_one_div]
        have hrhs_sum : ∑ i ∈ Finset.range n,
              2 * (8 / B ^ 4) ^ (n - i) * (B * (n : ℝ)) ^ (4 * n) ≤
            (1 / 2 : ℝ) * Real.exp (-2) * (B * (n : ℝ)) ^ (4 * n) := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          let r : ℝ := 8 / B ^ 4
          have hr_nn : 0 ≤ r := by positivity
          have hB4_ge : (65536 : ℝ) * Real.exp 2 ≤ B ^ 4 := by
            have he3 : (1 : ℝ) ≤ Real.exp 2 ^ 3 := one_le_pow₀ hexp2_ge1
            calc
              (65536 : ℝ) * Real.exp 2 = 65536 * Real.exp 2 * 1 := by ring
              _ ≤ 65536 * Real.exp 2 * Real.exp 2 ^ 3 :=
                  mul_le_mul_of_nonneg_left he3 (by positivity)
              _ = B ^ 4 := by dsimp [B]; ring
          have hr_le : r ≤ 1 / (8192 * Real.exp 2) := by
            dsimp [r]; rw [div_le_div_iff₀ (pow_pos hB_pos 4) (by positivity)]
            linarith
          have hr_lt_half : r ≤ 1 / 2 := hr_le.trans (by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
          have hsum_eq : ∑ i ∈ Finset.range n, r ^ (n - i) = ∑ m ∈ Finset.Icc 1 n, r ^ m := by
            refine Finset.sum_bij (fun i _ ↦ n - i)
              (fun i hi ↦ Finset.mem_Icc.2
                ⟨Nat.sub_pos_of_lt (Finset.mem_range.1 hi), Nat.sub_le _ _⟩)
              (fun i₁ h₁ i₂ h₂ he ↦ by
                have := Finset.mem_range.1 h₁; have := Finset.mem_range.1 h₂; omega)
              (fun m hm ↦ ⟨n - m, Finset.mem_range.2 (by
                have := Finset.mem_Icc.1 hm; omega), by
                have := Finset.mem_Icc.1 hm; omega⟩)
              (fun _ _ ↦ rfl)
          have hsum_geom : ∑ m ∈ Finset.Icc 1 n, r ^ m ≤ 2 * r := by
            have hbi : ∑ m ∈ Finset.Icc 1 n, r ^ m = r * ∑ j ∈ Finset.range n, r ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun m hm ↦ m - 1)
                (fun m hm ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hm; omega))
                (fun m₁ h₁ m₂ h₂ he ↦ by
                  have := Finset.mem_Icc.1 h₁; have := Finset.mem_Icc.1 h₂; omega)
                (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, Finset.mem_range.1 hj⟩, by omega⟩)
                (fun m hm ↦ by
                  have hm1 := (Finset.mem_Icc.1 hm).1
                  conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ'])
            rw [hbi]
            have hprod : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) ≤ 1 := by
              rw [geom_sum_mul_neg r n]; linarith [pow_nonneg hr_nn n]
            have h2 : ∑ j ∈ Finset.range n, r ^ j ≤ 2 := by
              nlinarith [Finset.sum_nonneg (s := Finset.range n) fun j _ ↦ pow_nonneg hr_nn j]
            nlinarith
          calc
            ∑ i ∈ Finset.range n, 2 * r ^ (n - i) = 2 * ∑ i ∈ Finset.range n, r ^ (n - i) := by
                rw [← Finset.mul_sum]
            _ = 2 * ∑ m ∈ Finset.Icc 1 n, r ^ m := by rw [hsum_eq]
            _ ≤ 2 * (2 * r) := mul_le_mul_of_nonneg_left hsum_geom (by norm_num)
            _ = 4 * r := by ring
            _ ≤ 4 * (1 / (8192 * Real.exp 2)) := mul_le_mul_of_nonneg_left hr_le (by norm_num)
            _ = (1 / 2048 : ℝ) * Real.exp (-2) := by rw [Real.exp_neg]; ring
            _ ≤ (1 / 2 : ℝ) * Real.exp (-2) := by
                exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
        exact (Finset.sum_le_sum hstep_i).trans hrhs_sum
      calc
        |iteratedDeriv n expNegInvGlue x| +
            |∑ i ∈ Finset.range n, (n.choose i : ℝ) * iteratedDeriv i Real.smoothTransition x *
              iteratedDeriv (n - i) smoothDenom x|
          ≤ (1 / 2 : ℝ) * Real.exp (-2) * (B * (n : ℝ)) ^ (4 * n) +
              (1 / 2 : ℝ) * Real.exp (-2) * (B * (n : ℝ)) ^ (4 * n) := add_le_add hterm1 hterm2
        _ = Real.exp (-2) * (B * (n : ℝ)) ^ (4 * n) := by ring
    have hdiv : |iteratedDeriv n Real.smoothTransition x| * Real.exp (-2) ≤
        Real.exp (-2) * (B * (n : ℝ)) ^ (4 * n) :=
      (mul_le_mul_of_nonneg_left (smoothDenom_ge x) (abs_nonneg _)).trans hnum_bound
    have he2_pos : (0 : ℝ) < Real.exp (-2) := Real.exp_pos _
    have hfinal := le_of_mul_le_mul_right (hdiv.trans_eq (mul_comm _ _)) he2_pos
    simpa [B, hmax_n] using hfinal

/-! ### Bivariate Logarithmic Derivative Formula -/

/-- Coefficients appearing in `(d^n / dx^n) φ(log x) = x^{-n} ∑_{j=0}^n c_{n,j} φ^{(j)}(log x)`.
-/
noncomputable def logDerivCoeff : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j => -(n : ℝ) * logDerivCoeff n j + if j = 0 then 0 else logDerivCoeff n (j - 1)

theorem logDerivCoeff_of_lt {n j : ℕ} (h : n < j) : logDerivCoeff n j = 0 := by
  induction n generalizing j with
  | zero => simp [logDerivCoeff, h.ne']
  | succ n ih =>
    rw [logDerivCoeff, ih (Nat.lt_of_succ_lt h), mul_zero, zero_add]
    split_ifs with hj
    · rfl
    · exact ih (by omega)

theorem sum_abs_logDerivCoeff_le (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), |logDerivCoeff n j| ≤ max (n : ℝ) 1 ^ n := by
  induction n with
  | zero => simp [logDerivCoeff]
  | succ n ih =>
    have hterm : ∀ j ∈ Finset.range (n + 2),
        |logDerivCoeff (n + 1) j| ≤
          (n : ℝ) * |logDerivCoeff n j| + if j = 0 then 0 else |logDerivCoeff n (j - 1)| := by
      intro j _
      rw [logDerivCoeff]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
      refine add_le_add (le_refl _) ?_
      split_ifs <;> simp
    have hsum1 : ∑ j ∈ Finset.range (n + 2), (n : ℝ) * |logDerivCoeff n j| =
        (n : ℝ) * ∑ j ∈ Finset.range (n + 1), |logDerivCoeff n j| := by
      rw [Finset.sum_range_succ, logDerivCoeff_of_lt (Nat.lt_succ_self n), abs_zero, mul_zero,
        add_zero, Finset.mul_sum]
    have hsum2 : ∑ j ∈ Finset.range (n + 2),
          (if j = 0 then (0 : ℝ) else |logDerivCoeff n (j - 1)|) =
        ∑ j ∈ Finset.range (n + 1), |logDerivCoeff n j| := by
      rw [Finset.sum_range_succ']
      simp [add_zero]
    have hle_max : max (n : ℝ) 1 ^ n ≤ max ((n + 1 : ℕ) : ℝ) 1 ^ n := by
      refine pow_le_pow_left₀ (by positivity) (max_le_max ?_ le_rfl) n
      exact_mod_cast Nat.le_succ n
    have hn1_le : ((n : ℝ) + 1) ≤ max ((n + 1 : ℕ) : ℝ) 1 := by
      simp
    calc
      ∑ j ∈ Finset.range (n + 2), |logDerivCoeff (n + 1) j|
        ≤ ∑ j ∈ Finset.range (n + 2),
            ((n : ℝ) * |logDerivCoeff n j| + if j = 0 then 0 else |logDerivCoeff n (j - 1)|) :=
            Finset.sum_le_sum hterm
      _ = ((n + 1 : ℝ) * ∑ j ∈ Finset.range (n + 1), |logDerivCoeff n j|) := by
            rw [Finset.sum_add_distrib, hsum1, hsum2]; ring
      _ ≤ max ((n + 1 : ℕ) : ℝ) 1 * max ((n + 1 : ℕ) : ℝ) 1 ^ n :=
            mul_le_mul hn1_le (ih.trans hle_max) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (by positivity)
      _ = max ((n + 1 : ℕ) : ℝ) 1 ^ (n + 1) := by rw [pow_succ']

theorem contDiff_iteratedDeriv_infty {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (j : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j φ) := by
  induction j with
  | zero => simpa using hφ
  | succ j ih =>
    have heq : iteratedDeriv (j + 1) φ = deriv (iteratedDeriv j φ) := iteratedDeriv_succ
    rw [heq]
    refine contDiff_infty.2 fun n ↦ ?_
    exact (contDiff_succ_iff_deriv.1 (contDiff_infty.1 ih (n + 1))).2.2

/-- Closed-form iterated derivative of a composition with `Real.log` on `(0, ∞)`. -/
theorem iteratedDeriv_comp_log (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (n : ℕ) :
    ∀ {x : ℝ}, 0 < x →
      iteratedDeriv n (fun t ↦ φ (Real.log t)) x =
        x ^ (-(n : ℤ)) * ∑ j ∈ Finset.range (n + 1),
          logDerivCoeff n j * iteratedDeriv j φ (Real.log x) := by
  induction n with
  | zero =>
    intro x _
    simp [logDerivCoeff]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    let F : ℝ → ℝ := fun y ↦ y ^ (-(n : ℤ)) * ∑ j ∈ Finset.range (n + 1),
      logDerivCoeff n j * iteratedDeriv j φ (Real.log y)
    have hnh : Set.Ioi (0 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx
    have hfe : iteratedDeriv n (fun t ↦ φ (Real.log t)) =ᶠ[𝓝 x] F :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨Set.Ioi 0, hnh, fun y hy ↦ ih hy⟩
    rw [hfe.deriv_eq]
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (-(n : ℤ))) (-(n : ℤ) * x ^ (-(n : ℤ) - 1)) x :=
      (hasDerivAt_zpow (-(n : ℤ)) x (Or.inl hx.ne')).congr_deriv (by simp)
    have hterm_deriv : ∀ j ∈ Finset.range (n + 1),
        HasDerivAt (fun y ↦ logDerivCoeff n j * iteratedDeriv j φ (Real.log y))
          (logDerivCoeff n j * iteratedDeriv (j + 1) φ (Real.log x) * x⁻¹) x := by
      intro j _
      have hdiff_j := (contDiff_iteratedDeriv_infty hφ j).differentiable (by simp) (Real.log x)
      have hcomp := (hdiff_j.hasDerivAt).comp x (Real.hasDerivAt_log hx.ne')
      rw [← iteratedDeriv_succ] at hcomp
      exact (hcomp.const_mul (logDerivCoeff n j)).congr_deriv (by ring)
    have hsum_deriv := HasDerivAt.fun_sum hterm_deriv
    have hprod := hpow.mul hsum_deriv
    rw [show F = (fun y : ℝ ↦ y ^ (-(n : ℤ))) *
        fun y ↦ ∑ j ∈ Finset.range (n + 1), logDerivCoeff n j * iteratedDeriv j φ (Real.log y) from
      rfl, hprod.deriv]
    have hx_pow_neg : x ^ (-(n : ℤ) - 1) = x ^ (-((n + 1 : ℕ) : ℤ)) := by
      congr 1; omega
    have hx_pow_mul : x ^ (-(n : ℤ)) * x⁻¹ = x ^ (-((n + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one x, ← zpow_add₀ hx.ne']; congr 1; omega
    have hre1 : ∑ j ∈ Finset.range (n + 1),
          (-(n : ℝ) * logDerivCoeff n j) * iteratedDeriv j φ (Real.log x) =
        ∑ j ∈ Finset.range (n + 2),
          (-(n : ℝ) * logDerivCoeff n j) * iteratedDeriv j φ (Real.log x) := by
      symm
      rw [Finset.sum_range_succ, logDerivCoeff_of_lt (Nat.lt_succ_self n)]
      ring
    have hre2 : ∑ j ∈ Finset.range (n + 1),
          logDerivCoeff n j * iteratedDeriv (j + 1) φ (Real.log x) =
        ∑ j ∈ Finset.range (n + 2),
          (if j = 0 then (0 : ℝ) else logDerivCoeff n (j - 1)) *
            iteratedDeriv j φ (Real.log x) := by
      symm
      rw [Finset.sum_range_succ']
      simp
    have hterm1_eq : (-(n : ℤ) : ℝ) * x ^ (-(n : ℤ) - 1) *
          (∑ j ∈ Finset.range (n + 1), logDerivCoeff n j * iteratedDeriv j φ (Real.log x)) =
        x ^ (-((n + 1 : ℕ) : ℤ)) * ∑ j ∈ Finset.range (n + 1),
          (-(n : ℝ) * logDerivCoeff n j) * iteratedDeriv j φ (Real.log x) := by
      rw [hx_pow_neg, show (-(n : ℤ) : ℝ) = -(n : ℝ) by simp, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm2_eq : x ^ (-(n : ℤ)) *
          (∑ j ∈ Finset.range (n + 1), logDerivCoeff n j * iteratedDeriv (j + 1) φ (Real.log x) *
            x⁻¹) =
        x ^ (-((n + 1 : ℕ) : ℤ)) * ∑ j ∈ Finset.range (n + 1),
          logDerivCoeff n j * iteratedDeriv (j + 1) φ (Real.log x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hx_pow_mul]; ring
    calc
      (-(n : ℤ) : ℝ) * x ^ (-(n : ℤ) - 1) *
            (∑ j ∈ Finset.range (n + 1), logDerivCoeff n j * iteratedDeriv j φ (Real.log x)) +
          x ^ (-(n : ℤ)) *
            (∑ j ∈ Finset.range (n + 1),
              logDerivCoeff n j * iteratedDeriv (j + 1) φ (Real.log x) * x⁻¹)
        = x ^ (-((n + 1 : ℕ) : ℤ)) *
            (∑ j ∈ Finset.range (n + 1),
              (-(n : ℝ) * logDerivCoeff n j) * iteratedDeriv j φ (Real.log x) +
            ∑ j ∈ Finset.range (n + 1),
              logDerivCoeff n j * iteratedDeriv (j + 1) φ (Real.log x)) := by
            rw [hterm1_eq, hterm2_eq, ← mul_add]
      _ = x ^ (-((n + 1 : ℕ) : ℤ)) *
            (∑ j ∈ Finset.range (n + 2),
              (-(n : ℝ) * logDerivCoeff n j +
                if j = 0 then 0 else logDerivCoeff n (j - 1)) *
                iteratedDeriv j φ (Real.log x)) := by
          rw [hre1, hre2, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = x ^ (-((n + 1 : ℕ) : ℤ)) * ∑ j ∈ Finset.range (n + 2),
            logDerivCoeff (n + 1) j * iteratedDeriv j φ (Real.log x) := rfl

private theorem iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (n : ℕ) (x : ℝ) (hg : ∀ i ∈ s, ContDiffAt ℝ n (g i) x) :
    iteratedDeriv n (fun t ↦ ∑ i ∈ s, g i t) x = ∑ i ∈ s, iteratedDeriv n (g i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hgi : ContDiffAt ℝ n (g i) x := hg i (Finset.mem_insert_self i s)
    have hgs : ContDiffAt ℝ n (fun t ↦ ∑ j ∈ s, g j t) x := by
      have hcd : ∀ (t_set : Finset ι), (∀ j ∈ t_set, ContDiffAt ℝ n (g j) x) →
          ContDiffAt ℝ n (fun t ↦ ∑ j ∈ t_set, g j t) x := by
        intro t_set
        induction t_set using Finset.induction with
        | empty => intro _; simpa using contDiffAt_const
        | insert a u ha ihu =>
          intro hu
          have hua : ContDiffAt ℝ n (g a) x := hu a (Finset.mem_insert_self a u)
          have huu : ContDiffAt ℝ n (fun t ↦ ∑ j ∈ u, g j t) x :=
            ihu fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
          have hadd : (fun t ↦ ∑ j ∈ insert a u, g j t) =
              fun t ↦ g a t + ∑ j ∈ u, g j t := by
            ext t; rw [Finset.sum_insert ha]
          rw [hadd]
          exact hua.add huu
      exact hcd s fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hadd_top : (fun t ↦ ∑ j ∈ insert i s, g j t) = fun t ↦ g i t + ∑ j ∈ s, g j t := by
      ext t; rw [Finset.sum_insert hi]
    rw [hadd_top, iteratedDeriv_fun_add hgi hgs, Finset.sum_insert hi,
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- Partial derivative `∂_u^n ∂_v^m σ(log u - log v)`. -/
noncomputable def rDeriv (σ : ℝ → ℝ) (n m : ℕ) (u v : ℝ) : ℝ :=
  iteratedDeriv n (fun x ↦ iteratedDeriv m (fun y ↦ σ (Real.log x - Real.log y)) v) u

/-- Explicit closed form of `rDeriv σ n m u v` for `u > 0`, `v > 0`. -/
noncomputable def rDerivExpr (σ : ℝ → ℝ) (n m : ℕ) (u v : ℝ) : ℝ :=
  u ^ (-(n : ℤ)) * v ^ (-(m : ℤ)) *
    ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * logDerivCoeff m k * logDerivCoeff n j *
        iteratedDeriv (j + k) σ (Real.log u - Real.log v)

theorem rDeriv_eq {σ : ℝ → ℝ} (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) (n m : ℕ) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) :
    rDeriv σ n m u v = rDerivExpr σ n m u v := by
  have hinner : ∀ x : ℝ, 0 < x →
      iteratedDeriv m (fun y ↦ σ (Real.log x - Real.log y)) v =
        v ^ (-(m : ℤ)) * ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ k * logDerivCoeff m k) * iteratedDeriv k σ (Real.log x - Real.log v) := by
    intro x _
    let ψ : ℝ → ℝ := fun t ↦ σ (Real.log x - t)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hσ.comp (contDiff_const.sub contDiff_id)
    have hid := iteratedDeriv_comp_log ψ hψ m hv
    have hψ_deriv : ∀ k : ℕ, iteratedDeriv k ψ (Real.log v) =
        (-1 : ℝ) ^ k * iteratedDeriv k σ (Real.log x - Real.log v) := fun k ↦ by
      dsimp [ψ]
      rw [iteratedDeriv_comp_const_sub]
      dsimp only
      rw [smul_eq_mul]
    rw [hid]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ by rw [hψ_deriv k]; ring
  have hnh : Set.Ioi (0 : ℝ) ∈ 𝓝 u := isOpen_Ioi.mem_nhds hu
  let g_k (k : ℕ) (x : ℝ) : ℝ :=
    ((-1 : ℝ) ^ k * logDerivCoeff m k) * iteratedDeriv k σ (Real.log x - Real.log v)
  have hfe : (fun x ↦ iteratedDeriv m (fun y ↦ σ (Real.log x - Real.log y)) v) =ᶠ[𝓝 u]
      (fun x ↦ v ^ (-(m : ℤ)) * ∑ k ∈ Finset.range (m + 1), g_k k x) :=
    Filter.eventuallyEq_iff_exists_mem.2 ⟨Set.Ioi 0, hnh, fun x hx ↦ hinner x hx⟩
  rw [rDeriv, hfe.iteratedDeriv_eq n]
  have hcd_k : ∀ k ∈ Finset.range (m + 1), ContDiffAt ℝ n (g_k k) u := fun k _ ↦ by
    have hlog : ContDiffAt ℝ n Real.log u := Real.contDiffAt_log.2 hu.ne'
    have hsub : ContDiffAt ℝ n (fun x ↦ Real.log x - Real.log v) u :=
      hlog.sub contDiffAt_const
    have hsig : ContDiffAt ℝ n (iteratedDeriv k σ) (Real.log u - Real.log v) :=
      (contDiff_iteratedDeriv_infty hσ k).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
    have hcomp : ContDiffAt ℝ n (fun x ↦ iteratedDeriv k σ (Real.log x - Real.log v)) u :=
      ContDiffAt.comp (g := iteratedDeriv k σ) u hsig hsub
    exact contDiffAt_const.mul hcomp
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_finset_sum (Finset.range (m + 1)) g_k n u hcd_k]
  have hg_k_deriv : ∀ k ∈ Finset.range (m + 1),
      iteratedDeriv n (g_k k) u =
        ((-1 : ℝ) ^ k * logDerivCoeff m k) *
          (u ^ (-(n : ℤ)) * ∑ j ∈ Finset.range (n + 1),
            logDerivCoeff n j * iteratedDeriv (j + k) σ (Real.log u - Real.log v)) := by
    intro k _
    let φ : ℝ → ℝ := fun t ↦ iteratedDeriv k σ (t - Real.log v)
    have hφ : ContDiff ℝ (⊤ : ℕ∞) φ :=
      (contDiff_iteratedDeriv_infty hσ k).comp (contDiff_id.sub contDiff_const)
    have hid := iteratedDeriv_comp_log φ hφ n hu
    have hφ_deriv : ∀ j : ℕ, iteratedDeriv j φ (Real.log u) =
        iteratedDeriv (j + k) σ (Real.log u - Real.log v) := fun j ↦ by
      dsimp [φ]
      rw [iteratedDeriv_comp_sub_const]
      dsimp only
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        ← Function.iterate_add_apply deriv j k σ]
    have hg_eq : g_k k = fun x ↦ ((-1 : ℝ) ^ k * logDerivCoeff m k) * φ (Real.log x) := rfl
    rw [hg_eq, iteratedDeriv_const_mul_field, hid]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ by rw [hφ_deriv j]
  rw [Finset.sum_congr rfl hg_k_deriv]
  dsimp [rDerivExpr]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem abs_rDerivExpr_le {σ : ℝ → ℝ} {Cσ : ℝ} (hCσ : 1 ≤ Cσ)
    (hbound : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k σ x| ≤ (Cσ * max (k : ℝ) 1) ^ (4 * k))
    (n m : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |rDerivExpr σ n m u v| ≤
      ((2 * Cσ * max (n : ℝ) 1) ^ (9 * n) / u ^ n) *
        ((2 * Cσ * max (m : ℝ) 1) ^ (9 * m) / v ^ m) := by
  have hAn_ge1 : (1 : ℝ) ≤ 2 * Cσ * max (n : ℝ) 1 := by
    have h1 : (1 : ℝ) ≤ max (n : ℝ) 1 := le_max_right _ _
    nlinarith
  have hAm_ge1 : (1 : ℝ) ≤ 2 * Cσ * max (m : ℝ) 1 := by
    have h1 : (1 : ℝ) ≤ max (m : ℝ) 1 := le_max_right _ _
    nlinarith
  have hsig_jk : ∀ j k : ℕ, j ≤ n → k ≤ m →
      |iteratedDeriv (j + k) σ (Real.log u - Real.log v)| ≤
        (2 * Cσ * max (n : ℝ) 1) ^ (8 * n) * (2 * Cσ * max (m : ℝ) 1) ^ (8 * m) := by
    intro j k hj hk
    refine (hbound (j + k) _).trans ?_
    rcases le_or_gt n m with hnm | hmn
    · have hjk_max : max ((j + k : ℕ) : ℝ) 1 ≤ 2 * max (m : ℝ) 1 := by
        have h1 : j + k ≤ 2 * m := by omega
        have h2 : max (j + k) 1 ≤ 2 * max m 1 := max_le (h1.trans (by omega)) (by omega)
        have h3 : ((max (j + k) 1 : ℕ) : ℝ) ≤ ((2 * max m 1 : ℕ) : ℝ) := by exact_mod_cast h2
        simpa [Nat.cast_max, Nat.cast_mul, Nat.cast_add] using h3
      have hjk_exp : 4 * (j + k) ≤ 8 * m := by omega
      calc
        (Cσ * max ((j + k : ℕ) : ℝ) 1) ^ (4 * (j + k))
          ≤ (2 * Cσ * max (m : ℝ) 1) ^ (4 * (j + k)) :=
              pow_le_pow_left₀ (by positivity) (by nlinarith) _
        _ ≤ (2 * Cσ * max (m : ℝ) 1) ^ (8 * m) :=
              pow_le_pow_right₀ hAm_ge1 hjk_exp
        _ ≤ (2 * Cσ * max (n : ℝ) 1) ^ (8 * n) * (2 * Cσ * max (m : ℝ) 1) ^ (8 * m) :=
              le_mul_of_one_le_left (by positivity) (one_le_pow₀ hAn_ge1)
    · have hjk_max : max ((j + k : ℕ) : ℝ) 1 ≤ 2 * max (n : ℝ) 1 := by
        have h1 : j + k ≤ 2 * n := by omega
        have h2 : max (j + k) 1 ≤ 2 * max n 1 := max_le (h1.trans (by omega)) (by omega)
        have h3 : ((max (j + k) 1 : ℕ) : ℝ) ≤ ((2 * max n 1 : ℕ) : ℝ) := by exact_mod_cast h2
        simpa [Nat.cast_max, Nat.cast_mul, Nat.cast_add] using h3
      have hjk_exp : 4 * (j + k) ≤ 8 * n := by omega
      calc
        (Cσ * max ((j + k : ℕ) : ℝ) 1) ^ (4 * (j + k))
          ≤ (2 * Cσ * max (n : ℝ) 1) ^ (4 * (j + k)) :=
              pow_le_pow_left₀ (by positivity) (by nlinarith) _
        _ ≤ (2 * Cσ * max (n : ℝ) 1) ^ (8 * n) :=
              pow_le_pow_right₀ hAn_ge1 hjk_exp
        _ ≤ (2 * Cσ * max (n : ℝ) 1) ^ (8 * n) * (2 * Cσ * max (m : ℝ) 1) ^ (8 * m) :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ hAm_ge1)
  have hsum_abs :
      |∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * logDerivCoeff m k * logDerivCoeff n j *
            iteratedDeriv (j + k) σ (Real.log u - Real.log v)| ≤
        (max (m : ℝ) 1 ^ m * max (n : ℝ) 1 ^ n) *
          ((2 * Cσ * max (n : ℝ) 1) ^ (8 * n) * (2 * Cσ * max (m : ℝ) 1) ^ (8 * m)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ k ∈ Finset.range (m + 1), |∑ j ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * logDerivCoeff m k * logDerivCoeff n j *
              iteratedDeriv (j + k) σ (Real.log u - Real.log v)|
        ≤ ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
            |logDerivCoeff m k| * |logDerivCoeff n j| *
              |iteratedDeriv (j + k) σ (Real.log u - Real.log v)| := by
            refine Finset.sum_le_sum fun k _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
            |logDerivCoeff m k| * |logDerivCoeff n j| *
              ((2 * Cσ * max (n : ℝ) 1) ^ (8 * n) * (2 * Cσ * max (m : ℝ) 1) ^ (8 * m)) := by
            refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun j hj ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (hsig_jk j k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
                (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (∑ k ∈ Finset.range (m + 1), |logDerivCoeff m k|) *
            (∑ j ∈ Finset.range (n + 1), |logDerivCoeff n j|) *
              ((2 * Cσ * max (n : ℝ) 1) ^ (8 * n) * (2 * Cσ * max (m : ℝ) 1) ^ (8 * m)) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
      _ ≤ (max (m : ℝ) 1 ^ m * max (n : ℝ) 1 ^ n) *
            ((2 * Cσ * max (n : ℝ) 1) ^ (8 * n) * (2 * Cσ * max (m : ℝ) 1) ^ (8 * m)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (sum_abs_logDerivCoeff_le m) (sum_abs_logDerivCoeff_le n)
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
              (by positivity)
  have hmax_n : max (n : ℝ) 1 ^ n ≤ (2 * Cσ * max (n : ℝ) 1) ^ n :=
    pow_le_pow_left₀ (by positivity)
      (by nlinarith [show (0 : ℝ) ≤ max (n : ℝ) 1 from by positivity]) _
  have hmax_m : max (m : ℝ) 1 ^ m ≤ (2 * Cσ * max (m : ℝ) 1) ^ m :=
    pow_le_pow_left₀ (by positivity)
      (by nlinarith [show (0 : ℝ) ≤ max (m : ℝ) 1 from by positivity]) _
  have hzu : |u ^ (-(n : ℤ))| = (u ^ n)⁻¹ := by
    rw [zpow_neg, zpow_natCast, abs_of_pos (inv_pos.2 (pow_pos hu n))]
  have hzv : |v ^ (-(m : ℤ))| = (v ^ m)⁻¹ := by
    rw [zpow_neg, zpow_natCast, abs_of_pos (inv_pos.2 (pow_pos hv m))]
  rw [rDerivExpr, abs_mul, abs_mul, hzu, hzv]
  calc
    (u ^ n)⁻¹ * (v ^ m)⁻¹ * |∑ k ∈ Finset.range (m + 1), _|
      ≤ (u ^ n)⁻¹ * (v ^ m)⁻¹ * ((max (m : ℝ) 1 ^ m * max (n : ℝ) 1 ^ n) *
          ((2 * Cσ * max (n : ℝ) 1) ^ (8 * n) * (2 * Cσ * max (m : ℝ) 1) ^ (8 * m))) :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ ≤ (u ^ n)⁻¹ * (v ^ m)⁻¹ *
          (((2 * Cσ * max (m : ℝ) 1) ^ m * (2 * Cσ * max (n : ℝ) 1) ^ n) *
            ((2 * Cσ * max (n : ℝ) 1) ^ (8 * n) * (2 * Cσ * max (m : ℝ) 1) ^ (8 * m))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul hmax_m hmax_n (by positivity) (by positivity)) (by positivity))
            (by positivity)
    _ = ((2 * Cσ * max (n : ℝ) 1) ^ (9 * n) / u ^ n) *
          ((2 * Cσ * max (m : ℝ) 1) ^ (9 * m) / v ^ m) := by
          rw [show 9 * n = n + 8 * n by ring, show 9 * m = m + 8 * m by ring,
            pow_add, pow_add, div_eq_mul_inv, div_eq_mul_inv]
          ring

/-- Mixed partial derivative bound for `(u, v) ↦ σ (log u - log v)` on `u > 0, v > 0`:
if `σ` is smooth and `|σ^{(k)}| ≤ (Cσ * max k 1)^{4k}` (`1 ≤ Cσ`), then
`|∂_u^n ∂_v^m σ(log u - log v)| ≤ ((2 Cσ max n 1)^{9 n} / u^n) * ((2 Cσ max m 1)^{9 m} / v^m)`.
-/
theorem abs_rDeriv_le {σ : ℝ → ℝ} (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) {Cσ : ℝ} (hCσ : 1 ≤ Cσ)
    (hbound : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k σ x| ≤ (Cσ * max (k : ℝ) 1) ^ (4 * k))
    (n m : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |rDeriv σ n m u v| ≤
      ((2 * Cσ * max (n : ℝ) 1) ^ (9 * n) / u ^ n) *
        ((2 * Cσ * max (m : ℝ) 1) ^ (9 * m) / v ^ m) := by
  rw [rDeriv_eq hσ n m hu hv]
  exact abs_rDerivExpr_le hCσ hbound n m hu hv

end Cslib.Analysis.Calculus
