/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive and Symmetric Triangular Discrimination on Discrete Distributions

This module develops positive triangular discrimination $\Lambda(\mu, \nu)$ and symmetric
triangular discrimination $\Delta(\mu, \nu) = \Lambda(\mu, \nu) + \Lambda(\nu, \mu)$ on discrete
probability mass functions (`PMF α`), under standard Lean axioms.

Given discrete probability distributions $\mu, \nu$ on $\alpha$, the positive triangular
discrimination is
$$\Lambda(\mu, \nu) = \sum_{x : \mu(x) > \nu(x)} \frac{(\mu(x) - \nu(x))^2}{\mu(x) + \nu(x)}
  = \sum_x \frac{\max(0, \mu(x) - \nu(x))^2}{\mu(x) + \nu(x)}.$$

## Main definitions

* `Cslib.Probability.PMF.l1Dist`: the $\ell_1$ distance $\sum_x |\mu(x) - \nu(x)|$ between two
  `PMF`s.
* `Cslib.Probability.PMF.posTriangularDiscr`: the positive triangular discrimination
  $\Lambda(\mu, \nu)$.
* `Cslib.Probability.PMF.triangularDiscr`: symmetric triangular discrimination
  $\Delta(\mu, \nu) = \Lambda(\mu, \nu) + \Lambda(\nu, \mu)$.

## Main results

* `Cslib.Probability.PMF.l1Dist_sq_div_eight_le_posTriangularDiscr` and
  `Cslib.Probability.PMF.posTriangularDiscr_le_l1Dist_div_two`: the total-variation sandwich
  $0 \le \|\mu - \nu\|_1^2 / 8 \le \Lambda(\mu, \nu) \le \|\mu - \nu\|_1 / 2 \le 1$.
* `Cslib.Probability.PMF.le_add_two_mul_of_abs_le_sqrt`: quadratic inequality
  $|\eta| \le \sqrt{a(b + \eta)} \implies \eta \le a + 2b$ for $a, b \ge 0$.
* `Cslib.Probability.PMF.expect_le_posTriangularDiscr_mul_add_six_mul` and
  `Cslib.Probability.PMF.expect_le_posTriangularDiscr_mul_sup_add_six_mul`: expectation
  transfer inequality $\mathbb{E}_\mu[f] \le \Lambda(\mu, \nu) \max f + 6\,\mathbb{E}_\nu[f]$
  for nonnegative bounded functions $f$.
* `Cslib.Probability.PMF.posTriangularDiscr_bind_le` and
  `Cslib.Probability.PMF.posTriangularDiscr_map_le`: joint convexity over mixtures (`PMF.bind`)
  and the data-processing inequality (`PMF.map`).

-/

public section

open scoped BigOperators ENNReal

namespace Cslib.Probability.PMF

section Pointwise

private lemma summable_toReal {α : Type*} (μ : PMF α) :
    Summable (fun x ↦ (μ x).toReal) := by
  have h := ENNReal.tsum_toReal_eq (f := fun x ↦ μ x) (fun x ↦ PMF.apply_ne_top μ x)
  exact Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ le_rfl)
    (by
      by_contra hns
      have hzero : ∑' x, (μ x).toReal = 0 := tsum_eq_zero_of_not_summable hns
      rw [μ.tsum_coe] at h
      norm_num at h
      linarith)

private lemma tsum_toReal_eq_one {α : Type*} (μ : PMF α) :
    (∑' x, (μ x).toReal) = 1 := by
  have h := ENNReal.tsum_toReal_eq (f := fun x ↦ μ x) (fun x ↦ PMF.apply_ne_top μ x)
  rw [μ.tsum_coe, ENNReal.toReal_one] at h
  exact h.symm

private noncomputable def posDiscrTerm (u v : ℝ) : ℝ :=
  max 0 (u - v) ^ 2 / (u + v)

private lemma posDiscrTerm_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ posDiscrTerm u v :=
  div_nonneg (sq_nonneg _) (add_nonneg hu hv)

private lemma posDiscrTerm_le_max_sub {u v : ℝ} (hv : 0 ≤ v) :
    posDiscrTerm u v ≤ max 0 (u - v) := by
  unfold posDiscrTerm
  by_cases h : u ≤ v
  · have hm : max 0 (u - v) = 0 := max_eq_left (sub_nonpos.mpr h)
    simp [hm]
  · push Not at h
    have hm : max 0 (u - v) = u - v := max_eq_right (sub_nonneg.mpr h.le)
    rw [hm, sq, mul_div_assoc]
    have hpos : 0 < u + v := by linarith
    have hfrac : (u - v) / (u + v) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    nlinarith

private lemma posDiscrTerm_le_abs_sub {u v : ℝ} (hv : 0 ≤ v) :
    posDiscrTerm u v ≤ |u - v| :=
  (posDiscrTerm_le_max_sub hv).trans (max_le (abs_nonneg _) (le_abs_self _))

private lemma posDiscrTerm_eq_ite (u v : ℝ) :
    posDiscrTerm u v = if v < u then (u - v) ^ 2 / (u + v) else 0 := by
  unfold posDiscrTerm
  split_ifs with h
  · rw [max_eq_right (sub_nonneg.mpr h.le)]
  · push Not at h
    rw [max_eq_left (sub_nonpos.mpr h)]
    simp

private lemma posDiscrTerm_smul {c u v : ℝ} (hc : 0 ≤ c) :
    posDiscrTerm (c * u) (c * v) = c * posDiscrTerm u v := by
  unfold posDiscrTerm
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp
  · have hmax : max 0 (c * u - c * v) = c * max 0 (u - v) := by
      have hm := mul_max_of_nonneg 0 (u - v) hc
      rw [mul_zero, mul_sub] at hm
      exact hm.symm
    rw [hmax]
    by_cases huv : u + v = 0
    · have hcu : c * u + c * v = 0 := by
        calc
          c * u + c * v = c * (u + v) := by ring
          _ = 0 := by simp [huv]
      simp [huv, hcu]
    · have hcu : c * u + c * v = c * (u + v) := by ring
      rw [hcu, mul_pow, sq c, mul_assoc, mul_div_mul_left _ _ hcpos.ne', mul_div_assoc]

private lemma posDiscrTerm_add_le {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁) (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂) :
    posDiscrTerm (u₁ + u₂) (v₁ + v₂) ≤ posDiscrTerm u₁ v₁ + posDiscrTerm u₂ v₂ := by
  have ha₁ : 0 ≤ max 0 (u₁ - v₁) := le_max_left _ _
  have ha₂ : 0 ≤ max 0 (u₂ - v₂) := le_max_left _ _
  have hle : max 0 (u₁ + u₂ - (v₁ + v₂)) ≤ max 0 (u₁ - v₁) + max 0 (u₂ - v₂) := by
    refine max_le (add_nonneg ha₁ ha₂) ?_
    have h1 : u₁ - v₁ ≤ max 0 (u₁ - v₁) := le_max_right _ _
    have h2 : u₂ - v₂ ≤ max 0 (u₂ - v₂) := le_max_right _ _
    linarith
  unfold posDiscrTerm
  by_cases hd₁ : u₁ + v₁ = 0
  · have hu₁0 : u₁ = 0 := by linarith
    have hv₁0 : v₁ = 0 := by linarith
    simp [hu₁0, hv₁0]
  · by_cases hd₂ : u₂ + v₂ = 0
    · have hu₂0 : u₂ = 0 := by linarith
      have hv₂0 : v₂ = 0 := by linarith
      simp [hu₂0, hv₂0]
    · have hp₁ : 0 < u₁ + v₁ := lt_of_le_of_ne (add_nonneg hu₁ hv₁) (Ne.symm hd₁)
      have hp₂ : 0 < u₂ + v₂ := lt_of_le_of_ne (add_nonneg hu₂ hv₂) (Ne.symm hd₂)
      have hp : 0 < u₁ + u₂ + (v₁ + v₂) := by linarith
      have hsq : max 0 (u₁ + u₂ - (v₁ + v₂)) ^ 2 ≤
          (max 0 (u₁ - v₁) + max 0 (u₂ - v₂)) ^ 2 :=
        pow_le_pow_left₀ (le_max_left _ _) hle 2
      calc
        max 0 (u₁ + u₂ - (v₁ + v₂)) ^ 2 / (u₁ + u₂ + (v₁ + v₂))
            ≤ (max 0 (u₁ - v₁) + max 0 (u₂ - v₂)) ^ 2 / ((u₁ + v₁) + (u₂ + v₂)) := by
              rw [show u₁ + u₂ + (v₁ + v₂) = (u₁ + v₁) + (u₂ + v₂) by ring]
              exact div_le_div_of_nonneg_right hsq (by positivity)
        _ ≤ max 0 (u₁ - v₁) ^ 2 / (u₁ + v₁) + max 0 (u₂ - v₂) ^ 2 / (u₂ + v₂) := by
              rw [div_add_div _ _ hp₁.ne' hp₂.ne', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [sq_nonneg (max 0 (u₁ - v₁) * (u₂ + v₂) - max 0 (u₂ - v₂) * (u₁ + v₁))]

private lemma posDiscrTerm_finset_sum_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    posDiscrTerm (∑ i ∈ s, u i) (∑ i ∈ s, v i) ≤ ∑ i ∈ s, posDiscrTerm (u i) (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [posDiscrTerm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    have hui : 0 ≤ u i := hu i (Finset.mem_insert_self i s)
    have hvi : 0 ≤ v i := hv i (Finset.mem_insert_self i s)
    have hus : 0 ≤ ∑ j ∈ s, u j :=
      Finset.sum_nonneg fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
    have hvs : 0 ≤ ∑ j ∈ s, v j :=
      Finset.sum_nonneg fun j hj ↦ hv j (Finset.mem_insert_of_mem hj)
    exact (posDiscrTerm_add_le hui hvi hus hvs).trans
      (add_le_add_right (ih (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hv j (Finset.mem_insert_of_mem hj))) _)

end Pointwise

section Definitions

variable {α β : Type*}

private lemma summable_abs_sub (μ ν : PMF α) :
    Summable (fun x ↦ |(μ x).toReal - (ν x).toReal|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun x ↦ (abs_sub _ _).trans (by
      rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]))
    ((summable_toReal μ).add (summable_toReal ν))

private lemma summable_max_sub (μ ν : PMF α) :
    Summable (fun x ↦ max 0 ((μ x).toReal - (ν x).toReal)) :=
  Summable.of_nonneg_of_le (fun _ ↦ le_max_left _ _)
    (fun _ ↦ max_le (abs_nonneg _) (le_abs_self _))
    (summable_abs_sub μ ν)

private lemma summable_posDiscrTerm (μ ν : PMF α) :
    Summable (fun x ↦ posDiscrTerm (μ x).toReal (ν x).toReal) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ posDiscrTerm_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun _ ↦ posDiscrTerm_le_abs_sub ENNReal.toReal_nonneg)
    (summable_abs_sub μ ν)

/-- The $\ell_1$ distance $\|\mu - \nu\|_1 = \sum_x |\mu(x) - \nu(x)|$ between two discrete
probability mass functions (`2` times total variation distance). -/
noncomputable def l1Dist (μ ν : PMF α) : ℝ :=
  ∑' x, |(μ x).toReal - (ν x).toReal|

/-- Positive triangular discrimination
$\Lambda(\mu, \nu) = \sum_{x : \mu(x) > \nu(x)} \frac{(\mu(x) - \nu(x))^2}{\mu(x) + \nu(x)}$
between two discrete probability mass functions. -/
noncomputable def posTriangularDiscr (μ ν : PMF α) : ℝ :=
  ∑' x, max 0 ((μ x).toReal - (ν x).toReal) ^ 2 / ((μ x).toReal + (ν x).toReal)

/-- Symmetric triangular discrimination $\Delta(\mu, \nu) = \Lambda(\mu, \nu) + \Lambda(\nu, \mu)$
between two discrete probability mass functions.
-/
noncomputable def triangularDiscr (μ ν : PMF α) : ℝ :=
  posTriangularDiscr μ ν + posTriangularDiscr ν μ

/-- Finite-sum formula for `l1Dist` on a `Fintype`. -/
theorem l1Dist_eq_sum [Fintype α] (μ ν : PMF α) :
    l1Dist μ ν = ∑ x, |(μ x).toReal - (ν x).toReal| :=
  tsum_fintype _

/-- Finite-sum formula for `posTriangularDiscr` on a `Fintype`. -/
theorem posTriangularDiscr_eq_sum [Fintype α] (μ ν : PMF α) :
    posTriangularDiscr μ ν =
      ∑ x, max 0 ((μ x).toReal - (ν x).toReal) ^ 2 / ((μ x).toReal + (ν x).toReal) :=
  tsum_fintype _

/-- Filtered finite-sum formula matching the classical definition
$\sum_{x : \mu(x) > \nu(x)} \frac{(\mu(x) - \nu(x))^2}{\mu(x) + \nu(x)}$. -/
theorem posTriangularDiscr_eq_sum_filter [Fintype α] (μ ν : PMF α) :
    posTriangularDiscr μ ν =
      ∑ x ∈ Finset.univ.filter (fun x ↦ (ν x).toReal < (μ x).toReal),
        ((μ x).toReal - (ν x).toReal) ^ 2 / ((μ x).toReal + (ν x).toReal) := by
  rw [posTriangularDiscr_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact posDiscrTerm_eq_ite _ _

/-- `l1Dist` is nonnegative. -/
theorem l1Dist_nonneg (μ ν : PMF α) : 0 ≤ l1Dist μ ν :=
  tsum_nonneg fun _ ↦ abs_nonneg _

/-- `l1Dist` is symmetric. -/
theorem l1Dist_symm (μ ν : PMF α) : l1Dist μ ν = l1Dist ν μ :=
  tsum_congr fun x ↦ abs_sub_comm (μ x).toReal (ν x).toReal

/-- `l1Dist μ μ = 0`. -/
@[simp]
theorem l1Dist_self (μ : PMF α) : l1Dist μ μ = 0 := by
  simp [l1Dist]

/-- `l1Dist μ ν ≤ 2` for any probability mass functions `μ, ν`. -/
theorem l1Dist_le_two (μ ν : PMF α) : l1Dist μ ν ≤ 2 := by
  calc
    l1Dist μ ν ≤ ∑' x, ((μ x).toReal + (ν x).toReal) :=
      Summable.tsum_le_tsum
        (fun x ↦ (abs_sub _ _).trans (by
          rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]))
        (summable_abs_sub μ ν) ((summable_toReal μ).add (summable_toReal ν))
    _ = (∑' x, (μ x).toReal) + ∑' x, (ν x).toReal :=
      Summable.tsum_add (summable_toReal μ) (summable_toReal ν)
    _ = 2 := by rw [tsum_toReal_eq_one μ, tsum_toReal_eq_one ν]; norm_num

/-- Positive triangular discrimination is nonnegative. -/
theorem posTriangularDiscr_nonneg (μ ν : PMF α) : 0 ≤ posTriangularDiscr μ ν :=
  tsum_nonneg fun _ ↦ posDiscrTerm_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- `posTriangularDiscr μ μ = 0`. -/
@[simp]
theorem posTriangularDiscr_self (μ : PMF α) : posTriangularDiscr μ μ = 0 := by
  simp [posTriangularDiscr]

/-- Symmetric triangular discrimination is nonnegative. -/
theorem triangularDiscr_nonneg (μ ν : PMF α) : 0 ≤ triangularDiscr μ ν :=
  add_nonneg (posTriangularDiscr_nonneg μ ν) (posTriangularDiscr_nonneg ν μ)

/-- Symmetric triangular discrimination is symmetric. -/
theorem triangularDiscr_symm (μ ν : PMF α) : triangularDiscr μ ν = triangularDiscr ν μ :=
  add_comm _ _

/-- `triangularDiscr μ μ = 0`. -/
@[simp]
theorem triangularDiscr_self (μ : PMF α) : triangularDiscr μ μ = 0 := by
  simp [triangularDiscr]

/-! ### Total-Variation / $\ell_1$ Sandwich Bounds -/

private lemma tsum_max_sub_eq_l1Dist_div_two (μ ν : PMF α) :
    (∑' x, max 0 ((μ x).toReal - (ν x).toReal)) = l1Dist μ ν / 2 := by
  have h1 : ∀ x, 2 * max 0 ((μ x).toReal - (ν x).toReal) =
      |(μ x).toReal - (ν x).toReal| + ((μ x).toReal - (ν x).toReal) := fun x ↦ by
    rcases le_or_gt ((μ x).toReal - (ν x).toReal) 0 with h | h
    · rw [max_eq_left h, abs_of_nonpos h]; ring
    · rw [max_eq_right h.le, abs_of_pos h]; ring
  have hsum_diff : (∑' x, ((μ x).toReal - (ν x).toReal)) = 0 := by
    rw [Summable.tsum_sub (summable_toReal μ) (summable_toReal ν),
      tsum_toReal_eq_one μ, tsum_toReal_eq_one ν, sub_self]
  have h2 : 2 * (∑' x, max 0 ((μ x).toReal - (ν x).toReal)) = l1Dist μ ν := by
    rw [← tsum_mul_left]
    simp_rw [h1]
    rw [Summable.tsum_add (summable_abs_sub μ ν)
      ((summable_toReal μ).sub (summable_toReal ν)), hsum_diff, add_zero]
    rfl
  linarith

/-- Upper bound $\Lambda(\mu, \nu) \le \|\mu - \nu\|_1 / 2$. -/
theorem posTriangularDiscr_le_l1Dist_div_two (μ ν : PMF α) :
    posTriangularDiscr μ ν ≤ l1Dist μ ν / 2 := by
  rw [← tsum_max_sub_eq_l1Dist_div_two]
  exact Summable.tsum_le_tsum
    (fun _ ↦ posDiscrTerm_le_max_sub ENNReal.toReal_nonneg)
    (summable_posDiscrTerm μ ν) (summable_max_sub μ ν)

/-- Upper bound $\Lambda(\mu, \nu) \le 1$. -/
theorem posTriangularDiscr_le_one (μ ν : PMF α) : posTriangularDiscr μ ν ≤ 1 := by
  have h1 := posTriangularDiscr_le_l1Dist_div_two μ ν
  have h2 := l1Dist_le_two μ ν
  linarith

/-- Upper bound $\Delta(\mu, \nu) \le \|\mu - \nu\|_1 \le 2$. -/
theorem triangularDiscr_le_l1Dist (μ ν : PMF α) : triangularDiscr μ ν ≤ l1Dist μ ν := by
  have h1 := posTriangularDiscr_le_l1Dist_div_two μ ν
  have h2 := posTriangularDiscr_le_l1Dist_div_two ν μ
  rw [l1Dist_symm ν μ] at h2
  unfold triangularDiscr
  linarith

/-- Cauchy--Schwarz lower bound $\|\mu - \nu\|_1^2 / 8 \le \Lambda(\mu, \nu)$. -/
theorem l1Dist_sq_div_eight_le_posTriangularDiscr (μ ν : PMF α) :
    l1Dist μ ν ^ 2 / 8 ≤ posTriangularDiscr μ ν := by
  have hcs_fin : ∀ s : Finset α,
      (∑ x ∈ s, max 0 ((μ x).toReal - (ν x).toReal)) ^ 2 ≤
        (∑ x ∈ s, posDiscrTerm (μ x).toReal (ν x).toReal) *
          ∑ x ∈ s, ((μ x).toReal + (ν x).toReal) := fun s ↦ by
    have hrew : ∀ x ∈ s, max 0 ((μ x).toReal - (ν x).toReal) =
        Real.sqrt (posDiscrTerm (μ x).toReal (ν x).toReal) *
          Real.sqrt ((μ x).toReal + (ν x).toReal) := fun x _ ↦ by
      unfold posDiscrTerm
      have hμ0 : 0 ≤ (μ x).toReal := ENNReal.toReal_nonneg
      have hν0 : 0 ≤ (ν x).toReal := ENNReal.toReal_nonneg
      have hden : 0 ≤ (μ x).toReal + (ν x).toReal := add_nonneg hμ0 hν0
      by_cases hd : (μ x).toReal + (ν x).toReal = 0
      · have hm : (μ x).toReal = 0 := by linarith
        have hn : (ν x).toReal = 0 := by linarith
        simp [hm, hn]
      · rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (le_max_left _ _), div_mul_cancel₀ _
          (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hden (Ne.symm hd)))]
    rw [Finset.sum_congr rfl hrew]
    calc
      (∑ x ∈ s, Real.sqrt (posDiscrTerm (μ x).toReal (ν x).toReal) *
          Real.sqrt ((μ x).toReal + (ν x).toReal)) ^ 2
          ≤ (∑ x ∈ s, Real.sqrt (posDiscrTerm (μ x).toReal (ν x).toReal) ^ 2) *
              ∑ x ∈ s, Real.sqrt ((μ x).toReal + (ν x).toReal) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq s _ _
      _ = (∑ x ∈ s, posDiscrTerm (μ x).toReal (ν x).toReal) *
            ∑ x ∈ s, ((μ x).toReal + (ν x).toReal) := by
            congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt ?_
            · exact posDiscrTerm_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
            · exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hsum_le_two : ∀ s : Finset α,
      ∑ x ∈ s, ((μ x).toReal + (ν x).toReal) ≤ 2 := fun s ↦ by
    calc
      ∑ x ∈ s, ((μ x).toReal + (ν x).toReal)
          ≤ ∑' x, ((μ x).toReal + (ν x).toReal) :=
            Summable.sum_le_tsum s
              (fun _ _ ↦ add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              ((summable_toReal μ).add (summable_toReal ν))
      _ = (∑' x, (μ x).toReal) + ∑' x, (ν x).toReal :=
            Summable.tsum_add (summable_toReal μ) (summable_toReal ν)
      _ = 2 := by rw [tsum_toReal_eq_one μ, tsum_toReal_eq_one ν]; norm_num
  have hfin_bound : ∀ s : Finset α,
      ∑ x ∈ s, max 0 ((μ x).toReal - (ν x).toReal) ≤ Real.sqrt (2 * posTriangularDiscr μ ν) := by
    intro s
    have hpd : ∑ x ∈ s, posDiscrTerm (μ x).toReal (ν x).toReal ≤ posTriangularDiscr μ ν :=
      Summable.sum_le_tsum s
        (fun _ _ ↦ posDiscrTerm_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (summable_posDiscrTerm μ ν)
    have hsq : (∑ x ∈ s, max 0 ((μ x).toReal - (ν x).toReal)) ^ 2 ≤
        2 * posTriangularDiscr μ ν := by
      calc
        (∑ x ∈ s, max 0 ((μ x).toReal - (ν x).toReal)) ^ 2
            ≤ (∑ x ∈ s, posDiscrTerm (μ x).toReal (ν x).toReal) *
                ∑ x ∈ s, ((μ x).toReal + (ν x).toReal) := hcs_fin s
        _ ≤ posTriangularDiscr μ ν * 2 :=
              mul_le_mul hpd (hsum_le_two s)
                (Finset.sum_nonneg fun _ _ ↦ add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (posTriangularDiscr_nonneg μ ν)
        _ = 2 * posTriangularDiscr μ ν := mul_comm _ _
    exact Real.le_sqrt_of_sq_le hsq
  have htsum : (∑' x, max 0 ((μ x).toReal - (ν x).toReal)) ≤
      Real.sqrt (2 * posTriangularDiscr μ ν) :=
    Summable.tsum_le_of_sum_le (summable_max_sub μ ν) hfin_bound
  rw [tsum_max_sub_eq_l1Dist_div_two] at htsum
  have hsq : (l1Dist μ ν / 2) ^ 2 ≤ Real.sqrt (2 * posTriangularDiscr μ ν) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (l1Dist_nonneg μ ν) (by positivity)) htsum 2
  rw [Real.sq_sqrt (mul_nonneg (by positivity) (posTriangularDiscr_nonneg μ ν))] at hsq
  linarith

/-- Complete two-sided sandwich
$0 \le \|\mu - \nu\|_1^2 / 8 \le \Lambda(\mu, \nu) \le \|\mu - \nu\|_1 / 2 \le 1$. -/
theorem posTriangularDiscr_bounds (μ ν : PMF α) :
    0 ≤ l1Dist μ ν ^ 2 / 8 ∧
      l1Dist μ ν ^ 2 / 8 ≤ posTriangularDiscr μ ν ∧
      posTriangularDiscr μ ν ≤ l1Dist μ ν / 2 ∧
      l1Dist μ ν / 2 ≤ 1 :=
  ⟨by positivity, l1Dist_sq_div_eight_le_posTriangularDiscr μ ν,
    posTriangularDiscr_le_l1Dist_div_two μ ν, by linarith [l1Dist_le_two μ ν]⟩

/-! ### Quadratic Inequality and Expectation Transfer -/

/-- quadratic inequality: if $|\eta| \le \sqrt{a(b + \eta)}$ with $a, b \ge 0$, then
$\eta \le a + 2b$. -/
theorem le_add_two_mul_of_abs_le_sqrt {η a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : |η| ≤ Real.sqrt (a * (b + η))) : η ≤ a + 2 * b := by
  by_cases hprod : a * (b + η) ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hprod] at h
    have hη : η = 0 := abs_nonpos_iff.mp h
    linarith
  · push Not at hprod
    have hsq : η ^ 2 ≤ a * (b + η) := by
      calc
        η ^ 2 = |η| ^ 2 := (sq_abs η).symm
        _ ≤ Real.sqrt (a * (b + η)) ^ 2 := pow_le_pow_left₀ (abs_nonneg η) h 2
        _ = a * (b + η) := Real.sq_sqrt hprod.le
    have hquad : (η - a / 2) ^ 2 ≤ (a / 2 + 2 * b) ^ 2 := by
      nlinarith
    have hpos : 0 ≤ a / 2 + 2 * b := by positivity
    have hsqrt := Real.sqrt_le_sqrt hquad
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hpos] at hsqrt
    linarith [le_abs_self (η - a / 2)]

/-- expectation transfer inequality for positive triangular discrimination: for any
nonnegative function $f : \alpha \to [0, M]$ on a finite type,
$\mathbb{E}_\mu[f] \le \Lambda(\mu, \nu) \cdot M + 6\,\mathbb{E}_\nu[f]$. -/
theorem expect_le_posTriangularDiscr_mul_add_six_mul [Fintype α] (μ ν : PMF α)
    {f : α → ℝ} {M : ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) (hM : 0 ≤ M) :
    (∑ x, (μ x).toReal * f x) ≤
      posTriangularDiscr μ ν * M + 6 * ∑ x, (ν x).toReal * f x := by
  set Eμ : ℝ := ∑ x, (μ x).toReal * f x
  set Eν : ℝ := ∑ x, (ν x).toReal * f x
  set η : ℝ := Eμ - Eν
  have hEμ : 0 ≤ Eμ := Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf0 x)
  have hEν : 0 ≤ Eν := Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf0 x)
  let termA (x : α) : ℝ :=
    if (μ x).toReal + (ν x).toReal = 0 then 0
    else ((μ x).toReal - (ν x).toReal) ^ 2 * f x / ((μ x).toReal + (ν x).toReal)
  have htermA_nonneg : ∀ x, 0 ≤ termA x := fun x ↦ by
    dsimp [termA]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (hf0 x))
        (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have habs_le : |η| ≤ ∑ x, |(μ x).toReal - (ν x).toReal| * f x := by
    have hdiff : η = ∑ x, ((μ x).toReal - (ν x).toReal) * f x := by
      simp only [η, Eμ, Eν, sub_mul, Finset.sum_sub_distrib]
    rw [hdiff]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun x _ ↦ by
      rw [abs_mul, abs_of_nonneg (hf0 x)]
  have hrew : ∀ x, |(μ x).toReal - (ν x).toReal| * f x =
      Real.sqrt (termA x) * Real.sqrt (((μ x).toReal + (ν x).toReal) * f x) := fun x ↦ by
    have hμ0 : 0 ≤ (μ x).toReal := ENNReal.toReal_nonneg
    have hν0 : 0 ≤ (ν x).toReal := ENNReal.toReal_nonneg
    dsimp [termA]
    split_ifs with hd
    · have hm : (μ x).toReal = 0 := by linarith
      have hn : (ν x).toReal = 0 := by linarith
      simp [hm, hn]
    · have hden : 0 < (μ x).toReal + (ν x).toReal :=
        lt_of_le_of_ne (add_nonneg hμ0 hν0) (Ne.symm hd)
      have hden_ne : Real.sqrt ((μ x).toReal + (ν x).toReal) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr hden
      rw [Real.sqrt_div (mul_nonneg (sq_nonneg _) (hf0 x)),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_mul hden.le]
      field_simp [hden_ne]
      rw [Real.sq_sqrt (hf0 x)]
  have hcs : (∑ x, |(μ x).toReal - (ν x).toReal| * f x) ^ 2 ≤
      (∑ x, termA x) * ∑ x, ((μ x).toReal + (ν x).toReal) * f x := by
    simp_rw [hrew]
    calc
      (∑ x, Real.sqrt (termA x) * Real.sqrt (((μ x).toReal + (ν x).toReal) * f x)) ^ 2
          ≤ (∑ x, Real.sqrt (termA x) ^ 2) *
              ∑ x, Real.sqrt (((μ x).toReal + (ν x).toReal) * f x) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ x, termA x) * ∑ x, ((μ x).toReal + (ν x).toReal) * f x := by
            congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt ?_
            · exact htermA_nonneg x
            · exact mul_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hf0 x)
  have htermA_bound : ∀ x, termA x ≤
      posDiscrTerm (μ x).toReal (ν x).toReal * M + (ν x).toReal * f x := fun x ↦ by
    have hμ0 : 0 ≤ (μ x).toReal := ENNReal.toReal_nonneg
    have hν0 : 0 ≤ (ν x).toReal := ENNReal.toReal_nonneg
    dsimp [termA]
    split_ifs with hd
    · exact add_nonneg (mul_nonneg (posDiscrTerm_nonneg hμ0 hν0) hM) (mul_nonneg hν0 (hf0 x))
    · have hden : 0 < (μ x).toReal + (ν x).toReal :=
        lt_of_le_of_ne (add_nonneg hμ0 hν0) (Ne.symm hd)
      rcases le_or_gt (ν x).toReal (μ x).toReal with hle | hlt
      · have hpd : posDiscrTerm (μ x).toReal (ν x).toReal =
            ((μ x).toReal - (ν x).toReal) ^ 2 / ((μ x).toReal + (ν x).toReal) := by
          unfold posDiscrTerm
          rw [max_eq_right (sub_nonneg.mpr hle)]
        have h1 : ((μ x).toReal - (ν x).toReal) ^ 2 * f x / ((μ x).toReal + (ν x).toReal) ≤
            posDiscrTerm (μ x).toReal (ν x).toReal * M := by
          rw [hpd, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hfM x) (sq_nonneg _)) hden.le
        linarith [mul_nonneg hν0 (hf0 x)]
      · have h2 : ((μ x).toReal - (ν x).toReal) ^ 2 * f x / ((μ x).toReal + (ν x).toReal) ≤
            (ν x).toReal * f x := by
          rw [div_le_iff₀ hden]
          have hsq : ((μ x).toReal - (ν x).toReal) ^ 2 ≤
              (ν x).toReal * ((μ x).toReal + (ν x).toReal) := by
            nlinarith
          nlinarith [hf0 x]
        linarith [mul_nonneg (posDiscrTerm_nonneg hμ0 hν0) hM]
  have hsumA : ∑ x, termA x ≤ posTriangularDiscr μ ν * M + Eν := by
    calc
      ∑ x, termA x ≤ ∑ x, (posDiscrTerm (μ x).toReal (ν x).toReal * M + (ν x).toReal * f x) :=
        Finset.sum_le_sum fun x _ ↦ htermA_bound x
      _ = (∑ x, posDiscrTerm (μ x).toReal (ν x).toReal) * M + Eν := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = posTriangularDiscr μ ν * M + Eν := by
        rw [posTriangularDiscr_eq_sum]; rfl
  have hsumB : ∑ x, ((μ x).toReal + (ν x).toReal) * f x = 2 * Eν + η := by
    have hsplit : ∑ x, ((μ x).toReal + (ν x).toReal) * f x = Eμ + Eν := by
      simp only [Eμ, Eν, add_mul, Finset.sum_add_distrib]
    linarith [hsplit]
  have ha : 0 ≤ posTriangularDiscr μ ν * M + Eν :=
    add_nonneg (mul_nonneg (posTriangularDiscr_nonneg μ ν) hM) hEν
  have hb : 0 ≤ 2 * Eν := by positivity
  have hη_sq : η ^ 2 ≤ (posTriangularDiscr μ ν * M + Eν) * (2 * Eν + η) := by
    calc
      η ^ 2 = |η| ^ 2 := (sq_abs η).symm
      _ ≤ (∑ x, |(μ x).toReal - (ν x).toReal| * f x) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg η) habs_le 2
      _ ≤ (∑ x, termA x) * ∑ x, ((μ x).toReal + (ν x).toReal) * f x := hcs
      _ ≤ (posTriangularDiscr μ ν * M + Eν) * (2 * Eν + η) := by
            rw [hsumB]
            exact mul_le_mul_of_nonneg_right hsumA (by linarith)
  have hη_sqrt : |η| ≤ Real.sqrt ((posTriangularDiscr μ ν * M + Eν) * (2 * Eν + η)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hη_sq
  have htrick := le_add_two_mul_of_abs_le_sqrt ha hb hη_sqrt
  linarith

/-- expectation transfer inequality in `sup'` form on a nonempty finite type:
$\mathbb{E}_\mu[f] \le \Lambda(\mu, \nu) \cdot \max_{x} f(x) + 6\,\mathbb{E}_\nu[f]$. -/
theorem expect_le_posTriangularDiscr_mul_sup_add_six_mul [Fintype α] [Nonempty α]
    (μ ν : PMF α) {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) :
    (∑ x, (μ x).toReal * f x) ≤
      posTriangularDiscr μ ν * Finset.univ.sup' Finset.univ_nonempty f +
        6 * ∑ x, (ν x).toReal * f x := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  refine expect_le_posTriangularDiscr_mul_add_six_mul μ ν hf0
    (fun x ↦ Finset.le_sup' f (Finset.mem_univ x)) ?_
  exact (hf0 x₀).trans (Finset.le_sup' f (Finset.mem_univ x₀))

/-! ### Joint Convexity over Mixtures and Data Processing -/

/-- Joint convexity of positive triangular discrimination over finite mixtures (`PMF.bind`):
$\Lambda(\sum_a w(a)\mu_a, \sum_a w(a)\nu_a) \le \sum_a w(a) \Lambda(\mu_a, \nu_a)$. -/
theorem posTriangularDiscr_bind_le [Fintype α] [Finite β]
    (w : PMF α) (μ ν : α → PMF β) :
    posTriangularDiscr (w.bind μ) (w.bind ν) ≤
      ∑ a, (w a).toReal * posTriangularDiscr (μ a) (ν a) := by
  let _ := Fintype.ofFinite β
  have hbind_toReal : ∀ (κ : α → PMF β) (b : β),
      ((w.bind κ) b).toReal = ∑ a, (w a).toReal * (κ a b).toReal := fun κ b ↦ by
    rw [_root_.PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
    · intro a _
      exact ENNReal.mul_ne_top (_root_.PMF.apply_ne_top w a) (_root_.PMF.apply_ne_top (κ a) b)
  calc
    posTriangularDiscr (w.bind μ) (w.bind ν)
        = ∑ b, posDiscrTerm ((w.bind μ) b).toReal ((w.bind ν) b).toReal :=
          posTriangularDiscr_eq_sum _ _
    _ = ∑ b, posDiscrTerm (∑ a, (w a).toReal * (μ a b).toReal)
          (∑ a, (w a).toReal * (ν a b).toReal) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hbind_toReal μ b, hbind_toReal ν b]
    _ ≤ ∑ b, ∑ a, posDiscrTerm ((w a).toReal * (μ a b).toReal)
          ((w a).toReal * (ν a b).toReal) := by
          refine Finset.sum_le_sum fun b _ ↦ posDiscrTerm_finset_sum_le Finset.univ _ _
            (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = ∑ b, ∑ a, (w a).toReal * posDiscrTerm (μ a b).toReal (ν a b).toReal := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
            posDiscrTerm_smul ENNReal.toReal_nonneg
    _ = ∑ a, (w a).toReal * posTriangularDiscr (μ a) (ν a) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum, posTriangularDiscr_eq_sum]; rfl

/-- Data-processing inequality for positive triangular discrimination under pushforward
(`PMF.map`). -/
theorem posTriangularDiscr_map_le [Finite α] [Finite β]
    (μ ν : PMF α) (g : α → β) :
    posTriangularDiscr (_root_.PMF.map g μ) (_root_.PMF.map g ν) ≤ posTriangularDiscr μ ν := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  have hmap_toReal : ∀ (κ : PMF α) (b : β),
      ((_root_.PMF.map g κ) b).toReal = ∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), (κ a).toReal :=
    fun κ b ↦ by
      rw [_root_.PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases h : b = g a
        · simp [h]
        · have h' : g a ≠ b := fun h' ↦ h h'.symm
          simp [h, h']
      · intro a _
        split_ifs
        · exact _root_.PMF.apply_ne_top κ a
        · exact ENNReal.zero_ne_top
  calc
    posTriangularDiscr (_root_.PMF.map g μ) (_root_.PMF.map g ν)
        = ∑ b, posDiscrTerm ((_root_.PMF.map g μ) b).toReal ((_root_.PMF.map g ν) b).toReal :=
          posTriangularDiscr_eq_sum _ _
    _ = ∑ b, posDiscrTerm (∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), (μ a).toReal)
          (∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), (ν a).toReal) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hmap_toReal μ b, hmap_toReal ν b]
    _ ≤ ∑ b, ∑ a ∈ Finset.univ.filter (fun a ↦ g a = b),
          posDiscrTerm (μ a).toReal (ν a).toReal :=
          Finset.sum_le_sum fun b _ ↦ posDiscrTerm_finset_sum_le _ _ _
            (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ ENNReal.toReal_nonneg)
    _ = posTriangularDiscr μ ν := by
          rw [Finset.sum_fiberwise Finset.univ g, posTriangularDiscr_eq_sum]
          rfl

/-- Data-processing inequality for `l1Dist` under pushforward (`PMF.map`). -/
theorem l1Dist_map_le [Finite α] [Finite β] (μ ν : PMF α) (g : α → β) :
    l1Dist (_root_.PMF.map g μ) (_root_.PMF.map g ν) ≤ l1Dist μ ν := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  have hmap_toReal : ∀ (κ : PMF α) (b : β),
      ((_root_.PMF.map g κ) b).toReal = ∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), (κ a).toReal :=
    fun κ b ↦ by
      rw [_root_.PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases h : b = g a
        · simp [h]
        · have h' : g a ≠ b := fun h' ↦ h h'.symm
          simp [h, h']
      · intro a _
        split_ifs
        · exact _root_.PMF.apply_ne_top κ a
        · exact ENNReal.zero_ne_top
  calc
    l1Dist (_root_.PMF.map g μ) (_root_.PMF.map g ν)
        = ∑ b, |((_root_.PMF.map g μ) b).toReal - ((_root_.PMF.map g ν) b).toReal| :=
          l1Dist_eq_sum _ _
    _ = ∑ b, |∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), ((μ a).toReal - (ν a).toReal)| := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hmap_toReal μ b, hmap_toReal ν b, Finset.sum_sub_distrib]
    _ ≤ ∑ b, ∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), |(μ a).toReal - (ν a).toReal| :=
          Finset.sum_le_sum fun b _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = l1Dist μ ν := by
          rw [Finset.sum_fiberwise Finset.univ g, l1Dist_eq_sum]

/-! ### Private Non-Degenerate Sanity Check -/

private theorem posTriangularDiscr_pure_ne_example :
    posTriangularDiscr (PMF.pure (0 : Fin 3)) (PMF.pure (1 : Fin 3)) = 1 := by
  rw [posTriangularDiscr_eq_sum, Fin.sum_univ_three]
  simp [PMF.pure_apply]

end Definitions

end Cslib.Probability.PMF
