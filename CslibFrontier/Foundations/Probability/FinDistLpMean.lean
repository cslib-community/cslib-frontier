/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.FinDist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted `L^p` Means on Finite Probability Distributions

This module defines the generalized `L^p` power mean `Cslib.Probability.finLpMean` on a finite
discrete probability distribution `Cslib.Probability.FinDist ℝ α` for every real exponent `p ∈ ℝ`
(including negative exponents and the geometric mean `exp (E_μ[log f])` at `p = 0`), without
pulling in `MeasureTheory`.

For measure-theoretic bridges (`lpMean_toPMF_toMeasure_eq_finLpMean`), exponent monotonicity,
weighted reverse Hölder duality, and reverse Minkowski inequalities, see
`CslibFrontier.Foundations.Probability.ReverseHypercontractivity.WeightedReverseHolder`.

## Main definitions

* `Cslib.Probability.finLpMean`: generalized `L^p` mean `(E_μ[|f|^p]) ^ p⁻¹` for `p ≠ 0` and
  geometric mean `Real.exp (E_μ[Real.log f])` for `p = 0`
  [MosselOleszkiewiczSen2013, Definition 1.1, p. 3].

## Main results

* `Cslib.Probability.finLpMean_zero`, `Cslib.Probability.finLpMean_of_ne_zero`,
  `Cslib.Probability.finLpMean_of_nonneg`: definitional unfolding rules.
* `Cslib.Probability.finLpMean_nonneg`, `Cslib.Probability.finLpMean_pos`: nonnegativity and
  positivity for strictly positive functions.
* `Cslib.Probability.finLpMean_const`, `Cslib.Probability.finLpMean_one`,
  `Cslib.Probability.finLpMean_two`, `Cslib.Probability.finLpMean_two_sq`,
  `Cslib.Probability.finLpMean_rpow`, `Cslib.Probability.finLpMean_indicator_one`: basic
  evaluations at constants, `p = 1`, `p = 2`, `p`-th power, and indicators.
* `Cslib.Probability.expect_mul_le_finLpMean_two`: weighted Cauchy-Schwarz inequality
  `E_μ[f * g] ≤ ‖f‖_2 * ‖g‖_2`.
* `Cslib.Probability.finLpMean_const_mul_of_pos`, `Cslib.Probability.finLpMean_const_mul`,
  `Cslib.Probability.finLpMean_neg_inv`, `Cslib.Probability.finLpMean_mono`,
  `Cslib.Probability.finLpMean_prod`, `Cslib.Probability.finLpMean_rpow_apply`: homogeneity,
  duality inversion, pointwise monotonicity, product factorization, and power scaling.

## References

* [E. Mossel, K. Oleszkiewicz, A. Sen, *On Reverse Hypercontractivity*][MosselOleszkiewiczSen2013]
-/

public section

namespace Cslib.Probability

open Finset
open scoped BigOperators

section FinLpMean

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Expectation of a strictly positive function under any `FinDist ℝ α` is strictly positive. -/
theorem FinDist.expect_pos_of_pos (μ : FinDist ℝ α) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    0 < μ.expect f := by
  have hex : ∃ x, 0 < μ.pmf x := by
    by_contra hall
    push Not at hall
    have h0 : ∑ x, μ.pmf x = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (hall x) (μ.nonneg x)
    linarith [μ.sum_eq_one]
  obtain ⟨x₀, hx₀⟩ := hex
  exact Finset.sum_pos' (fun x _ => mul_nonneg (μ.nonneg x) (hf x).le)
    ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (hf x₀)⟩

/-- Generalized **`L^p` mean** on a finite probability space `(α, μ)`
[MosselOleszkiewiczSen2013, Definition 1.1, p. 3]: `(E_μ[|f|^p]) ^ p⁻¹` for `p ≠ 0`, and the
geometric mean `exp (E_μ[log f])` for `p = 0`. -/
noncomputable def finLpMean (μ : FinDist ℝ α) (p : ℝ) (f : α → ℝ) : ℝ :=
  if p = 0 then Real.exp (μ.expect fun x => Real.log (f x))
  else (μ.expect fun x => |f x| ^ p) ^ p⁻¹

/-- At `p = 0`, `finLpMean` is the geometric mean `exp (E_μ[log f])`. -/
@[simp, scoped grind =]
theorem finLpMean_zero (μ : FinDist ℝ α) (f : α → ℝ) :
    finLpMean μ 0 f = Real.exp (μ.expect fun x => Real.log (f x)) := by simp [finLpMean]

/-- For `p ≠ 0`, `finLpMean` is `(E_μ[|f|^p]) ^ (1 / p)`. -/
@[scoped grind =]
theorem finLpMean_of_ne_zero (μ : FinDist ℝ α) {p : ℝ} (hp : p ≠ 0) (f : α → ℝ) :
    finLpMean μ p f = (μ.expect fun x => |f x| ^ p) ^ p⁻¹ := by simp [finLpMean, hp]

/-- For a nonnegative function and `p ≠ 0`, `finLpMean` needs no absolute values. -/
theorem finLpMean_of_nonneg (μ : FinDist ℝ α) {p : ℝ} (hp : p ≠ 0) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : finLpMean μ p f = (μ.expect fun x => f x ^ p) ^ p⁻¹ := by
  simp only [finLpMean_of_ne_zero μ hp, abs_of_nonneg (hf _)]

/-- `finLpMean` is always nonnegative. -/
theorem finLpMean_nonneg (μ : FinDist ℝ α) (p : ℝ) (f : α → ℝ) : 0 ≤ finLpMean μ p f := by
  by_cases hp : p = 0
  · subst hp
    rw [finLpMean_zero]
    exact (Real.exp_pos _).le
  · rw [finLpMean_of_ne_zero μ hp]
    exact Real.rpow_nonneg (μ.expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p) _

scoped grind_pattern finLpMean_nonneg => finLpMean μ p f

/-- `finLpMean` of a strictly positive function is strictly positive for every `p ∈ ℝ`. -/
theorem finLpMean_pos (μ : FinDist ℝ α) (p : ℝ) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    0 < finLpMean μ p f := by
  by_cases hp : p = 0
  · subst hp
    rw [finLpMean_zero]
    exact Real.exp_pos _
  · rw [finLpMean_of_nonneg μ hp fun x => (hf x).le]
    exact Real.rpow_pos_of_pos (μ.expect_pos_of_pos fun x => Real.rpow_pos_of_pos (hf x) p) _

/-- `finLpMean` of a positive constant is that constant. -/
@[simp]
theorem finLpMean_const (μ : FinDist ℝ α) (p : ℝ) {c : ℝ} (hc : 0 < c) :
    finLpMean μ p (fun _ => c) = c := by
  by_cases hp : p = 0
  · subst hp
    rw [finLpMean_zero, μ.expect_const, Real.exp_log hc]
  · rw [finLpMean_of_ne_zero μ hp, μ.expect_const, abs_of_pos hc, Real.rpow_rpow_inv hc.le hp]

/-- At `p = 1`, `finLpMean` is `E_μ[|f|]`. -/
@[simp, scoped grind =]
theorem finLpMean_one (μ : FinDist ℝ α) (f : α → ℝ) :
    finLpMean μ 1 f = μ.expect fun x => |f x| := by
  simp [finLpMean_of_ne_zero μ one_ne_zero]

/-- At `p = 2`, `finLpMean` is the root mean square `√(E_μ[f²])`. -/
theorem finLpMean_two (μ : FinDist ℝ α) (f : α → ℝ) :
    finLpMean μ 2 f = √(μ.expect fun x => f x ^ 2) := by
  have h (x : α) : |f x| ^ (2 : ℝ) = f x ^ 2 := by rw [Real.rpow_two, sq_abs]
  simp only [finLpMean_of_ne_zero μ two_ne_zero, h, Real.sqrt_eq_rpow, one_div]

/-- The square of `finLpMean μ 2 f` is the second moment `E_μ[f²]`. -/
theorem finLpMean_two_sq (μ : FinDist ℝ α) (f : α → ℝ) :
    finLpMean μ 2 f ^ 2 = μ.expect fun x => f x ^ 2 := by
  rw [finLpMean_two, Real.sq_sqrt (μ.expect_nonneg fun _ => sq_nonneg _)]

/-- Raising `finLpMean μ p f` to the `p`-th power recovers `E_μ[|f|^p]` for `p ≠ 0`. -/
theorem finLpMean_rpow (μ : FinDist ℝ α) {p : ℝ} (hp : p ≠ 0) (f : α → ℝ) :
    finLpMean μ p f ^ p = μ.expect fun x => |f x| ^ p := by
  rw [finLpMean_of_ne_zero μ hp]
  exact Real.rpow_inv_rpow (μ.expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p) hp

/-- Weighted Cauchy-Schwarz on `FinDist ℝ α`: `E_μ[f * g] ≤ ‖f‖_2 * ‖g‖_2`. -/
theorem expect_mul_le_finLpMean_two (μ : FinDist ℝ α) (f g : α → ℝ) :
    μ.expect (fun x => f x * g x) ≤ finLpMean μ 2 f * finLpMean μ 2 g := by
  rw [finLpMean_two, finLpMean_two, ← Real.sqrt_mul (μ.expect_nonneg fun _ => sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun x => √(μ.pmf x) * f x) (fun x => √(μ.pmf x) * g x)
  have h1 : ∑ x, (√(μ.pmf x) * f x) * (√(μ.pmf x) * g x) = μ.expect fun x => f x * g x :=
    sum_congr rfl fun x _ => by
      calc √(μ.pmf x) * f x * (√(μ.pmf x) * g x)
          = (√(μ.pmf x) * √(μ.pmf x)) * (f x * g x) := by ring
        _ = μ.pmf x * (f x * g x) := by rw [Real.mul_self_sqrt (μ.nonneg x)]
  have h2 (h : α → ℝ) : ∑ x, (√(μ.pmf x) * h x) ^ 2 = μ.expect fun x => h x ^ 2 :=
    sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (μ.nonneg x)]
  rwa [h1, h2 f, h2 g] at hcs

/-- For `0 < p`, `finLpMean` of a set indicator is its probability to the power `p⁻¹`. -/
theorem finLpMean_indicator_one (μ : FinDist ℝ α) {p : ℝ} (hp : 0 < p) (A : Set α) :
    finLpMean μ p (A.indicator 1) = (μ.prob (· ∈ A)) ^ p⁻¹ := by
  classical
  rw [finLpMean_of_ne_zero μ hp.ne', μ.prob_eq_expect_ite (· ∈ A)]
  congr 1
  refine μ.expect_congr fun x => ?_
  by_cases hx : x ∈ A <;> simp [hx, Real.zero_rpow hp.ne']

/-- Positive homogeneity `finLpMean μ p (c * f) = c * finLpMean μ p f` for `c > 0`, `f > 0`. -/
theorem finLpMean_const_mul_of_pos (μ : FinDist ℝ α) (p : ℝ) {c : ℝ} (hc : 0 < c) {f : α → ℝ}
    (hf : ∀ x, 0 < f x) : finLpMean μ p (fun x => c * f x) = c * finLpMean μ p f := by
  by_cases hp : p = 0
  · subst hp
    have hlog : (fun x => Real.log (c * f x)) = fun x => Real.log c + Real.log (f x) :=
      funext fun x => Real.log_mul hc.ne' (hf x).ne'
    rw [finLpMean_zero, finLpMean_zero, hlog, μ.expect_add, μ.expect_const, Real.exp_add,
      Real.exp_log hc]
  · rw [finLpMean_of_ne_zero μ hp, finLpMean_of_ne_zero μ hp]
    have hmul : (fun x => |c * f x| ^ p) = fun x => c ^ p * |f x| ^ p :=
      funext fun x => by rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
    rw [hmul, μ.expect_const_mul,
      Real.mul_rpow (Real.rpow_nonneg hc.le p)
        (μ.expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p),
      Real.rpow_rpow_inv hc.le hp]

/-- Absolute homogeneity `finLpMean μ p (c * f) = |c| * finLpMean μ p f` for `p ≠ 0`. -/
theorem finLpMean_const_mul (μ : FinDist ℝ α) {p : ℝ} (hp : p ≠ 0) (c : ℝ) (f : α → ℝ) :
    finLpMean μ p (fun x => c * f x) = |c| * finLpMean μ p f := by
  rw [finLpMean_of_ne_zero μ hp, finLpMean_of_ne_zero μ hp]
  have hmul : (fun x => |c * f x| ^ p) = fun x => |c| ^ p * |f x| ^ p :=
    funext fun x => by rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [hmul, μ.expect_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) p)
      (μ.expect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p),
    Real.rpow_rpow_inv (abs_nonneg c) hp]

/-- Reciprocal identity `finLpMean μ (-p) (f⁻¹) = (finLpMean μ p f)⁻¹` for positive `f`. -/
theorem finLpMean_neg_inv (μ : FinDist ℝ α) (p : ℝ) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    finLpMean μ (-p) (fun x => (f x)⁻¹) = (finLpMean μ p f)⁻¹ := by
  by_cases hp : p = 0
  · subst hp
    simp only [neg_zero, finLpMean_zero, Real.log_inv, μ.expect_neg, Real.exp_neg]
  · have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
    rw [finLpMean_of_nonneg μ hnp fun x => (inv_pos.mpr (hf x)).le,
      finLpMean_of_nonneg μ hp fun x => (hf x).le]
    have hpow : (fun x => (f x)⁻¹ ^ (-p)) = fun x => f x ^ p :=
      funext fun x => by rw [Real.inv_rpow (hf x).le, Real.rpow_neg (hf x).le, inv_inv]
    rw [hpow, inv_neg, Real.rpow_neg (μ.expect_nonneg fun x => Real.rpow_nonneg (hf x).le p)]

/-- Pointwise monotonicity of `finLpMean` for positive functions and any real exponent `p`. -/
theorem finLpMean_mono (μ : FinDist ℝ α) (p : ℝ) {f g : α → ℝ} (hf : ∀ x, 0 < f x)
    (hfg : ∀ x, f x ≤ g x) : finLpMean μ p f ≤ finLpMean μ p g := by
  have hg : ∀ x, 0 < g x := fun x => (hf x).trans_le (hfg x)
  by_cases hp : p = 0
  · subst hp
    rw [finLpMean_zero, finLpMean_zero]
    exact Real.exp_le_exp.mpr (μ.expect_mono fun x => Real.log_le_log (hf x) (hfg x))
  · rw [finLpMean_of_nonneg μ hp fun x => (hf x).le,
      finLpMean_of_nonneg μ hp fun x => (hg x).le]
    rcases lt_or_gt_of_ne hp with hneg | hpos
    · exact Real.rpow_le_rpow_of_nonpos
        (μ.expect_pos_of_pos fun x => Real.rpow_pos_of_pos (hg x) p)
        (μ.expect_mono fun x => Real.rpow_le_rpow_of_nonpos (hf x) (hfg x) hneg.le)
        (inv_nonpos.mpr hneg.le)
    · exact Real.rpow_le_rpow
        (μ.expect_nonneg fun x => Real.rpow_nonneg (hf x).le p)
        (μ.expect_mono fun x => Real.rpow_le_rpow (hf x).le (hfg x) hpos.le)
        (inv_nonneg.mpr hpos.le)

/-- On a product distribution `μ.prod ν`, `finLpMean` equals the iterated `finLpMean`. -/
theorem finLpMean_prod (μ : FinDist ℝ α) (ν : FinDist ℝ β) (p : ℝ) (f : α × β → ℝ) :
    finLpMean (μ.prod ν) p f = finLpMean μ p (fun a => finLpMean ν p (fun b => f (a, b))) := by
  by_cases hp : p = 0
  · subst hp
    simp only [finLpMean_zero, Real.log_exp, FinDist.expect_prod]
  · rw [finLpMean_of_ne_zero _ hp, finLpMean_of_ne_zero _ hp, FinDist.expect_prod]
    congr 1
    refine μ.expect_congr fun a => ?_
    rw [abs_of_nonneg (finLpMean_nonneg ν p _), finLpMean_rpow ν hp]

/-- Power-scaling identity for `finLpMean`: for any `p, r ∈ ℝ` (including `p = 0` or `r = 0`) and
positive `f`, `‖f ^ p‖_r = ‖f‖_{p * r} ^ p`. -/
theorem finLpMean_rpow_apply (μ : FinDist ℝ α) (p r : ℝ) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    finLpMean μ r (fun x => f x ^ p) = finLpMean μ (p * r) f ^ p := by
  by_cases hp : p = 0
  · subst hp
    simp [finLpMean_const μ r one_pos]
  by_cases hr : r = 0
  · subst hr
    rw [mul_zero, finLpMean_zero, finLpMean_zero, Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp]
    simp only [Real.log_rpow (hf _)]
    rw [μ.expect_const_mul, mul_comm]
  · have hpr : p * r ≠ 0 := mul_ne_zero hp hr
    rw [finLpMean_of_nonneg μ hr fun x => (Real.rpow_pos_of_pos (hf x) p).le,
      finLpMean_of_nonneg μ hpr fun x => (hf x).le,
      ← Real.rpow_mul (μ.expect_pos_of_pos fun x => Real.rpow_pos_of_pos (hf x) (p * r)).le]
    have hpow : (fun x => (f x ^ p) ^ r) = fun x => f x ^ (p * r) :=
      funext fun x => (Real.rpow_mul (hf x).le p r).symm
    rw [hpow]
    congr 1
    have hmul : (p * r)⁻¹ * p = r⁻¹ := by
      rw [mul_inv, mul_comm p⁻¹ r⁻¹, mul_assoc, inv_mul_cancel₀ hp, mul_one]
    exact hmul.symm

end FinLpMean

end Cslib.Probability
