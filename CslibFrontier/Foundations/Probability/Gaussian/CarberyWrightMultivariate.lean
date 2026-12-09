/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Invariance
public import CslibFrontier.Foundations.Probability.Gaussian.Real
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.ConvexCap
import CslibFrontier.Foundations.Probability.Gaussian.Hermite
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.PiLinear
import CslibFrontier.Foundations.Probability.Gaussian.PolynomialDense
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import CslibFrontier.Foundations.Probability.LevyDistance
import CslibFrontier.Foundations.Probability.Multilinear.Invariance
import CslibFrontier.Foundations.RingTheory.Polynomial.Hermite
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Multivariate Carbery–Wright anticoncentration and O'Donnell's CDF invariance principle

This file proves multivariate Gaussian polynomial anticoncentration after
[Carbery and Wright][CarberyWright2001] and
applies it to complete the all-degree CDF invariance principle on the Boolean hypercube
([O'Donnell, §11.6, Theorem 11.71, p. 364][ODonnell2014]):

1. **Vector and scalar Carbery–Wright anticoncentration.** For any degree-`d` (`d ≥ 1`)
   vector-valued polynomial `P : Fin m → MvPolynomial (Fin n) ℝ` with positive mean squared norm
   `M₂ = E[‖P(X)‖²]` under `X ~ N(0, Iₙ)` and any `ε ≥ 0`,
   `Pr[‖P(X)‖ ≤ ε √M₂] ≤ 13 d² ε^(1 / d)` (`measureReal_pi_gaussianReal_vec_norm_le`).
   This specializes the Carbery–Wright distributional polynomial inequality ([CarberyWright2001];
   see also [O'Donnell, §11.6, p. 363][ODonnell2014]) to `X = ℓ₂ᵐ`, `L²` normalization, and
   Gaussian measure `N(0, Iₙ)`, with explicit `13 d²` in place of `C d`. The proof proceeds by
   induction on `d` via a circular Ornstein–Uhlenbeck rotation
   `(x cos θ + y sin θ, -x sin θ + y cos θ)`, a Gaussian decoupling lower bound on
   `E[‖A z‖ · 1_{|v · z| ≤ ε}]`, a 1D trigonometric zero-counting variation bound along great
   circles, a 1D Sobolev filter on the circle, and the multivariate Gaussian Poincaré inequality
   (derived from Hermite orthogonality and tensorization). Specializing `m = 1` gives the scalar
   `L²`-normalized bound (`measureReal_pi_gaussianReal_abs_eval_le`), the shift-invariant
   variance-normalized bound `Pr[|p(X) - t| ≤ ε √Var[p(X)]] ≤ 13 d² ε^(1 / d)`
   (`carberyWright_gaussian_anticoncentration`), and the sharp degree-one bound
   `Pr[|p(X) - t| ≤ ε √Var[p(X)]] ≤ √(2 / π) ε`
   (`carberyWright_gaussian_anticoncentration_deg_one`).
2. **All-degree CDF invariance principle (`k ≥ 1`).** Combining multivariate Carbery–Wright on
   multilinear polynomials (`measureReal_pi_gaussianReal_abs_multilinearEval_sub_le`) with the
   `C⁴` mollified CDF bound (`measureReal_le_le_add_div_pow_of_forall_contDiff`) and optimizing
   the smoothing width `η` (as in [O'Donnell, §11.8, Exercise 11.45, p. 381][ODonnell2014]) yields
   `|Pr[P(Z) ≤ u] - Pr[P(G) ≤ u]| ≤ 91 k² ε^(1 / (4 k + 1))`
   for any independent product law satisfying Hypothesis 11.65
   (`abs_measureReal_multilinearEval_le_sub_gaussian_le`). On the Boolean cube this gives
   [O'Donnell, Theorem 11.71, p. 364][ODonnell2014] for all `k ≥ 1` and arbitrary `Var[f] > 0`
   (`Cslib.BitString.abs_dens_le_sub_measureReal_multilinearEval_le`) and exact CDF equality when
   `Var[f] = 0` (`Cslib.BitString.abs_dens_le_sub_measureReal_multilinearEval_le_of_var_eq_zero`).

## Scope

In [CarberyWright2001], the anticoncentration inequality is stated for arbitrary
Banach-space-valued polynomials over general log-concave probability measures on `ℝⁿ`, bounding
`Pr[‖p(X)‖ ≤ α]` against `(E[‖p(X)‖^(q / d)])^(1 / q)` with linear-in-`q` prefactor `C q` (`2 C d`
at `q = 2 d`). Here `X` is `ℝᵐ` (`ℓ₂ᵐ`) or `ℝ`, `μ` is the standard Gaussian `N(0, Iₙ)`, and the
rotation-induction proof yields the explicit polynomial-in-`d` prefactor `13 d²` (and `91 k²` in
Theorem 11.71) rather than `C d` (from log-concave reverse Hölder inequalities) and `O(k)` in
[ODonnell2014] Theorem 11.71 (p. 364). The exponents `ε^(1 / d)` and
`ε^(1 / (4 k + 1))` are exact, while Theorem 11.71 here explicitly admits arbitrary positive
`Var[f]` (dividing `ε` by `Var[f]`) and handles `Var[f] = 0` separately.

## Main results

* `ProbabilityTheory.measureReal_pi_gaussianReal_vec_norm_le`: vector-valued Carbery–Wright
  anticoncentration `≤ 13 d² ε^(1 / d)` for `d ≥ 1`.
* `ProbabilityTheory.measureReal_pi_gaussianReal_abs_eval_le`: scalar `L²`-normalized
  Carbery–Wright over any finite index type `ι`.
* `ProbabilityTheory.carberyWright_gaussian_anticoncentration`: all-`t`, variance-normalized
  Carbery–Wright `≤ 13 d² ε^(1 / d)`.
* `ProbabilityTheory.carberyWright_gaussian_anticoncentration_deg_one`: sharp degree-one Gaussian
  anticoncentration `≤ √(2 / π) ε`.
* `ProbabilityTheory.measureReal_pi_gaussianReal_abs_multilinearEval_sub_le`: Carbery–Wright for
  multilinear forms `multilinearEval c`.
* `ProbabilityTheory.abs_measureReal_multilinearEval_le_sub_gaussian_le`: CDF invariance
  `≤ 91 k² ε^(1 / (4 k + 1))` for general Hypothesis 11.65 product measures.
* `Cslib.BitString.abs_dens_le_sub_measureReal_multilinearEval_le`: O'Donnell Theorem 11.71 on
  the Boolean cube for all `k ≥ 1` and `Var[f] > 0`.
* `Cslib.BitString.abs_dens_le_sub_measureReal_multilinearEval_le_of_var_eq_zero`: exact CDF
  equality for zero-variance functions on the cube.

## References

* [A. Carbery and J. Wright, *Distributional and $L^q$ Norm Inequalities for Polynomials over
  Convex Bodies in $\mathbb{R}^n$*, *Math. Res. Lett.* 8(3):233–248, 2001][CarberyWright2001]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], arXiv:2105.10386v1, Section 11.6
  (pp. 363–364) and Section 11.8 (Exercise 11.45, p. 381).
-/

public section

namespace ProbabilityTheory

section CircleAndKhintchine

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

noncomputable section

/-- First rotated vector `x * cos θ + y * sin θ`. -/
private def rotU {n : ℕ} (θ : ℝ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i * Real.cos θ + y i * Real.sin θ

/-- Second rotated vector `-x * sin θ + y * cos θ`. -/
private def rotV {n : ℕ} (θ : ℝ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -x i * Real.sin θ + y i * Real.cos θ

/-! ### L1: First absolute moment and truncated Gaussian constants -/

/-- Truncated first absolute moment constant `√(2 / π) * (1 - exp (-1 / 2))`. -/
private def q1Const : ℝ := √(2 / π) * (1 - Real.exp (-1 / 2))

/-- `q1Const` is positive. -/
private theorem q1Const_pos : 0 < q1Const := by
  have hlt : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact mul_pos (Real.sqrt_pos.mpr (div_pos two_pos pi_pos)) (sub_pos.mpr hlt)

/-- The truncated first absolute moment of the standard Gaussian on `[-1, 1]` equals
`q1Const`. -/
private theorem integral_Icc_abs_gaussianReal :
    ∫ t, (Set.Icc (-1 : ℝ) 1).indicator (fun x => |x|) t ∂gaussianReal 0 1 = q1Const := by
  have hind : ∀ t : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun x => |x|) t =
      (Set.Ioc (0 : ℝ) 1).indicator id t + (Set.Ioc (0 : ℝ) 1).indicator id (-t) := by
    intro t
    by_cases h1 : t ∈ Set.Ioc (0 : ℝ) 1 <;> by_cases h2 : -t ∈ Set.Ioc (0 : ℝ) 1
    · exfalso; linarith [h1.1, h2.1]
    · have ht : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [h1.1], h1.2⟩
      simp [ht, h1, h2, abs_of_pos h1.1]
    · have ht : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [h2.2], by linarith [h2.1]⟩
      have ht0 : t ≤ 0 := by linarith [h2.1]
      simp [ht, h1, h2, abs_of_nonpos ht0]
    · have hzero : t = 0 ∨ t ∉ Set.Icc (-1 : ℝ) 1 := by
        by_contra h
        push Not at h
        rcases h with ⟨ht0, ht⟩
        rcases lt_or_gt_of_ne ht0 with hlt | hgt
        · exact h2 ⟨by linarith, by linarith [ht.1]⟩
        · exact h1 ⟨hgt, ht.2⟩
      rcases hzero with rfl | ht
      · simp
      · simp [ht, h1, h2]
  have hid : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hioc : Integrable (fun t => (Set.Ioc (0 : ℝ) 1).indicator id t) (gaussianReal 0 1) :=
    hid.indicator measurableSet_Ioc
  have hmp : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, gaussianReal_zero_map_neg 1⟩
  have hioc_neg : Integrable (fun t => (Set.Ioc (0 : ℝ) 1).indicator id (-t))
      (gaussianReal 0 1) :=
    hmp.integrable_comp_of_integrable hioc
  have hneg : ∫ t, (Set.Ioc (0 : ℝ) 1).indicator id (-t) ∂gaussianReal 0 1 =
      ∫ t, (Set.Ioc (0 : ℝ) 1).indicator id t ∂gaussianReal 0 1 := by
    rw [← integral_map measurable_neg.aemeasurable
      (by simpa [gaussianReal_zero_map_neg] using hioc.aestronglyMeasurable),
      gaussianReal_zero_map_neg]
  have htail0 : ∫ t in Set.Ioi (0 : ℝ), t ∂gaussianReal 0 1 = gaussianPDFReal 0 1 0 :=
    setIntegral_Ioi_id_gaussianReal 0
  have htail1 : ∫ t in Set.Ioi (1 : ℝ), t ∂gaussianReal 0 1 = gaussianPDFReal 0 1 1 :=
    setIntegral_Ioi_id_gaussianReal 1
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), t ∂gaussianReal 0 1 =
      (∫ t in Set.Ioc (0 : ℝ) 1, t ∂gaussianReal 0 1) +
        ∫ t in Set.Ioi (1 : ℝ), t ∂gaussianReal 0 1 := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor <;> intro h
      · exact (le_or_gt t 1).imp (fun ht => ⟨h, ht⟩) id
      · rcases h with ⟨h0, _⟩ | h1 <;> linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hid.integrableOn hid.integrableOn]
  have hioc_eq : ∫ t, (Set.Ioc (0 : ℝ) 1).indicator id t ∂gaussianReal 0 1 =
      gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 1 := by
    rw [integral_indicator measurableSet_Ioc]
    change ∫ t in Set.Ioc (0 : ℝ) 1, t ∂gaussianReal 0 1 = _
    linarith
  simp_rw [hind]
  rw [integral_add hioc hioc_neg, hneg, hioc_eq, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, neg_zero, Real.exp_zero, one_pow]
  have hsqrt : 2 * (√(2 * π))⁻¹ = √(2 / π) := by
    rw [Real.sqrt_div' 2 pi_pos.le, Real.sqrt_mul (by norm_num)]
    field_simp
    norm_num
  rw [show (-1 : ℝ) / 2 = -1 / 2 by ring, ← two_mul]
  calc 2 * ((√(2 * π))⁻¹ - (√(2 * π))⁻¹ * Real.exp (-1 / 2))
      = (2 * (√(2 * π))⁻¹) * (1 - Real.exp (-1 / 2)) := by ring
    _ = √(2 / π) * (1 - Real.exp (-1 / 2)) := by rw [hsqrt]
    _ = q1Const := rfl

/-- Truncated probability lower bound constant `√(2 / π) * exp (-1 / 2)`. -/
private def p1Const : ℝ := √(2 / π) * Real.exp (-1 / 2)

/-- `p1Const` is positive. -/
private theorem p1Const_pos : 0 < p1Const :=
  mul_pos (Real.sqrt_pos.mpr (div_pos two_pos pi_pos)) (Real.exp_pos _)

/-- The standard Gaussian assigns mass at least `p1Const` to `[-1, 1]`. -/
private theorem p1Const_le_integral_Icc_gaussianReal :
    p1Const ≤ ∫ t, (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hsmul : (fun t => gaussianPDFReal 0 1 t •
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) =
      (Set.Icc (-1 : ℝ) 1).indicator (gaussianPDFReal 0 1) := by
    ext t
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [ht]
  rw [hsmul, integral_indicator measurableSet_Icc]
  have hmono : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (√(2 * π))⁻¹ * Real.exp (-1 / 2) ≤ gaussianPDFReal 0 1 t := by
    intro t ht
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    linarith
  have hint_const : IntegrableOn (fun _ : ℝ => (√(2 * π))⁻¹ * Real.exp (-1 / 2))
      (Set.Icc (-1 : ℝ) 1) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint_pdf : IntegrableOn (gaussianPDFReal 0 1) (Set.Icc (-1 : ℝ) 1) volume :=
    (continuous_gaussianPDFReal 0 1).continuousOn.integrableOn_Icc
  have hle := setIntegral_mono_on hint_const hint_pdf measurableSet_Icc hmono
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)] at hle
  have hsqrt : 2 * (√(2 * π))⁻¹ = √(2 / π) := by
    rw [Real.sqrt_div' 2 pi_pos.le, Real.sqrt_mul (by norm_num)]
    field_simp
    norm_num
  calc p1Const = √(2 / π) * Real.exp (-1 / 2) := rfl
    _ = (2 * (√(2 * π))⁻¹) * Real.exp (-1 / 2) := by rw [hsqrt]
    _ = (1 - -1) * ((√(2 * π))⁻¹ * Real.exp (-1 / 2)) := by ring
    _ ≤ ∫ t in Set.Icc (-1 : ℝ) 1, gaussianPDFReal 0 1 t := hle

/-- Numerical bound `1 / q1Const ^ 2 + 3 / p1Const ^ 2 ≤ 16 / (2 / π)`. -/
private theorem inv_q1_sq_add_three_div_p1_sq_le :
    1 / q1Const ^ 2 + 3 / p1Const ^ 2 ≤ 16 / (2 / π) := by
  have h_gt : (64 : ℝ) / 25 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h_lt : Real.exp 1 < (11 : ℝ) / 4 := by linarith [Real.exp_one_lt_d9]
  have hexp_sq : Real.exp (-1 / 2) ^ 2 = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_natCast_mul, show (2 : ℕ) * (-1 / 2 : ℝ) = -1 by norm_num, Real.exp_neg]
  have hexp_half_lt : Real.exp (-1 / 2) < 5 / 8 := by
    have hsq : Real.exp (-1 / 2) ^ 2 < (5 / 8 : ℝ) ^ 2 := by
      rw [hexp_sq]
      calc (Real.exp 1)⁻¹ < ((64 : ℝ) / 25)⁻¹ := inv_strictAnti₀ (by norm_num) h_gt
        _ = (5 / 8 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.exp_pos (-1 / 2)]
  have h1sub : (3 : ℝ) / 8 < 1 - Real.exp (-1 / 2) := by linarith
  have h1sub_sq : (9 : ℝ) / 64 < (1 - Real.exp (-1 / 2)) ^ 2 := by nlinarith
  have hinv_q : ((1 - Real.exp (-1 / 2)) ^ 2)⁻¹ < 64 / 9 := by
    calc ((1 - Real.exp (-1 / 2)) ^ 2)⁻¹ < ((9 : ℝ) / 64)⁻¹ :=
          inv_strictAnti₀ (by norm_num) h1sub_sq
      _ = 64 / 9 := by norm_num
  have hcomb : ((1 - Real.exp (-1 / 2)) ^ 2)⁻¹ + 3 * Real.exp 1 ≤ 16 := by
    linarith
  have hc : (0 : ℝ) < 2 / π := div_pos two_pos pi_pos
  have hq : q1Const ^ 2 = (2 / π) * (1 - Real.exp (-1 / 2)) ^ 2 := by
    rw [q1Const, mul_pow, Real.sq_sqrt hc.le]
  have hp : p1Const ^ 2 = (2 / π) * (Real.exp 1)⁻¹ := by
    rw [p1Const, mul_pow, Real.sq_sqrt hc.le, hexp_sq]
  rw [hq, hp]
  have hid1 : 1 / ((2 / π) * (1 - Real.exp (-1 / 2)) ^ 2) =
      ((1 - Real.exp (-1 / 2)) ^ 2)⁻¹ / (2 / π) := by
    field_simp
  have hid2 : 3 / ((2 / π) * (Real.exp 1)⁻¹) = (3 * Real.exp 1) / (2 / π) := by
    field_simp
  rw [hid1, hid2, ← add_div]
  exact div_le_div_of_nonneg_right hcomb hc.le

/-! ### L2: Elementary Khintchine lower bound -/

private theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private theorem memLp_finset_sum_helper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} {p : ℝ≥0∞} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω => ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω => ∑ i ∈ insert a s, f i ω) =
        fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_finset_sum_helper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω => ∑ i ∈ insert a s, f i ω) =
        fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_helper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω => ∑ i ∈ insert a s, f i ω) =
        fun ω => f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    have hint_s : Integrable (fun ω => ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_helper s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s)) hint_s, Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- For `r ≤ 4`, `(√(∑ i, (b i ⬝ᵥ g) ^ 2)) ^ r` is integrable under the standard multivariate
Gaussian. -/
private theorem integrable_sqrt_sum_dotProduct_sq_pow {n m : ℕ} (b : Fin n → Fin m → ℝ)
    {r : ℕ} (hr : r ≤ 4) :
    Integrable (fun g => (√(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2)) ^ r)
      (Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
  set γm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1
  have hmem_abs : ∀ i : Fin n, MemLp (fun g => |b i ⬝ᵥ g|) 4 γm := fun i =>
    (memLp_dotProduct_pi_gaussianReal (fun _ => 0) (fun _ => 1) (b i) (by simp)).norm
  have hmem_sum : MemLp (fun g => ∑ i : Fin n, |b i ⬝ᵥ g|) 4 γm :=
    memLp_finset_sum_helper Finset.univ fun i _ => hmem_abs i
  have hbound : ∀ g : Fin m → ℝ, √(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2) ≤ ∑ i : Fin n, |b i ⬝ᵥ g| :=
    fun g => Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, by
      simpa only [sq_abs] using
        sum_sq_le_sq_sum_of_nonneg Finset.univ (f := fun i => |b i ⬝ᵥ g|)
          fun _ _ => abs_nonneg _⟩
  have hmeas : Measurable fun g : Fin m → ℝ => √(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2) := by fun_prop
  have hmemR : MemLp (fun g => √(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2)) 4 γm :=
    hmem_sum.mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun g => by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact hbound g)
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  have hint := (hmemR.mono_exponent (by exact_mod_cast hr)).integrable_norm_pow hr0.ne'
  refine hint.congr (ae_of_all _ fun g => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private theorem integral_dotProduct_pow_gaussianReal {m : ℕ} (a : Fin m → ℝ) (k : ℕ) :
    ∫ g, (a ⬝ᵥ g) ^ (2 * k) ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) =
      (∑ i : Fin m, a i ^ 2) ^ k * ∫ t, t ^ (2 * k) ∂gaussianReal 0 1 := by
  have hD : Measurable fun g : Fin m → ℝ => a ⬝ᵥ g := by fun_prop
  rw [← integral_map hD.aemeasurable (continuous_pow (2 * k)).aestronglyMeasurable,
    pi_gaussianReal_map_dotProduct_eq_map_const_mul,
    integral_map (by fun_prop) (continuous_pow (2 * k)).aestronglyMeasurable]
  have hnn : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hpow (t : ℝ) : (√(a ⬝ᵥ a) * t) ^ (2 * k) = (a ⬝ᵥ a) ^ k * t ^ (2 * k) := by
    rw [mul_pow, pow_mul, Real.sq_sqrt hnn]
  simp_rw [hpow, integral_const_mul, dotProduct, sq]

private theorem integral_dotProduct_sq_gaussianReal {m : ℕ} (a : Fin m → ℝ) :
    ∫ g, (a ⬝ᵥ g) ^ 2 ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) =
      ∑ k : Fin m, a k ^ 2 := by
  simpa [integral_sq_gaussianReal] using integral_dotProduct_pow_gaussianReal a 1

private theorem integral_dotProduct_pow_four_gaussianReal {m : ℕ} (a : Fin m → ℝ) :
    ∫ g, (a ⬝ᵥ g) ^ 4 ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) =
      3 * (∑ k : Fin m, a k ^ 2) ^ 2 := by
  simpa [integral_pow_four_gaussianReal, mul_comm] using integral_dotProduct_pow_gaussianReal a 2

/-- Fourth-moment hypercontractivity for Gaussian linear images:
`E[‖B g‖₂⁴] ≤ 3 ‖B‖_F⁴`. -/
private theorem integral_norm_pow_four_le_three_sq {n m : ℕ} (b : Fin n → Fin m → ℝ) :
    ∫ g, (√(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2)) ^ 4 ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) ≤
      3 * (∑ i : Fin n, ∑ k : Fin m, b i k ^ 2) ^ 2 := by
  set γm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1
  have hi_dot4 (i : Fin n) : Integrable (fun g => (b i ⬝ᵥ g) ^ 4) γm := by
    have h4 :=
      memLp_dotProduct_pi_gaussianReal (fun _ => 0) (fun _ => 1) (b i) (by simp : (4 : ℝ≥0∞) ≠ ⊤)
    refine (h4.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun g => ?_)
    dsimp only
    rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  have hi_prod (i j : Fin n) : Integrable (fun g => (b i ⬝ᵥ g) ^ 2 * (b j ⬝ᵥ g) ^ 2) γm := by
    refine ((hi_dot4 i).add (hi_dot4 j)).mono' (by fun_prop) (ae_of_all _ fun g => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [sq_nonneg ((b i ⬝ᵥ g) ^ 2 - (b j ⬝ᵥ g) ^ 2)]
  have hexpand (g : Fin m → ℝ) :
      (√(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2)) ^ 4 =
        ∑ i : Fin n, ∑ j : Fin n, (b i ⬝ᵥ g) ^ 2 * (b j ⬝ᵥ g) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  simp_rw [hexpand]
  rw [integral_finset_sum_helper Finset.univ fun i _ =>
    integrable_finset_sum_helper Finset.univ fun j _ => hi_prod i j]
  simp_rw [fun i => integral_finset_sum_helper Finset.univ fun j _ => hi_prod i j]
  have hpair (i j : Fin n) :
      ∫ g, (b i ⬝ᵥ g) ^ 2 * (b j ⬝ᵥ g) ^ 2 ∂γm ≤
        3 * (∑ k : Fin m, b i k ^ 2) * (∑ k : Fin m, b j k ^ 2) := by
    have hcs := sq_integral_mul_le (P := γm)
      (f := fun g => (b i ⬝ᵥ g) ^ 2) (g := fun g => (b j ⬝ᵥ g) ^ 2)
      ((hi_dot4 i).congr (ae_of_all _ fun _ => by dsimp only; ring))
      ((hi_dot4 j).congr (ae_of_all _ fun _ => by dsimp only; ring)) (hi_prod i j)
    have hfi : ∫ g, ((b i ⬝ᵥ g) ^ 2) ^ 2 ∂γm = 3 * (∑ k : Fin m, b i k ^ 2) ^ 2 := by
      simpa only [← pow_mul, γm] using integral_dotProduct_pow_four_gaussianReal (b i)
    have hfj : ∫ g, ((b j ⬝ᵥ g) ^ 2) ^ 2 ∂γm = 3 * (∑ k : Fin m, b j k ^ 2) ^ 2 := by
      simpa only [← pow_mul, γm] using integral_dotProduct_pow_four_gaussianReal (b j)
    rw [hfi, hfj] at hcs
    have hnn : 0 ≤ 3 * (∑ k : Fin m, b i k ^ 2) * (∑ k : Fin m, b j k ^ 2) := by positivity
    nlinarith [sq_nonneg (∫ g, (b i ⬝ᵥ g) ^ 2 * (b j ⬝ᵥ g) ^ 2 ∂γm),
      show (3 * (∑ k : Fin m, b i k ^ 2) ^ 2) * (3 * (∑ k : Fin m, b j k ^ 2) ^ 2) =
        (3 * (∑ k : Fin m, b i k ^ 2) * (∑ k : Fin m, b j k ^ 2)) ^ 2 by ring]
  calc ∑ i : Fin n, ∑ j : Fin n, ∫ g, (b i ⬝ᵥ g) ^ 2 * (b j ⬝ᵥ g) ^ 2 ∂γm
      ≤ ∑ i : Fin n, ∑ j : Fin n, 3 * (∑ k : Fin m, b i k ^ 2) * (∑ k : Fin m, b j k ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = 3 * (∑ i : Fin n, ∑ k : Fin m, b i k ^ 2) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring

/-- Elementary Gaussian Khintchine lower bound:
`E[‖B g‖₂] ≥ (√3)⁻¹ ‖B‖_F`. -/
private theorem khintchine_norm_l1_ge {n m : ℕ} (b : Fin n → Fin m → ℝ) :
    (√3)⁻¹ * √(∑ i : Fin n, ∑ k : Fin m, b i k ^ 2) ≤
      ∫ g, √(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2) ∂Measure.pi fun _ : Fin m => gaussianReal 0 1 := by
  set γm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1
  let R : (Fin m → ℝ) → ℝ := fun g => √(∑ i : Fin n, (b i ⬝ᵥ g) ^ 2)
  have hR_nn : ∀ g, 0 ≤ R g := fun _ => Real.sqrt_nonneg _
  have hR2 : ∀ g, R g ^ 2 = ∑ i : Fin n, (b i ⬝ᵥ g) ^ 2 := fun _ =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hi1 : Integrable R γm := by
    simpa using integrable_sqrt_sum_dotProduct_sq_pow b (r := 1) (by norm_num)
  have hi2 : Integrable (fun g => R g ^ 2) γm :=
    integrable_sqrt_sum_dotProduct_sq_pow b (r := 2) (by norm_num)
  have hi3 : Integrable (fun g => R g ^ 3) γm :=
    integrable_sqrt_sum_dotProduct_sq_pow b (r := 3) (by norm_num)
  have hi4 : Integrable (fun g => R g ^ 4) γm :=
    integrable_sqrt_sum_dotProduct_sq_pow b (r := 4) le_rfl
  set E₁ := ∫ g, R g ∂γm
  set E₂ := ∫ g, R g ^ 2 ∂γm
  set E₃ := ∫ g, R g ^ 3 ∂γm
  set E₄ := ∫ g, R g ^ 4 ∂γm
  have hE2_eq : E₂ = ∑ i : Fin n, ∑ k : Fin m, b i k ^ 2 := by
    simp only [E₂, hR2]
    rw [integral_finset_sum_helper Finset.univ fun i _ =>
      (memLp_dotProduct_pi_gaussianReal (fun _ => 0) (fun _ => 1) (b i) (by simp)).integrable_sq]
    exact Finset.sum_congr rfl fun i _ => integral_dotProduct_sq_gaussianReal (b i)
  have hE4_le : E₄ ≤ 3 * E₂ ^ 2 := hE2_eq ▸ integral_norm_pow_four_le_three_sq b
  have hcs1 : E₂ ^ 2 ≤ E₁ * E₃ := by
    have h := sq_integral_mul_le (P := γm)
      (f := fun g => √(R g)) (g := fun g => R g * √(R g))
      (hi1.congr (ae_of_all _ fun g => (Real.sq_sqrt (hR_nn g)).symm))
      (hi3.congr (ae_of_all _ fun g => by dsimp only; rw [mul_pow, Real.sq_sqrt (hR_nn g)]; ring))
      (hi2.congr (ae_of_all _ fun g => by
        dsimp only; rw [show √(R g) * (R g * √(R g)) = R g * √(R g) ^ 2 by ring,
          Real.sq_sqrt (hR_nn g), sq]))
    have h1 : (∫ g, √(R g) ^ 2 ∂γm) = E₁ :=
      integral_congr_ae (ae_of_all _ fun g => Real.sq_sqrt (hR_nn g))
    have h2 : (∫ g, (R g * √(R g)) ^ 2 ∂γm) = E₃ :=
      integral_congr_ae (ae_of_all _ fun g => by
        dsimp only; rw [mul_pow, Real.sq_sqrt (hR_nn g)]; ring)
    have h3 : (∫ g, √(R g) * (R g * √(R g)) ∂γm) = E₂ :=
      integral_congr_ae (ae_of_all _ fun g => by
        dsimp only; rw [show √(R g) * (R g * √(R g)) = R g * √(R g) ^ 2 by ring,
          Real.sq_sqrt (hR_nn g), sq])
    rwa [h1, h2, h3] at h
  have hcs2 : E₃ ^ 2 ≤ E₂ * E₄ := by
    have h := sq_integral_mul_le (P := γm) (f := R) (g := fun g => R g ^ 2)
      hi2 (by simpa only [← pow_mul] using hi4)
      (hi3.congr (ae_of_all _ fun g => by dsimp only; ring))
    have h3 : (∫ g, R g * R g ^ 2 ∂γm) = E₃ :=
      integral_congr_ae (ae_of_all _ fun _ => by dsimp only; ring)
    have h4 : (∫ g, (R g ^ 2) ^ 2 ∂γm) = E₄ :=
      integral_congr_ae (ae_of_all _ fun _ => by dsimp only; ring)
    rwa [h3, h4] at h
  have hE1_nn : 0 ≤ E₁ := integral_nonneg hR_nn
  have hE2_nn : 0 ≤ E₂ := integral_nonneg fun g => sq_nonneg (R g)
  rw [← hE2_eq]
  rcases eq_or_lt_of_le hE2_nn with h0 | hpos
  · rw [← h0, Real.sqrt_zero, mul_zero]; exact hE1_nn
  have hpow4 : E₂ ^ 4 ≤ (3 * E₁ ^ 2) * E₂ ^ 3 := by
    calc E₂ ^ 4 = (E₂ ^ 2) ^ 2 := by ring
      _ ≤ (E₁ * E₃) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
      _ = E₁ ^ 2 * E₃ ^ 2 := by ring
      _ ≤ E₁ ^ 2 * (E₂ * E₄) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      _ ≤ E₁ ^ 2 * (E₂ * (3 * E₂ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE4_le hE2_nn) (sq_nonneg _)
      _ = (3 * E₁ ^ 2) * E₂ ^ 3 := by ring
  have hE2_le : E₂ ≤ 3 * E₁ ^ 2 := by
    nlinarith [pow_pos hpos 3, show E₂ ^ 4 = E₂ * E₂ ^ 3 by ring]
  have hsq_le : ((√3)⁻¹ * √E₂) ^ 2 ≤ E₁ ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hE2_nn]
    linarith
  nlinarith [mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 3)) (Real.sqrt_nonneg E₂)]

/-! ### L4: 2D Gaussian rotation invariance -/

private theorem measurePreserving_rot2D (θ : ℝ) :
    MeasurePreserving
      (fun p : ℝ × ℝ =>
        (p.1 * Real.cos θ + p.2 * Real.sin θ, -p.1 * Real.sin θ + p.2 * Real.cos θ))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]
  have huv : ⟪u, v⟫ = 0 := by
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq (x := u), EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hu_norm : ‖u‖₊ ^ 2 = 1 := Subtype.ext (by simpa using hu_sq)
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq (x := v), EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hv_norm : ‖v‖₊ ^ 2 = 1 := Subtype.ext (by simpa using hv_sq)
  have mp1 : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)).symm
  have mp2 : MeasurePreserving (WithLp.toLp 2)
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    measurePreserving_toLp_pi_gaussianReal (Fin 2)
  have mp3 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) => (⟪u, x⟫, ⟪v, x⟫))
      (stdGaussian (EuclideanSpace ℝ (Fin 2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨by fun_prop, by rw [stdGaussian_map_inner_prod huv, hu_norm, hv_norm]⟩
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 2) => (⟪u, x⟫, ⟪v, x⟫)) ∘
      (WithLp.toLp 2) ∘ (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm =
      fun p : ℝ × ℝ =>
        (p.1 * Real.cos θ + p.2 * Real.sin θ, -p.1 * Real.sin θ + p.2 * Real.cos θ) := by
    funext p
    ext <;>
      simp [u, v, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two,
        MeasurableEquiv.piFinTwo]
  rw [← hcomp]
  exact mp3.comp (mp2.comp mp1)

/-- Simultaneous 2D rotation `(x, y) ↦ (rotU θ x y, rotV θ x y)` preserves the product of two
independent `n`-dimensional standard Gaussian measures. -/
private theorem measurePreserving_rotPair {n : ℕ} (θ : ℝ) :
    MeasurePreserving
      (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => (rotU θ xy.1 xy.2, rotV θ xy.1 xy.2))
      ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n => gaussianReal 0 1))
      ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  let rot2D : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1 * Real.cos θ + p.2 * Real.sin θ, -p.1 * Real.sin θ + p.2 * Real.cos θ)
  have mpA : MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm
      ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n => gaussianReal 0 1))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)).symm
  have mpB : MeasurePreserving (fun f (i : Fin n) => rot2D (f i))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.pi_map_pi fun _ => (measurePreserving_rot2D θ).measurable.aemeasurable]
    simp only [(measurePreserving_rot2D θ).map_eq]
  have mpC : MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
      ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n => gaussianReal 0 1)) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  have hcomp : (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) ∘
      (fun f (i : Fin n) => rot2D (f i)) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm =
      fun xy : (Fin n → ℝ) × (Fin n → ℝ) => (rotU θ xy.1 xy.2, rotV θ xy.1 xy.2) := by
    funext ⟨x, y⟩
    rfl
  rw [← hcomp]
  exact mpC.comp (mpB.comp mpA)

/-! ### L5: 1D circle variation bound -/

private theorem hasDerivAt_rotU {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) (θ : ℝ) :
    HasDerivAt (fun t => rotU t x y i) (rotV θ x y i) θ := by
  have hcos : HasDerivAt (fun t => x i * Real.cos t) (-x i * Real.sin θ) θ := by
    simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul (x i)
  have hsin : HasDerivAt (fun t => y i * Real.sin t) (y i * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (y i)
  simpa only [rotU, rotV] using hcos.fun_add hsin

/-- Derivative of `θ ↦ MvPolynomial.eval (rotU θ x y) p`. -/
private theorem hasDerivAt_eval_rotU {n : ℕ} (x y : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ)
    (θ : ℝ) :
    HasDerivAt (fun t => MvPolynomial.eval (rotU t x y) p)
      (∑ i : Fin n,
        MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i p) * rotV θ x y i) θ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero] using hasDerivAt_const θ a
  | add p q hp hq =>
    simpa only [map_add, MvPolynomial.eval_add, add_mul, Finset.sum_add_distrib] using
      hp.fun_add hq
  | mul_X p j hp =>
    have hprod : ∀ t, MvPolynomial.eval (rotU t x y) (p * MvPolynomial.X j) =
        MvPolynomial.eval (rotU t x y) p * rotU t x y j :=
      fun t => by simp [map_mul]
    simp_rw [hprod]
    convert hp.fun_mul (hasDerivAt_rotU x y j θ) using 1
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [mul_assoc, mul_comm (rotU θ x y j) (rotV θ x y _), ← mul_assoc,
        ← Finset.sum_mul]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj

private theorem continuous_eval_rotU {n : ℕ} (x y : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    Continuous fun θ => MvPolynomial.eval (rotU θ x y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    have hi : Continuous fun θ => rotU θ x y i := by unfold rotU; fun_prop
    simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul hi

private theorem rotU_add_two_pi {n : ℕ} (θ : ℝ) (x y : Fin n → ℝ) :
    rotU (θ + 2 * π) x y = rotU θ x y := by
  funext i; simp [rotU, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem rotV_add_two_pi {n : ℕ} (θ : ℝ) (x y : Fin n → ℝ) :
    rotV (θ + 2 * π) x y = rotV θ x y := by
  funext i; simp [rotV, Real.cos_add_two_pi, Real.sin_add_two_pi]

private noncomputable def rotTrigPoly (a b : ℝ) : Polynomial ℂ :=
  Polynomial.C (a : ℂ) * (Polynomial.X ^ 2 + 1) +
    Polynomial.C (b : ℂ) * (-Polynomial.C Complex.I * (Polynomial.X ^ 2 - 1))

private theorem rotTrigPoly_natDegree_le (a b : ℝ) : (rotTrigPoly a b).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    compute_degree!
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, zero_add]
    compute_degree!

private theorem rotTrigPoly_eval_exp (a b θ : ℝ) :
    (rotTrigPoly a b).eval (Complex.exp (θ * Complex.I)) =
      2 * Complex.exp (θ * Complex.I) * ((a * Real.cos θ + b * Real.sin θ : ℝ) : ℂ) := by
  have hne : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hcos : 2 * Complex.exp (θ * Complex.I) * (Real.cos θ : ℂ) =
      Complex.exp (θ * Complex.I) ^ 2 + 1 := by
    rw [Complex.ofReal_cos, Complex.cos, show -(θ : ℂ) * Complex.I = -(θ * Complex.I) by ring,
      Complex.exp_neg]
    field_simp
  have hsin : 2 * Complex.exp (θ * Complex.I) * (Real.sin θ : ℂ) =
      -Complex.I * (Complex.exp (θ * Complex.I) ^ 2 - 1) := by
    rw [Complex.ofReal_sin, Complex.sin, show -(θ : ℂ) * Complex.I = -(θ * Complex.I) by ring,
      Complex.exp_neg]
    field_simp
    ring
  simp only [rotTrigPoly, Complex.ofReal_add, Complex.ofReal_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [← hcos, ← hsin]
  ring

private theorem exists_poly_mul_eq_eval_rotU {n k : ℕ} (x y : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hpk : p.totalDegree ≤ k) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ 2 * k ∧
      ∀ θ : ℝ, Q.eval (Complex.exp (θ * Complex.I)) =
        (2 * Complex.exp (θ * Complex.I)) ^ k * (MvPolynomial.eval (rotU θ x y) p : ℂ) := by
  classical
  let uPoly : Fin n → Polynomial ℂ := fun i => rotTrigPoly (x i) (y i)
  let Q : Polynomial ℂ :=
    ∑ e ∈ p.support, Polynomial.C (p.coeff e : ℂ) *
      ((2 * Polynomial.X) ^ (k - ∑ i : Fin n, e i) * ∏ i : Fin n, uPoly i ^ (e i))
  refine ⟨Q, ?_, fun θ => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
    have he_le : ∑ i : Fin n, e i ≤ k := by
      simpa [Finsupp.sum_fintype] using (MvPolynomial.le_totalDegree he).trans hpk
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine Polynomial.natDegree_mul_le.trans ?_
    have hdeg1 : ((2 * Polynomial.X : Polynomial ℂ) ^ (k - ∑ i : Fin n, e i)).natDegree ≤
        k - ∑ i : Fin n, e i := by
      have hx : (2 * Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := by compute_degree!
      nlinarith [Polynomial.natDegree_pow_le (p := (2 * Polynomial.X : Polynomial ℂ))
        (n := k - ∑ i : Fin n, e i)]
    have hdeg2 : (∏ i : Fin n, uPoly i ^ (e i)).natDegree ≤ 2 * ∑ i : Fin n, e i := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ i : Fin n, (uPoly i ^ (e i)).natDegree
          ≤ ∑ i : Fin n, e i * (uPoly i).natDegree :=
            Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le
        _ ≤ ∑ i : Fin n, e i * 2 :=
            Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (rotTrigPoly_natDegree_le _ _)
        _ = 2 * ∑ i : Fin n, e i := by rw [← Finset.sum_mul, mul_comm]
    omega
  · rw [MvPolynomial.eval_eq]
    push_cast
    dsimp only [Q]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [map_mul, map_pow, map_prod, map_ofNat, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have he_le : ∑ i : Fin n, e i ≤ k := by
      simpa [Finsupp.sum_fintype] using (MvPolynomial.le_totalDegree he).trans hpk
    have hprod_eq : (∏ i : Fin n, (uPoly i).eval (Complex.exp (θ * Complex.I)) ^ (e i)) =
        (2 * Complex.exp (θ * Complex.I)) ^ (∑ i : Fin n, e i) *
          ∏ i ∈ e.support, (rotU θ x y i : ℂ) ^ (e i) := by
      simp_rw [uPoly, rotTrigPoly_eval_exp, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      congr 1
      symm
      exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
        simp [Finsupp.notMem_support_iff.mp hi]
    rw [hprod_eq]
    calc (p.coeff e : ℂ) * ((2 * Complex.exp (θ * Complex.I)) ^ (k - ∑ i : Fin n, e i) *
          ((2 * Complex.exp (θ * Complex.I)) ^ (∑ i : Fin n, e i) *
            ∏ i ∈ e.support, (rotU θ x y i : ℂ) ^ (e i)))
        = ((2 * Complex.exp (θ * Complex.I)) ^ (k - ∑ i : Fin n, e i) *
            (2 * Complex.exp (θ * Complex.I)) ^ (∑ i : Fin n, e i)) *
            ((p.coeff e : ℂ) * ∏ i ∈ e.support, (rotU θ x y i : ℂ) ^ (e i)) := by ring
      _ = (2 * Complex.exp (θ * Complex.I)) ^ k *
            ((p.coeff e : ℂ) * ∏ i ∈ e.support, (rotU θ x y i : ℂ) ^ (e i)) := by
          rw [← pow_add, Nat.sub_add_cancel he_le]

private theorem exists_poly_mul_eq_deriv_rotU {n m d : ℕ} (hd : 1 ≤ d)
    (x y : Fin n → ℝ) (z : Fin m → ℝ) (P : Fin m → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ j, (P j).totalDegree ≤ d) :
    ∃ R : Polynomial ℂ, R.natDegree ≤ 2 * d ∧
      ∀ θ : ℝ, R.eval (Complex.exp (θ * Complex.I)) =
        (2 * Complex.exp (θ * Complex.I)) ^ d *
          ((∑ j : Fin m, z j * ∑ i : Fin n,
            MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i (P j)) *
              rotV θ x y i : ℝ) : ℂ) := by
  classical
  have hQ (j : Fin m) (i : Fin n) :=
    exists_poly_mul_eq_eval_rotU x y (MvPolynomial.pderiv i (P j))
      ((MvPolynomial.totalDegree_pderiv_le (P j) i).trans (Nat.sub_le_sub_right (hdeg j) 1))
  choose Q hQdeg hQeval using hQ
  let vPoly : Fin n → Polynomial ℂ := fun i => rotTrigPoly (y i) (-x i)
  have hv_eval (i : Fin n) (θ : ℝ) :
      (vPoly i).eval (Complex.exp (θ * Complex.I)) =
        2 * Complex.exp (θ * Complex.I) * (rotV θ x y i : ℂ) := by
    rw [rotTrigPoly_eval_exp]
    congr 1
    simp only [rotV]
    push_cast
    ring
  let R : Polynomial ℂ := ∑ j : Fin m, Polynomial.C (z j : ℂ) *
    ∑ i : Fin n, Q j i * vPoly i
  refine ⟨R, ?_, fun θ => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := hQdeg j i
    have h2 : (vPoly i).natDegree ≤ 2 := rotTrigPoly_natDegree_le (y i) (-x i)
    omega
  · dsimp only [R]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQeval j i θ, hv_eval i θ]
    have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    conv_rhs => rw [hd_eq, pow_succ]
    ring

private theorem intervalIntegral_single_no_zero {h h' : ℝ → ℝ} {a b ε : ℝ}
    (hab : a ≤ b) (hε : 0 ≤ ε)
    (hderiv : ∀ θ, HasDerivAt h (h' θ) θ)
    (h'cont : Continuous h')
    (hnozero : ∀ θ ∈ Set.Ioo a b, h' θ ≠ 0) :
    ∫ θ in a..b, (if |h θ| ≤ ε then |h' θ| else 0) ≤ 2 * ε := by
  let F : ℝ → ℝ := fun θ => if |h θ| ≤ ε then |h' θ| else 0
  change ∫ θ in a..b, F θ ≤ 2 * ε
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral.integral_same]; positivity
  let mid : ℝ := (a + b) / 2
  have hmid : mid ∈ Set.Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  wlog hmid_pos : 0 < h' mid generalizing h h'
  · have hneg_pos : 0 < (-h') mid := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hmid_pos)
      (hnozero mid hmid))
    simpa only [Pi.neg_apply, abs_neg] using this (fun θ => (hderiv θ).neg) h'cont.neg
      (fun θ hθ => neg_ne_zero.mpr (hnozero θ hθ)) hneg_pos
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun θ => (hderiv θ).continuousAt
  have hpos : ∀ θ ∈ Set.Icc a b, 0 ≤ h' θ := by
    have hIoo : ∀ θ ∈ Set.Ioo a b, 0 ≤ h' θ := fun θ hθ => by
      by_contra hlt_zero
      push Not at hlt_zero
      obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_uIcc h'cont.continuousOn
        (Set.mem_uIcc.mpr (Or.inl ⟨hlt_zero.le, hmid_pos.le⟩))
      rw [Set.mem_uIcc] at hξ
      have hξIoo : ξ ∈ Set.Ioo a b := by
        rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hθ.1.trans_le h1, h2.trans_lt hmid.2⟩
        · exact ⟨hmid.1.trans_le h1, h2.trans_lt hθ.2⟩
      exact hnozero ξ hξIoo hξ0
    exact fun θ hθ => (isClosed_le continuous_const h'cont).closure_subset_iff.mpr hIoo
      ((closure_Ioo hlt.ne).symm.subset hθ)
  let A : Set ℝ := {θ ∈ Set.Icc a b | |h θ| ≤ ε}
  by_cases hAne : A.Nonempty
  · have hAclosed : IsClosed A :=
      isClosed_Icc.inter (isClosed_le (continuous_abs.comp hcont) continuous_const)
    have hAbdd_below : BddBelow A := ⟨a, fun _ hθ => hθ.1.1⟩
    have hAbdd_above : BddAbove A := ⟨b, fun _ hθ => hθ.1.2⟩
    let a₀ := sInf A
    let b₀ := sSup A
    have ha₀A : a₀ ∈ A := hAclosed.csInf_mem hAne hAbdd_below
    have hb₀A : b₀ ∈ A := hAclosed.csSup_mem hAne hAbdd_above
    have ha₀_le : a₀ ≤ b₀ := le_csSup hAbdd_above ha₀A
    have hF_le : ∀ θ ∈ Set.Icc a b, F θ ≤ (Set.Icc a₀ b₀).indicator (fun t => |h' t|) θ := by
      intro θ hθ
      by_cases hA : |h θ| ≤ ε
      · have hsub : θ ∈ Set.Icc a₀ b₀ := ⟨csInf_le hAbdd_below ⟨hθ, hA⟩,
          le_csSup hAbdd_above ⟨hθ, hA⟩⟩
        simp [F, hA, hsub]
      · simp only [F, hA, ↓reduceIte]
        exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    have hF_meas : Measurable F :=
      Measurable.ite (isClosed_le (continuous_abs.comp hcont) continuous_const).measurableSet
        h'cont.abs.measurable measurable_const
    have hF_int : IntegrableOn F (Set.Icc a b) volume :=
      (h'cont.abs.continuousOn.integrableOn_Icc).mono' hF_meas.aestronglyMeasurable
        (ae_of_all _ fun θ => by
          by_cases hA : |h θ| ≤ ε <;> simp [F, hA, Real.norm_of_nonneg (abs_nonneg _)])
    have hle1 : ∫ θ in a..b, F θ ≤ ∫ θ in a₀..b₀, |h' θ| := by
      rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
      calc ∫ θ in Set.Icc a b, F θ
          ≤ ∫ θ in Set.Icc a b, (Set.Icc a₀ b₀).indicator (fun t => |h' t|) θ :=
            setIntegral_mono_on hF_int
              ((h'cont.abs.continuousOn.integrableOn_Icc).indicator measurableSet_Icc)
              measurableSet_Icc hF_le
        _ = ∫ θ in Set.Icc a₀ b₀, |h' θ| := by
            rw [setIntegral_indicator measurableSet_Icc,
              Set.inter_eq_self_of_subset_right (Set.Icc_subset_Icc ha₀A.1.1 hb₀A.1.2)]
        _ = ∫ θ in a₀..b₀, |h' θ| := by
            rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha₀_le]
    have hcongr : Set.EqOn (fun θ => |h' θ|) h' (Set.uIcc a₀ b₀) := fun θ hθ =>
      abs_of_nonneg (hpos θ (Set.Icc_subset_Icc ha₀A.1.1 hb₀A.1.2 (Set.uIcc_of_le ha₀_le ▸ hθ)))
    calc ∫ θ in a..b, F θ ≤ ∫ θ in a₀..b₀, |h' θ| := hle1
      _ = ∫ θ in a₀..b₀, h' θ := intervalIntegral.integral_congr hcongr
      _ = h b₀ - h a₀ :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
            (h'cont.intervalIntegrable a₀ b₀)
      _ ≤ |h b₀| + |h a₀| := by linarith [le_abs_self (h b₀), neg_le_abs (h a₀)]
      _ ≤ ε + ε := add_le_add hb₀A.2 ha₀A.2
      _ = 2 * ε := by ring
  · have hzero : ∀ θ ∈ Set.uIcc a b, F θ = 0 := fun θ hθ => by
      have hnot : ¬(|h θ| ≤ ε) := fun hA => hAne ⟨θ, Set.uIcc_of_le hab ▸ hθ, hA⟩
      simp [F, hnot]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    positivity

private theorem intervalIntegral_split_zeros {h h' : ℝ → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hderiv : ∀ θ, HasDerivAt h (h' θ) θ) (h'cont : Continuous h') :
    ∀ (k : ℕ) (Z : Finset ℝ) (a b : ℝ), Z.card = k → a ≤ b →
      (∀ t ∈ Z, t ∈ Set.Ioo a b) → (∀ t ∈ Set.Ioo a b, h' t = 0 → t ∈ Z) →
      ∫ θ in a..b, (if |h θ| ≤ ε then |h' θ| else 0) ≤ ((k : ℝ) + 1) * (2 * ε) := by
  intro k
  induction k with
  | zero =>
    intro Z a b hk hab _ hZcov
    have hZempty : Z = ∅ := Finset.card_eq_zero.mp hk
    subst hZempty
    have hnozero : ∀ t ∈ Set.Ioo a b, h' t ≠ 0 := fun t ht h0 => by
      simpa using hZcov t ht h0
    simpa using intervalIntegral_single_no_zero hab hε hderiv h'cont hnozero
  | succ k ih =>
    intro Z a b hk hab hZsub hZcov
    have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
    let c := Z.min' hZne
    have hcZ : c ∈ Z := Z.min'_mem hZne
    have hcIoo : c ∈ Set.Ioo a b := hZsub c hcZ
    let Z' := Z.erase c
    have hZ'card : Z'.card = k := by
      change (Z.erase c).card = k
      have := Finset.card_erase_add_one hcZ
      omega
    have hZ'sub : ∀ t ∈ Z', t ∈ Set.Ioo c b := by
      intro t ht
      have htZ : t ∈ Z := Finset.mem_of_mem_erase ht
      have hne : t ≠ c := Finset.ne_of_mem_erase ht
      have hle : c ≤ t := Z.min'_le t htZ
      exact ⟨lt_of_le_of_ne hle hne.symm, (hZsub t htZ).2⟩
    have hZ'cov : ∀ t ∈ Set.Ioo c b, h' t = 0 → t ∈ Z' := by
      intro t ht h0
      have htIoo : t ∈ Set.Ioo a b := ⟨hcIoo.1.trans ht.1, ht.2⟩
      exact Finset.mem_erase.mpr ⟨ht.1.ne', hZcov t htIoo h0⟩
    have hleft_nozero : ∀ t ∈ Set.Ioo a c, h' t ≠ 0 := by
      intro t ht h0
      have htIoo : t ∈ Set.Ioo a b := ⟨ht.1, ht.2.trans hcIoo.2⟩
      have hc_le : c ≤ t := Z.min'_le t (hZcov t htIoo h0)
      linarith [ht.2]
    let F : ℝ → ℝ := fun θ => if |h θ| ≤ ε then |h' θ| else 0
    have hcont : Continuous h := continuous_iff_continuousAt.mpr fun θ => (hderiv θ).continuousAt
    have hF_meas : Measurable F := by
      have hs : MeasurableSet {θ : ℝ | |h θ| ≤ ε} :=
        (isClosed_le (continuous_abs.comp hcont) continuous_const).measurableSet
      exact Measurable.ite hs h'cont.abs.measurable measurable_const
    have hF_ii : ∀ u v : ℝ, IntervalIntegrable F volume u v := fun u v =>
      (h'cont.abs.intervalIntegrable u v).mono_fun hF_meas.aestronglyMeasurable
        (ae_of_all _ fun θ => by
          by_cases hA : |h θ| ≤ ε <;> simp [F, hA, Real.norm_of_nonneg (abs_nonneg _)])
    have hadd : ∫ θ in a..b, F θ = (∫ θ in a..c, F θ) + ∫ θ in c..b, F θ :=
      (intervalIntegral.integral_add_adjacent_intervals (hF_ii a c) (hF_ii c b)).symm
    have hleft := intervalIntegral_single_no_zero hcIoo.1.le hε hderiv h'cont hleft_nozero
    have hright := ih Z' c b hZ'card hcIoo.2.le hZ'sub hZ'cov
    change ∫ θ in a..b, F θ ≤ (((k + 1 : ℕ) : ℝ) + 1) * (2 * ε)
    rw [hadd]
    cast_linarith

private theorem hasDerivAt_and_continuous_rotU_lincomb {n m : ℕ}
    (x y : Fin n → ℝ) (z : Fin m → ℝ) (P : Fin m → MvPolynomial (Fin n) ℝ) :
    (∀ θ, HasDerivAt
      (fun θ => ∑ j : Fin m, z j * MvPolynomial.eval (rotU θ x y) (P j))
      (∑ j : Fin m, z j * ∑ i : Fin n,
        MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i (P j)) * rotV θ x y i) θ) ∧
    Continuous (fun θ => ∑ j : Fin m, z j * ∑ i : Fin n,
      MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i (P j)) * rotV θ x y i) := by
  refine ⟨fun θ => HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_eval_rotU x y (P j) θ).const_mul (z j), ?_⟩
  refine continuous_finsetSum (Finset.univ : Finset (Fin m)) fun j _ =>
    continuous_const.mul (continuous_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => ?_)
  have hv : Continuous fun θ => rotV θ x y i := by unfold rotV; fun_prop
  exact (continuous_eval_rotU x y (MvPolynomial.pderiv i (P j))).fun_mul hv

private theorem injOn_exp_mul_I_Ico (θ₀ : ℝ) :
    Set.InjOn (fun θ : ℝ => Complex.exp (θ * Complex.I)) (Set.Ico θ₀ (θ₀ + 2 * π)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hk1 : (θ₁ : ℂ) = (θ₂ : ℂ) + 2 * k * π := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination hk
  have hk2 : θ₁ = θ₂ + 2 * k * π := by simpa using congr_arg Complex.re hk1
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by
    have : -(2 * π) < (k : ℝ) * (2 * π) := by linarith [h₁.1, h₂.2]
    nlinarith [Real.two_pi_pos]
  have hk_lt : (k : ℝ) < 1 := by
    have : (k : ℝ) * (2 * π) < 2 * π := by linarith [h₁.2, h₂.1]
    nlinarith [Real.two_pi_pos]
  have hk_int : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  subst hk_int
  simpa using hk2

/-- **1D circle variation bound** (`intervalIntegral` form): on `[0, 2π]`, the total variation of
`θ ↦ ∑ j, z j * P j (x cos θ + y sin θ)` restricted to `|h θ| ≤ ε` is at most `4 d ε`. -/
private theorem intervalIntegral_abs_deriv_rotU_le {n m d : ℕ} (hd : 1 ≤ d)
    (x y : Fin n → ℝ) (z : Fin m → ℝ) (P : Fin m → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ j, (P j).totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ θ in (0 : ℝ)..(2 * π),
      (if |∑ j : Fin m, z j * MvPolynomial.eval (rotU θ x y) (P j)| ≤ ε then
        |∑ j : Fin m, z j * ∑ i : Fin n,
          MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i (P j)) * rotV θ x y i|
       else 0) ≤ 4 * (d : ℝ) * ε := by
  let h : ℝ → ℝ := fun θ => ∑ j : Fin m, z j * MvPolynomial.eval (rotU θ x y) (P j)
  let h' : ℝ → ℝ := fun θ => ∑ j : Fin m, z j * ∑ i : Fin n,
    MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i (P j)) * rotV θ x y i
  let F : ℝ → ℝ := fun θ => if |h θ| ≤ ε then |h' θ| else 0
  change ∫ θ in (0 : ℝ)..(2 * π), F θ ≤ 4 * (d : ℝ) * ε
  obtain ⟨hderiv, h'cont⟩ := hasDerivAt_and_continuous_rotU_lincomb x y z P
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun θ => (hderiv θ).continuousAt
  have hper : Function.Periodic h (2 * π) := fun θ => by simp [h, rotU_add_two_pi]
  have Fper : Function.Periodic F (2 * π) := fun θ => by
    simp [F, hper θ, h', rotU_add_two_pi, rotV_add_two_pi]
  obtain ⟨R, hRdeg, hReval⟩ := exists_poly_mul_eq_deriv_rotU hd x y z P hdeg
  by_cases hR0 : R = 0
  · have hh'0 (θ : ℝ) : h' θ = 0 := by
      have hev := hReval θ
      change R.eval (Complex.exp (θ * Complex.I)) =
        (2 * Complex.exp (θ * Complex.I)) ^ d * ((h' θ : ℝ) : ℂ) at hev
      rw [hR0, Polynomial.eval_zero] at hev
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_left
        (pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))))
    simp_rw [show ∀ θ, F θ = 0 from fun θ => by simp [F, hh'0 θ]]
    rw [intervalIntegral.integral_zero]
    positivity
  · obtain ⟨θ₀, _, hθ₀⟩ := exists_hasDerivAt_eq_zero Real.two_pi_pos hcont.continuousOn
      (by simpa using (hper 0).symm) (fun θ _ => hderiv θ)
    rw [show ∫ θ in (0 : ℝ)..(2 * π), F θ = ∫ θ in θ₀..(θ₀ + 2 * π), F θ by
      simpa using Fper.intervalIntegral_add_eq 0 θ₀]
    let S₀ : Set ℝ := {θ ∈ Set.Ico θ₀ (θ₀ + 2 * π) | h' θ = 0}
    have hinj := injOn_exp_mul_I_Ico θ₀
    have hS0_img : (fun θ : ℝ => Complex.exp (θ * Complex.I)) '' S₀ ⊆
        (R.roots.toFinset : Set ℂ) := by
      rintro w ⟨θ, ⟨_, h0⟩, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR0, Polynomial.IsRoot]
      have hev := hReval θ
      change R.eval (Complex.exp (θ * Complex.I)) =
        (2 * Complex.exp (θ * Complex.I)) ^ d * ((h' θ : ℝ) : ℂ) at hev
      rw [hev, h0, Complex.ofReal_zero, mul_zero]
    have hS0_fin : S₀.Finite :=
      ((R.roots.toFinset.finite_toSet).subset hS0_img).of_finite_image (hinj.mono fun _ h => h.1)
    let Z₀ : Finset ℝ := hS0_fin.toFinset
    have hZ0_card : Z₀.card ≤ 2 * d := by
      have himg_card : (Z₀.image (fun θ : ℝ => Complex.exp (θ * Complex.I))).card = Z₀.card :=
        Finset.card_image_of_injOn (hinj.mono fun θ hθ => (hS0_fin.mem_toFinset.mp hθ).1)
      have himg_sub : Z₀.image (fun θ : ℝ => Complex.exp (θ * Complex.I)) ⊆ R.roots.toFinset := by
        intro w hw
        obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hw
        exact hS0_img ⟨θ, hS0_fin.mem_toFinset.mp hθ, rfl⟩
      calc Z₀.card = (Z₀.image (fun θ : ℝ => Complex.exp (θ * Complex.I))).card := himg_card.symm
        _ ≤ R.roots.toFinset.card := Finset.card_le_card himg_sub
        _ ≤ R.roots.card := Multiset.toFinset_card_le _
        _ ≤ R.natDegree := Polynomial.card_roots' R
        _ ≤ 2 * d := hRdeg
    let Z : Finset ℝ := Z₀.erase θ₀
    have hZ_card : Z.card + 1 ≤ 2 * d := by
      rw [Finset.card_erase_add_one (hS0_fin.mem_toFinset.mpr
        ⟨⟨le_rfl, by linarith [Real.two_pi_pos]⟩, hθ₀⟩)]
      exact hZ0_card
    have hbound := intervalIntegral_split_zeros hε hderiv h'cont Z.card Z θ₀ (θ₀ + 2 * π) rfl
      (by linarith [Real.two_pi_pos])
      (fun t ht => by
        have htIco := (hS0_fin.mem_toFinset.mp (Finset.mem_of_mem_erase ht)).1
        exact ⟨lt_of_le_of_ne htIco.1 (Finset.ne_of_mem_erase ht).symm, htIco.2⟩)
      (fun t ht h0 => Finset.mem_erase.mpr
        ⟨ht.1.ne', hS0_fin.mem_toFinset.mpr ⟨⟨ht.1.le, ht.2⟩, h0⟩⟩)
    have hcard_le_real : ((Z.card : ℝ) + 1) ≤ 2 * (d : ℝ) := by exact_mod_cast hZ_card
    calc ∫ θ in θ₀..(θ₀ + 2 * π), F θ
        ≤ ((Z.card : ℝ) + 1) * (2 * ε) := hbound
      _ ≤ (2 * (d : ℝ)) * (2 * ε) := mul_le_mul_of_nonneg_right hcard_le_real (by positivity)
      _ = 4 * (d : ℝ) * ε := by ring

/-- **1D circle variation bound** (`lintegral` form over `Set.Icc 0 (2 * π)`). -/
private theorem lintegral_abs_deriv_rotU_le {n m d : ℕ} (hd : 1 ≤ d)
    (x y : Fin n → ℝ) (z : Fin m → ℝ) (P : Fin m → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ j, (P j).totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫⁻ θ in Set.Icc 0 (2 * π), ENNReal.ofReal
      (if |∑ j : Fin m, z j * MvPolynomial.eval (rotU θ x y) (P j)| ≤ ε then
        |∑ j : Fin m, z j * ∑ i : Fin n,
          MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i (P j)) * rotV θ x y i|
       else 0) ≤ ENNReal.ofReal (4 * (d : ℝ) * ε) := by
  obtain ⟨hderiv, h'cont⟩ := hasDerivAt_and_continuous_rotU_lincomb x y z P
  let F : ℝ → ℝ := fun θ =>
    if |∑ j : Fin m, z j * MvPolynomial.eval (rotU θ x y) (P j)| ≤ ε then
      |∑ j : Fin m, z j * ∑ i : Fin n,
        MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i (P j)) * rotV θ x y i|
    else 0
  have hcont : Continuous
      (fun θ => ∑ j : Fin m, z j * MvPolynomial.eval (rotU θ x y) (P j)) :=
    continuous_iff_continuousAt.mpr fun θ => (hderiv θ).continuousAt
  have hF_meas : Measurable F :=
    Measurable.ite (isClosed_le hcont.abs continuous_const).measurableSet
      h'cont.abs.measurable measurable_const
  have hF_int : IntegrableOn F (Set.Icc 0 (2 * π)) volume :=
    (h'cont.abs.continuousOn.integrableOn_Icc).mono' hF_meas.aestronglyMeasurable
      (ae_of_all _ fun θ => by
        dsimp only [F]
        split_ifs
        · rw [Real.norm_of_nonneg (abs_nonneg _)]
        · simp)
  change ∫⁻ θ in Set.Icc 0 (2 * π), ENNReal.ofReal (F θ) ≤ ENNReal.ofReal (4 * (d : ℝ) * ε)
  rw [← ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ fun θ => by
    dsimp only [F]; split_ifs <;> positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact intervalIntegral_abs_deriv_rotU_le hd x y z P hdeg hε

end

end CircleAndKhintchine

section DecouplingPoincareConstants

open MeasureTheory ProbabilityTheory Real Polynomial
open scoped BigOperators ENNReal NNReal Nat RealInnerProductSpace


/-! ### L3: Gaussian decoupling lower bound -/

private theorem measurePreserving_tail_pi_gaussianReal (n : ℕ) :
    MeasurePreserving (Fin.tail : (Fin (n + 1) → ℝ) → Fin n → ℝ)
      (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have h1 := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => gaussianReal 0 1) (0 : Fin (n + 1))
  have h2 := measurePreserving_snd.comp h1
  have heq : (Fin.tail : (Fin (n + 1) → ℝ) → Fin n → ℝ) =
      Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 := by
    ext x i
    simp [Fin.tail]
  rw [heq]
  exact h2

private theorem update_zero_eq_cons {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    Function.update x 0 t = Fin.cons t (Fin.tail x) := by
  ext j
  refine Fin.cases ?_ ?_ j
  · simp
  · intro i
    simp [Fin.tail, Fin.succ_ne_zero]

private theorem tail_update_zero {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    Fin.tail (Function.update x 0 t) = Fin.tail x := by
  ext i
  simp [Fin.tail, Fin.succ_ne_zero]

private theorem sqrt_two_div_pi_div_four_le_inv_sqrt_three :
    √(2 / π) / 4 ≤ (√3)⁻¹ := by
  have hpi : 3 * (2 / π) ≤ 16 := by
    have hp : (3 : ℝ) < π := Real.pi_gt_three
    rw [← mul_div_assoc]
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  have hsq : (√(2 / π) / 4) ^ 2 ≤ ((√3)⁻¹) ^ 2 := by
    rw [div_pow, sq_sqrt (by positivity), inv_pow, sq_sqrt (by norm_num),
      show (4 : ℝ) ^ 2 = 16 by norm_num, div_le_iff₀ (by norm_num)]
    have hpi3 : (2 / π) ≤ 16 / 3 := by linarith
    calc (2 / π) ≤ 16 / 3 := hpi3
      _ = 3⁻¹ * 16 := by ring
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 hsq

/-- Orthogonal change of variables aligning a nonzero vector `v : Fin m → ℝ` with coordinate `0`
under `N(0, Iₘ)`, splitting `A z` into its `v`-parallel and `vᗮ` components. -/
private theorem gaussianDecoupling_orthonormal_decomp {n m : ℕ} {v : Fin m → ℝ} (hv0 : v ≠ 0)
    (A : Fin n → Fin m → ℝ) :
    ∃ (d : ℕ) (c : Fin n → ℝ) (B : Fin n → Fin d → ℝ) (Φ : (Fin m → ℝ) → (Fin (d + 1) → ℝ)),
      MeasurePreserving Φ (Measure.pi fun _ : Fin m => gaussianReal 0 1)
        (Measure.pi fun _ : Fin (d + 1) => gaussianReal 0 1) ∧
      (∀ z, v ⬝ᵥ z = √(∑ j : Fin m, v j ^ 2) * Φ z 0) ∧
      (∀ i z, A i ⬝ᵥ z = c i * Φ z 0 + B i ⬝ᵥ Fin.tail (Φ z)) ∧
      ∑ i : Fin n, ∑ j : Fin m, A i j ^ 2 =
        (∑ i : Fin n, c i ^ 2) + ∑ i : Fin n, ∑ k : Fin d, B i k ^ 2 := by
  let E := EuclideanSpace ℝ (Fin m)
  let vLp : E := WithLp.toLp 2 v
  have hvLp_ne : vLp ≠ 0 := fun h => hv0 (congrArg WithLp.ofLp h)
  let r : ℝ := ‖vLp‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hvLp_ne
  have hr_eq : r = √(∑ j : Fin m, v j ^ 2) := by
    dsimp only [r, vLp]
    rw [← sqrt_dotProduct_self_eq_norm]
    congr 1
    simp only [dotProduct, sq]
  let vHat : E := r⁻¹ • vLp
  have hvHat_norm : ‖vHat‖ = 1 := by
    dsimp only [vHat]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr_pos), inv_mul_cancel₀ hr_pos.ne']
  have hvLp_eq : vLp = r • vHat := by
    dsimp only [vHat]
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  let S : Submodule ℝ E := ℝ ∙ vHat
  let d : ℕ := Module.finrank ℝ Sᗮ
  let b : OrthonormalBasis (Fin d) ℝ Sᗮ := stdOrthonormalBasis ℝ Sᗮ
  let u : Fin (d + 1) → E := Fin.cons vHat fun k => (b k : E)
  have hb_orth (k : Fin d) : ⟪vHat, (b k : E)⟫ = 0 :=
    (Submodule.mem_orthogonal S _).1 (b k).property vHat (Submodule.mem_span_singleton_self vHat)
  have hu_norm : ∀ j : Fin (d + 1), ‖u j‖ = 1 := fun j => by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · exact hvHat_norm
    · exact b.norm_eq_one k
  have hu_orth : Pairwise fun i j : Fin (d + 1) => ⟪u i, u j⟫ = 0 := by
    intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k₂, rfl⟩
    · exact absurd rfl hij
    · exact hb_orth k₂
    · rw [real_inner_comm]
      exact hb_orth k₁
    · exact b.inner_eq_zero fun h => hij (congrArg Fin.succ h)
  have hdecomp (w : E) :
      w = ⟪vHat, w⟫ • vHat + ∑ k : Fin d, ⟪(b k : E), w⟫ • (b k : E) := by
    let w' : E := w - ⟪vHat, w⟫ • vHat
    have hw' : w' ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro x hx
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
      dsimp only [w']
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hvHat_norm, one_pow, mul_one, sub_self, mul_zero]
    have hrep : (∑ k : Fin d, ⟪(b k : E), w'⟫ • (b k : E)) = w' := by
      have h1 := congrArg Subtype.val (b.sum_repr' ⟨w', hw'⟩)
      rw [Submodule.coe_sum] at h1
      exact (Finset.sum_congr rfl fun k _ => by rw [Submodule.coe_smul]; rfl).trans h1
    have hsum : ∑ k : Fin d, ⟪(b k : E), w⟫ • (b k : E) = w' := by
      rw [← hrep]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hb' : ⟪(b k : E), vHat⟫ = 0 := (real_inner_comm _ _).trans (hb_orth k)
      dsimp only [w']
      rw [inner_sub_right, real_inner_smul_right, hb', mul_zero, sub_zero]
    rw [hsum]
    exact (add_sub_cancel _ _).symm
  have hinner_eq (w x : E) :
      ⟪w, x⟫ = ⟪vHat, w⟫ * ⟪vHat, x⟫ + ∑ k : Fin d, ⟪(b k : E), w⟫ * ⟪(b k : E), x⟫ := by
    conv_lhs => rw [hdecomp w]
    rw [inner_add_left, real_inner_smul_left, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun k _ => real_inner_smul_left _ _ _
  have hdot_inner (a z : Fin m → ℝ) : a ⬝ᵥ z = ⟪WithLp.toLp 2 a, WithLp.toLp 2 z⟫ := by
    rw [EuclideanSpace.inner_toLp_toLp (𝕜 := ℝ), star_trivial, dotProduct_comm]
  refine ⟨d, fun i => ⟪vHat, WithLp.toLp 2 (A i)⟫, fun i k => ⟪(b k : E), WithLp.toLp 2 (A i)⟫,
    fun z j => ⟪u j, WithLp.toLp 2 z⟫, ?_, ?_, ?_, ?_⟩
  · exact (⟨by fun_prop, stdGaussian_map_inner_pi hu_norm hu_orth⟩ :
      MeasurePreserving (fun x : E => fun j : Fin (d + 1) => ⟪u j, x⟫)
        (stdGaussian E) _).comp (measurePreserving_toLp_pi_gaussianReal (Fin m))
  · intro z
    rw [hdot_inner, show (WithLp.toLp 2 v : E) = vLp from rfl, hvLp_eq, real_inner_smul_left, hr_eq]
    rfl
  · intro i z
    rw [hdot_inner, hinner_eq (WithLp.toLp 2 (A i)) (WithLp.toLp 2 z)]
    rfl
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnormA : ∑ j : Fin m, A i j ^ 2 = ‖WithLp.toLp 2 (A i)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp]
      simp only [star_trivial, dotProduct, sq]
    rw [hnormA, ← real_inner_self_eq_norm_sq, hinner_eq]
    simp only [sq]

/-- 1D Gaussian slice symmetry bounds for `t ↦ 1_{|t| ≤ 1} ‖t c + w‖`: by symmetry `t ↦ -t` and the
triangle inequality, the integral dominates both `q₁ ‖c‖` and `p₁ ‖w‖`. -/
private theorem gaussianDecoupling_slice_bounds {n : ℕ} (c w : Fin n → ℝ) {q1 p1 : ℝ}
    (hq1_eq : ∫ t, (Set.Icc (-1 : ℝ) 1).indicator (fun x => |x|) t ∂gaussianReal 0 1 = q1)
    (hp1_le : p1 ≤ ∫ t, (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t ∂gaussianReal 0 1) :
    let slice : ℝ → ℝ := fun t => if |t| ≤ 1 then √(∑ i : Fin n, (c i * t + w i) ^ 2) else 0
    q1 * √(∑ i : Fin n, c i ^ 2) ≤ ∫ t, slice t ∂gaussianReal 0 1 ∧
      p1 * √(∑ i : Fin n, w i ^ 2) ≤ ∫ t, slice t ∂gaussianReal 0 1 := by
  intro slice
  let cLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 c
  let wLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  let g : ℝ → ℝ := fun t => √(∑ i : Fin n, (c i * t + w i) ^ 2)
  have hnorm_vec (a : Fin n → ℝ) : ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n))‖ =
      √(∑ i : Fin n, a i ^ 2) := by
    rw [← sqrt_dotProduct_self_eq_norm]
    simp [dotProduct, sq]
  have hg_norm (t : ℝ) : g t = ‖t • cLp + wLp‖ := by
    have hadd : t • cLp + wLp = WithLp.toLp 2 (fun i => c i * t + w i) := by
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cLp, wLp]
      ring
    rw [hadd, hnorm_vec]
  have hslice_eq (t : ℝ) : slice t = (Set.Icc (-1 : ℝ) 1).indicator g t := by
    dsimp only [slice, g]
    rw [Set.indicator_apply]
    simp only [Set.mem_Icc, abs_le]
  have hslice_int : Integrable slice (gaussianReal 0 1) := by
    rw [show slice = (Set.Icc (-1 : ℝ) 1).indicator g from funext hslice_eq]
    refine (integrable_const (‖cLp‖ + ‖wLp‖)).mono'
      ((Measurable.indicator (Finset.measurable_sum _ fun i _ => by fun_prop).sqrt
        measurableSet_Icc).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
      change g t ≤ ‖cLp‖ + ‖wLp‖
      rw [hg_norm]
      calc ‖t • cLp + wLp‖ ≤ ‖t • cLp‖ + ‖wLp‖ := norm_add_le _ _
        _ = |t| * ‖cLp‖ + ‖wLp‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖cLp‖ + ‖wLp‖ := by gcongr; exact abs_le.2 ht
        _ = ‖cLp‖ + ‖wLp‖ := by ring
    · rw [Set.indicator_of_notMem ht, norm_zero]
      positivity
  have hmp_neg : MeasurePreserving (fun t : ℝ => -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, gaussianReal_zero_map_neg (1 : ℝ≥0)⟩
  have hslice_neg_int : Integrable (fun t => slice (-t)) (gaussianReal 0 1) :=
    hmp_neg.integrable_comp_of_integrable hslice_int
  have hsum_eq : ∫ t, (slice t + slice (-t)) ∂gaussianReal 0 1 =
      2 * ∫ t, slice t ∂gaussianReal 0 1 := by
    rw [integral_add hslice_int hslice_neg_int,
      hmp_neg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding slice]
    ring
  have hneg_slice (t : ℝ) : slice (-t) = (Set.Icc (-1 : ℝ) 1).indicator (fun s => g (-s)) t := by
    rw [hslice_eq, Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_Icc, show (-1 : ℝ) ≤ -t ∧ -t ≤ 1 ↔ -1 ≤ t ∧ t ≤ 1 by
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩]
  have hdom_slice (c₀ : ℝ) {u : ℝ → ℝ}
      (hu : Integrable ((Set.Icc (-1 : ℝ) 1).indicator u) (gaussianReal 0 1))
      (hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1, c₀ * u t ≤ g t + g (-t)) :
      c₀ * ∫ t, (Set.Icc (-1 : ℝ) 1).indicator u t ∂gaussianReal 0 1 ≤
        2 * ∫ t, slice t ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]
    refine (integral_mono (hu.const_mul c₀) (hslice_int.add hslice_neg_int) fun t => ?_).trans_eq
      hsum_eq
    simp only [Pi.add_apply, hneg_slice, hslice_eq]
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · simp only [Set.indicator_of_mem ht]
      exact hpt t ht
    · simp only [Set.indicator_of_notMem ht, mul_zero, add_zero, le_rfl]
  constructor
  · have habs_int : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun x : ℝ => |x|))
        (gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).mono'
        (Measurable.indicator (by fun_prop) measurableSet_Icc).aestronglyMeasurable
        (ae_of_all _ fun t => by
          by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
          · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_abs]
            exact abs_le.2 ht
          · simp [ht])
    have h_int := hdom_slice (2 * ‖cLp‖) habs_int fun t _ => by
      simp only [hg_norm]
      have hsub : (t • cLp + wLp) - ((-t) • cLp + wLp) = (2 * t) • cLp := by
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have h1 := norm_sub_le (t • cLp + wLp) ((-t) • cLp + wLp)
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      linarith
    rw [hq1_eq, hnorm_vec] at h_int
    linarith
  · have h_int := hdom_slice (2 * ‖wLp‖) ((integrable_const (1 : ℝ)).indicator measurableSet_Icc)
      fun t _ => by
        simp only [hg_norm]
        have hadd : (t • cLp + wLp) + ((-t) • cLp + wLp) = (2 : ℝ) • wLp := by
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have h1 := norm_add_le (t • cLp + wLp) ((-t) • cLp + wLp)
        rw [hadd, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        linarith
    rw [hnorm_vec] at h_int
    have hp1_mul := mul_le_mul_of_nonneg_left hp1_le (by positivity : 0 ≤ 2 * √(∑ i, w i ^ 2))
    linarith

/-- **Gaussian decoupling lower bound**: conditioning on `|v ⬝ᵥ z| ≤ ε` for
`ε ≥ √(∑ j, v j ^ 2)` retains at least `(√(2 / π) / 4) * ‖A‖_F` of the Frobenius norm
in expectation under `z ~ N(0, Iₘ)`. -/
private theorem gaussianDecoupling_lb {n m : ℕ} (v : Fin m → ℝ) (A : Fin n → Fin m → ℝ)
    {ε q1 p1 : ℝ} (hv : √(∑ j : Fin m, v j ^ 2) ≤ ε)
    (hq1_pos : 0 < q1) (hp1_pos : 0 < p1)
    (hq1_eq : ∫ t, (Set.Icc (-1 : ℝ) 1).indicator (fun x => |x|) t ∂gaussianReal 0 1 = q1)
    (hp1_le : p1 ≤ ∫ t, (Set.Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t ∂gaussianReal 0 1)
    (hconst : 1 / q1 ^ 2 + 3 / p1 ^ 2 ≤ 16 / (2 / π))
    (hL2 : ∀ {n' m' : ℕ} (b : Fin n' → Fin m' → ℝ),
      Integrable (fun g => √(∑ i : Fin n', (b i ⬝ᵥ g) ^ 2))
        (Measure.pi fun _ : Fin m' => gaussianReal 0 1) ∧
      (√3)⁻¹ * √(∑ i : Fin n', ∑ k : Fin m', b i k ^ 2) ≤
        ∫ g, √(∑ i : Fin n', (b i ⬝ᵥ g) ^ 2)
          ∂(Measure.pi fun _ : Fin m' => gaussianReal 0 1)) :
    Integrable (fun z => if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0)
      (Measure.pi fun _ : Fin m => gaussianReal 0 1) ∧
    (√(2 / π) / 4) * √(∑ i : Fin n, ∑ j : Fin m, A i j ^ 2) ≤
      ∫ z, (if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0)
        ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) := by
  have hdom {m' : ℕ} (M : Fin n → Fin m' → ℝ) (p : (Fin m' → ℝ) → Prop) [DecidablePred p]
      (hp : MeasurableSet {y | p y}) :
      Integrable (fun y => if p y then √(∑ i : Fin n, (M i ⬝ᵥ y) ^ 2) else 0)
        (Measure.pi fun _ : Fin m' => gaussianReal 0 1) :=
    (hL2 M).1.mono' (Measurable.ite hp
      (Finset.measurable_sum _ fun i _ => by fun_prop).sqrt measurable_const).aestronglyMeasurable
      (ae_of_all _ fun y => by split_ifs <;> simp [abs_of_nonneg (sqrt_nonneg _), sqrt_nonneg])
  let γm := Measure.pi fun _ : Fin m => gaussianReal 0 1
  let F : (Fin m → ℝ) → ℝ := fun z =>
    if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0
  have hF_int : Integrable F γm := hdom A _ (measurableSet_le (by fun_prop) measurable_const)
  refine ⟨hF_int, ?_⟩
  by_cases hv0 : v = 0
  · change _ ≤ ∫ z, F z ∂γm
    simp_rw [show ∀ z, F z = √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) from fun z => by
      simp only [F, hv0, zero_dotProduct, abs_zero, (sqrt_nonneg _).trans hv, ↓reduceIte]]
    exact (mul_le_mul_of_nonneg_right sqrt_two_div_pi_div_four_le_inv_sqrt_three
      (sqrt_nonneg _)).trans (hL2 A).2
  · obtain ⟨d, c, B, Φ, hmpΦ, hv_dot, hA_dot, hAsq_eq⟩ :=
      gaussianDecoupling_orthonormal_decomp hv0 A
    let γd1 := Measure.pi fun _ : Fin (d + 1) => gaussianReal 0 1
    let A' : Fin n → Fin (d + 1) → ℝ := fun i => Fin.cons (c i) (B i)
    have hA'_dot (i : Fin n) (y : Fin (d + 1) → ℝ) :
        A' i ⬝ᵥ y = c i * y 0 + B i ⬝ᵥ Fin.tail y := by
      rw [dotProduct, Fin.sum_univ_succ]
      simp only [A', Fin.cons_zero, Fin.cons_succ, Fin.tail, dotProduct]
    let G : (Fin (d + 1) → ℝ) → ℝ := fun y =>
      if |√(∑ j : Fin m, v j ^ 2) * y 0| ≤ ε then √(∑ i : Fin n, (A' i ⬝ᵥ y) ^ 2) else 0
    let H : (Fin (d + 1) → ℝ) → ℝ := fun y =>
      if |y 0| ≤ 1 then √(∑ i : Fin n, (A' i ⬝ᵥ y) ^ 2) else 0
    have hG_int : Integrable G γd1 := hdom A' _ (measurableSet_le (by fun_prop) measurable_const)
    have hH_int : Integrable H γd1 := hdom A' _ (measurableSet_le (by fun_prop) measurable_const)
    let J : ℝ := ∫ y, H y ∂γd1
    have hJ_le_F : J ≤ ∫ z, F z ∂γm := by
      rw [show ∫ z, F z ∂γm = ∫ y, G y ∂γd1 by
        simp_rw [show ∀ z, F z = G (Φ z) from fun z => by
          simp only [F, G, hv_dot, hA_dot, hA'_dot]]
        dsimp only [γm, γd1]
        rw [← hmpΦ.map_eq, integral_map hmpΦ.measurable.aemeasurable
          (hmpΦ.map_eq.symm ▸ hG_int.aestronglyMeasurable)]]
      refine integral_mono hH_int hG_int fun y => ?_
      dsimp only [H, G]
      split_ifs with hy hry
      · exact le_rfl
      · exact absurd (((abs_mul _ _).trans (by rw [abs_of_nonneg (sqrt_nonneg _)])).trans_le
          ((mul_le_of_le_one_right (sqrt_nonneg _) hy).trans hv)) hry
      · positivity
      · exact le_rfl
    have hH_upd (y : Fin (d + 1) → ℝ) (t : ℝ) : H (Function.update y 0 t) =
        if |t| ≤ 1 then √(∑ i : Fin n, (c i * t + B i ⬝ᵥ Fin.tail y) ^ 2) else 0 := by
      simp only [H, hA'_dot, Function.update_self, tail_update_zero]
    have hslice (y : Fin (d + 1) → ℝ) := by
      simpa only [← hH_upd y] using
        gaussianDecoupling_slice_bounds c (fun i => B i ⬝ᵥ Fin.tail y) hq1_eq hp1_le
    have hH_slice_int :
        Integrable (fun y => ∫ t, H (Function.update y 0 t) ∂gaussianReal 0 1) γd1 :=
      ((measurePreserving_update (fun _ : Fin (d + 1) => gaussianReal 0 1)
        0).integrable_comp_of_integrable hH_int).integral_prod_left
    have hH_slice_eq : ∫ y, (∫ t, H (Function.update y 0 t) ∂gaussianReal 0 1) ∂γd1 = J :=
      integral_integral_update (fun _ : Fin (d + 1) => gaussianReal 0 1) hH_int 0
    have hC_sq : ∑ i : Fin n, c i ^ 2 ≤ J ^ 2 / q1 ^ 2 :=
      (le_div_iff₀ (pow_pos hq1_pos 2)).2 (by
        have hC_bound : q1 * √(∑ i : Fin n, c i ^ 2) ≤ J := by
          simpa only [integral_const, probReal_univ, one_smul, hH_slice_eq] using
            integral_mono (integrable_const _) hH_slice_int fun y => (hslice y).1
        simpa [mul_pow, mul_comm, sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using
          pow_le_pow_left₀ (by positivity) hC_bound 2)
    have hB_sq : ∑ i : Fin n, ∑ k : Fin d, B i k ^ 2 ≤ 3 * (J ^ 2 / p1 ^ 2) := by
      have hmp_tail := measurePreserving_tail_pi_gaussianReal d
      have h1 := integral_mono ((hmp_tail.integrable_comp_of_integrable (hL2 B).1).const_mul p1)
        hH_slice_int fun y => (hslice y).2
      rw [integral_const_mul, hH_slice_eq] at h1
      change p1 * ∫ y, √(∑ i : Fin n, (B i ⬝ᵥ Fin.tail y) ^ 2) ∂γd1 ≤ J at h1
      rw [show ∫ y, √(∑ i : Fin n, (B i ⬝ᵥ Fin.tail y) ^ 2) ∂γd1 =
          ∫ g, √(∑ i : Fin n, (B i ⬝ᵥ g) ^ 2) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) by
        dsimp only [γd1]
        rw [← hmp_tail.map_eq, integral_map hmp_tail.measurable.aemeasurable
          (hmp_tail.map_eq.symm ▸ (hL2 B).1.aestronglyMeasurable)]] at h1
      have hsq := pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left (hL2 B).2 hp1_pos.le).trans h1) 2
      rw [mul_pow, mul_pow, inv_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      rw [show 3 * (J ^ 2 / p1 ^ 2) = J ^ 2 / (p1 ^ 2 * 3⁻¹) by ring,
        le_div_iff₀ (mul_pos (pow_pos hp1_pos 2) (by norm_num))]
      linarith
    have hAsq_le : ∑ i : Fin n, ∑ j : Fin m, A i j ^ 2 ≤ (16 / (2 / π)) * J ^ 2 :=
      hAsq_eq.trans_le (((add_le_add hC_sq hB_sq).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hconst (sq_nonneg J)))
    refine ((sq_le_sq₀ (by positivity)
      (integral_nonneg fun y => by dsimp only [H]; split_ifs <;> positivity)).1 ?_).trans hJ_le_F
    rw [mul_pow, div_pow, sq_sqrt (by positivity),
      sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hAsq_le (by positivity)).trans_eq
      (by field_simp [div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]; norm_num)

/-! ### L8: Univariate and multivariate Gaussian Poincaré inequalities -/

private noncomputable abbrev hermiteR (k : ℕ) : ℝ[X] :=
  (Polynomial.hermite k).map (algebraMap ℤ ℝ)

private theorem hermiteR_monic (k : ℕ) : (hermiteR k).Monic :=
  (Polynomial.hermite_monic k).map (algebraMap ℤ ℝ)

private theorem hermiteR_natDegree (k : ℕ) : (hermiteR k).natDegree = k := by
  rw [hermiteR, (Polynomial.hermite_monic k).natDegree_map, Polynomial.natDegree_hermite]

private theorem hermiteR_zero : hermiteR 0 = 1 := by
  simp only [hermiteR, Polynomial.hermite_zero, Polynomial.C_1, Polynomial.map_one]

private theorem derivative_hermiteR_succ (k : ℕ) :
    Polynomial.derivative (hermiteR (k + 1)) = C ((k : ℝ) + 1) * hermiteR k := by
  rw [hermiteR, hermiteR, Polynomial.derivative_map, Polynomial.derivative_hermite_succ]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_natCast,
    Polynomial.map_one, map_add, map_natCast, map_one]

private theorem exists_eq_sum_hermiteR :
    ∀ (d : ℕ) (p : ℝ[X]), p.natDegree ≤ d →
      ∃ a : ℕ → ℝ, p = ∑ k ∈ Finset.range (d + 1), C (a k) * hermiteR k
  | 0, p, hp => by
    refine ⟨fun _ => p.coeff 0, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, hermiteR_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_le_zero hp
  | d + 1, p, hp => by
    set c : ℝ := p.coeff (d + 1)
    set q : ℝ[X] := p - C c * hermiteR (d + 1)
    have hq_deg : q.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
      · have hlead : (hermiteR (d + 1)).coeff (d + 1) = 1 := by
          nth_rw 2 [← hermiteR_natDegree (d + 1)]
          exact (hermiteR_monic (d + 1)).leadingCoeff
        rw [hlead, mul_one, sub_self]
      · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt)
        have hh0 : (hermiteR (d + 1)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt ((hermiteR_natDegree (d + 1)).symm ▸ hgt)
        rw [hp0, hh0, mul_zero, sub_zero]
    obtain ⟨a, ha⟩ := exists_eq_sum_hermiteR d q hq_deg
    refine ⟨fun k => if k = d + 1 then c else a k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ k ∈ Finset.range (d + 1),
        C (if k = d + 1 then c else a k) * hermiteR k = q := by
      rw [ha]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ d + 1 := (Finset.mem_range.1 hk).ne
      simp only [hne, ↓reduceIte]
    rw [hsum]
    ring

private theorem hermiteR_eval_eq_normalizedHermite (k : ℕ) (x : ℝ) :
    (hermiteR k).eval x = √(k ! : ℝ) * normalizedHermite k x := by
  have hpos : (0 : ℝ) < √(k ! : ℝ) := sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos k))
  rw [normalizedHermite_def, mul_div_cancel₀ _ hpos.ne', hermiteR, eval_map_algebraMap]

private theorem integral_sum_mul_normalizedHermite_sq (s : Finset ℕ) (b : ℕ → ℝ)
    {f : ℕ → ℕ} (hf : Function.Injective f) :
    ∫ x, (∑ k ∈ s, b k * normalizedHermite (f k) x) ^ 2 ∂gaussianReal 0 1 =
      ∑ k ∈ s, b k ^ 2 := by
  have hpt (x : ℝ) : (∑ k ∈ s, b k * normalizedHermite (f k) x) ^ 2 =
      ∑ j ∈ s, ∑ k ∈ s, (b j * b k) * (normalizedHermite (f j) x * normalizedHermite (f k) x) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hpt]
  have hint_jk (j k : ℕ) : Integrable
      (fun x => (b j * b k) * (normalizedHermite (f j) x * normalizedHermite (f k) x))
      (gaussianReal 0 1) := by
    simpa only [Pi.mul_apply] using
      ((memLp_normalizedHermite (f j)).integrable_mul (memLp_normalizedHermite (f k))).const_mul _
  have hint_inner (j : ℕ) : Integrable (fun x => ∑ k ∈ s,
      (b j * b k) * (normalizedHermite (f j) x * normalizedHermite (f k) x))
      (gaussianReal 0 1) :=
    integrable_finsetSum s fun k _ => hint_jk j k
  rw [integral_finsetSum s fun j _ => hint_inner j]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum s fun k _ => hint_jk j k]
  have hterm (k : ℕ) :
      ∫ x, (b j * b k) * (normalizedHermite (f j) x * normalizedHermite (f k) x) ∂gaussianReal 0 1 =
        if j = k then b j ^ 2 else 0 := by
    rw [integral_const_mul, integral_normalizedHermite_mul_normalizedHermite]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, mul_one, sq]
    · have hfj : f j ≠ f k := fun h => hjk (hf h)
      simp only [hfj, hjk, ↓reduceIte, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq, hj, ite_true]

/-- **Univariate Gaussian Poincaré inequality**: for any real polynomial `p`,
`Var[p(G)] ≤ E[p'(G)²]` for `G ~ N(0, 1)`. -/
private theorem poincare_gaussian_univ (p : ℝ[X]) :
    ∫ x, (p.eval x - ∫ y, p.eval y ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 ≤
      ∫ x, (p.derivative.eval x) ^ 2 ∂gaussianReal 0 1 := by
  obtain ⟨a, ha⟩ := exists_eq_sum_hermiteR p.natDegree p le_rfl
  set d : ℕ := p.natDegree
  set c : ℕ → ℝ := fun k => a k * √(k ! : ℝ)
  have hp_eval (x : ℝ) : p.eval x =
      c 0 + ∑ k ∈ Finset.range d, c (k + 1) * normalizedHermite (k + 1) x := by
    have ha' := congrArg (eval x) ha
    rw [eval_finsetSum, Finset.sum_range_succ'] at ha'
    simp only [eval_mul, eval_C, hermiteR_eval_eq_normalizedHermite, normalizedHermite_zero,
      mul_one, ← mul_assoc] at ha'
    rw [ha', add_comm]
  have hmean : ∫ y, p.eval y ∂gaussianReal 0 1 = c 0 := by
    simp_rw [hp_eval]
    have hint_tail : Integrable
        (fun y => ∑ k ∈ Finset.range d, c (k + 1) * normalizedHermite (k + 1) y)
        (gaussianReal 0 1) :=
      integrable_finsetSum _ fun k _ =>
        ((memLp_normalizedHermite (k + 1)).integrable one_le_two).const_mul _
    rw [integral_add (integrable_const _) hint_tail, integral_const, probReal_univ, one_smul]
    have hzero (k : ℕ) : ∫ y, c (k + 1) * normalizedHermite (k + 1) y ∂gaussianReal 0 1 = 0 := by
      have := integral_normalizedHermite_mul_normalizedHermite (k + 1) 0
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        normalizedHermite_zero, mul_one] at this
      rw [integral_const_mul, this, mul_zero]
    rw [integral_finsetSum _ fun k _ =>
      ((memLp_normalizedHermite (k + 1)).integrable one_le_two).const_mul _]
    simp_rw [hzero, Finset.sum_const_zero, add_zero]
  have hsub (x : ℝ) : p.eval x - ∫ y, p.eval y ∂gaussianReal 0 1 =
      ∑ k ∈ Finset.range d, c (k + 1) * normalizedHermite (k + 1) x := by
    rw [hmean, hp_eval, add_sub_cancel_left]
  have hderiv_poly : p.derivative =
      ∑ k ∈ Finset.range d, C (a (k + 1) * ((k : ℝ) + 1)) * hermiteR k := by
    conv_lhs => rw [ha]
    rw [Finset.sum_range_succ', derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      hermiteR_zero, derivative_one, mul_zero, add_zero, derivative_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_hermiteR_succ, C_mul]
    ring
  have hderiv_eval (x : ℝ) : p.derivative.eval x =
      ∑ k ∈ Finset.range d, (√((k : ℝ) + 1) * c (k + 1)) * normalizedHermite k x := by
    rw [hderiv_poly, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, hermiteR_eval_eq_normalizedHermite]
    have hfac : √(((k + 1)! : ℕ) : ℝ) = √((k : ℝ) + 1) * √(k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        sqrt_mul (by positivity)]
    dsimp only [c]
    rw [hfac]
    have hsq : √((k : ℝ) + 1) * √((k : ℝ) + 1) = (k : ℝ) + 1 := mul_self_sqrt (by positivity)
    calc a (k + 1) * ((k : ℝ) + 1) * (√(k ! : ℝ) * normalizedHermite k x)
        = a (k + 1) * (√((k : ℝ) + 1) * √((k : ℝ) + 1)) *
            (√(k ! : ℝ) * normalizedHermite k x) := by rw [hsq]
      _ = √((k : ℝ) + 1) * (a (k + 1) * (√((k : ℝ) + 1) * √(k ! : ℝ))) *
            normalizedHermite k x := by ring
  simp_rw [hsub, hderiv_eval]
  rw [integral_sum_mul_normalizedHermite_sq (Finset.range d)
    (fun k => c (k + 1)) Nat.succ_injective]
  have hRHS := integral_sum_mul_normalizedHermite_sq (Finset.range d)
    (fun k => √((k : ℝ) + 1) * c (k + 1)) Function.injective_id
  simp only [id_eq] at hRHS
  rw [hRHS]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_pow (√((k : ℝ) + 1)), sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (c (k + 1)), Nat.cast_nonneg (α := ℝ) k]

private theorem finSuccEquiv_pderiv_zero {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.pderiv 0 p) =
      Polynomial.derivative (MvPolynomial.finSuccEquiv ℝ n p) := by
  ext k m
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_pderiv,
    Polynomial.coeff_derivative]
  have hcons : m.cons k + Finsupp.single (0 : Fin (n + 1)) 1 = m.cons (k + 1) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)]
  rw [hcons, Finsupp.cons_zero, mul_comm ((MvPolynomial.finSuccEquiv ℝ n p).coeff (k + 1)),
    show ((k : MvPolynomial (Fin n) ℝ) + 1) = MvPolynomial.C ((k : ℝ) + 1) by simp,
    MvPolynomial.coeff_C_mul, MvPolynomial.finSuccEquiv_coeff_coeff]
  ring

private theorem finSuccEquiv_coeff_pderiv_succ {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (i : Fin n) (k : ℕ) :
    (MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.pderiv i.succ p)).coeff k =
      MvPolynomial.pderiv i ((MvPolynomial.finSuccEquiv ℝ n p).coeff k) := by
  ext m
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv, MvPolynomial.finSuccEquiv_coeff_coeff]
  have hcons : m.cons k + Finsupp.single i.succ 1 = (m + Finsupp.single i 1).cons k := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp [Finsupp.single_eq_of_ne (Fin.succ_ne_zero i).symm]
    · intro r
      simp [Finsupp.single_apply, Fin.succ_inj]
  rw [hcons, Finsupp.cons_succ]

private theorem integral_update_zero_pi_gaussianReal {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1)) :
    ∫ x, (∫ t, f (Fin.cons t (Fin.tail x)) ∂gaussianReal 0 1)
        ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) =
      ∫ x, f x ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) := by
  have h := integral_integral_update (fun _ : Fin (n + 1) => gaussianReal 0 1) hf 0
  simpa only [update_zero_eq_cons] using h

private theorem integrable_integral_update_zero_pi_gaussianReal {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1)) :
    Integrable (fun x => ∫ t, f (Fin.cons t (Fin.tail x)) ∂gaussianReal 0 1)
      (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) := by
  have h := ((measurePreserving_update (fun _ : Fin (n + 1) => gaussianReal 0 1)
    0).integrable_comp_of_integrable hf).integral_prod_left
  simpa only [update_zero_eq_cons, Function.comp_apply] using h

private theorem integral_tail_pi_gaussianReal {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : AEStronglyMeasurable g (Measure.pi fun _ : Fin n => gaussianReal 0 1)) :
    ∫ x, g (Fin.tail x) ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) =
      ∫ y, g y ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have hmp := measurePreserving_tail_pi_gaussianReal n
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)]

/-- Explicit conditional expectation polynomial obtained by integrating out coordinate `0`
under the standard Gaussian. -/
private noncomputable def condExpZeroPoly {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ k ∈ (MvPolynomial.finSuccEquiv ℝ n p).support,
    MvPolynomial.C (∫ t : ℝ, t ^ k ∂gaussianReal 0 1) *
      (MvPolynomial.finSuccEquiv ℝ n p).coeff k

private theorem eval_condExpZeroPoly {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (s : Fin n → ℝ) :
    MvPolynomial.eval s (condExpZeroPoly p) =
      ∫ t : ℝ, MvPolynomial.eval (Fin.cons t s) p ∂gaussianReal 0 1 := by
  let P := MvPolynomial.finSuccEquiv ℝ n p
  have hpt (t : ℝ) : MvPolynomial.eval (Fin.cons t s) p =
      ∑ k ∈ P.support, MvPolynomial.eval s (P.coeff k) * t ^ k := by
    rw [MvPolynomial.eval_eq_eval_mv_eval' s t p]
    conv_lhs =>
      rw [← (MvPolynomial.finSuccEquiv ℝ n p).sum_monomial_eq, Polynomial.sum_def,
        Polynomial.map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_monomial, eval_monomial]
  simp_rw [hpt]
  rw [integral_finsetSum P.support fun k _ =>
    (integrable_eval_gaussianReal (C (MvPolynomial.eval s (P.coeff k)) * X ^ k)).congr
      (ae_of_all _ fun t => by simp)]
  rw [condExpZeroPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, MvPolynomial.eval_C, integral_const_mul, mul_comm]

private theorem eval_pderiv_condExpZeroPoly {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (i : Fin n) (s : Fin n → ℝ) :
    MvPolynomial.eval s (MvPolynomial.pderiv i (condExpZeroPoly p)) =
      ∫ t : ℝ, MvPolynomial.eval (Fin.cons t s) (MvPolynomial.pderiv i.succ p)
        ∂gaussianReal 0 1 := by
  let P := MvPolynomial.finSuccEquiv ℝ n p
  let Q := MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.pderiv i.succ p)
  have hsub : Q.support ⊆ P.support := by
    intro k hk
    rw [Polynomial.mem_support_iff] at hk ⊢
    rw [finSuccEquiv_coeff_pderiv_succ] at hk
    intro h0
    rw [h0, map_zero] at hk
    exact hk rfl
  have hpt (t : ℝ) : MvPolynomial.eval (Fin.cons t s) (MvPolynomial.pderiv i.succ p) =
      ∑ k ∈ P.support, MvPolynomial.eval s (MvPolynomial.pderiv i (P.coeff k)) * t ^ k := by
    rw [MvPolynomial.eval_eq_eval_mv_eval' s t]
    conv_lhs =>
      rw [← (MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.pderiv i.succ p)).sum_monomial_eq,
        Polynomial.sum_def, Polynomial.map_sum, eval_finsetSum]
    refine (Finset.sum_subset hsub fun k _ hk => ?_).trans (Finset.sum_congr rfl fun k _ => ?_)
    · rw [Polynomial.notMem_support_iff.1 hk, Polynomial.monomial_zero_right,
        Polynomial.map_zero, eval_zero]
    · rw [Polynomial.map_monomial, eval_monomial, finSuccEquiv_coeff_pderiv_succ]
  simp_rw [hpt]
  rw [integral_finsetSum P.support fun k _ =>
    (integrable_eval_gaussianReal
      (C (MvPolynomial.eval s (MvPolynomial.pderiv i (P.coeff k))) * X ^ k)).congr
      (ae_of_all _ fun t => by simp)]
  rw [condExpZeroPoly, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C, integral_const_mul, mul_comm]

private theorem integral_sq_sub_eq_var_add_sq_gaussianReal (ps : ℝ[X]) (μ : ℝ) :
    ∫ t, (ps.eval t - μ) ^ 2 ∂gaussianReal 0 1 =
      ∫ t, (ps.eval t - ∫ u, ps.eval u ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 +
        ((∫ u, ps.eval u ∂gaussianReal 0 1) - μ) ^ 2 := by
  let c := ∫ u, ps.eval u ∂gaussianReal 0 1
  have hsq (t : ℝ) : (ps.eval t - μ) ^ 2 =
      (ps.eval t - c) ^ 2 + 2 * (c - μ) * (ps.eval t - c) + (c - μ) ^ 2 := by ring
  have hint1 : Integrable (fun t => (ps.eval t - c) ^ 2) (gaussianReal 0 1) :=
    (integrable_eval_gaussianReal ((ps - C c) ^ 2)).congr (ae_of_all _ fun _ => by simp)
  have hint2 : Integrable (fun t => 2 * (c - μ) * (ps.eval t - c)) (gaussianReal 0 1) :=
    ((integrable_eval_gaussianReal (ps - C c)).const_mul (2 * (c - μ))).congr
      (ae_of_all _ fun _ => by simp)
  have hint12 : Integrable (fun t => (ps.eval t - c) ^ 2 + 2 * (c - μ) * (ps.eval t - c))
      (gaussianReal 0 1) := hint1.add hint2
  have hzero : ∫ t, 2 * (c - μ) * (ps.eval t - c) ∂gaussianReal 0 1 = 0 := by
    rw [integral_const_mul, integral_sub (integrable_eval_gaussianReal ps) (integrable_const c),
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  simp_rw [hsq]
  rw [integral_add hint12 (integrable_const _), integral_add hint1 hint2,
    hzero, add_zero, integral_const, probReal_univ, one_smul]

private theorem integral_sq_pderiv_condExpZeroPoly_le {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (i : Fin n) :
    ∫ y, (MvPolynomial.eval y (MvPolynomial.pderiv i (condExpZeroPoly p))) ^ 2
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i.succ p)) ^ 2
        ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) := by
  let γn := Measure.pi fun _ : Fin n => gaussianReal 0 1
  let γ := Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1
  let q := condExpZeroPoly p
  have hmp := measurePreserving_tail_pi_gaussianReal n
  have hqi_tail : Integrable
      (fun x => (MvPolynomial.eval (Fin.tail x) (MvPolynomial.pderiv i q)) ^ 2) γ :=
    ((memLp_eval_pi_gaussianReal _).comp_measurePreserving hmp).integrable_sq
  have hpi_sq : Integrable (fun x => (MvPolynomial.eval x (MvPolynomial.pderiv i.succ p)) ^ 2) γ :=
    (memLp_eval_pi_gaussianReal _).integrable_sq
  have hqi_sm : AEStronglyMeasurable
      (fun y => (MvPolynomial.eval y (MvPolynomial.pderiv i q)) ^ 2) γn :=
    (memLp_eval_pi_gaussianReal _).integrable_sq.aestronglyMeasurable
  rw [← integral_tail_pi_gaussianReal hqi_sm]
  calc ∫ x, (MvPolynomial.eval (Fin.tail x) (MvPolynomial.pderiv i q)) ^ 2 ∂γ
      ≤ ∫ x, (∫ t, (MvPolynomial.eval (Fin.cons t (Fin.tail x))
          (MvPolynomial.pderiv i.succ p)) ^ 2 ∂gaussianReal 0 1) ∂γ := by
        refine integral_mono hqi_tail (integrable_integral_update_zero_pi_gaussianReal hpi_sq)
          fun x => ?_
        let Qi : ℝ[X] := Polynomial.map (MvPolynomial.eval (Fin.tail x))
          (MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.pderiv i.succ p))
        have hQi (t : ℝ) : Qi.eval t =
            MvPolynomial.eval (Fin.cons t (Fin.tail x)) (MvPolynomial.pderiv i.succ p) :=
          (MvPolynomial.eval_eq_eval_mv_eval' (Fin.tail x) t _).symm
        have hCS := sq_integral_mul_le (P := gaussianReal 0 1)
          (f := fun t => MvPolynomial.eval (Fin.cons t (Fin.tail x)) (MvPolynomial.pderiv i.succ p))
          (g := fun _ => (1 : ℝ))
          ((integrable_eval_gaussianReal (Qi ^ 2)).congr (ae_of_all _ fun _ => by simp [hQi]))
          (integrable_const _)
          ((integrable_eval_gaussianReal Qi).congr (ae_of_all _ fun _ => by simp [hQi]))
        simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hCS
        rw [eval_pderiv_condExpZeroPoly]
        exact hCS
    _ = ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i.succ p)) ^ 2 ∂γ :=
        integral_update_zero_pi_gaussianReal hpi_sq

/-- **Multivariate Gaussian Poincaré inequality**: for any `p : MvPolynomial (Fin n) ℝ`,
`Var[p(G)] ≤ ∑ i, E[(∂ᵢ p)(G)²]` under `G ~ N(0, Iₙ)`. -/
private theorem poincare_gaussian_mv : ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ),
    ∫ x, (MvPolynomial.eval x p -
        ∫ y, MvPolynomial.eval y p ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ^ 2
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      ∑ i : Fin n, ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)
  | 0, p => by
    let γ₀ := Measure.pi fun _ : Fin 0 => gaussianReal 0 1
    have hconst (x : Fin 0 → ℝ) :
        MvPolynomial.eval x p - ∫ y, MvPolynomial.eval y p ∂γ₀ = 0 := by
      have heq (y : Fin 0 → ℝ) : MvPolynomial.eval y p = MvPolynomial.eval x p := by
        rw [Subsingleton.elim y x]
      simp_rw [heq, integral_const, probReal_univ, one_smul, sub_self]
    change ∫ x, (MvPolynomial.eval x p - ∫ y, MvPolynomial.eval y p ∂γ₀) ^ 2 ∂γ₀ ≤
      ∑ i : Fin 0, ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2 ∂γ₀
    simp only [hconst, zero_pow two_ne_zero, integral_zero, Fin.sum_univ_zero, le_refl]
  | n + 1, p => by
    let γn := Measure.pi fun _ : Fin n => gaussianReal 0 1
    let γ := Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1
    let μ : ℝ := ∫ y, MvPolynomial.eval y p ∂γ
    let q : MvPolynomial (Fin n) ℝ := condExpZeroPoly p
    let P := MvPolynomial.finSuccEquiv ℝ n p
    have hp_lp : MemLp (fun x => MvPolynomial.eval x p) 2 γ := memLp_eval_pi_gaussianReal p
    have hvar_int : Integrable (fun x => (MvPolynomial.eval x p - μ) ^ 2) γ :=
      (hp_lp.sub (memLp_const μ)).integrable_sq
    have hq_lp : MemLp (fun y => MvPolynomial.eval y q) 2 γn := memLp_eval_pi_gaussianReal q
    have hμ_eq : μ = ∫ y, MvPolynomial.eval y q ∂γn := by
      change ∫ x, MvPolynomial.eval x p ∂γ = _
      rw [← integral_update_zero_pi_gaussianReal (hp_lp.integrable one_le_two)]
      simp_rw [← eval_condExpZeroPoly]
      exact integral_tail_pi_gaussianReal hq_lp.aestronglyMeasurable
    have hslice (x : Fin (n + 1) → ℝ) :
        ∫ t, (MvPolynomial.eval (Fin.cons t (Fin.tail x)) p - μ) ^ 2 ∂gaussianReal 0 1 =
          ∫ t, ((Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval t -
            ∫ u, (Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval u ∂gaussianReal 0 1) ^ 2
            ∂gaussianReal 0 1 + (MvPolynomial.eval (Fin.tail x) q - μ) ^ 2 := by
      have hps (t : ℝ) : (Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval t =
          MvPolynomial.eval (Fin.cons t (Fin.tail x)) p :=
        (MvPolynomial.eval_eq_eval_mv_eval' (Fin.tail x) t p).symm
      have hmean : ∫ u, (Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval u
          ∂gaussianReal 0 1 = MvPolynomial.eval (Fin.tail x) q := by
        simp_rw [hps]
        exact (eval_condExpZeroPoly p (Fin.tail x)).symm
      rw [show ∫ t, (MvPolynomial.eval (Fin.cons t (Fin.tail x)) p - μ) ^ 2 ∂gaussianReal 0 1 =
          ∫ t, ((Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval t - μ) ^ 2
            ∂gaussianReal 0 1 by simp_rw [hps],
        integral_sq_sub_eq_var_add_sq_gaussianReal _ μ]
      congr 1
      rw [hmean]
    have hq_var_int : Integrable (fun x => (MvPolynomial.eval (Fin.tail x) q - μ) ^ 2) γ :=
      ((hq_lp.comp_measurePreserving (measurePreserving_tail_pi_gaussianReal n)).sub
        (memLp_const μ)).integrable_sq
    have hslice_int1 : Integrable (fun x => ∫ t,
        ((Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval t -
          ∫ u, (Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval u ∂gaussianReal 0 1) ^ 2
        ∂gaussianReal 0 1) γ :=
      ((integrable_integral_update_zero_pi_gaussianReal hvar_int).sub hq_var_int).congr
        (ae_of_all _ fun x => by simp only [Pi.sub_apply]; linarith [hslice x])
    have hp0_sq_int : Integrable (fun x => (MvPolynomial.eval x (MvPolynomial.pderiv 0 p)) ^ 2) γ :=
      (memLp_eval_pi_gaussianReal _).integrable_sq
    have hterm1_le : ∫ x, (∫ t,
        ((Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval t -
          ∫ u, (Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval u ∂gaussianReal 0 1) ^ 2
        ∂gaussianReal 0 1) ∂γ ≤
        ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv 0 p)) ^ 2 ∂γ := by
      refine (integral_mono hslice_int1 (integrable_integral_update_zero_pi_gaussianReal hp0_sq_int)
        fun x => (poincare_gaussian_univ _).trans_eq (integral_congr_ae (ae_of_all _ fun t => by
          dsimp only
          rw [Polynomial.derivative_map, ← finSuccEquiv_pderiv_zero,
            ← MvPolynomial.eval_eq_eval_mv_eval' (Fin.tail x) t
              (MvPolynomial.pderiv 0 p)]))).trans_eq
        (integral_update_zero_pi_gaussianReal hp0_sq_int)
    have hterm2_le : ∫ x, (MvPolynomial.eval (Fin.tail x) q - μ) ^ 2 ∂γ ≤
        ∑ i : Fin n, ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i.succ p)) ^ 2 ∂γ := by
      have htail_eq : ∫ x, (MvPolynomial.eval (Fin.tail x) q - μ) ^ 2 ∂γ =
          ∫ y, (MvPolynomial.eval y q - ∫ z, MvPolynomial.eval z q ∂γn) ^ 2 ∂γn := by
        rw [← hμ_eq]
        exact integral_tail_pi_gaussianReal
          ((hq_lp.sub (memLp_const μ)).integrable_sq.aestronglyMeasurable)
      exact htail_eq.trans_le ((poincare_gaussian_mv q).trans
        (Finset.sum_le_sum fun i _ => integral_sq_pderiv_condExpZeroPoly_le p i))
    calc ∫ x, (MvPolynomial.eval x p - μ) ^ 2 ∂γ
        = ∫ x, (∫ t, (MvPolynomial.eval (Fin.cons t (Fin.tail x)) p - μ) ^ 2
            ∂gaussianReal 0 1) ∂γ := (integral_update_zero_pi_gaussianReal hvar_int).symm
      _ = (∫ x, (∫ t,
            ((Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval t -
              ∫ u, (Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval u
                ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1) ∂γ) +
            ∫ x, (MvPolynomial.eval (Fin.tail x) q - μ) ^ 2 ∂γ := by
          simp_rw [hslice]
          exact integral_add hslice_int1 hq_var_int
      _ ≤ ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv 0 p)) ^ 2 ∂γ +
            ∑ i : Fin n, ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i.succ p)) ^ 2 ∂γ :=
          add_le_add hterm1_le hterm2_le
      _ = ∑ i : Fin (n + 1), ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2 ∂γ :=
          (Fin.sum_univ_succ fun i : Fin (n + 1) =>
            ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2 ∂γ).symm

/-! ### L9: Optimization and rational arithmetic -/

/-- Exact optimal parameter `γ > 0` balancing `a * γ^(1 / (d - 1)) + b / γ` for `d ≥ 2`. -/
private theorem gammaSplit_opt {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ γ > 0, a * γ ^ ((1 : ℝ) / (d - 1 : ℕ)) + b / γ =
      d * (a / (d - 1 : ℕ)) ^ (((d - 1 : ℕ) : ℝ) / d) * b ^ ((1 : ℝ) / d) := by
  set m : ℕ := d - 1
  have hm_pos : (0 : ℝ) < m := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_eq : (d : ℝ) = (m : ℝ) + 1 := by
    have : d = m + 1 := by omega
    exact_mod_cast this
  set r : ℝ := (m : ℝ) * b / a
  have hr_pos : 0 < r := by positivity
  set γ : ℝ := r ^ ((m : ℝ) / d)
  have hγ_pos : 0 < γ := rpow_pos_of_pos hr_pos _
  refine ⟨γ, hγ_pos, ?_⟩
  have hexp_sum : ((m : ℝ) / d) + ((1 : ℝ) / d) = 1 := by
    rw [← add_div, ← hd_eq, div_self hd_pos.ne']
  have hγ_pow1 : γ ^ ((1 : ℝ) / m) = r ^ ((1 : ℝ) / d) := by
    rw [← rpow_mul hr_pos.le]
    congr 1
    field_simp [hm_pos.ne', hd_pos.ne']
  have hγ_inv : b / γ = (a / m) ^ ((m : ℝ) / d) * b ^ ((1 : ℝ) / d) := by
    have hrinv : r ^ (-((m : ℝ) / d)) = (a / (m * b)) ^ ((m : ℝ) / d) := by
      rw [rpow_neg hr_pos.le, ← inv_rpow hr_pos.le, inv_div]
    rw [div_eq_mul_inv, show γ⁻¹ = r ^ (-((m : ℝ) / d)) by rw [rpow_neg hr_pos.le], hrinv]
    rw [show a / ((m : ℝ) * b) = (a / m) / b by ring,
      div_rpow (by positivity) hb.le]
    calc b * ((a / m) ^ ((m : ℝ) / d) / b ^ ((m : ℝ) / d))
        = (a / m) ^ ((m : ℝ) / d) * (b ^ (1 : ℝ) / b ^ ((m : ℝ) / d)) := by
          rw [rpow_one]; ring
      _ = (a / m) ^ ((m : ℝ) / d) * b ^ ((1 : ℝ) - (m : ℝ) / d) := by
          rw [← rpow_sub hb]
      _ = (a / m) ^ ((m : ℝ) / d) * b ^ ((1 : ℝ) / d) := by
          congr 2; linarith
  have hterm1 : a * γ ^ ((1 : ℝ) / m) = m * (a / m) ^ ((m : ℝ) / d) * b ^ ((1 : ℝ) / d) := by
    rw [hγ_pow1]
    have hpow_a : a = a ^ ((m : ℝ) / d) * a ^ ((1 : ℝ) / d) := by
      rw [← rpow_add ha, hexp_sum, rpow_one]
    have hpow_m : (m : ℝ) = (m : ℝ) ^ ((m : ℝ) / d) * (m : ℝ) ^ ((1 : ℝ) / d) := by
      rw [← rpow_add hm_pos, hexp_sum, rpow_one]
    rw [show r = ((m : ℝ) * b) / a from rfl,
      div_rpow (by positivity) ha.le, mul_rpow hm_pos.le hb.le,
      div_rpow ha.le hm_pos.le]
    have ha_ne : a ^ ((1 : ℝ) / d) ≠ 0 := (rpow_pos_of_pos ha _).ne'
    have hm_ne : (m : ℝ) ^ ((1 : ℝ) / d) ≠ 0 := (rpow_pos_of_pos hm_pos _).ne'
    calc a * ((m : ℝ) ^ ((1 : ℝ) / d) * b ^ ((1 : ℝ) / d) / a ^ ((1 : ℝ) / d))
        = (a ^ ((m : ℝ) / d) * a ^ ((1 : ℝ) / d)) *
            ((m : ℝ) ^ ((1 : ℝ) / d) * b ^ ((1 : ℝ) / d) / a ^ ((1 : ℝ) / d)) := by
          rw [← hpow_a]
      _ = a ^ ((m : ℝ) / d) * (m : ℝ) ^ ((1 : ℝ) / d) * b ^ ((1 : ℝ) / d) := by
          field_simp [ha_ne]
      _ = (m : ℝ) ^ ((m : ℝ) / d) * (m : ℝ) ^ ((1 : ℝ) / d) *
            (a ^ ((m : ℝ) / d) / (m : ℝ) ^ ((m : ℝ) / d)) * b ^ ((1 : ℝ) / d) := by
          have hm_pow_ne : (m : ℝ) ^ ((m : ℝ) / d) ≠ 0 := (rpow_pos_of_pos hm_pos _).ne'
          field_simp [hm_pow_ne]
      _ = (m : ℝ) * (a ^ ((m : ℝ) / d) / (m : ℝ) ^ ((m : ℝ) / d)) * b ^ ((1 : ℝ) / d) := by
          rw [← hpow_m]
  rw [hterm1, hγ_inv, hd_eq]
  ring

/-- Inductive step constant check for `d ≥ 2`:
`d * ((13 * (d - 1) ^ 2) / (d - 1)) ^ ((d - 1) / d) * (13 * d) ^ (1 / d) ≤ 13 * d ^ 2`. -/
private theorem step_const_sq_le {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) * (((13 * ((d - 1 : ℕ) : ℝ) ^ 2 : ℝ) / (d - 1 : ℕ)) ^ (((d - 1 : ℕ) : ℝ) / d)) *
      (13 * (d : ℝ)) ^ ((1 : ℝ) / d) ≤ 13 * (d : ℝ) ^ 2 := by
  set m : ℕ := d - 1
  have hm_pos : (0 : ℝ) < m := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < d := by positivity
  have hm_le_d : (m : ℝ) ≤ d := by
    have : m ≤ d := Nat.sub_le d 1
    exact_mod_cast this
  have hdiv : (13 * (m : ℝ) ^ 2) / m = 13 * m := by
    field_simp [hm_pos.ne']
  rw [hdiv]
  have hrpow_le : (13 * (m : ℝ)) ^ ((m : ℝ) / d) ≤ (13 * (d : ℝ)) ^ ((m : ℝ) / d) :=
    rpow_le_rpow (by positivity) (by gcongr) (by positivity)
  have hd_eq : ((m : ℝ) / d) + ((1 : ℝ) / d) = 1 := by
    rw [← add_div]
    have : (m : ℝ) + 1 = d := by
      have hdm : m + 1 = d := by omega
      exact_mod_cast hdm
    rw [this, div_self hd_pos.ne']
  calc (d : ℝ) * (13 * (m : ℝ)) ^ ((m : ℝ) / d) * (13 * (d : ℝ)) ^ ((1 : ℝ) / d)
      ≤ (d : ℝ) * (13 * (d : ℝ)) ^ ((m : ℝ) / d) * (13 * (d : ℝ)) ^ ((1 : ℝ) / d) := by
        gcongr
    _ = (d : ℝ) * ((13 * (d : ℝ)) ^ ((m : ℝ) / d) * (13 * (d : ℝ)) ^ ((1 : ℝ) / d)) := by
        ring
    _ = (d : ℝ) * (13 * (d : ℝ)) ^ ((m : ℝ) / d + (1 : ℝ) / d) := by
        rw [← rpow_add (by positivity)]
    _ = (d : ℝ) * (13 * (d : ℝ)) := by rw [hd_eq, rpow_one]
    _ = 13 * (d : ℝ) ^ 2 := by ring

/-- Target B constant check for `k ≥ 1`. -/
private theorem targetB_const_le {k : ℕ} (hk : 1 ≤ k) :
    2 * (13 * (k : ℝ) ^ 2) ^ (4 * (k : ℝ) / (4 * k + 1)) *
      ((1250 / (3 * 16 : ℝ)) * (k : ℝ) * 9 ^ k) ^ (1 / (4 * (k : ℝ) + 1)) ≤
        91 * (k : ℝ) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by positivity
  have hden : (0 : ℝ) < 4 * (k : ℝ) + 1 := by positivity
  set p : ℝ := 4 * (k : ℝ) / (4 * k + 1)
  set q : ℝ := 1 / (4 * (k : ℝ) + 1)
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one hden]
    linarith
  have h13 : (13 : ℝ) ^ p ≤ 13 := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 13) hp1
  have hk_pow : ((k : ℝ) ^ 2) ^ p * (k : ℝ) ^ q ≤ (k : ℝ) ^ 2 := by
    rw [show (k : ℝ) ^ 2 = (k : ℝ) ^ (2 : ℝ) by norm_cast, ← rpow_mul hk0.le, ← rpow_add hk0]
    refine rpow_le_rpow_of_exponent_le hk1 ?_
    rw [show 2 * p + q = (8 * (k : ℝ) + 1) / (4 * k + 1) by simp only [p, q]; ring,
      div_le_iff₀ hden]
    linarith
  have hc_le : (1250 / (3 * 16 : ℝ)) ^ q ≤ 2 := by
    have h625 : (1250 / (3 * 16 : ℝ)) ≤ (2 : ℝ) ^ (5 : ℝ) := by norm_num
    have hq5 : (5 : ℝ) * q ≤ 1 := by
      rw [show (5 : ℝ) * q = 5 / (4 * (k : ℝ) + 1) by simp only [q]; ring, div_le_one hden]
      linarith
    calc (1250 / (3 * 16 : ℝ)) ^ q ≤ ((2 : ℝ) ^ (5 : ℝ)) ^ q :=
          rpow_le_rpow (by norm_num) h625 hq0
      _ = (2 : ℝ) ^ (5 * q) := by rw [← rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hq5
      _ = 2 := rpow_one 2
  have h9_le : ((9 : ℝ) ^ k) ^ q ≤ 7 / 4 := by
    have hkq : (k : ℝ) * q ≤ 1 / 4 := by
      rw [show (k : ℝ) * q = (k : ℝ) / (4 * k + 1) by simp only [q]; ring,
        div_le_div_iff₀ hden (by norm_num)]
      linarith
    have h9_4 : (9 : ℝ) ^ (1 / 4 : ℝ) = √3 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num),
        show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, sqrt_eq_rpow]
    have hsqrt3 : √3 ≤ 7 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc ((9 : ℝ) ^ k) ^ q = ((9 : ℝ) ^ (k : ℝ)) ^ q := by rw [rpow_natCast]
      _ = (9 : ℝ) ^ ((k : ℝ) * q) := by rw [← rpow_mul (by norm_num)]
      _ ≤ (9 : ℝ) ^ (1 / 4 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hkq
      _ = √3 := h9_4
      _ ≤ 7 / 4 := hsqrt3
  rw [mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity)]
  calc 2 * ((13 : ℝ) ^ p * ((k : ℝ) ^ 2) ^ p) *
        (((1250 / (3 * 16 : ℝ)) ^ q * (k : ℝ) ^ q) * ((9 : ℝ) ^ k) ^ q)
      = 2 * (13 : ℝ) ^ p * (((k : ℝ) ^ 2) ^ p * (k : ℝ) ^ q) *
          (1250 / (3 * 16 : ℝ)) ^ q * ((9 : ℝ) ^ k) ^ q := by ring
    _ ≤ 2 * 13 * (k : ℝ) ^ 2 * 2 * (7 / 4) := by gcongr
    _ = 91 * (k : ℝ) ^ 2 := by ring

end DecouplingPoincareConstants

section SurfaceAreaAndFilter

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal NNReal

private noncomputable abbrev gaussMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k => gaussianReal 0 1

private noncomputable def frobDPSq {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin m, ∑ i : Fin n, (MvPolynomial.eval x (MvPolynomial.pderiv i (P j))) ^ 2

private noncomputable def adjMulDP {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (z : Fin m → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin m, MvPolynomial.eval x (MvPolynomial.pderiv i (P j)) * z j

private noncomputable def wVec {n m : ℕ} (Q : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i =>
    ∑ j : Fin m, MvPolynomial.eval x (Q j) * MvPolynomial.eval x (MvPolynomial.pderiv i (Q j))

private noncomputable def sobolevFilter {n m : ℕ} (Q : Fin m → MvPolynomial (Fin n) ℝ)
    (x y : Fin n → ℝ) : ℝ :=
  (2 * π)⁻¹ * (∫ s in (0 : ℝ)..(2 * π), ∑ j : Fin m, MvPolynomial.eval (rotU s x y) (Q j) ^ 2) +
    ∫ s in (0 : ℝ)..(2 * π), |wVec Q (rotU s x y) ⬝ᵥ rotV s x y|

@[fun_prop]
private theorem continuous_rotU_comp {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → ℝ} {x y : X → Fin n → ℝ} (hθ : Continuous θ) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun p => rotU (θ p) (x p) (y p)) := by
  refine continuous_pi fun i => ?_
  dsimp only [rotU]
  fun_prop

@[fun_prop]
private theorem continuous_rotV_comp {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → ℝ} {x y : X → Fin n → ℝ} (hθ : Continuous θ) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun p => rotV (θ p) (x p) (y p)) := by
  refine continuous_pi fun i => ?_
  dsimp only [rotV]
  fun_prop

private theorem continuous_mvEval {ι : Type*} (q : MvPolynomial ι ℝ) :
    Continuous (fun x : ι → ℝ => MvPolynomial.eval x q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply k)

@[fun_prop]
private theorem continuous_mvEval_comp {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : X → Fin n → ℝ} (hf : Continuous f) (q : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x => MvPolynomial.eval (f x) q) :=
  (continuous_mvEval q).comp hf

@[fun_prop]
private theorem continuous_wVec_comp {X : Type*} [TopologicalSpace X] {n m : ℕ}
    {f : X → Fin n → ℝ} (hf : Continuous f) (Q : Fin m → MvPolynomial (Fin n) ℝ) (i : Fin n) :
    Continuous (fun x => wVec Q (f x) i) := by
  dsimp only [wVec]
  exact continuous_finsetSum Finset.univ fun j _ =>
    (continuous_mvEval_comp hf (Q j)).mul (continuous_mvEval_comp hf (MvPolynomial.pderiv i (Q j)))

@[fun_prop]
private theorem continuous_frobDPSq_comp {X : Type*} [TopologicalSpace X] {n m : ℕ}
    {f : X → Fin n → ℝ} (hf : Continuous f) (P : Fin m → MvPolynomial (Fin n) ℝ) :
    Continuous (fun x => frobDPSq P (f x)) := by
  dsimp only [frobDPSq]
  exact continuous_finsetSum Finset.univ fun j _ =>
    continuous_finsetSum Finset.univ fun i _ =>
      (continuous_mvEval_comp hf (MvPolynomial.pderiv i (P j))).pow 2

private theorem lintegral_abs_dotProduct_eq {n : ℕ} (a : Fin n → ℝ) :
    ∫⁻ y : Fin n → ℝ, ENNReal.ofReal |a ⬝ᵥ y| ∂gaussMeasure n =
      ENNReal.ofReal (√(2 / π) * √(∑ i : Fin n, a i ^ 2)) := by
  have hint : Integrable (fun y : Fin n → ℝ => |a ⬝ᵥ y|) (gaussMeasure n) :=
    (integrable_dotProduct_pi_gaussianReal (fun _ => 0) (fun _ => 1) a).norm
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => abs_nonneg _)]
  congr 1
  have hmap := pi_gaussianReal_map_dotProduct_eq_map_const_mul a
  have h1 : ∫ y : Fin n → ℝ, |a ⬝ᵥ y| ∂gaussMeasure n =
      ∫ t : ℝ, |√(a ⬝ᵥ a) * t| ∂gaussianReal 0 1 := by
    have hL : ∫ y : Fin n → ℝ, |a ⬝ᵥ y| ∂gaussMeasure n =
        ∫ s : ℝ, |s| ∂(gaussMeasure n).map (a ⬝ᵥ ·) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    rw [hL, hmap, integral_map (by fun_prop) (by fun_prop)]
  rw [h1]
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), integral_const_mul,
    ProbabilityTheory.integral_abs_gaussianReal]
  rw [mul_comm]
  congr 1
  congr 1
  simp [dotProduct, sq]

private noncomputable def surfaceIntegrand {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℝ)
    (ε : ℝ) (xy : (Fin n → ℝ) × (Fin n → ℝ)) (z : Fin m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (if √(∑ j : Fin m, MvPolynomial.eval xy.1 (P j) ^ 2) ≤ ε ∧
        |∑ j : Fin m, z j * MvPolynomial.eval xy.1 (P j)| ≤ ε
     then |∑ j : Fin m, z j * ∑ i : Fin n,
        MvPolynomial.eval xy.1 (MvPolynomial.pderiv i (P j)) * xy.2 i|
     else 0)

private theorem measurable_surfaceIntegrand {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℝ)
    (ε : ℝ) : Measurable (Function.uncurry (surfaceIntegrand P ε)) := by
  have hx : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ) => p.1.1) :=
    continuous_fst.comp continuous_fst
  have hy : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ) => p.1.2) :=
    continuous_snd.comp continuous_fst
  have hnorm : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ) =>
      √(∑ j : Fin m, MvPolynomial.eval p.1.1 (P j) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun j _ =>
      (continuous_mvEval_comp hx (P j)).pow 2)
  have hdot : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ) =>
      |∑ j : Fin m, p.2 j * MvPolynomial.eval p.1.1 (P j)|) :=
    continuous_abs.comp (continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).comp continuous_snd).mul (continuous_mvEval_comp hx (P j)))
  have hval : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ) =>
      |∑ j : Fin m, p.2 j * ∑ i : Fin n,
        MvPolynomial.eval p.1.1 (MvPolynomial.pderiv i (P j)) * p.1.2 i|) :=
    continuous_abs.comp (continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).comp continuous_snd).mul
        (continuous_finsetSum Finset.univ fun i _ =>
          (continuous_mvEval_comp hx (MvPolynomial.pderiv i (P j))).mul
            ((continuous_apply i).comp hy)))
  have hS : MeasurableSet {p : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ) |
      √(∑ j : Fin m, MvPolynomial.eval p.1.1 (P j) ^ 2) ≤ ε ∧
        |∑ j : Fin m, p.2 j * MvPolynomial.eval p.1.1 (P j)| ≤ ε} :=
    (isClosed_le hnorm continuous_const).measurableSet.inter
      (isClosed_le hdot continuous_const).measurableSet
  exact ENNReal.measurable_ofReal.comp (Measurable.ite hS hval.measurable measurable_const)

private theorem filtered_surface_area_inner_x {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℝ)
    {ε : ℝ} (x : Fin n → ℝ) :
    (if √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤ ε
        then ENNReal.ofReal √(frobDPSq P x) else 0) ≤
      ENNReal.ofReal (2 * π) *
        ∫⁻ z, ∫⁻ y, surfaceIntegrand P ε (x, y) z ∂gaussMeasure n ∂gaussMeasure m := by
  by_cases hx : √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤ ε
  · rw [ite_eq_left hx]
    let v : Fin m → ℝ := fun j => MvPolynomial.eval x (P j)
    let A : Fin n → Fin m → ℝ := fun i j => MvPolynomial.eval x (MvPolynomial.pderiv i (P j))
    have hzslice : Measurable (fun z : Fin m → ℝ => ENNReal.ofReal
        (if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0)) := by
      refine ENNReal.measurable_ofReal.comp (Measurable.ite
        (isClosed_le (continuous_abs.comp (continuous_finsetSum Finset.univ fun j _ =>
          continuous_const.mul (continuous_apply j))) continuous_const).measurableSet
        (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ =>
          (continuous_finsetSum Finset.univ fun j _ =>
            continuous_const.mul (continuous_apply j)).pow 2)).measurable measurable_const)
    have hdot_y (z : Fin m → ℝ) :
        ∫⁻ y, surfaceIntegrand P ε (x, y) z ∂gaussMeasure n = ENNReal.ofReal (√(2 / π)) *
          ENNReal.ofReal (if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0) := by
      have hvz : |∑ j : Fin m, z j * MvPolynomial.eval x (P j)| = |v ⬝ᵥ z| := by
        congr 1; simp [v, dotProduct, mul_comm]
      have hGy (y : Fin n → ℝ) : surfaceIntegrand P ε (x, y) z =
          if |v ⬝ᵥ z| ≤ ε then ENNReal.ofReal |adjMulDP P x z ⬝ᵥ y| else 0 := by
        dsimp only [surfaceIntegrand]
        rw [hvz]
        by_cases hz : |v ⬝ᵥ z| ≤ ε
        · simp only [hx, hz, and_self, ↓reduceIte]
          congr 2
          simp only [adjMulDP, dotProduct, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        · simp [hx, hz]
      simp_rw [hGy]
      by_cases hz : |v ⬝ᵥ z| ≤ ε
      · simp only [hz, ↓reduceIte]
        rw [lintegral_abs_dotProduct_eq (adjMulDP P x z), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
      · simp [hz]
    simp_rw [hdot_y]
    obtain ⟨hL3_int, hL3_le⟩ := gaussianDecoupling_lb v A hx
      q1Const_pos p1Const_pos integral_Icc_abs_gaussianReal
      p1Const_le_integral_Icc_gaussianReal inv_q1_sq_add_three_div_p1_sq_le
      (fun b => ⟨by simpa using integrable_sqrt_sum_dotProduct_sq_pow b (r := 1) (by omega),
        khintchine_norm_l1_ge b⟩)
    have hL3_lin :
        ENNReal.ofReal ((√(2 / π) / 4) * √(∑ i : Fin n, ∑ j : Fin m, A i j ^ 2)) ≤
          ∫⁻ z, ENNReal.ofReal (if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0)
            ∂gaussMeasure m := by
      rw [← ofReal_integral_eq_lintegral_ofReal hL3_int
        (ae_of_all _ fun z => by dsimp only; split_ifs <;> positivity)]
      exact ENNReal.ofReal_le_ofReal hL3_le
    have hconst : (2 * π) * (√(2 / π) * (√(2 / π) / 4)) = 1 := by
      have hmul : √(2 / π) * √(2 / π) = 2 / π := Real.mul_self_sqrt (by positivity)
      calc (2 * π) * (√(2 / π) * (√(2 / π) / 4)) = (2 * π) * ((√(2 / π) * √(2 / π)) / 4) := by ring
        _ = (2 * π) * ((2 / π) / 4) := by rw [hmul]
        _ = 1 := by field_simp; norm_num
    have hfrob : √(frobDPSq P x) = √(∑ i : Fin n, ∑ j : Fin m, A i j ^ 2) := by
      congr 1; exact Finset.sum_comm
    calc ENNReal.ofReal √(frobDPSq P x)
        = ENNReal.ofReal (2 * π) * (ENNReal.ofReal √(2 / π) *
            ENNReal.ofReal ((√(2 / π) / 4) * √(∑ i : Fin n, ∑ j : Fin m, A i j ^ 2))) := by
          rw [← hfrob, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc √(frobDPSq P x) = ((2 * π) * (√(2 / π) * (√(2 / π) / 4))) * √(frobDPSq P x) := by
                rw [hconst, one_mul]
            _ = (2 * π) * (√(2 / π) * ((√(2 / π) / 4) * √(frobDPSq P x))) := by ring
      _ ≤ ENNReal.ofReal (2 * π) * (ENNReal.ofReal √(2 / π) * ∫⁻ z, ENNReal.ofReal
            (if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0) ∂gaussMeasure m) := by
          gcongr
      _ = ENNReal.ofReal (2 * π) * ∫⁻ z, ENNReal.ofReal √(2 / π) * ENNReal.ofReal
            (if |v ⬝ᵥ z| ≤ ε then √(∑ i : Fin n, (A i ⬝ᵥ z) ^ 2) else 0) ∂gaussMeasure m := by
          rw [lintegral_const_mul _ hzslice]
  · rw [ite_eq_right hx]
    exact zero_le

private theorem lintegral_triple_swap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ] {F : α → β → γ → ℝ≥0∞}
    (hF : Measurable (fun p : (α × β) × γ => F p.1.1 p.1.2 p.2)) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, F a b c ∂ρ ∂ν ∂μ = ∫⁻ c, ∫⁻ b, ∫⁻ a, F a b c ∂μ ∂ν ∂ρ := by
  have h1 (a : α) : ∫⁻ b, ∫⁻ c, F a b c ∂ρ ∂ν = ∫⁻ c, ∫⁻ b, F a b c ∂ν ∂ρ := by
    have hm : Measurable (Function.uncurry fun b c => F a b c) := by
      have heq : (Function.uncurry fun b c => F a b c) =
          (fun p : (α × β) × γ => F p.1.1 p.1.2 p.2) ∘ fun p : β × γ => ((a, p.1), p.2) := rfl
      rw [heq]
      exact hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact lintegral_lintegral_swap hm.aemeasurable
  simp_rw [h1]
  have h2m : Measurable (Function.uncurry fun a c => ∫⁻ b, F a b c ∂ν) := by
    have hm : Measurable (fun p : (α × γ) × β => F p.1.1 p.2 p.1.2) := by
      have heq : (fun p : (α × γ) × β => F p.1.1 p.2 p.1.2) =
          (fun p : (α × β) × γ => F p.1.1 p.1.2 p.2) ∘
            fun p : (α × γ) × β => ((p.1.1, p.2), p.1.2) := rfl
      rw [heq]
      exact hF.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    exact hm.lintegral_prod_right'
  rw [lintegral_lintegral_swap h2m.aemeasurable]
  refine lintegral_congr fun c => ?_
  have hm : Measurable (Function.uncurry fun a b => F a b c) := by
    have heq : (Function.uncurry fun a b => F a b c) =
        (fun p : (α × β) × γ => F p.1.1 p.1.2 p.2) ∘ fun p : α × β => (p, c) := rfl
    rw [heq]
    exact hF.comp (measurable_id.prodMk measurable_const)
  exact lintegral_lintegral_swap hm.aemeasurable

private theorem filtered_surface_area_lintegral {n m d : ℕ} (hd : 1 ≤ d)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ j, (P j).totalDegree ≤ d)
    {ε : ℝ} (hε : 0 ≤ ε)
    (φ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞) (hφm : Measurable φ)
    (hφ : ∀ x y : Fin n → ℝ, ∀ θ ∈ Set.Icc 0 (2 * π),
      √(∑ j : Fin m, MvPolynomial.eval (rotU θ x y) (P j) ^ 2) ≤ ε → 1 ≤ φ (x, y)) :
    ∫⁻ x, (if √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤ ε
        then ENNReal.ofReal √(frobDPSq P x) else 0) ∂gaussMeasure n ≤
      ENNReal.ofReal (4 * (d : ℝ) * ε) *
        ∫⁻ xy, φ xy ∂((gaussMeasure n).prod (gaussMeasure n)) := by
  let μxy := (gaussMeasure n).prod (gaussMeasure n)
  let μz := gaussMeasure m
  let μθ := volume.restrict (Set.Icc (0 : ℝ) (2 * π))
  let G := surfaceIntegrand P ε
  let F : ((Fin n → ℝ) × (Fin n → ℝ)) → (Fin m → ℝ) → ℝ → ℝ≥0∞ := fun xy z θ =>
    G (rotU θ xy.1 xy.2, rotV θ xy.1 xy.2) z
  have hGmeas : Measurable (Function.uncurry G) := measurable_surfaceIntegrand P ε
  have hFmeas : Measurable (fun p : (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ)) × ℝ =>
      F p.1.1 p.1.2 p.2) := by
    have hπx : Continuous (fun p : (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ)) × ℝ => p.1.1.1) :=
      continuous_fst.comp (continuous_fst.comp continuous_fst)
    have hπy : Continuous (fun p : (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ)) × ℝ => p.1.1.2) :=
      continuous_snd.comp (continuous_fst.comp continuous_fst)
    have hR : Continuous (fun p : (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ)) × ℝ =>
        ((rotU p.2 p.1.1.1 p.1.1.2, rotV p.2 p.1.1.1 p.1.1.2), p.1.2)) :=
      ((continuous_rotU_comp continuous_snd hπx hπy).prodMk
        (continuous_rotV_comp continuous_snd hπx hπy)).prodMk (continuous_snd.comp continuous_fst)
    have hEq : (fun p : (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin m → ℝ)) × ℝ => F p.1.1 p.1.2 p.2) =
        (Function.uncurry G) ∘ fun p =>
          ((rotU p.2 p.1.1.1 p.1.1.2, rotV p.2 p.1.1.1 p.1.1.2), p.1.2) := rfl
    rw [hEq]
    exact hGmeas.comp hR.measurable
  have : IsFiniteMeasure μθ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let H (xy : (Fin n → ℝ) × (Fin n → ℝ)) (z : Fin m → ℝ) (θ : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (if |∑ j : Fin m, z j * MvPolynomial.eval (rotU θ xy.1 xy.2) (P j)| ≤ ε then
      |∑ j : Fin m, z j * ∑ i : Fin n,
        MvPolynomial.eval (rotU θ xy.1 xy.2) (MvPolynomial.pderiv i (P j)) * rotV θ xy.1 xy.2 i|
    else 0)
  have hθslice_meas (xy : (Fin n → ℝ) × (Fin n → ℝ)) (z : Fin m → ℝ) : Measurable (H xy z) := by
    obtain ⟨hderiv, h'cont⟩ := hasDerivAt_and_continuous_rotU_lincomb xy.1 xy.2 z P
    have hcont : Continuous
        (fun θ => ∑ j : Fin m, z j * MvPolynomial.eval (rotU θ xy.1 xy.2) (P j)) :=
      continuous_iff_continuousAt.mpr fun θ => (hderiv θ).continuousAt
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite (isClosed_le hcont.abs continuous_const).measurableSet
        h'cont.abs.measurable measurable_const)
  have hupper : ∫⁻ xy, ∫⁻ z, ∫⁻ θ, F xy z θ ∂μθ ∂μz ∂μxy ≤
      ENNReal.ofReal (4 * (d : ℝ) * ε) * ∫⁻ xy, φ xy ∂μxy := by
    calc ∫⁻ xy, ∫⁻ z, ∫⁻ θ, F xy z θ ∂μθ ∂μz ∂μxy
        ≤ ∫⁻ xy, ∫⁻ z, φ xy * ENNReal.ofReal (4 * (d : ℝ) * ε) ∂μz ∂μxy := by
          refine lintegral_mono fun xy => lintegral_mono fun z => ?_
          calc ∫⁻ θ, F xy z θ ∂μθ
              ≤ ∫⁻ θ, φ xy * H xy z θ ∂μθ := by
                refine lintegral_mono_ae
                  (ae_restrict_of_forall_mem measurableSet_Icc fun θ hθ => ?_)
                dsimp only [F, G, H, surfaceIntegrand]
                by_cases hP :
                    √(∑ j : Fin m, MvPolynomial.eval (rotU θ xy.1 xy.2) (P j) ^ 2) ≤ ε
                · by_cases hZ :
                      |∑ j : Fin m, z j * MvPolynomial.eval (rotU θ xy.1 xy.2) (P j)| ≤ ε
                  · simp only [hP, hZ, and_self, ↓reduceIte]
                    exact le_mul_of_one_le_left' (hφ xy.1 xy.2 θ hθ hP)
                  · simp [hP, hZ]
                · simp [hP]
            _ = φ xy * ∫⁻ θ, H xy z θ ∂μθ := lintegral_const_mul _ (hθslice_meas xy z)
            _ ≤ φ xy * ENNReal.ofReal (4 * (d : ℝ) * ε) := by
                gcongr
                exact lintegral_abs_deriv_rotU_le hd xy.1 xy.2 z P hdeg hε
      _ = ENNReal.ofReal (4 * (d : ℝ) * ε) * ∫⁻ xy, φ xy ∂μxy := by
          simp only [lintegral_const, measure_univ, mul_one, mul_comm _ (ENNReal.ofReal _)]
          exact lintegral_const_mul _ hφm
  have hGz_meas (z : Fin m → ℝ) : Measurable (fun xy => G xy z) := by
    have heq : (fun xy => G xy z) = Function.uncurry G ∘ fun xy => (xy, z) := rfl
    rw [heq]
    exact hGmeas.comp (measurable_id.prodMk measurable_const)
  have hlower_θ : ∫⁻ θ, ∫⁻ z, ∫⁻ xy, F xy z θ ∂μxy ∂μz ∂μθ =
      ENNReal.ofReal (2 * π) * ∫⁻ z, ∫⁻ xy, G xy z ∂μxy ∂μz := by
    have hconst_θ (θ : ℝ) : ∫⁻ z, ∫⁻ xy, F xy z θ ∂μxy ∂μz = ∫⁻ z, ∫⁻ xy, G xy z ∂μxy ∂μz :=
      lintegral_congr fun z => (measurePreserving_rotPair θ).lintegral_comp (hGz_meas z)
    simp_rw [hconst_θ]
    rw [lintegral_const, mul_comm]
    simp [μθ, Real.volume_Icc, sub_zero]
  have hxz_meas : Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
      ∫⁻ y, G (p.1, y) p.2 ∂gaussMeasure n) := by
    have hm : Measurable (fun p : ((Fin n → ℝ) × (Fin m → ℝ)) × (Fin n → ℝ) =>
        G (p.1.1, p.2) p.1.2) := by
      have heq : (fun p : ((Fin n → ℝ) × (Fin m → ℝ)) × (Fin n → ℝ) => G (p.1.1, p.2) p.1.2) =
          Function.uncurry G ∘ fun p => ((p.1.1, p.2), p.1.2) := rfl
      rw [heq]
      exact hGmeas.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    exact hm.lintegral_prod_right'
  have hlower_xz :
      ∫⁻ x, (if √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤ ε
          then ENNReal.ofReal √(frobDPSq P x) else 0) ∂gaussMeasure n ≤
        ENNReal.ofReal (2 * π) * ∫⁻ z, ∫⁻ xy, G xy z ∂μxy ∂μz := by
    have hprod_z : ∫⁻ z, ∫⁻ xy, G xy z ∂μxy ∂μz =
        ∫⁻ x, ∫⁻ z, ∫⁻ y, G (x, y) z ∂gaussMeasure n ∂μz ∂gaussMeasure n := by
      rw [lintegral_congr fun z => lintegral_prod (fun xy => G xy z) (hGz_meas z).aemeasurable,
        lintegral_lintegral_swap (f := fun z x => ∫⁻ y, G (x, y) z ∂gaussMeasure n)
          (hxz_meas.comp measurable_swap).aemeasurable]
    rw [hprod_z, ← lintegral_const_mul _ hxz_meas.lintegral_prod_right']
    exact lintegral_mono (filtered_surface_area_inner_x P)
  exact (hlower_xz.trans_eq hlower_θ.symm).trans
    ((lintegral_triple_swap μxy μz μθ hFmeas).symm.trans_le hupper)

-- L7: Periodic Sobolev filter
private theorem continuous_dot_rotV_wVec {n m : ℕ} (Q : Fin m → MvPolynomial (Fin n) ℝ) :
    Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
      wVec Q (rotU p.2 p.1.1 p.1.2) ⬝ᵥ rotV p.2 p.1.1 p.1.2) := by
  have hu : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ => rotU p.2 p.1.1 p.1.2) :=
    continuous_rotU_comp continuous_snd (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst)
  have hv : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ => rotV p.2 p.1.1 p.1.2) :=
    continuous_rotV_comp continuous_snd (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst)
  exact continuous_finsetSum Finset.univ fun i _ =>
    (continuous_wVec_comp hu Q i).mul ((continuous_apply i).comp hv)

private theorem continuous_sum_eval_sq_rotU {n m : ℕ} (Q : Fin m → MvPolynomial (Fin n) ℝ) :
    Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
      ∑ j : Fin m, MvPolynomial.eval (rotU p.2 p.1.1 p.1.2) (Q j) ^ 2) := by
  have hu : Continuous (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ => rotU p.2 p.1.1 p.1.2) :=
    continuous_rotU_comp continuous_snd (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst)
  exact continuous_finsetSum Finset.univ fun j _ => (continuous_mvEval_comp hu (Q j)).pow 2

private theorem continuous_sobolevFilter {n m : ℕ} (Q : Fin m → MvPolynomial (Fin n) ℝ) :
    Continuous (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => sobolevFilter Q xy.1 xy.2) :=
  (continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_sum_eval_sq_rotU Q) 0 (2 * π))).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_dot_rotV_wVec Q).abs 0 (2 * π))

private theorem hasDerivAt_sum_eval_sq_rotU {n m : ℕ} (Q : Fin m → MvPolynomial (Fin n) ℝ)
    (x y : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun t => ∑ j : Fin m, MvPolynomial.eval (rotU t x y) (Q j) ^ 2)
      (2 * (wVec Q (rotU s x y) ⬝ᵥ rotV s x y)) s := by
  have hterm (j : Fin m) :
      HasDerivAt (fun t => MvPolynomial.eval (rotU t x y) (Q j) ^ 2)
        (2 * MvPolynomial.eval (rotU s x y) (Q j) *
          ∑ i : Fin n, MvPolynomial.eval (rotU s x y) (MvPolynomial.pderiv i (Q j)) *
            rotV s x y i) s := by
    have hp := (hasDerivAt_eval_rotU x y (Q j) s).pow 2
    convert hp using 1
    simp only [Nat.cast_ofNat]
    ring
  convert HasDerivAt.fun_sum fun j _ => hterm j using 1
  simp only [wVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private theorem le_sobolevFilter {n m : ℕ} (Q : Fin m → MvPolynomial (Fin n) ℝ) (x y : Fin n → ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * π)) :
    ∑ j : Fin m, MvPolynomial.eval (rotU θ x y) (Q j) ^ 2 ≤ sobolevFilter Q x y := by
  let g : ℝ → ℝ := fun t => ∑ j : Fin m, MvPolynomial.eval (rotU t x y) (Q j) ^ 2
  let g' : ℝ → ℝ := fun t => 2 * (wVec Q (rotU t x y) ⬝ᵥ rotV t x y)
  have hgderiv : ∀ t, HasDerivAt g (g' t) t := hasDerivAt_sum_eval_sq_rotU Q x y
  have hg'cont : Continuous g' := by
    have heq : g' = (fun r : ℝ => 2 * r) ∘
        ((fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
          wVec Q (rotU p.2 p.1.1 p.1.2) ⬝ᵥ rotV p.2 p.1.1 p.1.2) ∘
        fun t : ℝ => ((x, y), t)) := rfl
    rw [heq]
    exact (continuous_const.mul continuous_id).comp
      ((continuous_dot_rotV_wVec Q).comp (continuous_const.prodMk continuous_id))
  have hg'per : Function.Periodic (fun t => |g' t|) (2 * π) := fun t => by
    simp only [g', rotU_add_two_pi, rotV_add_two_pi]
  have hpi : 0 < 2 * π := by positivity
  have hpair (φ : ℝ) (hφ : φ ∈ Set.Icc 0 (2 * π)) :
      2 * (g θ - g φ) ≤ ∫ s in (0 : ℝ)..(2 * π), |g' s| := by
    have hftc (a b : ℝ) : g b - g a = ∫ s in a..b, g' s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgderiv t)
        (hg'cont.intervalIntegrable a b)).symm
    have habs (a b : ℝ) (hab : a ≤ b) : ∫ s in a..b, g' s ≤ ∫ s in a..b, |g' s| :=
      intervalIntegral.integral_mono_on hab (hg'cont.intervalIntegrable a b)
        (hg'cont.abs.intervalIntegrable a b) fun s _ => le_abs_self (g' s)
    have hneg_abs (a b : ℝ) (hab : a ≤ b) : -(∫ s in a..b, g' s) ≤ ∫ s in a..b, |g' s| := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono_on hab (hg'cont.neg.intervalIntegrable a b)
        (hg'cont.abs.intervalIntegrable a b) fun s _ => neg_le_abs (g' s)
    have hloop (u v : ℝ) (h1 : g θ - g φ ≤ ∫ s in u..v, |g' s|)
        (h2 : g θ - g φ ≤ ∫ s in v..(u + 2 * π), |g' s|) :
        2 * (g θ - g φ) ≤ ∫ s in (0 : ℝ)..(2 * π), |g' s| := by
      calc 2 * (g θ - g φ) = (g θ - g φ) + (g θ - g φ) := by ring
        _ ≤ (∫ s in u..v, |g' s|) + ∫ s in v..(u + 2 * π), |g' s| := add_le_add h1 h2
        _ = ∫ s in u..(u + 2 * π), |g' s| := intervalIntegral.integral_add_adjacent_intervals
            (hg'cont.abs.intervalIntegrable u v) (hg'cont.abs.intervalIntegrable v (u + 2 * π))
        _ = ∫ s in (0 : ℝ)..(2 * π), |g' s| := by simpa using hg'per.intervalIntegral_add_eq u 0
    rcases le_total φ θ with hφθ | hθφ
    · refine hloop φ θ ((hftc φ θ).symm ▸ habs φ θ hφθ) ?_
      have hfg : g (φ + 2 * π) = g φ := by simp [g, rotU_add_two_pi]
      calc g θ - g φ = -(g (φ + 2 * π) - g θ) := by linarith [hfg]
        _ = -(∫ s in θ..(φ + 2 * π), g' s) := by rw [hftc θ (φ + 2 * π)]
        _ ≤ ∫ s in θ..(φ + 2 * π), |g' s| := hneg_abs θ (φ + 2 * π) (by linarith [hθ.2, hφ.1])
    · refine hloop θ φ ?_ ?_
      · calc g θ - g φ = -(g φ - g θ) := by ring
          _ = -(∫ s in θ..φ, g' s) := by rw [hftc θ φ]
          _ ≤ ∫ s in θ..φ, |g' s| := hneg_abs θ φ hθφ
      · have hgper : g (θ + 2 * π) = g θ := by simp [g, rotU_add_two_pi]
        calc g θ - g φ = g (θ + 2 * π) - g φ := by rw [hgper]
          _ = ∫ s in φ..(θ + 2 * π), g' s := hftc φ (θ + 2 * π)
          _ ≤ ∫ s in φ..(θ + 2 * π), |g' s| := habs φ (θ + 2 * π) (by linarith [hφ.2, hθ.1])
  have hint_const : ∫ s in (0 : ℝ)..(2 * π), |g' s| =
      2 * ∫ s in (0 : ℝ)..(2 * π), |wVec Q (rotU s x y) ⬝ᵥ rotV s x y| := by
    simp_rw [show ∀ s, |g' s| = 2 * |wVec Q (rotU s x y) ⬝ᵥ rotV s x y| from fun s => by
      simp only [g', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
      intervalIntegral.integral_const_mul]
  let I := ∫ s in (0 : ℝ)..(2 * π), |wVec Q (rotU s x y) ⬝ᵥ rotV s x y|
  have hgcont : Continuous g :=
    continuous_finsetSum Finset.univ fun j _ =>
      (continuous_mvEval_comp (continuous_rotU_comp continuous_id continuous_const continuous_const)
        (Q j)).pow 2
  have hint_mono : ∫ _ in (0 : ℝ)..(2 * π), g θ ≤ ∫ φ in (0 : ℝ)..(2 * π), (g φ + I) :=
    intervalIntegral.integral_mono_on hpi.le (continuous_const.intervalIntegrable 0 (2 * π))
      ((hgcont.add continuous_const).intervalIntegrable 0 (2 * π)) fun φ hφ => by
        have h := hpair φ hφ
        rw [hint_const] at h
        dsimp only [I]
        linarith
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (hgcont.intervalIntegrable 0 (2 * π)) (continuous_const.intervalIntegrable 0 (2 * π)),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul] at hint_mono
  have hdiv := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.2 hpi.le)
  rw [← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hpi.ne',
    one_mul] at hdiv
  exact hdiv

private theorem lintegral_wVec_norm_le {n m : ℕ} (Q : Fin m → MvPolynomial (Fin n) ℝ) :
    ∫⁻ x, ENNReal.ofReal √(∑ i : Fin n, wVec Q x i ^ 2) ∂gaussMeasure n ≤
      ENNReal.ofReal √((∑ j : Fin m, ∫ x, MvPolynomial.eval x (Q j) ^ 2 ∂gaussMeasure n) *
        (∫ x, frobDPSq Q x ∂gaussMeasure n)) := by
  let v := ∑ j : Fin m, ∫ x, MvPolynomial.eval x (Q j) ^ 2 ∂gaussMeasure n
  let M' := ∫ x, frobDPSq Q x ∂gaussMeasure n
  let f1 : (Fin n → ℝ) → ℝ := fun x => √(∑ j : Fin m, MvPolynomial.eval x (Q j) ^ 2)
  let f2 : (Fin n → ℝ) → ℝ := fun x => √(frobDPSq Q x)
  have hp_pt (x : Fin n → ℝ) : √(∑ i : Fin n, wVec Q x i ^ 2) ≤ f1 x * f2 x := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : Fin n, wVec Q x i ^ 2
        ≤ ∑ i : Fin n, (∑ j : Fin m, MvPolynomial.eval x (Q j) ^ 2) *
            (∑ j : Fin m, MvPolynomial.eval x (MvPolynomial.pderiv i (Q j)) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun j => MvPolynomial.eval x (Q j))
            (fun j => MvPolynomial.eval x (MvPolynomial.pderiv i (Q j)))
      _ = (∑ j : Fin m, MvPolynomial.eval x (Q j) ^ 2) * frobDPSq Q x := by
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
  have hf1_eq (x : Fin n → ℝ) : f1 x ^ 2 = ∑ j : Fin m, MvPolynomial.eval x (Q j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hf2_eq (x : Fin n → ℝ) : f2 x ^ 2 = frobDPSq Q x :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hf1_sq : Integrable (fun x => f1 x ^ 2) (gaussMeasure n) := by
    simp_rw [hf1_eq]
    exact integrable_finsetSum Finset.univ fun j _ =>
      (memLp_eval_pi_gaussianReal (Q j)).integrable_sq
  have hf2_sq : Integrable (fun x => f2 x ^ 2) (gaussMeasure n) := by
    simp_rw [hf2_eq]
    exact integrable_finsetSum Finset.univ fun j _ => integrable_finsetSum Finset.univ fun i _ =>
      (memLp_eval_pi_gaussianReal (MvPolynomial.pderiv i (Q j))).integrable_sq
  have hf1_cont : Continuous f1 := Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ
    fun j _ => (continuous_mvEval_comp continuous_id (Q j)).pow 2)
  have hf2_cont : Continuous f2 :=
    Real.continuous_sqrt.comp (continuous_frobDPSq_comp continuous_id Q)
  have hf12 : Integrable (fun x => f1 x * f2 x) (gaussMeasure n) :=
    ((memLp_two_iff_integrable_sq hf1_cont.aestronglyMeasurable).2 hf1_sq).integrable_mul
      ((memLp_two_iff_integrable_sq hf2_cont.aestronglyMeasurable).2 hf2_sq)
  have hcs := MeasureTheory.sq_integral_mul_le hf1_sq hf2_sq hf12
  have hv_eq : ∫ x, f1 x ^ 2 ∂gaussMeasure n = v := by
    simp_rw [hf1_eq]
    exact integral_finsetSum Finset.univ fun j _ =>
      (memLp_eval_pi_gaussianReal (Q j)).integrable_sq
  rw [hv_eq, show ∫ x, f2 x ^ 2 ∂gaussMeasure n = M' by simp_rw [hf2_eq]; rfl] at hcs
  calc ∫⁻ x, ENNReal.ofReal √(∑ i : Fin n, wVec Q x i ^ 2) ∂gaussMeasure n
      ≤ ∫⁻ x, ENNReal.ofReal (f1 x * f2 x) ∂gaussMeasure n :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hp_pt x)
    _ = ENNReal.ofReal (∫ x, f1 x * f2 x ∂gaussMeasure n) :=
        (ofReal_integral_eq_lintegral_ofReal hf12
          (ae_of_all _ fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm
    _ ≤ ENNReal.ofReal √(v * M') := ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hcs)

private theorem lintegral_sobolevFilter_var_le {n m : ℕ} (Q : Fin m → MvPolynomial (Fin n) ℝ) :
    ∫⁻ xy, ENNReal.ofReal (∫ s in (0 : ℝ)..(2 * π),
        |wVec Q (rotU s xy.1 xy.2) ⬝ᵥ rotV s xy.1 xy.2|)
        ∂((gaussMeasure n).prod (gaussMeasure n)) ≤
      ENNReal.ofReal (2 * √(2 * π) *
        √((∑ j : Fin m, ∫ x, MvPolynomial.eval x (Q j) ^ 2 ∂gaussMeasure n) *
          (∫ x, frobDPSq Q x ∂gaussMeasure n))) := by
  let μs := volume.restrict (Set.Icc (0 : ℝ) (2 * π))
  have hSfin_s : IsFiniteMeasure μs :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let fB : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ → ℝ≥0∞ := fun xy s =>
    ENNReal.ofReal |wVec Q (rotU s xy.1 xy.2) ⬝ᵥ rotV s xy.1 xy.2|
  have hfBm : Measurable (Function.uncurry fB) :=
    ENNReal.measurable_ofReal.comp (continuous_dot_rotV_wVec Q).abs.measurable
  have hrew (xy : (Fin n → ℝ) × (Fin n → ℝ)) :
      ENNReal.ofReal (∫ s in (0 : ℝ)..(2 * π), |wVec Q (rotU s xy.1 xy.2) ⬝ᵥ rotV s xy.1 xy.2|) =
        ∫⁻ s, fB xy s ∂μs := by
    have hcont : Continuous (fun s => |wVec Q (rotU s xy.1 xy.2) ⬝ᵥ rotV s xy.1 xy.2|) :=
      ((continuous_dot_rotV_wVec Q).comp (continuous_const.prodMk continuous_id)).abs
    rw [intervalIntegral.integral_of_le (by positivity),
      ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
        (ae_of_all _ fun _ => abs_nonneg _),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  simp_rw [hrew]
  rw [lintegral_lintegral_swap hfBm.aemeasurable]
  let g0 : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ := fun xy => ENNReal.ofReal |wVec Q xy.1 ⬝ᵥ xy.2|
  have hg0m : Measurable g0 :=
    ENNReal.measurable_ofReal.comp (continuous_abs.comp (continuous_finsetSum Finset.univ
      fun i _ => (continuous_wVec_comp continuous_fst Q i).mul
        ((continuous_apply i).comp continuous_snd))).measurable
  have hconst_s (s : ℝ) :
      ∫⁻ xy, fB xy s ∂((gaussMeasure n).prod (gaussMeasure n)) =
        ∫⁻ xy, g0 xy ∂((gaussMeasure n).prod (gaussMeasure n)) :=
    (measurePreserving_rotPair s).lintegral_comp hg0m
  simp_rw [hconst_s]
  rw [lintegral_const]
  simp only [μs, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  rw [mul_comm _ (ENNReal.ofReal (2 * π)), lintegral_prod g0 hg0m.aemeasurable]
  simp_rw [show ∀ x, ∫⁻ y, g0 (x, y) ∂gaussMeasure n =
      ENNReal.ofReal √(2 / π) * ENNReal.ofReal √(∑ i : Fin n, wVec Q x i ^ 2) from fun x => by
    dsimp only [g0]
    rw [lintegral_abs_dotProduct_eq (wVec Q x), ENNReal.ofReal_mul (by positivity)]]
  have hwmeas : Measurable (fun x => ENNReal.ofReal √(∑ i : Fin n, wVec Q x i ^ 2)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ
      fun i _ => (continuous_wVec_comp continuous_id Q i).pow 2)).measurable
  rw [lintegral_const_mul _ hwmeas, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have h2pi : (2 * π) * √(2 / π) = 2 * √(2 * π) := by
    have hmul : π * √(2 / π) = √(2 * π) := by
      calc π * √(2 / π) = √(π ^ 2) * √(2 / π) := by rw [Real.sqrt_sq Real.pi_pos.le]
        _ = √(π ^ 2 * (2 / π)) := (Real.sqrt_mul (sq_nonneg π) (2 / π)).symm
        _ = √(2 * π) := by congr 1; field_simp
    calc (2 * π) * √(2 / π) = 2 * (π * √(2 / π)) := by ring
      _ = 2 * √(2 * π) := by rw [hmul]
  rw [h2pi, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * √(2 * π))]
  gcongr
  exact lintegral_wVec_norm_le Q

private theorem lintegral_sobolevFilter_le {n m : ℕ}
    (Q : Fin m → MvPolynomial (Fin n) ℝ)
    (hvM : ∑ j : Fin m, ∫ x, MvPolynomial.eval x (Q j) ^ 2 ∂gaussMeasure n ≤
      ∫ x, frobDPSq Q x ∂gaussMeasure n) :
    ∫⁻ xy, ENNReal.ofReal (sobolevFilter Q xy.1 xy.2)
        ∂((gaussMeasure n).prod (gaussMeasure n)) ≤
      ENNReal.ofReal ((25 / 4 : ℝ) *
        √((∑ j : Fin m, ∫ x, MvPolynomial.eval x (Q j) ^ 2 ∂gaussMeasure n) *
          (∫ x, frobDPSq Q x ∂gaussMeasure n))) := by
  let μxy := (gaussMeasure n).prod (gaussMeasure n)
  let μs := volume.restrict (Set.Icc (0 : ℝ) (2 * π))
  have hSfin_s : IsFiniteMeasure μs :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let v := ∑ j : Fin m, ∫ x, MvPolynomial.eval x (Q j) ^ 2 ∂gaussMeasure n
  let M' := ∫ x, frobDPSq Q x ∂gaussMeasure n
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  let A : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun xy =>
    (2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), ∑ j : Fin m, MvPolynomial.eval (rotU s xy.1 xy.2) (Q j) ^ 2
  let B : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun xy =>
    ∫ s in (0 : ℝ)..(2 * π), |wVec Q (rotU s xy.1 xy.2) ⬝ᵥ rotV s xy.1 xy.2|
  have hsplit : ∫⁻ xy, ENNReal.ofReal (sobolevFilter Q xy.1 xy.2) ∂μxy =
      ∫⁻ xy, ENNReal.ofReal (A xy) ∂μxy + ∫⁻ xy, ENNReal.ofReal (B xy) ∂μxy := by
    have hA0 (xy) : 0 ≤ A xy := mul_nonneg (inv_nonneg.2 (by positivity))
      (intervalIntegral.integral_nonneg (by positivity) fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hB0 (xy) : 0 ≤ B xy :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => abs_nonneg _
    have hAm : Measurable (fun xy => ENNReal.ofReal (A xy)) :=
      ENNReal.measurable_ofReal.comp (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (continuous_sum_eval_sq_rotU Q) 0 (2 * π))).measurable
    have hpt (xy) : ENNReal.ofReal (sobolevFilter Q xy.1 xy.2) =
        ENNReal.ofReal (A xy) + ENNReal.ofReal (B xy) := ENNReal.ofReal_add (hA0 xy) (hB0 xy)
    simp_rw [hpt]
    exact lintegral_add_left hAm _
  have hA_eq : ∫⁻ xy, ENNReal.ofReal (A xy) ∂μxy = ENNReal.ofReal v := by
    let fA : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ → ℝ≥0∞ := fun xy s =>
      ENNReal.ofReal (∑ j : Fin m, MvPolynomial.eval (rotU s xy.1 xy.2) (Q j) ^ 2)
    have hfAm : Measurable (Function.uncurry fA) :=
      ENNReal.measurable_ofReal.comp (continuous_sum_eval_sq_rotU Q).measurable
    have hrew (xy) : ENNReal.ofReal (A xy) = ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ s, fA xy s ∂μs := by
      dsimp only [A]
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hcont : Continuous (fun s =>
          ∑ j : Fin m, MvPolynomial.eval (rotU s xy.1 xy.2) (Q j) ^ 2) := by
        have heq : (fun s => ∑ j : Fin m, MvPolynomial.eval (rotU s xy.1 xy.2) (Q j) ^ 2) =
            (fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × ℝ =>
              ∑ j : Fin m, MvPolynomial.eval (rotU p.2 p.1.1 p.1.2) (Q j) ^ 2) ∘
            fun s : ℝ => (xy, s) := rfl
        rw [heq]
        exact (continuous_sum_eval_sq_rotU Q).comp (continuous_const.prodMk continuous_id)
      rw [intervalIntegral.integral_of_le (by positivity),
        ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
          (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
    simp_rw [hrew]
    have hmeasA : Measurable (fun xy => ∫⁻ s, fA xy s ∂μs) := hfAm.lintegral_prod_right'
    rw [lintegral_const_mul _ hmeasA, lintegral_lintegral_swap hfAm.aemeasurable]
    have hconst_s (s : ℝ) : ∫⁻ xy, fA xy s ∂μxy = ENNReal.ofReal v := by
      have hm1 : Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
          ENNReal.ofReal (∑ j : Fin m, MvPolynomial.eval xy.1 (Q j) ^ 2)) :=
        ENNReal.measurable_ofReal.comp (continuous_finsetSum Finset.univ fun j _ =>
          (continuous_mvEval_comp continuous_fst (Q j)).pow 2).measurable
      rw [(measurePreserving_rotPair s).lintegral_comp hm1, lintegral_prod _ hm1.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]
      have hintQ : Integrable (fun x => ∑ j : Fin m, MvPolynomial.eval x (Q j) ^ 2)
          (gaussMeasure n) :=
        integrable_finsetSum Finset.univ fun j _ => (memLp_eval_pi_gaussianReal (Q j)).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hintQ
        (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        integral_finsetSum Finset.univ fun j _ => (memLp_eval_pi_gaussianReal (Q j)).integrable_sq]
    simp_rw [hconst_s]
    rw [lintegral_const, ← mul_assoc, mul_comm (ENNReal.ofReal _⁻¹),
      ← ENNReal.ofReal_mul (by positivity)]
    simp only [μs, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  rw [hsplit, hA_eq]
  refine (add_le_add le_rfl (lintegral_sobolevFilter_var_le Q)).trans ?_
  rw [← ENNReal.ofReal_add hv0 (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hv_le : v ≤ √(v * M') :=
    (Real.sqrt_mul_self hv0).symm.trans_le (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvM hv0))
  have hpi21 : 2 * √(2 * π) ≤ 21 / 4 := by
    rw [show (21 / 4 : ℝ) = √((21 / 4 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      show 2 * √(2 * π) = √(8 * π) by
        symm
        rw [show (8 * π : ℝ) = 2 ^ 2 * (2 * π) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_d2])
  nlinarith [Real.sqrt_nonneg (v * M')]

end SurfaceAreaAndFilter

section CarberyWrightMain

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal NNReal

private theorem totalDegree_C_mul_le {σ : Type*} (c : ℝ) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])

private theorem sqrt_sum_add_le {m : ℕ} (a b : Fin m → ℝ) :
    √(∑ j : Fin m, (a j + b j) ^ 2) ≤ √(∑ j : Fin m, a j ^ 2) + √(∑ j : Fin m, b j ^ 2) := by
  have ha : 0 ≤ ∑ j : Fin m, a j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ j : Fin m, b j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcs : (∑ j : Fin m, a j * b j) ^ 2 ≤ (∑ j : Fin m, a j ^ 2) * (∑ j : Fin m, b j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hcs' : ∑ j : Fin m, a j * b j ≤ √(∑ j : Fin m, a j ^ 2) * √(∑ j : Fin m, b j ^ 2) := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ j : Fin m, (a j + b j) ^ 2 =
      (∑ j : Fin m, a j ^ 2) + 2 * (∑ j : Fin m, a j * b j) + ∑ j : Fin m, b j ^ 2 := by
    have hpt (j : Fin m) : (a j + b j) ^ 2 = a j ^ 2 + 2 * (a j * b j) + b j ^ 2 := by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

private theorem integrable_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ) :
    Integrable (fun x : ι → ℝ => MvPolynomial.eval x p)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  (memLp_eval_pi_gaussianReal p).integrable one_le_two

private theorem integral_sq_sub_mean_add_sq {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℝ)
    (t : ℝ) :
    ∫ x, (MvPolynomial.eval x p - t) ^ 2 ∂Measure.pi (fun _ : ι => gaussianReal 0 1) =
      ∫ x, (MvPolynomial.eval x p -
        ∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2
        ∂Measure.pi (fun _ : ι => gaussianReal 0 1) +
      ((∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) - t) ^ 2 := by
  let γ := Measure.pi fun _ : ι => gaussianReal 0 1
  let μ := ∫ y, MvPolynomial.eval y p ∂γ
  have hp1 : Integrable (fun x => MvPolynomial.eval x p) γ := integrable_eval_pi_gaussianReal p
  have hp2 : Integrable (fun x => MvPolynomial.eval x p ^ 2) γ :=
    (memLp_eval_pi_gaussianReal p).integrable_sq
  have hexp (c : ℝ) : ∫ x, (MvPolynomial.eval x p - c) ^ 2 ∂γ =
      (∫ x, MvPolynomial.eval x p ^ 2 ∂γ) - (2 * c) * μ + c ^ 2 := by
    have hpt (x) : (MvPolynomial.eval x p - c) ^ 2 =
        (MvPolynomial.eval x p ^ 2 - (2 * c) * MvPolynomial.eval x p) + c ^ 2 := by ring
    simp_rw [hpt]
    rw [integral_add (f := fun x => MvPolynomial.eval x p ^ 2 - (2 * c) * MvPolynomial.eval x p)
      (g := fun _ => c ^ 2) (hp2.sub (hp1.const_mul (2 * c))) (integrable_const (c ^ 2)),
      integral_sub hp2 (hp1.const_mul (2 * c)), integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [hexp t, hexp μ]
  ring

private theorem measureReal_le_one_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private theorem sum_var_le_integral_frobDPSq {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℝ) :
    ∑ j : Fin m, ∫ x, (MvPolynomial.eval x (P j) -
      ∫ y, MvPolynomial.eval y (P j) ∂gaussMeasure n) ^ 2 ∂gaussMeasure n ≤
      ∫ x, frobDPSq P x ∂gaussMeasure n := by
  have hM'eq : ∫ x, frobDPSq P x ∂gaussMeasure n = ∑ j : Fin m, ∑ i : Fin n,
      ∫ x, MvPolynomial.eval x (MvPolynomial.pderiv i (P j)) ^ 2 ∂gaussMeasure n := by
    dsimp only [frobDPSq]
    rw [integral_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun i _ =>
        (memLp_eval_pi_gaussianReal (MvPolynomial.pderiv i (P j))).integrable_sq]
    refine Finset.sum_congr rfl fun j _ =>
      integral_finsetSum Finset.univ fun i _ =>
        (memLp_eval_pi_gaussianReal (MvPolynomial.pderiv i (P j))).integrable_sq
  rw [hM'eq]
  exact Finset.sum_le_sum fun j _ => poincare_gaussian_mv (P j)

private theorem surface_area_star {n m d : ℕ} (hd : 1 ≤ d)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ j, (P j).totalDegree ≤ d)
    (hM1 : ∫ x, ∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2 ∂gaussMeasure n = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε12 : ε ≤ 1 / 12)
    (hvpos : 0 < ∑ j : Fin m, ∫ x, (MvPolynomial.eval x (P j) -
      ∫ y, MvPolynomial.eval y (P j) ∂gaussMeasure n) ^ 2 ∂gaussMeasure n) :
    ∫⁻ x, (if √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤ ε
        then ENNReal.ofReal √(frobDPSq P x) else 0) ∂gaussMeasure n ≤
      ENNReal.ofReal (13 * (d : ℝ) * √(∫ x, frobDPSq P x ∂gaussMeasure n) * ε) := by
  let μ : Fin m → ℝ := fun j => ∫ y, MvPolynomial.eval y (P j) ∂gaussMeasure n
  let Q : Fin m → MvPolynomial (Fin n) ℝ := fun j => P j - MvPolynomial.C (μ j)
  let v := ∑ j : Fin m, ∫ x, MvPolynomial.eval x (Q j) ^ 2 ∂gaussMeasure n
  let M' := ∫ x, frobDPSq P x ∂gaussMeasure n
  have hQeval (j : Fin m) (x : Fin n → ℝ) :
      MvPolynomial.eval x (Q j) = MvPolynomial.eval x (P j) - μ j := by simp [Q]
  have hfrobQ : frobDPSq Q = frobDPSq P := by
    funext x; simp [frobDPSq, Q, map_sub]
  have hvpos' : 0 < v := by simpa [v, hQeval] using hvpos
  have hvM : v ≤ M' := by simpa [v, M', hQeval, μ] using sum_var_le_integral_frobDPSq P
  have hM'pos : 0 < M' := lt_of_lt_of_le hvpos' hvM
  have horth : (∑ j : Fin m, μ j ^ 2) + v = 1 := by
    have hsum1 : ∑ j : Fin m, ∫ x, MvPolynomial.eval x (P j) ^ 2 ∂gaussMeasure n = 1 := by
      rw [← integral_finsetSum Finset.univ fun j _ =>
        (memLp_eval_pi_gaussianReal (P j)).integrable_sq]
      exact hM1
    have hj (j : Fin m) : ∫ x, MvPolynomial.eval x (P j) ^ 2 ∂gaussMeasure n =
        (∫ x, MvPolynomial.eval x (Q j) ^ 2 ∂gaussMeasure n) + μ j ^ 2 := by
      simpa [μ, hQeval] using integral_sq_sub_mean_add_sq (P j) 0
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hj j
    rw [hsum1, Finset.sum_add_distrib] at this
    dsimp only [v]
    linarith
  by_cases hvge : (144 / 1369 : ℝ) ≤ v
  · have hL6 := filtered_surface_area_lintegral hd P hdeg hε0 (fun _ => 1) measurable_const
      (fun _ _ _ _ _ => le_rfl)
    simp only [lintegral_const, measure_univ, mul_one] at hL6
    refine hL6.trans (ENNReal.ofReal_le_ofReal ?_)
    have hsq : (12 / 37 : ℝ) ≤ √M' := by
      rw [Real.le_sqrt (by norm_num) hM'pos.le]; linarith
    have h4 : (4 : ℝ) ≤ 13 * √M' := by linarith
    calc 4 * (d : ℝ) * ε = 4 * ((d : ℝ) * ε) := by ring
      _ ≤ (13 * √M') * ((d : ℝ) * ε) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 13 * (d : ℝ) * √M' * ε := by ring
  · push Not at hvge
    let δ₀ : ℝ := 383 / 444
    have hδ₀ : 0 < δ₀ := by norm_num [δ₀]
    have hμlb : (35 / 37 : ℝ) ≤ √(∑ j : Fin m, μ j ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; linarith
    let φ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ :=
      fun xy => ENNReal.ofReal (δ₀⁻¹ ^ 2 * sobolevFilter Q xy.1 xy.2)
    have hφm : Measurable φ :=
      ENNReal.measurable_ofReal.comp (continuous_const.mul (continuous_sobolevFilter Q)).measurable
    have hφ1 : ∀ x y : Fin n → ℝ, ∀ θ ∈ Set.Icc 0 (2 * π),
        √(∑ j : Fin m, MvPolynomial.eval (rotU θ x y) (P j) ^ 2) ≤ ε → 1 ≤ φ (x, y) := by
      intro x y θ hθ hPθ
      have htri : √(∑ j : Fin m, μ j ^ 2) ≤
          √(∑ j : Fin m, MvPolynomial.eval (rotU θ x y) (P j) ^ 2) +
          √(∑ j : Fin m, MvPolynomial.eval (rotU θ x y) (Q j) ^ 2) := by
        simp_rw [show ∀ j, μ j ^ 2 = (MvPolynomial.eval (rotU θ x y) (P j) +
            (-MvPolynomial.eval (rotU θ x y) (Q j))) ^ 2 from fun j => by rw [hQeval]; ring]
        simpa [neg_sq] using sqrt_sum_add_le
          (fun j => MvPolynomial.eval (rotU θ x y) (P j))
          (fun j => -MvPolynomial.eval (rotU θ x y) (Q j))
      have hQsq : δ₀ ^ 2 ≤ ∑ j : Fin m, MvPolynomial.eval (rotU θ x y) (Q j) ^ 2 :=
        (pow_le_pow_left₀ hδ₀.le (show δ₀ ≤ _ by dsimp only [δ₀]; linarith) 2).trans_eq
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      exact ENNReal.one_le_ofReal.2 (calc (1 : ℝ) = δ₀⁻¹ ^ 2 * δ₀ ^ 2 := by field_simp [hδ₀.ne']
        _ ≤ δ₀⁻¹ ^ 2 * sobolevFilter Q x y :=
            mul_le_mul_of_nonneg_left (hQsq.trans (le_sobolevFilter Q x y hθ)) (by positivity))
    have hφ_int : ∫⁻ xy, φ xy ∂((gaussMeasure n).prod (gaussMeasure n)) ≤
        ENNReal.ofReal (δ₀⁻¹ ^ 2 * ((25 / 4 : ℝ) * √(v * M'))) := by
      have hmW : Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) =>
          ENNReal.ofReal (sobolevFilter Q xy.1 xy.2)) :=
        ENNReal.measurable_ofReal.comp (continuous_sobolevFilter Q).measurable
      simp_rw [show ∀ xy, φ xy =
          ENNReal.ofReal (δ₀⁻¹ ^ 2) * ENNReal.ofReal (sobolevFilter Q xy.1 xy.2) from
        fun _ => ENNReal.ofReal_mul (by positivity)]
      rw [lintegral_const_mul _ hmW, ENNReal.ofReal_mul (by positivity)]
      gcongr
      simpa only [hfrobQ] using lintegral_sobolevFilter_le Q (by simpa only [hfrobQ] using hvM)
    refine (filtered_surface_area_lintegral hd P hdeg hε0 φ hφm hφ1).trans
      ((mul_le_mul_of_nonneg_left hφ_int zero_le).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hvsq : √v ≤ 12 / 37 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    rw [Real.sqrt_mul hvpos'.le M']
    have hconst : 4 * (δ₀⁻¹ ^ 2 * (25 / 4 * √v)) ≤ 13 := by
      calc 4 * (δ₀⁻¹ ^ 2 * (25 / 4 * √v)) = (25 * δ₀⁻¹ ^ 2) * √v := by ring
        _ ≤ (25 * δ₀⁻¹ ^ 2) * (12 / 37) := mul_le_mul_of_nonneg_left hvsq (by positivity)
        _ ≤ 13 := by norm_num [δ₀]
    calc 4 * (d : ℝ) * ε * (δ₀⁻¹ ^ 2 * (25 / 4 * (√v * √M')))
        = (4 * (δ₀⁻¹ ^ 2 * (25 / 4 * √v))) * ((d : ℝ) * √M' * ε) := by ring
      _ ≤ 13 * ((d : ℝ) * √M' * ε) := mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = 13 * (d : ℝ) * √M' * ε := by ring

private theorem vec_norm_le_of_normalized {n m d : ℕ} (hd : 1 ≤ d)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ j, (P j).totalDegree ≤ d)
    (hM : 0 < ∫ x, ∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2 ∂gaussMeasure n)
    {ε : ℝ} (hε : 0 < ε)
    (hcore : ∀ (P' : Fin m → MvPolynomial (Fin n) ℝ),
      (∀ j, (P' j).totalDegree ≤ d) →
      (∫ x, ∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2 ∂gaussMeasure n = 1) →
      ε ≤ 1 / 12 →
      0 < ∑ j : Fin m, ∫ x, (MvPolynomial.eval x (P' j) -
        ∫ y, MvPolynomial.eval y (P' j) ∂gaussMeasure n) ^ 2 ∂gaussMeasure n →
      (gaussMeasure n).real {x | √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε} ≤
        13 * (d : ℝ) ^ 2 * ε ^ (1 / (d : ℝ))) :
    (gaussMeasure n).real
        {x | √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤
          ε * √(∫ y, ∑ j : Fin m, MvPolynomial.eval y (P j) ^ 2 ∂gaussMeasure n)} ≤
      13 * (d : ℝ) ^ 2 * ε ^ (1 / (d : ℝ)) := by
  let M₂ := ∫ y, ∑ j : Fin m, MvPolynomial.eval y (P j) ^ 2 ∂gaussMeasure n
  have hM₂ : 0 < M₂ := hM
  let c := (√M₂)⁻¹
  have hc : 0 < c := by positivity
  let P' : Fin m → MvPolynomial (Fin n) ℝ := fun j => MvPolynomial.C c * P j
  have hdeg' : ∀ j, (P' j).totalDegree ≤ d := fun j =>
    (totalDegree_C_mul_le c (P j)).trans (hdeg j)
  have hscale (x : Fin n → ℝ) :
      ∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2 =
        c ^ 2 * ∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2 := by
    simp only [P', map_mul, MvPolynomial.eval_C, mul_pow, ← Finset.mul_sum]
  have hM1 : ∫ x, ∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2 ∂gaussMeasure n = 1 := by
    simp_rw [hscale, integral_const_mul]
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hM₂.le]
    exact inv_mul_cancel₀ hM₂.ne'
  have hset :
      {x | √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤ ε * √M₂} =
        {x | √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε} := by
    ext x
    simp only [Set.mem_ofPred_eq, hscale, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    dsimp only [c]
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hM₂), mul_comm (√M₂)]
  rw [hset]
  by_cases hε12 : ε ≤ 1 / 12
  · let μ : Fin m → ℝ := fun j => ∫ y, MvPolynomial.eval y (P' j) ∂gaussMeasure n
    let v := ∑ j : Fin m, ∫ x, (MvPolynomial.eval x (P' j) - μ j) ^ 2 ∂gaussMeasure n
    have hv0 : 0 ≤ v := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    rcases hv0.eq_or_lt with hv_eq | hv_pos
    · have hzero : ∀ j : Fin m,
          ∫ x, (MvPolynomial.eval x (P' j) - μ j) ^ 2 ∂gaussMeasure n = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          integral_nonneg fun _ => sq_nonneg _).1 hv_eq.symm j (Finset.mem_univ j)
      have hae : ∀ᵐ x ∂gaussMeasure n, ∀ j : Fin m, MvPolynomial.eval x (P' j) = μ j := by
        rw [ae_all_iff]
        intro j
        have hint : Integrable (fun x => (MvPolynomial.eval x (P' j) - μ j) ^ 2)
            (gaussMeasure n) := by
          have := (memLp_eval_pi_gaussianReal (P' j - MvPolynomial.C (μ j))).integrable_sq
          simpa only [map_sub, MvPolynomial.eval_C] using this
        have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).1 (hzero j)
        filter_upwards [h0] with x hx
        exact sub_eq_zero.1 (sq_eq_zero_iff.1 hx)
      have hμsum : ∑ j : Fin m, μ j ^ 2 = 1 := by
        have h1 : ∑ j : Fin m, ∫ x, MvPolynomial.eval x (P' j) ^ 2 ∂gaussMeasure n = 1 := by
          rw [← integral_finsetSum Finset.univ fun j _ =>
            (memLp_eval_pi_gaussianReal (P' j)).integrable_sq]
          exact hM1
        have hj (j : Fin m) :
            ∫ x, MvPolynomial.eval x (P' j) ^ 2 ∂gaussMeasure n = μ j ^ 2 := by
          have h := integral_sq_sub_mean_add_sq (P' j) 0
          simp only [sub_zero] at h
          change ∫ x, MvPolynomial.eval x (P' j) ^ 2 ∂gaussMeasure n =
            (∫ x, (MvPolynomial.eval x (P' j) - μ j) ^ 2 ∂gaussMeasure n) + μ j ^ 2 at h
          rw [hzero j, zero_add] at h
          exact h
        simpa only [hj] using h1
      have hnull :
          (gaussMeasure n) {x | √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε} = 0 := by
        refine measure_mono_null (t := {x | ¬ ∀ j : Fin m, MvPolynomial.eval x (P' j) = μ j})
          ?_ (by simpa [ae_iff] using hae)
        intro x hx hEq
        have : √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) = 1 := by
          simp [hEq, hμsum]
        have hx' : √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε := hx
        linarith
      rw [measureReal_def, hnull]
      simp only [ENNReal.toReal_zero]
      positivity
    · exact hcore P' hdeg' hM1 hε12 hv_pos
  · push Not at hε12
    have h1 :
        (gaussMeasure n).real {x | √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε} ≤ 1 :=
      measureReal_le_one_prob _ _
    have h12 : (1 / 12 : ℝ) ≤ (1 / 12 : ℝ) ^ (1 / (d : ℝ)) := by
      have hle1 : (1 : ℝ) / (d : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hd
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 12)
        (by norm_num) hle1
    have hεpow : (1 / 12 : ℝ) ^ (1 / (d : ℝ)) ≤ ε ^ (1 / (d : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) hε12.le (by positivity)
    have hd1sq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by cast_nlinarith
    have h2 : (1 : ℝ) ≤ 13 * (d : ℝ) ^ 2 * ε ^ (1 / (d : ℝ)) := by
      calc (1 : ℝ) ≤ 13 * (1 / 12 : ℝ) := by norm_num
        _ ≤ 13 * (d : ℝ) ^ 2 * (1 / 12 : ℝ) := by nlinarith
        _ ≤ 13 * (d : ℝ) ^ 2 * ε ^ (1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (h12.trans hεpow) (by positivity)
    exact h1.trans h2

private theorem vec_norm_le_of_pos_deg_one {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ j, (P j).totalDegree ≤ 1)
    (hM : 0 < ∫ x, ∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2 ∂gaussMeasure n)
    {ε : ℝ} (hε : 0 < ε) :
    (gaussMeasure n).real
        {x | √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤
          ε * √(∫ y, ∑ j : Fin m, MvPolynomial.eval y (P j) ^ 2 ∂gaussMeasure n)} ≤
      13 * ((1 : ℕ) : ℝ) ^ 2 * ε ^ (1 / ((1 : ℕ) : ℝ)) := by
  refine vec_norm_le_of_normalized (d := 1) le_rfl P hdeg hM hε ?_
  intro P' hdeg' hM1 hε12 hv_pos
  have hstar := surface_area_star le_rfl P' hdeg' hM1 hε.le hε12 hv_pos
  let M' := ∫ x, frobDPSq P' x ∂gaussMeasure n
  have hconst_dp (x : Fin n → ℝ) : frobDPSq P' x = M' := by
    have hpt (y : Fin n → ℝ) : frobDPSq P' y = frobDPSq P' x := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      set q := MvPolynomial.pderiv i (P' j)
      have hC : q = MvPolynomial.C (q.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1
          ((MvPolynomial.totalDegree_pderiv_le (P' j) i).trans (Nat.sub_le_sub_right (hdeg' j) 1)))
      conv_lhs => rw [hC]
      conv_rhs => rw [hC]
      rw [MvPolynomial.eval_C, MvPolynomial.eval_C]
    dsimp only [M']
    simp_rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hM'pos : 0 < M' := lt_of_lt_of_le hv_pos (sum_var_le_integral_frobDPSq P')
  let E : Set (Fin n → ℝ) := {x | √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε}
  have hEm : MeasurableSet E := (isClosed_le (Real.continuous_sqrt.comp
    (continuous_finsetSum Finset.univ fun j _ => (continuous_mvEval (P' j)).pow 2))
    continuous_const).measurableSet
  have hS_eq : ∫⁻ x, (if √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε
      then ENNReal.ofReal √(frobDPSq P' x) else 0) ∂gaussMeasure n =
        ENNReal.ofReal √M' * (gaussMeasure n) E := by
    have hpt (x : Fin n → ℝ) : (if √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε
        then ENNReal.ofReal √(frobDPSq P' x) else 0) =
          E.indicator (fun _ => ENNReal.ofReal √M') x := by
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, ite_eq_left (show _ ≤ ε from hx), hconst_dp x]
      · rw [Set.indicator_of_notMem hx, ite_eq_right (show ¬ _ ≤ ε from hx)]
    simp_rw [hpt, lintegral_indicator hEm, setLIntegral_const]
  rw [hS_eq] at hstar
  have hsqrtM' : 0 < √M' := Real.sqrt_pos.2 hM'pos
  have hmeas : (gaussMeasure n) E ≤ ENNReal.ofReal (13 * ε) := by
    rw [← ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal √M' ≠ 0)
      ENNReal.ofReal_ne_top]
    refine hstar.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp; ring
  simpa [measureReal_def] using ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas

private theorem step_gammaSplit_cancel {d : ℕ} (hd2 : 2 ≤ d) {sM ε : ℝ} (hsM : 0 < sM)
    (hε : 0 < ε) :
    let a : ℝ := 13 * ((d - 1 : ℕ) : ℝ) ^ 2 * sM ^ (-(1 / ((d - 1 : ℕ) : ℝ)))
    let b : ℝ := 13 * (d : ℝ) * sM * ε
    (d : ℝ) * (a / ((d - 1 : ℕ) : ℝ)) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
        b ^ ((1 : ℝ) / (d : ℝ)) ≤
      13 * (d : ℝ) ^ 2 * ε ^ ((1 : ℝ) / (d : ℝ)) := by
  intro a b
  have hd1pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have ha_eq : a / ((d - 1 : ℕ) : ℝ) =
      ((13 * ((d - 1 : ℕ) : ℝ) ^ 2 : ℝ) / ((d - 1 : ℕ) : ℝ)) *
        sM ^ (-(1 / ((d - 1 : ℕ) : ℝ))) := by dsimp only [a]; ring
  rw [ha_eq, show b = (13 * (d : ℝ)) * sM * ε from rfl,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hε.le, Real.mul_rpow (by positivity) hsM.le,
    ← Real.rpow_mul hsM.le]
  have hsM_cancel :
      sM ^ (-(1 / ((d - 1 : ℕ) : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ))) *
        sM ^ ((1 : ℝ) / (d : ℝ)) = 1 := by
    rw [← Real.rpow_add hsM,
      show -(1 / ((d - 1 : ℕ) : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ)) + (1 : ℝ) / (d : ℝ) = 0 by
        field_simp [hd1pos.ne', hdpos.ne']; ring,
      Real.rpow_zero]
  have hrew : (d : ℝ) * (((13 * ((d - 1 : ℕ) : ℝ) ^ 2 : ℝ) / ((d - 1 : ℕ) : ℝ)) ^
        (((d - 1 : ℕ) : ℝ) / (d : ℝ)) *
        sM ^ (-(1 / ((d - 1 : ℕ) : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ)))) *
      ((13 * (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) * sM ^ ((1 : ℝ) / (d : ℝ)) *
        ε ^ ((1 : ℝ) / (d : ℝ))) =
      ((d : ℝ) * (((13 * ((d - 1 : ℕ) : ℝ) ^ 2 : ℝ) / ((d - 1 : ℕ) : ℝ)) ^
          (((d - 1 : ℕ) : ℝ) / (d : ℝ))) *
        (13 * (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) * ε ^ ((1 : ℝ) / (d : ℝ)) := by
    calc _ = ((d : ℝ) * (((13 * ((d - 1 : ℕ) : ℝ) ^ 2 : ℝ) / ((d - 1 : ℕ) : ℝ)) ^
              (((d - 1 : ℕ) : ℝ) / (d : ℝ))) *
            (13 * (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) *
          (sM ^ (-(1 / ((d - 1 : ℕ) : ℝ)) * (((d - 1 : ℕ) : ℝ) / (d : ℝ))) *
            sM ^ ((1 : ℝ) / (d : ℝ))) * ε ^ ((1 : ℝ) / (d : ℝ)) := by ring
      _ = _ := by rw [hsM_cancel, mul_one]
  rw [hrew]
  exact mul_le_mul_of_nonneg_right (step_const_sq_le hd2) (by positivity)

private theorem vec_norm_le_of_pos {n : ℕ} :
    ∀ (k : ℕ) {m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℝ),
      (∀ j, (P j).totalDegree ≤ k + 1) →
      (0 < ∫ x, ∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2 ∂gaussMeasure n) →
      ∀ {ε : ℝ}, 0 < ε →
      (gaussMeasure n).real
          {x | √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤
            ε * √(∫ y, ∑ j : Fin m, MvPolynomial.eval y (P j) ^ 2 ∂gaussMeasure n)} ≤
        13 * ((k + 1 : ℕ) : ℝ) ^ 2 * ε ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
  intro k
  induction k with
  | zero => exact fun P hdeg hM _ hε => vec_norm_le_of_pos_deg_one P hdeg hM hε
  | succ k ih =>
    intro m P hdeg hM ε hε
    let d := k + 2
    have hd1 : 1 ≤ d := by omega
    have hd2 : 2 ≤ d := by omega
    have hd_sub : d - 1 = k + 1 := by omega
    refine vec_norm_le_of_normalized (d := d) hd1 P hdeg hM hε ?_
    intro P' hdeg' hM1 hε12 hv_pos
    have hstar := surface_area_star hd1 P' hdeg' hM1 hε.le hε12 hv_pos
    let M' := ∫ x, frobDPSq P' x ∂gaussMeasure n
    have hM'pos : 0 < M' := lt_of_lt_of_le hv_pos (sum_var_le_integral_frobDPSq P')
    let DP' : Fin (m * n) → MvPolynomial (Fin n) ℝ := fun r =>
      MvPolynomial.pderiv (finProdFinEquiv.symm r).2 (P' (finProdFinEquiv.symm r).1)
    have hDP_sum (x : Fin n → ℝ) :
        ∑ r : Fin (m * n), MvPolynomial.eval x (DP' r) ^ 2 = frobDPSq P' x := by
      symm
      dsimp only [DP', frobDPSq]
      rw [← Fintype.sum_prod_type (f := fun p : Fin m × Fin n =>
        MvPolynomial.eval x (MvPolynomial.pderiv p.2 (P' p.1)) ^ 2)]
      exact Fintype.sum_equiv finProdFinEquiv _ _ fun p => by simp
    have hDP_deg (r : Fin (m * n)) : (DP' r).totalDegree ≤ k + 1 :=
      ((MvPolynomial.totalDegree_pderiv_le _ _).trans (Nat.sub_le_sub_right (hdeg' _) 1)).trans
        (by omega)
    let sM := √M'
    have hsM : 0 < sM := Real.sqrt_pos.2 hM'pos
    let a : ℝ := 13 * ((k + 1 : ℕ) : ℝ) ^ 2 * sM ^ (-(1 / ((k + 1 : ℕ) : ℝ)))
    let b : ℝ := 13 * (d : ℝ) * sM * ε
    obtain ⟨γ, hγ, hopt⟩ := gammaSplit_opt hd2 (by positivity : 0 < a) (by positivity : 0 < b)
    let E : Set (Fin n → ℝ) := {x | √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε}
    let E₁ : Set (Fin n → ℝ) := {x | √(frobDPSq P' x) ≤ γ}
    let E₂ : Set (Fin n → ℝ) :=
      {x | √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε ∧ γ < √(frobDPSq P' x)}
    have hsub : E ⊆ E₁ ∪ E₂ := fun x hx =>
      if h1 : √(frobDPSq P' x) ≤ γ then Or.inl h1 else Or.inr ⟨hx, lt_of_not_ge h1⟩
    have hE₁ : (gaussMeasure n).real E₁ ≤ a * γ ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      have hIH := ih DP' hDP_deg (by simpa only [hDP_sum] using hM'pos)
        (ε := γ / sM) (by positivity)
      have hEq1 : E₁ = {x | √(∑ r : Fin (m * n), MvPolynomial.eval x (DP' r) ^ 2) ≤
          (γ / sM) * √(∫ y, ∑ r : Fin (m * n), MvPolynomial.eval y (DP' r) ^ 2
            ∂gaussMeasure n)} := by
        ext x
        simp only [E₁, Set.mem_ofPred_eq, hDP_sum]
        change √(frobDPSq P' x) ≤ γ ↔ √(frobDPSq P' x) ≤ γ / sM * sM
        rw [div_mul_cancel₀ γ hsM.ne']
      rw [hEq1]
      refine hIH.trans_eq ?_
      dsimp only [a]
      rw [Real.div_rpow hγ.le hsM.le, div_eq_mul_inv, ← Real.rpow_neg hsM.le]
      ring
    have hE₂ : (gaussMeasure n).real E₂ ≤ b / γ := by
      have hE₂m : MeasurableSet E₂ :=
        (isClosed_le (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun j _ =>
            (continuous_mvEval (P' j)).pow 2)) continuous_const).measurableSet.inter
          (isOpen_lt continuous_const (Real.continuous_sqrt.comp
            (continuous_frobDPSq_comp continuous_id P'))).measurableSet
      have hle_S : ENNReal.ofReal γ * (gaussMeasure n) E₂ ≤ ENNReal.ofReal b := by
        have hpt : ∀ x, E₂.indicator (fun _ => ENNReal.ofReal γ) x ≤
            (if √(∑ j : Fin m, MvPolynomial.eval x (P' j) ^ 2) ≤ ε
              then ENNReal.ofReal √(frobDPSq P' x) else 0) := fun x => by
          by_cases hx : x ∈ E₂
          · simp only [Set.indicator_of_mem hx, ite_eq_left hx.1]
            exact ENNReal.ofReal_le_ofReal hx.2.le
          · simp [hx]
        have h1 := lintegral_mono (μ := gaussMeasure n) hpt
        rw [lintegral_indicator hE₂m, setLIntegral_const] at h1
        exact h1.trans hstar
      have hmeas : (gaussMeasure n) E₂ ≤ ENNReal.ofReal (b / γ) := by
        rw [← ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal γ ≠ 0)
          ENNReal.ofReal_ne_top]
        refine hle_S.trans_eq ?_
        rw [← ENNReal.ofReal_mul hγ.le, mul_div_cancel₀ b hγ.ne']
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas
    have htot : (gaussMeasure n).real E ≤ a * γ ^ ((1 : ℝ) / ((d - 1 : ℕ) : ℝ)) + b / γ := by
      rw [hd_sub]
      exact ((measureReal_mono hsub).trans (measureReal_union_le E₁ E₂)).trans
        (add_le_add hE₁ hE₂)
    refine htot.trans (hopt.trans_le ?_)
    simpa only [a, b, hd_sub] using step_gammaSplit_cancel hd2 hsM hε

/-- **Vector-valued multivariate Carbery–Wright anticoncentration**
([CarberyWright2001]; see also [O'Donnell, §11.6, p. 363][ODonnell2014]):
if `P : Fin m → MvPolynomial (Fin n) ℝ` has coordinate degrees at most `d ≥ 1` and positive
mean squared norm under `N(0, Iₙ)`, then for every `ε ≥ 0`,
`Pr[‖P(X)‖ ≤ ε √E[‖P(X)‖²]] ≤ 13 d² ε^(1 / d)`.

Specializes Carbery–Wright anticoncentration to `X = ℓ₂ᵐ`, `μ = N(0, Iₙ)`, and `L²` normalization
(replacing `C d` with explicit `13 d²` and extending to `ε = 0`). -/
theorem measureReal_pi_gaussianReal_vec_norm_le {n m d : ℕ} (hd : 1 ≤ d)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (hdeg : ∀ j, (P j).totalDegree ≤ d)
    (hM : 0 < ∫ x, ∑ j : Fin m, (MvPolynomial.eval x (P j)) ^ 2
      ∂Measure.pi fun _ : Fin n => gaussianReal 0 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
        {x | √(∑ j : Fin m, (MvPolynomial.eval x (P j)) ^ 2) ≤
          ε * √(∫ y, ∑ j : Fin m, (MvPolynomial.eval y (P j)) ^ 2
            ∂Measure.pi fun _ : Fin n => gaussianReal 0 1)} ≤
      13 * (d : ℝ) ^ 2 * ε ^ (1 / (d : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rcases hε.eq_or_lt with rfl | hpos
  · have hinv0 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Real.zero_rpow hinv0, mul_zero]
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds
      (show Filter.Tendsto (fun r : ℕ =>
          13 * ((k + 1 : ℕ) : ℝ) ^ 2 * (((r : ℝ) + 1)⁻¹) ^ (1 / ((k + 1 : ℕ) : ℝ)))
          Filter.atTop (nhds 0) from ?_) fun r => ?_
    · have h0 : Filter.Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hr : Filter.Tendsto (fun r : ℕ => (((r : ℝ) + 1)⁻¹) ^ (1 / ((k + 1 : ℕ) : ℝ)))
          Filter.atTop (nhds (0 ^ (1 / ((k + 1 : ℕ) : ℝ)))) :=
        (Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp h0
      rw [Real.zero_rpow hinv0] at hr
      simpa using hr.const_mul (13 * ((k + 1 : ℕ) : ℝ) ^ 2)
    · refine (measureReal_mono (s₂ := {x | √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤
          ((r : ℝ) + 1)⁻¹ * √(∫ y, ∑ j : Fin m, MvPolynomial.eval y (P j) ^ 2
            ∂gaussMeasure n)}) ?_).trans (vec_norm_le_of_pos k P hdeg hM (by positivity))
      intro x hx
      have hx' : √(∑ j : Fin m, MvPolynomial.eval x (P j) ^ 2) ≤ 0 := by simpa using hx
      exact hx'.trans (by positivity)
  · exact vec_norm_le_of_pos k P hdeg hM hpos

/-- **Scalar multivariate Carbery–Wright anticoncentration** (`L²`-normalized)
([CarberyWright2001]; [O'Donnell, §11.6, p. 363][ODonnell2014]): for any degree-`d` (`d ≥ 1`)
polynomial `p` in finitely many independent standard Gaussians with positive second moment and any
`ε ≥ 0`, `Pr[|p(X)| ≤ ε √E[p(X)²]] ≤ 13 d² ε^(1 / d)`.

Specializes `measureReal_pi_gaussianReal_vec_norm_le` to `m = 1` over arbitrary `[Fintype ι]`,
replacing `C d` with explicit `13 d²`. -/
theorem measureReal_pi_gaussianReal_abs_eval_le {ι : Type*} [Fintype ι]
    {d : ℕ} (hd : 1 ≤ d) (p : MvPolynomial ι ℝ) (hdeg : p.totalDegree ≤ d)
    (hM : 0 < ∫ x, (MvPolynomial.eval x p) ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | |MvPolynomial.eval x p| ≤
          ε * √(∫ y, (MvPolynomial.eval y p) ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1)} ≤
      13 * (d : ℝ) ^ 2 * ε ^ (1 / (d : ℝ)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let q : MvPolynomial (Fin (Fintype.card ι)) ℝ := MvPolynomial.rename e p
  let Φ : (ι → ℝ) ≃ᵐ (Fin (Fintype.card ι) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) e
  have hmp : MeasurePreserving Φ (Measure.pi fun _ : ι => gaussianReal 0 1)
      (gaussMeasure (Fintype.card ι)) :=
    measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => gaussianReal 0 1) e
  have heval (x : ι → ℝ) : MvPolynomial.eval (Φ x) q = MvPolynomial.eval x p := by
    rw [MvPolynomial.eval_rename]
    congr 2
    funext i
    simp [Φ, MeasurableEquiv.coe_piCongrLeft]
  have hM_eq : ∫ y, MvPolynomial.eval y q ^ 2 ∂gaussMeasure (Fintype.card ι) =
      ∫ x, MvPolynomial.eval x p ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1 := by
    rw [← hmp.integral_comp' (g := fun y => MvPolynomial.eval y q ^ 2)]
    congr 1 with x
    rw [heval]
  let P : Fin 1 → MvPolynomial (Fin (Fintype.card ι)) ℝ := fun _ => q
  have hPdeg : ∀ j : Fin 1, (P j).totalDegree ≤ d := fun _ =>
    (MvPolynomial.totalDegree_rename_le e p).trans hdeg
  have hPM :
      0 < ∫ y, ∑ j : Fin 1, MvPolynomial.eval y (P j) ^ 2 ∂gaussMeasure (Fintype.card ι) := by
    simpa [P, hM_eq] using hM
  have hmain := measureReal_pi_gaussianReal_vec_norm_le hd P hPdeg hPM hε
  have hpre :
      {x : ι → ℝ | |MvPolynomial.eval x p| ≤
          ε * √(∫ y, (MvPolynomial.eval y p) ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1)} =
        Φ ⁻¹' {y | √(∑ j : Fin 1, (MvPolynomial.eval y (P j)) ^ 2) ≤
          ε * √(∫ z, ∑ j : Fin 1, (MvPolynomial.eval z (P j)) ^ 2
            ∂gaussMeasure (Fintype.card ι))} := by
    ext x
    simp [P, heval, hM_eq, Real.sqrt_sq_eq_abs]
  have hmeas_set : MeasurableSet {y | √(∑ j : Fin 1, (MvPolynomial.eval y (P j)) ^ 2) ≤
      ε * √(∫ z, ∑ j : Fin 1, (MvPolynomial.eval z (P j)) ^ 2 ∂gaussMeasure (Fintype.card ι))} :=
    (isClosed_le (Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun j _ =>
      (continuous_mvEval (P j)).pow 2)) continuous_const).measurableSet
  rw [hpre, hmp.measureReal_preimage hmeas_set.nullMeasurableSet]
  exact hmain

/-- **Multivariate Carbery–Wright anticoncentration** (shift-invariant, variance-normalized)
([CarberyWright2001]; [O'Donnell, §11.6, p. 363][ODonnell2014]): for any degree-`d` (`d ≥ 1`)
polynomial `p` in independent standard Gaussians with positive variance, any shift `t : ℝ`, and
any `ε ≥ 0`, `Pr[|p(X) - t| ≤ ε √Var[p(X)]] ≤ 13 d² ε^(1 / d)`.

Derived from `measureReal_pi_gaussianReal_abs_eval_le` applied to `p - C t` using
`Var[p] ≤ E[(p - t)²]`, giving explicit `13 d²` instead of `C d`. -/
theorem carberyWright_gaussian_anticoncentration {ι : Type*} [Fintype ι]
    {d : ℕ} (hd : 1 ≤ d) (p : MvPolynomial ι ℝ) (hdeg : p.totalDegree ≤ d)
    (hvar : 0 < ∫ x, (MvPolynomial.eval x p -
      ∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2
      ∂Measure.pi fun _ : ι => gaussianReal 0 1)
    (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | |MvPolynomial.eval x p - t| ≤
          ε * √(∫ x, (MvPolynomial.eval x p -
            ∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2
            ∂Measure.pi fun _ : ι => gaussianReal 0 1)} ≤
      13 * (d : ℝ) ^ 2 * ε ^ (1 / (d : ℝ)) := by
  let q : MvPolynomial ι ℝ := p - MvPolynomial.C t
  have hqdeg : q.totalDegree ≤ d := by
    dsimp only [q]
    have hneg : p - MvPolynomial.C t = p + MvPolynomial.C (-t) := by
      rw [sub_eq_add_neg, map_neg]
    rw [hneg]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le hdeg (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le d))
  have hqM : ∫ x, (MvPolynomial.eval x p -
      ∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2
      ∂Measure.pi (fun _ : ι => gaussianReal 0 1) ≤
      ∫ x, MvPolynomial.eval x q ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1 := by
    have h := integral_sq_sub_mean_add_sq p t
    have hqeq (x) : MvPolynomial.eval x q ^ 2 = (MvPolynomial.eval x p - t) ^ 2 := by
      simp [q]
    simp_rw [hqeq, h]
    have hsq := sq_nonneg
      ((∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) - t)
    linarith
  have hqpos : 0 < ∫ x, MvPolynomial.eval x q ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1 :=
    lt_of_lt_of_le hvar hqM
  refine (measureReal_mono (s₂ := {x | |MvPolynomial.eval x q| ≤
      ε * √(∫ y, MvPolynomial.eval y q ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1)}) ?_).trans
    (measureReal_pi_gaussianReal_abs_eval_le hd q hqdeg hqpos hε)
  intro x hx
  have hqev : MvPolynomial.eval x q = MvPolynomial.eval x p - t := by simp [q]
  rw [Set.mem_ofPred_eq, hqev]
  exact hx.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqM) hε)

-- Corollary A2(3): Sharp degree-1 bound √(2/π) · ε
private theorem eval_eq_const_add_dotProduct_of_totalDegree_le_one {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) (hdeg : p.totalDegree ≤ 1) (x : ι → ℝ) :
    MvPolynomial.eval x p =
      p.coeff 0 + (fun i => p.coeff (Finsupp.single i 1)) ⬝ᵥ x := by
  classical
  rw [MvPolynomial.eval_eq']
  let T : Finset (ι →₀ ℕ) := insert 0 (Finset.univ.image fun i : ι => Finsupp.single i 1)
  have hsub : p.support ⊆ T := by
    intro s hs
    have hsum : s.sum (fun _ e => e) ≤ 1 :=
      (Finset.le_sup (f := fun t : ι →₀ ℕ => t.sum fun _ e => e) hs).trans hdeg
    by_cases hs0 : s = 0
    · simp [T, hs0]
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hs0
      have hsi_pos : 1 ≤ s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)
      have hsi_le : s i ≤ s.sum (fun _ e => e) :=
        Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hi
      have hsi_eq : s i = 1 := by omega
      have hseq : s = Finsupp.single i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [hsi_eq]
        · rw [Finsupp.single_eq_of_ne hji]
          by_contra hne
          have hj : j ∈ s.support := Finsupp.mem_support_iff.2 hne
          have hj_pos : 1 ≤ s j := Nat.pos_of_ne_zero hne
          have hpair : s i + s j ≤ s.sum (fun _ e => e) := by
            have h2 : ({i, j} : Finset ι) ⊆ s.support := by
              intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl <;> assumption
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => s k) h2
              (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair (Ne.symm hji)] at this
            exact this
          omega
      simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨i, hseq.symm⟩
  rw [Finset.sum_subset hsub fun s _ hs => by
    simp [MvPolynomial.notMem_support_iff.1 hs]]
  have h0not : (0 : ι →₀ ℕ) ∉ Finset.univ.image (fun i : ι => Finsupp.single i 1) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have := congrArg (fun f : ι →₀ ℕ => f i) hi
    simp at this
  have hinj : Function.Injective (fun i : ι => (Finsupp.single i 1 : ι →₀ ℕ)) := by
    intro i j hij
    by_contra hne
    have := congrArg (fun f : ι →₀ ℕ => f i) hij
    simp [Finsupp.single_eq_of_ne hne] at this
  rw [Finset.sum_insert h0not, Finset.sum_image (fun a _ b _ h => hinj h)]
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hprod : ∏ j : ι, x j ^ (Finsupp.single i 1 : ι →₀ ℕ) j = x i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hprod]

/-- **Sharp degree-one Gaussian anticoncentration**: an affine function `p` of
independent standard Gaussians with positive variance satisfies
`Pr[|p(X) - t| ≤ ε √Var[p(X)]] ≤ √(2 / π) ε` for every shift `t` and every `ε ≥ 0`. -/
theorem carberyWright_gaussian_anticoncentration_deg_one {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) (hdeg : p.totalDegree ≤ 1)
    (hvar : 0 < ∫ x, (MvPolynomial.eval x p -
      ∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2
      ∂Measure.pi fun _ : ι => gaussianReal 0 1)
    (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {x | |MvPolynomial.eval x p - t| ≤
          ε * √(∫ x, (MvPolynomial.eval x p -
            ∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2
            ∂Measure.pi fun _ : ι => gaussianReal 0 1)} ≤
      √(2 / π) * ε := by
  let γ := Measure.pi fun _ : ι => gaussianReal 0 1
  let c₀ : ℝ := p.coeff 0
  let w : ι → ℝ := fun i => p.coeff (Finsupp.single i 1)
  have heval (x : ι → ℝ) : MvPolynomial.eval x p = c₀ + w ⬝ᵥ x :=
    eval_eq_const_add_dotProduct_of_totalDegree_le_one p hdeg x
  have hmean_dot : ∫ y, w ⬝ᵥ y ∂γ = 0 := by
    have hL : ∫ y, w ⬝ᵥ y ∂γ = ∫ s, s ∂(γ.map (w ⬝ᵥ ·)) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    rw [hL, pi_gaussianReal_map_dotProduct w, integral_id_gaussianReal]
  have hmean : ∫ y, MvPolynomial.eval y p ∂γ = c₀ := by
    simp_rw [heval]
    rw [integral_add (integrable_const c₀)
          (integrable_dotProduct_pi_gaussianReal (fun _ => 0) (fun _ => 1) w),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hmean_dot, add_zero]
  have hvar_eq : ∫ x, (MvPolynomial.eval x p - ∫ y, MvPolynomial.eval y p ∂γ) ^ 2 ∂γ =
      ‖WithLp.toLp 2 w‖ ^ 2 := by
    simp_rw [hmean, heval, add_sub_cancel_left]
    have hL : ∫ x, (w ⬝ᵥ x) ^ 2 ∂γ = ∫ s, s ^ 2 ∂(γ.map (w ⬝ᵥ ·)) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    rw [hL, pi_gaussianReal_map_dotProduct_eq_map_const_mul w,
      integral_map (by fun_prop) (by fun_prop)]
    simp only [mul_pow, integral_const_mul, integral_sq_gaussianReal, mul_one,
      sqrt_dotProduct_self_eq_norm]
  rw [hvar_eq] at hvar ⊢
  have hnorm_pos : 0 < ‖WithLp.toLp 2 w‖ := by
    by_contra h
    have h0 : ‖WithLp.toLp 2 w‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    simp [h0] at hvar
  have hsq_eq : √(‖WithLp.toLp 2 w‖ ^ 2) = ‖WithLp.toLp 2 w‖ := Real.sqrt_sq (norm_nonneg _)
  rw [hsq_eq]
  let r : ℝ := ε * ‖WithLp.toLp 2 w‖
  have hr : 0 ≤ r := by positivity
  have hpre : {x : ι → ℝ | |MvPolynomial.eval x p - t| ≤ r} =
      (w ⬝ᵥ ·) ⁻¹' Set.Icc (t - c₀ - r) (t - c₀ + r) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, heval, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Icc,
    pi_gaussianReal_map_dotProduct w]
  have hv_ne : ‖WithLp.toLp 2 w‖₊ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (nnNorm_ne_zero_iff.2 (norm_pos_iff.1 hnorm_pos))
  have hle := gaussianReal_le_ofReal_mul_volume 0 hv_ne (Set.Icc (t - c₀ - r) (t - c₀ + r))
  have hreal : (gaussianReal 0 (‖WithLp.toLp 2 w‖₊ ^ 2)).real (Set.Icc (t - c₀ - r) (t - c₀ + r)) ≤
      (√(2 * π * (‖WithLp.toLp 2 w‖₊ ^ 2 : ℝ≥0)))⁻¹ *
        volume.real (Set.Icc (t - c₀ - r) (t - c₀ + r)) := by
    rw [measureReal_def, measureReal_def]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_Icc_lt_top.ne)) hle).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  refine hreal.trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith), NNReal.coe_pow, coe_nnNorm,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  dsimp only [r]
  have h2pi : 2 / √(2 * π) = √(2 / π) := by
    calc 2 / √(2 * π) = √(2 ^ 2) / √(2 * π) := by rw [Real.sqrt_sq (by norm_num)]
      _ = √(2 ^ 2 / (2 * π)) := (Real.sqrt_div (by norm_num) (2 * π)).symm
      _ = √(2 / π) := by congr 1; field_simp
  calc (√(2 * π) * ‖WithLp.toLp 2 w‖)⁻¹ * (t - c₀ + ε * ‖WithLp.toLp 2 w‖ -
          (t - c₀ - ε * ‖WithLp.toLp 2 w‖))
      = (2 / √(2 * π)) * ε := by field_simp [hnorm_pos.ne']; ring
    _ = √(2 / π) * ε := by rw [h2pi]

-- Target B helpers & theorems
private noncomputable def multilinearToMvPoly {ι : Type*} [Fintype ι] (c : Finset ι → ℝ) :
    MvPolynomial ι ℝ :=
  ∑ S : Finset ι, MvPolynomial.C (c S) * ∏ i ∈ S, MvPolynomial.X i

private theorem eval_multilinearToMvPoly {ι : Type*} [Fintype ι] (c : Finset ι → ℝ) (y : ι → ℝ) :
    MvPolynomial.eval y (multilinearToMvPoly c) = multilinearEval c y := by
  simp only [multilinearToMvPoly, multilinearEval_def, map_sum, map_mul, map_prod,
    MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem totalDegree_sum_le {σ α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℝ)
    {k : ℕ} (hf : ∀ a ∈ s, (f a).totalDegree ≤ k) :
    (∑ a ∈ s, f a).totalDegree ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
      rw [Finset.sum_insert hat]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hf a (Finset.mem_insert_self a t))
          (ih fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private theorem totalDegree_prod_X_le {ι : Type*} (S : Finset ι) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial ι ℝ)).totalDegree ≤ #S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
      rw [Finset.prod_insert hit, Finset.card_insert_of_notMem hit]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_X]; omega)

private theorem totalDegree_multilinearToMvPoly_le {ι : Type*} [Fintype ι] {k : ℕ}
    {c : Finset ι → ℝ} (hc : ∀ S, k < #S → c S = 0) :
    (multilinearToMvPoly c).totalDegree ≤ k := by
  classical
  refine totalDegree_sum_le Finset.univ _ fun S _ => ?_
  by_cases hS : #S ≤ k
  · exact ((totalDegree_C_mul_le (c S) _).trans (totalDegree_prod_X_le S)).trans hS
  · rw [hc S (not_le.1 hS), map_zero, zero_mul, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le k

private theorem integral_multilinearEval_gaussian {ι : Type*} [Fintype ι]
    (c : Finset ι → ℝ) :
    ∫ y, multilinearEval c y ∂Measure.pi (fun _ : ι => gaussianReal 0 1) = c ∅ := by
  classical
  let γ := Measure.pi fun _ : ι => gaussianReal 0 1
  simp only [multilinearEval_def]
  rw [integral_finsetSum Finset.univ fun S _ => by
    have h1 := integrable_eval_pi_gaussianReal
      (MvPolynomial.C (c S) * ∏ i ∈ S, MvPolynomial.X i)
    simpa [map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X] using h1]
  rw [Finset.sum_eq_single ∅]
  · simp [probReal_univ]
  · intro S _ hSne
    rw [integral_const_mul]
    obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.1 hSne
    have hprod :
        ∫ y, ∏ i ∈ S, y i ∂γ = ∏ i : ι, ∫ t, (if i ∈ S then t else 1) ∂gaussianReal 0 1 := by
      have hpt (y : ι → ℝ) : ∏ i ∈ S, y i = ∏ i : ι, (if i ∈ S then y i else 1) := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
      simp_rw [hpt]
      exact integral_fintype_prod_eq_prod fun i t => if i ∈ S then t else 1
    rw [hprod, Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, integral_id_gaussianReal]),
      mul_zero]
  · intro h; exact absurd (Finset.mem_univ ∅) h

private theorem integral_sub_empty_sq_multilinearEval_gaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (c : Finset ι → ℝ) :
    ∫ y, (multilinearEval c y - c ∅) ^ 2 ∂Measure.pi (fun _ : ι => gaussianReal 0 1) =
      ∑ S with S ≠ ∅, c S ^ 2 := by
  let c' : Finset ι → ℝ := fun S => if S = ∅ then 0 else c S
  have heq (y : ι → ℝ) : multilinearEval c y - c ∅ = multilinearEval c' y := by
    simp only [multilinearEval_def, c']
    have hsplit : ∑ S : Finset ι, c S * ∏ i ∈ S, y i =
        c ∅ + ∑ S : Finset ι, (if S = ∅ then 0 else c S) * ∏ i ∈ S, y i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
      simp only [Finset.prod_empty, mul_one]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
      simp only [↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hS)]
    linarith
  simp_rw [heq]
  rw [integral_multilinearEval_sq_of_hasInvarianceMoments
    (fun _ : ι => gaussianReal 0 1) (fun _ => hasInvarianceMoments_gaussianReal) c']
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S = ∅ <;> simp [c', hS]

/-- **Carbery–Wright anticoncentration for multilinear forms**
([CarberyWright2001]; [O'Donnell, §11.6, p. 363][ODonnell2014]): if `c : Finset ι → ℝ` is supported
on sets of size at most `k ≥ 1` with positive variance `∑_{S ≠ ∅} c S ^ 2`, then for every `t : ℝ`
and `ε ≥ 0`, `Pr[|multilinearEval c G - t| ≤ ε √Var] ≤ 13 k² ε^(1 / k)` (with explicit prefactor
`13 k²` in place of `C k`). -/
theorem measureReal_pi_gaussianReal_abs_multilinearEval_sub_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k) {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) (hvar : 0 < ∑ S with S ≠ ∅, c S ^ 2) (t : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {y | |multilinearEval c y - t| ≤ ε * √(∑ S with S ≠ ∅, c S ^ 2)} ≤
      13 * (k : ℝ) ^ 2 * ε ^ (1 / (k : ℝ)) := by
  let p := multilinearToMvPoly c
  have hp (y : ι → ℝ) : MvPolynomial.eval y p = multilinearEval c y :=
    eval_multilinearToMvPoly c y
  have hmean : ∫ y, MvPolynomial.eval y p ∂Measure.pi (fun _ : ι => gaussianReal 0 1) = c ∅ := by
    simp_rw [hp]
    exact integral_multilinearEval_gaussian c
  have hvar_eq :
      ∫ y, (MvPolynomial.eval y p -
          ∫ z, MvPolynomial.eval z p ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2
        ∂Measure.pi (fun _ : ι => gaussianReal 0 1) = ∑ S with S ≠ ∅, c S ^ 2 := by
    rw [hmean]
    simp_rw [hp]
    exact integral_sub_empty_sq_multilinearEval_gaussian c
  have hmain := carberyWright_gaussian_anticoncentration hk p
    (totalDegree_multilinearToMvPoly_le hc) (hvar_eq ▸ hvar) t hε
  rw [hvar_eq] at hmain
  simpa only [hp] using hmain

private theorem measureReal_gaussian_multilinearEval_Ioc_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 1 ≤ k) {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) (hvar : ∑ S with S ≠ ∅, c S ^ 2 = 1) (a : ℝ)
    {η : ℝ} (hη : 0 < η) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).real {y | multilinearEval c y ≤ a + η} -
      (Measure.pi fun _ : ι => gaussianReal 0 1).real {y | multilinearEval c y ≤ a} ≤
        13 * (k : ℝ) ^ 2 * (η / 2) ^ (1 / (k : ℝ)) := by
  let γ := Measure.pi fun _ : ι => gaussianReal 0 1
  have hsub : {y | multilinearEval c y ≤ a + η} ⊆
      {y | multilinearEval c y ≤ a} ∪ {y | |multilinearEval c y - (a + η / 2)| ≤ η / 2} := by
    intro y hy
    by_cases hle : multilinearEval c y ≤ a
    · exact Or.inl hle
    · refine Or.inr ?_
      change |multilinearEval c y - (a + η / 2)| ≤ η / 2
      have hgt : a < multilinearEval c y := lt_of_not_ge hle
      have hy' : multilinearEval c y ≤ a + η := hy
      rw [abs_le]
      constructor <;> linarith
  have hu : γ.real {y | multilinearEval c y ≤ a + η} ≤
      γ.real {y | multilinearEval c y ≤ a} +
        γ.real {y | |multilinearEval c y - (a + η / 2)| ≤ η / 2} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hanti := measureReal_pi_gaussianReal_abs_multilinearEval_sub_le hk hc
    (by linarith) (a + η / 2) (ε := η / 2) (by positivity)
  rw [hvar, Real.sqrt_one, mul_one] at hanti
  linarith

private theorem invariance_eta_opt {k : ℕ} (hk : 1 ≤ k) {ε x : ℝ} (hεpos : 0 < ε)
    (hstep : ∀ η > 0, x ≤ 13 * (k : ℝ) ^ 2 * (η / 2) ^ (1 / (k : ℝ)) +
      (1250 / 3 : ℝ) * (k : ℝ) * 9 ^ k * ε / η ^ 4) :
    x ≤ 91 * (k : ℝ) ^ 2 * ε ^ (1 / (4 * (k : ℝ) + 1)) := by
  let A : ℝ := 13 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (-(1 / (k : ℝ)))
  let D : ℝ := (1250 / 3 : ℝ) * (k : ℝ) * 9 ^ k * ε
  have hA : 0 < A := by positivity
  have hD : 0 < D := by positivity
  have hkpos : (0 : ℝ) < k := by positivity
  have hden : (0 : ℝ) < 4 * (k : ℝ) + 1 := by positivity
  let η : ℝ := (D / A) ^ ((k : ℝ) / (4 * (k : ℝ) + 1))
  have hη : 0 < η := by positivity
  have h1sub : 1 - 1 / (4 * (k : ℝ) + 1) = 4 * (k : ℝ) / (4 * (k : ℝ) + 1) := by
    field_simp [hden.ne']
    ring
  have h2sub : 1 - 4 * (k : ℝ) / (4 * (k : ℝ) + 1) = 1 / (4 * (k : ℝ) + 1) := by
    field_simp [hden.ne']
    ring
  have hterm1 : 13 * (k : ℝ) ^ 2 * (η / 2) ^ (1 / (k : ℝ)) =
      A ^ (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * D ^ (1 / (4 * (k : ℝ) + 1)) := by
    rw [Real.div_rpow hη.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
      show 13 * (k : ℝ) ^ 2 * (η ^ (1 / (k : ℝ)) * (2 : ℝ) ^ (-(1 / (k : ℝ)))) =
        A * η ^ (1 / (k : ℝ)) by dsimp only [A]; ring]
    dsimp only [η]
    rw [← Real.rpow_mul (by positivity),
      show (k : ℝ) / (4 * (k : ℝ) + 1) * (1 / (k : ℝ)) = 1 / (4 * (k : ℝ) + 1) by
        field_simp [hkpos.ne', hden.ne'],
      Real.div_rpow hD.le hA.le, mul_div_left_comm,
      ← Real.rpow_one_sub' hA.le (by rw [h1sub]; positivity), h1sub, mul_comm]
  have hterm2 : D / η ^ 4 =
      A ^ (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * D ^ (1 / (4 * (k : ℝ) + 1)) := by
    rw [← Real.rpow_natCast η 4]
    dsimp only [η]
    rw [← Real.rpow_mul (by positivity),
      show (k : ℝ) / (4 * (k : ℝ) + 1) * ((4 : ℕ) : ℝ) = 4 * (k : ℝ) / (4 * (k : ℝ) + 1) by
        push_cast
        ring,
      Real.div_rpow hD.le hA.le, div_div_eq_mul_div, mul_comm D, mul_div_assoc,
      ← Real.rpow_one_sub' hD.le (by rw [h2sub]; positivity), h2sub]
  have hsum : x ≤ 2 * (A ^ (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * D ^ (1 / (4 * (k : ℝ) + 1))) := by
    have h := hstep η hη
    rw [hterm1] at h
    change x ≤ _ + D / η ^ 4 at h
    rw [hterm2] at h
    linarith
  have hA_exp : A ^ (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) =
      (13 * (k : ℝ) ^ 2) ^ (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) *
        (1 / 16 : ℝ) ^ (1 / (4 * (k : ℝ) + 1)) := by
    dsimp only [A]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
    congr 1
    have h16 : (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    rw [h16, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp [hkpos.ne', hden.ne']
  have hcomb : (1 / 16 : ℝ) ^ (1 / (4 * (k : ℝ) + 1)) *
      ((1250 / 3 : ℝ) * (k : ℝ) * 9 ^ k) ^ (1 / (4 * (k : ℝ) + 1)) =
      ((1250 / (3 * 16 : ℝ)) * (k : ℝ) * 9 ^ k) ^ (1 / (4 * (k : ℝ) + 1)) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    ring
  have hprod_eq : 2 * (A ^ (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) * D ^ (1 / (4 * (k : ℝ) + 1))) =
      (2 * (13 * (k : ℝ) ^ 2) ^ (4 * (k : ℝ) / (4 * (k : ℝ) + 1)) *
        ((1250 / (3 * 16 : ℝ)) * (k : ℝ) * 9 ^ k) ^ (1 / (4 * (k : ℝ) + 1))) *
        ε ^ (1 / (4 * (k : ℝ) + 1)) := by
    rw [hA_exp, show D ^ (1 / (4 * (k : ℝ) + 1)) =
      ((1250 / 3 : ℝ) * (k : ℝ) * 9 ^ k) ^ (1 / (4 * (k : ℝ) + 1)) * ε ^ (1 / (4 * (k : ℝ) + 1))
      from Real.mul_rpow (by positivity) hεpos.le, ← hcomb]
    ring
  rw [hprod_eq] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (targetB_const_le hk) (by positivity))

/-- **All-degree CDF invariance for multilinear forms**
[O'Donnell, §11.6, Theorem 11.71, p. 364, and §11.8, Exercise 11.45, p. 381][ODonnell2014]: if
`μ i` satisfy Hypothesis 11.65 (`HasInvarianceMoments`), `c` has degree at most `k ≥ 1`, unit
variance `∑_{S ≠ ∅} c S ^ 2 = 1`, and every influence at most `ε`, then for every `u : ℝ`,
`|Pr[multilinearEval c Z ≤ u] - Pr[multilinearEval c G ≤ u]| ≤ 91 k² ε^(1 / (4 k + 1))`.

Generalizes Theorem 11.71 (p. 364) from uniform bits to any Hypothesis 11.65 product law, with
explicit prefactor `91 k²` (from the `13 k²` Carbery–Wright prefactor) in place of `O(k)`. -/
theorem abs_measureReal_multilinearEval_le_sub_gaussian_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, HasInvarianceMoments (μ i)) {k : ℕ} (hk : 1 ≤ k) {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) (hvar : ∑ S with S ≠ ∅, c S ^ 2 = 1)
    {ε : ℝ} (hε : ∀ i, multilinearInfluence c i ≤ ε) (u : ℝ) :
    |(Measure.pi μ).real {z | multilinearEval c z ≤ u} -
      (Measure.pi fun _ : ι => gaussianReal 0 1).real {z | multilinearEval c z ≤ u}| ≤
      91 * (k : ℝ) ^ 2 * ε ^ (1 / (4 * (k : ℝ) + 1)) := by
  have hε0 : 0 ≤ ε := by
    have hne : (Finset.univ.filter fun S : Finset ι => S ≠ ∅).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.1 hempty, Finset.sum_empty] at hvar
      norm_num at hvar
    obtain ⟨S, hS⟩ := hne
    obtain ⟨i, _⟩ := Finset.ne_empty_iff_nonempty.1 (Finset.mem_filter.1 hS).2
    exact (multilinearInfluence_nonneg c i).trans (hε i)
  let γ := Measure.pi fun _ : ι => gaussianReal 0 1
  have hstep (η : ℝ) (hη : 0 < η) :
      |(Measure.pi μ).real {z | multilinearEval c z ≤ u} -
        γ.real {z | multilinearEval c z ≤ u}| ≤
        13 * (k : ℝ) ^ 2 * (η / 2) ^ (1 / (k : ℝ)) +
          (1250 / 3 : ℝ) * (k : ℝ) * 9 ^ k * ε / η ^ 4 := by
    have hup_levy := measureReal_le_le_add_div_pow_of_forall_contDiff (m := 4)
      (B := (k : ℝ) * 9 ^ k * ε / 12) (continuous_multilinearEval c).aemeasurable
      (continuous_multilinearEval c).aemeasurable (fun φ C hφ hC =>
        (abs_integral_comp_multilinearEval_sub_le_of_influence_le μ
          (fun _ : ι => gaussianReal 0 1) hμ (fun _ => hasInvarianceMoments_gaussianReal) hc
          hvar.le hε0 hε hφ hC).trans_eq (by ring)) u hη
    have hlo_levy := measureReal_le_le_add_div_pow_of_forall_contDiff (m := 4)
      (B := (k : ℝ) * 9 ^ k * ε / 12) (continuous_multilinearEval c).aemeasurable
      (continuous_multilinearEval c).aemeasurable (fun φ C hφ hC => by
        rw [abs_sub_comm]
        exact (abs_integral_comp_multilinearEval_sub_le_of_influence_le μ
          (fun _ : ι => gaussianReal 0 1) hμ (fun _ => hasInvarianceMoments_gaussianReal) hc
          hvar.le hε0 hε hφ hC).trans_eq (by ring)) (u - η) hη
    rw [sub_add_cancel] at hlo_levy
    have hconst : (2 : ℝ) ^ (4 - 1) * ((4 : ℕ) + 1 : ℝ) ^ 4 * ((k : ℝ) * 9 ^ k * ε / 12) / η ^ 4 =
        (1250 / 3 : ℝ) * (k : ℝ) * 9 ^ k * ε / η ^ 4 := by norm_num; ring
    rw [hconst] at hup_levy hlo_levy
    have hI1 := measureReal_gaussian_multilinearEval_Ioc_le hk hc hvar u hη
    have hI2 := measureReal_gaussian_multilinearEval_Ioc_le hk hc hvar (u - η) hη
    rw [sub_add_cancel] at hI2
    rw [abs_sub_le_iff]
    constructor <;> linarith
  rcases hε0.eq_or_lt with rfl | hεpos
  · rw [Real.zero_rpow (by positivity), mul_zero]
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds
      (show Filter.Tendsto (fun r : ℕ =>
          13 * (k : ℝ) ^ 2 * ((((r : ℝ) + 1)⁻¹) / 2) ^ (1 / (k : ℝ)))
          Filter.atTop (nhds 0) from ?_) fun r => by
        simpa using hstep (((r : ℝ) + 1)⁻¹) (by positivity)
    have h0 : Filter.Tendsto (fun r : ℕ => (((r : ℝ) + 1)⁻¹) / 2) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun r : ℕ => ((r : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h1.div_const 2
    have hr :=
      (Real.continuous_rpow_const (by positivity : 0 ≤ (1 : ℝ) / k)).continuousAt.tendsto.comp h0
    rw [Real.zero_rpow (by positivity)] at hr
    simpa using hr.const_mul (13 * (k : ℝ) ^ 2)
  · exact invariance_eta_opt hk hεpos hstep

end CarberyWrightMain

end ProbabilityTheory

namespace Cslib.BitString

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators

/-- **O'Donnell Theorem 11.71 (all degrees `k ≥ 1`, arbitrary positive variance)**
[O'Donnell, §11.6, Theorem 11.71, p. 364][ODonnell2014]: for `f : (ι → Bool) → ℝ` of degree at
most `k ≥ 1` with `Var[f] > 0` and every influence at most `ε`, the CDFs of `f(x)` on the
uniform Boolean cube and of its multilinear extension `f(G)` at independent standard Gaussians
satisfy `|Pr[f(x) ≤ u] - Pr[f(G) ≤ u]| ≤ 91 k² (ε / Var[f])^(1 / (4 k + 1))`.

Extends Theorem 11.71 (p. 364, which assumes `Var[f] = 1`) to arbitrary `0 < Var[f]` via
normalization, and yields explicit prefactor `91 k²` (from `13 k²` in
`measureReal_pi_gaussianReal_abs_multilinearEval_sub_le`) in place of `O(k)`. -/
theorem abs_dens_le_sub_measureReal_multilinearEval_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hf : totalDegree f ≤ k) (hvar : 0 < 𝔼 x, (f x - 𝔼 y, f y) ^ 2)
    {ε : ℝ} (hε : ∀ i, influence i f ≤ ε) (u : ℝ) :
    |(dens {x | f x ≤ u} : ℝ) -
        (Measure.pi fun _ : ι => gaussianReal 0 1).real
          {y | multilinearEval (fourierCoeff f) y ≤ u}| ≤
      91 * (k : ℝ) ^ 2 * (ε / (𝔼 x, (f x - 𝔼 y, f y) ^ 2)) ^ (1 / (4 * (k : ℝ) + 1)) := by
  let v : ℝ := 𝔼 x, (f x - 𝔼 y, f y) ^ 2
  let s : ℝ := √v
  have hs : 0 < s := Real.sqrt_pos.2 hvar
  have hsq : s ^ 2 = v := Real.sq_sqrt hvar.le
  let c' : Finset ι → ℝ := fun S => fourierCoeff f S / s
  have hc' : ∀ S, k < #S → c' S = 0 := fun S hS => by
    simp [c', totalDegree_le_iff_fourierCoeff_eq_zero.1 hf S hS]
  have hvar_sum : ∑ S with S ≠ ∅, fourierCoeff f S ^ 2 = v :=
    (expect_sub_expect_sq_eq_sum_fourierCoeff_sq f).symm
  have hvar' : ∑ S with S ≠ ∅, c' S ^ 2 = 1 := by
    have hvne : v ≠ 0 := hvar.ne'
    have hpt (S : Finset ι) : c' S ^ 2 = fourierCoeff f S ^ 2 / v := by
      dsimp only [c']; rw [div_pow, hsq]
    simp_rw [hpt, ← Finset.sum_div, hvar_sum, div_self hvne]
  have hε' : ∀ i, multilinearInfluence c' i ≤ ε / v := by
    intro i
    have hpt (S : Finset ι) : c' S ^ 2 = fourierCoeff f S ^ 2 / v := by
      dsimp only [c']; rw [div_pow, hsq]
    have hinf : multilinearInfluence c' i = influence i f / v := by
      rw [← multilinearInfluence_fourierCoeff f i]
      simp only [multilinearInfluence_def]
      simp_rw [hpt, ← Finset.sum_div]
    rw [hinf]
    exact div_le_div_of_nonneg_right (hε i) hvar.le
  have hscale (z : ι → ℝ) : multilinearEval c' z = multilinearEval (fourierCoeff f) z / s := by
    simp only [multilinearEval_def, c', div_mul_eq_mul_div, ← Finset.sum_div]
  have hset : {z : ι → ℝ | multilinearEval c' z ≤ u / s} =
      {z : ι → ℝ | multilinearEval (fourierCoeff f) z ≤ u} := by
    ext z
    simp only [Set.mem_ofPred_eq, hscale, div_le_div_iff_of_pos_right hs]
  have hmain := abs_measureReal_multilinearEval_le_sub_gaussian_le (fun _ : ι => rademacher)
    (fun _ => hasInvarianceMoments_rademacher) hk hc' hvar' hε' (u / s)
  rw [hset, measureReal_pi_rademacher_multilinearEval_le] at hmain
  exact hmain

/-- **Zero-variance CDF equality**: if `Var[f] = 0` on the Boolean cube, then `f` is
constant and its CDF on the cube equals the CDF of its Gaussian multilinear extension
at every threshold `u : ℝ`. -/
theorem abs_dens_le_sub_measureReal_multilinearEval_le_of_var_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ}
    (hvar : 𝔼 x, (f x - 𝔼 y, f y) ^ 2 = 0) (u : ℝ) :
    (dens {x | f x ≤ u} : ℝ) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).real
        {y | multilinearEval (fourierCoeff f) y ≤ u} := by
  rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq] at hvar
  have hcoeff0 : ∀ S : Finset ι, S ≠ ∅ → fourierCoeff f S = 0 := by
    intro S hS
    have hsq0 : fourierCoeff f S ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun T _ => sq_nonneg (fourierCoeff f T)).1 hvar S
        (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩)
    exact sq_eq_zero_iff.1 hsq0
  have heval (y : ι → ℝ) : multilinearEval (fourierCoeff f) y = fourierCoeff f ∅ := by
    rw [multilinearEval_def, Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS; simp [hcoeff0 S hS]
    · intro h; exact absurd (Finset.mem_univ ∅) h
  rw [← measureReal_pi_rademacher_multilinearEval_le]
  simp_rw [heval]
  by_cases h : fourierCoeff f ∅ ≤ u
  · have hset : {y : ι → ℝ | fourierCoeff f ∅ ≤ u} = Set.univ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact h
    rw [hset, probReal_univ, probReal_univ]
  · have hset : {y : ι → ℝ | fourierCoeff f ∅ ≤ u} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact h
    rw [hset, measureReal_empty, measureReal_empty]

end Cslib.BitString
