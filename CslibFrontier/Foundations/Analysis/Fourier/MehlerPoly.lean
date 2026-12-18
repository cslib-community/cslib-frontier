/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.BecknerTwoPoint
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import CslibFrontier.Foundations.BooleanAnalysis.CentralLimit
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.MeasureTheory.Measure.WeakConvergenceMoments
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Polynomial Mehler Kernel Contraction via the Rademacher CLT

This module proves the polynomial case of Beckner's Theorem 2 ([Beckner1975], eqs. `[7]`–`[8]`,
p. 638) via the central limit theorem applied to the tensorized complex two-point contraction
on the discrete Rademacher cube:

* **Mehler kernel and Hermite eigenfunctions** (`mehlerKernel`, `mehlerOp`, `mehlerOp_hermite`):
  for `ω = I * √(p - 1)` and standard Gaussian measure `stdGaussian = gaussianReal 0 1`, the
  Mehler kernel operator `mehlerOp ω` diagonalizes the probabilists' Hermite polynomials with
  `mehlerOp ω (fun y => (Polynomial.hermite m).eval y) x = ω ^ m * (Polynomial.hermite m).eval x`.
* **Rademacher cube contraction** (`rademacherKernel`, `eLpNorm_rademacherOp_le`): inductive
  application of Beckner's Lemma 1 (`eLpNorm_twoPointOp_le`) and Lemma 2
  (`eLpNorm_kernelOp_prod_le`) gives `‖T_ω^{(N)}‖_{L^p → L^q} ≤ 1` on `(Fin N → Bool)` with
  `T_ω^{(N)}(φ_{N,m}) = ω^m φ_{N,m}`.
* **Krawtchouk-to-Hermite CLT** (`eLpNorm_mehlerOp_poly_le`): uniform subgaussian moment bounds
  on normalized Rademacher sums transfer the cube contraction to Beckner's polynomial contraction
  `‖mehlerOp ω P‖_{L^q(stdGaussian)} ≤ ‖P‖_{L^p(stdGaussian)}` for `1 < p ≤ 2`. The continuous
  extension `mehlerCLM` and the `L^2` identification `eLpNorm_mehlerOp_le` live in
  `MehlerHermite`.

## Main results

* `Cslib.ForMathlib.Analysis.Fourier.mehlerOp_hermite` and `mehlerOp_hermite_sum`: Hermite
  polynomials are eigenfunctions of `mehlerOp (I * r)` for every `r : ℝ`.
* `Cslib.ForMathlib.Analysis.Fourier.eLpNorm_rademacherOp_le`: the discrete cube contraction
  `L^p(bernoulliPi N) → L^q(bernoulliPi N)` for `ω = i √(p - 1)`.
* `Cslib.ForMathlib.Analysis.Fourier.memLp_poly_stdGaussian`: polynomials lie in every
  `L^r(stdGaussian)`.
* `Cslib.ForMathlib.Analysis.Fourier.eLpNorm_mehlerOp_poly_le`: Beckner's Theorem 2 on
  polynomials.

## References

* [W. Beckner, *Inequalities in Fourier Analysis on $R^n$*][Beckner1975], Theorem 2,
  eqs. `[7]`–`[8]`, pp. 638–641.
-/

public section

namespace Cslib.ForMathlib.Analysis.Fourier

open MeasureTheory Complex Real ProbabilityTheory Filter Cslib.BitString
open scoped ENNReal Finset NNReal Polynomial Topology

/-! ### Standard Gaussian measure and the Mehler kernel operator -/

section MehlerKernel

/-- Standard real Gaussian probability measure `N(0, 1)`. -/
noncomputable def stdGaussian : Measure ℝ :=
  gaussianReal 0 1

instance : IsProbabilityMeasure stdGaussian :=
  by dsimp [stdGaussian]; infer_instance

/-- The Mehler kernel `K_ω(x, y)` ([Beckner1975], eq. `[7]`). -/
noncomputable def mehlerKernel (ω : ℂ) (x y : ℝ) : ℂ :=
  (1 - ω ^ 2) ^ (-(1 / 2 : ℂ)) *
    cexp (-(ω ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - 2 * ω * x * y) / (2 * (1 - ω ^ 2)))

/-- The Mehler kernel integral operator `T_ω f(x) = ∫ y, K_ω(x, y) f(y) dμ(y)` with respect to
`stdGaussian` ([Beckner1975], eq. `[7]`). -/
noncomputable def mehlerOp (ω : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  kernelOp stdGaussian (mehlerKernel ω) f x

/-- Unfolding lemma for `mehlerOp`. -/
theorem mehlerOp_apply (ω : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    mehlerOp ω f x = ∫ y, mehlerKernel ω x y * f y ∂stdGaussian := by
  rw [mehlerOp, kernelOp_apply]

/-- Completing the square for `mehlerKernel (I * r) x y * exp (-y^2 / 2)`. -/
private lemma mehlerKernel_mul_gaussian_eq (r x y : ℝ) :
    mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y) =
      ↑((√(2 * π) * √(1 + r ^ 2))⁻¹) *
        cexp (-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ) * (y : ℂ) ^ 2 +
          ((I * ↑r * ↑x / ((1 + r ^ 2 : ℝ) : ℂ)) * (y : ℂ)) +
          (-((I * ↑r) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ))))) := by
  have h1r : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have h1w : (1 - (I * (r : ℂ)) ^ 2 : ℂ) = ((1 + r ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [mul_pow, I_sq]; ring
  have hexp_half : (-(1 / 2 : ℂ)) = ↑(-(1 / 2 : ℝ)) := by norm_num
  have hcpow : (1 - (I * (r : ℂ)) ^ 2) ^ (-(1 / 2 : ℂ)) = ↑((√(1 + r ^ 2))⁻¹) := by
    rw [h1w, hexp_half, ← ofReal_cpow h1r.le, rpow_neg h1r.le, Real.sqrt_eq_rpow, one_div]
  have hpdf : gaussianPDFReal 0 1 y = (√(2 * π))⁻¹ * rexp (-y ^ 2 / 2) := by
    rw [gaussianPDFReal_def]; simp [NNReal.coe_one, mul_one]
  have hinv : (↑(√(1 + r ^ 2))⁻¹ : ℂ) * ↑(√(2 * π))⁻¹ = ↑((√(2 * π) * √(1 + r ^ 2))⁻¹) := by
    push_cast; rw [mul_inv, mul_comm]
  dsimp only [mehlerKernel]
  rw [hcpow, hpdf, Complex.ofReal_mul, Complex.ofReal_exp, mul_mul_mul_comm, hinv,
    ← Complex.exp_add]
  congr 2
  rw [h1w]
  have hne : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1r.ne'
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
  push_cast
  simp only [mul_pow, I_sq]
  field_simp
  ring

private lemma mehlerKernel_exponent_re (r x y : ℝ) :
    (-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ) * (y : ℂ) ^ 2 +
        ((I * (r : ℂ) * (x : ℂ) / ((1 + r ^ 2 : ℝ) : ℂ)) * (y : ℂ)) +
        (-((I * (r : ℂ)) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ))))).re =
      -(2 * (1 + r ^ 2))⁻¹ * y ^ 2 + r ^ 2 * x ^ 2 / (2 * (1 + r ^ 2)) := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hne_c : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1r.ne'
  have hmid : (I * (r : ℂ) * (x : ℂ) / ((1 + r ^ 2 : ℝ) : ℂ)) * (y : ℂ) =
      ((r * x * y / (1 + r ^ 2) : ℝ) : ℂ) * I := by
    push_cast; field_simp
  have htail : -((I * (r : ℂ)) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ))) =
      ((r ^ 2 * x ^ 2 / (2 * (1 + r ^ 2)) : ℝ) : ℂ) := by
    push_cast; field_simp; simp only [I_sq]; ring
  have hfront : (-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ) * (y : ℂ) ^ 2) =
      ((-(2 * (1 + r ^ 2))⁻¹ * y ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hmid, htail, hfront]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero]
  ring

private lemma norm_mehlerKernel_mul_gaussian (r x y : ℝ) :
    ‖mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)‖ =
      (√(2 * π) * √(1 + r ^ 2))⁻¹ *
        rexp (r ^ 2 * x ^ 2 / (2 * (1 + r ^ 2))) * rexp (-(2 * (1 + r ^ 2))⁻¹ * y ^ 2) := by
  rw [mehlerKernel_mul_gaussian_eq, Complex.norm_mul, Complex.norm_real, Complex.norm_exp,
    Real.norm_of_nonneg (by positivity), mehlerKernel_exponent_re,
    add_comm (-(2 * (1 + r ^ 2))⁻¹ * y ^ 2), Real.exp_add]
  ring

private lemma integrable_pow_mul_mehlerKernel_gaussian (r x : ℝ) (k : ℕ) :
    Integrable (fun y : ℝ => (y : ℂ) ^ k * (mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)))
      volume := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  have hc : 0 < (2 * (1 + r ^ 2))⁻¹ := by positivity
  have h0 : Integrable (fun y : ℝ => rexp (-(2 * (1 + r ^ 2))⁻¹ * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq hc
  have h2k : Integrable (fun y : ℝ => y ^ (2 * k) * rexp (-(2 * (1 + r ^ 2))⁻¹ * y ^ 2))
      volume := by
    have hk_pos : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
    refine (integrable_rpow_mul_exp_neg_mul_sq hc (s := ((2 * k : ℕ) : ℝ)) hk_pos).congr
      (Eventually.of_forall fun y => ?_)
    dsimp only; rw [Real.rpow_natCast]
  have hdom : Integrable (fun y : ℝ => (√(2 * π) * √(1 + r ^ 2))⁻¹ *
      rexp (r ^ 2 * x ^ 2 / (2 * (1 + r ^ 2))) *
        ((1 + y ^ (2 * k)) * rexp (-(2 * (1 + r ^ 2))⁻¹ * y ^ 2))) volume :=
    ((h0.add h2k).congr (Eventually.of_forall fun y => by simp [add_mul])).const_mul _
  refine hdom.mono' (by unfold mehlerKernel gaussianPDFReal; fun_prop) ?_
  filter_upwards with y
  rw [Complex.norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
    norm_mehlerKernel_mul_gaussian]
  have hpow_le : |y| ^ k ≤ 1 + y ^ (2 * k) := by
    rcases le_total |y| 1 with hle | hge
    · linarith [pow_le_one₀ (abs_nonneg y) hle (n := k), (even_two_mul k).pow_nonneg y]
    · have h1 := pow_le_pow_right₀ hge (by omega : k ≤ 2 * k)
      have h2 : |y| ^ (2 * k) = y ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
      linarith [h1, h2]
  have hpos1 : 0 ≤ (√(2 * π) * √(1 + r ^ 2))⁻¹ := by positivity
  have hpos2 : 0 ≤ rexp (r ^ 2 * x ^ 2 / (2 * (1 + r ^ 2))) := by positivity
  have hpos3 : 0 ≤ rexp (-(2 * (1 + r ^ 2))⁻¹ * y ^ 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hpos3)
    (mul_nonneg hpos1 hpos2)]

private lemma integrable_poly_mul_mehlerKernel_gaussian (r x : ℝ) (Q : ℂ[X]) :
    Integrable
      (fun y : ℝ => Q.eval (y : ℂ) * (mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)))
      volume := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      convert hp.add hq using 1
      ext y; simp [Polynomial.eval_add, add_mul]
  | monomial n a =>
      have h := (integrable_pow_mul_mehlerKernel_gaussian r x n).const_mul a
      refine h.congr (Eventually.of_forall fun y => ?_)
      simp [Polynomial.eval_monomial, mul_assoc]

/-- For `ω = I * r`, `mehlerOp ω 1 x = 1`. -/
theorem mehlerOp_one (r x : ℝ) :
    mehlerOp (I * ↑r) (fun _ => 1) x = 1 := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  rw [mehlerOp_apply, stdGaussian, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hcongr : (fun y : ℝ => gaussianPDFReal 0 1 y • (mehlerKernel (I * ↑r) x y * 1)) =
      fun y : ℝ => mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y) := by
    ext y; simp only [real_smul, mul_one]; ring
  rw [hcongr]
  simp_rw [mehlerKernel_mul_gaussian_eq, integral_const_mul]
  have hb : (-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ)).re < 0 := by
    rw [Complex.neg_re, ← Complex.ofReal_inv, Complex.ofReal_re]
    exact neg_lt_zero.mpr (by positivity)
  have hquad := integral_cexp_quadratic hb (I * ↑r * ↑x / ((1 + r ^ 2 : ℝ) : ℂ))
    (-((I * ↑r) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ))))
  rw [hquad]
  have hexp0 : -((I * ↑r) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ))) -
      (I * ↑r * ↑x / ((1 + r ^ 2 : ℝ) : ℂ)) ^ 2 /
        (4 * -((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ)) = 0 := by
    have hne : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1r.ne'
    push_cast; field_simp; simp only [I_sq]; ring
  have hhalf : (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) := by norm_num
  have hsqrt : (π / -(-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ))) ^ (1 / 2 : ℂ) =
      ↑(√(2 * π) * √(1 + r ^ 2)) := by
    rw [neg_neg, div_inv_eq_mul, hhalf, ← ofReal_mul,
      ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    congr 1
    rw [show π * (2 * (1 + r ^ 2)) = (2 * π) * (1 + r ^ 2) by ring,
      Real.sqrt_mul (by positivity)]
  rw [hexp0, Complex.exp_zero, mul_one, hsqrt]
  push_cast
  have hne : (√(2 * π) * √(1 + r ^ 2) : ℂ) ≠ 0 := by positivity
  exact inv_mul_cancel₀ hne

private lemma mehlerOp_eq_integral_volume (r x : ℝ) (f : ℝ → ℂ) :
    mehlerOp (I * ↑r) f x =
      ∫ y : ℝ, f y * (mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)) := by
  rw [mehlerOp_apply, stdGaussian, integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_congr_ae <| .of_forall fun y => by simp only [real_smul]; ring

private lemma mehlerOp_X_mul_eval (r x : ℝ) (Q : ℂ[X]) :
    mehlerOp (I * ↑r) (fun y => (Polynomial.X * Q).eval (y : ℂ)) x =
      (I * ↑r * ↑x) * mehlerOp (I * ↑r) (fun y => Q.eval (y : ℂ)) x +
        (1 - (I * ↑r) ^ 2) *
          mehlerOp (I * ↑r) (fun y => (Polynomial.derivative Q).eval (y : ℂ)) x := by
  have h1r : (1 - (I * (r : ℂ)) ^ 2 : ℂ) = ((1 + r ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, I_sq]
    ring
  have hne : ((1 + r ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
  set K : ℝ → ℂ := fun y => mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)
  set K' : ℝ → ℂ := fun y => -(((y : ℂ) - I * ↑r * ↑x) / ((1 + r ^ 2 : ℝ) : ℂ)) * K y
  have hK' (y : ℝ) : HasDerivAt K (K' y) y := by
    have hfn : K = fun t : ℝ => ↑((√(2 * π) * √(1 + r ^ 2))⁻¹) *
        cexp (-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ 2 +
          (I * ↑r * ↑x / ((1 + r ^ 2 : ℝ) : ℂ)) * (t : ℂ) +
          -((I * ↑r) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ)))) :=
      funext (mehlerKernel_mul_gaussian_eq r x)
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    rw [hfn]
    refine (((((hid.pow 2).const_mul _).add (hid.const_mul _)).add_const _).cexp.const_mul
      _).congr_deriv ?_
    simp only [K', K, mehlerKernel_mul_gaussian_eq r x y, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      Pi.add_apply, Pi.pow_apply]
    push_cast
    field_simp
    ring
  have hint_prod : Integrable (fun y : ℝ => Q.eval (y : ℂ) * K' y) volume :=
    (((integrable_poly_mul_mehlerKernel_gaussian r x (Polynomial.X * Q)).add
      ((integrable_poly_mul_mehlerKernel_gaussian r x Q).const_mul (-(I * ↑r * ↑x)))).div_const
      (-((1 + r ^ 2 : ℝ) : ℂ))).congr <| .of_forall fun y => by
        dsimp [K']
        rw [Polynomial.eval_mul, Polynomial.eval_X]
        ring
  have h_ibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ => by simpa using (Q.hasDerivAt (y : ℂ)).comp_ofReal) (fun y _ => hK' y) hint_prod
    (integrable_poly_mul_mehlerKernel_gaussian r x (Polynomial.derivative Q))
    (integrable_poly_mul_mehlerKernel_gaussian r x Q)
  rw [mehlerOp_eq_integral_volume, mehlerOp_eq_integral_volume, mehlerOp_eq_integral_volume]
  have h_pt (y : ℝ) : (Polynomial.X * Q).eval (y : ℂ) * K y =
      (I * ↑r * ↑x) * (Q.eval (y : ℂ) * K y) - (1 - (I * ↑r) ^ 2) * (Q.eval (y : ℂ) * K' y) := by
    simp only [K', h1r, Polynomial.eval_mul, Polynomial.eval_X]
    field_simp; ring
  simp_rw [show ∀ R : ℂ[X], (∫ y : ℝ, R.eval (y : ℂ) *
      (mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y))) =
      ∫ y : ℝ, R.eval (y : ℂ) * K y from fun _ => rfl, h_pt]
  rw [integral_sub ((integrable_poly_mul_mehlerKernel_gaussian r x Q).const_mul _)
    (hint_prod.const_mul _), integral_const_mul, integral_const_mul, h_ibp, mul_neg,
    sub_neg_eq_add]

/-- Additivity of `mehlerOp (I * ↑r)` on complex polynomials. -/
theorem mehlerOp_add_poly (r x : ℝ) (P Q : ℂ[X]) :
    mehlerOp (I * ↑r) (fun y => (P + Q).eval (y : ℂ)) x =
      mehlerOp (I * ↑r) (fun y => P.eval (y : ℂ)) x +
        mehlerOp (I * ↑r) (fun y => Q.eval (y : ℂ)) x := by
  simp_rw [mehlerOp_eq_integral_volume, Polynomial.eval_add, add_mul]
  exact integral_add (integrable_poly_mul_mehlerKernel_gaussian r x P)
    (integrable_poly_mul_mehlerKernel_gaussian r x Q)

/-- Complex scalar homogeneity of `mehlerOp (I * ↑r)` on polynomials. -/
theorem mehlerOp_smul_poly (r x : ℝ) (c : ℂ) (P : ℂ[X]) :
    mehlerOp (I * ↑r) (fun y => (c • P).eval (y : ℂ)) x =
      c * mehlerOp (I * ↑r) (fun y => P.eval (y : ℂ)) x := by
  simp_rw [mehlerOp_apply, Polynomial.eval_smul, smul_eq_mul, mul_left_comm _ c,
    integral_const_mul]

/-- **Hermite eigenfunctions of the Mehler operator**: for every `r : ℝ` and `m : ℕ`,
`mehlerOp (I * ↑r) (fun y => ↑((Polynomial.hermite m).eval y)) x =`
`(I * ↑r) ^ m * ↑((Polynomial.hermite m).eval x)`. -/
theorem mehlerOp_hermite (r x : ℝ) (m : ℕ) :
    mehlerOp (I * ↑r) (fun y => ((Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (y : ℂ)) x =
      (I * ↑r) ^ m * ((Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (x : ℂ) := by
  set H : ℕ → ℂ[X] := fun k => (Polynomial.hermite k).map (Int.castRingHom ℂ)
  change mehlerOp (I * ↑r) (fun y => (H m).eval (y : ℂ)) x = (I * ↑r) ^ m * (H m).eval (x : ℂ)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rcases m with _ | k
      · simp [H, Polynomial.hermite_zero, mehlerOp_one]
      · have hsucc :
            H (k + 1) = Polynomial.X * H k + (-1 : ℂ) • Polynomial.derivative (H k) := by
          simp [H, Polynomial.hermite_succ, sub_eq_add_neg, ← Polynomial.derivative_map]
        have hderiv : Polynomial.derivative (H k) = (k : ℂ) • H (k - 1) := by
          simp [H, Polynomial.derivative_map, Polynomial.derivative_hermite,
            Polynomial.smul_eq_C_mul]
        rw [hsucc, mehlerOp_add_poly, mehlerOp_smul_poly, mehlerOp_X_mul_eval,
          ih k (Nat.lt_succ_self k), hderiv, mehlerOp_smul_poly]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_smul,
          smul_eq_mul]
        rcases k with _ | j
        · simp [H]
        · rw [Nat.add_sub_cancel, ih j (by omega)]; push_cast; ring

/-- Every complex polynomial expands as a finite linear combination of complexified Hermite
polynomials. -/
theorem exists_hermite_coeff (P : ℂ[X]) :
    ∃ c : ℕ → ℂ, ∀ z : ℂ, P.eval z = ∑ m ∈ Finset.range (P.natDegree + 1),
      c m * ((Polynomial.hermite m).map (Int.castRingHom ℂ)).eval z := by
  suffices h : ∀ d : ℕ, ∀ P : ℂ[X], P.natDegree ≤ d →
      ∃ c : ℕ → ℂ, (∀ m, d < m → c m = 0) ∧
        ∀ z : ℂ, P.eval z = ∑ m ∈ Finset.range (d + 1),
          c m * ((Polynomial.hermite m).map (Int.castRingHom ℂ)).eval z by
    obtain ⟨c, _, hc⟩ := h P.natDegree P le_rfl
    exact ⟨c, hc⟩
  intro d
  induction d with
  | zero =>
      intro P hP
      refine ⟨fun m => if m = 0 then P.eval 0 else 0, fun m hm => by simp [hm.ne'], fun z => ?_⟩
      rw [Finset.sum_range_one, Polynomial.hermite_zero, eq_intCast, Int.cast_one,
        Polynomial.map_one, Polynomial.eval_one, mul_one]
      dsimp only
      split_ifs with h0
      · rw [Polynomial.eq_C_of_natDegree_le_zero hP]; simp only [Polynomial.eval_C]
      · exact absurd rfl h0
  | succ d ih =>
      intro P hP
      set H : ℕ → ℂ[X] := fun k => (Polynomial.hermite k).map (Int.castRingHom ℂ)
      have hH_monic (k : ℕ) : (H k).Monic := (Polynomial.hermite_monic k).map _
      have hH_deg (k : ℕ) : (H k).natDegree = k := by
        dsimp [H]; rw [(Polynomial.hermite_monic k).natDegree_map, Polynomial.natDegree_hermite]
      by_cases hdeg : P.natDegree ≤ d
      · obtain ⟨c, hcz, hc⟩ := ih P hdeg
        refine ⟨c, fun m hm => hcz m (Nat.lt_of_succ_lt hm), fun z => ?_⟩
        rw [Finset.sum_range_succ, hcz (d + 1) (Nat.lt_succ_self d), zero_mul, add_zero]
        exact hc z
      · have hPd : P.natDegree = d + 1 := by omega
        set a := P.leadingCoeff
        set Q := P - Polynomial.C a * H (d + 1)
        have hQ_deg : Q.natDegree ≤ d := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
          rw [show Q.coeff k = P.coeff k - (Polynomial.C a * H (d + 1)).coeff k from
            Polynomial.coeff_sub _ _ _, Polynomial.coeff_C_mul]
          rcases (by omega : k = d + 1 ∨ d + 1 < k) with rfl | hgt
          · have hHc : (H (d + 1)).coeff (d + 1) = 1 := by
              simpa [hH_deg (d + 1)] using (hH_monic (d + 1)).coeff_natDegree
            have hPc : P.coeff (d + 1) = a := hPd ▸ Polynomial.coeff_natDegree
            rw [hHc, hPc, mul_one, sub_self]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hH_deg]; exact hgt), mul_zero,
              sub_zero]
        obtain ⟨c, hcz, hc⟩ := ih Q hQ_deg
        refine ⟨Function.update c (d + 1) a, fun m hm => ?_, fun z => ?_⟩
        · rw [Function.update_of_ne hm.ne']; exact hcz m (Nat.lt_of_succ_lt hm)
        · rw [Finset.sum_range_succ, Function.update_self]
          have hsum : ∑ m ∈ Finset.range (d + 1), Function.update c (d + 1) a m * (H m).eval z =
              ∑ m ∈ Finset.range (d + 1), c m * (H m).eval z :=
            Finset.sum_congr rfl fun m hm => by
              rw [Function.update_of_ne (Finset.mem_range.1 hm).ne]
          rw [hsum, ← hc z]
          simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring

end MehlerKernel

/-! ### Rademacher cube contraction via Beckner's Lemmas 1 and 2 -/

section RademacherCube

/-- Product uniform Bernoulli probability measure on `Fin N → Bool`. -/
noncomputable def bernoulliPi (N : ℕ) : Measure (Fin N → Bool) :=
  Measure.pi fun _ => bernoulliMeasure

instance (N : ℕ) : IsProbabilityMeasure (bernoulliPi N) := by
  dsimp [bernoulliPi]; infer_instance

/-- Tensorized two-point kernel `∏ i, (1 + ω * signVal (x i) * signVal (y i))` on `Fin N → Bool`.
-/
noncomputable def rademacherKernel (ω : ℂ) (N : ℕ) (x y : Fin N → Bool) : ℂ :=
  ∏ i : Fin N, twoPointKernel ω (x i) (y i)

/-- Relation between Bochner integrals over `bernoulliPi N` and normalized sums. -/
theorem integral_bernoulliPi_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    ∀ (N : ℕ) (f : (Fin N → Bool) → E),
      ∫ x, f x ∂(bernoulliPi N) = (2 ^ N : ℝ)⁻¹ • ∑ x : Fin N → Bool, f x
  | 0, f => by
      have hf : f = fun _ => f default := funext fun x => congrArg f (Subsingleton.elim x default)
      conv_lhs => rw [hf]
      rw [integral_const, probReal_univ, one_smul]
      conv_rhs => rw [hf]
      simp
  | N + 1, f => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Bool) 0
      have he : MeasurePreserving e (bernoulliPi (N + 1)) (bernoulliMeasure.prod (bernoulliPi N)) :=
        measurePreserving_piFinSuccAbove (fun _ => bernoulliMeasure) 0
      rw [← he.symm.integral_comp', integral_prod _ Integrable.of_finite]
      simp_rw [integral_bernoulliMeasure, integral_bernoulliPi_eq_sum N]
      have hsum : ∑ x : Fin (N + 1) → Bool, f x =
          ∑ u : Fin N → Bool, (f (e.symm (false, u)) + f (e.symm (true, u))) := by
        rw [Fintype.sum_equiv e.toEquiv f (fun p => f (e.symm p)) (fun x => by simp),
          Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
        congr 1; ext u; rw [add_comm]
      rw [hsum, Finset.sum_add_distrib, pow_succ', mul_inv, ← smul_smul (2 : ℝ)⁻¹, smul_add]
      simp only [smul_add, smul_smul]

/-- Relation between real Bochner integrals over `bernoulliPi N` and `Finset.univ.expect`. -/
theorem integral_bernoulliPi_eq_expect (N : ℕ) (f : (Fin N → Bool) → ℝ) :
    ∫ x, f x ∂(bernoulliPi N) = Finset.univ.expect f := by
  rw [integral_bernoulliPi_eq_sum, Finset.expect_univ]
  simp [Finset.card_univ, NNRat.smul_def]

/-- Factoring product integrals over `bernoulliPi N`. -/
theorem integral_bernoulliPi_prod :
    ∀ (N : ℕ) (g : Fin N → Bool → ℂ),
      ∫ y, (∏ i : Fin N, g i (y i)) ∂(bernoulliPi N) =
        ∏ i : Fin N, ∫ b, g i b ∂bernoulliMeasure
  | 0, _ => by simp
  | N + 1, g => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Bool) 0
      have he : MeasurePreserving e (bernoulliPi (N + 1)) (bernoulliMeasure.prod (bernoulliPi N)) :=
        measurePreserving_piFinSuccAbove (fun _ => bernoulliMeasure) 0
      rw [← he.symm.integral_comp']
      have hfn : (fun p : Bool × (Fin N → Bool) => ∏ i : Fin (N + 1), g i ((e.symm p) i)) =
          fun p => g 0 p.1 * ∏ j : Fin N, g j.succ (p.2 j) := by
        ext ⟨b, u⟩
        rw [Fin.prod_univ_succ]
        rfl
      rw [hfn, integral_prod_mul (μ := bernoulliMeasure) (ν := bernoulliPi N) (g 0)
        (fun u => ∏ j : Fin N, g j.succ (u j)), integral_bernoulliPi_prod N (fun j => g j.succ),
        Fin.prod_univ_succ]

/-- **Rademacher cube contraction**: for `1 < p ≤ 2` with Hölder conjugate `q` and
`ω = I * √(p - 1)`, `kernelOp (bernoulliPi N) (rademacherKernel ω N)` maps `L^p` to `L^q` with
norm at most `1`. -/
theorem eLpNorm_rademacherOp_le {p q : ℝ} (hpq : Real.HolderConjugate p q) (hp2 : p ≤ 2)
    (N : ℕ) (f : (Fin N → Bool) → ℂ) :
    eLpNorm (kernelOp (bernoulliPi N) (rademacherKernel (I * ↑(√(p - 1))) N) f)
        (ENNReal.ofReal q) (bernoulliPi N) ≤
      eLpNorm f (ENNReal.ofReal p) (bernoulliPi N) := by
  have hpq_le : p ≤ q := hp2.trans (by nlinarith [hpq.mul_eq_add, hpq.lt])
  set ω : ℂ := I * ↑(√(p - 1))
  induction N with
  | zero =>
      have hf : f = fun _ => f default := funext fun x => congrArg f (Subsingleton.elim x default)
      have hT : kernelOp (bernoulliPi 0) (rademacherKernel ω 0) f = fun _ => f default := by
        ext; rw [kernelOp_apply]; simp_rw [rademacherKernel, Finset.univ_eq_empty,
          Finset.prod_empty, one_mul, Unique.eq_default]; simp
      rw [hT, eLpNorm_const _ (ENNReal.ofReal_pos.2 hpq.symm.pos).ne'
        (IsProbabilityMeasure.ne_zero _)]
      conv_rhs => rw [hf]
      rw [eLpNorm_const _ (ENNReal.ofReal_pos.2 hpq.pos).ne' (IsProbabilityMeasure.ne_zero _)]
      simp
  | succ N ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Bool) 0
      have he : MeasurePreserving e (bernoulliPi (N + 1))
          (bernoulliMeasure.prod (bernoulliPi N)) :=
        measurePreserving_piFinSuccAbove (fun _ => bernoulliMeasure) 0
      let Kp := fun (a b : Bool × (Fin N → Bool)) =>
        twoPointKernel ω a.1 b.1 * rademacherKernel ω N a.2 b.2
      have hT : kernelOp (bernoulliPi (N + 1)) (rademacherKernel ω (N + 1)) f =
          kernelOp (bernoulliMeasure.prod (bernoulliPi N)) Kp (f ∘ e.symm) ∘ e := by
        ext x
        rw [Function.comp_apply, kernelOp_apply, ← he.symm.integral_comp', kernelOp_apply]
        refine integral_congr_ae <| .of_forall fun ⟨b, u⟩ => ?_
        simp [Kp, rademacherKernel, Fin.prod_univ_succ, e, Fin.tail]
      rw [hT, eLpNorm_comp_measurePreserving Measurable.of_discrete.aestronglyMeasurable he,
        ← eLpNorm_comp_measurePreserving Measurable.of_discrete.aestronglyMeasurable he.symm]
      simpa using eLpNorm_kernelOp_prod_le hpq.pos hpq_le (C₁ := 1) (C₂ := 1)
        Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
        (fun g₁ _ => by simpa [ω] using eLpNorm_twoPointOp_le hpq hp2 g₁)
        (fun g₂ _ => by simpa using ih g₂)
        Measurable.of_discrete.aestronglyMeasurable (.of_forall fun _ => Integrable.of_finite)
        (.of_forall fun _ => Integrable.of_finite) (.of_forall fun _ => Integrable.of_finite)

end RademacherCube

/-! ### Krawtchouk polynomials and their Hermite limit -/

section RademacherKrawtchouk

private def elemSymm (N m : ℕ) (x : Fin N → Bool) : ℝ :=
  ∑ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), ∏ i ∈ s, signVal (x i)

private noncomputable def normSymm (N m : ℕ) (x : Fin N → Bool) : ℝ :=
  (m.factorial : ℝ) * (√(N : ℝ))⁻¹ ^ m * elemSymm N m x

private noncomputable def normRadSum (N : ℕ) (x : Fin N → Bool) : ℝ :=
  (√(N : ℝ))⁻¹ * ∑ i : Fin N, signVal (x i)

private lemma rademacherOp_elemSymm (ω : ℂ) (N m : ℕ) (x : Fin N → Bool) :
    kernelOp (bernoulliPi N) (rademacherKernel ω N) (fun y => (elemSymm N m y : ℂ)) x =
      ω ^ m * (elemSymm N m x : ℂ) := by
  have hfac (i : Fin N) (c : Bool) :
      (∫ b, twoPointKernel ω (x i) b * (if c then (signVal b : ℂ) else 1) ∂bernoulliMeasure) =
        if c then ω * (signVal (x i) : ℂ) else 1 := by
    cases c <;> cases x i <;>
      simp [integral_bernoulliMeasure, twoPointKernel_apply, signVal] <;> ring
  rw [kernelOp_apply]
  have hpush (y : Fin N → Bool) :
      rademacherKernel ω N x y * (elemSymm N m y : ℂ) =
        ∑ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
          ∏ i : Fin N, twoPointKernel ω (x i) (y i) *
            if decide (i ∈ s) then (signVal (y i) : ℂ) else 1 := by
    simp only [elemSymm, Complex.ofReal_sum, Complex.ofReal_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib, rademacherKernel]
    simp [Finset.prod_ite_mem]
  simp_rw [hpush]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite), elemSymm, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [integral_bernoulliPi_prod N (fun i b => twoPointKernel ω (x i) b *
    if decide (i ∈ s) then (signVal b : ℂ) else 1)]
  simp_rw [hfac]
  simp only [decide_eq_true_eq, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hs).2,
    Complex.ofReal_prod]

private lemma rademacherOp_normSymm (ω : ℂ) (N m : ℕ) (x : Fin N → Bool) :
    kernelOp (bernoulliPi N) (rademacherKernel ω N) (fun y => (normSymm N m y : ℂ)) x =
      ω ^ m * (normSymm N m x : ℂ) := by
  have hconst : kernelOp (bernoulliPi N) (rademacherKernel ω N)
      (fun y => (normSymm N m y : ℂ)) x =
      ↑((m.factorial : ℝ) * (√(N : ℝ))⁻¹ ^ m) *
        kernelOp (bernoulliPi N) (rademacherKernel ω N) (fun y => (elemSymm N m y : ℂ)) x := by
    simp_rw [kernelOp_apply, normSymm, Complex.ofReal_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae <| .of_forall fun y => by ring
  rw [hconst, rademacherOp_elemSymm]
  simp only [normSymm, Complex.ofReal_mul]; ring

private lemma sum_signVal_mul_elemSymm_split (N m : ℕ) (x : Fin N → Bool) :
    (∑ i : Fin N, ∑ s ∈ (Finset.powersetCard m Finset.univ).filter (fun s => i ∉ s),
        signVal (x i) * ∏ j ∈ s, signVal (x j)) = (m + 1 : ℝ) * elemSymm N (m + 1) x := by
  simp_rw [Finset.sum_filter, ← Finset.sum_product']
  have hrhs : ∀ t ∈ Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin N)),
      (m + 1 : ℝ) * ∏ j ∈ t, signVal (x j) = ∑ _i ∈ t, ∏ j ∈ t, signVal (x j) := fun t ht => by
    rw [Finset.sum_const, (Finset.mem_powersetCard.1 ht).2, nsmul_eq_mul]; norm_cast
  rw [← Finset.sum_filter, elemSymm, Finset.mul_sum, Finset.sum_congr rfl hrhs,
    Finset.sum_sigma' (Finset.powersetCard (m + 1) Finset.univ)
      (fun t => t) (fun t _ => ∏ j ∈ t, signVal (x j))]
  refine Finset.sum_nbij' (fun p => ⟨insert p.1 p.2, p.1⟩) (fun q => (q.2, q.1.erase q.2))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, s⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_powersetCard,
      true_and, Finset.mem_sigma, Finset.subset_univ, Finset.mem_insert_self, and_true] at h ⊢
    rw [Finset.card_insert_of_notMem h.2, h.1]
  · rintro ⟨t, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.notMem_erase] at h ⊢
    simp [Finset.card_erase_of_mem h.2, h.1]
  · rintro ⟨i, s⟩ h; ext <;> simp [(Finset.mem_filter.1 h).2]
  · rintro ⟨t, i⟩ h; ext1 <;> simp [(Finset.mem_sigma.1 h).2]
  · rintro ⟨i, s⟩ h
    dsimp only
    exact (Finset.prod_insert (f := fun j => signVal (x j)) (Finset.mem_filter.1 h).2).symm

private lemma sum_signVal_mul_elemSymm_mem (N k : ℕ) (x : Fin N → Bool) :
    (∑ i : Fin N, ∑ s ∈ (Finset.powersetCard (k + 1) Finset.univ).filter (fun s => i ∈ s),
        signVal (x i) * ∏ j ∈ s, signVal (x j)) = ((N - k : ℕ) : ℝ) * elemSymm N k x := by
  simp_rw [Finset.sum_filter, ← Finset.sum_product']
  have hrhs : ∀ t ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
      ((N - k : ℕ) : ℝ) * ∏ j ∈ t, signVal (x j) = ∑ _i ∈ tᶜ, ∏ j ∈ t, signVal (x j) :=
    fun t ht => by
      rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin,
        (Finset.mem_powersetCard.1 ht).2, nsmul_eq_mul]
  rw [← Finset.sum_filter, elemSymm, Finset.mul_sum, Finset.sum_congr rfl hrhs,
    Finset.sum_sigma' (Finset.powersetCard k Finset.univ)
      (fun t => tᶜ) (fun t _ => ∏ j ∈ t, signVal (x j))]
  refine Finset.sum_nbij' (fun p => ⟨p.2.erase p.1, p.1⟩) (fun q => (q.2, insert q.2 q.1))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, s⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_powersetCard,
      true_and, Finset.mem_sigma, Finset.subset_univ, Finset.mem_compl, Finset.notMem_erase,
      not_false_eq_true, and_true] at h ⊢
    rw [Finset.card_erase_of_mem h.2, h.1, Nat.add_sub_cancel]
  · rintro ⟨t, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      Finset.mem_insert_self, and_true] at h ⊢
    rw [Finset.card_insert_of_notMem h.2, h.1]
  · rintro ⟨i, s⟩ h; ext <;> simp [(Finset.mem_filter.1 h).2]
  · rintro ⟨t, i⟩ h; ext1 <;> simp [Finset.mem_compl.1 (Finset.mem_sigma.1 h).2]
  · rintro ⟨i, s⟩ h
    have hi : i ∈ s := (Finset.mem_filter.1 h).2
    dsimp only
    rw [← Finset.mul_prod_erase s _ hi, ← mul_assoc,
      show signVal (x i) * signVal (x i) = 1 by cases x i <;> simp [signVal], one_mul]

private noncomputable def krawPoly (N : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X
  | m + 2 => Polynomial.X * krawPoly N (m + 1) -
      Polynomial.C (((m + 1 : ℕ) : ℝ) * (1 - (m : ℝ) / N)) * krawPoly N m

private lemma eval_krawPoly_normRadSum {N : ℕ} (hN : 1 ≤ N) (x : Fin N → Bool) :
    ∀ m : ℕ, (krawPoly N m).eval (normRadSum N x) = normSymm N m x
  | 0 => by simp [krawPoly, normSymm, elemSymm]
  | 1 => by simp [krawPoly, normSymm, normRadSum, elemSymm, Finset.powersetCard_one]
  | k + 2 => by
      have ih1 := eval_krawPoly_normRadSum hN x (k + 1)
      have ih0 := eval_krawPoly_normRadSum hN x k
      simp only [krawPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, ih1, ih0, sub_eq_iff_eq_add]
      rcases le_or_gt k N with hkN | hgt
      · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have hsplit : (∑ i : Fin N, signVal (x i)) * elemSymm N (k + 1) x =
            ((N - k : ℕ) : ℝ) * elemSymm N k x + (k + 2 : ℝ) * elemSymm N (k + 2) x := by
          rw [elemSymm, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          have hs (i : Fin N) := (Finset.sum_filter_add_sum_filter_not
            (Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin N))) (fun s => i ∈ s)
            (fun s => signVal (x i) * ∏ j ∈ s, signVal (x j))).symm
          simp_rw [hs, Finset.sum_add_distrib, sum_signVal_mul_elemSymm_mem,
            sum_signVal_mul_elemSymm_split]
          push_cast; ring
        have hmul : normRadSum N x * normSymm N (k + 1) x =
            ((k + 1).factorial : ℝ) * (√(N : ℝ))⁻¹ ^ (k + 2) *
              ((∑ i : Fin N, signVal (x i)) * elemSymm N (k + 1) x) := by
          simp only [normRadSum, normSymm]; ring
        rw [hmul, hsplit, Nat.cast_sub hkN]
        simp only [normSymm, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp
        rw [Real.sq_sqrt (Nat.cast_nonneg N)]
        ring
      · have hz (m : ℕ) (hm : N < m) : elemSymm N m x = 0 := by
          rw [elemSymm, Finset.powersetCard_eq_empty.2 (by simpa), Finset.sum_empty]
        simp [normSymm, hz k hgt, hz (k + 1) (by omega), hz (k + 2) (by omega)]

private lemma krawPoly_natDegree_le (N : ℕ) : ∀ m : ℕ, (krawPoly N m).natDegree ≤ m
  | 0 => by simp [krawPoly]
  | 1 => by simp [krawPoly]
  | m + 2 => by
      have ih1 := krawPoly_natDegree_le N (m + 1)
      have ih0 := krawPoly_natDegree_le N m
      dsimp only [krawPoly]
      compute_degree
      omega

private lemma krawPoly_coeff_tendsto :
    ∀ (m k : ℕ), Tendsto (fun N : ℕ => (krawPoly N m).coeff k) atTop
      (𝓝 (((Polynomial.hermite m).map (Int.castRingHom ℝ)).coeff k))
  | 0, k => by simp [krawPoly, Polynomial.hermite_zero]
  | 1, k => by
      have h1 : (Polynomial.hermite 1).map (Int.castRingHom ℝ) = Polynomial.X := by
        rw [Polynomial.hermite_succ, Polynomial.hermite_zero]; simp
      rw [h1]; simp [krawPoly]
  | m + 2, k => by
      have hH : (Polynomial.hermite (m + 2)).map (Int.castRingHom ℝ) =
          Polynomial.X * (Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ) -
            Polynomial.C ((m + 1 : ℕ) : ℝ) *
              (Polynomial.hermite m).map (Int.castRingHom ℝ) := by
        rw [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
          Polynomial.derivative_hermite,
          Polynomial.map_mul, Nat.add_sub_cancel]
        simp
      rw [hH]
      have hc (N : ℕ) : (krawPoly N (m + 2)).coeff k =
          (Polynomial.X * krawPoly N (m + 1)).coeff k -
            (((m + 1 : ℕ) : ℝ) * (1 - (m : ℝ) / N)) * (krawPoly N m).coeff k := by
        simp only [krawPoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      simp_rw [hc, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Nat.cast_add, Nat.cast_one]
      have ht_coeff : Tendsto (fun N : ℕ => (((m : ℝ) + 1) * (1 - (m : ℝ) / N))) atTop
          (𝓝 (((m : ℝ) + 1) * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
      rw [sub_zero, mul_one] at ht_coeff
      have hx : Tendsto (fun N : ℕ => (Polynomial.X * krawPoly N (m + 1)).coeff k) atTop
          (𝓝 ((Polynomial.X * (Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ)).coeff k)) := by
        cases k with
        | zero => simp
        | succ k' =>
            simp only [Polynomial.coeff_X_mul]
            exact krawPoly_coeff_tendsto (m + 1) k'
      exact hx.sub (ht_coeff.mul (krawPoly_coeff_tendsto m k))

private noncomputable def krawApprox (d : ℕ) (c : ℕ → ℂ) (N : ℕ) : ℂ[X] :=
  ∑ m ∈ Finset.range (d + 1), Polynomial.C (c m) * (krawPoly N m).map Complex.ofRealHom

private lemma rademacherOp_krawApprox (ω : ℂ) (d : ℕ) (c : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Bool) :
    kernelOp (bernoulliPi N) (rademacherKernel ω N)
        (fun y => (krawApprox d c N).eval (normRadSum N y : ℂ)) x =
      (krawApprox d (fun m => ω ^ m * c m) N).eval (normRadSum N x : ℂ) := by
  have heval (a : ℕ → ℂ) (y : Fin N → Bool) :
      (krawApprox d a N).eval (normRadSum N y : ℂ) =
        ∑ m ∈ Finset.range (d + 1), a m * (normSymm N m y : ℂ) := by
    simp only [krawApprox, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      show (normRadSum N y : ℂ) = Complex.ofRealHom (normRadSum N y) from rfl,
      Polynomial.eval_map_apply, eval_krawPoly_normRadSum hN]
    rfl
  simp_rw [heval, kernelOp_apply, Finset.mul_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hcm : (fun y => rademacherKernel ω N x y * (c m * (normSymm N m y : ℂ))) =
      fun y => c m * (rademacherKernel ω N x y * (normSymm N m y : ℂ)) := by
    ext y; ring
  rw [hcm, integral_const_mul, ← kernelOp_apply, rademacherOp_normSymm]; ring

private lemma krawApprox_natDegree_le (d : ℕ) (c : ℕ → ℂ) (N : ℕ) :
    (krawApprox d c N).natDegree ≤ d := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_map_le).trans ((krawPoly_natDegree_le N m).trans
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)))

private lemma krawApprox_coeff_tendsto (d : ℕ) (c : ℕ → ℂ) (k : ℕ) :
    Tendsto (fun N : ℕ => (krawApprox d c N).coeff k) atTop
      (𝓝 ((∑ m ∈ Finset.range (d + 1),
        Polynomial.C (c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)).coeff k)) := by
  simp only [krawApprox, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_map]
  refine tendsto_finsetSum _ fun m _ => tendsto_const_nhds.mul ?_
  have hmap : (Int.castRingHom ℂ) ((Polynomial.hermite m).coeff k) =
      (((Polynomial.hermite m).map (Int.castRingHom ℝ)).coeff k : ℂ) := by
    simp [Polynomial.coeff_map]
  rw [hmap]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (krawPoly_coeff_tendsto m k)

end RademacherKrawtchouk

/-! ### Central limit theorem on polynomials and Beckner's Theorem 2 on polynomials -/

section GaussianCLT

private lemma integral_bernoulliPi_prod_real (N : ℕ) (g : Fin N → Bool → ℝ) :
    ∫ y, (∏ i : Fin N, g i (y i)) ∂(bernoulliPi N) =
      ∏ i : Fin N, ∫ b, g i b ∂bernoulliMeasure := by
  apply Complex.ofReal_injective
  have hL : (↑(∫ y, (∏ i : Fin N, g i (y i)) ∂(bernoulliPi N)) : ℂ) =
      ∫ y, ∏ i : Fin N, (g i (y i) : ℂ) ∂(bernoulliPi N) := by
    change Complex.ofRealCLM (∫ y, (∏ i : Fin N, g i (y i)) ∂(bernoulliPi N)) = _
    rw [← Complex.ofRealCLM.integral_comp_comm Integrable.of_finite]
    simp [Complex.ofReal_prod]
  have hR : (↑(∏ i : Fin N, ∫ b, g i b ∂bernoulliMeasure) : ℂ) =
      ∏ i : Fin N, ∫ b, (g i b : ℂ) ∂bernoulliMeasure := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    change Complex.ofRealCLM (∫ b, g i b ∂bernoulliMeasure) = _
    rw [← Complex.ofRealCLM.integral_comp_comm Integrable.of_finite]
    rfl
  rw [hL, hR]
  exact integral_bernoulliPi_prod N (fun i b => (g i b : ℂ))

private lemma expect_exp_mul_normRadSum_le (s : ℝ) :
    ∀ N : ℕ, Finset.univ.expect (fun x : Fin N → Bool => Real.exp (s * normRadSum N x)) ≤
      Real.exp (s ^ 2 / 2)
  | 0 => by
      have h0 (x : Fin 0 → Bool) : normRadSum 0 x = 0 := by simp [normRadSum]
      simp_rw [h0, mul_zero, Real.exp_zero, Finset.expect_const Finset.univ_nonempty]
      exact Real.one_le_exp (by positivity)
  | n + 1 => by
      rw [← integral_bernoulliPi_eq_expect]
      have hprod (x : Fin (n + 1) → Bool) :
          Real.exp (s * normRadSum (n + 1) x) =
            ∏ i : Fin (n + 1), Real.exp (s * (√(n + 1 : ℝ))⁻¹ * signVal (x i)) := by
        simp only [normRadSum, Finset.mul_sum, Real.exp_sum, Nat.cast_add, Nat.cast_one]
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; ring
      simp_rw [hprod]
      rw [integral_bernoulliPi_prod_real (n + 1)
        (fun _ b => Real.exp (s * (√(n + 1 : ℝ))⁻¹ * signVal b))]
      have hfac (i : Fin (n + 1)) :
          ∫ b, Real.exp (s * (√(n + 1 : ℝ))⁻¹ * signVal b) ∂bernoulliMeasure ≤
            Real.exp ((s * (√(n + 1 : ℝ))⁻¹) ^ 2 / 2) := by
        rw [integral_bernoulliMeasure, show signVal false = 1 from by simp [signVal],
          show signVal true = -1 from by simp [signVal], mul_one, mul_neg_one,
          smul_eq_mul, mul_comm (2 : ℝ)⁻¹, ← div_eq_mul_inv, ← Real.cosh_eq]
        exact Real.cosh_le_exp_half_sq _
      have hple : (∏ i : Fin (n + 1),
            ∫ b, Real.exp (s * (√(n + 1 : ℝ))⁻¹ * signVal b) ∂bernoulliMeasure) ≤
          ∏ _i : Fin (n + 1), Real.exp ((s * (√(n + 1 : ℝ))⁻¹) ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
          fun i _ => hfac i
      refine hple.trans_eq ?_
      rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nsmul, nsmul_eq_mul]
      congr 1
      have hnpos : (n + 1 : ℝ) ≠ 0 := by positivity
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      push_cast; field_simp

private lemma expect_normRadSum_pow_le (M N : ℕ) :
    Finset.univ.expect (fun x : Fin N → Bool => normRadSum N x ^ (2 * M)) ≤
      2 * ((2 * M).factorial : ℝ) * Real.exp (1 / 2) := by
  have hpt (x : Fin N → Bool) :
      normRadSum N x ^ (2 * M) ≤
        ((2 * M).factorial : ℝ) *
          (Real.exp (1 * normRadSum N x) + Real.exp ((-1) * normRadSum N x)) := by
    have heven : normRadSum N x ^ (2 * M) = |normRadSum N x| ^ (2 * M) := by
      rw [pow_mul, ← sq_abs, ← pow_mul]
    have hfac := Real.pow_div_factorial_le_exp |normRadSum N x| (abs_nonneg _) (2 * M)
    have hpos : (0 : ℝ) < ((2 * M).factorial : ℝ) := by positivity
    have hexp_abs : Real.exp |normRadSum N x| ≤
        Real.exp (1 * normRadSum N x) + Real.exp ((-1) * normRadSum N x) := by
      rcases le_total 0 (normRadSum N x) with hu | hu
      · rw [abs_of_nonneg hu, one_mul]; linarith [Real.exp_pos ((-1) * normRadSum N x)]
      · rw [abs_of_nonpos hu, neg_one_mul]; linarith [Real.exp_pos (1 * normRadSum N x)]
    calc
      normRadSum N x ^ (2 * M) = ((2 * M).factorial : ℝ) *
          (|normRadSum N x| ^ (2 * M) / ((2 * M).factorial : ℝ)) := by
        rw [heven]; field_simp
      _ ≤ ((2 * M).factorial : ℝ) *
            (Real.exp (1 * normRadSum N x) + Real.exp ((-1) * normRadSum N x)) :=
        mul_le_mul_of_nonneg_left (hfac.trans hexp_abs) hpos.le
  rw [← integral_bernoulliPi_eq_expect]
  have hint := integral_mono (μ := bernoulliPi N) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite] at hint
  simp_rw [integral_bernoulliPi_eq_expect] at hint ⊢
  simp only [one_mul, neg_one_mul] at hint
  have h1 := expect_exp_mul_normRadSum_le 1 N
  have h2 := expect_exp_mul_normRadSum_le (-1) N
  norm_num at h1 h2
  nlinarith [show (0 : ℝ) ≤ ((2 * M).factorial : ℝ) by positivity]

private lemma integrable_gaussianReal_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {g : ℝ → E} :
    Integrable g (gaussianReal μ v) ↔
      Integrable (fun x => gaussianPDFReal μ v x • g x) volume := by
  simp [gaussianReal, hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]

private lemma integrable_pow_two_stdGaussian (k : ℕ) :
    Integrable (fun z : ℝ => z ^ (2 * k)) stdGaussian := by
  rw [stdGaussian, integrable_gaussianReal_iff one_ne_zero]
  have hk : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
  have hbase := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2⁻¹)
    (s := ((2 * k : ℕ) : ℝ)) hk).const_mul (√(2 * π))⁻¹
  refine hbase.congr (Eventually.of_forall fun z => ?_)
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, smul_eq_mul, Real.rpow_natCast]
  rw [show -(z - 0) ^ 2 / 2 = -2⁻¹ * z ^ 2 by ring]
  ring

private lemma norm_poly_eval_le (R : ℂ[X]) (d : ℕ) (hd : R.natDegree ≤ d) (z : ℝ) :
    ‖R.eval (z : ℂ)‖ ≤ (∑ k ∈ Finset.range (d + 1), ‖R.coeff k‖) * (1 + |z| ^ d) := by
  have hlt : R.natDegree < d + 1 := Nat.lt_succ_of_le hd
  rw [Polynomial.eval_eq_sum_range' hlt]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_le : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hpow : |z| ^ k ≤ 1 + |z| ^ d := by
    rcases le_total |z| 1 with h1 | h1
    · linarith [pow_le_one₀ (abs_nonneg z) h1 (n := k), pow_nonneg (abs_nonneg z) d]
    · linarith [pow_le_pow_right₀ h1 hk_le]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)

private lemma pow_add_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  calc
    (a + b) ^ k ≤ (2 * max a b) ^ k :=
      pow_le_pow_left₀ (add_nonneg ha hb)
        (by rcases le_total a b with h | h <;> simp [h] <;> linarith) k
    _ = 2 ^ k * (max a b) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (a ^ k + b ^ k) :=
      mul_le_mul_of_nonneg_left (by rcases le_total a b with h | h <;>
        simp [h, pow_nonneg ha, pow_nonneg hb]) (by positivity)

private lemma poly_norm_rpow_le (R : ℂ[X]) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, ∃ M : ℕ, 0 ≤ C ∧ ∀ z : ℝ, ‖R.eval (z : ℂ)‖ ^ r ≤ C * (1 + z ^ (2 * M)) := by
  set B := ∑ k ∈ Finset.range (R.natDegree + 1), ‖R.coeff k‖
  set m := Nat.ceil r
  refine ⟨B ^ r * 2 ^ m * 2, R.natDegree * m, by positivity, fun z => ?_⟩
  have h1 : ‖R.eval (z : ℂ)‖ ≤ B * (1 + |z| ^ R.natDegree) :=
    norm_poly_eval_le R R.natDegree le_rfl z
  have h2 : ‖R.eval (z : ℂ)‖ ^ r ≤ B ^ r * (1 + |z| ^ R.natDegree) ^ r := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) h1 hr
  have h3 : (1 + |z| ^ R.natDegree) ^ r ≤ (1 + |z| ^ R.natDegree) ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [pow_nonneg (abs_nonneg z) R.natDegree])
      (Nat.le_ceil r)
  have h4 : (1 + |z| ^ R.natDegree) ^ m ≤ 2 ^ m * (1 + (|z| ^ R.natDegree) ^ m) := by
    simpa [one_pow] using pow_add_le_two_pow zero_le_one (pow_nonneg (abs_nonneg z) R.natDegree) m
  have h5 : (|z| ^ R.natDegree) ^ m ≤ 1 + z ^ (2 * (R.natDegree * m)) := by
    rw [← pow_mul]
    set k := R.natDegree * m
    rcases le_total |z| 1 with hle | hge
    · linarith [pow_le_one₀ (abs_nonneg z) hle (n := k), (even_two_mul k).pow_nonneg z]
    · have hp := pow_le_pow_right₀ hge (by omega : k ≤ 2 * k)
      have hsq : |z| ^ (2 * k) = z ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
      linarith [hp, hsq]
  rw [Real.rpow_natCast] at h3
  have hB : 0 ≤ B ^ r := by positivity
  have h2m : (0 : ℝ) ≤ 2 ^ m := by positivity
  have h5' : 1 + (|z| ^ R.natDegree) ^ m ≤ 2 * (1 + z ^ (2 * (R.natDegree * m))) := by
    linarith [h5, (even_two_mul (R.natDegree * m)).pow_nonneg z]
  have h45 : (1 + |z| ^ R.natDegree) ^ m ≤ 2 ^ m * 2 * (1 + z ^ (2 * (R.natDegree * m))) := by
    nlinarith [h4, h5', h2m]
  have h35 : (1 + |z| ^ R.natDegree) ^ r ≤ 2 ^ m * 2 * (1 + z ^ (2 * (R.natDegree * m))) :=
    h3.trans h45
  nlinarith [mul_le_mul_of_nonneg_left h35 hB]

private lemma integrable_poly_norm_rpow_stdGaussian (R : ℂ[X]) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun z : ℝ => ‖R.eval (z : ℂ)‖ ^ r) stdGaussian := by
  obtain ⟨C, M, _, hbound⟩ := poly_norm_rpow_le R hr
  have hint : Integrable (fun z : ℝ => C * (1 + z ^ (2 * M))) stdGaussian :=
    ((integrable_const 1).add (integrable_pow_two_stdGaussian M)).const_mul C
  refine hint.mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((R.continuous.comp Complex.continuous_ofReal).norm.rpow_const
      (fun _ => Or.inr hr)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hbound z

/-- Every complex polynomial belongs to `L^r(stdGaussian)` for all `0 < r`. -/
theorem memLp_poly_stdGaussian (R : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    MemLp (fun z : ℝ => R.eval (z : ℂ)) (ENNReal.ofReal r) stdGaussian := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ => R.eval (z : ℂ)) stdGaussian :=
    (R.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
  have hf := (integrable_poly_norm_rpow_stdGaussian R hr.le).hasFiniteIntegral
  have hlint : ∫⁻ z : ℝ, ‖R.eval (z : ℂ)‖ₑ ^ r ∂stdGaussian < ∞ := by
    have hcongr : (fun z : ℝ => ‖‖R.eval (z : ℂ)‖ ^ r‖ₑ) =
        fun z : ℝ => ‖R.eval (z : ℂ)‖ₑ ^ r := by
      ext z
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,
        ← toReal_eNorm (R.eval (z : ℂ)), ENNReal.ofReal_toReal eNorm_ne_top]
    simpa [HasFiniteIntegral, hcongr] using hf
  refine (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hr).ne'
    ENNReal.ofReal_ne_top hmeas).2 ?_
  simpa [ENNReal.toReal_ofReal hr.le] using hlint

private lemma eLpNorm_poly_stdGaussian_eq (R : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    (eLpNorm (fun z : ℝ => R.eval (z : ℂ)) (ENNReal.ofReal r) stdGaussian).toReal =
      (∫ z : ℝ, ‖R.eval (z : ℂ)‖ ^ r ∂stdGaussian) ^ r⁻¹ := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ => R.eval (z : ℂ)) stdGaussian :=
    (R.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hr).ne'
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hr.le]

private lemma integral_sub_min_le_of_sq_le {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {g h : α → ℝ} {K B : ℝ} (hB : 0 < B) (hsq : ∀ a, g a ^ 2 ≤ K * h a)
    (hg : Integrable g μ) (hh : Integrable h μ) :
    |∫ a, g a ∂μ - ∫ a, min (g a) B ∂μ| ≤ (K * ∫ a, h a ∂μ) / B := by
  have hm : Integrable (fun a => min (g a) B) μ := hg.inf (integrable_const B)
  rw [← integral_sub hg hm, ← Real.norm_eq_abs, ← div_mul_eq_mul_div, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans <| integral_mono (hg.sub hm).norm
    (hh.const_mul _) fun a => ?_
  rw [Real.norm_of_nonneg (sub_nonneg.2 (min_le_left _ _)), div_mul_eq_mul_div, le_div_iff₀ hB]
  rcases le_total (g a) B with hle | hle
  · rw [min_eq_left hle, sub_self, zero_mul]
    exact (sq_nonneg _).trans (hsq a)
  · rw [min_eq_right hle]
    nlinarith [hsq a]

private lemma tendsto_expect_rpow_poly (R : ℂ[X]) {r : ℝ} (hr0 : 0 < r) :
    Tendsto (fun N : ℕ => Finset.univ.expect fun x : Fin N → Bool =>
        ‖R.eval (normRadSum N x : ℂ)‖ ^ r)
      atTop (𝓝 (∫ z : ℝ, ‖R.eval (z : ℂ)‖ ^ r ∂stdGaussian)) := by
  set f : ℝ → ℝ := fun z => ‖R.eval (z : ℂ)‖ ^ r
  have hf0 (z : ℝ) : 0 ≤ f z := rpow_nonneg (norm_nonneg _) _
  obtain ⟨K, M, hK, hbd⟩ := poly_norm_rpow_le R (by linarith : 0 ≤ 2 * r)
  have hsq (z : ℝ) : f z ^ 2 ≤ K * (1 + z ^ (2 * M)) := by
    simpa [f, ← rpow_natCast (n := 2), ← rpow_mul (norm_nonneg _), mul_comm] using hbd z
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C1 := K * (1 + 2 * ((2 * M).factorial : ℝ) * Real.exp (1 / 2))
  set C2 := K * ∫ z, (1 + z ^ (2 * M)) ∂stdGaussian
  set B := max 1 ((max C1 C2 + 1) * 3 / ε)
  have hB : 0 < B := by positivity
  have hCB {C : ℝ} (hC : C ≤ max C1 C2) : C / B < ε / 3 := by
    rw [div_lt_iff₀ hB]
    have : (max C1 C2 + 1) * 3 / ε * (ε / 3) = max C1 C2 + 1 := by field_simp
    nlinarith [le_max_right (1 : ℝ) ((max C1 C2 + 1) * 3 / ε)]
  let gB : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun z => min (f z) B,
      ((R.continuous.comp Complex.continuous_ofReal).norm.rpow_const
        fun _ => Or.inr hr0.le).min continuous_const⟩ B fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith [le_min (hf0 x) hB.le, min_le_right (f x) B,
        le_min (hf0 y) hB.le, min_le_right (f y) B]
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1
    (tendsto_expect_inv_sqrt_mul_sum_signVal gB) (ε / 3) (by positivity)
  refine ⟨N0, fun N hN => ?_⟩
  have h1 := integral_sub_min_le_of_sq_le (bernoulliPi N) hB (fun x => hsq (normRadSum N x))
    Integrable.of_finite Integrable.of_finite
  simp_rw [integral_bernoulliPi_eq_expect] at h1
  have h1' : |Finset.univ.expect (fun x => f (normRadSum N x)) -
      Finset.univ.expect (fun x => min (f (normRadSum N x)) B)| ≤ C1 / B :=
    h1.trans <| div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
      linarith [expect_normRadSum_pow_le M N]) hK) hB.le
  have h2 := integral_sub_min_le_of_sq_le stdGaussian hB hsq
    (integrable_poly_norm_rpow_stdGaussian R hr0.le)
    ((integrable_const 1).add (integrable_pow_two_stdGaussian M))
  have h3 := hN0 N hN
  change |(Finset.univ.expect fun x => min (f (normRadSum N x)) B) -
    ∫ z, min (f z) B ∂stdGaussian| < ε / 3 at h3
  change |(Finset.univ.expect fun x => f (normRadSum N x)) - ∫ z, f z ∂stdGaussian| < ε
  linarith [hCB (le_max_left C1 C2), hCB (le_max_right C1 C2),
    abs_sub_le (Finset.univ.expect fun x => f (normRadSum N x))
      (Finset.univ.expect fun x => min (f (normRadSum N x)) B) (∫ z, f z ∂stdGaussian),
    abs_sub_le (Finset.univ.expect fun x => min (f (normRadSum N x)) B)
      (∫ z, min (f z) B ∂stdGaussian) (∫ z, f z ∂stdGaussian),
    abs_sub_comm (∫ z, f z ∂stdGaussian) (∫ z, min (f z) B ∂stdGaussian)]

private lemma tendsto_eLpNorm_poly_fixed (R : ℂ[X]) {r : ℝ} (hr0 : 0 < r) :
    Tendsto (fun N : ℕ => (eLpNorm (fun x : Fin N → Bool => R.eval (normRadSum N x : ℂ))
        (ENNReal.ofReal r) (bernoulliPi N)).toReal)
      atTop
      (𝓝 ((eLpNorm (fun z : ℝ => R.eval (z : ℂ)) (ENNReal.ofReal r) stdGaussian).toReal)) := by
  have hnorm (N : ℕ) : (eLpNorm (fun x : Fin N → Bool => R.eval (normRadSum N x : ℂ))
      (ENNReal.ofReal r) (bernoulliPi N)).toReal =
      (Finset.univ.expect fun x : Fin N → Bool => ‖R.eval (normRadSum N x : ℂ)‖ ^ r) ^ r⁻¹ := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hr0).ne'
      ENNReal.ofReal_ne_top Measurable.of_discrete.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr0.le, integral_bernoulliPi_eq_expect]
  simp_rw [hnorm, eLpNorm_poly_stdGaussian_eq R hr0]
  exact (tendsto_expect_rpow_poly R hr0).rpow_const (Or.inr (by positivity))

private lemma tendsto_eLpNorm_poly_coeff (R : ℂ[X]) (R_N : ℕ → ℂ[X]) (d : ℕ)
    (hR : R.natDegree ≤ d) (hRN : ∀ N, (R_N N).natDegree ≤ d)
    (ht : ∀ k ∈ Finset.range (d + 1), Tendsto (fun N => (R_N N).coeff k) atTop (𝓝 (R.coeff k)))
    {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun N : ℕ => (eLpNorm (fun x : Fin N → Bool => (R_N N).eval (normRadSum N x : ℂ))
        (ENNReal.ofReal r) (bernoulliPi N)).toReal)
      atTop
      (𝓝 ((eLpNorm (fun z : ℝ => R.eval (z : ℂ)) (ENNReal.ofReal r) stdGaussian).toReal)) := by
  have hr0 : 0 < r := by linarith
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  have hmem (N : ℕ) (g : (Fin N → Bool) → ℂ) : MemLp g (ENNReal.ofReal r) (bernoulliPi N) :=
    (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hr0).ne').2
      (eLpNorm_lt_top_of_finite Measurable.of_discrete.aestronglyMeasurable)
  let toL (N : ℕ) (P : ℂ[X]) : Lp ℂ (ENNReal.ofReal r) (bernoulliPi N) :=
    (hmem N _).toLp (fun x => P.eval (normRadSum N x : ℂ))
  have hLnorm (N : ℕ) (P : ℂ[X]) : ‖toL N P‖ =
      (eLpNorm (fun x : Fin N → Bool => P.eval (normRadSum N x : ℂ))
        (ENNReal.ofReal r) (bernoulliPi N)).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  simp_rw [← hLnorm]
  have hdiff_tendsto : Tendsto (fun N => ∑ k ∈ Finset.range (d + 1),
      ‖(R_N N).coeff k - R.coeff k‖ * ‖toL N (Polynomial.X ^ k)‖) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _k ∈ Finset.range (d + 1), 0 by simp]
    refine tendsto_finsetSum _ fun k hk => ?_
    simpa [sub_self, zero_mul] using ((ht k hk).sub_const (R.coeff k)).norm.mul
      (by simpa only [← hLnorm] using tendsto_eLpNorm_poly_fixed (Polynomial.X ^ k) hr0)
  have hdiff (N : ℕ) : |‖toL N (R_N N)‖ - ‖toL N R‖| ≤ ∑ k ∈ Finset.range (d + 1),
      ‖(R_N N).coeff k - R.coeff k‖ * ‖toL N (Polynomial.X ^ k)‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have heq : toL N (R_N N) - toL N R =
        ∑ k ∈ Finset.range (d + 1), ((R_N N).coeff k - R.coeff k) • toL N (Polynomial.X ^ k) := by
      ext1
      filter_upwards [Lp.coeFn_sub (toL N (R_N N)) (toL N R), (hmem N _).coeFn_toLp,
        (hmem N _).coeFn_toLp, Lp.coeFn_finsetSum (Finset.range (d + 1))
          (fun k => ((R_N N).coeff k - R.coeff k) • toL N (Polynomial.X ^ k)),
        ae_all_iff.2 fun k => (Lp.coeFn_smul ((R_N N).coeff k - R.coeff k)
          (toL N (Polynomial.X ^ k))).trans (EventuallyEq.const_smul (MemLp.coeFn_toLp _) _)]
        with x h1 h2 h3 h4 h5
      rw [Pi.sub_apply] at h1
      rw [h1]
      dsimp only [toL] at h2 h3 ⊢
      rw [h2, h3, h4, Finset.sum_apply, Finset.sum_congr rfl fun k _ => h5 k,
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hRN N)),
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [sub_mul]
    rw [heq]
    simpa [norm_smul] using norm_sum_le (Finset.range (d + 1))
      (fun k => ((R_N N).coeff k - R.coeff k) • toL N (Polynomial.X ^ k))
  have hfix := by simpa only [← hLnorm] using tendsto_eLpNorm_poly_fixed R hr0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hfix.sub hdiff_tendsto)
    (by simpa using hfix.add hdiff_tendsto)
    (.of_forall fun N => by linarith [(abs_le.1 (hdiff N)).1])
    (.of_forall fun N => by linarith [(abs_le.1 (hdiff N)).2])

/-- Action of `mehlerOp (I * ↑r)` on finite linear combinations of Hermite polynomials. -/
theorem mehlerOp_hermite_sum (r x : ℝ) (d : ℕ) (c : ℕ → ℂ) :
    mehlerOp (I * ↑r) (fun y => (∑ m ∈ Finset.range (d + 1),
        Polynomial.C (c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (y : ℂ)) x =
      (∑ m ∈ Finset.range (d + 1), Polynomial.C ((I * ↑r) ^ m * c m) *
        (Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (x : ℂ) := by
  induction d with
  | zero =>
      conv_lhs => arg 2; ext y; rw [Finset.sum_range_one]
      rw [Finset.sum_range_one]
      simp only [Polynomial.hermite_zero, eq_intCast, Int.cast_one,
        Polynomial.map_one, pow_zero, one_mul]
      rw [← Polynomial.smul_eq_C_mul, mehlerOp_smul_poly]
      simp only [Polynomial.eval_smul, Polynomial.eval_one, smul_eq_mul,
        mehlerOp_one, mul_one]
  | succ d ih =>
      conv_lhs => arg 2; ext y; rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ, Polynomial.eval_add]
      rw [mehlerOp_add_poly, ih]
      congr 1
      have hterm := mehlerOp_smul_poly r x (c (d + 1))
        ((Polynomial.hermite (d + 1)).map (Int.castRingHom ℂ))
      rw [Polynomial.smul_eq_C_mul, mehlerOp_hermite] at hterm
      rw [hterm, Polynomial.eval_mul, Polynomial.eval_C]
      ring

/-- **Beckner's Theorem 2 on polynomials** ([Beckner1975], eqs. `[7]`–`[8]`): for `1 < p ≤ 2`
with Hölder conjugate `q` and `ω = I * √(p - 1)`, the Mehler operator `mehlerOp ω` is a
contraction from `L^p(stdGaussian)` to `L^q(stdGaussian)` on complex polynomials. -/
theorem eLpNorm_mehlerOp_poly_le {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) :
    eLpNorm (mehlerOp (I * ↑(√(p - 1))) (fun y => P.eval (y : ℂ)))
        (ENNReal.ofReal q) stdGaussian ≤
      eLpNorm (fun y : ℝ => P.eval (y : ℂ)) (ENNReal.ofReal p) stdGaussian := by
  obtain ⟨c, hc⟩ := exists_hermite_coeff P
  set d := P.natDegree
  set ω := I * (√(p - 1) : ℂ)
  set P_herm : ℂ[X] := ∑ m ∈ Finset.range (d + 1),
    Polynomial.C (c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)
  set Q_herm : ℂ[X] := ∑ m ∈ Finset.range (d + 1),
    Polynomial.C (ω ^ m * c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)
  have hP_eval (z : ℂ) : P_herm.eval z = P.eval z := by
    simp [P_herm, Polynomial.eval_finsetSum, hc]
  have hQ_eval (x : ℝ) :
      mehlerOp ω (fun y => P.eval (y : ℂ)) x = Q_herm.eval (x : ℂ) := by
    have heq : (fun y : ℝ => P.eval (y : ℂ)) = fun y : ℝ => P_herm.eval ↑y :=
      funext fun y => (hP_eval (y : ℂ)).symm
    rw [heq]
    exact mehlerOp_hermite_sum (√(p - 1)) x d c
  have hdeg (a : ℕ → ℂ) : (∑ m ∈ Finset.range (d + 1),
      Polynomial.C (a m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)).natDegree ≤ d :=
    (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun m hm =>
      (Polynomial.natDegree_C_mul_le _ _).trans <| by
        rw [(Polynomial.hermite_monic m).natDegree_map, Polynomial.natDegree_hermite]
        exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hrad (N : ℕ) (hN : 1 ≤ N) :
      (eLpNorm (fun x : Fin N → Bool => (krawApprox d (fun m => ω ^ m * c m) N).eval
          (normRadSum N x : ℂ)) (ENNReal.ofReal q) (bernoulliPi N)).toReal ≤
        (eLpNorm (fun x : Fin N → Bool => (krawApprox d c N).eval
          (normRadSum N x : ℂ)) (ENNReal.ofReal p) (bernoulliPi N)).toReal := by
    have hlt_p : eLpNorm (fun x : Fin N → Bool => (krawApprox d c N).eval (normRadSum N x : ℂ))
        (ENNReal.ofReal p) (bernoulliPi N) ≠ ∞ :=
      (eLpNorm_lt_top_of_finite Measurable.of_discrete.aestronglyMeasurable).ne
    refine ENNReal.toReal_mono hlt_p ?_
    have hfun := funext fun x => (rademacherOp_krawApprox ω d c hN x).symm
    rw [hfun]
    exact eLpNorm_rademacherOp_le hpq hp2 N _
  have hq1 : 1 ≤ q := by linarith [hpq.symm.lt]
  have hp1' : 1 ≤ p := hpq.lt.le
  have htL := tendsto_eLpNorm_poly_coeff Q_herm (krawApprox d (fun m => ω ^ m * c m)) d (hdeg _)
    (krawApprox_natDegree_le d _) (fun k _ => krawApprox_coeff_tendsto d _ k) hq1
  have htR := tendsto_eLpNorm_poly_coeff P_herm (krawApprox d c) d (hdeg c)
    (krawApprox_natDegree_le d c) (fun k _ => krawApprox_coeff_tendsto d c k) hp1'
  have htoReal : (eLpNorm (fun z : ℝ => Q_herm.eval (z : ℂ))
        (ENNReal.ofReal q) stdGaussian).toReal ≤
      (eLpNorm (fun z : ℝ => P_herm.eval (z : ℂ)) (ENNReal.ofReal p) stdGaussian).toReal :=
    le_of_tendsto_of_tendsto htL htR (eventually_atTop.2 ⟨1, hrad⟩)
  have hL_lt : eLpNorm (fun z : ℝ => Q_herm.eval (z : ℂ))
      (ENNReal.ofReal q) stdGaussian < ∞ :=
    (memLp_poly_stdGaussian Q_herm (by positivity)).eLpNorm_lt_top
  have hR_lt : eLpNorm (fun z : ℝ => P_herm.eval (z : ℂ))
      (ENNReal.ofReal p) stdGaussian < ∞ :=
    (memLp_poly_stdGaussian P_herm (by positivity)).eLpNorm_lt_top
  have hmain := (ENNReal.toReal_le_toReal hL_lt.ne hR_lt.ne).1 htoReal
  rw [show (mehlerOp ω (fun y => P.eval (y : ℂ))) = fun x : ℝ => Q_herm.eval ↑x from
    funext hQ_eval, show (fun y : ℝ => P.eval (y : ℂ)) = fun y : ℝ => P_herm.eval ↑y from
    funext fun y => (hP_eval (y : ℂ)).symm]
  exact hmain

end GaussianCLT

/-- Unfolding lemma for `stdGaussian`. -/
theorem stdGaussian_eq : stdGaussian = ProbabilityTheory.gaussianReal 0 1 := by
  rw [stdGaussian]

/-- Unfolding lemma for `mehlerKernel`. -/
theorem mehlerKernel_apply (ω : ℂ) (x y : ℝ) :
    mehlerKernel ω x y = (1 - ω ^ 2) ^ (-(1 / 2 : ℂ)) *
      cexp (-(ω ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - 2 * ω * x * y) / (2 * (1 - ω ^ 2))) := by
  rw [mehlerKernel]

end Cslib.ForMathlib.Analysis.Fourier

end
