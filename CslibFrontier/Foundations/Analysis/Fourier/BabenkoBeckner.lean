/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

import CslibFrontier.Foundations.Analysis.Fourier.BecknerTwoPoint
import CslibFrontier.Foundations.Analysis.Fourier.MehlerHermite
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Babenko-Beckner Sharp Hausdorff-Young Inequality

This module proves Beckner's sharp Hausdorff-Young inequality ([Beckner1975], Theorem 1,
eqs. `[5]`-`[6]`) in 1D and `n` dimensions, together with its `L^p -> L^q` continuous linear
extension and compatibility with Mathlib's `L^1` and `L^2` Fourier transforms.

## Main definitions

* `Cslib.ForMathlib.Analysis.Fourier.becknerConst`: the sharp Babenko-Beckner constant
  `((p ^ (1 / p)) / (q ^ (1 / q))) ^ (1 / 2)`.
* `Cslib.ForMathlib.Analysis.Fourier.becknerFourierNDCLM`: the continuous linear extension of the
  Fourier transform from Schwartz functions to `L^p(V) ->L[ℂ] L^q(V)` on any finite-dimensional
  real inner product space `V` for `1 < p ≤ 2`.
* `Cslib.ForMathlib.Analysis.Fourier.becknerFourierCLM`: the 1D specialization of
  `becknerFourierNDCLM` to `ℝ`.

## Main statements

* `Cslib.ForMathlib.Analysis.Fourier.becknerConst_eq` and `becknerConst_two`: characterization and
  normalization (`becknerConst 2 = 1`) of the sharp constant.
* `Cslib.ForMathlib.Analysis.Fourier.eLpNorm_fourier_real_le_beckner`: 1D Babenko-Beckner
  inequality `‖𝓕 f‖_{L^q(ℝ)} ≤ becknerConst p * ‖f‖_{L^p(ℝ)}` for integrable functions.
* `Cslib.ForMathlib.Analysis.Fourier.eLpNorm_fourier_euclidean_le_beckner` and
  `eLpNorm_fourier_le_beckner`: `n`-dimensional Babenko-Beckner inequality on
  `EuclideanSpace ℝ (Fin n)` and any finite-dimensional real inner product space `V`, proved by
  product kernel tensorization (`eLpNorm_kernelOp_prod_le`).
* `Cslib.ForMathlib.Analysis.Fourier.norm_becknerFourierNDCLM_le` and
  `norm_becknerFourierCLM_le`: operator norm bounds `‖becknerFourierNDCLM V‖ ≤ becknerConst p ^ d`.
* `Cslib.ForMathlib.Analysis.Fourier.becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_one`
  and `becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_two`: a.e. agreement of
  `becknerFourierNDCLM` with `Real.Lp.fourierTransform` on `L^1 ∩ L^p` and
  `MeasureTheory.Lp.fourierTransformₗᵢ` on `L^2 ∩ L^p`.

## References

* [W. Beckner, *Inequalities in Fourier Analysis on $R^n$*][Beckner1975], Proc. Nat. Acad. Sci.
  USA 72(2), 1975, pp. 638-641, Theorem 1 (eqs. `[5]`-`[6]`, with the Fourier transform
  normalized as in eq. `[3]`).
-/

open MeasureTheory Filter Complex
open scoped Topology FourierTransform NNReal ENNReal Polynomial SchwartzMap

namespace Cslib.ForMathlib.Analysis.Fourier

public section

section BecknerConst

/-- The 1D Babenko-Beckner sharp Hausdorff-Young constant `((p ^ (1/p)) / (q ^ (1/q))) ^ (1/2)`
expressed as a function of `p` (with `q = p / (p - 1)`). -/
noncomputable def becknerConst (p : ℝ) : ℝ :=
  let q := p / (p - 1)
  (p ^ (1 / p) / q ^ (1 / q)) ^ (1 / 2 : ℝ)

/-- Expression of `becknerConst p` in terms of a Hölder conjugate pair `(p, q)`. -/
theorem becknerConst_eq {p q : ℝ} (hpq : Real.HolderConjugate p q) :
    becknerConst p = (p ^ (1 / p) / q ^ (1 / q)) ^ (1 / 2 : ℝ) := by
  have hp1 : 1 < p := hpq.lt
  have hinv : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hp0 : p ≠ 0 := by linarith
  have hp_sub : p - 1 ≠ 0 := by linarith
  have hq_eq : p / (p - 1) = q := by
    have h1 : q⁻¹ = (p - 1) / p := by
      field_simp [hp0] at hinv ⊢
      linarith
    calc p / (p - 1) = ((p - 1) / p)⁻¹ := by field_simp [hp0, hp_sub]
    _ = (q⁻¹)⁻¹ := by rw [h1]
    _ = q := inv_inv q
  simp only [becknerConst, hq_eq]

/-- At `p = 2`, the Babenko-Beckner constant equals `1` (Plancherel's theorem). -/
theorem becknerConst_two : becknerConst 2 = 1 := by
  rw [becknerConst_eq Real.HolderConjugate.two_two]
  norm_num

/-- `becknerConst p` is nonnegative for every `p`. -/
theorem becknerConst_nonneg (p : ℝ) : 0 ≤ becknerConst p := by
  unfold becknerConst
  dsimp only
  set x : ℝ := p ^ (1 / p) / (p / (p - 1)) ^ (1 / (p / (p - 1)))
  rcases le_or_gt 0 x with hx | hx
  · exact Real.rpow_nonneg hx _
  · rw [Real.rpow_def_of_neg hx, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring,
      Real.cos_pi_div_two, mul_zero]

/-- `becknerConst p` is strictly positive for `1 < p`. -/
theorem becknerConst_pos {p : ℝ} (hp1 : 1 < p) : 0 < becknerConst p := by
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have hp0 : 0 < p := by linarith
  unfold becknerConst
  exact Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos hq _)) _

end BecknerConst

section OneDimBabenkoBeckner

private lemma continuous_fourier_of_integrable {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℂ} (hf : Integrable f volume) : Continuous (𝓕 f) := by
  have h1 : MemLp f 1 volume := memLp_one_iff_integrable.2 hf
  rw [← Real.fourierTransform_toLp h1]
  exact (Real.Lp.fourierTransform (h1.toLp f)).continuous

private lemma memLp_of_integrable_norm_rpow {r : ℝ} (hr0 : 0 < r) {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_int : Integrable (fun x : ℝ => ‖f x‖ ^ r) volume) :
    MemLp f (ENNReal.ofReal r) volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hr0).ne',
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hr0).ne'
      ENNReal.ofReal_ne_top hf_meas, ENNReal.toReal_ofReal hr0.le]
  have h_eq : (fun x : ℝ => ‖f x‖ₑ ^ r) = fun x : ℝ => ‖‖f x‖ ^ r‖ₑ := by
    ext x
    rw [← ofReal_norm (f x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le,
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
  have hfin := hf_int.hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin
  simpa only [h_eq] using hfin

private lemma gaussianPDFReal_std_eq (z : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 z = (√(2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2) := by
  simp [ProbabilityTheory.gaussianPDFReal_def]

private lemma integrable_mul_exp_of_stdGaussian {f : ℝ → ℝ} (hf : Integrable f stdGaussian) :
    Integrable (fun z : ℝ => f z * Real.exp (-z ^ 2 / 2)) volume := by
  rw [stdGaussian_eq, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ProbabilityTheory.gaussianPDF_def,
    integrable_withDensity_iff_integrable_smul'
      (by simp_rw [gaussianPDFReal_std_eq]; fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
  refine (hf.const_mul (√(2 * Real.pi))).congr <| .of_forall fun z => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z), smul_eq_mul,
    gaussianPDFReal_std_eq, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
    mul_comm]

private lemma integral_mul_exp_eq_stdGaussian (f : ℝ → ℝ) :
    ∫ z : ℝ, f z * Real.exp (-z ^ 2 / 2) = √(2 * Real.pi) * ∫ z : ℝ, f z ∂stdGaussian := by
  rw [stdGaussian_eq, ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_const_mul]
  refine integral_congr_ae <| .of_forall fun z => ?_
  dsimp only
  rw [smul_eq_mul, gaussianPDFReal_std_eq, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul, mul_comm]

private lemma fourier_poly_gaussian_eq_mehlerOp {p : ℝ} (hp1 : 1 < p) (P : ℂ[X]) (ξ : ℝ) :
    let x : ℝ := -(2 * Real.pi * p / √(p - 1)) * ξ
    let g : ℝ → ℂ := fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)) x =
      ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) : ℝ) *
        Complex.exp (((p - 1) / (2 * p) * x ^ 2 : ℝ) : ℂ) * 𝓕 g ξ := by
  intro x g
  have hp0 : 0 < p := by linarith
  have hsub : 0 < p - 1 := by linarith
  have hω2 : (I * (√(p - 1) : ℂ)) ^ 2 = -((p - 1 : ℝ) : ℂ) := by
    rw [mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hsub.le]
    ring
  have h1ω2 : 1 - (I * (√(p - 1) : ℂ)) ^ 2 = (p : ℂ) := by
    rw [hω2]
    push_cast
    ring
  have hconst : ((√(2 * Real.pi))⁻¹ * p ^ (-(1 / 2 : ℝ)) : ℝ) =
      (p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      ← Real.mul_rpow (by positivity) hp0.le, mul_comm (2 * Real.pi) p]
  have hx_c : (√(p - 1) : ℂ) * (x : ℂ) = ((-2 * Real.pi * ξ * p : ℝ) : ℂ) := by
    exact_mod_cast (by dsimp only [x]; field_simp [(Real.sqrt_pos.2 hsub).ne'] :
      √(p - 1) * x = -2 * Real.pi * ξ * p)
  rw [mehlerOp_apply, stdGaussian_eq,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
    Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  refine integral_congr_ae <| .of_forall fun y => ?_
  have hexp : ((-(y ^ 2) / 2 : ℝ) : ℂ) +
      (-((I * (√(p - 1) : ℂ)) ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) -
          2 * (I * (√(p - 1) : ℂ)) * x * y) /
        (2 * (1 - (I * (√(p - 1) : ℂ)) ^ 2))) =
      (((p - 1) / (2 * p) * x ^ 2 : ℝ) : ℂ) + (↑(-2 * Real.pi * y * ξ) * I) +
        ((-(y ^ 2) / (2 * p) : ℝ) : ℂ) := by
    have hcp : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp0.ne'
    rw [h1ω2, hω2, show 2 * (I * (√(p - 1) : ℂ)) * x * y =
      2 * I * ((√(p - 1) : ℂ) * x) * y by ring, hx_c]
    push_cast
    field_simp
    ring
  dsimp only [g]
  rw [real_smul, smul_eq_mul, gaussianPDFReal_std_eq, mehlerKernel_apply,
    show (1 - (I * (√(p - 1) : ℂ)) ^ 2) ^ (-(1 / 2 : ℂ)) = ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) by
      rw [h1ω2, show -(1 / 2 : ℂ) = ↑(-(1 / 2 : ℝ)) by norm_num, ← Complex.ofReal_cpow hp0.le],
    Complex.ofReal_mul, Complex.ofReal_exp]
  rw [Complex.ofReal_exp, ← hconst, Complex.ofReal_mul]
  rw [show (((-(2 * Real.pi * p / √(p - 1)) : ℝ) : ℂ) * (ξ : ℂ)) = (x : ℂ) by simp [x]]
  set E : ℂ := -((I * (√(p - 1) : ℂ)) ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) -
    2 * (I * (√(p - 1) : ℂ)) * x * y) / (2 * (1 - (I * (√(p - 1) : ℂ)) ^ 2))
  have hexp_mul : cexp (((-(y ^ 2) / 2 : ℝ) : ℂ)) * cexp E =
      cexp (((p - 1) / (2 * p) * x ^ 2 : ℝ) : ℂ) * cexp (↑(-2 * Real.pi * y * ξ) * I) *
        cexp (((-(y ^ 2) / (2 * p) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, hexp, Complex.exp_add, Complex.exp_add]
  rw [Complex.ofReal_mul]
  linear_combination (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) * ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    P.eval (y : ℂ) * hexp_mul

private lemma memLp_poly_gaussian_volume {p r : ℝ} (hp0 : 0 < p) (hr0 : 0 < r) (P : ℂ[X]) :
    MemLp (fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p))))
      (ENNReal.ofReal r) volume := by
  let a : ℝ := √(p / r)
  have ha0 : 0 < a := Real.sqrt_pos.2 (div_pos hp0 hr0)
  let Q : ℂ[X] := P.comp (Polynomial.C (a : ℂ) * Polynomial.X)
  have hQ : Integrable (fun z : ℝ => ‖Q.eval (z : ℂ)‖ ^ r) stdGaussian := by
    simpa [ENNReal.toReal_ofReal hr0.le] using
      (memLp_poly_stdGaussian Q hr0).integrable_norm_rpow
        (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top
  have hcomp : Integrable (fun z : ℝ =>
      ‖P.eval ((a * z : ℝ) : ℂ) * ↑(Real.exp (-(a * z) ^ 2 / (2 * p)))‖ ^ r) volume :=
    (integrable_mul_exp_of_stdGaussian hQ).congr <| .of_forall fun z => by
      dsimp only [Q]
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, Polynomial.eval_comp,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Complex.ofReal_mul]
      congr 2
      rw [mul_pow, Real.sq_sqrt (div_pos hp0 hr0).le]
      field_simp [hp0.ne', hr0.ne']
  exact memLp_of_integrable_norm_rpow hr0 (by fun_prop : Continuous _).aestronglyMeasurable
    ((integrable_comp_mul_left_iff (fun y : ℝ =>
      ‖P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))‖ ^ r) ha0.ne').1 hcomp)

private lemma eLpNorm_poly_gaussian_eq_stdGaussian {p : ℝ} (hp0 : 0 < p) (P : ℂ[X]) :
    eLpNorm (fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p))))
        (ENNReal.ofReal p) volume =
      ENNReal.ofReal ((2 * Real.pi) ^ (1 / (2 * p))) *
        eLpNorm (fun y : ℝ => P.eval (y : ℂ)) (ENNReal.ofReal p) stdGaussian := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  rw [(memLp_poly_gaussian_volume hp0 hp0 P).eLpNorm_eq_integral_rpow_norm hp_ne
      ENNReal.ofReal_ne_top,
    (memLp_poly_stdGaussian P hp0).eLpNorm_eq_integral_rpow_norm hp_ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hint : ∫ y : ℝ, ‖P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))‖ ^ p =
      √(2 * Real.pi) * ∫ y : ℝ, ‖P.eval (y : ℂ)‖ ^ p ∂stdGaussian := by
    rw [← integral_mul_exp_eq_stdGaussian]
    refine integral_congr_ae <| .of_forall fun y => ?_
    dsimp only
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul,
      show -y ^ 2 / (2 * p) * p = -y ^ 2 / 2 by field_simp [hp0.ne']]
  rw [hint, Real.mul_rpow (Real.sqrt_nonneg _) (integral_nonneg fun _ => by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 2
  ring

private lemma rpow_scale_eq_becknerConst {p q : ℝ} (hpq : Real.HolderConjugate p q) :
    ((2 * Real.pi) ^ (1 / 2 : ℝ) * (p * (2 * Real.pi)) ^ (q / 2 : ℝ) *
        (√(p - 1) / (2 * Real.pi * p))) ^ q⁻¹ * (2 * Real.pi) ^ (-(1 / (2 * p))) =
      becknerConst p := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hsub : 0 < p - 1 := sub_pos.2 hpq.lt
  have hinv := hpq.inv_add_inv_eq_one
  have hpq_div : p - 1 = p / q := by
    field_simp [hp0.ne', hq0.ne'] at hinv ⊢
    linarith
  rw [becknerConst_eq hpq]
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow h2pi, Real.log_rpow (by positivity), Real.log_mul hp0.ne' h2pi.ne',
    Real.log_div (by positivity) (by positivity), Real.log_sqrt hsub.le, hpq_div,
    Real.log_div hp0.ne' hq0.ne', Real.log_mul h2pi.ne' hp0.ne', Real.log_rpow h2pi,
    Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_rpow hp0, Real.log_rpow hq0]
  field_simp [hp0.ne', hq0.ne'] at hinv ⊢
  linear_combination -(Real.log (2 * Real.pi) + Real.log p) * hinv

private lemma norm_mehlerOp_poly_rpow_eq {p q : ℝ} (hpq : Real.HolderConjugate p q) (P : ℂ[X])
    (ξ : ℝ) :
    let c₁ : ℝ := 2 * Real.pi * p / √(p - 1)
    let g : ℝ → ℂ := fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    ‖mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)) (-c₁ * ξ)‖ ^ q *
        Real.exp (-((-c₁ * ξ) ^ 2) / 2) =
      ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q * ‖𝓕 g ξ‖ ^ q := by
  intro c₁ g
  have hp0 : 0 < p := hpq.pos
  have hinv := hpq.inv_add_inv_eq_one
  have hqp : (p - 1) / p * q = 1 := by
    field_simp [hpq.pos.ne', hpq.symm.pos.ne'] at hinv ⊢
    linarith
  have hF : mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)) (-c₁ * ξ) = _ :=
    fourier_poly_gaussian_eq_mehlerOp hpq.lt P ξ
  rw [hF, Complex.norm_mul, Complex.norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_exp, Complex.ofReal_re,
    Real.mul_rpow (by positivity) (norm_nonneg _),
    Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  rw [show ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q *
        Real.exp ((p - 1) / (2 * p) * (-c₁ * ξ) ^ 2 * q) * ‖𝓕 g ξ‖ ^ q *
        Real.exp (-((-c₁ * ξ) ^ 2) / 2) =
      ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q * ‖𝓕 g ξ‖ ^ q *
        (Real.exp ((p - 1) / (2 * p) * (-c₁ * ξ) ^ 2 * q) * Real.exp (-((-c₁ * ξ) ^ 2) / 2))
      by ring,
    ← Real.exp_add,
    show (p - 1) / (2 * p) * (-c₁ * ξ) ^ 2 * q + -((-c₁ * ξ) ^ 2) / 2 =
      ((p - 1) / p * q - 1) * ((-c₁ * ξ) ^ 2 / 2) by ring,
    hqp, sub_self, zero_mul, Real.exp_zero, mul_one]

private lemma eLpNorm_fourier_poly_gaussian_le {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) :
    let g : ℝ → ℂ := fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    eLpNorm (𝓕 g) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p) * eLpNorm g (ENNReal.ofReal p) volume := by
  intro g
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hsub : 0 < p - 1 := sub_pos.2 hpq.lt
  let c₁ : ℝ := 2 * Real.pi * p / √(p - 1)
  have hc₁ : 0 < c₁ := by positivity
  let M : ℝ → ℂ := mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ))
  let D : ℝ := ((p * (2 * Real.pi)) ^ (-(1 / 2 : ℝ))) ^ q
  have hD : 0 < D := by positivity
  have hM_mem := memLp_mehlerOp_poly p hq0 P
  have hM_int : Integrable (fun x : ℝ => ‖M x‖ ^ q) stdGaussian := by
    simpa [ENNReal.toReal_ofReal hq0.le] using
      hM_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
  have hF_int : Integrable (fun ξ : ℝ => ‖𝓕 g ξ‖ ^ q) volume := by
    have hc := (integrable_comp_mul_left_iff
      (fun x : ℝ => ‖M x‖ ^ q * Real.exp (-x ^ 2 / 2)) (neg_ne_zero.2 hc₁.ne')).2
      (integrable_mul_exp_of_stdGaussian hM_int)
    refine (hc.const_mul D⁻¹).congr <| .of_forall fun ξ => ?_
    dsimp only
    rw [norm_mehlerOp_poly_rpow_eq hpq P ξ, inv_mul_cancel_left₀ hD.ne']
  have hF_mem : MemLp (𝓕 g) (ENNReal.ofReal q) volume :=
    memLp_of_integrable_norm_rpow hq0 (continuous_fourier_of_integrable <|
      memLp_one_iff_integrable.1 <| by
        simpa only [ENNReal.ofReal_one] using
          memLp_poly_gaussian_volume hp0 one_pos P).aestronglyMeasurable
      hF_int
  let S : ℝ := (2 * Real.pi) ^ (1 / 2 : ℝ) * (p * (2 * Real.pi)) ^ (q / 2 : ℝ) *
    (√(p - 1) / (2 * Real.pi * p))
  have hint_eq : ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ q = S * ∫ x : ℝ, ‖M x‖ ^ q ∂stdGaussian := by
    have hcomp := Measure.integral_comp_mul_left
      (fun x : ℝ => ‖M x‖ ^ q * Real.exp (-x ^ 2 / 2)) (-c₁)
    rw [abs_inv, abs_neg, abs_of_pos hc₁, smul_eq_mul, integral_mul_exp_eq_stdGaussian,
      show (∫ ξ : ℝ, ‖M (-c₁ * ξ)‖ ^ q * Real.exp (-((-c₁ * ξ) ^ 2) / 2)) =
          D * ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ q from
        (integral_congr_ae <| .of_forall (norm_mehlerOp_poly_rpow_eq hpq P)).trans
          (integral_const_mul D _)] at hcomp
    have hS : S = D⁻¹ * (c₁⁻¹ * √(2 * Real.pi)) := by
      dsimp only [S, D, c₁]
      rw [Real.sqrt_eq_rpow (2 * Real.pi), ← Real.rpow_mul (by positivity),
        ← Real.rpow_neg (by positivity), inv_div, show -(-(1 / 2 : ℝ) * q) = q / 2 by ring]
      ring
    rw [hS, mul_assoc D⁻¹, mul_assoc c₁⁻¹, ← hcomp, inv_mul_cancel_left₀ hD.ne']
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  rw [hF_mem.eLpNorm_eq_integral_rpow_norm hq_ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le,
    hint_eq, Real.mul_rpow (by positivity) (integral_nonneg fun _ => by positivity),
    ENNReal.ofReal_mul (by positivity),
    ← ENNReal.toReal_ofReal hq0.le,
    ← hM_mem.eLpNorm_eq_integral_rpow_norm hq_ne ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (eLpNorm_mehlerOp_poly_le hp2 hpq P) _).trans_eq ?_
  rw [ENNReal.toReal_ofReal hq0.le, eLpNorm_poly_gaussian_eq_stdGaussian hp0 P, ← mul_assoc,
    ← ENNReal.ofReal_mul (becknerConst_nonneg p), ← rpow_scale_eq_becknerConst hpq]
  congr 2
  dsimp only [S]
  symm
  rw [mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, mul_one]

private lemma eLpNorm_sub_poly_gaussian_le {p r : ℝ} (hp0 : 0 < p) (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (g : ℝ → ℂ) (hg_meas : Measurable g) (P_tilde : ℂ[X]) :
    let a : ℝ := √p
    let P : ℂ[X] := P_tilde.comp (Polynomial.C ((a⁻¹ : ℝ) : ℂ) * Polynomial.X)
    let φ : ℝ → ℂ := fun y => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    let h_tilde : ℝ → ℂ := fun z => g (a * z) * ↑(Real.exp (z ^ 2 / 2))
    eLpNorm (g - φ) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal ((√(2 * Real.pi * p)) ^ r⁻¹) *
        eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian := by
  intro a P φ h_tilde
  have hr0 : 0 < r := by linarith
  have ha0 : 0 < a := Real.sqrt_pos.2 hp0
  by_cases h_inf : eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian = ∞
  · rw [h_inf, ENNReal.mul_top (by positivity)]
    exact le_top
  have h_mem2 : MemLp (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (lt_top_iff_ne_top.2 h_inf)
  have h_memr := h_mem2.mono_exponent
    ((ENNReal.ofReal_le_ofReal hr2).trans_eq (ENNReal.ofReal_ofNat 2))
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  have h_dom := integrable_mul_exp_of_stdGaussian (by
    simpa [ENNReal.toReal_ofReal hr0.le] using
      h_memr.integrable_norm_rpow hr_ne ENNReal.ofReal_ne_top)
  have h_pt (z : ℝ) : ‖g (a * z) - φ (a * z)‖ ^ r ≤
      ‖h_tilde z - P_tilde.eval (z : ℂ)‖ ^ r * Real.exp (-z ^ 2 / 2) := by
    have h_id : g (a * z) - φ (a * z) =
        (h_tilde z - P_tilde.eval (z : ℂ)) * ↑(Real.exp (-(z ^ 2 / 2))) := by
      dsimp only [φ, h_tilde]
      rw [show P.eval ((a * z : ℝ) : ℂ) = P_tilde.eval (z : ℂ) by
          dsimp only [P]
          rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            ← Complex.ofReal_mul, ← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul],
        show -(a * z) ^ 2 / (2 * p) = -(z ^ 2 / 2) by
          rw [mul_pow, Real.sq_sqrt hp0.le]
          field_simp [hp0.ne'],
        sub_mul, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one, mul_one]
    rw [h_id, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg z]))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hφ_m : Measurable φ := by dsimp only [φ]; fun_prop
  have h_int_c := h_dom.mono' (((hg_meas.sub hφ_m).comp (measurable_const_mul a)).norm.pow_const
    r).aestronglyMeasurable (.of_forall fun z =>
      (Real.norm_of_nonneg (by positivity)).trans_le (h_pt z))
  have h_mem_v := memLp_of_integrable_norm_rpow hr0 (hg_meas.sub hφ_m).aestronglyMeasurable
    ((integrable_comp_mul_left_iff (fun y : ℝ => ‖g y - φ y‖ ^ r) ha0.ne').1 h_int_c)
  have hint_le : ∫ y : ℝ, ‖g y - φ y‖ ^ r ≤
      √(2 * Real.pi * p) * ∫ z : ℝ, ‖h_tilde z - P_tilde.eval (z : ℂ)‖ ^ r ∂stdGaussian := by
    have hcomp := Measure.integral_comp_mul_left (fun y : ℝ => ‖g y - φ y‖ ^ r) a
    rw [abs_inv, abs_of_pos ha0, smul_eq_mul] at hcomp
    rw [← mul_inv_cancel_left₀ ha0.ne' (∫ y : ℝ, ‖g y - φ y‖ ^ r), ← hcomp,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_comm (√(2 * Real.pi)), mul_assoc,
      ← integral_mul_exp_eq_stdGaussian]
    exact mul_le_mul_of_nonneg_left (integral_mono h_int_c h_dom h_pt) ha0.le
  rw [h_mem_v.eLpNorm_eq_integral_rpow_norm hr_ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr0.le]
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
    hint_le (by positivity))).trans ?_
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (integral_nonneg fun _ => by positivity),
    ENNReal.ofReal_mul (by positivity),
    show ENNReal.ofReal ((∫ z : ℝ, ‖h_tilde z - P_tilde.eval (z : ℂ)‖ ^ r ∂stdGaussian) ^ r⁻¹) =
      eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) (ENNReal.ofReal r) stdGaussian by
      rw [h_memr.eLpNorm_eq_integral_rpow_norm hr_ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hr0.le]; rfl]
  exact mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le
    ((ENNReal.ofReal_le_ofReal hr2).trans_eq (ENNReal.ofReal_ofNat 2))) _

private lemma exists_poly_gaussian_approx_of_bdd_supp {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) (g : ℝ → ℂ) (hg_meas : Measurable g)
    (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ R) (hg_supp : ∀ y : ℝ, R < |y| → g y = 0) :
    ∃ P : ℂ[X],
      let φ : ℝ → ℂ := fun y : ℝ => P.eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
      eLpNorm (g - φ) 1 volume < ENNReal.ofReal ε ∧
        eLpNorm (g - φ) (ENNReal.ofReal p) volume < ENNReal.ofReal ε := by
  have hp0 : 0 < p := by linarith
  have ha0 : 0 < √p := Real.sqrt_pos.2 hp0
  let h_tilde : ℝ → ℂ := fun z => g (√p * z) * ↑(Real.exp (z ^ 2 / 2))
  have hB_mem : MemLp h_tilde 2 stdGaussian := MemLp.of_bound
    ((hg_meas.comp (measurable_const_mul _)).mul (by fun_prop)).aestronglyMeasurable
    (R * Real.exp ((R / √p) ^ 2 / 2)) (.of_forall fun z => by
      by_cases hz : |√p * z| ≤ R
      · rw [abs_mul, abs_of_pos ha0, ← le_div_iff₀' ha0] at hz
        have hsq : z ^ 2 ≤ (R / √p) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz 2
        dsimp only [h_tilde]
        rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul (hg_bd _) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le hR.le
      · simp only [h_tilde, hg_supp _ (lt_of_not_ge hz), zero_mul, norm_zero]
        positivity)
  let c (r : ℝ) : ℝ := (√(2 * Real.pi * p)) ^ r⁻¹
  let Cmax : ℝ := max (c 1) (c p)
  have hCmax : 0 < Cmax := lt_of_lt_of_le (by dsimp [c]; positivity) (le_max_left _ _)
  let δ : ℝ := ε / (2 * Cmax)
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  let h2 := hB_mem.mono_exponent (by norm_num : ENNReal.ofReal 2 ≤ 2)
  obtain ⟨P_tilde, hP_tilde⟩ := exists_polyToLpLM_dist_lt (p := 2) (by norm_num) le_rfl
    (h2.toLp h_tilde) δ (by positivity)
  have hP_eLp : eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian <
      ENNReal.ofReal δ := by
    have hae : ⇑(h2.toLp h_tilde - polyToLpLM 2 (by norm_num) P_tilde) =ᵐ[stdGaussian]
        h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ) := by
      filter_upwards [Lp.coeFn_sub _ (polyToLpLM 2 (by norm_num) P_tilde), h2.coeFn_toLp,
        coeFn_polyToLpLM (p := 2) (by norm_num) P_tilde] with z h1 h2' h3
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2', h3]
    rw [← ENNReal.ofReal_ofNat 2, ← eLpNorm_congr_ae hae]
    rw [Lp.norm_def] at hP_tilde
    exact (ENNReal.lt_ofReal_iff_toReal_lt (Lp.eLpNorm_lt_top _).ne).2 hP_tilde
  have hbound (r : ℝ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hc : c r ≤ Cmax) :
      eLpNorm (g - fun y : ℝ => (P_tilde.comp (Polynomial.C (((√p)⁻¹ : ℝ) : ℂ) *
          Polynomial.X)).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p))))
        (ENNReal.ofReal r) volume < ENNReal.ofReal ε := by
    calc _ ≤ ENNReal.ofReal (c r) *
            eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian :=
          eLpNorm_sub_poly_gaussian_le hp0 hr1 hr2 g hg_meas P_tilde
      _ ≤ ENNReal.ofReal Cmax *
            eLpNorm (h_tilde - fun z : ℝ => P_tilde.eval (z : ℂ)) 2 stdGaussian := by gcongr
      _ < ENNReal.ofReal Cmax * ENNReal.ofReal δ :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hCmax).ne' ENNReal.ofReal_ne_top hP_eLp
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_mul hCmax.le]
          congr 1
          dsimp only [δ]
          field_simp [hCmax.ne']
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)
  refine ⟨P_tilde.comp (Polynomial.C (((√p)⁻¹ : ℝ) : ℂ) * Polynomial.X), ?_,
    hbound p hp1.le hp2 (le_max_right _ _)⟩
  simpa only [ENNReal.ofReal_one] using hbound 1 le_rfl (by norm_num) (le_max_left _ _)

private lemma tendsto_eLpNorm_trunc_ball {f₀ : ℝ → ℂ} (hf0_m : Measurable f₀)
    {r : ℝ} (hr0 : 0 < r) (hfr : MemLp f₀ (ENNReal.ofReal r) volume) :
    Tendsto (fun n : ℕ => eLpNorm (f₀ - fun y =>
      if |y| ≤ (n + 1 : ℝ) ∧ ‖f₀ y‖ ≤ (n + 1 : ℝ) then f₀ y else 0) (ENNReal.ofReal r) volume)
      atTop (𝓝 0) := by
  let fn : ℕ → ℝ → ℂ := fun n y => if |y| ≤ (n + 1 : ℝ) ∧ ‖f₀ y‖ ≤ (n + 1 : ℝ) then f₀ y else 0
  have hfn_m (n : ℕ) : Measurable (fn n) := hf0_m.ite
    ((measurableSet_le continuous_abs.measurable measurable_const).inter
      (measurableSet_le hf0_m.norm measurable_const)) measurable_const
  have hbd (n : ℕ) (y : ℝ) : ‖f₀ y - fn n y‖ ≤ ‖f₀ y‖ := by dsimp only [fn]; split_ifs <;> simp
  have hpt (y : ℝ) : Tendsto (fun n => f₀ y - fn n y) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max |y| ‖f₀ y‖)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hle : max |y| ‖f₀ y‖ ≤ (n + 1 : ℝ) := hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hn)
    simp [fn, (le_max_left _ _).trans hle, (le_max_right _ _).trans hle]
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  have hint : Integrable (fun y : ℝ => ‖f₀ y‖ ^ r) volume := by
    simpa [ENNReal.toReal_ofReal hr0.le] using hfr.integrable_norm_rpow hr_ne ENNReal.ofReal_ne_top
  have ht_int : Tendsto (fun n => ∫ y : ℝ, ‖f₀ y - fn n y‖ ^ r) atTop (𝓝 0) :=
    (tendsto_integral_of_dominated_convergence (fun y => ‖f₀ y‖ ^ r)
      (fun n => ((hf0_m.sub (hfn_m n)).norm.pow_const r).aestronglyMeasurable) hint
      (fun n => .of_forall fun y =>
        (Real.norm_of_nonneg (by positivity)).trans_le
          (Real.rpow_le_rpow (norm_nonneg _) (hbd n y) hr0.le))
      (.of_forall fun y => by
        simpa [Real.zero_rpow hr0.ne'] using (hpt y).norm.rpow_const (Or.inr hr0.le))).trans
      (by simp)
  have heq (n : ℕ) : eLpNorm (f₀ - fn n) (ENNReal.ofReal r) volume =
      ENNReal.ofReal ((∫ y : ℝ, ‖f₀ y - fn n y‖ ^ r) ^ r⁻¹) := by
    rw [(hfr.mono (hf0_m.sub (hfn_m n)).aestronglyMeasurable
      (.of_forall (hbd n))).eLpNorm_eq_integral_rpow_norm hr_ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le]
    rfl
  change Tendsto (fun n => eLpNorm (f₀ - fn n) (ENNReal.ofReal r) volume) atTop (𝓝 0)
  simp_rw [heq]
  exact ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (by simpa [Real.zero_rpow (inv_pos.2 hr0).ne'] using
      ht_int.rpow_const (p := r⁻¹) (Or.inr (by positivity)))

private lemma exists_poly_gaussian_approx_one_and_p {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {f : ℝ → ℂ} (hf1 : Integrable f volume) (hfp : MemLp f (ENNReal.ofReal p) volume) :
    ∃ P : ℕ → ℂ[X],
      Tendsto (fun n =>
        eLpNorm (f - fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))) 1 volume)
        atTop (𝓝 0) ∧
      Tendsto (fun n =>
        eLpNorm (f - fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p))))
          (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  let f₀ : ℝ → ℂ := hf1.aestronglyMeasurable.mk f
  have hf_ae : f =ᵐ[volume] f₀ := hf1.aestronglyMeasurable.ae_eq_mk
  have hf0_m : Measurable f₀ := hf1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let fn : ℕ → ℝ → ℂ := fun n y => if |y| ≤ (n + 1 : ℝ) ∧ ‖f₀ y‖ ≤ (n + 1 : ℝ) then f₀ y else 0
  have hfn_m (n : ℕ) : Measurable (fn n) := hf0_m.ite
    ((measurableSet_le continuous_abs.measurable measurable_const).inter
      (measurableSet_le hf0_m.norm measurable_const)) measurable_const
  choose P hP using fun n : ℕ => exists_poly_gaussian_approx_of_bdd_supp hp1 hp2 (n + 1 : ℝ)
    (1 / (n + 1 : ℝ)) (by positivity) (by positivity) (fn n) (hfn_m n)
    (fun y => by
      dsimp only [fn]
      split_ifs with h
      · exact h.2
      · simp only [norm_zero]
        positivity)
    (fun y hy => ite_eq_right_iff.2 fun h => absurd h.1 (not_le_of_gt hy))
  have h_eps : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  let φ : ℕ → ℝ → ℂ := fun n y => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
  have hcombine (q' : ℝ≥0∞) (hq' : 1 ≤ q')
      (ht : Tendsto (fun n => eLpNorm (f₀ - fn n) q' volume) atTop (𝓝 0))
      (hPn : ∀ n, eLpNorm (fn n - φ n) q' volume < ENNReal.ofReal (1 / (n + 1 : ℝ))) :
      Tendsto (fun n => eLpNorm (f - φ n) q' volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht.add h_eps) (.of_forall fun _ => bot_le) (.of_forall fun n => ?_)
    rw [eLpNorm_congr_ae (hf_ae.mono fun y hy => show (f - φ n) y = (f₀ - φ n) y by simp [hy]),
      show f₀ - φ n = (f₀ - fn n) + (fn n - φ n) by abel]
    exact (eLpNorm_add_le hq').trans (add_le_add le_rfl (by simpa only [one_div] using (hPn n).le))
  exact ⟨P,
    hcombine 1 le_rfl (by
      simpa only [ENNReal.ofReal_one] using tendsto_eLpNorm_trunc_ball hf0_m one_pos (by
        simpa only [ENNReal.ofReal_one] using memLp_one_iff_integrable.2 (hf1.congr hf_ae)))
      (fun n => (hP n).1),
    hcombine (ENNReal.ofReal p) (by simpa using ENNReal.ofReal_le_ofReal hp1.le)
      (tendsto_eLpNorm_trunc_ball hf0_m (by linarith) (hfp.ae_eq hf_ae)) (fun n => (hP n).2)⟩

private lemma tendsto_fourier_of_tendsto_L1 {p : ℝ} (hp0 : 0 < p) {f : ℝ → ℂ}
    (hf : Integrable f volume) (P : ℕ → ℂ[X])
    (ht1 : Tendsto (fun n =>
      eLpNorm (f - fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))) 1 volume)
      atTop (𝓝 0)) (ξ : ℝ) :
    Tendsto (fun n =>
      𝓕 (fun (y : ℝ) => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))) ξ)
      atTop (𝓝 (𝓕 f ξ)) := by
  let φ : ℕ → ℝ → ℂ := fun n y => (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
  have hφ1 (n : ℕ) : Integrable (φ n) volume := memLp_one_iff_integrable.1 (by
    simpa only [ENNReal.ofReal_one] using memLp_poly_gaussian_volume hp0 one_pos (P n))
  have hint_ker {g : ℝ → ℂ} (hg : Integrable g volume) :
      Integrable (fun y : ℝ => cexp (↑(-2 * Real.pi * y * ξ) * I) * g y) volume :=
    hg.norm.mono' ((by fun_prop : Continuous _).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (.of_forall fun y => by rw [Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht1)
  have hsub : 𝓕 (φ n) ξ - 𝓕 f ξ = 𝓕 (φ n - f) ξ := by
    simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, Pi.sub_apply, mul_sub]
    exact (integral_sub (hint_ker (hφ1 n)) (hint_ker hf)).symm
  rw [hsub]
  refine (Real.norm_fourier_le_integral_norm _ _).trans_eq ?_
  change ∫ y, ‖(φ n - f) y‖ = (eLpNorm (f - φ n) 1 volume).toReal
  rw [show ∫ y, ‖(φ n - f) y‖ = ∫ y, ‖(f - φ n) y‖ from integral_congr_ae <| .of_forall fun y => by
      simp [norm_sub_rev],
    (memLp_one_iff_integrable.2 (hf.sub (hφ1 n))).eLpNorm_eq_integral_rpow_norm one_ne_zero
      ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, Real.rpow_one, inv_one]
  ennreal_to_real

private lemma tendsto_eLpNorm_of_sub_tendsto {p : ℝ} (hp1 : 1 ≤ p) {f : ℝ → ℂ} (φ : ℕ → ℝ → ℂ)
    (htp : Tendsto (fun n => eLpNorm (f - φ n) (ENNReal.ofReal p) volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (φ n) (ENNReal.ofReal p) volume) atTop
      (𝓝 (eLpNorm f (ENNReal.ofReal p) volume)) := by
  have hp1' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1
  have hsub : Tendsto (fun n => eLpNorm f (ENNReal.ofReal p) volume -
      eLpNorm (f - φ n) (ENNReal.ofReal p) volume) atTop
      (𝓝 (eLpNorm f (ENNReal.ofReal p) volume)) := by
    simpa using ENNReal.Tendsto.sub
      (tendsto_const_nhds (x := eLpNorm f (ENNReal.ofReal p) volume)) htp
      (Or.inr ENNReal.zero_ne_top)
  have hadd : Tendsto (fun n => eLpNorm f (ENNReal.ofReal p) volume +
      eLpNorm (f - φ n) (ENNReal.ofReal p) volume) atTop
      (𝓝 (eLpNorm f (ENNReal.ofReal p) volume)) := by
    simpa using (tendsto_const_nhds (x := eLpNorm f (ENNReal.ofReal p) volume) :
      Tendsto _ atTop _).add htp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub hadd
    (.of_forall fun n => tsub_le_iff_right.2 <| by
      have htri : eLpNorm f (ENNReal.ofReal p) volume ≤
          eLpNorm (f - φ n) (ENNReal.ofReal p) volume +
          eLpNorm (φ n) (ENNReal.ofReal p) volume := by
        conv_lhs => rw [show f = (f - φ n) + φ n by ext y; simp]
        exact eLpNorm_add_le hp1'
      rwa [add_comm] at htri)
    (.of_forall fun n => by
      conv_lhs => rw [show φ n = f + -(f - φ n) by ext y; simp]
      exact (eLpNorm_add_le hp1').trans_eq (by rw [eLpNorm_neg]))

/-- **Babenko-Beckner Sharp Hausdorff-Young Inequality (1D)** ([Beckner1975], Theorem 1,
eqs. `[5]`-`[6]`): for `1 < p ≤ 2` with Hölder conjugate `q` and integrable `f : ℝ → ℂ`,
`‖𝓕 f‖_{L^q(ℝ)} ≤ ((p^(1/p)) / (q^(1/q)))^(1/2) * ‖f‖_{L^p(ℝ)}`. -/
theorem eLpNorm_fourier_real_le_beckner {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (f : ℝ → ℂ) (hf : Integrable f volume) :
    eLpNorm (𝓕 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  by_cases h_inf : eLpNorm f (ENNReal.ofReal p) volume = ⊤
  · rw [h_inf, ENNReal.mul_top (ENNReal.ofReal_pos.2 (becknerConst_pos hpq.lt)).ne']
    exact le_top
  · have hfp : MemLp f (ENNReal.ofReal p) volume :=
      (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hp0).ne').2 (lt_top_iff_ne_top.2 h_inf)
    obtain ⟨P, ht1, htp⟩ := exists_poly_gaussian_approx_one_and_p hpq.lt hp2 hf hfp
    let φ : ℕ → ℝ → ℂ := fun (n : ℕ) (y : ℝ) =>
      (P n).eval (y : ℂ) * ↑(Real.exp (-y ^ 2 / (2 * p)))
    have hφ1 (n : ℕ) : Integrable (φ n) volume :=
      memLp_one_iff_integrable.1 (by
        dsimp only [φ]
        simpa only [ENNReal.ofReal_one] using memLp_poly_gaussian_volume hp0 one_pos (P n))
    have hq_pos : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
    have hq_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
    have h_eLp_lim := tendsto_eLpNorm_of_sub_tendsto hpq.lt.le φ htp
    have h_pt_enorm (ξ : ℝ) :
        Tendsto (fun n => ‖𝓕 (φ n) ξ‖ₑ ^ q) atTop (𝓝 (‖𝓕 f ξ‖ₑ ^ q)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp
        (continuous_eNorm.continuousAt.tendsto.comp
          (tendsto_fourier_of_tendsto_L1 hp0 hf P ht1 ξ))
    have h_fatou : ∫⁻ ξ : ℝ, ‖𝓕 f ξ‖ₑ ^ q ∂volume ≤
        (ENNReal.ofReal (becknerConst p) * eLpNorm f (ENNReal.ofReal p) volume) ^ q := by
      calc ∫⁻ ξ : ℝ, ‖𝓕 f ξ‖ₑ ^ q ∂volume
        _ = ∫⁻ ξ : ℝ, Filter.liminf (fun n => ‖𝓕 (φ n) ξ‖ₑ ^ q) atTop ∂volume := by
            simp_rw [fun ξ => (h_pt_enorm ξ).liminf_eq]
        _ ≤ Filter.liminf (fun n => ∫⁻ ξ : ℝ, ‖𝓕 (φ n) ξ‖ₑ ^ q ∂volume) atTop :=
            lintegral_liminf_le' fun n =>
              ((continuous_fourier_of_integrable (hφ1 n)).measurable.eNorm.pow_const
                q).aemeasurable
        _ ≤ Filter.liminf (fun n =>
              (ENNReal.ofReal (becknerConst p) * eLpNorm (φ n) (ENNReal.ofReal p) volume) ^ q)
              atTop := by
            refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_)
            have h_lhs : (eLpNorm (𝓕 (φ n)) (ENNReal.ofReal q) volume) ^ q =
                ∫⁻ ξ : ℝ, ‖𝓕 (φ n) ξ‖ₑ ^ q ∂volume := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_pos hq_top
                  (continuous_fourier_of_integrable (hφ1 n)).aestronglyMeasurable,
                ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
                ENNReal.rpow_one]
            rw [← h_lhs]
            exact ENNReal.rpow_le_rpow (eLpNorm_fourier_poly_gaussian_le hp2 hpq (P n)) hq0.le
        _ = (ENNReal.ofReal (becknerConst p) * eLpNorm f (ENNReal.ofReal p) volume) ^ q :=
            Tendsto.liminf_eq ((ENNReal.continuous_rpow_const.tendsto _).comp
              (ENNReal.Tendsto.const_mul h_eLp_lim (Or.inr ENNReal.ofReal_ne_top)))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_pos hq_top
        (continuous_fourier_of_integrable hf).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    calc (∫⁻ ξ : ℝ, ‖𝓕 f ξ‖ₑ ^ q ∂volume) ^ (1 / q)
      _ ≤ ((ENNReal.ofReal (becknerConst p) * eLpNorm f (ENNReal.ofReal p) volume) ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow h_fatou (by positivity)
      _ = ENNReal.ofReal (becknerConst p) * eLpNorm f (ENNReal.ofReal p) volume := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

end OneDimBabenkoBeckner

section HigherDimBabenkoBeckner

/-- The `n`-dimensional Fourier integral operator on `Fin n → ℝ`. -/
private noncomputable def fourierPiOp (n : ℕ) (f : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) : ℂ :=
  kernelOp volume
    (fun η x : Fin n → ℝ => ∏ i : Fin n, Complex.exp (↑(-2 * Real.pi * x i * η i) * I)) f ξ

private lemma aestronglyMeasurable_kernelOp_of_cont {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [TopologicalSpace α] [TopologicalSpace β] [OpensMeasurableSpace α]
    [OpensMeasurableSpace β] [SecondCountableTopologyEither β α] {μ : Measure α} {ν : Measure β}
    [SFinite μ] {K : β → α → ℂ} (hK : Continuous (Function.uncurry K)) {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (kernelOp μ K f) ν := by
  have : kernelOp μ K f = fun y => ∫ x, K y x * f x ∂μ := funext (kernelOp_apply μ K f)
  rw [this]
  exact AEStronglyMeasurable.integral_prod_right' (f := fun p : β × α => K p.1 p.2 * f p.2)
    (hK.aestronglyMeasurable.mul
      (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))

private lemma eLpNorm_fourierPiOp_succ {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (n : ℕ)
    (ih : ∀ f : (Fin n → ℝ) → ℂ, Integrable f volume →
      eLpNorm (fourierPiOp n f) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (becknerConst p ^ n) * eLpNorm f (ENNReal.ofReal p) volume)
    (f : (Fin (n + 1) → ℝ) → ℂ) (hf : Integrable f volume) :
    eLpNorm (fourierPiOp (n + 1) f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ (n + 1)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp_le_q : p ≤ q := hp2.trans (by nlinarith [hpq.mul_eq_add, hpq.lt])
  let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e₀ volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let K₁ : ℝ → ℝ → ℂ := fun ξ₁ y₁ => cexp (↑(-2 * Real.pi * y₁ * ξ₁) * I)
  let K₂ : (Fin n → ℝ) → (Fin n → ℝ) → ℂ :=
    fun ξ₂ y₂ => ∏ j : Fin n, cexp (↑(-2 * Real.pi * y₂ j * ξ₂ j) * I)
  have hf_c : Integrable (f ∘ e₀.symm) (volume.prod volume) :=
    (Measure.volume_eq_prod ℝ (Fin n → ℝ)) ▸ hmp.symm.integrable_comp_of_integrable hf
  have hK₁_n (ξ₁ y₁) : ‖K₁ ξ₁ y₁‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hK₂_n (ξ₂ y₂) : ‖K₂ ξ₂ y₂‖ = 1 := by
    simp only [K₂, norm_prod, Complex.norm_exp_ofReal_mul_I, Finset.prod_const_one]
  have hFub : ∀ᵐ η : ℝ × (Fin n → ℝ) ∂volume.prod volume,
      Integrable (fun z : ℝ × (Fin n → ℝ) => K₁ η.1 z.1 * K₂ η.2 z.2 * (f ∘ e₀.symm) z)
        (volume.prod volume) := .of_forall fun η =>
    hf_c.norm.mono' ((by fun_prop : Continuous _).aestronglyMeasurable.mul
      hf_c.aestronglyMeasurable)
      (.of_forall fun z => by simp [hK₁_n, hK₂_n])
  have hInt₁ : ∀ᵐ ξ₂ : Fin n → ℝ ∂volume,
      Integrable (fun y₁ : ℝ => kernelOp volume K₂ (fun y₂ => (f ∘ e₀.symm) (y₁, y₂)) ξ₂)
        volume := .of_forall fun ξ₂ =>
    hf_c.norm.integral_prod_left.mono' (by
      simp_rw [kernelOp_apply]
      exact AEStronglyMeasurable.integral_prod_right'
        (f := fun p : ℝ × (Fin n → ℝ) => K₂ ξ₂ p.2 * (f ∘ e₀.symm) p)
        ((by fun_prop : Continuous fun p : ℝ × (Fin n → ℝ) => K₂ ξ₂ p.2).aestronglyMeasurable.mul
          hf_c.aestronglyMeasurable)) <|
      .of_forall fun y₁ => by
        rw [kernelOp_apply]
        exact (norm_integral_le_integral_norm _).trans_eq <|
          integral_congr_ae <| .of_forall fun y₂ => by simp [hK₂_n]
  have hprod := eLpNorm_kernelOp_prod_le hpq.pos hp_le_q
    (C₁ := ENNReal.ofReal (becknerConst p)) (C₂ := ENNReal.ofReal (becknerConst p ^ n))
    (by fun_prop : Continuous (Function.uncurry K₁)).aestronglyMeasurable
    (by fun_prop : Continuous (Function.uncurry K₂)).aestronglyMeasurable
    (fun g₁ hg₁ => by
      rw [show kernelOp volume K₁ g₁ = 𝓕 g₁ from funext fun ξ₁ => by
        simp [kernelOp_apply, K₁, Real.fourier_real_eq_integral_exp_smul]]
      exact eLpNorm_fourier_real_le_beckner hp2 hpq g₁ hg₁)
    (fun g₂ hg₂ => ih g₂ hg₂) hf_c.aestronglyMeasurable hFub hInt₁ hf_c.prod_right_ae
  have hop : fourierPiOp (n + 1) f ∘ e₀.symm =
      kernelOp (volume.prod volume) (fun y x => K₁ y.1 x.1 * K₂ y.2 x.2) (f ∘ e₀.symm) := by
    ext ⟨ξ₁, ξ₂⟩
    simp only [Function.comp_apply, fourierPiOp, kernelOp_apply]
    rw [← Measure.volume_eq_prod, ← hmp.symm.integral_comp']
    refine integral_congr_ae <| .of_forall fun ⟨y₁, y₂⟩ => ?_
    simp [Fin.prod_univ_succ, K₁, K₂, e₀]
  have h_lm : AEStronglyMeasurable (fourierPiOp (n + 1) f) volume :=
    aestronglyMeasurable_kernelOp_of_cont (by fun_prop) hf.aestronglyMeasurable
  rw [← eLpNorm_comp_measurePreserving h_lm hmp.symm, hop,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp.symm,
    Measure.volume_eq_prod ℝ (Fin n → ℝ), pow_succ', ENNReal.ofReal_mul (becknerConst_nonneg p)]
  exact hprod

/-- **Babenko-Beckner Inequality on `Fin n → ℝ`** ([Beckner1975], Theorem 1): proved by induction
on `n` via `eLpNorm_kernelOp_prod_le` (Beckner's Lemma 2). -/
private theorem eLpNorm_fourierPiOp_le {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (n : ℕ) (f : (Fin n → ℝ) → ℂ) (hf : Integrable f volume) :
    eLpNorm (fourierPiOp n f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ n) * eLpNorm f (ENNReal.ofReal p) volume := by
  induction n with
  | zero =>
      have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
        rw [volume_pi, Measure.pi_of_empty]
        exact congrArg Measure.dirac (Subsingleton.elim _ _)
      have hop : fourierPiOp 0 f = fun _ => f 0 := funext fun _ => by
        simp [fourierPiOp, kernelOp_apply, hvol]
      have hfc : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
      rw [pow_zero, ENNReal.ofReal_one, one_mul, hop]
      conv_rhs => rw [hfc]
      simp [hvol, eLpNorm_const, (ENNReal.ofReal_pos.2 hpq.pos).ne',
        (ENNReal.ofReal_pos.2 hpq.symm.pos).ne', Measure.dirac_ne_zero]
  | succ n ih => exact eLpNorm_fourierPiOp_succ hp2 hpq n ih f hf

private lemma fourier_euclidean_eq_fourierPiOp (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (w : EuclideanSpace ℝ (Fin n)) :
    𝓕 f w = fourierPiOp n (f ∘ WithLp.toLp 2) (WithLp.ofLp w) := by
  have hmp_to : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  rw [Real.fourier_eq', fourierPiOp, kernelOp_apply,
    ← hmp_to.integral_comp' (f := MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (g := fun y : EuclideanSpace ℝ (Fin n) =>
        Complex.exp (↑(-2 * Real.pi * inner ℝ y w) * I) • f y)]
  congr 1; ext y
  have hy : (MeasurableEquiv.toLp 2 (Fin n → ℝ)) y = WithLp.toLp 2 y := rfl
  rw [hy, smul_eq_mul, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hsum : (↑(-2 * Real.pi * ∑ i : Fin n, w.ofLp i * y i) * I : ℂ) =
      ∑ i : Fin n, (↑(-2 * Real.pi * y i * w.ofLp i) * I : ℂ) := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, Complex.exp_sum]
  rfl

/-- **Babenko-Beckner Sharp Hausdorff-Young Inequality on `EuclideanSpace ℝ (Fin n)`**
([Beckner1975], Theorem 1). -/
theorem eLpNorm_fourier_euclidean_le_beckner {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : Integrable f volume) :
    eLpNorm (𝓕 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ n) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hmp_to := PiLp.volume_preserving_toLp (Fin n)
  have hmp_of := PiLp.volume_preserving_ofLp (Fin n)
  have hf_pi : Integrable (f ∘ WithLp.toLp 2) volume :=
    hmp_to.integrable_comp_of_integrable hf
  have hF_eq : 𝓕 f = (fourierPiOp n (f ∘ WithLp.toLp 2)) ∘ WithLp.ofLp :=
    funext (fourier_euclidean_eq_fourierPiOp n f)
  have hF_pi_meas : AEStronglyMeasurable (fourierPiOp n (f ∘ WithLp.toLp 2)) volume := by
    have : 𝓕 f ∘ WithLp.toLp 2 = fourierPiOp n (f ∘ WithLp.toLp 2) := by
      ext ξ; simp [hF_eq]
    rw [← this]
    exact ((continuous_fourier_of_integrable hf).measurable.comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable).aestronglyMeasurable
  rw [hF_eq, eLpNorm_comp_measurePreserving hF_pi_meas hmp_of,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp_to]
  exact eLpNorm_fourierPiOp_le hp2 hpq n _ hf_pi

/-- **Babenko-Beckner Sharp Hausdorff-Young Inequality on `V`** ([Beckner1975], Theorem 1):
for any finite-dimensional real inner product space `V`, `1 < p ≤ 2` with Hölder conjugate `q`,
and integrable `f : V → ℂ`,
`‖𝓕 f‖_{L^q(V)} ≤ (((p^(1/p)) / (q^(1/q)))^(1/2))^(finrank ℝ V) * ‖f‖_{L^p(V)}`. -/
theorem eLpNorm_fourier_le_beckner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : ℝ}
    (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q) (f : V → ℂ) (hf : Integrable f volume) :
    eLpNorm (𝓕 f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ V) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  let b := stdOrthonormalBasis ℝ V
  let A : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ≃ₗᵢ[ℝ] V := b.repr.symm
  have hmpA : MeasurePreserving A volume volume := A.measurePreserving
  have hmpB : MeasurePreserving A.symm volume volume := A.symm.measurePreserving
  have hfA : Integrable (f ∘ A) volume := hmpA.integrable_comp_of_integrable hf
  have hF_eq : 𝓕 f = (𝓕 (f ∘ A)) ∘ A.symm := by
    ext w
    rw [Function.comp_apply, Real.fourier_comp_linearIsometry A f (A.symm w),
      A.apply_symm_apply]
  have hFA_meas : AEStronglyMeasurable (𝓕 (f ∘ A)) volume :=
    (continuous_fourier_of_integrable hfA).aestronglyMeasurable
  rw [hF_eq, eLpNorm_comp_measurePreserving hFA_meas hmpB,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmpA]
  exact eLpNorm_fourier_euclidean_le_beckner hp2 hpq (Module.finrank ℝ V) (f ∘ A) hfA

end HigherDimBabenkoBeckner

section LpExtension

private lemma denseRange_toLpCLM_complex (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    DenseRange
      ⇑((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure V)).toLinearMap) := by
  have h_eq : (⇑((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure V)).toLinearMap)) =
      ⇑(SchwartzMap.toLpCLM ℝ ℂ (ENNReal.ofReal p) (volume : Measure V)) := by
    ext1 ψ
    exact (SchwartzMap.toLpCLM_apply (f := ψ)).trans
      (SchwartzMap.toLpCLM_apply (f := ψ)).symm
  rw [h_eq]
  exact SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top

private noncomputable def schwartzFourierLpLM (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] :
    𝓢(V, ℂ) →ₗ[ℂ] Lp ℂ (ENNReal.ofReal q) (volume : Measure V) :=
  ((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal q) (volume : Measure V)).comp
    (FourierTransform.fourierCLM ℂ 𝓢(V, ℂ))).toLinearMap

private lemma schwartzFourierLpLM_apply (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (ψ : 𝓢(V, ℂ)) :
    schwartzFourierLpLM V q ψ = (𝓕 ψ).toLp (ENNReal.ofReal q) volume := by
  rw [schwartzFourierLpLM, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    FourierTransform.fourierCLM_apply, SchwartzMap.toLpCLM_apply]

/-- Continuous linear extension of the Fourier transform `L^p(V) →L[ℂ] L^q(V)` on any
finite-dimensional real inner product space `V` for `1 < p ≤ 2` and Hölder conjugate `q`. -/
noncomputable def becknerFourierNDCLM (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : ℝ}
    (_hp2 : p ≤ 2) (_hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    Lp ℂ (ENNReal.ofReal p) (volume : Measure V) →L[ℂ]
      Lp ℂ (ENNReal.ofReal q) (volume : Measure V) :=
  (schwartzFourierLpLM V q).extendOfNorm
    (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap

/-- 1D specialization of `becknerFourierNDCLM` to `ℝ`. -/
noncomputable abbrev becknerFourierCLM {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    Lp ℂ (ENNReal.ofReal p) (volume : Measure ℝ) →L[ℂ]
      Lp ℂ (ENNReal.ofReal q) (volume : Measure ℝ) :=
  becknerFourierNDCLM ℝ hp2 hpq

private lemma schwartzFourierLpLM_norm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p q : ℝ} (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (ψ : 𝓢(V, ℂ)) :
    ‖schwartzFourierLpLM V q ψ‖ ≤
      becknerConst p ^ Module.finrank ℝ V *
        ‖(SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap ψ‖ := by
  have hC0 : 0 ≤ becknerConst p ^ Module.finrank ℝ V := pow_nonneg (becknerConst_nonneg p) _
  rw [schwartzFourierLpLM_apply]
  change ‖(𝓕 ψ : 𝓢(V, ℂ)).toLp (ENNReal.ofReal q) (volume : Measure V)‖ ≤
    becknerConst p ^ Module.finrank ℝ V * ‖ψ.toLp (ENNReal.ofReal p) (volume : Measure V)‖
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, SchwartzMap.fourier_coe]
  have hbd := eLpNorm_fourier_le_beckner hp2 hpq (ψ : V → ℂ) ψ.integrable
  have hψ_nt :=
    (ψ.memLp (ENNReal.ofReal p) (ENNReal.ofReal_pos.2 hpq.pos).ne' volume).eLpNorm_lt_top.ne
  ennreal_to_real using hbd

/-- Operator norm bound for `becknerFourierNDCLM`:
`‖becknerFourierNDCLM V‖ ≤ becknerConst p ^ finrank ℝ V`. -/
theorem norm_becknerFourierNDCLM_le (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : ℝ}
    (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ‖becknerFourierNDCLM V hp2 hpq‖ ≤ becknerConst p ^ Module.finrank ℝ V := by
  unfold becknerFourierNDCLM
  exact (schwartzFourierLpLM V q).opNorm_extendOfNorm_le
    (e := (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap)
    (denseRange_toLpCLM_complex V) (pow_nonneg (becknerConst_nonneg p) _)
    (schwartzFourierLpLM_norm_le hp2 hpq)

/-- Operator norm bound for 1D `becknerFourierCLM`: `‖becknerFourierCLM‖ ≤ becknerConst p`. -/
theorem norm_becknerFourierCLM_le {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ‖becknerFourierCLM hp2 hpq‖ ≤ becknerConst p := by
  simpa using norm_becknerFourierNDCLM_le ℝ hp2 hpq

/-- `becknerFourierNDCLM` maps the `L^p` class of a Schwartz function `ψ` to `(𝓕 ψ).toLp`. -/
theorem becknerFourierNDCLM_schwartz (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : ℝ}
    (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (ψ : 𝓢(V, ℂ)) :
    becknerFourierNDCLM V hp2 hpq (ψ.toLp (ENNReal.ofReal p) volume) =
      (𝓕 ψ).toLp (ENNReal.ofReal q) volume := by
  have heq : becknerFourierNDCLM V hp2 hpq
      ((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap ψ) =
      schwartzFourierLpLM V q ψ := by
    unfold becknerFourierNDCLM
    exact (schwartzFourierLpLM V q).extendOfNorm_eq
      (e := (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) volume).toLinearMap)
      (denseRange_toLpCLM_complex V)
      ⟨becknerConst p ^ Module.finrank ℝ V, schwartzFourierLpLM_norm_le hp2 hpq⟩ ψ
  have h_toLp : (SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure V)).toLinearMap ψ =
      ψ.toLp (ENNReal.ofReal p) volume := rfl
  rw [h_toLp, schwartzFourierLpLM_apply] at heq
  exact heq

/-- `eLpNorm` form of `norm_becknerFourierNDCLM_le`. -/
theorem eLpNorm_becknerFourierNDCLM_le (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {p q : ℝ}
    (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure V)) :
    eLpNorm (becknerFourierNDCLM V hp2 hpq f : V → ℂ) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p ^ Module.finrank ℝ V) *
        eLpNorm (f : V → ℂ) (ENNReal.ofReal p) volume := by
  have hnorm : ‖becknerFourierNDCLM V hp2 hpq f‖ ≤
      becknerConst p ^ Module.finrank ℝ V * ‖f‖ :=
    (becknerFourierNDCLM V hp2 hpq).le_opNorm f |>.trans
      (mul_le_mul_of_nonneg_right (norm_becknerFourierNDCLM_le V hp2 hpq) (norm_nonneg f))
  rw [Lp.norm_def, Lp.norm_def] at hnorm
  have hC0 : 0 ≤ becknerConst p ^ Module.finrank ℝ V := pow_nonneg (becknerConst_nonneg p) _
  have h1 := (Lp.eLpNorm_lt_top (becknerFourierNDCLM V hp2 hpq f)).ne
  have h2 := (Lp.eLpNorm_lt_top f).ne
  ennreal_to_real
  exact hnorm

/-- 1D `eLpNorm` bound for `becknerFourierCLM`. -/
theorem eLpNorm_becknerFourierCLM_le {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure ℝ)) :
    eLpNorm (becknerFourierCLM hp2 hpq f : ℝ → ℂ) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (becknerConst p) * eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) volume := by
  simpa using eLpNorm_becknerFourierNDCLM_le ℝ hp2 hpq f

/-- `becknerFourierNDCLM` agrees with the tempered-distribution Fourier transform on `L^p(V)`. -/
theorem toTemperedDistribution_becknerFourierNDCLM (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p q : ℝ} (hp2 : p ≤ 2) (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℂ (ENNReal.ofReal p) (volume : Measure V)) :
    Lp.toTemperedDistribution (becknerFourierNDCLM V hp2 hpq f) =
      𝓕 (Lp.toTemperedDistribution f) := by
  let L₁ : Lp ℂ (ENNReal.ofReal p) (volume : Measure V) → 𝓢'(V, ℂ) :=
    fun g => Lp.toTemperedDistribution (becknerFourierNDCLM V hp2 hpq g)
  let L₂ : Lp ℂ (ENNReal.ofReal p) (volume : Measure V) → 𝓢'(V, ℂ) :=
    fun g => 𝓕 (Lp.toTemperedDistribution g)
  have hL₁ : Continuous L₁ :=
    (Lp.toTemperedDistributionCLM ℂ (volume : Measure V) (ENNReal.ofReal q)).continuous.comp
      (becknerFourierNDCLM V hp2 hpq).continuous
  have hL₂ : Continuous L₂ :=
    (ContinuousFourier.continuous_fourier (E := 𝓢'(V, ℂ))).comp
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure V) (ENNReal.ofReal p)).continuous
  have h_eq : L₁ = L₂ :=
    (denseRange_toLpCLM_complex V).equalizer hL₁ hL₂ (funext fun ψ => by
      dsimp only [L₁, L₂, Function.comp_apply]
      have h_arg :
          ((SchwartzMap.toLpCLM ℂ ℂ (ENNReal.ofReal p) (volume : Measure V)).toLinearMap) ψ =
            ψ.toLp (ENNReal.ofReal p) volume := rfl
      rw [h_arg, becknerFourierNDCLM_schwartz V hp2 hpq ψ,
        Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq,
        TemperedDistribution.fourier_toTemperedDistributionCLM_eq])
  exact congrFun h_eq f

private lemma ae_eq_of_forall_schwartz_integral_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f g : V → ℂ} (hf_loc : LocallyIntegrable f volume) (hg_loc : LocallyIntegrable g volume)
    (hInt_f : ∀ ψ : 𝓢(V, ℂ), Integrable (fun x : V => ψ x • f x) volume)
    (hInt_g : ∀ ψ : 𝓢(V, ℂ), Integrable (fun x : V => ψ x • g x) volume)
    (hEq : ∀ ψ : 𝓢(V, ℂ), ∫ x : V, ψ x • f x = ∫ x : V, ψ x • g x) :
    f =ᵐ[volume] g := by
  have hdiff : f - g =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf_loc.sub hg_loc) fun φ hφ hsupp => ?_
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ φ) := by fun_prop
    have hsupp_c : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hsupp.comp_left rfl
    let ψ : 𝓢(V, ℂ) := hsupp_c.toSchwartzMap hcd
    have h_sub : (fun x : V => φ x • (f - g) x) =
        fun x : V => ψ x • f x - ψ x • g x := by
      ext x; simp [ψ, Pi.sub_apply, real_smul, smul_eq_mul, mul_sub]
    rw [h_sub, integral_sub (hInt_f ψ) (hInt_g ψ), hEq ψ, sub_self]
  exact hdiff.mono fun x hx => sub_eq_zero.1 hx

private lemma fourier_integral_pairing_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f₁ : Lp ℂ 1 (volume : Measure V)) (ψ : 𝓢(V, ℂ)) :
    ∫ ξ : V, ψ ξ • (Real.Lp.fourierTransform f₁ : V → ℂ) ξ =
      ∫ x : V, (𝓕 ψ x) • (f₁ : V → ℂ) x := by
  have h1_int : Integrable (f₁ : V → ℂ) volume := memLp_one_iff_integrable.1 (Lp.memLp f₁)
  have h_psi : Integrable (ψ : V → ℂ) (volume : Measure V) := ψ.integrable
  have h_fub : Integrable (Function.uncurry fun ξ x : V =>
      Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * I) * (ψ ξ * (f₁ : V → ℂ) x))
      (volume.prod volume) := by
    refine (h_psi.mul_prod h1_int).norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul
        (continuous_inner.comp (continuous_snd.prodMk continuous_fst)))).mul
        continuous_const)).aestronglyMeasurable.mul
        ((ψ.continuous.comp continuous_fst).aestronglyMeasurable.mul
          (h1_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
    · dsimp only [Function.uncurry]
      rw [Complex.norm_mul, show (↑(-2 * Real.pi * inner ℝ p.2 p.1) * I : ℂ) =
          (((-2 * Real.pi * inner ℝ p.2 p.1 : ℝ) : ℂ) * I) by rfl,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_mul]
  calc ∫ ξ : V, ψ ξ • (Real.Lp.fourierTransform f₁ : V → ℂ) ξ
    _ = ∫ ξ : V, ∫ x : V,
          Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * I) * (ψ ξ * (f₁ : V → ℂ) x) := by
        congr 1; ext ξ
        rw [Real.Lp.fourierTransform_apply, Real.fourier_eq']
        simp_rw [smul_eq_mul]
        rw [← integral_const_mul]
        congr 1; ext x; ring
    _ = ∫ x : V, ∫ ξ : V,
          Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * I) * (ψ ξ * (f₁ : V → ℂ) x) :=
        integral_integral_swap h_fub
    _ = ∫ x : V, (𝓕 ψ x) • (f₁ : V → ℂ) x := by
        congr 1; ext x
        rw [SchwartzMap.fourier_coe, Real.fourier_eq']
        simp_rw [smul_eq_mul]
        rw [← integral_mul_const]
        congr 1; ext ξ
        rw [real_inner_comm]
        ring

private lemma holderTriple_ofReal {p q : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : Real.HolderConjugate p q) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
    ← ENNReal.ofReal_add (inv_pos.2 hp0).le (inv_pos.2 hq0).le,
    hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]

private lemma becknerFourierNDCLM_ae_eq_of_pairing (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (fp : Lp ℂ (ENNReal.ofReal p) (volume : Measure V)) {g : V → ℂ}
    (hg_loc : LocallyIntegrable g volume)
    (hInt_g : ∀ ψ : 𝓢(V, ℂ), Integrable (fun x : V => ψ x • g x) volume)
    (hpair : ∀ ψ : 𝓢(V, ℂ), ∫ ξ : V, ψ ξ • g ξ = (Lp.toTemperedDistribution fp) (𝓕 ψ)) :
    (becknerFourierNDCLM V hp2 hpq fp : V → ℂ) =ᵐ[volume] g := by
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 :=
    holderTriple_ofReal hpq.pos hpq.symm.pos hpq
  refine ae_eq_of_forall_schwartz_integral_eq ((Lp.memLp _).locallyIntegrable Fact.out) hg_loc
    (fun ψ => (ψ.memLp (ENNReal.ofReal p) (ENNReal.ofReal_pos.2 hpq.pos).ne'
      volume).integrable_mul (Lp.memLp _)) hInt_g fun ψ => ?_
  rw [← Lp.toTemperedDistribution_apply, toTemperedDistribution_becknerFourierNDCLM,
    TemperedDistribution.fourier_apply, hpair]

/-- Compatibility of `becknerFourierNDCLM` with Mathlib's `L^1` Fourier transform on `L^1 ∩ L^p`. -/
theorem becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_one (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f₁ : Lp ℂ 1 (volume : Measure V)) (fp : Lp ℂ (ENNReal.ofReal p) (volume : Measure V))
    (h_ae : (f₁ : V → ℂ) =ᵐ[volume] (fp : V → ℂ)) :
    (becknerFourierNDCLM V hp2 hpq fp : V → ℂ) =ᵐ[volume]
      (Real.Lp.fourierTransform f₁ : V → ℂ) :=
  becknerFourierNDCLM_ae_eq_of_pairing V hp2 hpq fp
    (Real.Lp.fourierTransform f₁).continuous.locallyIntegrable
    (fun ψ => ψ.integrable.mul_bdd (Real.Lp.fourierTransform f₁).continuous.aestronglyMeasurable
      (.of_forall fun x => (Real.Lp.fourierTransform f₁).norm_coe_le_norm x))
    fun ψ => by
      rw [fourier_integral_pairing_eq f₁ ψ, Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (h_ae.mono fun x hx => by simp [hx])

/-- Compatibility of `becknerFourierNDCLM` with Mathlib's `L^2` unitary Fourier transform
`MeasureTheory.Lp.fourierTransformₗᵢ` on `L^2 ∩ L^p`. -/
theorem becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_two (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f₂ : Lp ℂ 2 (volume : Measure V)) (fp : Lp ℂ (ENNReal.ofReal p) (volume : Measure V))
    (h_ae : (f₂ : V → ℂ) =ᵐ[volume] (fp : V → ℂ)) :
    (becknerFourierNDCLM V hp2 hpq fp : V → ℂ) =ᵐ[volume]
      ((MeasureTheory.Lp.fourierTransformₗᵢ V ℂ f₂ : Lp ℂ 2 (volume : Measure V)) : V → ℂ) :=
  becknerFourierNDCLM_ae_eq_of_pairing V hp2 hpq fp ((Lp.memLp _).locallyIntegrable (by norm_num))
    (fun ψ => (ψ.memLp 2 (by norm_num) volume).integrable_mul (Lp.memLp _))
    fun ψ => by
      rw [← Lp.toTemperedDistribution_apply,
        show Lp.toTemperedDistribution ((MeasureTheory.Lp.fourierTransformₗᵢ V ℂ) f₂) =
          𝓕 (Lp.toTemperedDistribution f₂) from (Lp.fourier_toTemperedDistribution_eq f₂).symm,
        TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
        Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (h_ae.mono fun x hx => by simp [hx])

end LpExtension

section SaturationWitnesses

private lemma memLp_ofReal_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f : Lp ℂ 2 (volume : Measure V)) :
    MemLp (f : V → ℂ) (ENNReal.ofReal 2) volume := by
  rw [ENNReal.ofReal_ofNat 2]
  exact Lp.memLp f

-- Plancherel saturation witness at `p = 2` on any finite-dimensional real inner product space `V`.
private example (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Fact (1 ≤ ENNReal.ofReal 2)] (f : Lp ℂ 2 (volume : Measure V)) :
    becknerConst 2 ^ Module.finrank ℝ V = 1 ∧
      ‖becknerFourierNDCLM V (p := 2) (q := 2) le_rfl
        Real.HolderConjugate.two_two
        ((memLp_ofReal_two f).toLp (f : V → ℂ))‖ = ‖f‖ := by
  let fp : Lp ℂ (ENNReal.ofReal 2) (volume : Measure V) :=
    (memLp_ofReal_two f).toLp (f : V → ℂ)
  have hae : (f : V → ℂ) =ᵐ[volume] (fp : V → ℂ) := (MemLp.coeFn_toLp (memLp_ofReal_two f)).symm
  refine ⟨by rw [becknerConst_two, one_pow], ?_⟩
  have hF := becknerFourierNDCLM_ae_eq_fourierTransform_of_memLp_two V le_rfl
    Real.HolderConjugate.two_two f fp hae
  rw [Lp.norm_def, eLpNorm_congr_ae hF, ENNReal.ofReal_ofNat 2, ← Lp.norm_def]
  simp

-- Gaussian saturation witness: `g(x) = exp(-π x^2)` achieves exact equality in 1D Babenko-Beckner
-- for every Hölder conjugate pair `(p, q)`.
private example {p q : ℝ} (hpq : Real.HolderConjugate p q) :
    let g : ℝ → ℂ := fun x => Complex.exp (-↑Real.pi * ↑x ^ 2)
    eLpNorm (𝓕 g) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (becknerConst p) * eLpNorm g (ENNReal.ofReal p) volume := by
  intro g
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hF : 𝓕 g = g := by
    simpa [g] using fourier_gaussian_pi (b := 1) (by norm_num)
  have hnorm_r {r : ℝ} (hr0 : 0 < r) :
      eLpNorm g (ENNReal.ofReal r) volume = ENNReal.ofReal (r ^ (-(1 / (2 * r)))) := by
    have h_eq : (fun x : ℝ => ‖g x‖ ^ r) = fun x : ℝ => Real.exp (-(Real.pi * r) * x ^ 2) := by
      ext x
      dsimp only [g]
      rw [Complex.norm_exp]
      have hre : (-(Real.pi : ℂ) * (x : ℂ) ^ 2).re = -(Real.pi * x ^ 2) := by norm_cast; ring
      rw [hre, ← Real.exp_mul]
      congr 1; ring
    have h_int : Integrable (fun x : ℝ => ‖g x‖ ^ r) volume := by
      rw [h_eq]
      exact integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hr0)
    have hmem : MemLp g (ENNReal.ofReal r) volume :=
      memLp_of_integrable_norm_rpow hr0
        (by dsimp only [g]; fun_prop : Continuous g).aestronglyMeasurable h_int
    rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le, h_eq, integral_gaussian (Real.pi * r),
      show Real.pi / (Real.pi * r) = r⁻¹ by field_simp [Real.pi_ne_zero],
      Real.sqrt_eq_rpow, Real.inv_rpow hr0.le, ← Real.rpow_neg hr0.le, ← Real.rpow_mul hr0.le]
    congr 1
    field_simp [hr0.ne']
  rw [hF, hnorm_r hq0, hnorm_r hp0, ← ENNReal.ofReal_mul (becknerConst_nonneg p),
    becknerConst_eq hpq]
  congr 1
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hp0.le,
    ← Real.rpow_mul hq0.le, div_eq_mul_inv (p ^ _), ← Real.rpow_neg hq0.le]
  symm
  calc p ^ (1 / p * (1 / 2)) * q ^ (-(1 / q * (1 / 2))) * p ^ (-(1 / (2 * p)))
    _ = (p ^ (1 / p * (1 / 2)) * p ^ (-(1 / (2 * p)))) * q ^ (-(1 / q * (1 / 2))) := by ring
    _ = p ^ (1 / p * (1 / 2) + -(1 / (2 * p))) * q ^ (-(1 / q * (1 / 2))) := by
        rw [← Real.rpow_add hp0]
    _ = q ^ (-(1 / (2 * q))) := by
        have hexp : 1 / p * (1 / 2) + -(1 / (2 * p)) = 0 := by field_simp [hp0.ne']; ring
        rw [hexp, Real.rpow_zero, one_mul]
        congr 1
        ring

end SaturationWitnesses

end

end Cslib.ForMathlib.Analysis.Fourier
