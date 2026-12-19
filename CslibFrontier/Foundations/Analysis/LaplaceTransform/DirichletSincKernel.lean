/-
Copyright (c) 2026 Robby Sneiderman, PrimeNumberTheoremAnd, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Truncated Fourier Inversion and the Dirichlet Sinc Kernel

This module provides the symmetric truncated inverse Fourier transform (`fourierInvTrunc`) and
unregistered `L¹` and Dini-type principal-value Fourier inversion steps after `[Perron1908]`
(which uses the symmetric vertical-line truncation convention in §5, eq. (35)). For an integrable
function `f` satisfying a local quotient integrability (Dini-type) condition on `(-R, R)` around
`x` (`0 < R`), the module establishes the exact finite-height Dirichlet sinc-kernel identity for
all `T : ℝ` and the unconditional convergence `fourierInvTrunc (𝓕 f) x T → f x` as `T → ∞` (via
private internal lemmas for the Dirichlet sinc-kernel convolution, Abelian evaluation of the
Dirichlet integral, and sine-form Riemann–Lebesgue lemma), without requiring `𝓕 f ∈ L¹`. These
declarations are library infrastructure and are not registered as formalizations of Perron's
Dirichlet-series theorem.

Adapted from `LaplaceInversion.lean` in `AlexKontorovich/PrimeNumberTheoremAnd`
(commit `471f10c8164d59ed782680c5cd5d884e632e43c9`).

## Main definitions

* `Cslib.ForMathlib.Analysis.fourierInvTrunc`: symmetric truncated inverse Fourier integral
  `(1 / (2 * π)) • ∫ t in (-T)..T, exp (t * x * I) • F (t / (2 * π))`.

## Main results

* `Cslib.ForMathlib.Analysis.fourierInvTrunc_fourier_eq_sinc_kernel`: exact finite-height identity
  between `fourierInvTrunc (𝓕 f) x T` (`f ∈ L¹`, any `T : ℝ`) and the Dirichlet sinc-kernel
  convolution.
* `Cslib.ForMathlib.Analysis.fourierInvTrunc_tendsto_of_integrable_local_quotient`: unconditional
  principal-value Fourier inversion `fourierInvTrunc (𝓕 f) x T → f x` under `f ∈ L¹` and local
  integrability of `u ↦ u⁻¹ • (f (x - u) - f x)` on `(-R, R)` (`0 < R`).

## References

* [Perron1908], §5, eq. (35), p. 122 (GDZ PDF p. 29), for the symmetric principal-value
  vertical-line truncation convention `lim_{h → ∞} ∫_{a-ih}^{a+ih}`.
-/

public section

namespace Cslib.ForMathlib.Analysis

open Real Complex Set MeasureTheory Filter FourierTransform
open scoped FourierTransform Topology

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The symmetric truncated inverse Fourier integral at height `T`,
`(2π)⁻¹ • ∫ t in (-T)..T, exp (t * x * I) • F (t / (2π))`. -/
@[expose] def fourierInvTrunc (F : ℝ → E) (x T : ℝ) : E :=
  (1 / (2 * π) : ℝ) •
    ∫ t in (-T)..T, Complex.exp (((t * x : ℝ) : ℂ) * I) • F (t / (2 * π))

private theorem integrable_truncated_fourier_kernel_prod
    {f : ℝ → E} (hf : Integrable f) (x T : ℝ) :
    Integrable
      (fun z : ℝ × ℝ => Complex.exp (((z.1 * (x - z.2) : ℝ) : ℂ) * I) • f z.2)
      ((volume.restrict (Set.uIoc (-T) T)).prod volume) := by
  have hprod := (MeasureTheory.integrable_const (1 : ℂ) :
      Integrable (fun _ : ℝ => (1 : ℂ))
        (volume.restrict (Set.Ioc (min (-T) T) (max (-T) T)))).smul_prod hf
  rw [Set.uIoc]
  refine hprod.mono ?_ (Eventually.of_forall fun z => ?_)
  · exact ((by fun_prop : Continuous
        (fun z : ℝ × ℝ => Complex.exp (((z.1 * (x - z.2) : ℝ) : ℂ) * I))).aestronglyMeasurable).smul
      hf.aestronglyMeasurable.comp_snd
  · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp

private theorem integral_exp_mul_I_scaled_sinc (a T : ℝ) :
    ∫ t in (-T)..T, Complex.exp (((t * a : ℝ) : ℂ) * I) =
      (2 * T * Real.sinc (T * a) : ℂ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Real.sinc_zero]
    ring
  have h := intervalIntegral.integral_comp_mul_right
    (fun t : ℝ => Complex.exp ((t : ℂ) * I)) ha (a := -T) (b := T)
  simp only [neg_mul] at h
  rw [h, integral_exp_mul_I_eq_sinc, Complex.real_smul]
  push_cast
  field_simp

/-- Exact finite-height identity: for `f ∈ L¹` and any `T : ℝ`, the truncated inverse Fourier
integral of `𝓕 f` equals the Dirichlet sinc-kernel convolution
`(2π)⁻¹ • ∫ y, (2 * T * sinc (T * (x - y))) • f y`. -/
theorem fourierInvTrunc_fourier_eq_sinc_kernel
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) (x T : ℝ) :
    fourierInvTrunc (𝓕 f) x T =
      (1 / (2 * π) : ℝ) • ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y := by
  have hswap_inner : ∀ t : ℝ,
      Complex.exp (((t * x : ℝ) : ℂ) * I) • 𝓕 f (t / (2 * π)) =
        ∫ y : ℝ, Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) • f y := fun t => by
    rw [Real.fourier_real_eq_integral_exp_smul, ← MeasureTheory.integral_smul]
    congr with y
    rw [← smul_assoc, smul_eq_mul, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  calc
    fourierInvTrunc (𝓕 f) x T
        = (1 / (2 * π) : ℝ) •
            ∫ t in (-T)..T, ∫ y : ℝ, Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) • f y := by
          unfold fourierInvTrunc
          exact congrArg _ (intervalIntegral.integral_congr fun t _ => hswap_inner t)
    _ = (1 / (2 * π) : ℝ) •
          ∫ y : ℝ, ∫ t in (-T)..T, Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) • f y :=
        congrArg _ (MeasureTheory.intervalIntegral_integral_swap
          (f := fun t y => Complex.exp (((t * (x - y) : ℝ) : ℂ) * I) • f y)
          (integrable_truncated_fourier_kernel_prod hf x T))
    _ = (1 / (2 * π) : ℝ) • ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y := by
        congr 1
        congr with y
        rw [intervalIntegral.integral_smul_const, integral_exp_mul_I_scaled_sinc]

/-- Conditional reduction step: reduces convergence of `fourierInvTrunc (𝓕 f) x T` for `f ∈ L¹`
to convergence `hdir` of the Dirichlet sinc-kernel convolution (via
`fourierInvTrunc_fourier_eq_sinc_kernel`). This step assumes `hdir` and does not by itself prove a
cited inversion endpoint; see `fourierInvTrunc_tendsto_of_integrable_local_quotient` for an
unconditional `L¹` and Dini-type inversion step. -/
private theorem fourierInvTrunc_tendsto_of_sinc_kernel
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) {x : ℝ}
    (hdir : Tendsto
      (fun T : ℝ =>
        (1 / (2 * π) : ℝ) •
          ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y)
      atTop (𝓝 (f x))) :
    Tendsto (fun T : ℝ => fourierInvTrunc (𝓕 f) x T) atTop (𝓝 (f x)) :=
  hdir.congr fun T => (fourierInvTrunc_fourier_eq_sinc_kernel hf x T).symm

private theorem integral_Ioi_exp_neg_mul_const (a x : ℝ) (hx : 0 < x) :
    ∫ u : ℝ in Set.Ioi a, Real.exp (-u * x) = Real.exp (-a * x) / x := by
  have h := integral_exp_mul_Ioi (a := -x) (neg_lt_zero.mpr hx) a
  simpa [neg_mul, mul_comm, neg_div_neg_eq] using h

private theorem integral_Ioi_exp_neg_mul_sin (a : ℝ) (ha : 0 < a) :
    ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) * Real.sin x = 1 / (a ^ 2 + 1) := by
  let z : ℂ := (-(a : ℂ)) + Complex.I
  have hzre : z.re < 0 := by simp [z, ha]
  have hpoint : (fun x : ℝ => Real.exp (-a * x) * Real.sin x) =
      fun x : ℝ => (Complex.exp (z * x)).im := by
    funext x
    simp [z, Complex.exp_im, mul_add, mul_comm]
  rw [hpoint, show (∫ x : ℝ in Set.Ioi 0, (Complex.exp (z * x)).im) =
      (∫ x : ℝ in Set.Ioi 0, Complex.exp (z * x)).im by
        simpa using integral_im (integrableOn_exp_mul_complex_Ioi hzre 0),
    integral_exp_mul_complex_Ioi hzre 0]
  simp [z, Complex.div_im, Complex.normSq]
  ring

private theorem integrable_exp_neg_mul_sin_prod_Ioi (a : ℝ) (ha : 0 < a) :
    Integrable
      (Function.uncurry (fun x u : ℝ => Real.exp (-u * x) * Real.sin x))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi a))) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let ν := volume.restrict (Set.Ioi a)
  have h_exp : ∀ x : ℝ, 0 < x → Integrable (fun u : ℝ => Real.exp (-u * x)) ν := fun x hx => by
    change IntegrableOn (fun u : ℝ => Real.exp (-u * x)) (Set.Ioi a)
    simpa [mul_comm] using integrableOn_exp_mul_Ioi (a := -x) (neg_lt_zero.mpr hx) a
  have hsm : AEStronglyMeasurable
      (Function.uncurry (fun x u : ℝ => Real.exp (-u * x) * Real.sin x)) (μ.prod ν) := by
    fun_prop
  refine (integrable_prod_iff hsm).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (h_exp x hx).mul_const (Real.sin x)
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mono'
      hsm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp [Function.uncurry]
    rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    simp_rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [integral_mul_const, integral_Ioi_exp_neg_mul_const a x hx, div_mul_comm]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      ((div_le_one hx).mpr (by simpa [abs_of_pos hx] using Real.abs_sin_le_abs (x := x)))

private theorem integral_Ioi_exp_neg_mul_sinc_eq_arctan_inv (a : ℝ) (ha : 0 < a) :
    ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) * Real.sinc x = Real.arctan a⁻¹ := by
  calc ∫ x : ℝ in Set.Ioi 0, Real.exp (-a * x) * Real.sinc x
      = ∫ x : ℝ in Set.Ioi 0, ∫ u : ℝ in Set.Ioi a, Real.exp (-u * x) * Real.sin x := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [integral_mul_const, integral_Ioi_exp_neg_mul_const a x hx, Real.sinc_of_ne_zero hx.ne']
        field_simp [hx.ne']
    _ = ∫ u : ℝ in Set.Ioi a, ∫ x : ℝ in Set.Ioi 0, Real.exp (-u * x) * Real.sin x := by
        simpa [Function.uncurry] using
          integral_integral_swap (integrable_exp_neg_mul_sin_prod_Ioi a ha)
    _ = ∫ u : ℝ in Set.Ioi a, (1 + u ^ 2)⁻¹ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [integral_Ioi_exp_neg_mul_sin u (lt_trans ha hu), one_div, add_comm]
    _ = Real.arctan a⁻¹ := by
        rw [integral_Ioi_inv_one_add_sq, Real.arctan_inv_of_pos ha]

private theorem integrableOn_exp_neg_mul_sinc (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => Real.exp (-a * x) * Real.sinc x) (Set.Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mono' (by fun_prop)
    (Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sinc_le_one x))

private theorem norm_intervalIntegral_exp_neg_mul_sinc_le
    {a R B : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hRB : R ≤ B) :
    ‖∫ x in R..B, Real.exp (-a * x) * Real.sinc x‖ ≤ 2 * R⁻¹ := by
  have hpos : ∀ x ∈ Set.uIcc R B, 0 < x := fun x hx => hR.trans_le (Set.uIcc_of_le hRB ▸ hx).1
  let u : ℝ → ℝ := fun x => Real.exp (-a * x) * x⁻¹
  let g : ℝ → ℝ := fun x => a * Real.exp (-a * x) * x⁻¹ + Real.exp (-a * x) * (x ^ 2)⁻¹
  have hu : ∀ x ∈ Set.uIcc R B, HasDerivAt u (-g x) x := fun x hx => by
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-a * y)) (-a * Real.exp (-a * x)) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).const_mul a).neg).exp
    convert hexp.mul (hasDerivAt_inv (hpos x hx).ne') using 1
    simp only [g]
    ring
  have hg : IntervalIntegrable g volume R B :=
    ContinuousOn.intervalIntegrable fun x hx => by
      have hx0 := (hpos x hx).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
    (fun x _ => by simpa using (Real.hasDerivAt_cos x).neg) hg.neg
    (Real.continuous_sin.intervalIntegrable R B)
  have hFTC : ∫ x in R..B, g x = u R - u B := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := -u)
      (fun x hx => by simpa using (hu x hx).neg) hg]
    simp only [Pi.neg_apply, neg_sub_neg]
  have hJ : ‖∫ x in R..B, -g x * -Real.cos x‖ ≤ u R - u B := by
    rw [← hFTC]
    refine intervalIntegral.norm_integral_le_of_norm_le hRB (Eventually.of_forall fun x hx => ?_) hg
    have hx0 : 0 < x := hR.trans hx.1
    rw [neg_mul_neg, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one x)
  have hb : ∀ x, 0 < x → ‖u x * -Real.cos x‖ ≤ u x := fun x hx => by
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one x)
  have huR : u R ≤ R⁻¹ :=
    mul_le_of_le_one_left (inv_nonneg.2 hR.le) (Real.exp_le_one_iff.2 (by nlinarith))
  have hsinc : ∫ x in R..B, Real.exp (-a * x) * Real.sinc x = ∫ x in R..B, u x * Real.sin x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Real.sinc_of_ne_zero (hpos x hx).ne']
      ring
  rw [hsinc, hIBP]
  calc _ ≤ ‖u B * -Real.cos B - u R * -Real.cos R‖ + ‖∫ x in R..B, -g x * -Real.cos x‖ :=
        norm_sub_le _ _
    _ ≤ (u B + u R) + (u R - u B) :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add (hb B (hR.trans_le hRB)) (hb R hR))) hJ
    _ ≤ 2 * R⁻¹ := by linarith

private theorem norm_integral_Ioi_exp_neg_mul_sinc_tail_le
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ‖∫ x : ℝ in Set.Ioi R, Real.exp (-a * x) * Real.sinc x‖ ≤ 2 * R⁻¹ :=
  le_of_tendsto ((continuous_norm.tendsto _).comp
    (intervalIntegral_tendsto_integral_Ioi (a := R) (b := fun B : ℝ => B)
      ((integrableOn_exp_neg_mul_sinc a ha).mono_set (Set.Ioi_subset_Ioi hR.le)) tendsto_id))
    ((eventually_ge_atTop R).mono fun _ hRB =>
      norm_intervalIntegral_exp_neg_mul_sinc_le ha.le hR hRB)

private theorem tendsto_intervalIntegral_real_sinc_atTop :
    Tendsto (fun A : ℝ => ∫ x in (0 : ℝ)..A, Real.sinc x) atTop (𝓝 (π / 2 : ℝ)) := by
  have hkey : ∀ A : ℝ, 0 < A → ‖(∫ x in (0 : ℝ)..A, Real.sinc x) - π / 2‖ ≤ 2 * A⁻¹ := by
    intro A hA
    have hcont : Continuous fun a : ℝ => ∫ x in (0 : ℝ)..A, Real.exp (-a * x) * Real.sinc x :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun a x => Real.exp (-a * x) * Real.sinc x) (by fun_prop) 0 A
    have hlim : Tendsto (fun a : ℝ => (∫ x in (0 : ℝ)..A, Real.exp (-a * x) * Real.sinc x) -
        Real.arctan a⁻¹) (𝓝[>] 0) (𝓝 ((∫ x in (0 : ℝ)..A, Real.sinc x) - π / 2)) :=
      Tendsto.sub (by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
        ((Real.tendsto_arctan_atTop.comp tendsto_inv_nhdsGT_zero).mono_right nhdsWithin_le_nhds)
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hg0 := integrableOn_exp_neg_mul_sinc a ha
    rw [← integral_Ioi_exp_neg_mul_sinc_eq_arctan_inv a ha,
      ← intervalIntegral.integral_interval_add_Ioi hg0 (hg0.mono_set (Set.Ioi_subset_Ioi hA.le)),
      sub_add_cancel_left, norm_neg]
    exact norm_integral_Ioi_exp_neg_mul_sinc_tail_le ha hA
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop 0).mono hkey) ?_
  simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)

private theorem ae_ne_zero_real : ∀ᵐ u : ℝ, u ≠ 0 := by
  simp [ae_iff, measure_singleton]

private theorem sin_div_kernel_eq (T : ℝ) {u : ℝ} (hu : u ≠ 0) :
    Real.sin (T * u) / (π * u) = (T / π) * Real.sinc (T * u) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  rw [Real.sinc_of_ne_zero (mul_ne_zero hT hu)]
  field_simp

private theorem normalized_sinc_kernel_eq_sin_div_ae (f : ℝ → E) (x T : ℝ) :
    (1 / (2 * π) : ℝ) • ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y =
      ∫ u : ℝ, (Real.sin (T * u) / (π * u)) • f (x - u) := by
  have hsub := integral_sub_left_eq_self
    (fun u : ℝ => (2 * T * Real.sinc (T * u) : ℂ) • f (x - u)) volume x
  simp only [sub_sub_cancel] at hsub
  rw [hsub, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_real] with u hu
  rw [sin_div_kernel_eq T hu, show (2 * T * Real.sinc (T * u) : ℂ) =
      ((2 * T * Real.sinc (T * u) : ℝ) : ℂ) by simp, Complex.coe_smul, ← smul_assoc]
  congr 1
  ring

private theorem integrable_exp_mul_I_smul {f : ℝ → E} (hf : Integrable f) (c : ℝ) :
    Integrable (fun v : ℝ => Complex.exp (((c * v : ℝ) : ℂ) * I) • f v) :=
  hf.mono
    ((by fun_prop : Continuous
      (fun v : ℝ => Complex.exp (((c * v : ℝ) : ℂ) * I))).aestronglyMeasurable.smul
      hf.aestronglyMeasurable)
    (Eventually.of_forall fun v => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])

private theorem tendsto_integral_exp_mul_I_smul_atTop
    (f : ℝ → E) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun T : ℝ => ∫ v : ℝ, Complex.exp (((c * T * v : ℝ) : ℂ) * I) • f v)
      atTop (𝓝 0) := by
  have hcocomp : Tendsto (fun T : ℝ => -(c * T) / (2 * π)) atTop (Filter.cocompact ℝ) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℝ) ?_
    refine ((tendsto_const_mul_atTop_of_pos
        (div_pos (abs_pos.mpr hc) (by positivity : 0 < 2 * π))).2 tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [id_eq, Real.dist_eq, sub_zero, abs_div, abs_neg, abs_mul,
      abs_of_pos (by positivity : 0 < (2 * π : ℝ)), abs_of_nonneg hT]
    ring
  refine ((Real.zero_at_infty_fourier f).comp hcocomp).congr fun T => ?_
  dsimp only [Function.comp_def]
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun v =>
    congrArg (· • f v) (congrArg Complex.exp ?_))
  push_cast
  field_simp [Real.pi_ne_zero]

private theorem tendsto_integral_sin_mul_smul_atTop {f : ℝ → E} (hf : Integrable f) :
    Tendsto (fun T : ℝ => ∫ v : ℝ, Real.sin (T * v) • f v) atTop (𝓝 0) := by
  have h := ((tendsto_integral_exp_mul_I_smul_atTop f (c := -1) (by norm_num)).sub
    (tendsto_integral_exp_mul_I_smul_atTop f (c := 1) one_ne_zero)).const_smul ((2 : ℂ)⁻¹ * I)
  rw [sub_zero, smul_zero] at h
  refine h.congr fun T => ?_
  rw [← integral_sub (integrable_exp_mul_I_smul hf (-1 * T)) (integrable_exp_mul_I_smul hf (1 * T)),
    ← integral_smul]
  congr with v
  rw [← sub_smul, ← smul_assoc, smul_eq_mul, ← Complex.coe_smul, Complex.ofReal_sin, Complex.sin]
  congr 1
  push_cast
  ring_nf

private theorem tendsto_intervalIntegral_sin_div_kernel_atTop {R : ℝ} (hR : 0 < R) :
    Tendsto (fun T : ℝ => ∫ u in (-R)..R, Real.sin (T * u) / (π * u)) atTop (𝓝 (1 : ℝ)) := by
  have hlim := (tendsto_intervalIntegral_real_sinc_atTop.comp
    (tendsto_id.atTop_mul_const hR)).const_mul (2 / π)
  rw [show (2 / π) * (π / 2) = (1 : ℝ) by field_simp] at hlim
  refine hlim.congr fun T => ?_
  have hneg : ∫ v in 0..(T * R), Real.sinc v = ∫ v in (-(T * R))..0, Real.sinc v := by
    simpa [Real.sinc_neg] using intervalIntegral.integral_comp_neg Real.sinc (a := 0) (b := T * R)
  have hscale := intervalIntegral.smul_integral_comp_mul_left Real.sinc (a := -R) (b := R) T
  rw [smul_eq_mul, mul_neg, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (Real.continuous_sinc.intervalIntegrable _ _) (Real.continuous_sinc.intervalIntegrable _ _),
    ← hneg] at hscale
  dsimp only [Function.comp_apply, id_eq]
  rw [intervalIntegral.integral_congr_ae
      (ae_ne_zero_real.mono fun u hu _ => sin_div_kernel_eq T hu),
    intervalIntegral.integral_const_mul]
  conv_rhs => rw [div_mul_eq_mul_div, hscale]
  ring

private theorem tendsto_intervalIntegral_sin_div_kernel_error
    {f : ℝ → E} {x R : ℝ} (hR : 0 < R)
    (hq : IntervalIntegrable (fun u : ℝ => u⁻¹ • (f (x - u) - f x)) volume (-R) R) :
    Tendsto
      (fun T : ℝ => ∫ u in (-R)..R, (Real.sin (T * u) / (π * u)) • (f (x - u) - f x))
      atTop (𝓝 0) := by
  have hqIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hq
  have hlim := (tendsto_integral_sin_mul_smul_atTop
    (hqIoc.integrable_indicator measurableSet_Ioc)).const_smul (π⁻¹ : ℝ)
  rw [smul_zero] at hlim
  refine hlim.congr fun T => ?_
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc,
    ← integral_smul]
  congr with u
  by_cases hu : u ∈ Set.Ioc (-R) R
  · simp only [Set.indicator_of_mem hu, ← smul_assoc, smul_eq_mul]
    congr 1
    ring
  · simp [Set.indicator_of_notMem hu]

private theorem tendsto_integral_sin_div_kernel_sub_intervalIntegral
    {f : ℝ → E} (hf : Integrable f) (x : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto
      (fun T : ℝ =>
        (∫ u : ℝ, (Real.sin (T * u) / (π * u)) • f (x - u)) -
          ∫ u in (-R)..R, (Real.sin (T * u) / (π * u)) • f (x - u))
      atTop (𝓝 0) := by
  have hfx : Integrable (fun u : ℝ => f (x - u)) := hf.comp_sub_left x
  have hRu : ∀ u ∈ (Set.Ioc (-R) R)ᶜ, R ≤ |u| := fun u hu => by
    simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    exact hu.elim (fun h => (by linarith : R ≤ -u).trans (neg_le_abs u))
      fun h => h.le.trans (le_abs_self u)
  have hqTail : Integrable ((Set.Ioc (-R) R)ᶜ.indicator fun u : ℝ => (π * u)⁻¹ • f (x - u)) :=
    IntegrableOn.integrable_indicator
      (hfx.integrableOn.bdd_smul (𝕜 := ℝ) (π * R)⁻¹
        (by fun_prop : Measurable fun u : ℝ => (π * u)⁻¹).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc.compl fun u hu => by
          rw [norm_inv, norm_mul, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
          exact inv_anti₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hRu u hu) Real.pi_pos.le)))
      measurableSet_Ioc.compl
  refine (tendsto_integral_sin_mul_smul_atTop hqTail).congr fun T => ?_
  have hk : Integrable fun u : ℝ => (Real.sin (T * u) / (π * u)) • f (x - u) :=
    (hfx.bdd_smul (|T| / π)
      (by fun_prop : Continuous fun u => (T / π) * Real.sinc (T * u)).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _))).congr
      (ae_ne_zero_real.mono fun u hu => congrArg (· • f (x - u)) (sin_div_kernel_eq T hu).symm)
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_add_compl measurableSet_Ioc hk,
    add_sub_cancel_left, ← integral_indicator measurableSet_Ioc.compl]
  congr with u
  by_cases hu : u ∈ (Set.Ioc (-R) R)ᶜ
  · simp only [Set.indicator_of_mem hu, ← smul_assoc, smul_eq_mul, div_eq_mul_inv]
  · simp [Set.indicator_of_notMem hu]

/-- Dirichlet sinc-kernel inversion step (unregistered `L¹` and Dini-type criterion): for `f ∈ L¹`
and local integrability of the difference quotient `u ↦ u⁻¹ • (f (x - u) - f x)` on `(-R, R)`
(`0 < R`), the Dirichlet sinc-kernel convolution tends to `f x` as `T → ∞`. -/
private theorem sinc_kernel_tendsto_of_integrable_local_quotient
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) {x R : ℝ} (hR : 0 < R)
    (hq : IntervalIntegrable (fun u : ℝ => u⁻¹ • (f (x - u) - f x)) volume (-R) R) :
    Tendsto
      (fun T : ℝ => (1 / (2 * π) : ℝ) • ∫ y : ℝ, (2 * T * Real.sinc (T * (x - y)) : ℂ) • f y)
      atTop (𝓝 (f x)) := by
  have hsum := (((tendsto_intervalIntegral_sin_div_kernel_atTop hR).smul_const (f x)).add
    (tendsto_intervalIntegral_sin_div_kernel_error hR hq)).add
    (tendsto_integral_sin_div_kernel_sub_intervalIntegral hf x hR)
  rw [one_smul, add_zero, add_zero] at hsum
  refine hsum.congr fun T => ?_
  have hK : IntervalIntegrable (fun u : ℝ => Real.sin (T * u) / (π * u)) volume (-R) R :=
    ((by fun_prop : Continuous fun u => (T / π) * Real.sinc (T * u)).intervalIntegrable _
      _).congr_ae (ae_restrict_of_ae (ae_ne_zero_real.mono fun u hu =>
        (sin_div_kernel_eq T hu).symm))
  have herrT : IntervalIntegrable
      (fun u : ℝ => (Real.sin (T * u) / (π * u)) • (f (x - u) - f x)) volume (-R) R :=
    (hq.continuousOn_smul
      (by fun_prop : Continuous fun u : ℝ => Real.sin (T * u) / π).continuousOn).congr
      fun u _ => by
        rw [← smul_assoc, smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  rw [normalized_sinc_kernel_eq_sin_div_ae, ← intervalIntegral.integral_smul_const,
    ← intervalIntegral.integral_add ⟨hK.1.smul_const (f x), hK.2.smul_const (f x)⟩ herrT]
  simp only [← smul_add, add_sub_cancel]

/-- Unconditional `L¹` and Dini-type principal-value Fourier inversion step (using the symmetric
truncation convention of `[Perron1908]`, §5, eq. (35); not a cited endpoint of `[Perron1908]`):
for `f ∈ L¹` with `u ↦ u⁻¹ • (f (x - u) - f x)` interval-integrable on `(-R, R)` (`0 < R`),
`fourierInvTrunc (𝓕 f) x T → f x` as `T → ∞`. -/
theorem fourierInvTrunc_tendsto_of_integrable_local_quotient
    [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) {x R : ℝ} (hR : 0 < R)
    (hq : IntervalIntegrable (fun u : ℝ => u⁻¹ • (f (x - u) - f x)) volume (-R) R) :
    Tendsto (fun T : ℝ => fourierInvTrunc (𝓕 f) x T) atTop (𝓝 (f x)) :=
  fourierInvTrunc_tendsto_of_sinc_kernel hf
    (sinc_kernel_tendsto_of_integrable_local_quotient hf hR hq)

end

-- Non-vacuity check for `fourierInvTrunc_tendsto_of_integrable_local_quotient` on `(1 + y ^ 2)⁻¹`.
private example :
    Tendsto
      (fun T : ℝ => fourierInvTrunc (𝓕 fun y : ℝ => (((1 + y ^ 2)⁻¹ : ℝ) : ℂ)) 0 T)
      atTop (𝓝 (((1 + (0 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) := by
  have hfR : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) := by
    simpa [add_comm] using integrable_inv_one_add_sq
  have hf : Integrable (fun y : ℝ => (((1 + y ^ 2)⁻¹ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hfR
  have hcont : Continuous fun u : ℝ => ((-u / (1 + u ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_neg.div (by fun_prop) fun u => by positivity)
  have hq : IntervalIntegrable
      (fun u : ℝ => u⁻¹ • ((((1 + (0 - u) ^ 2)⁻¹ : ℝ) : ℂ) - (((1 + (0 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)))
      volume (-1 : ℝ) 1 := by
    refine (hcont.intervalIntegrable (-1) 1).congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_ne_zero_real] with u hu
    rw [Complex.real_smul]
    push_cast
    field_simp [hu, show (1 + u ^ 2 : ℂ) ≠ 0 by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + u ^ 2).ne']
    ring
  exact fourierInvTrunc_tendsto_of_integrable_local_quotient hf zero_lt_one hq

end

end Cslib.ForMathlib.Analysis
