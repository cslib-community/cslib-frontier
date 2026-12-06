/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Davide Paglieri
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Keith Ball's Sharp $L^p$ Sinc Integral Inequality

This module proves Keith Ball's sharp $L^p$ sinc integral inequality [Ball1986]:
$$\forall p \ge 2,\qquad \frac{1}{\pi} \int_{-\infty}^{\infty} |\operatorname{sinc} t|^p\,dt
  \le \sqrt{\frac{2}{p}}.$$

## Main results

- `integrable_abs_sinc_rpow`: `|Real.sinc t| ^ p` is integrable on `ℝ` for every `p > 1`.
- `integral_abs_sinc_rpow_eq_two_mul_Ioi`: evenness folding to `Set.Ioi 0`.
- `integral_sinc_sq`: exact `p = 2` Plancherel identity
  `(1 / Real.pi) * ∫ t : ℝ, (Real.sinc t) ^ 2 = 1` via tent-function Fourier inversion.
- `sinc_le_exp_neg_sq_div_six_sub_pow_four`: elementary sharp bound
  `Real.sinc t ≤ Real.exp (-(t ^ 2) / 6 - (t ^ 4) / 180)` on `[0, π]`.
- `sinc_tail_integral_le`: elementary tail bound
  `(2 / Real.pi) * ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p ≤ 2 / ((p - 1) * Real.pi ^ p)`.
- `ball_sinc_integral_three_le_exp`: sharp `p = 3` exponential bound
  `(1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ))`.
- `ball_sinc_integral_le`: full Keith Ball sharp inequality [Ball1986] for all `p ≥ 2`, bridging
  `2 < p < 3` by Hölder interpolation between `p = 2` and `p = 3`.
- `ball_sinc_integral_tight_at_two`: sharpness equality at `p = 2`.
- `integral_abs_sinc_mul_rpow_le`: scaled inequality for `t ↦ |Real.sinc (c * t)| ^ p`.

## References

- [K. Ball, *Cube slicing in $\mathbb{R}^n$*][Ball1986]
-/

set_option autoImplicit false

namespace Cslib.Probability.AntiConcentration.BallSincIntegral

open MeasureTheory Set Filter Topology

/-- Tent function `x ↦ max (1 - |x|) 0` viewed in `ℂ`, whose Fourier transform is
`t ↦ (Real.sinc (Real.pi * t)) ^ 2`. -/
private noncomputable def tentComplex (x : ℝ) : ℂ :=
  ((max (1 - |x|) 0 : ℝ) : ℂ)

/-! ### Part 1: Integrability, Evenness, Gaussian Normalization, and `p = 2` Plancherel -/

/-- Pointwise inverse-modulus bound `|Real.sinc t| ≤ |t|⁻¹` for `t ≠ 0`. -/
public theorem abs_sinc_le_inv_abs {t : ℝ} (ht : t ≠ 0) : |Real.sinc t| ≤ |t|⁻¹ := by
  rw [Real.sinc_of_ne_zero ht, abs_div, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg t)) (Real.abs_sin_le_one t)

/-- Continuity of `t ↦ |Real.sinc t| ^ p` for `0 < p`. -/
public theorem continuous_abs_sinc_rpow {p : ℝ} (hp : 0 < p) :
    Continuous (fun t : ℝ => |Real.sinc t| ^ p) :=
  (Real.continuous_sinc.abs).rpow_const fun _ => Or.inr hp.le

/-- Integrability of `|Real.sinc t| ^ p` on `Set.Ioi (0 : ℝ)` for `p > 1`. -/
public theorem integrableOn_abs_sinc_rpow_Ioi {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t : ℝ => |Real.sinc t| ^ p) (Set.Ioi (0 : ℝ)) volume := by
  have hp0 : 0 < p := by linarith
  have h1 : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ p) (Set.Ioc (0 : ℝ) 1) volume :=
    (continuous_abs_sinc_rpow hp0).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ p) (Set.Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-p)) (Set.Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' (continuous_abs_sinc_rpow hp0).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hle : |Real.sinc t| ≤ t⁻¹ := by
      simpa [abs_of_pos ht0] using abs_sinc_le_inv_abs ht0.ne'
    calc |Real.sinc t| ^ p ≤ (t⁻¹) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hle hp0.le
      _ = t ^ (-p) := by
          rw [Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact h1.union h2

/-- Integrability of `|Real.sinc t| ^ p` on `ℝ` for every `p > 1`. -/
public theorem integrable_abs_sinc_rpow {p : ℝ} (hp : 1 < p) :
    Integrable (fun t : ℝ => |Real.sinc t| ^ p) volume := by
  have hpos : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ p) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_abs_sinc_rpow_Ioi hp
  have hneg : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ p) (Set.Iio (0 : ℝ)) volume := by
    have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg volume
    have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
      (MeasurableEquiv.neg ℝ).measurableEmbedding
    have heq : (fun t : ℝ => |Real.sinc t| ^ p) =
        (fun t : ℝ => |Real.sinc t| ^ p) ∘ Neg.neg := by
      ext t
      simp [Real.sinc_neg]
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext t
      simp
    rw [heq, ← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).mpr hpos
  have hzero : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ p) ({0} : Set ℝ) volume :=
    integrableOn_singleton (hx := by simp)
  have huniv : (Set.univ : Set ℝ) = (Set.Iio (0 : ℝ) ∪ {0}) ∪ Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
      true_iff]
    rcases lt_trichotomy t 0 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [← integrableOn_univ, huniv]
  exact (hneg.union hzero).union hpos

/-- Evenness folding: `∫ t : ℝ, |Real.sinc t| ^ p = 2 * ∫ t in Set.Ioi 0, |Real.sinc t| ^ p`. -/
public theorem integral_abs_sinc_rpow_eq_two_mul_Ioi {p : ℝ} (hp : 1 < p) :
    ∫ t : ℝ, |Real.sinc t| ^ p = 2 * ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ p := by
  have hint : Integrable (fun t : ℝ => |Real.sinc t| ^ p) volume :=
    integrable_abs_sinc_rpow hp
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ p) +
      (∫ t in (Set.Ioi (0 : ℝ))ᶜ, |Real.sinc t| ^ p) = ∫ t : ℝ, |Real.sinc t| ^ p :=
    integral_add_compl measurableSet_Ioi hint
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := Set.compl_Ioi
  have hneg : ∫ t in Set.Iio (0 : ℝ), |Real.sinc t| ^ p =
      ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ p := by
    have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg volume
    have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
      (MeasurableEquiv.neg ℝ).measurableEmbedding
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext t
      simp
    have h1 := hmp.setIntegral_preimage_emb hemb (fun t : ℝ => |Real.sinc t| ^ p) (Set.Ioi (0 : ℝ))
    rw [hpre] at h1
    simpa [Real.sinc_neg] using h1
  rw [← hsplit, hcompl, integral_Iic_eq_integral_Iio, hneg]
  ring

/-- Integrability of `(Real.sinc t) ^ 2` on `ℝ`. -/
public theorem integrable_sinc_sq : Integrable (fun t : ℝ => (Real.sinc t) ^ 2) volume := by
  have h := integrable_abs_sinc_rpow (p := 2) (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp

private theorem continuous_tentComplex : Continuous tentComplex :=
  Complex.continuous_ofReal.comp ((continuous_const.sub continuous_abs).max continuous_const)

private theorem integrable_tentComplex : Integrable tentComplex volume := by
  refine continuous_tentComplex.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
  intro x hx
  simp only [Function.mem_support, tentComplex, ne_eq, Complex.ofReal_eq_zero] at hx
  have hpos : 0 < 1 - |x| := by
    by_contra hle
    push Not at hle
    exact hx (max_eq_right hle)
  have habs : |x| ≤ 1 := by linarith
  exact abs_le.mp habs

private theorem fourier_tentComplex (t : ℝ) :
    FourierTransform.fourier tentComplex t = ((Real.sinc (Real.pi * t) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_eq]
  have hsupp : ∀ x : ℝ, x ∉ Set.Ioc (-1 : ℝ) 1 →
      Real.fourierChar (-inner ℝ x t) • tentComplex x = 0 := by
    intro x hx
    have htent : tentComplex x = 0 := by
      simp only [tentComplex, Complex.ofReal_eq_zero, max_eq_right_iff]
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hle | hgt
      · have : |x| = -x := abs_of_nonpos (by linarith)
        linarith
      · have : |x| = x := abs_of_nonneg (by linarith)
        linarith
    simp [htent]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont : Continuous (fun x : ℝ => Real.fourierChar (-inner ℝ x t) • tentComplex x) := by
    have h1 : Continuous (fun x : ℝ => (Real.fourierChar (-inner ℝ x t) : ℂ)) := by
      have heq : (fun x : ℝ => (Real.fourierChar (-inner ℝ x t) : ℂ)) =
          fun x => Complex.exp (((2 * Real.pi * (-inner ℝ x t) : ℝ) : ℂ) * Complex.I) := by
        ext x
        exact Real.fourierChar_apply (-inner ℝ x t)
      rw [heq]
      fun_prop
    exact h1.mul continuous_tentComplex
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hleft : ∫ x in (-1 : ℝ)..0, Real.fourierChar (-inner ℝ x t) • tentComplex x =
      ∫ x in (0 : ℝ)..1, Real.fourierChar (x * t) • ((1 - x : ℝ) : ℂ) := by
    have h1 := intervalIntegral.integral_comp_neg
      (fun x : ℝ => Real.fourierChar (-inner ℝ x t) • tentComplex x) (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rcases hx with ⟨hx0, hx1⟩
    have habs : |-x| = x := by rw [abs_neg, abs_of_nonneg hx0]
    have hmax : max (1 - |-x|) 0 = 1 - x := by
      rw [habs]
      exact max_eq_left (by linarith)
    have hinner : -inner ℝ (-x) t = x * t := by
      simp only [RCLike.inner_apply, conj_trivial, mul_neg, neg_neg, mul_comm t x]
    rw [tentComplex, hmax, hinner]
  have hright : ∫ x in (0 : ℝ)..1, Real.fourierChar (-inner ℝ x t) • tentComplex x =
      ∫ x in (0 : ℝ)..1, Real.fourierChar (-(x * t)) • ((1 - x : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rcases hx with ⟨hx0, hx1⟩
    have hmax : max (1 - |x|) 0 = 1 - x := by
      rw [abs_of_nonneg hx0]
      exact max_eq_left (by linarith)
    have hinner : -inner ℝ x t = -(x * t) := by
      simp only [RCLike.inner_apply, conj_trivial, mul_comm t x]
    rw [tentComplex, hmax, hinner]
  rw [hleft, hright]
  have hci1 : IntervalIntegrable
      (fun x : ℝ => Real.fourierChar (x * t) • ((1 - x : ℝ) : ℂ)) volume 0 1 := by
    have hfun : (fun x : ℝ => Real.fourierChar (x * t) • ((1 - x : ℝ) : ℂ)) =
        fun x => Complex.exp (((2 * Real.pi * (x * t) : ℝ) : ℂ) * Complex.I) *
          ((1 - x : ℝ) : ℂ) := by
      ext x
      simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [hfun]
    exact (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hci2 : IntervalIntegrable
      (fun x : ℝ => Real.fourierChar (-(x * t)) • ((1 - x : ℝ) : ℂ)) volume 0 1 := by
    have hfun : (fun x : ℝ => Real.fourierChar (-(x * t)) • ((1 - x : ℝ) : ℂ)) =
        fun x => Complex.exp (((2 * Real.pi * (-(x * t)) : ℝ) : ℂ) * Complex.I) *
          ((1 - x : ℝ) : ℂ) := by
      ext x
      simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [hfun]
    exact (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add hci1 hci2]
  have hsum : (fun x : ℝ => Real.fourierChar (x * t) • ((1 - x : ℝ) : ℂ) +
      Real.fourierChar (-(x * t)) • ((1 - x : ℝ) : ℂ)) =
      (fun x : ℝ => (((2 * ((1 - x) * Real.cos (2 * Real.pi * t * x)) : ℝ) : ℂ))) := by
    ext x
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    have h1 : (((2 * Real.pi * (x * t) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * t * x : ℝ) : ℂ) * Complex.I) := by
      congr 1
      push_cast
      ring
    have h2 : (((2 * Real.pi * (-(x * t)) : ℝ) : ℂ) * Complex.I) =
        (-((2 * Real.pi * t * x : ℝ) : ℂ)) * Complex.I := by
      congr 1
      push_cast
      ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [hsum, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  congr 1
  by_cases ht : t = 0
  · subst ht
    have hder : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) ((1 - x) * Real.cos (2 * Real.pi * 0 * x)) x := by
      intro x _
      have hd : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) (1 - 2 * x ^ 1 / 2) x :=
        (hasDerivAt_id x).sub (((hasDerivAt_pow 2 x)).div_const 2)
      convert hd using 1
      simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, pow_one]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    simp only [mul_zero, Real.sinc_zero]
    norm_num
  · set ω : ℝ := 2 * Real.pi * t
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht
    have hder : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => (1 - y) * Real.sin (ω * y) / ω - Real.cos (ω * y) / ω ^ 2)
          ((1 - x) * Real.cos (ω * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y : ℝ => ω * y) ω x := by
        simpa using (hasDerivAt_id x).const_mul ω
      have h3 : HasDerivAt (fun y : ℝ => Real.sin (ω * y)) (Real.cos (ω * x) * ω) x :=
        (Real.hasDerivAt_sin (ω * x)).comp x h2
      have h4 : HasDerivAt (fun y : ℝ => Real.cos (ω * y)) (-Real.sin (ω * x) * ω) x :=
        (Real.hasDerivAt_cos (ω * x)).comp x h2
      have h5 := ((h1.mul h3).div_const ω).sub (h4.div_const (ω ^ 2))
      convert h5 using 1
      field_simp [hω]
      ring
    have heqω : (fun x : ℝ => (1 - x) * Real.cos (2 * Real.pi * t * x)) =
        (fun x : ℝ => (1 - x) * Real.cos (ω * x)) := rfl
    rw [heqω, intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    have hpit : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht
    rw [Real.sinc_of_ne_zero hpit]
    have hcos : Real.cos ω = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      have hω2 : ω = 2 * (Real.pi * t) := by ring
      rw [hω2, Real.cos_two_mul']
      have hcs := Real.sin_sq_add_cos_sq (Real.pi * t)
      linarith
    simp only [sub_self, zero_mul, zero_div, zero_sub, sub_zero, mul_one, mul_zero,
      Real.sin_zero, Real.cos_zero]
    rw [hcos]
    have hωdef : ω = 2 * (Real.pi * t) := by ring
    rw [hωdef]
    field_simp [hpit]
    ring

/-- Exact `p = 2` Plancherel identity for `Real.sinc`:
`(1 / Real.pi) * ∫ t : ℝ, (Real.sinc t) ^ 2 = 1`. -/
public theorem integral_sinc_sq : (1 / Real.pi) * ∫ t : ℝ, (Real.sinc t) ^ 2 = 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hf_eq : FourierTransform.fourier tentComplex =
      fun t : ℝ => ((Real.sinc (Real.pi * t) ^ 2 : ℝ) : ℂ) :=
    funext fourier_tentComplex
  have hf_int_real : Integrable (fun t : ℝ => Real.sinc (Real.pi * t) ^ 2) volume :=
    integrable_sinc_sq.comp_mul_left' hpi
  have hf_int : Integrable (FourierTransform.fourier tentComplex) volume := by
    rw [hf_eq]
    exact Complex.ofRealCLM.integrable_comp hf_int_real
  have hinv := Continuous.fourierInv_fourier_eq continuous_tentComplex integrable_tentComplex hf_int
  have h0 := congrFun hinv (0 : ℝ)
  rw [Real.fourierInv_eq, hf_eq] at h0
  simp only [inner_zero_right, Circle.smul_def, Real.fourierChar_apply, mul_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, smul_eq_mul, one_mul,
    tentComplex, abs_zero, sub_zero, max_eq_left zero_le_one, Complex.ofReal_one] at h0
  have hcomm : ∫ v : ℝ, ((Real.sinc (Real.pi * v) ^ 2 : ℝ) : ℂ) =
      ((∫ v : ℝ, Real.sinc (Real.pi * v) ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hf_int_real
  rw [hcomm] at h0
  have hreal : ∫ t : ℝ, Real.sinc (Real.pi * t) ^ 2 = 1 := Complex.ofReal_injective h0
  have hscale := Measure.integral_comp_mul_left (fun t : ℝ => Real.sinc t ^ 2) Real.pi
  rw [hreal, smul_eq_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)] at hscale
  simpa [one_div] using hscale.symm

/-! ### Part 2: Elementary Sharp Bound for `p ≥ 3` -/

private theorem auxR_nonpos {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    7 * t * Real.cos t - (7 + t ^ 2) * Real.sin t ≤ 0 := by
  by_cases hhalf : t ≤ Real.pi / 2
  · set R : ℝ → ℝ := fun x => 7 * x * Real.cos x - (7 + x ^ 2) * Real.sin x
    have hderiv : ∀ x : ℝ, HasDerivAt R (-x * (x * Real.cos x + 9 * Real.sin x)) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => 7 * y) 7 x := by
        simpa using (hasDerivAt_id x).const_mul (7 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ => 7 + y ^ 2) (2 * x) x :=
        ((hasDerivAt_const x (7 : ℝ)).add (hasDerivAt_pow 2 x)).congr_deriv (by ring)
      have h3 := (h1.mul (Real.hasDerivAt_cos x)).sub (h2.mul (Real.hasDerivAt_sin x))
      convert h3 using 1
      ring
    have hanti : AntitoneOn R (Set.Icc 0 (Real.pi / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      rcases hx with ⟨hx0, hxpi2⟩
      rw [(hderiv x).deriv]
      have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hxpi2.le⟩
      have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith)
      have hinner : 0 ≤ x * Real.cos x + 9 * Real.sin x := by nlinarith
      nlinarith
    have hle := hanti ⟨le_rfl, by positivity⟩ ⟨ht0, hhalf⟩ ht0
    simpa [R] using hle
  · push Not at hhalf
    have hcos : Real.cos t ≤ 0 := by
      have hsin : 0 ≤ Real.sin (t - Real.pi / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have heq : Real.cos t = -Real.sin (t - Real.pi / 2) := by
        have h1 : t = (t - Real.pi / 2) + Real.pi / 2 := by ring
        conv_lhs => rw [h1, Real.cos_add_pi_div_two]
      linarith
    have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi
    nlinarith [sq_nonneg t]

private theorem auxQ_nonpos {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    (15 * t + t ^ 3) * Real.cos t + (-15 + 4 * t ^ 2) * Real.sin t ≤ 0 := by
  set Q : ℝ → ℝ := fun x => (15 * x + x ^ 3) * Real.cos x + (-15 + 4 * x ^ 2) * Real.sin x
  have hderiv : ∀ x : ℝ,
      HasDerivAt Q (x * (7 * x * Real.cos x - (7 + x ^ 2) * Real.sin x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 15 * y + y ^ 3) (15 + 3 * x ^ 2) x := by
      have ha : HasDerivAt (fun y : ℝ => 15 * y) 15 x := by
        simpa using (hasDerivAt_id x).const_mul (15 : ℝ)
      have hb : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      exact ha.add hb
    have h2 : HasDerivAt (fun y : ℝ => -15 + 4 * y ^ 2) (8 * x) x := by
      have hb : HasDerivAt (fun y : ℝ => 4 * y ^ 2) (4 * (2 * x ^ 1)) x :=
        (hasDerivAt_pow 2 x).const_mul 4
      convert (hasDerivAt_const x (-15 : ℝ)).add hb using 1
      ring
    have h3 := (h1.mul (Real.hasDerivAt_cos x)).add (h2.mul (Real.hasDerivAt_sin x))
    convert h3 using 1
    ring
  have hanti : AntitoneOn Q (Set.Icc 0 Real.pi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rcases hx with ⟨hx0, hxpi⟩
    rw [(hderiv x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos hx0.le (auxR_nonpos hx0.le hxpi.le)
  have hle := hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0, htpi⟩ ht0
  simpa [Q] using hle

private theorem auxP_nonpos {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    t * Real.cos t + (-1 + t ^ 2 / 3 + t ^ 4 / 45) * Real.sin t ≤ 0 := by
  set P : ℝ → ℝ := fun x => x * Real.cos x + (-1 + x ^ 2 / 3 + x ^ 4 / 45) * Real.sin x
  have hderiv : ∀ x : ℝ,
      HasDerivAt P ((x / 45) * ((15 * x + x ^ 3) * Real.cos x +
        (-15 + 4 * x ^ 2) * Real.sin x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -1 + y ^ 2 / 3 + y ^ 4 / 45)
        (2 * x / 3 + 4 * x ^ 3 / 45) x := by
      have ha : HasDerivAt (fun y : ℝ => y ^ 2 / 3) (2 * x / 3) x := by
        simpa using (hasDerivAt_pow 2 x).div_const 3
      have hb : HasDerivAt (fun y : ℝ => y ^ 4 / 45) (4 * x ^ 3 / 45) x := by
        simpa using (hasDerivAt_pow 4 x).div_const 45
      exact (((hasDerivAt_const x (-1 : ℝ)).add ha).add hb).congr_deriv (by ring)
    have h2 := ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)).add (h1.mul (Real.hasDerivAt_sin x))
    exact h2.congr_deriv (by simp only [id_eq]; ring)
  have hanti : AntitoneOn P (Set.Icc 0 Real.pi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rcases hx with ⟨hx0, hxpi⟩
    rw [(hderiv x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hx0.le (by norm_num))
      (auxQ_nonpos hx0.le hxpi.le)
  have hle := hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0, htpi⟩ ht0
  simpa [P] using hle

/-- Elementary sharp bound on `[0, π]`:
`Real.sinc t ≤ Real.exp (-(t ^ 2) / 6 - (t ^ 4) / 180)`. -/
public theorem sinc_le_exp_neg_sq_div_six_sub_pow_four (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.sinc t ≤ Real.exp (-(t ^ 2) / 6 - (t ^ 4) / 180) := by
  set H : ℝ → ℝ := fun x => Real.sinc x * Real.exp (x ^ 2 / 6 + x ^ 4 / 180)
  have hcont : Continuous H :=
    Real.continuous_sinc.mul (Real.continuous_exp.comp (by fun_prop))
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivAt H (Real.exp (x ^ 2 / 6 + x ^ 4 / 180) / x ^ 2 *
        (x * Real.cos x + (-1 + x ^ 2 / 3 + x ^ 4 / 45) * Real.sin x)) x := by
    intro x hx
    rcases hx with ⟨hx0_lt, _⟩
    have hx0 : x ≠ 0 := hx0_lt.ne'
    have hsinc : HasDerivAt Real.sinc ((x * Real.cos x - Real.sin x) / x ^ 2) x := by
      have hdiv : HasDerivAt (fun y : ℝ => Real.sin y / y)
          ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
        (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx0
      have hev : (fun y : ℝ => Real.sin y / y) =ᶠ[𝓝 x] Real.sinc := by
        filter_upwards [eventually_ne_nhds hx0] with y hy
        exact (Real.sinc_of_ne_zero hy).symm
      convert hdiv.congr_of_eventuallyEq hev.symm using 1
      ring
    have hexp_inner : HasDerivAt (fun y : ℝ => y ^ 2 / 6 + y ^ 4 / 180)
        (x / 3 + x ^ 3 / 45) x := by
      have ha : HasDerivAt (fun y : ℝ => y ^ 2 / 6) (2 * x / 6) x := by
        simpa using (hasDerivAt_pow 2 x).div_const 6
      have hb : HasDerivAt (fun y : ℝ => y ^ 4 / 180) (4 * x ^ 3 / 180) x := by
        simpa using (hasDerivAt_pow 4 x).div_const 180
      convert ha.add hb using 1
      ring
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (y ^ 2 / 6 + y ^ 4 / 180))
        (Real.exp (x ^ 2 / 6 + x ^ 4 / 180) * (x / 3 + x ^ 3 / 45)) x :=
      (Real.hasDerivAt_exp _).comp x hexp_inner
    have hmul := hsinc.mul hexp
    convert hmul using 1
    rw [Real.sinc_of_ne_zero hx0]
    field_simp [hx0]
    ring
  have hanti : AntitoneOn H (Set.Icc 0 Real.pi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi) hcont.continuousOn
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hderiv x hx).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rcases hx with ⟨hx0, hxpi⟩
    rw [(hderiv x ⟨hx0, hxpi⟩).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (auxP_nonpos hx0.le hxpi.le)
  rcases ht with ⟨ht0, htpi⟩
  have hH : H t ≤ H 0 := hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0, htpi⟩ ht0
  have hH0 : H 0 = 1 := by simp [H, Real.sinc_zero]
  rw [hH0] at hH
  have hpos : 0 < Real.exp (t ^ 2 / 6 + t ^ 4 / 180) := Real.exp_pos _
  have hneg : Real.exp (-(t ^ 2) / 6 - (t ^ 4) / 180) =
      (Real.exp (t ^ 2 / 6 + t ^ 4 / 180))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hneg, ← one_div, le_div_iff₀ hpos]
  exact hH

/-- Elementary tail bound for `p > 1`:
`(2 / Real.pi) * ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p ≤ 2 / ((p - 1) * Real.pi ^ p)`. -/
public theorem sinc_tail_integral_le {p : ℝ} (hp : 1 < p) :
    (2 / Real.pi) * ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p ≤
      2 / ((p - 1) * Real.pi ^ p) := by
  have hp0 : 0 < p := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint_sinc : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ p) (Set.Ioi Real.pi) volume :=
    (integrableOn_abs_sinc_rpow_Ioi hp).mono_set (Set.Ioi_subset_Ioi hpi.le)
  have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-p)) (Set.Ioi Real.pi) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hpi
  have hmono : ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p ≤
      ∫ t in Set.Ioi Real.pi, t ^ (-p) := by
    refine setIntegral_mono_on hint_sinc hint_dom measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans hpi ht
    have hle : |Real.sinc t| ≤ t⁻¹ := by
      simpa [abs_of_pos ht0] using abs_sinc_le_inv_abs ht0.ne'
    calc |Real.sinc t| ^ p ≤ (t⁻¹) ^ p := Real.rpow_le_rpow (abs_nonneg _) hle hp0.le
      _ = t ^ (-p) := by rw [Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]
  have heval : ∫ t in Set.Ioi Real.pi, t ^ (-p) = Real.pi ^ (1 - p) / (p - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hpi]
    have h1 : -p + 1 = 1 - p := by ring
    rw [h1]
    have hp1 : p - 1 ≠ 0 := by linarith
    have h1p : 1 - p ≠ 0 := by linarith
    field_simp [hp1, h1p]
    ring
  calc (2 / Real.pi) * ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p
      ≤ (2 / Real.pi) * (Real.pi ^ (1 - p) / (p - 1)) := by
        rw [← heval]
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 2 / ((p - 1) * Real.pi ^ p) := by
        have hpow : Real.pi ^ (1 - p) = Real.pi / Real.pi ^ p := by
          rw [Real.rpow_sub hpi, Real.rpow_one]
        rw [hpow]
        have hpip : Real.pi ^ p ≠ 0 := (Real.rpow_pos_of_pos hpi p).ne'
        have hp1 : p - 1 ≠ 0 := by linarith
        field_simp [hpi.ne', hpip, hp1]

private theorem exp_neg_le_one_sub_add_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  set g : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt g (Real.exp (-x) - (1 - x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2) (-1 + x) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hb : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      exact ha.add hb
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
    intro x _
    rw [(hderiv x).deriv]
    have hle := Real.add_one_le_exp (-x)
    linarith
  have hge := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero, sub_self] at hge
  linarith

private theorem integrableOn_pow_mul_exp_neg_mul_sq_Ioi {b : ℝ} (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) (Set.Ioi (0 : ℝ)) volume := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

private theorem integral_Ioi_pow_add_two_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (n + 2) * Real.exp (-b * x ^ 2) =
      ((n + 1 : ℝ) / (2 * b)) * ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-b * x ^ 2) := by
  set F : ℝ → ℝ := fun x => -(1 / (2 * b)) * x ^ (n + 1) * Real.exp (-b * x ^ 2)
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F
      (x ^ (n + 2) * Real.exp (-b * x ^ 2) -
        ((n + 1 : ℝ) / (2 * b)) * (x ^ n * Real.exp (-b * x ^ 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -(1 / (2 * b)) * y ^ (n + 1))
        (-(1 / (2 * b)) * ((n + 1 : ℝ) * x ^ n)) x := by
      simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (n + 1) x).const_mul (-(1 / (2 * b)))
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-b * y ^ 2))
        (Real.exp (-b * x ^ 2) * (-2 * b * x)) x := by
      have ha : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-2 * b * x) x := by
        convert (hasDerivAt_pow 2 x).const_mul (-b) using 1
        ring
      exact (Real.hasDerivAt_exp _).comp x ha
    convert h1.mul h2 using 1
    field_simp [hb.ne']
    ring
  have hcont : ContinuousWithinAt F (Set.Ici 0) 0 :=
    (by fun_prop : Continuous F).continuousWithinAt
  have hint : IntegrableOn (fun x : ℝ => x ^ (n + 2) * Real.exp (-b * x ^ 2) -
      ((n + 1 : ℝ) / (2 * b)) * (x ^ n * Real.exp (-b * x ^ 2))) (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb (n + 2)).sub
      ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb n).const_mul _)
  have htend : Tendsto F atTop (𝓝 0) := by
    have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb ((n + 1 : ℝ))
    have hexp : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * x) atTop atTop :=
        Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).congr fun x => by
        simp only [Function.comp_apply, neg_mul]
    have h0 : Tendsto (fun x : ℝ => x ^ (n + 1 : ℝ) * Real.exp (-b * x ^ 2)) atTop (𝓝 0) :=
      ho.trans_tendsto hexp
    have hev : (fun x : ℝ => -(1 / (2 * b)) * (x ^ (n + 1 : ℝ) * Real.exp (-b * x ^ 2))) =ᶠ[atTop]
        F := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      have hpow : x ^ (n + 1 : ℝ) = x ^ (n + 1) := by
        rw [show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      simp [F, hpow, mul_assoc]
    have hlim : Tendsto (fun x : ℝ => -(1 / (2 * b)) * (x ^ (n + 1 : ℝ) * Real.exp (-b * x ^ 2)))
        atTop (𝓝 (-(1 / (2 * b)) * 0)) := h0.const_mul _
    rw [mul_zero] at hlim
    exact hlim.congr' hev
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero, integral_sub (integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb (n + 2))
    ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb n).const_mul _), integral_const_mul] at hftc
  linarith

private theorem ball_p_ge_three_algebra {p : ℝ} (hp : 3 ≤ p) :
    Real.sqrt (3 / Real.pi) * (1 - 3 / (20 * p) + 21 / (160 * p ^ 2)) +
      Real.sqrt (2 * p) / ((p - 1) * Real.pi ^ p) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hsq3pi : Real.sqrt (3 / Real.pi) ≤ 978 / 1000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hpi]
    nlinarith
  have hpoly_nn : 0 ≤ 1 - 3 / (20 * p) + 21 / (160 * p ^ 2) := by
    have h1 : 1 - 3 / (20 * p) + 21 / (160 * p ^ 2) =
        (160 * p ^ 2 - 24 * p + 21) / (160 * p ^ 2) := by
      field_simp [hp0.ne']
      ring
    rw [h1]
    exact div_nonneg (by nlinarith) (by positivity)
  by_cases hp4 : p ≤ 4
  · have hpoly : 1 - 3 / (20 * p) + 21 / (160 * p ^ 2) ≤ 497 / 512 := by
      have hdiff : 1 - 3 / (20 * p) + 21 / (160 * p ^ 2) - 497 / 512 =
          (75 * p ^ 2 - 384 * p + 336) / (2560 * p ^ 2) := by
        field_simp [hp0.ne']
        ring
      have hnum : 75 * p ^ 2 - 384 * p + 336 ≤ 0 := by nlinarith
      have hdiv : (75 * p ^ 2 - 384 * p + 336) / (2560 * p ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
      linarith
    have hpi3 : (31 : ℝ) ≤ Real.pi ^ 3 := by
      have hsq : (9.869 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      nlinarith
    have hpip : (31 : ℝ) ≤ Real.pi ^ p := by
      have h1 : Real.pi ^ (3 : ℝ) ≤ Real.pi ^ p :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hp
      have h2 : Real.pi ^ (3 : ℝ) = Real.pi ^ 3 := by norm_cast
      rw [h2] at h1
      linarith
    have hrat : Real.sqrt (2 * p) / (p - 1) ≤ 245 / 200 := by
      rw [div_le_iff₀ (by linarith : 0 < p - 1), Real.sqrt_le_iff]
      refine ⟨by nlinarith, ?_⟩
      nlinarith
    have htail : Real.sqrt (2 * p) / ((p - 1) * Real.pi ^ p) ≤ 4 / 100 := by
      rw [div_mul_eq_div_div, div_le_iff₀ (by positivity : 0 < Real.pi ^ p)]
      nlinarith
    have hterm1 : Real.sqrt (3 / Real.pi) * (1 - 3 / (20 * p) + 21 / (160 * p ^ 2)) ≤
        (978 / 1000 : ℝ) * (497 / 512) :=
      mul_le_mul hsq3pi hpoly hpoly_nn (by norm_num)
    linarith
  · push Not at hp4
    have hpoly : 1 - 3 / (20 * p) + 21 / (160 * p ^ 2) ≤ 1 := by
      have h1 : 1 - (1 - 3 / (20 * p) + 21 / (160 * p ^ 2)) =
          (24 * p - 21) / (160 * p ^ 2) := by
        field_simp [hp0.ne']
        ring
      have h2 : 0 ≤ (24 * p - 21) / (160 * p ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have hpi4 : (97 : ℝ) ≤ Real.pi ^ 4 := by
      have hsq : (9.869 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      have h4 : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
      rw [h4]
      nlinarith
    have hpip : (97 : ℝ) ≤ Real.pi ^ p := by
      have h1 : Real.pi ^ (4 : ℝ) ≤ Real.pi ^ p :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hp4.le
      have h2 : Real.pi ^ (4 : ℝ) = Real.pi ^ 4 := by norm_cast
      rw [h2] at h1
      linarith
    have hrat : Real.sqrt (2 * p) / (p - 1) ≤ 1 := by
      rw [div_le_one (by linarith : 0 < p - 1), Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith
    have htail : Real.sqrt (2 * p) / ((p - 1) * Real.pi ^ p) ≤ 2 / 100 := by
      rw [div_mul_eq_div_div, div_le_iff₀ (by positivity : 0 < Real.pi ^ p)]
      nlinarith
    have hterm1 : Real.sqrt (3 / Real.pi) * (1 - 3 / (20 * p) + 21 / (160 * p ^ 2)) ≤
        978 / 1000 := by
      calc Real.sqrt (3 / Real.pi) * (1 - 3 / (20 * p) + 21 / (160 * p ^ 2))
          ≤ Real.sqrt (3 / Real.pi) * 1 :=
            mul_le_mul_of_nonneg_left hpoly (Real.sqrt_nonneg _)
        _ ≤ 978 / 1000 := by simpa using hsq3pi
    linarith

/-- Elementary proof of Keith Ball's inequality for all `p ≥ 3`:
`(1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p)`. -/
private theorem ball_sinc_integral_le_of_three_le {p : ℝ} (hp : 3 ≤ p) :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [integral_abs_sinc_rpow_eq_two_mul_Ioi hp1]
  have hfold : (1 / Real.pi) * (2 * ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ p) =
      (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ p := by ring
  rw [hfold]
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ p =
      (∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ p) +
      (∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_abs_sinc_rpow_Ioi hp1).mono_set Set.Ioc_subset_Ioi_self)
      ((integrableOn_abs_sinc_rpow_Ioi hp1).mono_set (Set.Ioi_subset_Ioi hpi.le)),
      Set.Ioc_union_Ioi_eq_Ioi hpi.le]
  rw [hsplit, mul_add]
  -- Bound the main integral on `(0, π]` by Gaussian moments on `(0, ∞)`.
  set b : ℝ := p / 6
  have hb : 0 < b := by positivity
  set g : ℝ → ℝ := fun t =>
    Real.exp (-b * t ^ 2) - (p / 180) * (t ^ 4 * Real.exp (-b * t ^ 2)) +
      (p ^ 2 / 64800) * (t ^ 8 * Real.exp (-b * t ^ 2))
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := by
    have h0 : IntegrableOn (fun t : ℝ => Real.exp (-b * t ^ 2)) (Set.Ioi (0 : ℝ)) volume :=
      (integrable_exp_neg_mul_sq hb).integrableOn
    exact (h0.sub ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb 4).const_mul _)).add
      ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb 8).const_mul _)
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := by
    intro t
    have h1 : g t = Real.exp (-b * t ^ 2) *
        (1 - (p * t ^ 4 / 180) + (p * t ^ 4 / 180) ^ 2 / 2) := by
      simp only [g]
      ring
    rw [h1]
    have hq : 0 ≤ 1 - (p * t ^ 4 / 180) + (p * t ^ 4 / 180) ^ 2 / 2 := by
      nlinarith [sq_nonneg (p * t ^ 4 / 180 - 1)]
    exact mul_nonneg (Real.exp_pos _).le hq
  have hmain_le : ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ p ≤
      ∫ t in Set.Ioi (0 : ℝ), g t := by
    have hstep1 : ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ p ≤
        ∫ t in Set.Ioc (0 : ℝ) Real.pi, g t := by
      refine setIntegral_mono_on
        ((integrableOn_abs_sinc_rpow_Ioi hp1).mono_set Set.Ioc_subset_Ioi_self)
        (hg_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
      rcases ht with ⟨ht0, htpi⟩
      have hsn : 0 ≤ Real.sinc t := by
        rw [Real.sinc_of_ne_zero ht0.ne']
        exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0.le htpi) ht0.le
      have hsinc_le := sinc_le_exp_neg_sq_div_six_sub_pow_four t ⟨ht0.le, htpi⟩
      rw [abs_of_nonneg hsn]
      calc (Real.sinc t) ^ p ≤ (Real.exp (-(t ^ 2) / 6 - (t ^ 4) / 180)) ^ p :=
            Real.rpow_le_rpow hsn hsinc_le hp0.le
        _ = Real.exp (-b * t ^ 2) * Real.exp (-(p * t ^ 4 / 180)) := by
            rw [← Real.exp_mul, ← Real.exp_add]
            congr 1
            simp only [b]
            ring
        _ ≤ Real.exp (-b * t ^ 2) * (1 - (p * t ^ 4 / 180) + (p * t ^ 4 / 180) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left
              (exp_neg_le_one_sub_add_sq_div_two (by positivity)) (Real.exp_pos _).le
        _ = g t := by
            simp only [g]
            ring
    have hstep2 : ∫ t in Set.Ioc (0 : ℝ) Real.pi, g t ≤ ∫ t in Set.Ioi (0 : ℝ), g t :=
      setIntegral_mono_set hg_int (Eventually.of_forall hg_nonneg)
        (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    exact hstep1.trans hstep2
  -- Evaluate `∫ t in Set.Ioi 0, g t` via Gaussian moment recursion.
  have hI0 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-b * t ^ 2) = Real.sqrt (Real.pi / b) / 2 :=
    integral_gaussian_Ioi b
  have hI0' : ∫ t in Set.Ioi (0 : ℝ), t ^ 0 * Real.exp (-b * t ^ 2) =
      Real.sqrt (Real.pi / b) / 2 := by
    simpa using hI0
  have hI2 := integral_Ioi_pow_add_two_mul_exp_neg_mul_sq hb 0
  have hI4 := integral_Ioi_pow_add_two_mul_exp_neg_mul_sq hb 2
  have hI6 := integral_Ioi_pow_add_two_mul_exp_neg_mul_sq hb 4
  have hI8 := integral_Ioi_pow_add_two_mul_exp_neg_mul_sq hb 6
  have hI4_val : ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-b * t ^ 2) =
      (27 / p ^ 2) * (Real.sqrt (Real.pi / b) / 2) := by
    rw [hI4, hI2, hI0']
    simp only [b]
    field_simp [hp0.ne']
    ring
  have hI8_val : ∫ t in Set.Ioi (0 : ℝ), t ^ 8 * Real.exp (-b * t ^ 2) =
      (8505 / p ^ 4) * (Real.sqrt (Real.pi / b) / 2) := by
    rw [hI8, hI6, hI4_val]
    simp only [b]
    field_simp [hp0.ne']
    ring
  have hg_eval : (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g t =
      Real.sqrt (2 / p) * (Real.sqrt (3 / Real.pi) * (1 - 3 / (20 * p) + 21 / (160 * p ^ 2))) := by
    have h0int : IntegrableOn (fun t : ℝ => Real.exp (-b * t ^ 2)) (Set.Ioi (0 : ℝ)) volume :=
      (integrable_exp_neg_mul_sq hb).integrableOn
    have h4int : IntegrableOn (fun t : ℝ => (p / 180) * (t ^ 4 * Real.exp (-b * t ^ 2)))
        (Set.Ioi (0 : ℝ)) volume :=
      (integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb 4).const_mul _
    have h8int : IntegrableOn (fun t : ℝ => (p ^ 2 / 64800) * (t ^ 8 * Real.exp (-b * t ^ 2)))
        (Set.Ioi (0 : ℝ)) volume :=
      (integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb 8).const_mul _
    have h04int : IntegrableOn
        (fun t : ℝ => Real.exp (-b * t ^ 2) - p / 180 * (t ^ 4 * Real.exp (-b * t ^ 2)))
        (Set.Ioi (0 : ℝ)) volume := h0int.sub h4int
    have hg_split : ∫ t in Set.Ioi (0 : ℝ), g t =
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-b * t ^ 2)) -
        (p / 180) * (∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-b * t ^ 2)) +
        (p ^ 2 / 64800) * (∫ t in Set.Ioi (0 : ℝ), t ^ 8 * Real.exp (-b * t ^ 2)) := by
      simp only [g]
      rw [integral_add h04int h8int, integral_sub h0int h4int,
        integral_const_mul, integral_const_mul]
    rw [hg_split, hI0, hI4_val, hI8_val]
    have hsqrt : (2 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) =
        Real.sqrt (2 / p) * Real.sqrt (3 / Real.pi) := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : (2 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) =
          Real.sqrt (Real.pi / b) / Real.pi := by ring
      rw [h1]
      have h2 : Real.sqrt (Real.pi / b) / Real.pi = Real.sqrt (Real.pi / b / Real.pi ^ 2) := by
        symm
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hpi.le]
      rw [h2]
      congr 1
      simp only [b]
      field_simp [hpi.ne', hp0.ne']
      ring
    have hfactor : (2 / Real.pi) * (Real.sqrt (Real.pi / b) / 2 -
        p / 180 * (27 / p ^ 2 * (Real.sqrt (Real.pi / b) / 2)) +
        p ^ 2 / 64800 * (8505 / p ^ 4 * (Real.sqrt (Real.pi / b) / 2))) =
        ((2 / Real.pi) * (Real.sqrt (Real.pi / b) / 2)) *
          (1 - 3 / (20 * p) + 21 / (160 * p ^ 2)) := by
      field_simp [hp0.ne']
      ring
    rw [hfactor, hsqrt, mul_assoc]
  -- Combine main bound and tail bound.
  have hcomb : ((2 / Real.pi) * ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ p) +
      ((2 / Real.pi) * ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p) ≤
      Real.sqrt (2 / p) * (Real.sqrt (3 / Real.pi) * (1 - 3 / (20 * p) + 21 / (160 * p ^ 2))) +
      2 / ((p - 1) * Real.pi ^ p) := by
    refine add_le_add ?_ (sinc_tail_integral_le hp1)
    rw [← hg_eval]
    exact mul_le_mul_of_nonneg_left hmain_le (by positivity)
  refine hcomb.trans ?_
  -- Reduce to checking the dimensionless factor ≤ 1.
  have hsq2p : 0 < Real.sqrt (2 / p) := Real.sqrt_pos.mpr (by positivity)
  have htail_rew : 2 / ((p - 1) * Real.pi ^ p) =
      Real.sqrt (2 / p) * (Real.sqrt (2 * p) / ((p - 1) * Real.pi ^ p)) := by
    have hmul : Real.sqrt (2 / p) * Real.sqrt (2 * p) = 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h2 : (2 / p) * (2 * p) = 2 ^ 2 := by field_simp [hp0.ne']
      rw [h2, Real.sqrt_sq (by norm_num)]
    rw [mul_div_assoc', hmul]
  rw [htail_rew, ← mul_add]
  exact mul_le_of_le_one_right hsq2p.le (ball_p_ge_three_algebra hp)

/-! ### Part 3: Full Sharp Keith Ball (1986) Inequality for All `p ≥ 2` -/

private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0)
    (h' : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hf t).deriv]
    exact h' t (le_of_lt (by simpa [interior_Ici] using ht))
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private theorem exp_neg_ge_one_sub_add_sub {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
    (f' := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x))
    (fun x => by
      have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).congr_deriv (by ring)
      have hp : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2 - y ^ 3 / 6)
          (-1 + x - x ^ 2 / 2) x := by
        have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x :=
          ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
        have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x :=
          ((hasDerivAt_pow 3 x).div_const 6).congr_deriv (by ring)
        exact ((h1.add h2).sub h3).congr_deriv (by ring)
      exact (he.sub hp).congr_deriv (by ring))
    (by norm_num)
    (fun x hx => sub_nonneg.mpr (exp_neg_le_one_sub_add_sq_div_two hx))
    hu
  linarith

private theorem sin_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht =>
    nonneg_of_deriv_nonneg
      (f := fun y => Real.cos y - (1 - y ^ 2 / 2))
      (f' := fun y => y - Real.sin y)
      (fun y => by
        have hp : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-y) y :=
          ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).congr_deriv
            (by ring)
        exact ((Real.hasDerivAt_cos y).sub hp).congr_deriv (by ring))
      (by norm_num)
      (fun y hy => sub_nonneg.mpr (Real.sin_le hy)) ht
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht =>
    nonneg_of_deriv_nonneg
      (f := fun y => Real.sin y - (y - y ^ 3 / 6))
      (f' := fun y => Real.cos y - (1 - y ^ 2 / 2))
      (fun y => by
        have hp : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - y ^ 2 / 2) y :=
          ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).congr_deriv (by ring)
        exact ((Real.hasDerivAt_sin y).sub hp).congr_deriv (by ring))
      (by norm_num) h2 ht
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht =>
    nonneg_of_deriv_nonneg
      (f := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
      (f' := fun y => Real.sin y - (y - y ^ 3 / 6))
      (fun y => by
        have hp : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24)
            (-y + y ^ 3 / 6) y :=
          (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
            ((hasDerivAt_pow 4 y).div_const 24)).congr_deriv (by ring)
        exact (hp.sub (Real.hasDerivAt_cos y)).congr_deriv (by ring))
      (by norm_num) h3 ht
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht =>
    nonneg_of_deriv_nonneg
      (f := fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y)
      (f' := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y)
      (fun y => by
        have hp : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120)
            (1 - y ^ 2 / 2 + y ^ 4 / 24) y :=
          (((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
            ((hasDerivAt_pow 5 y).div_const 120)).congr_deriv (by ring)
        exact (hp.sub (Real.hasDerivAt_sin y)).congr_deriv (by ring))
      (by norm_num) h4 ht
  have h6 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := fun t ht =>
    nonneg_of_deriv_nonneg
      (f := fun y => Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
      (f' := fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y)
      (fun y => by
        have hp : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
            (-y + y ^ 3 / 6 - y ^ 5 / 120) y :=
          ((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
            ((hasDerivAt_pow 4 y).div_const 24)).sub
            ((hasDerivAt_pow 6 y).div_const 720)).congr_deriv (by ring)
        exact ((Real.hasDerivAt_cos y).sub hp).congr_deriv (by ring))
      (by norm_num) h5 ht
  have h7 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := fun t ht =>
    nonneg_of_deriv_nonneg
      (f := fun y => Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040))
      (f' := fun y => Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720))
      (fun y => by
        have hp : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)
            (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) y :=
          ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
            ((hasDerivAt_pow 5 y).div_const 120)).sub
            ((hasDerivAt_pow 7 y).div_const 5040)).congr_deriv (by ring)
        exact ((Real.hasDerivAt_sin y).sub hp).congr_deriv (by ring))
      (by norm_num) h6 ht
  have h8 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t := fun t ht =>
    nonneg_of_deriv_nonneg
      (f := fun y => (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) - Real.cos y)
      (f' := fun y => Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040))
      (fun y => by
        have hp : HasDerivAt
            (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)
            (-y + y ^ 3 / 6 - y ^ 5 / 120 + y ^ 7 / 5040) y :=
          (((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
            ((hasDerivAt_pow 4 y).div_const 24)).sub
            ((hasDerivAt_pow 6 y).div_const 720)).add
            ((hasDerivAt_pow 8 y).div_const 40320)).congr_deriv (by ring)
        exact (hp.sub (Real.hasDerivAt_cos y)).congr_deriv (by ring))
      (by norm_num) h7 ht
  have h9 := nonneg_of_deriv_nonneg
    (f := fun y =>
      (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880) - Real.sin y)
    (f' := fun y =>
      (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) - Real.cos y)
    (fun y => by
      have hp : HasDerivAt
          (fun s : ℝ => s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880)
          (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) y :=
        (((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
          ((hasDerivAt_pow 5 y).div_const 120)).sub
          ((hasDerivAt_pow 7 y).div_const 5040)).add
          ((hasDerivAt_pow 9 y).div_const 362880)).congr_deriv (by ring)
      exact (hp.sub (Real.hasDerivAt_sin y)).congr_deriv (by ring))
    (by norm_num) h8 hx
  linarith

private noncomputable def sincPoly9 (t : ℝ) : ℝ :=
  1 - t ^ 2 / 6 + t ^ 4 / 120 - t ^ 6 / 5040 + t ^ 8 / 362880

private noncomputable def sincPoly9CubeAntideriv (t : ℝ) : ℝ :=
  t - (1 / 6) * t ^ 3 + (13 / 600) * t ^ 5 - (41 / 21168) * t ^ 7 +
    (671 / 5443200) * t ^ 9 - (29 / 4989600) * t ^ 11 + (2071 / 9906624000) * t ^ 13 -
    (19 / 3265920000) * t ^ 15 + (467 / 3730987008000) * t ^ 17 -
    (359 / 175136919552000) * t ^ 19 + (19 / 774289539072000) * t ^ 21 -
    (1 / 5088188399616000) * t ^ 23 + (1 / 1194618145996800000) * t ^ 25

private theorem hasDerivAt_sincPoly9CubeAntideriv (t : ℝ) :
    HasDerivAt sincPoly9CubeAntideriv ((sincPoly9 t) ^ 3) t := by
  have h01 := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))
  have h02 := h01.add ((hasDerivAt_pow 5 t).const_mul (13 / 600 : ℝ))
  have h03 := h02.sub ((hasDerivAt_pow 7 t).const_mul (41 / 21168 : ℝ))
  have h04 := h03.add ((hasDerivAt_pow 9 t).const_mul (671 / 5443200 : ℝ))
  have h05 := h04.sub ((hasDerivAt_pow 11 t).const_mul (29 / 4989600 : ℝ))
  have h06 := h05.add ((hasDerivAt_pow 13 t).const_mul (2071 / 9906624000 : ℝ))
  have h07 := h06.sub ((hasDerivAt_pow 15 t).const_mul (19 / 3265920000 : ℝ))
  have h08 := h07.add ((hasDerivAt_pow 17 t).const_mul (467 / 3730987008000 : ℝ))
  have h09 := h08.sub ((hasDerivAt_pow 19 t).const_mul (359 / 175136919552000 : ℝ))
  have h10 := h09.add ((hasDerivAt_pow 21 t).const_mul (19 / 774289539072000 : ℝ))
  have h11 := h10.sub ((hasDerivAt_pow 23 t).const_mul (1 / 5088188399616000 : ℝ))
  have h12 := h11.add ((hasDerivAt_pow 25 t).const_mul (1 / 1194618145996800000 : ℝ))
  exact h12.congr_deriv (by simp only [sincPoly9]; ring)

private theorem integral_Ioc_zero_pi_abs_sinc_cube_le :
    (2 / Real.pi) * ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ (3 : ℝ) ≤
      7574 / 10000 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint_sinc : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ (3 : ℝ))
      (Set.Ioc (0 : ℝ) Real.pi) volume :=
    (integrableOn_abs_sinc_rpow_Ioi (p := 3) (by norm_num)).mono_set Set.Ioc_subset_Ioi_self
  have hcont_poly : Continuous (fun t : ℝ => (sincPoly9 t) ^ 3) := by
    unfold sincPoly9
    fun_prop
  have hmono : ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ (3 : ℝ) ≤
      ∫ t in Set.Ioc (0 : ℝ) Real.pi, (sincPoly9 t) ^ 3 := by
    refine setIntegral_mono_on hint_sinc
      (hcont_poly.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc fun t ht => ?_
    rcases ht with ⟨ht0, htpi⟩
    have hsn : 0 ≤ Real.sinc t := by
      rw [Real.sinc_of_ne_zero ht0.ne']
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0.le htpi) ht0.le
    have hle : Real.sinc t ≤ sincPoly9 t := by
      rw [Real.sinc_of_ne_zero ht0.ne', div_le_iff₀ ht0]
      have h9 := sin_le_taylor9 ht0.le
      have hrew : sincPoly9 t * t =
          t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
        simp only [sincPoly9]; ring
      linarith
    rw [abs_of_nonneg hsn, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ hsn hle 3
  have heval : ∫ t in Set.Ioc (0 : ℝ) Real.pi, (sincPoly9 t) ^ 3 =
      sincPoly9CubeAntideriv Real.pi := by
    rw [← intervalIntegral.integral_of_le hpi.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hasDerivAt_sincPoly9CubeAntideriv x) (hcont_poly.intervalIntegrable 0 Real.pi)]
    simp [sincPoly9CubeAntideriv]
  have hrew : (2 / Real.pi) * sincPoly9CubeAntideriv Real.pi =
      let u : ℝ := Real.pi ^ 2
      2 - (1 / 3) * u + (13 / 300) * u ^ 2 - (41 / 10584) * u ^ 3 +
        (671 / 2721600) * u ^ 4 - (29 / 2494800) * u ^ 5 + (2071 / 4953312000) * u ^ 6 -
        (19 / 1632960000) * u ^ 7 + (467 / 1865493504000) * u ^ 8 -
        (359 / 87568459776000) * u ^ 9 + (19 / 387144769536000) * u ^ 10 -
        (1 / 2544094199808000) * u ^ 11 + (1 / 597309072998400000) * u ^ 12 := by
    dsimp only
    simp only [sincPoly9CubeAntideriv]
    field_simp [hpi.ne']
    ring
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  set u : ℝ := Real.pi ^ 2
  have hu_lo : (98696 / 10000 : ℝ) ≤ u := by simp only [u]; nlinarith
  have hu_hi : u ≤ (986961 / 100000 : ℝ) := by simp only [u]; nlinarith
  calc (2 / Real.pi) * ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ (3 : ℝ)
      ≤ (2 / Real.pi) * sincPoly9CubeAntideriv Real.pi := by
        rw [← heval]
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 2 - (1 / 3) * u + (13 / 300) * u ^ 2 - (41 / 10584) * u ^ 3 +
        (671 / 2721600) * u ^ 4 - (29 / 2494800) * u ^ 5 + (2071 / 4953312000) * u ^ 6 -
        (19 / 1632960000) * u ^ 7 + (467 / 1865493504000) * u ^ 8 -
        (359 / 87568459776000) * u ^ 9 + (19 / 387144769536000) * u ^ 10 -
        (1 / 2544094199808000) * u ^ 11 + (1 / 597309072998400000) * u ^ 12 := hrew
    _ ≤ 2 - (1 / 3) * (98696 / 10000) + (13 / 300) * (986961 / 100000) ^ 2 -
        (41 / 10584) * (98696 / 10000) ^ 3 + (671 / 2721600) * (986961 / 100000) ^ 4 -
        (29 / 2494800) * (98696 / 10000) ^ 5 + (2071 / 4953312000) * (986961 / 100000) ^ 6 -
        (19 / 1632960000) * (98696 / 10000) ^ 7 + (467 / 1865493504000) * (986961 / 100000) ^ 8 -
        (359 / 87568459776000) * (98696 / 10000) ^ 9 +
        (19 / 387144769536000) * (986961 / 100000) ^ 10 -
        (1 / 2544094199808000) * (98696 / 10000) ^ 11 +
        (1 / 597309072998400000) * (986961 / 100000) ^ 12 := by
        gcongr
    _ ≤ 7574 / 10000 := by norm_num

private theorem integral_Ioc_abs_sinc_cube_le {a b : ℝ} (ha : Real.pi ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2 * Real.pi) :
    ∫ t in Set.Ioc a b, |Real.sinc t| ^ (3 : ℝ) ≤
      ((Real.cos b - Real.cos b ^ 3 / 3) - (Real.cos a - Real.cos a ^ 3 / 3)) / a ^ 3 := by
  have ha0 : 0 < a := lt_of_lt_of_le Real.pi_pos ha
  have hint_sinc : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ (3 : ℝ)) (Set.Ioc a b) volume :=
    (integrableOn_abs_sinc_rpow_Ioi (p := 3) (by norm_num)).mono_set
      (fun _ ht => lt_trans ha0 ht.left)
  have hcont_dom : Continuous (fun t : ℝ => (-Real.sin t) ^ 3 / a ^ 3) := by fun_prop
  have hmono : ∫ t in Set.Ioc a b, |Real.sinc t| ^ (3 : ℝ) ≤
      ∫ t in Set.Ioc a b, (-Real.sin t) ^ 3 / a ^ 3 := by
    refine setIntegral_mono_on hint_sinc
      (hcont_dom.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc fun t ht => ?_
    rcases ht with ⟨hat, htb⟩
    have ht0 : 0 < t := lt_trans ha0 hat
    have hsin_np : Real.sin t ≤ 0 := by
      have h1 : Real.sin t = -Real.sin (t - Real.pi) := by
        have ht_eq : t = (t - Real.pi) + Real.pi := by ring
        conv_lhs => rw [ht_eq, Real.sin_add_pi]
      have h2 : 0 ≤ Real.sin (t - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    have habs : |Real.sinc t| = (-Real.sin t) / t := by
      rw [Real.sinc_of_ne_zero ht0.ne', abs_div, abs_of_nonpos hsin_np, abs_of_pos ht0]
    have hdiv : (-Real.sin t) / t ≤ (-Real.sin t) / a :=
      div_le_div_of_nonneg_left (by linarith) ha0 hat.le
    rw [habs, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show ((-Real.sin t) ^ 3 / a ^ 3) = ((-Real.sin t) / a) ^ 3 by ring]
    exact pow_le_pow_left₀ (div_nonneg (by linarith) ht0.le) hdiv 3
  have hder : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => (Real.cos t - Real.cos t ^ 3 / 3) / a ^ 3)
        ((-Real.sin x) ^ 3 / a ^ 3) x := by
    intro x _
    have hc3 : HasDerivAt (fun t : ℝ => Real.cos t ^ 3 / 3)
        (-(Real.cos x ^ 2 * Real.sin x)) x := by
      have h1 := ((hasDerivAt_pow 3 (Real.cos x)).comp x (Real.hasDerivAt_cos x)).div_const 3
      exact h1.congr_deriv (by ring)
    have hsub := ((Real.hasDerivAt_cos x).sub hc3).div_const (a ^ 3)
    refine hsub.congr_deriv ?_
    have hcs := Real.sin_sq_add_cos_sq x
    have hnum : -Real.sin x - -(Real.cos x ^ 2 * Real.sin x) = (-Real.sin x) ^ 3 := by
      calc -Real.sin x - -(Real.cos x ^ 2 * Real.sin x)
          = -(Real.sin x * (1 - Real.cos x ^ 2)) := by ring
        _ = -(Real.sin x * Real.sin x ^ 2) := by
            rw [show 1 - Real.cos x ^ 2 = Real.sin x ^ 2 by linarith]
        _ = (-Real.sin x) ^ 3 := by ring
    rw [hnum]
  have heval : ∫ t in Set.Ioc a b, (-Real.sin t) ^ 3 / a ^ 3 =
      ((Real.cos b - Real.cos b ^ 3 / 3) - (Real.cos a - Real.cos a ^ 3 / 3)) / a ^ 3 := by
    rw [← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont_dom.intervalIntegrable a b)]
    ring
  linarith

private theorem integral_Ioc_pi_two_pi_abs_sinc_cube_le :
    (2 / Real.pi) * ∫ t in Set.Ioc Real.pi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ) ≤
      1315 / 100000 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ (3 : ℝ)) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_abs_sinc_rpow_Ioi (p := 3) (by norm_num)
  have hsplit1 : ∫ t in Set.Ioc Real.pi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ) =
      (∫ t in Set.Ioc Real.pi (4 * Real.pi / 3), |Real.sinc t| ^ (3 : ℝ)) +
      (∫ t in Set.Ioc (4 * Real.pi / 3) (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ)) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set fun _ ht => lt_trans hpi ht.left)
      (hint.mono_set fun _ ht => lt_trans (by positivity) ht.left),
      Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
  have hsplit2 : ∫ t in Set.Ioc (4 * Real.pi / 3) (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ) =
      (∫ t in Set.Ioc (4 * Real.pi / 3) (5 * Real.pi / 3), |Real.sinc t| ^ (3 : ℝ)) +
      (∫ t in Set.Ioc (5 * Real.pi / 3) (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ)) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set fun _ ht => lt_trans (by positivity) ht.left)
      (hint.mono_set fun _ ht => lt_trans (by positivity) ht.left),
      Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
  have hc43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
    ring
  have hc53 : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
    rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_three]
  have hb1 := integral_Ioc_abs_sinc_cube_le (a := Real.pi) (b := 4 * Real.pi / 3)
    le_rfl (by linarith) (by linarith)
  have hb2 := integral_Ioc_abs_sinc_cube_le (a := 4 * Real.pi / 3) (b := 5 * Real.pi / 3)
    (by linarith) (by linarith) (by linarith)
  have hb3 := integral_Ioc_abs_sinc_cube_le (a := 5 * Real.pi / 3) (b := 2 * Real.pi)
    (by linarith) (by linarith) le_rfl
  rw [Real.cos_pi, hc43] at hb1
  rw [hc43, hc53] at hb2
  rw [hc53, Real.cos_two_pi] at hb3
  have hsum : ∫ t in Set.Ioc Real.pi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ) ≤
      (12289 / 19200) / Real.pi ^ 3 := by
    rw [hsplit1, hsplit2]
    have hcomb : ((5 / 24 : ℝ) / Real.pi ^ 3) + ((11 / 12 : ℝ) / (4 * Real.pi / 3) ^ 3) +
        ((5 / 24 : ℝ) / (5 * Real.pi / 3) ^ 3) = (12289 / 19200) / Real.pi ^ 3 := by
      field_simp [hpi.ne']
      ring
    linarith
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi4 : (98696 / 10000 : ℝ) ^ 2 ≤ Real.pi ^ 4 := by
    have hsq : (98696 / 10000 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have h4 : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
    rw [h4]
    nlinarith
  calc (2 / Real.pi) * ∫ t in Set.Ioc Real.pi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ)
      ≤ (2 / Real.pi) * ((12289 / 19200) / Real.pi ^ 3) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (12289 / 9600) / Real.pi ^ 4 := by field_simp [hpi.ne']; ring
    _ ≤ (12289 / 9600) / (98696 / 10000 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpi4
    _ ≤ 1315 / 100000 := by norm_num

private theorem integral_Ioi_two_pi_abs_sinc_cube_le :
    (2 / Real.pi) * ∫ t in Set.Ioi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ) ≤
      807 / 100000 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hint_sinc : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ (3 : ℝ))
      (Set.Ioi (2 * Real.pi)) volume :=
    (integrableOn_abs_sinc_rpow_Ioi (p := 3) (by norm_num)).mono_set (Set.Ioi_subset_Ioi h2pi.le)
  have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Set.Ioi (2 * Real.pi)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) h2pi
  have hmono : ∫ t in Set.Ioi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ) ≤
      ∫ t in Set.Ioi (2 * Real.pi), t ^ (-3 : ℝ) := by
    refine setIntegral_mono_on hint_sinc hint_dom measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans h2pi ht
    have hle : |Real.sinc t| ≤ t⁻¹ := by
      simpa [abs_of_pos ht0] using abs_sinc_le_inv_abs ht0.ne'
    calc |Real.sinc t| ^ (3 : ℝ) ≤ (t⁻¹) ^ (3 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) hle (by norm_num)
      _ = t ^ (-3 : ℝ) := by rw [Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]
  have heval : ∫ t in Set.Ioi (2 * Real.pi), t ^ (-3 : ℝ) = 1 / (8 * Real.pi ^ 2) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) h2pi]
    have hpow : (2 * Real.pi) ^ (-3 + 1 : ℝ) = ((2 * Real.pi) ^ 2)⁻¹ := by
      rw [show (-3 + 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h2pi.le, Real.rpow_natCast]
    rw [hpow]
    field_simp [hpi.ne']
    ring
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi3 : (31415 / 10000 : ℝ) ^ 3 ≤ Real.pi ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  calc (2 / Real.pi) * ∫ t in Set.Ioi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ)
      ≤ (2 / Real.pi) * (1 / (8 * Real.pi ^ 2)) := by
        rw [← heval]
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 1 / (4 * Real.pi ^ 3) := by field_simp [hpi.ne']; ring
    _ ≤ 1 / (4 * (31415 / 10000 : ℝ) ^ 3) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    _ ≤ 807 / 100000 := by norm_num

/-- Sharp `p = 3` exponential bound:
`(1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ))`. -/
public theorem ball_sinc_integral_three_le_exp :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ (3 : ℝ)) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_abs_sinc_rpow_Ioi (p := 3) (by norm_num)
  rw [integral_abs_sinc_rpow_eq_two_mul_Ioi (p := 3) (by norm_num)]
  have hfold : (1 / Real.pi) * (2 * ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ (3 : ℝ)) =
      (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ (3 : ℝ) := by ring
  rw [hfold]
  have hsplit1 : ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ (3 : ℝ) =
      (∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ (3 : ℝ)) +
      (∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ (3 : ℝ)) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi hpi.le)),
      Set.Ioc_union_Ioi_eq_Ioi hpi.le]
  have hsplit2 : ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ (3 : ℝ) =
      (∫ t in Set.Ioc Real.pi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ)) +
      (∫ t in Set.Ioi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ)) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set fun _ ht => lt_trans hpi ht.left)
      (hint.mono_set (Set.Ioi_subset_Ioi (by linarith))),
      Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
  rw [hsplit1, hsplit2, mul_add, mul_add]
  have h1 := integral_Ioc_zero_pi_abs_sinc_cube_le
  have h2 := integral_Ioc_pi_two_pi_abs_sinc_cube_le
  have h3 := integral_Ioi_two_pi_abs_sinc_cube_le
  have hexp : (299 / 384 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have h := exp_neg_ge_one_sub_add_sub (u := (1 / 4 : ℝ)) (by norm_num)
    linarith
  linarith

private theorem ball_sinc_integral_le_of_between_two_three {p : ℝ} (hp2 : 2 < p) (hp3 : p < 3) :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p) := by
  set θ : ℝ := p - 2
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  set r : ℝ := (1 - θ)⁻¹
  set q : ℝ := θ⁻¹
  have hrq : r.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨one_lt_inv_iff₀.mpr ⟨by linarith, by linarith⟩, ?_⟩
    simp only [r, q, inv_inv]
    ring
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hq_pos : 0 < q := inv_pos.mpr hθ0
  set f : ℝ → ℝ := fun t => |Real.sinc t| ^ (2 * (1 - θ))
  set g : ℝ → ℝ := fun t => |Real.sinc t| ^ (3 * θ)
  have hf_nn : 0 ≤ᵐ[volume] f :=
    Filter.Eventually.of_forall fun t => Real.rpow_nonneg (abs_nonneg _) _
  have hg_nn : 0 ≤ᵐ[volume] g :=
    Filter.Eventually.of_forall fun t => Real.rpow_nonneg (abs_nonneg _) _
  have hprod : ∀ t : ℝ, |Real.sinc t| ^ p = f t * g t := by
    intro t
    by_cases h0 : |Real.sinc t| = 0
    · simp [f, g, h0, Real.zero_rpow (by linarith : p ≠ 0),
        Real.zero_rpow (by nlinarith : 2 * (1 - θ) ≠ 0),
        Real.zero_rpow (by nlinarith : 3 * θ ≠ 0)]
    · have hpos : 0 < |Real.sinc t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      simp only [f, g, ← Real.rpow_add hpos]
      congr 1
      simp only [θ]
      ring
  have hfp : ∀ t : ℝ, f t ^ r = |Real.sinc t| ^ (2 : ℝ) := by
    intro t
    simp only [f, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    simp only [r]
    field_simp [show (1 - θ) ≠ 0 by linarith]
  have hgq : ∀ t : ℝ, g t ^ q = |Real.sinc t| ^ (3 : ℝ) := by
    intro t
    simp only [g, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    simp only [q]
    field_simp [hθ0.ne']
  have hf_meas : AEStronglyMeasurable f volume :=
    (continuous_abs_sinc_rpow (p := 2 * (1 - θ)) (by nlinarith)).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g volume :=
    (continuous_abs_sinc_rpow (p := 3 * θ) (by nlinarith)).aestronglyMeasurable
  have hf_mem : MemLp f (ENNReal.ofReal r) volume := by
    change eLpNorm f (ENNReal.ofReal r) volume < ⊤
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hr_pos).ne'
      ENNReal.ofReal_ne_top hf_meas, ENNReal.toReal_ofReal hr_pos.le]
    have heq : (fun t : ℝ => ‖f t‖ₑ ^ r) = fun t : ℝ => ‖|Real.sinc t| ^ (2 : ℝ)‖ₑ := by
      ext t
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hr_pos.le, hfp t]
    rw [heq]
    exact (integrable_abs_sinc_rpow (p := 2) (by norm_num)).hasFiniteIntegral
  have hg_mem : MemLp g (ENNReal.ofReal q) volume := by
    change eLpNorm g (ENNReal.ofReal q) volume < ⊤
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top hg_meas, ENNReal.toReal_ofReal hq_pos.le]
    have heq : (fun t : ℝ => ‖g t‖ₑ ^ q) = fun t : ℝ => ‖|Real.sinc t| ^ (3 : ℝ)‖ₑ := by
      ext t
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hq_pos.le, hgq t]
    rw [heq]
    exact (integrable_abs_sinc_rpow (p := 3) (by norm_num)).hasFiniteIntegral
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hrq hf_nn hg_nn hf_mem hg_mem
  simp_rw [← hprod, hfp, hgq] at hholder
  rw [show (1 : ℝ) / r = 1 - θ by simp [r], show (1 : ℝ) / q = θ by simp [q]] at hholder
  have hpi : 0 < Real.pi := Real.pi_pos
  have hI2 : ∫ t : ℝ, |Real.sinc t| ^ (2 : ℝ) = Real.pi := by
    have hsq : (fun t : ℝ => |Real.sinc t| ^ (2 : ℝ)) = fun t : ℝ => (Real.sinc t) ^ 2 := by
      ext t
      simp
    rw [hsq]
    have hfull := integral_sinc_sq
    field_simp [hpi.ne'] at hfull
    linarith
  have hI3 : ∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ) ≤ Real.pi * Real.exp (-(1 / 4 : ℝ)) := by
    have h := ball_sinc_integral_three_le_exp
    rw [one_div, inv_mul_le_iff₀ hpi] at h
    exact h
  have hstep : (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.exp (-(θ / 4)) := by
    calc (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p
        ≤ (1 / Real.pi) * ((∫ t : ℝ, |Real.sinc t| ^ (2 : ℝ)) ^ (1 - θ) *
            (∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ)) ^ θ) :=
          mul_le_mul_of_nonneg_left hholder (by positivity)
      _ ≤ (1 / Real.pi) * (Real.pi ^ (1 - θ) * (Real.pi * Real.exp (-(1 / 4 : ℝ))) ^ θ) := by
          rw [hI2]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          exact Real.rpow_le_rpow
            (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hI3 hθ0.le
      _ = Real.exp (-(θ / 4)) := by
          rw [Real.mul_rpow hpi.le (Real.exp_pos _).le,
            show (1 / Real.pi) * (Real.pi ^ (1 - θ) *
                (Real.pi ^ θ * Real.exp (-(1 / 4 : ℝ)) ^ θ)) =
              (1 / Real.pi) * (Real.pi ^ (1 - θ) * Real.pi ^ θ) *
                Real.exp (-(1 / 4 : ℝ)) ^ θ by ring,
            ← Real.rpow_add hpi, show (1 - θ) + θ = 1 by ring, Real.rpow_one,
            one_div_mul_cancel hpi.ne', one_mul, ← Real.exp_mul]
          congr 1
          ring
  refine hstep.trans ?_
  rw [Real.le_sqrt (Real.exp_pos _).le (by positivity), sq, ← Real.exp_add]
  have hlin : p / 2 ≤ Real.exp (θ / 2) := by
    have h := Real.add_one_le_exp (θ / 2)
    have hrew : θ / 2 + 1 = p / 2 := by simp only [θ]; ring
    linarith
  have hinv : Real.exp (-(θ / 4) + -(θ / 4)) = (Real.exp (θ / 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hinv, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by linarith)]
  linarith

/-- Keith Ball's (1986) sharp `L^p` sinc integral inequality for all `p ≥ 2`:
`(1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p)`. -/
public theorem ball_sinc_integral_le {p : ℝ} (hp : 2 ≤ p) :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have hsq : (fun t : ℝ => |Real.sinc t| ^ (2 : ℝ)) = fun t : ℝ => (Real.sinc t) ^ 2 := by
      ext t
      simp
    rw [hsq, integral_sinc_sq]
    norm_num
  · by_cases hp3 : p < 3
    · exact ball_sinc_integral_le_of_between_two_three hp2 hp3
    · exact ball_sinc_integral_le_of_three_le (not_lt.mp hp3)

/-- Sharpness of Keith Ball's inequality at `p = 2`: equality holds with value `√(2 / 2) = 1`. -/
public theorem ball_sinc_integral_tight_at_two :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ (2 : ℝ) = Real.sqrt (2 / 2) := by
  have hsq : (fun t : ℝ => |Real.sinc t| ^ (2 : ℝ)) = fun t : ℝ => (Real.sinc t) ^ 2 := by
    ext t
    simp
  rw [hsq, integral_sinc_sq]
  norm_num

/-- Scaled Keith Ball inequality for `t ↦ |Real.sinc (c * t)| ^ p`:
for `c ≠ 0` and `p ≥ 2`,
`∫ t : ℝ, |Real.sinc (c * t)| ^ p ≤ Real.pi * Real.sqrt (2 / p) / |c|`. -/
public theorem integral_abs_sinc_mul_rpow_le {c p : ℝ} (hc : c ≠ 0) (hp : 2 ≤ p) :
    ∫ t : ℝ, |Real.sinc (c * t)| ^ p ≤ Real.pi * Real.sqrt (2 / p) / |c| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  rw [Measure.integral_comp_mul_left (fun u : ℝ => |Real.sinc u| ^ p) c, smul_eq_mul, abs_inv]
  have hball := ball_sinc_integral_le hp
  have hint : ∫ u : ℝ, |Real.sinc u| ^ p ≤ Real.pi * Real.sqrt (2 / p) := by
    rw [one_div, inv_mul_le_iff₀ hpi] at hball
    exact hball
  calc |c|⁻¹ * ∫ u : ℝ, |Real.sinc u| ^ p
      ≤ |c|⁻¹ * (Real.pi * Real.sqrt (2 / p)) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hc_pos.le)
    _ = Real.pi * Real.sqrt (2 / p) / |c| := by ring

end Cslib.Probability.AntiConcentration.BallSincIntegral
