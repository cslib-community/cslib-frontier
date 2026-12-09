/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Davide Paglieri
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.AntiConcentration.BallSincIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Defs.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Keith Ball's Sharp $L^p$ Sinc Integral Inequality

Target spine: `unconditional-circuit-proof-lb` (Part of `#272`, Part of `#2483` Deliverable 4b).

This module publicly re-exports Keith Ball's (1986) sharp $L^p$ sinc integral theorems
(`integrable_abs_sinc_rpow`, `integral_sinc_sq`, `ball_sinc_integral_three_le_exp`,
`ball_sinc_integral_le`, `integral_abs_sinc_mul_rpow_le`) from
`CslibFrontier.Probability.AntiConcentration.BallSincIntegral`, and adds auxiliary sinc/Fejér
estimates used by weighted-threshold anti-concentration (`EsseenRogozinConcentration`,
`DiscreteLtfAntiConc`, `RademacherAntiConc`).

## Main results (additional to `Probability.AntiConcentration.BallSincIntegral`)

- `abs_sinc_le_inv_abs`, `continuous_abs_sinc_rpow`, `integrableOn_abs_sinc_rpow_Ioi`,
  `integrable_sinc_sq`: auxiliary integrability and pointwise modulus bounds.
- `integral_abs_sinc_rpow_eq_two_mul_Ioi`: evenness folding to `Set.Ioi 0`.
- `twenty_three_div_twenty_four_le_sinc`: elementary lower bound `(23 / 24 : ℝ) ≤ Real.sinc s`
  for `|s| ≤ 1 / 2`.
- `fejer_cosine_integral`: exact Fejér cosine integral
  `∫ t in Set.Icc (-a) a, (1 - |t| / a) * Real.cos (t * u) = a * (Real.sinc (a * u / 2)) ^ 2`.
- `sinc_le_exp_neg_sq_div_six_sub_pow_four`: elementary sharp bound
  `Real.sinc t ≤ Real.exp (-(t ^ 2) / 6 - (t ^ 4) / 180)` on `[0, π]`.
- `sinc_tail_integral_le`: elementary tail bound
  `(2 / Real.pi) * ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p ≤ 2 / ((p - 1) * Real.pi ^ p)`.
- `ball_sinc_integral_tight_at_two`: sharpness equality at `p = 2`.

## References

- K. Ball, "Cube slicing in $\mathbb{R}^n$", *Proc. Amer. Math. Soc.* **97** (1986), 465–473.
-/

set_option autoImplicit false

namespace Cslib.Probability.AntiConcentration.BallSincIntegral

open MeasureTheory Set Filter Topology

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

private theorem sub_cube_div_six_le_sin {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 ≤ Real.sin u := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht =>
    sub_nonneg.mpr (Real.sin_le ht)
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - 1 + t ^ 2 / 2 := by
    intro t ht
    have hd : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun x => Real.cos x - 1 + x ^ 2 / 2) (x - Real.sin x) x := by
      intro x _
      refine HasDerivAt.congr_deriv
        (((Real.hasDerivAt_cos x).sub_const 1).add ((hasDerivAt_pow 2 x).div_const 2)) ?_
      ring
    have hmono : MonotoneOn (fun x => Real.cos x - 1 + x ^ 2 / 2) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hd x (interior_subset hx)).deriv]
          exact h1 x (interior_subset hx).left)
    have h0 := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    simpa using h0
  have hd3 : ∀ x ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun x => Real.sin x - x + x ^ 3 / 6) (Real.cos x - 1 + x ^ 2 / 2) x := by
    intro x _
    refine HasDerivAt.congr_deriv
      (((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 3 x).div_const 6)) ?_
    ring
  have hmono3 : MonotoneOn (fun x => Real.sin x - x + x ^ 3 / 6) (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x hx => (hd3 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd3 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hd3 x (interior_subset hx)).deriv]
        exact h2 x (interior_subset hx).left)
  have h0 := hmono3 (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0)] at h0
  linarith

/-- Elementary lower bound `(23 / 24 : ℝ) ≤ Real.sinc s` for `|s| ≤ 1 / 2`. -/
public theorem twenty_three_div_twenty_four_le_sinc {s : ℝ} (hs : |s| ≤ 1 / 2) :
    (23 / 24 : ℝ) ≤ Real.sinc s := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [Real.sinc_zero]
    norm_num
  · have hpos : 0 < |s| := abs_pos.mpr hs0
    have hsin : |s| - |s| ^ 3 / 6 ≤ Real.sin |s| := sub_cube_div_six_le_sin (abs_nonneg s)
    have hsq : |s| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      nlinarith [abs_nonneg s]
    have hlin : (23 / 24 : ℝ) * |s| ≤ Real.sin |s| := by
      have hcube : |s| ^ 3 / 6 ≤ (1 / 24 : ℝ) * |s| := by
        have : |s| ^ 3 = |s| ^ 2 * |s| := by ring
        rw [this]
        nlinarith [abs_nonneg s]
      linarith
    have hsinc_eq : Real.sinc s = Real.sin |s| / |s| := by
      rcases le_or_gt 0 s with h | h
      · rw [abs_of_nonneg h, Real.sinc_of_ne_zero hs0]
      · rw [abs_of_neg h, Real.sin_neg, Real.sinc_of_ne_zero hs0, neg_div_neg_eq]
    rw [hsinc_eq, le_div_iff₀ hpos]
    exact hlin

/-- Exact evaluation of the Fejér cosine integral on `[-a, a]` for `a > 0`:
`∫ t in Set.Icc (-a) a, (1 - |t| / a) * Real.cos (t * u) = a * (Real.sinc (a * u / 2)) ^ 2`. -/
public theorem fejer_cosine_integral {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∫ t in Set.Icc (-a) a, (1 - |t| / a) * Real.cos (t * u) =
      a * (Real.sinc (a * u / 2)) ^ 2 := by
  have hle : -a ≤ a := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hcont : Continuous fun t : ℝ => (1 - |t| / a) * Real.cos (t * u) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-a) 0)
    (hcont.intervalIntegrable (μ := volume) 0 a)).symm
  rw [hsplit]
  have hneg : ∫ t in (-a)..0, (1 - |t| / a) * Real.cos (t * u) =
      ∫ t in (0 : ℝ)..a, (1 - |t| / a) * Real.cos (t * u) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a)
      (f := fun t : ℝ => (1 - |t| / a) * Real.cos (t * u))
    simpa [abs_neg, neg_mul, Real.cos_neg] using hcomp.symm
  rw [hneg, ← two_mul]
  have heq : ∫ t in (0 : ℝ)..a, (1 - |t| / a) * Real.cos (t * u) =
      ∫ t in (0 : ℝ)..a, (1 - t / a) * Real.cos (t * u) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (le_of_lt ha)] at ht
    rw [abs_of_nonneg ht.left]
  rw [heq]
  by_cases hu : u = 0
  · subst hu
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt (fun s : ℝ => s - s ^ 2 / (2 * a)) ((1 - t / a) * Real.cos (t * 0)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / (2 * a)) (t / a) t := by
        have hdiv := hpow.div_const (2 * a)
        have hval : 2 * t / (2 * a) = t / a := by field_simp [ne_of_gt ha]
        rwa [hval] at hdiv
      have hsub : HasDerivAt (fun s : ℝ => s - s ^ 2 / (2 * a)) (1 - t / a) t := h1.sub h2
      simpa using hsub
    have hint : IntervalIntegrable (fun t : ℝ => (1 - t / a) * Real.cos (t * 0)) volume 0 a :=
      (by fun_prop : Continuous fun t : ℝ => (1 - t / a) * Real.cos (t * 0)).intervalIntegrable 0 a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    rw [mul_zero, zero_div, Real.sinc_zero]
    field_simp [ne_of_gt ha]
    ring
  · let F : ℝ → ℝ :=
      fun t => (1 - t / a) * (Real.sin (t * u) / u) - Real.cos (t * u) / (a * u ^ 2)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) a, HasDerivAt F ((1 - t / a) * Real.cos (t * u)) t := by
      intro t _
      have hA : HasDerivAt (fun s : ℝ => 1 - s / a) (-(1 / a)) t :=
        ((hasDerivAt_id' t).div_const a).const_sub (1 : ℝ)
      have htu : HasDerivAt (fun s : ℝ => s * u) u t := by
        have h := (hasDerivAt_id' t).mul_const u
        rwa [one_mul] at h
      have hB : HasDerivAt (fun s : ℝ => Real.sin (s * u) / u) (Real.cos (t * u)) t := by
        have hdiv := htu.sin.div_const u
        rwa [mul_div_cancel_right₀ _ hu] at hdiv
      have hC : HasDerivAt (fun s : ℝ => Real.cos (s * u) / (a * u ^ 2))
          (-(Real.sin (t * u) / (a * u))) t := by
        convert htu.cos.div_const (a * u ^ 2) using 1
        field_simp [ne_of_gt ha, hu]
      have hraw := (hA.mul hB).sub hC
      have hval : -(1 / a) * (Real.sin (t * u) / u) + (1 - t / a) * Real.cos (t * u) -
          -(Real.sin (t * u) / (a * u)) = (1 - t / a) * Real.cos (t * u) := by
        field_simp [ne_of_gt ha, hu]
        ring
      rwa [hval] at hraw
    have hint : IntervalIntegrable (fun t : ℝ => (1 - t / a) * Real.cos (t * u)) volume 0 a :=
      (by fun_prop : Continuous fun t : ℝ => (1 - t / a) * Real.cos (t * u)).intervalIntegrable 0 a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hau : a * u / 2 ≠ 0 := by
      have : a * u ≠ 0 := mul_ne_zero (ne_of_gt ha) hu
      exact div_ne_zero this two_ne_zero
    rw [Real.sinc_of_ne_zero hau]
    have hcos : 1 - Real.cos (a * u) = 2 * (Real.sin (a * u / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul (a * u / 2)
      have hsin2 := Real.sin_sq_add_cos_sq (a * u / 2)
      have heq2 : 2 * (a * u / 2) = a * u := by ring
      rw [heq2] at h2
      linarith
    dsimp only [F]
    have hane : a ≠ 0 := ne_of_gt ha
    have hdiff : 2 * ((1 - a / a) * (Real.sin (a * u) / u) - Real.cos (a * u) / (a * u ^ 2) -
        ((1 - 0 / a) * (Real.sin (0 * u) / u) - Real.cos (0 * u) / (a * u ^ 2))) =
        2 * (1 - Real.cos (a * u)) / (a * u ^ 2) := by
      simp only [div_self hane, sub_self, zero_mul, zero_div, sub_zero, Real.sin_zero,
        Real.cos_zero, mul_zero, zero_sub]
      ring
    rw [hdiff, hcos]
    field_simp [hane, hu]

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

/-- Sharpness of Keith Ball's inequality at `p = 2`: equality holds with value `√(2 / 2) = 1`. -/
public theorem ball_sinc_integral_tight_at_two :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ (2 : ℝ) = Real.sqrt (2 / 2) := by
  have hsq : (fun t : ℝ => |Real.sinc t| ^ (2 : ℝ)) = fun t : ℝ => (Real.sinc t) ^ 2 := by
    ext t
    simp
  rw [hsq, integral_sinc_sq]
  norm_num

end Cslib.Probability.AntiConcentration.BallSincIntegral
