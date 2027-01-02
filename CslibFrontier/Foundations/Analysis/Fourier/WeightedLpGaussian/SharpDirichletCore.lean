/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.WeightedLpGaussian.Basic

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Wallis–Beta Arch Integral and Sharp Dirichlet Weighted-`L^p` Lower Bound

Evaluates the Wallis–Beta integral `∫ u in 0..1, sin(π u) ^ p = Γ((p + 1) / 2) / (√π Γ(p / 2 + 1))`
and combines it with a sharp main-lobe lower bound and AM-HM side-lobe pairing to prove
`dirichlet_weighted_lp_sharp_ge` for every `B ≥ 2` and `0 < p < 1`.

## Main definitions

* `Cslib.Analysis.Fourier.WeightedLpGaussian.lpMainLobeSlope`: concave-chord slope on `[0, 1 / 2]`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.lpMainLobeSharp`: sharp main-lobe lower bound.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.lpWallisArch`: Wallis arch constant
  `Γ((p + 1) / 2) / (√π * Γ(p / 2 + 1))`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.lpDirichletLowerSharp`: combined main-lobe and
  midpoint-harmonic side-lobe lower bound.

## Main results

* `Cslib.Analysis.Fourier.WeightedLpGaussian.dirichlet_weighted_lp_sharp_ge`: sharp weighted-`L^p`
  lower bound for `dirichletKernelC B` for all `B ≥ 2` and `0 < p < 1`.

## References

Original proof built on Mathlib's Beta-function, Gamma-function, and interval-integral libraries.
-/

public section

noncomputable section

open Real MeasureTheory Set Filter BigOperators Complex
open scoped Real Nat Topology

namespace Cslib.Analysis.Fourier.WeightedLpGaussian

/-- Concave-chord slope constant for `(1 - (π² / 6) u²) ^ p ≥ 1 - lpMainLobeSlope p * u²` on
`[0, 1/2]`. -/
@[expose] def lpMainLobeSlope (p : ℝ) : ℝ :=
  4 * (1 - (1 - Real.pi ^ 2 / 24) ^ p)

/-- Sharp elementary main-lobe weighted `L^p` lower bound. -/
@[expose] def lpMainLobeSharp (p : ℝ) : ℝ :=
  let A := lpMainLobeSlope p
  2 * (((1 / 2 : ℝ) ^ p / p - A * ((1 / 2 : ℝ) ^ (p + 2) / (p + 2))) +
    ((1 / 2 : ℝ) ^ (p + 1) / (p + 1) +
     (1 / 2 : ℝ) ^ (p + 2) / (p + 2) +
     (1 - A) * ((1 / 2 : ℝ) ^ (p + 3) / (p + 3)) +
     (1 - A) * ((1 / 2 : ℝ) ^ (p + 4) / (p + 4)) -
     A * ((1 / 2 : ℝ) ^ (p + 5) / (p + 5)) -
     A * ((1 / 2 : ℝ) ^ (p + 6) / (p + 6))))

/-- Exact Wallis arch integral `∫_0^1 sin(π u)^p du = Γ((p+1)/2) / (√π * Γ(p/2 + 1))`. -/
@[expose] def lpWallisArch (p : ℝ) : ℝ :=
  Real.Gamma ((p + 1) / 2) / (Real.sqrt Real.pi * Real.Gamma (p / 2 + 1))

/-- Sharp Dirichlet weighted `L^p` lower bound with exact Wallis arch and midpoint harmonic sum. -/
@[expose] def lpDirichletLowerSharp (B : ℕ) (p : ℝ) : ℝ :=
  lpMainLobeSharp p + (2 * lpWallisArch p / Real.pi ^ p) *
    (∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 : ℝ) / ((k : ℝ) + 1 / 2))

/-! ## Measure-theoretic and analytic helpers -/

/-- Elementary sine lower bound `sin t ≥ t (1 - t²/6)` for `t ≥ 0`. -/
private lemma sin_ge_mul_one_sub_sq_div_six {t : ℝ} (ht : 0 ≤ t) :
    t * (1 - t ^ 2 / 6) ≤ Real.sin t := by
  rcases eq_or_lt_of_le ht with h | h
  · subst h
    simp
  · have hgt := Real.sin_gt_sub_cube h
    have hEq : t * (1 - t ^ 2 / 6) = t - t ^ 3 / 6 := by ring
    rw [hEq]
    linarith

/-- Concave-chord lower bound for `x ↦ x^p` on `[0, 1]`. -/
private lemma rpow_chord {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {c : ℝ} (hc1 : c ≤ 1)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 - y * (1 - (1 - c) ^ p) ≤ (1 - c * y) ^ p := by
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) :=
    Real.concaveOn_rpow hp0 hp1
  have h := hconc.2 (Set.mem_Ici.mpr (by norm_num) : (1 : ℝ) ∈ Set.Ici (0 : ℝ))
    (Set.mem_Ici.mpr (by linarith) : (1 - c) ∈ Set.Ici (0 : ℝ))
    (show 0 ≤ 1 - y by linarith) (show 0 ≤ y from hy0)
    (by ring : (1 - y) + y = 1)
  simp only [smul_eq_mul, Real.one_rpow] at h
  have hR : (1 - y) * 1 + y * (1 - c) = 1 - c * y := by ring
  have hL : (1 - y) * 1 + y * (1 - c) ^ p = 1 - y * (1 - (1 - c) ^ p) := by ring
  rw [hR, hL] at h
  exact h

/-- Real Beta integral on `(0, 1)` via `Complex.reCLM` and `Complex.betaIntegral`. -/
private lemma wallisBeta_integral_Ioo {p : ℝ} (hp0 : 0 < p) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ ((p - 1) / 2) * (1 - x) ^ (-(1 / 2 : ℝ)) =
      Real.Gamma ((p + 1) / 2) * Real.sqrt Real.pi / Real.Gamma (p / 2 + 1) := by
  let u : ℝ := (p + 1) / 2
  let v : ℝ := 1 / 2
  have hu : 0 < (u : ℂ).re := by simp [u]; linarith
  have hv : 0 < (v : ℂ).re := by simp [v]
  have hint := (Complex.betaIntegral_convergent hu hv).1.mono_set Ioo_subset_Ioc_self
  have heq : EqOn (fun x : ℝ => Complex.reCLM ((x : ℂ) ^ ((u : ℂ) - 1) *
      (1 - (x : ℂ)) ^ ((v : ℂ) - 1)))
      (fun x => x ^ ((p - 1) / 2) * (1 - x) ^ (-(1 / 2 : ℝ))) (Ioo 0 1) := fun x hx => by
    simp only [Complex.reCLM_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow hx.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le),
      ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 2 <;> [dsimp [u]; dsimp [v]] <;> ring
  rw [← setIntegral_congr_fun measurableSet_Ioo heq, Complex.reCLM.integral_comp_comm hint,
    Complex.reCLM_apply, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← Complex.betaIntegral,
    Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ) hu hv, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, Complex.ofReal_re, show v = 1 / 2 from rfl, Real.Gamma_one_half_eq,
    show u + 1 / 2 = p / 2 + 1 by dsimp [u]; ring]

/-- Substitution `x = sin(t)^2` on `(0, π/2)` via `integral_image_eq_integral_abs_deriv_smul`. -/
private lemma integral_sin_rpow_half_pi {p : ℝ} (hp0 : 0 < p) :
    2 * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ p =
      Real.Gamma ((p + 1) / 2) * Real.sqrt Real.pi / Real.Gamma (p / 2 + 1) := by
  let g : ℝ → ℝ := fun x => x ^ ((p - 1) / 2) * (1 - x) ^ (-(1 / 2 : ℝ))
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt (fun x : ℝ => Real.sin x ^ 2) (2 * Real.sin t * Real.cos t)
        (Ioo 0 (Real.pi / 2)) t := fun t _ =>
    (((Real.hasDerivAt_sin t).pow 2).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => Real.sin x ^ 2) (Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro a ha b hb h
    have hsa := Real.sin_pos_of_mem_Ioo ⟨ha.1, by linarith [ha.2, Real.pi_pos]⟩
    have hsb := Real.sin_pos_of_mem_Ioo ⟨hb.1, by linarith [hb.2, Real.pi_pos]⟩
    exact Real.strictMonoOn_sin.injOn ⟨by linarith [ha.1, Real.pi_pos], ha.2.le⟩
      ⟨by linarith [hb.1, Real.pi_pos], hb.2.le⟩ (by nlinarith)
  have him : (fun t : ℝ => Real.sin t ^ 2) '' Ioo 0 (Real.pi / 2) = Ioo 0 1 := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      have hs := Real.sin_pos_of_mem_Ioo ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
      have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      exact ⟨sq_pos_of_pos hs, by nlinarith [Real.sin_sq_add_cos_sq t, sq_pos_of_pos hc]⟩
    · intro u hu
      have hs0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
      have hs1 : Real.sqrt u < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hu.2)
      refine ⟨Real.arcsin (Real.sqrt u),
        ⟨Real.arcsin_pos.mpr hs0, Real.arcsin_lt_pi_div_two.mpr hs1⟩, ?_⟩
      dsimp only
      rw [Real.sin_arcsin (by linarith) hs1.le, Real.sq_sqrt hu.1.le]
  have hkey : EqOn (fun t : ℝ => |2 * Real.sin t * Real.cos t| • g (Real.sin t ^ 2))
      (fun t => 2 * Real.sin t ^ p) (Ioo 0 (Real.pi / 2)) := fun t ht => by
    have hs := Real.sin_pos_of_mem_Ioo ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    simp only [g, smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * Real.sin t * Real.cos t)]
    rw [show 1 - Real.sin t ^ 2 = Real.cos t ^ 2 by linarith [Real.sin_sq_add_cos_sq t],
      ← Real.rpow_natCast (Real.sin t) 2, ← Real.rpow_mul hs.le,
      ← Real.rpow_natCast (Real.cos t) 2, ← Real.rpow_mul hc.le,
      show ((2 : ℕ) : ℝ) * ((p - 1) / 2) = p - 1 by push_cast; ring,
      show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -(1 : ℝ) by push_cast; ring,
      Real.rpow_neg hc.le, Real.rpow_one,
      show 2 * Real.sin t * Real.cos t * (Real.sin t ^ (p - 1) * (Real.cos t)⁻¹) =
        2 * (Real.sin t ^ (p - 1) * Real.sin t) * (Real.cos t * (Real.cos t)⁻¹) by ring,
      mul_inv_cancel₀ hc.ne', mul_one, ← Real.rpow_add_one hs.ne', sub_add_cancel]
  have hJac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g
  rw [him, wallisBeta_integral_Ioo hp0, setIntegral_congr_fun measurableSet_Ioo hkey,
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by positivity)] at hJac
  exact hJac.symm

/-- Scaling `u ↦ π u` for the Wallis integrand. -/
private lemma integral_sin_pi_mul_rpow (p : ℝ) :
    ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * u) ^ p =
      Real.pi⁻¹ * ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ p := by
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := Real.pi)
    (f := fun t : ℝ => Real.sin t ^ p) Real.pi_ne_zero
  simpa [smul_eq_mul, mul_one, mul_zero] using h

/-- Symmetry `sin(π - t) = sin t` halves the interval `[0, π]`. -/
private lemma integral_sin_pow_pi_eq_two_mul {p : ℝ} (hp0 : 0 < p) :
    ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ p =
      2 * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ p := by
  let f : ℝ → ℝ := fun t => Real.sin t ^ p
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (Real.continuous_sin.continuousAt).rpow continuousAt_const (Or.inr hp0)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (f := f) (hcont.intervalIntegrable 0 (Real.pi / 2))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi)
  have hsecond : ∫ t in (Real.pi / 2)..Real.pi, f t =
      ∫ t in (0 : ℝ)..(Real.pi / 2), f t := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := f) (d := Real.pi) (a := Real.pi / 2) (b := Real.pi)
    have hEq : EqOn (fun x : ℝ => f (Real.pi - x)) f (Set.uIcc (Real.pi / 2) Real.pi) := by
      intro x _
      dsimp [f]
      rw [Real.sin_pi_sub]
    rw [intervalIntegral.integral_congr hEq] at hcomp
    have hlo : Real.pi - Real.pi = 0 := by ring
    have hhi : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [hlo, hhi] at hcomp
    exact hcomp
  linarith

private lemma continuous_sin_pi_rpow {p : ℝ} (hp0 : 0 < p) :
    Continuous (fun u : ℝ => (Real.sin (Real.pi * u)) ^ p) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.rpow
    continuousAt_const (Or.inr hp0)

/-- Exact Wallis–Beta arch integral `∫ u in 0..1, sin(π u) ^ p = lpWallisArch p` for `0 < p`. -/
private lemma integral_sin_pi_rpow_eq_wallis {p : ℝ} (hp0 : 0 < p) :
    ∫ u in (0 : ℝ)..1, (Real.sin (Real.pi * u)) ^ p = lpWallisArch p := by
  rw [integral_sin_pi_mul_rpow p, integral_sin_pow_pi_eq_two_mul hp0, integral_sin_rpow_half_pi hp0]
  dsimp [lpWallisArch]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < p / 2 + 1)).ne']
  simpa [pow_two] using Real.sq_sqrt Real.pi_pos.le

/-- Positivity `0 < lpWallisArch p` for `0 < p`. -/
theorem lpWallisArch_pos {p : ℝ} (hp0 : 0 < p) : 0 < lpWallisArch p := by
  unfold lpWallisArch
  have h1 : 0 < Real.Gamma ((p + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h3 : 0 < Real.Gamma (p / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  exact div_pos h1 (mul_pos h2 h3)

/-! ## Dirichlet kernel algebra -/

private lemma continuous_dirichletKernelC (B : ℕ) :
    Continuous (fun θ : ℝ => dirichletKernelC B θ) := by
  induction B with
  | zero =>
      have h : (fun θ : ℝ => dirichletKernelC 0 θ) = fun _ => (0 : ℂ) := by
        funext θ
        simp [dirichletKernelC]
      rw [h]
      exact continuous_const
  | succ B ih =>
      have hterm : Continuous (fun θ : ℝ =>
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (B : ℂ) * (θ : ℂ))) := by
        exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have heq : (fun θ : ℝ => dirichletKernelC (B + 1) θ) =
          fun θ => dirichletKernelC B θ +
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (B : ℂ) * (θ : ℂ)) := by
        funext θ
        simp [dirichletKernelC, Finset.sum_range_succ]
      rw [heq]
      exact ih.add hterm

private lemma dirichletKernelC_eq_geom (B : ℕ) (θ : ℝ) :
    dirichletKernelC B θ =
      ∑ z ∈ Finset.range B,
        (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))) ^ z := by
  unfold dirichletKernelC
  apply Finset.sum_congr rfl
  intro z _
  rw [← Complex.exp_natCast_mul]
  congr 1
  ring

private lemma norm_exp_neg_two_pi_I_mul_sub_one (x : ℝ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (-2 * Real.pi * x)
  have harg : Complex.I * ((-2 * Real.pi * x : ℝ) : ℂ) =
      -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) := by
    push_cast
    ring
  rw [harg] at h
  have hsin : |2 * Real.sin ((-2 * Real.pi * x) / 2)| = 2 * |Real.sin (Real.pi * x)| := by
    have hdiv : (-2 * Real.pi * x) / 2 = -(Real.pi * x) := by ring
    rw [hdiv, Real.sin_neg, abs_mul, abs_neg]
    norm_num
  have hnorm : ‖2 * Real.sin ((-2 * Real.pi * x) / 2)‖ =
      |2 * Real.sin ((-2 * Real.pi * x) / 2)| := Real.norm_eq_abs _
  rw [hnorm, hsin] at h
  exact h

private lemma norm_dirichletKernelC_eq_abs_sin_div {B : ℕ} {θ : ℝ}
    (h : Real.sin (Real.pi * θ) ≠ 0) :
    ‖dirichletKernelC B θ‖ =
      |Real.sin (Real.pi * (B : ℝ) * θ) / Real.sin (Real.pi * θ)| := by
  set q : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ))
  have hsum : dirichletKernelC B θ = ∑ z ∈ Finset.range B, q ^ z :=
    dirichletKernelC_eq_geom B θ
  have hqnorm : ‖q - 1‖ = 2 * |Real.sin (Real.pi * θ)| :=
    norm_exp_neg_two_pi_I_mul_sub_one θ
  have hq1 : q ≠ 1 := by
    intro hq
    have hzero : ‖q - 1‖ = 0 := by simp [hq]
    rw [hqnorm] at hzero
    have hsinzero : |Real.sin (Real.pi * θ)| = 0 := by
      have := (mul_eq_zero.mp hzero).resolve_left (by norm_num)
      exact this
    exact h (abs_eq_zero.mp hsinzero)
  rw [hsum, geom_sum_eq hq1 B]
  have hqB : q ^ B = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((B : ℝ) * θ : ℝ)) := by
    dsimp only [q]
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hqBnorm : ‖q ^ B - 1‖ = 2 * |Real.sin (Real.pi * (B : ℝ) * θ)| := by
    rw [hqB]
    have := norm_exp_neg_two_pi_I_mul_sub_one ((B : ℝ) * θ)
    simpa [mul_assoc] using this
  rw [norm_div, hqBnorm, hqnorm, abs_div]
  have habs : |Real.sin (Real.pi * θ)| ≠ 0 := abs_ne_zero.mpr h
  field_simp [habs]

private lemma dirichletKernelC_neg_conj (B : ℕ) (θ : ℝ) :
    dirichletKernelC B (-θ) = starRingEnd ℂ (dirichletKernelC B θ) := by
  unfold dirichletKernelC
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  push_cast
  ring

private lemma norm_dirichletKernelC_neg (B : ℕ) (θ : ℝ) :
    ‖dirichletKernelC B (-θ)‖ = ‖dirichletKernelC B θ‖ := by
  rw [dirichletKernelC_neg_conj, Complex.norm_conj]

private lemma norm_dirichletKernelC_le (B : ℕ) (θ : ℝ) :
    ‖dirichletKernelC B θ‖ ≤ (B : ℝ) := by
  unfold dirichletKernelC
  calc ‖∑ z ∈ Finset.range B,
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (θ : ℂ))‖
      ≤ ∑ z ∈ Finset.range B,
        ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (θ : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ z ∈ Finset.range B, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Complex.norm_exp]
        simp
    _ = (B : ℝ) := by simp

private lemma intervalIntegrable_weighted_dirichlet_nonneg {B : ℕ}
    {p : ℝ} (hp0 : 0 < p) {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable
      (fun θ : ℝ => ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)) volume (0 : ℝ) x := by
  let f : ℝ → ℝ := fun θ => ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)
  have hf_meas : Measurable f := by
    dsimp [f]
    exact ((continuous_dirichletKernelC B).norm.measurable.pow_const p).mul
      (continuous_abs.measurable.pow_const (p - 1))
  have hg_int : IntervalIntegrable (fun θ : ℝ => (B : ℝ) ^ p * θ ^ (p - 1))
      volume (0 : ℝ) x := by
    have hpow : IntervalIntegrable (fun θ : ℝ => θ ^ (p - 1)) volume (0 : ℝ) x :=
      intervalIntegral.intervalIntegrable_rpow' (r := p - 1) (a := (0 : ℝ)) (b := x)
        (by linarith [hp0])
    exact hpow.const_mul ((B : ℝ) ^ p)
  have hle : (fun θ : ℝ => ‖f θ‖) ≤ᵐ[volume.restrict (Set.uIoc (0 : ℝ) x)]
      (fun θ : ℝ => (B : ℝ) ^ p * θ ^ (p - 1)) := by
    rw [Set.uIoc_of_le hx.le]
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro θ hθ
    have hθ0 : 0 < θ := hθ.1
    have hf_nonneg : 0 ≤ f θ := by
      dsimp [f]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
        (Real.rpow_nonneg (abs_nonneg θ) (p - 1))
    change ‖f θ‖ ≤ (B : ℝ) ^ p * θ ^ (p - 1)
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nonneg]
    dsimp only [f]
    have h1 : ‖dirichletKernelC B θ‖ ^ p ≤ (B : ℝ) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_dirichletKernelC_le B θ) hp0.le
    have h2 : 0 ≤ |θ| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg θ) (p - 1)
    calc ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)
        ≤ (B : ℝ) ^ p * |θ| ^ (p - 1) := mul_le_mul_of_nonneg_right h1 h2
      _ = (B : ℝ) ^ p * θ ^ (p - 1) := by rw [abs_of_pos hθ0]
  exact IntervalIntegrable.mono_fun' hg_int hf_meas.aestronglyMeasurable hle

private lemma intervalIntegrable_weighted_dirichlet {B : ℕ}
    {p : ℝ} (hp0 : 0 < p) (a b : ℝ) :
    IntervalIntegrable
      (fun θ : ℝ => ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)) volume a b := by
  refine intervalIntegrable_of_even (f := fun θ : ℝ =>
    ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)) ?_ ?_
  · intro x
    rw [norm_dirichletKernelC_neg, abs_neg]
  · intro x hx
    exact intervalIntegrable_weighted_dirichlet_nonneg hp0 hx

/-! ## The arch kernel `sin(π u)^p / (π^p u)` on `[0,1]` -/

private def archKernel (p u : ℝ) : ℝ :=
  (Real.sin (Real.pi * u)) ^ p / (Real.pi ^ p * u)

private lemma archKernel_nonneg {p u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ archKernel p u := by
  dsimp [archKernel]
  have hs : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_mem_Icc ⟨by positivity, by nlinarith [hu1, Real.pi_pos]⟩
  exact div_nonneg (Real.rpow_nonneg hs p)
    (mul_nonneg (Real.rpow_pos_of_pos Real.pi_pos p).le hu0)

private lemma archKernel_le_rpow_sub_one {p : ℝ} (hp0 : 0 < p) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    archKernel p u ≤ u ^ (p - 1) := by
  dsimp [archKernel]
  have hs0 : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_mem_Icc ⟨by positivity, by nlinarith [hu1, Real.pi_pos]⟩
  have hsle : Real.sin (Real.pi * u) ≤ Real.pi * u := Real.sin_le (by positivity)
  have hpow : Real.sin (Real.pi * u) ^ p ≤ (Real.pi * u) ^ p :=
    Real.rpow_le_rpow hs0 hsle hp0.le
  rw [Real.mul_rpow Real.pi_pos.le hu0.le] at hpow
  have hden : 0 < Real.pi ^ p * u := mul_pos (Real.rpow_pos_of_pos Real.pi_pos p) hu0
  rw [div_le_iff₀ hden]
  have hup : u ^ (p - 1) * u = u ^ p := by
    calc u ^ (p - 1) * u = u ^ (p - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = u ^ ((p - 1) + 1) := (Real.rpow_add hu0 (p - 1) 1).symm
      _ = u ^ p := by congr 1; ring
  calc Real.sin (Real.pi * u) ^ p
      ≤ Real.pi ^ p * u ^ p := hpow
    _ = u ^ (p - 1) * (Real.pi ^ p * u) := by rw [← hup]; ring

private lemma archKernel_integrable {p : ℝ} (hp0 : 0 < p) :
    IntervalIntegrable (archKernel p) volume 0 1 := by
  have hg : IntervalIntegrable (fun u : ℝ => u ^ (p - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (r := p - 1) (by linarith)
  have hmeas_sin : Measurable (fun u : ℝ => (Real.sin (Real.pi * u)) ^ p) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.pow_const p
  have hmeas_den : Measurable (fun u : ℝ => Real.pi ^ p * u) :=
    measurable_const.mul measurable_id
  have hmeas : Measurable (archKernel p) := hmeas_sin.div hmeas_den
  refine IntervalIntegrable.mono_fun' hg hmeas.aestronglyMeasurable ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply ae_restrict_of_forall_mem measurableSet_Ioc
  intro u hu
  have hu0 : 0 < u := hu.1
  have hu1 : u ≤ 1 := hu.2
  change ‖archKernel p u‖ ≤ u ^ (p - 1)
  have hnorm : ‖archKernel p u‖ = archKernel p u := by
    rw [Real.norm_eq_abs, abs_of_nonneg (archKernel_nonneg hu0.le hu1)]
  rw [hnorm]
  exact archKernel_le_rpow_sub_one hp0 hu0 hu1

private lemma sin_pi_rpow_ge_chord {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    (Real.pi * u) ^ p * (1 - lpMainLobeSlope p * u ^ 2) ≤ Real.sin (Real.pi * u) ^ p ∧
      0 ≤ 1 - lpMainLobeSlope p * u ^ 2 := by
  have hpi2 : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hx_nonneg : 0 ≤ 1 - (Real.pi * u) ^ 2 / 6 := by nlinarith [sq_nonneg u]
  have hsin_ge := sin_ge_mul_one_sub_sq_div_six (mul_nonneg Real.pi_pos.le hu0.le)
  have hpow_ge : (Real.pi * u * (1 - (Real.pi * u) ^ 2 / 6)) ^ p ≤
      Real.sin (Real.pi * u) ^ p :=
    Real.rpow_le_rpow (mul_nonneg (by positivity) hx_nonneg) hsin_ge hp0.le
  have hchord := rpow_chord hp0.le hp1.le (by linarith : Real.pi ^ 2 / 24 ≤ 1)
    (by positivity : (0 : ℝ) ≤ 4 * u ^ 2) (by linarith : 4 * u ^ 2 ≤ 1)
  have hchord' : 1 - lpMainLobeSlope p * u ^ 2 ≤ (1 - (Real.pi * u) ^ 2 / 6) ^ p := by
    have h1 : (4 * u ^ 2) * (1 - (1 - Real.pi ^ 2 / 24) ^ p) = lpMainLobeSlope p * u ^ 2 := by
      dsimp [lpMainLobeSlope]; ring
    have h2 : 1 - Real.pi ^ 2 / 24 * (4 * u ^ 2) = 1 - (Real.pi * u) ^ 2 / 6 := by ring
    rwa [h1, h2] at hchord
  have hAu_nonneg : 0 ≤ 1 - lpMainLobeSlope p * u ^ 2 := by
    have hApos : 0 < (1 - Real.pi ^ 2 / 24) ^ p :=
      Real.rpow_pos_of_pos (by linarith) p
    have hAlt : lpMainLobeSlope p ≤ 4 := by dsimp [lpMainLobeSlope]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hAlt (sq_nonneg u)]
  refine ⟨?_, hAu_nonneg⟩
  calc (Real.pi * u) ^ p * (1 - lpMainLobeSlope p * u ^ 2)
      ≤ (Real.pi * u) ^ p * (1 - (Real.pi * u) ^ 2 / 6) ^ p :=
        mul_le_mul_of_nonneg_left hchord' (Real.rpow_nonneg (by positivity) p)
    _ = (Real.pi * u * (1 - (Real.pi * u) ^ 2 / 6)) ^ p :=
        (Real.mul_rpow (by positivity) hx_nonneg).symm
    _ ≤ Real.sin (Real.pi * u) ^ p := hpow_ge

private lemma archKernel_ge_first {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    u ^ (p - 1) - lpMainLobeSlope p * u ^ (p + 1) ≤ archKernel p u := by
  rcases eq_or_lt_of_le hu0 with rfl | hu
  · simp [archKernel, Real.zero_rpow hp0.ne',
      Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  have hsin_pow_ge := (sin_pi_rpow_ge_chord hp0 hp1 hu hu1).1
  rw [Real.mul_rpow Real.pi_pos.le hu.le] at hsin_pow_ge
  have hden : 0 < Real.pi ^ p * u := mul_pos (Real.rpow_pos_of_pos Real.pi_pos p) hu
  have h1 : (Real.pi ^ p * u ^ p * (1 - lpMainLobeSlope p * u ^ 2)) / (Real.pi ^ p * u) ≤
      archKernel p u := div_le_div_of_nonneg_right hsin_pow_ge hden.le
  have hpi_ne : Real.pi ^ p ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos p).ne'
  have hup_div : u ^ p / u = u ^ (p - 1) := by rw [Real.rpow_sub hu p 1, Real.rpow_one]
  have hup2 : u ^ (p - 1) * u ^ 2 = u ^ (p + 1) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu]; congr 1; ring
  have h2 : (Real.pi ^ p * u ^ p * (1 - lpMainLobeSlope p * u ^ 2)) / (Real.pi ^ p * u) =
      u ^ (p - 1) - lpMainLobeSlope p * u ^ (p + 1) := by
    calc (Real.pi ^ p * u ^ p * (1 - lpMainLobeSlope p * u ^ 2)) / (Real.pi ^ p * u)
        = (u ^ p / u) * (1 - lpMainLobeSlope p * u ^ 2) := by field_simp [hpi_ne, hu.ne']
      _ = u ^ (p - 1) * (1 - lpMainLobeSlope p * u ^ 2) := by rw [hup_div]
      _ = u ^ (p - 1) - lpMainLobeSlope p * u ^ (p + 1) := by
          rw [mul_sub, mul_one, ← mul_left_comm, hup2]
  linarith [h1, h2]

private lemma archKernel_one_sub_ge_second {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    v ^ p * (1 - lpMainLobeSlope p * v ^ 2) * (1 + v + v ^ 2 + v ^ 3) ≤
      archKernel p (1 - v) := by
  rcases eq_or_lt_of_le hv0 with rfl | hv
  · simp [archKernel, Real.sin_pi, Real.zero_rpow hp0.ne']
  obtain ⟨hsin_pow_ge, hAu_nonneg⟩ := sin_pi_rpow_ge_chord hp0 hp1 hv hv1
  rw [Real.mul_rpow Real.pi_pos.le hv.le] at hsin_pow_ge
  have h1v : (0 : ℝ) < 1 - v := by linarith
  have hgeom : 1 + v + v ^ 2 + v ^ 3 ≤ (1 - v)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1v]
    nlinarith [pow_nonneg hv.le 4]
  have hpi_ne : Real.pi ^ p ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos p).ne'
  have hden : 0 < Real.pi ^ p * (1 - v) := mul_pos (Real.rpow_pos_of_pos Real.pi_pos p) h1v
  have hsin_eq : Real.sin (Real.pi * (1 - v)) = Real.sin (Real.pi * v) := by
    rw [show Real.pi * (1 - v) = Real.pi - Real.pi * v by ring, Real.sin_pi_sub]
  have h1 : (Real.pi ^ p * v ^ p * (1 - lpMainLobeSlope p * v ^ 2)) / (Real.pi ^ p * (1 - v)) ≤
      archKernel p (1 - v) := by
    dsimp [archKernel]; rw [hsin_eq]
    exact div_le_div_of_nonneg_right hsin_pow_ge hden.le
  have h2 : v ^ p * (1 - lpMainLobeSlope p * v ^ 2) * (1 + v + v ^ 2 + v ^ 3) ≤
      (Real.pi ^ p * v ^ p * (1 - lpMainLobeSlope p * v ^ 2)) / (Real.pi ^ p * (1 - v)) := by
    have hfrac : (Real.pi ^ p * v ^ p * (1 - lpMainLobeSlope p * v ^ 2)) /
          (Real.pi ^ p * (1 - v)) =
        v ^ p * (1 - lpMainLobeSlope p * v ^ 2) * (1 - v)⁻¹ := by field_simp [hpi_ne, h1v.ne']
    rw [hfrac]
    exact mul_le_mul_of_nonneg_left hgeom (mul_nonneg (Real.rpow_nonneg hv.le p) hAu_nonneg)
  exact le_trans h2 h1

private def Pfirst (p A u : ℝ) : ℝ :=
  u ^ (p - 1) - A * u ^ (p + 1)

private def Qfirst (p A u : ℝ) : ℝ :=
  u ^ p / p - A * (u ^ (p + 2) / (p + 2))

private def Psecond (p A v : ℝ) : ℝ :=
  v ^ p + v ^ (p + 1) + (1 - A) * v ^ (p + 2) + (1 - A) * v ^ (p + 3) -
    A * v ^ (p + 4) - A * v ^ (p + 5)

private def Qsecond (p A v : ℝ) : ℝ :=
  v ^ (p + 1) / (p + 1) + v ^ (p + 2) / (p + 2) +
    (1 - A) * (v ^ (p + 3) / (p + 3)) + (1 - A) * (v ^ (p + 4) / (p + 4)) -
    A * (v ^ (p + 5) / (p + 5)) - A * (v ^ (p + 6) / (p + 6))

private lemma Psecond_eq_factored {p A v : ℝ} (hp0 : 0 < p) (hv0 : 0 ≤ v) :
    v ^ p * (1 - A * v ^ 2) * (1 + v + v ^ 2 + v ^ 3) = Psecond p A v := by
  rcases eq_or_lt_of_le hv0 with h | hv
  · subst h
    have h1 : p + 1 ≠ 0 := by linarith
    have h2 : p + 2 ≠ 0 := by linarith
    have h3 : p + 3 ≠ 0 := by linarith
    have h4 : p + 4 ≠ 0 := by linarith
    have h5 : p + 5 ≠ 0 := by linarith
    simp [Psecond, Real.zero_rpow hp0.ne', Real.zero_rpow h1, Real.zero_rpow h2,
      Real.zero_rpow h3, Real.zero_rpow h4, Real.zero_rpow h5]
  · have hpow1 : v ^ (p + 1) = v ^ p * v := by
      rw [show p + 1 = p + (1 : ℝ) by ring, Real.rpow_add hv p (1 : ℝ), Real.rpow_one]
    have hpow2 : v ^ (p + 2) = v ^ p * v ^ 2 := by
      rw [show p + 2 = p + (2 : ℝ) by ring, Real.rpow_add hv p (2 : ℝ), Real.rpow_two]
    have hpow3 : v ^ (p + 3) = v ^ p * v ^ 3 := by
      rw [show p + 3 = p + (3 : ℝ) by ring, Real.rpow_add hv p (3 : ℝ), Real.rpow_ofNat]
    have hpow4 : v ^ (p + 4) = v ^ p * v ^ 4 := by
      rw [show p + 4 = p + (4 : ℝ) by ring, Real.rpow_add hv p (4 : ℝ), Real.rpow_ofNat]
    have hpow5 : v ^ (p + 5) = v ^ p * v ^ 5 := by
      rw [show p + 5 = p + (5 : ℝ) by ring, Real.rpow_add hv p (5 : ℝ), Real.rpow_ofNat]
    dsimp [Psecond]
    rw [hpow1, hpow2, hpow3, hpow4, hpow5]
    ring

private lemma integral_rpow_zero_half {q : ℝ} (hq : -1 < q) :
    ∫ v in (0 : ℝ)..(1 / 2), v ^ q = (1 / 2 : ℝ) ^ (q + 1) / (q + 1) := by
  have h := integral_rpow (a := (0 : ℝ)) (b := 1 / 2) (r := q) (Or.inl hq)
  rw [h, Real.zero_rpow (by linarith : q + 1 ≠ 0), sub_zero]

private lemma intervalIntegrable_rpow_zero_half (q : ℝ) (hq : -1 < q) :
    IntervalIntegrable (fun v : ℝ => v ^ q) volume (0 : ℝ) (1 / 2) :=
  intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2) (r := q) hq

private lemma intervalIntegrable_Pfirst {p A : ℝ} (hp0 : 0 < p) :
    IntervalIntegrable (Pfirst p A) volume 0 (1 / 2) := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (p - 1)) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2) (r := p - 1)
      (by linarith)
  have h2 : IntervalIntegrable (fun u : ℝ => A * u ^ (p + 1)) volume 0 (1 / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2) (r := p + 1)
      (by linarith)).const_mul A
  change IntervalIntegrable (fun u : ℝ => u ^ (p - 1) - A * u ^ (p + 1)) volume 0 (1 / 2)
  exact h1.sub h2

private lemma intervalIntegrable_Psecond {p A : ℝ} (hp0 : 0 < p) :
    IntervalIntegrable (Psecond p A) volume 0 (1 / 2) := by
  have ht : ∀ (c q : ℝ), -1 < q → IntervalIntegrable (fun v : ℝ => c * v ^ q) volume 0 (1 / 2) :=
    fun c q hq => (intervalIntegrable_rpow_zero_half q hq).const_mul c
  have h0 := intervalIntegrable_rpow_zero_half p (by linarith)
  have h1 := intervalIntegrable_rpow_zero_half (p + 1) (by linarith)
  exact (((((h0.add h1).add (ht (1 - A) (p + 2) (by linarith))).add
    (ht (1 - A) (p + 3) (by linarith))).sub (ht A (p + 4) (by linarith))).sub
    (ht A (p + 5) (by linarith)))

private lemma integral_Pfirst {p A : ℝ} (hp0 : 0 < p) :
    ∫ u in (0 : ℝ)..(1 / 2), Pfirst p A u = Qfirst p A (1 / 2) := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (p - 1)) volume (0 : ℝ) (1 / 2) :=
    intervalIntegrable_rpow_zero_half (p - 1) (by linarith)
  have h2 : IntervalIntegrable (fun u : ℝ => A * u ^ (p + 1)) volume (0 : ℝ) (1 / 2) :=
    (intervalIntegrable_rpow_zero_half (p + 1) (by linarith)).const_mul A
  change ∫ u in (0 : ℝ)..(1 / 2), (u ^ (p - 1) - A * u ^ (p + 1)) = Qfirst p A (1 / 2)
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    integral_rpow_zero_half (by linarith : -1 < p - 1),
    integral_rpow_zero_half (by linarith : -1 < p + 1),
    show p - 1 + 1 = p by ring, show p + 1 + 1 = p + 2 by ring]
  dsimp [Qfirst]

private lemma integral_Psecond {p A : ℝ} (hp0 : 0 < p) :
    ∫ v in (0 : ℝ)..(1 / 2), Psecond p A v = Qsecond p A (1 / 2) := by
  have ht : ∀ (c q : ℝ), -1 < q → IntervalIntegrable (fun v : ℝ => c * v ^ q) volume 0 (1 / 2) :=
    fun c q hq => (intervalIntegrable_rpow_zero_half q hq).const_mul c
  have h0 := intervalIntegrable_rpow_zero_half p (by linarith)
  have h1 := intervalIntegrable_rpow_zero_half (p + 1) (by linarith)
  have h2 := ht (1 - A) (p + 2) (by linarith)
  have h3 := ht (1 - A) (p + 3) (by linarith)
  have h4 := ht A (p + 4) (by linarith)
  have h5 := ht A (p + 5) (by linarith)
  change ∫ v in (0 : ℝ)..(1 / 2), (v ^ p + v ^ (p + 1) + (1 - A) * v ^ (p + 2) +
    (1 - A) * v ^ (p + 3) - A * v ^ (p + 4) - A * v ^ (p + 5)) = Qsecond p A (1 / 2)
  rw [intervalIntegral.integral_sub ((((h0.add h1).add h2).add h3).sub h4) h5,
    intervalIntegral.integral_sub (((h0.add h1).add h2).add h3) h4,
    intervalIntegral.integral_add ((h0.add h1).add h2) h3,
    intervalIntegral.integral_add (h0.add h1) h2,
    intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow_zero_half (by linarith : -1 < p),
    integral_rpow_zero_half (by linarith : -1 < p + 1),
    integral_rpow_zero_half (by linarith : -1 < p + 2),
    integral_rpow_zero_half (by linarith : -1 < p + 3),
    integral_rpow_zero_half (by linarith : -1 < p + 4),
    integral_rpow_zero_half (by linarith : -1 < p + 5),
    show p + 1 + 1 = p + 2 by ring, show p + 2 + 1 = p + 3 by ring,
    show p + 3 + 1 = p + 4 by ring, show p + 4 + 1 = p + 5 by ring,
    show p + 5 + 1 = p + 6 by ring]
  dsimp [Qsecond]

private lemma intervalIntegrable_comp_one_sub_half {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (1 / 2) 1) :
    IntervalIntegrable (fun v : ℝ => f (1 - v)) volume 0 (1 / 2) := by
  have h : IntervalIntegrable (fun v : ℝ => f (1 - v)) volume (1 / 2) 0 := by
    simpa [one_div, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,
      show (1 : ℝ) - 1 = 0 by norm_num] using hf.comp_sub_left (1 : ℝ)
  exact h.symm

private lemma integral_comp_one_sub_half (f : ℝ → ℝ) :
    ∫ v in (0 : ℝ)..(1 / 2), f (1 - v) = ∫ u in (1 / 2 : ℝ)..1, f u := by
  have h := intervalIntegral.integral_comp_sub_left (f := f) (d := 1) (a := (0 : ℝ)) (b := 1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) - 0 = 1 by norm_num] at h
  exact h

private lemma integral_archKernel_ge_brackets {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Qfirst p (lpMainLobeSlope p) (1 / 2) + Qsecond p (lpMainLobeSlope p) (1 / 2) ≤
      ∫ u in (0 : ℝ)..1, archKernel p u := by
  let A := lpMainLobeSlope p
  have hG := archKernel_integrable hp0
  have hG_first : IntervalIntegrable (archKernel p) volume 0 (1 / 2) := hG.mono_set (by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc le_rfl (by norm_num))
  have hG_second : IntervalIntegrable (archKernel p) volume (1 / 2) 1 := hG.mono_set (by
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  have hmono1 : ∫ u in (0 : ℝ)..(1 / 2), Pfirst p A u ≤
      ∫ u in (0 : ℝ)..(1 / 2), archKernel p u :=
    intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_Pfirst hp0) hG_first
      fun _ hu => archKernel_ge_first hp0 hp1 hu.1 hu.2
  have hmono2 : ∫ v in (0 : ℝ)..(1 / 2), Psecond p A v ≤
      ∫ v in (0 : ℝ)..(1 / 2), archKernel p (1 - v) :=
    intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_Psecond hp0)
      (intervalIntegrable_comp_one_sub_half hG_second) fun v hv => by
        rw [← Psecond_eq_factored (A := A) hp0 hv.1]
        exact archKernel_one_sub_ge_second hp0 hp1 hv.1 hv.2
  calc Qfirst p A (1 / 2) + Qsecond p A (1 / 2)
      = (∫ u in (0 : ℝ)..(1 / 2), Pfirst p A u) +
          (∫ v in (0 : ℝ)..(1 / 2), Psecond p A v) := by
            rw [integral_Pfirst hp0, integral_Psecond hp0]
    _ ≤ (∫ u in (0 : ℝ)..(1 / 2), archKernel p u) +
          (∫ v in (0 : ℝ)..(1 / 2), archKernel p (1 - v)) := add_le_add hmono1 hmono2
    _ = (∫ u in (0 : ℝ)..(1 / 2), archKernel p u) +
          (∫ u in (1 / 2 : ℝ)..1, archKernel p u) := by rw [integral_comp_one_sub_half]
    _ = ∫ u in (0 : ℝ)..1, archKernel p u :=
          intervalIntegral.integral_add_adjacent_intervals hG_first hG_second

private lemma norm_dirichletKernelC_div_ge {B k : ℕ} (hB : 2 * (k + 1) ≤ B) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (B : ℝ) * Real.sin (Real.pi * u) / (Real.pi * ((k : ℝ) + u)) ≤
      ‖dirichletKernelC B (((k : ℝ) + u) / (B : ℝ))‖ := by
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hBne : (B : ℝ) ≠ 0 := hBpos.ne'
  set X : ℝ := (k : ℝ) + u with hXdef
  have hXpos : 0 < X := by linarith [Nat.cast_nonneg (α := ℝ) k]
  set θ : ℝ := X / (B : ℝ) with hθdef
  have hθpos : 0 < θ := div_pos hXpos hBpos
  have hθle : θ ≤ 1 / 2 := by
    rw [hθdef, div_le_iff₀ hBpos]
    cast_linarith [hB, hu1, hXdef]
  have hsinθpos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_mem_Ioo ⟨mul_pos Real.pi_pos hθpos, by nlinarith [Real.pi_pos, hθle]⟩
  have harg : Real.pi * (B : ℝ) * θ = Real.pi * X := by
    rw [hθdef]; field_simp [hBne]
  have hnorm := norm_dirichletKernelC_eq_abs_sin_div (B := B) (θ := θ) hsinθpos.ne'
  rw [harg] at hnorm
  have hsinu0 : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le hu0.le, by nlinarith [Real.pi_pos, hu1]⟩
  have hsinX_abs : |Real.sin (Real.pi * X)| = Real.sin (Real.pi * u) := by
    rw [show Real.pi * X = Real.pi * u + (k : ℝ) * Real.pi by rw [hXdef]; ring,
      Real.sin_add_nat_mul_pi, abs_mul, abs_of_nonneg hsinu0, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
  have hsinθ_le : Real.sin (Real.pi * θ) ≤ Real.pi * X / (B : ℝ) :=
    (Real.sin_le (mul_pos Real.pi_pos hθpos).le).trans_eq (by rw [hθdef, mul_div_assoc'])
  rw [hnorm, abs_div, abs_of_pos hsinθpos, hsinX_abs,
    div_le_div_iff₀ (mul_pos Real.pi_pos hXpos) hsinθpos]
  calc (B : ℝ) * Real.sin (Real.pi * u) * Real.sin (Real.pi * θ)
      = Real.sin (Real.pi * u) * ((B : ℝ) * Real.sin (Real.pi * θ)) := by ring
    _ ≤ Real.sin (Real.pi * u) * (Real.pi * X) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hsinθ_le hBpos.le).trans_eq (mul_div_cancel₀ _ hBne)) hsinu0

private lemma weighted_dirichlet_scaled_ge {B k : ℕ} (hB : 2 * (k + 1) ≤ B) {p u : ℝ}
    (hp0 : 0 < p) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.sin (Real.pi * u) ^ p / (Real.pi ^ p * ((k : ℝ) + u)) ≤
      (1 / (B : ℝ)) * (‖dirichletKernelC B (((k : ℝ) + u) / (B : ℝ))‖ ^ p *
        |((k : ℝ) + u) / (B : ℝ)| ^ (p - 1)) := by
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hBne : (B : ℝ) ≠ 0 := hBpos.ne'
  set X : ℝ := (k : ℝ) + u with hXdef
  have hXpos : 0 < X := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hθpos : 0 < X / (B : ℝ) := div_pos hXpos hBpos
  have hsinu0 : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le hu0.le, by nlinarith [Real.pi_pos, hu1]⟩
  have hbase_nn : 0 ≤ (B : ℝ) * Real.sin (Real.pi * u) / (Real.pi * X) :=
    div_nonneg (mul_nonneg hBpos.le hsinu0) (by positivity)
  have hmult := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hbase_nn (norm_dirichletKernelC_div_ge hB hu0 hu1) hp0.le)
    (Real.rpow_nonneg hθpos.le (p - 1))
  have hBratio : (B : ℝ) ^ p / (B : ℝ) ^ (p - 1) = (B : ℝ) := by
    rw [← Real.rpow_sub hBpos, show p - (p - 1) = 1 by ring, Real.rpow_one]
  have hXratio : X ^ (p - 1) / X ^ p = X⁻¹ := by
    rw [← Real.rpow_sub hXpos, show (p - 1) - p = -(1 : ℝ) by ring, Real.rpow_neg hXpos.le,
      Real.rpow_one]
  have halg : (1 / (B : ℝ)) *
      (((B : ℝ) * Real.sin (Real.pi * u) / (Real.pi * X)) ^ p * (X / (B : ℝ)) ^ (p - 1)) =
      Real.sin (Real.pi * u) ^ p / (Real.pi ^ p * X) := by
    rw [Real.div_rpow (mul_nonneg hBpos.le hsinu0) (by positivity),
      Real.mul_rpow hBpos.le hsinu0, Real.mul_rpow Real.pi_pos.le hXpos.le,
      Real.div_rpow hXpos.le hBpos.le]
    have hBp : (B : ℝ) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hBpos _).ne'
    have hXp : X ^ p ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
    have hpip : Real.pi ^ p ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    calc (1 / (B : ℝ)) * ((B : ℝ) ^ p * Real.sin (Real.pi * u) ^ p / (Real.pi ^ p * X ^ p) *
            (X ^ (p - 1) / (B : ℝ) ^ (p - 1)))
        = ((B : ℝ) ^ p / (B : ℝ) ^ (p - 1) / (B : ℝ)) *
            (Real.sin (Real.pi * u) ^ p / Real.pi ^ p) * (X ^ (p - 1) / X ^ p) := by
          field_simp [hBp, hXp, hpip, hBne, hXpos.ne']
      _ = ((B : ℝ) / (B : ℝ)) * (Real.sin (Real.pi * u) ^ p / Real.pi ^ p) * X⁻¹ := by
          rw [hBratio, hXratio]
      _ = Real.sin (Real.pi * u) ^ p / (Real.pi ^ p * X) := by
          field_simp [hBne, hpip, hXpos.ne']
  rw [abs_of_pos hθpos, ← halg]
  exact mul_le_mul_of_nonneg_left hmult (by positivity)

private lemma main_lobe_integral_ge {B : ℕ} (hB : 2 ≤ B) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    lpMainLobeSharp p ≤
      2 * ∫ θ in (0 : ℝ)..(1 / (B : ℝ)),
        ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1) := by
  let F : ℝ → ℝ := fun θ => ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)
  let A := lpMainLobeSlope p
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hBne : (B : ℝ) ≠ 0 := hBpos.ne'
  have hscale : ∫ θ in (0 : ℝ)..(1 / (B : ℝ)), F θ =
      (1 / (B : ℝ)) * ∫ u in (0 : ℝ)..1, F (u / (B : ℝ)) := by
    have h := intervalIntegral.integral_comp_div
      (f := F) (c := (B : ℝ)) (a := (0 : ℝ)) (b := 1) hBne
    have h' : ∫ u in (0 : ℝ)..1, F (u / (B : ℝ)) =
        (B : ℝ) * ∫ θ in (0 : ℝ)..(1 / (B : ℝ)), F θ := by simpa [smul_eq_mul] using h
    rw [h']; field_simp [hBne]
  have hFbase : IntervalIntegrable F volume 0 (1 / (B : ℝ)) :=
    intervalIntegrable_weighted_dirichlet (B := B) hp0 0 (1 / (B : ℝ))
  have hFcomp_int : IntervalIntegrable (fun u : ℝ => (1 / (B : ℝ)) * F (u / (B : ℝ)))
      volume 0 1 := by
    have h := (hFbase.comp_mul_left (c := 1 / (B : ℝ))).const_mul (1 / (B : ℝ))
    have hcne : (1 / (B : ℝ)) ≠ 0 := by positivity
    simpa [hcne, inv_mul_cancel₀ hBne, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hmono : ∫ u in (0 : ℝ)..1, archKernel p u ≤
      ∫ u in (0 : ℝ)..1, (1 / (B : ℝ)) * F (u / (B : ℝ)) := by
    refine intervalIntegral.integral_mono_on (by norm_num) (archKernel_integrable hp0) hFcomp_int
      fun u hu => ?_
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · simp [archKernel, F, Real.zero_rpow hp0.ne', Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · simpa [archKernel, F] using
        weighted_dirichlet_scaled_ge (B := B) (k := 0) (by omega) hp0 hpos hu.2
  have hIntValue : ∫ u in (0 : ℝ)..1, (1 / (B : ℝ)) * F (u / (B : ℝ)) =
      ∫ θ in (0 : ℝ)..(1 / (B : ℝ)), F θ := by
    rw [intervalIntegral.integral_const_mul, ← hscale]
  calc lpMainLobeSharp p
      = 2 * (Qfirst p A (1 / 2) + Qsecond p A (1 / 2)) := by
          dsimp [lpMainLobeSharp, A, Qfirst, Qsecond]
    _ ≤ 2 * ∫ u in (0 : ℝ)..1, archKernel p u := by
          linarith [integral_archKernel_ge_brackets hp0 hp1]
    _ ≤ 2 * ∫ θ in (0 : ℝ)..(1 / (B : ℝ)), F θ := by linarith [hmono, hIntValue]

/-! ## Side lobes and sharp Dirichlet bound -/

/-- AM-HM midpoint harmonic lower bound `1 / (k + v) + 1 / (k + 1 - v) ≥ 2 / (k + 1 / 2)`. -/
private lemma inv_add_inv_ge {k v : ℝ} (h1 : 0 < k + v) (h2 : 0 < k + 1 - v) :
    2 / (k + 1 / 2) ≤ 1 / (k + v) + 1 / (k + 1 - v) := by
  have h3 : 0 < k + 1 / 2 := by linarith
  rw [div_add_div _ _ h1.ne' h2.ne', div_le_div_iff₀ h3 (mul_pos h1 h2)]
  nlinarith [sq_nonneg (v - 1 / 2)]

private lemma integral_sin_div_add_ge {p : ℝ} (hp0 : 0 < p) {k : ℝ} (hk : 0 < k) :
    lpWallisArch p / (k + 1 / 2) ≤
      ∫ u in (0 : ℝ)..1, (Real.sin (Real.pi * u)) ^ p / (k + u) := by
  let H : ℝ → ℝ := fun u => (Real.sin (Real.pi * u)) ^ p / (k + u)
  have hH01 : IntervalIntegrable H volume 0 1 := by
    have hcont : ContinuousOn H (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (continuous_sin_pi_rpow hp0).continuousOn.div
        (continuous_const.add continuous_id).continuousOn fun _ hu =>
          ne_of_gt (by linarith [hk, hu.1])
    exact hcont.intervalIntegrable
  have hH_first : IntervalIntegrable H volume 0 (1 / 2) := hH01.mono_set (by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc le_rfl (by norm_num))
  have hH_second : IntervalIntegrable H volume (1 / 2) 1 := hH01.mono_set (by
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  have hH_comp := intervalIntegrable_comp_one_sub_half hH_second
  have hsin_int : IntervalIntegrable
      (fun v : ℝ => (2 / (k + 1 / 2)) * Real.sin (Real.pi * v) ^ p) volume 0 (1 / 2) :=
    ((continuous_sin_pi_rpow hp0).const_mul _).intervalIntegrable 0 (1 / 2)
  have hpt : ∀ v ∈ Set.Icc (0 : ℝ) (1 / 2),
      (2 / (k + 1 / 2)) * (Real.sin (Real.pi * v)) ^ p ≤ H v + H (1 - v) := fun v hv => by
    have hinv := inv_add_inv_ge (k := k) (v := v)
      (by linarith [hk, hv.1]) (by linarith [hk, hv.2])
    have hsin0 : 0 ≤ Real.sin (Real.pi * v) :=
      Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le hv.1, by nlinarith [Real.pi_pos, hv.2]⟩
    have hsin_eq : Real.sin (Real.pi * (1 - v)) = Real.sin (Real.pi * v) := by
      rw [show Real.pi * (1 - v) = Real.pi - Real.pi * v by ring, Real.sin_pi_sub]
    have hH2 : H (1 - v) = (Real.sin (Real.pi * v)) ^ p / (k + 1 - v) := by
      dsimp [H]; rw [hsin_eq]; ring_nf
    rw [show H v = (Real.sin (Real.pi * v)) ^ p / (k + v) from rfl, hH2]
    have hmul := mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hsin0 p)
    convert hmul using 1 <;> ring
  have hhalf_wallis : 2 * ∫ v in (0 : ℝ)..(1 / 2), Real.sin (Real.pi * v) ^ p =
      lpWallisArch p := by
    have h := integral_sin_pi_mul_rpow p
    have hscale : ∫ v in (0 : ℝ)..(1 / 2), Real.sin (Real.pi * v) ^ p =
        Real.pi⁻¹ * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ p := by
      have hh := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1 / 2)
        (c := Real.pi) (f := fun t : ℝ => Real.sin t ^ p) Real.pi_ne_zero
      simpa [smul_eq_mul, mul_zero, one_div,
        show Real.pi * (2⁻¹ : ℝ) = Real.pi / 2 by ring] using hh
    rw [integral_sin_pi_rpow_eq_wallis hp0, integral_sin_pow_pi_eq_two_mul hp0] at h
    rw [hscale]; linarith
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hsin_int (hH_first.add hH_comp) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hH_first hH_comp,
    integral_comp_one_sub_half,
    intervalIntegral.integral_add_adjacent_intervals hH_first hH_second] at hmono
  calc lpWallisArch p / (k + 1 / 2)
      = (2 / (k + 1 / 2)) * ∫ v in (0 : ℝ)..(1 / 2), Real.sin (Real.pi * v) ^ p := by
        rw [← hhalf_wallis]; ring
    _ ≤ ∫ u in (0 : ℝ)..1, H u := hmono

private lemma side_lobe_interval_ge {B k : ℕ} (hB : 2 ≤ B) (hk1 : 1 ≤ k)
    (hk2 : k ≤ B / 2 - 1) {p : ℝ} (hp0 : 0 < p) :
    (lpWallisArch p / Real.pi ^ p) * (1 / ((k : ℝ) + 1 / 2)) ≤
      ∫ θ in ((k : ℝ) / (B : ℝ))..(((k : ℝ) + 1) / (B : ℝ)),
        ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1) := by
  let F : ℝ → ℝ := fun θ => ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hkposR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hscale : ∫ θ in ((k : ℝ) / (B : ℝ))..(((k : ℝ) + 1) / (B : ℝ)), F θ =
      (1 / (B : ℝ)) * ∫ u in (0 : ℝ)..1, F ((k : ℝ) / (B : ℝ) + u / (B : ℝ)) := by
    have h := intervalIntegral.inv_mul_integral_comp_add_div (f := F) (c := (B : ℝ))
      (d := (k : ℝ) / (B : ℝ)) (a := (0 : ℝ)) (b := 1)
    rw [show (k : ℝ) / (B : ℝ) + 0 / (B : ℝ) = (k : ℝ) / (B : ℝ) by ring,
      show (k : ℝ) / (B : ℝ) + 1 / (B : ℝ) = ((k : ℝ) + 1) / (B : ℝ) by rw [← add_div]] at h
    rw [← h, one_div]
  have hF_cont_pos : ContinuousOn F (Set.Ioi (0 : ℝ)) :=
    (continuous_iff_continuousAt.mpr fun _ =>
      ((continuous_dirichletKernelC B).norm.continuousAt).rpow continuousAt_const
        (Or.inr hp0)).continuousOn.mul
      (continuous_abs.continuousOn.rpow continuousOn_const
        fun _ hθ => Or.inl (abs_ne_zero.mpr (ne_of_gt hθ)))
  have hcomp_int : IntervalIntegrable
      (fun u : ℝ => (1 / (B : ℝ)) * F ((k : ℝ) / (B : ℝ) + u / (B : ℝ))) volume 0 1 := by
    have hcont : ContinuousOn
        (fun u : ℝ => F ((k : ℝ) / (B : ℝ) + u / (B : ℝ))) (Set.Icc 0 1) :=
      hF_cont_pos.comp (continuous_const.add (continuous_id.div_const (B : ℝ))).continuousOn
        fun _ hu => add_pos_of_pos_of_nonneg (div_pos hkposR hBpos) (div_nonneg hu.1 hBpos.le)
    exact (hcont.intervalIntegrable_of_Icc (by norm_num)).const_mul _
  have hsinp_int : IntervalIntegrable
      (fun u : ℝ => (Real.sin (Real.pi * u)) ^ p / (Real.pi ^ p * ((k : ℝ) + u))) volume 0 1 := by
    have hcont : ContinuousOn
        (fun u : ℝ => (Real.sin (Real.pi * u)) ^ p / (Real.pi ^ p * ((k : ℝ) + u)))
        (Set.Icc 0 1) :=
      (continuous_sin_pi_rpow hp0).continuousOn.div
        (continuous_const.mul (continuous_const.add continuous_id)).continuousOn fun _ hu =>
          mul_ne_zero (Real.rpow_pos_of_pos Real.pi_pos p).ne' (by dsimp; linarith [hkposR, hu.1])
    exact hcont.intervalIntegrable_of_Icc (by norm_num)
  have hmono : ∫ u in (0 : ℝ)..1, (Real.sin (Real.pi * u)) ^ p / (Real.pi ^ p * ((k : ℝ) + u)) ≤
      ∫ u in (0 : ℝ)..1, (1 / (B : ℝ)) * F ((k : ℝ) / (B : ℝ) + u / (B : ℝ)) := by
    refine intervalIntegral.integral_mono_on (by norm_num) hsinp_int hcomp_int fun u hu => ?_
    rcases eq_or_lt_of_le hu.1 with rfl | hpos
    · rw [show (Real.sin (Real.pi * 0)) ^ p / (Real.pi ^ p * ((k : ℝ) + 0)) = 0 by
        simp [Real.zero_rpow hp0.ne']]
      exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
        (Real.rpow_nonneg (abs_nonneg _) _))
    · simpa [F, add_div] using
        weighted_dirichlet_scaled_ge (B := B) (k := k) (by omega) hp0 hpos hu.2
  have hpi_ne : Real.pi ^ p ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos p).ne'
  calc (lpWallisArch p / Real.pi ^ p) * (1 / ((k : ℝ) + 1 / 2))
      = (Real.pi ^ p)⁻¹ * (lpWallisArch p / ((k : ℝ) + 1 / 2)) := by field_simp [hpi_ne]
    _ ≤ (Real.pi ^ p)⁻¹ * ∫ u in (0 : ℝ)..1, (Real.sin (Real.pi * u)) ^ p / ((k : ℝ) + u) :=
        mul_le_mul_of_nonneg_left (integral_sin_div_add_ge hp0 hkposR) (by positivity)
    _ = ∫ u in (0 : ℝ)..1, (Real.sin (Real.pi * u)) ^ p / (Real.pi ^ p * ((k : ℝ) + u)) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ => by field_simp [hpi_ne]
    _ ≤ ∫ u in (0 : ℝ)..1, (1 / (B : ℝ)) * F ((k : ℝ) / (B : ℝ) + u / (B : ℝ)) := hmono
    _ = ∫ θ in ((k : ℝ) / (B : ℝ))..(((k : ℝ) + 1) / (B : ℝ)), F θ := by
        rw [intervalIntegral.integral_const_mul, ← hscale]

/-- **Sharp Dirichlet weighted-`L^p` lower bound**: for every `B ≥ 2` and `0 < p < 1`,
`lpDirichletLowerSharp B p ≤ ∫ θ in [-1/2, 1/2], ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)`. -/
theorem dirichlet_weighted_lp_sharp_ge {B : ℕ} (hB : 2 ≤ B) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    lpDirichletLowerSharp B p ≤
      ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1) := by
  let F : ℝ → ℝ := fun θ => ‖dirichletKernelC B θ‖ ^ p * |θ| ^ (p - 1)
  change lpDirichletLowerSharp B p ≤ ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), F θ
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hF_nonneg : ∀ θ : ℝ, 0 ≤ F θ := fun θ =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) (p - 1))
  have hFint : ∀ a b : ℝ, IntervalIntegrable F volume a b :=
    intervalIntegrable_weighted_dirichlet (B := B) hp0
  have hsym : ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), F θ = 2 * ∫ θ in (0 : ℝ)..(1 / 2), F θ := by
    have hIcc : IntegrableOn F (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (hFint (-(1 / 2)) (1 / 2))).congr_set_ae MeasureTheory.Ioc_ae_eq_Icc.symm
    rw [integral_Icc_symm_of_even (by norm_num) hIcc
        (fun θ => by dsimp [F]; rw [norm_dirichletKernelC_neg, abs_neg]),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hMle : ((B / 2 : ℕ) : ℝ) / (B : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hBpos]
    have h2 : (2 : ℝ) * ((B / 2 : ℕ) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (by omega : 2 * (B / 2) ≤ B)
    linarith
  have hside_ge : (lpWallisArch p / Real.pi ^ p) *
        ∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 / ((k : ℝ) + 1 / 2)) ≤
      ∫ θ in (1 / (B : ℝ))..(1 / 2), F θ := by
    calc (lpWallisArch p / Real.pi ^ p) *
            ∑ k ∈ Finset.Icc 1 (B / 2 - 1), (1 / ((k : ℝ) + 1 / 2))
        = ∑ k ∈ Finset.Icc 1 (B / 2 - 1),
            (lpWallisArch p / Real.pi ^ p) * (1 / ((k : ℝ) + 1 / 2)) :=
            Finset.mul_sum ..
      _ ≤ ∑ k ∈ Finset.Icc 1 (B / 2 - 1),
            ∫ θ in ((k : ℝ) / (B : ℝ))..(((k : ℝ) + 1) / (B : ℝ)), F θ :=
          Finset.sum_le_sum fun k hk =>
            side_lobe_interval_ge hB (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 hp0
      _ = ∫ θ in (1 / (B : ℝ))..(((B / 2 : ℕ) : ℝ) / (B : ℝ)), F θ := by
          rw [show Finset.Icc 1 (B / 2 - 1) = Finset.Ico 1 (B / 2) by
            ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
          simpa [Nat.cast_add, Nat.cast_one] using
            intervalIntegral.sum_integral_adjacent_intervals_Ico (f := F) (μ := volume)
              (a := fun k : ℕ => (k : ℝ) / (B : ℝ)) (by omega : 1 ≤ B / 2) (fun k _ => hFint _ _)
      _ ≤ ∫ θ in (1 / (B : ℝ))..(1 / 2), F θ := by
          have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hFint (1 / (B : ℝ)) (((B / 2 : ℕ) : ℝ) / (B : ℝ)))
            (hFint (((B / 2 : ℕ) : ℝ) / (B : ℝ)) (1 / 2))
          have hnn := intervalIntegral.integral_nonneg (μ := volume) hMle (fun θ _ => hF_nonneg θ)
          linarith
  have hmain : lpMainLobeSharp p ≤ 2 * ∫ θ in (0 : ℝ)..(1 / (B : ℝ)), F θ :=
    main_lobe_integral_ge (B := B) hB hp0 hp1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hFint 0 (1 / (B : ℝ))) (hFint (1 / (B : ℝ)) (1 / 2))
  dsimp [lpDirichletLowerSharp]
  rw [hsym, ← hsplit, show 2 * lpWallisArch p / Real.pi ^ p = 2 * (lpWallisArch p / Real.pi ^ p) by
    ring]
  linarith [mul_le_mul_of_nonneg_left hside_ge (by norm_num : (0 : ℝ) ≤ 2)]


end Cslib.Analysis.Fourier.WeightedLpGaussian
