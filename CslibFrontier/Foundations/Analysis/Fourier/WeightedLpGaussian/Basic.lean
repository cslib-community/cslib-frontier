/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Primitives for Weighted-`L^p` Gaussian and Dirichlet Bounds

This module collects the shared definitions and elementary analytic/measure-theoretic helpers
used across the `WeightedLpGaussian` modules:

* The 1D periodized Gaussian `periodicGaussian1D y ξ θ`, its exact weighted-`L^p` constant
  `lpGaussianConst p = Γ(p / 2) / (p π)^{p / 2}`, and the 1D Dirichlet kernel
  `dirichletKernelC B θ`.
* Symmetric integrability and exact evaluation of `|θ|^{p - 1}` on `[-1 / 2, 1 / 2]`, the
  symmetric decreasing rearrangement (bathtub) inequality for `|t| ^ (p - 1)`, the half-line
  weighted Gaussian moment, shifted integer Gaussian summability, and the Poisson cosine-series
  expansion of `periodicGaussian1D`.

## Main definitions

* `Cslib.Analysis.Fourier.WeightedLpGaussian.periodicGaussian1D`: 1D periodized Gaussian
  `∑' m : ℤ, (√y)⁻¹ * exp (-π * (θ - ξ + m) ^ 2 / y)`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.lpGaussianConst`: sharp weighted-`L^p` constant
  `Γ(p / 2) / (p π) ^ (p / 2)`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.dirichletKernelC`: 1D Dirichlet kernel
  `∑ z ∈ Finset.range B, exp (-2πi z θ)`.

## Main results

* `Cslib.Analysis.Fourier.WeightedLpGaussian.integrableOn_abs_rpow_Icc`: integrability of
  `|θ| ^ (p - 1)` on `[-1 / 2, 1 / 2]` for `0 < p`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.integral_rpow_abs_sub_one_Icc`:
  `∫ θ in [-1 / 2, 1 / 2], |θ| ^ (p - 1) = 2 ^ (1 - p) / p`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.integral_Icc_symm_of_even`: even-function reduction
  `∫ x in [-a, a], g x = 2 * ∫ x in [0, a], g x`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.lintegral_mul_abs_rpow_eq_layercake`: `withDensity`
  layer-cake identity for `|t| ^ (p - 1)`-weighted `ENNReal` integrals.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.integrableOn_periodicGaussian1D_weighted`:
  integrability of `(periodicGaussian1D y ξ θ) ^ p * |θ| ^ (p - 1)` on `[-1 / 2, 1 / 2]`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.setLIntegral_rpow_abs_le_of_volume_le`: bathtub
  rearrangement inequality maximizing `∫⁻ t in E, |t| ^ (p - 1)` on symmetric intervals `[-R, R]`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.lintegral_exp_neg_mul_sq_rpow_Ioi`: exact half-line
  weighted Gaussian moment in terms of `Real.Gamma (p / 2)`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.periodicGaussian1D_zero_poisson_cos`: Poisson
  cosine-series identity for `periodicGaussian1D y 0 θ`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.periodicGaussian1D_periodic`: unit integer
  periodicity of `periodicGaussian1D y ξ`.
* `Cslib.Analysis.Fourier.WeightedLpGaussian.continuous_periodicGaussian1D_zero`: continuity of
  `θ ↦ periodicGaussian1D y 0 θ` for `0 < y`.

## References

This module provides shared Mathlib-backed primitives for the weighted-`L^p` Gaussian and
Dirichlet cancellation dichotomy.
-/

public section

namespace Cslib.Analysis.Fourier.WeightedLpGaussian

open Real MeasureTheory Set Filter BigOperators Complex
open scoped Real Nat Topology

/-! ### Core definitions -/

/-- One-dimensional periodized Gaussian of variance parameter `y > 0` and phase shift `ξ`:
`∑' m : ℤ, (√y)⁻¹ * exp (-π * (θ - ξ + m) ^ 2 / y)`. -/
@[expose] noncomputable def periodicGaussian1D (y ξ θ : ℝ) : ℝ :=
  ∑' m : ℤ, (Real.sqrt y)⁻¹ * Real.exp (-Real.pi * (θ - ξ + (m : ℝ)) ^ 2 / y)

/-- Sharp weighted-`L^p` Gaussian constant `Γ(p / 2) / (p π) ^ (p / 2)`. -/
@[expose] noncomputable def lpGaussianConst (p : ℝ) : ℝ :=
  Real.Gamma (p / 2) / (p * Real.pi) ^ (p / 2)

/-- One-dimensional Dirichlet kernel `∑ z < B, exp (-2πi z θ)`. -/
@[expose] noncomputable def dirichletKernelC (B : ℕ) (θ : ℝ) : ℂ :=
  ∑ z ∈ Finset.range B, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) * (θ : ℂ))

/-! ### Singular power integrals and bathtub rearrangement -/

/-- Positivity `0 < lpGaussianConst p` for `0 < p`. -/
theorem lpGaussianConst_pos {p : ℝ} (hp : 0 < p) : 0 < lpGaussianConst p :=
  div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.rpow_pos_of_pos (mul_pos hp Real.pi_pos) _)

private lemma intervalIntegrable_abs_rpow_of_nonneg {s a : ℝ} (hs : -1 < s) (ha : 0 ≤ a) :
    IntervalIntegrable (fun x : ℝ => |x| ^ s) volume 0 a := by
  refine (intervalIntegral.intervalIntegrable_rpow' hs).congr_uIoo fun x hx => ?_
  have hxpos : 0 < x := by simpa [min_eq_left ha] using hx.1
  change x ^ s = |x| ^ s
  rw [abs_of_pos hxpos]

private lemma intervalIntegrable_abs_rpow_neg {s a : ℝ} (hs : -1 < s) (ha : 0 ≤ a) :
    IntervalIntegrable (fun x : ℝ => |x| ^ s) volume (-a) 0 := by
  have href := (IntervalIntegrable.iff_comp_neg (f := fun x : ℝ => |x| ^ s)
    (a := 0) (b := a)).mp (intervalIntegrable_abs_rpow_of_nonneg hs ha)
  exact IntervalIntegrable.symm_iff.mp (by simpa using href)

private lemma intervalIntegrable_abs_rpow_symm {s a : ℝ} (hs : -1 < s) (ha : 0 ≤ a) :
    IntervalIntegrable (fun x : ℝ => |x| ^ s) volume (-a) a :=
  (intervalIntegrable_abs_rpow_neg hs ha).trans (intervalIntegrable_abs_rpow_of_nonneg hs ha)

/-- `|θ| ^ (p - 1)` is integrable on `[-1 / 2, 1 / 2]` for `0 < p`. -/
theorem integrableOn_abs_rpow_Icc {p : ℝ} (hp0 : 0 < p) :
    IntegrableOn (fun θ : ℝ => |θ| ^ (p - 1)) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)).mp
    (intervalIntegrable_abs_rpow_symm (s := p - 1) (a := 1 / 2) (by linarith)
      (by norm_num))).congr_set_ae MeasureTheory.Ioc_ae_eq_Icc.symm

/-- For an even integrable function `g` on `[-a, a]` (`0 ≤ a`),
`∫ x in [-a, a], g x = 2 * ∫ x in [0, a], g x`. -/
theorem integral_Icc_symm_of_even {g : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hint : IntegrableOn g (Set.Icc (-a) a) volume) (heven : ∀ x, g (-x) = g x) :
    ∫ x in Set.Icc (-a) a, g x = 2 * ∫ x in Set.Icc (0 : ℝ) a, g x := by
  have hint_iv : IntervalIntegrable g volume (-a) a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hint.mono_set Set.Ioc_subset_Icc_self)
  have hNeg : IntervalIntegrable g volume (-a) 0 := hint_iv.mono_set <| by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc le_rfl ha
  have hPos : IntervalIntegrable g volume 0 a := hint_iv.mono_set <| by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (neg_nonpos.mpr ha) le_rfl
  have hsymm : ∫ x in (-a)..0, g x = ∫ x in (0 : ℝ)..a, g x := by
    simpa [heven] using (intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := a)).symm
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le ha,
    ← intervalIntegral.integral_add_adjacent_intervals hNeg hPos, hsymm]
  ring

/-- `withDensity` layer-cake representation for `|t| ^ (p - 1)`-weighted `ENNReal` integrals. -/
theorem lintegral_mul_abs_rpow_eq_layercake {μ : Measure ℝ} {p : ℝ} {g : ℝ → ℝ}
    (hg : Measurable g) (hgnn : ∀ t, 0 ≤ g t) :
    ∫⁻ t, ENNReal.ofReal (g t * |t| ^ (p - 1)) ∂μ =
      ∫⁻ u in Set.Ioi (0 : ℝ),
        (μ.withDensity fun t => ENNReal.ofReal (|t| ^ (p - 1))) {t : ℝ | u ≤ g t} := by
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal (|t| ^ (p - 1))
  have hw_meas : Measurable w := by measurability
  calc ∫⁻ t, ENNReal.ofReal (g t * |t| ^ (p - 1)) ∂μ
      = ∫⁻ t, w t * ENNReal.ofReal (g t) ∂μ :=
          lintegral_congr fun t => by rw [ENNReal.ofReal_mul (hgnn t), mul_comm]
    _ = ∫⁻ t, ENNReal.ofReal (g t) ∂(μ.withDensity w) :=
          (lintegral_withDensity_eq_lintegral_mul μ hw_meas
            (ENNReal.measurable_ofReal.comp hg)).symm
    _ = ∫⁻ u in Set.Ioi (0 : ℝ), (μ.withDensity w) {t : ℝ | u ≤ g t} :=
          MeasureTheory.lintegral_eq_lintegral_meas_le (μ.withDensity w)
            (Filter.Eventually.of_forall hgnn) hg.aemeasurable

private lemma integral_abs_rpow_Icc_symm (p a : ℝ) (hp : 0 < p) (ha : 0 ≤ a) :
    ∫ θ in Set.Icc (-a) a, |θ| ^ (p - 1) = 2 * a ^ p / p := by
  have hs : -1 < p - 1 := by linarith
  have hint : IntegrableOn (fun θ : ℝ => |θ| ^ (p - 1)) (Set.Icc (-a) a) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      (intervalIntegrable_abs_rpow_symm hs ha)).congr_set_ae MeasureTheory.Ioc_ae_eq_Icc.symm
  have h0a_eq : ∫ x in 0..a, |x| ^ (p - 1) = ∫ x in 0..a, x ^ (p - 1) :=
    intervalIntegral.integral_congr_Ioo_of_le ha fun x hx => by rw [abs_of_pos hx.1]
  have hrpow : ∫ x in 0..a, x ^ (p - 1) = a ^ p / p := by
    have h := integral_rpow (a := (0 : ℝ)) (b := a) (r := p - 1) (Or.inl hs)
    rw [show p - 1 + 1 = p by ring, Real.zero_rpow hp.ne'] at h
    simpa [sub_eq_add_neg, div_eq_mul_inv] using h
  rw [integral_Icc_symm_of_even ha hint (fun x => by simp),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
    h0a_eq, hrpow]
  ring

/-- Exact unit-period singular power integral
`∫ θ in [-1/2, 1/2], |θ| ^ (p - 1) = 2 ^ (1 - p) / p`. -/
theorem integral_rpow_abs_sub_one_Icc (p : ℝ) (hp : 0 < p) :
    ∫ θ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), |θ| ^ (p - 1) = (2 : ℝ) ^ (1 - p) / p := by
  rw [integral_abs_rpow_Icc_symm p (1 / 2) hp (by norm_num)]
  congr 1
  have hhalf : (1 / 2 : ℝ) ^ p = (2 : ℝ) ^ (-p) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  rw [hhalf, show (1 : ℝ) - p = 1 + (-p) by ring, Real.rpow_add (by norm_num), Real.rpow_one]

/-- Bathtub rearrangement inequality for `|t| ^ (p - 1)` (`p < 1`): among measurable sets `E` of
Lebesgue measure at most `volume (Icc (-R) R)`, the symmetric interval `[-R, R]` maximizes
`∫⁻ t in E, ENNReal.ofReal (|t| ^ (p - 1))`. -/
theorem setLIntegral_rpow_abs_le_of_volume_le {p R : ℝ} (hp1 : p < 1) (hR : 0 ≤ R)
    {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hvol : volume E ≤ volume (Set.Icc (-R) R)) :
    ∫⁻ t in E, ENNReal.ofReal (|t| ^ (p - 1)) ≤
      ∫⁻ t in Set.Icc (-R) R, ENNReal.ofReal (|t| ^ (p - 1)) := by
  let w : ℝ → ENNReal := fun t => ENNReal.ofReal (|t| ^ (p - 1))
  let A : Set ℝ := Set.Icc (-R) R
  have hA_meas : MeasurableSet A := measurableSet_Icc
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · have hA0 : volume A = 0 := by simp [A]
    have hE0 : volume E = 0 := le_antisymm (hA0 ▸ hvol) zero_le
    rw [setLIntegral_measure_zero E w hE0, setLIntegral_measure_zero A w hA0]
  · have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]
      simp
    have hEA : ∫⁻ t in E \ A, w t ≤ ENNReal.ofReal (R ^ (p - 1)) * volume (E \ A) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono_ae (by measurability) ?_
      filter_upwards [hne0] with t _ ht
      have hgt : R < |t| := by
        by_contra hle
        exact ht.2 (abs_le.mp (not_lt.mp hle))
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hRpos hgt.le (by linarith))
    have hAE : ENNReal.ofReal (R ^ (p - 1)) * volume (A \ E) ≤ ∫⁻ t in A \ E, w t := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono_ae (by measurability) ?_
      filter_upwards [hne0] with t ht0 ht
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr ht0) (abs_le.mpr ht.1) (by linarith))
    have hfinI : volume (E ∩ A) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [A, Real.volume_Icc]) (measure_mono Set.inter_subset_right)
    have hvol_le : volume (E \ A) ≤ volume (A \ E) := by
      rw [← Set.sdiff_self_inter, measure_sdiff Set.inter_subset_left
        (hE_meas.inter hA_meas).nullMeasurableSet hfinI,
        ← Set.sdiff_self_inter, Set.inter_comm A E,
        measure_sdiff Set.inter_subset_right
          (hE_meas.inter hA_meas).nullMeasurableSet hfinI]
      exact tsub_le_tsub_right hvol _
    have hsplitE : ∫⁻ t in E, w t = (∫⁻ t in E \ A, w t) + ∫⁻ t in E ∩ A, w t := by
      conv_lhs => rw [← Set.sdiff_union_inter E A]
      exact lintegral_union (hE_meas.inter hA_meas) Set.disjoint_sdiff_inter
    have hsplitA : ∫⁻ t in A, w t = (∫⁻ t in A \ E, w t) + ∫⁻ t in E ∩ A, w t := by
      conv_lhs => rw [← Set.sdiff_union_inter A E, Set.inter_comm A E]
      exact lintegral_union (hE_meas.inter hA_meas)
        (by rw [Set.inter_comm E A]; exact Set.disjoint_sdiff_inter)
    rw [hsplitE, hsplitA]
    calc (∫⁻ t in E \ A, w t) + ∫⁻ t in E ∩ A, w t
        ≤ ENNReal.ofReal (R ^ (p - 1)) * volume (E \ A) + ∫⁻ t in E ∩ A, w t :=
          add_le_add_left hEA _
      _ ≤ ENNReal.ofReal (R ^ (p - 1)) * volume (A \ E) + ∫⁻ t in E ∩ A, w t :=
          add_le_add_left (mul_le_mul_of_nonneg_left hvol_le zero_le) _
      _ ≤ (∫⁻ t in A \ E, w t) + ∫⁻ t in E ∩ A, w t := add_le_add_left hAE _

/-! ### Half-line weighted Gaussian moment and shifted integer Gaussian summability -/

/-- Exact half-line weighted Gaussian moment
`∫⁻ t in (0, ∞), exp (-α t^2) * t^(p - 1) = α ^ (-(p / 2)) * (1 / 2) * Γ(p / 2)`
for `α > 0` and `p > 0`. -/
theorem lintegral_exp_neg_mul_sq_rpow_Ioi {α p : ℝ} (hα : 0 < α) (hp0 : 0 < p) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-α * t ^ 2) * t ^ (p - 1)) =
      ENNReal.ofReal (α ^ (-(p / 2)) * (1 / 2) * Real.Gamma (p / 2)) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-α * t ^ 2) * t ^ (p - 1)) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hα (by linarith : -1 < p - 1)).congr_fun
      (fun t _ => by dsimp only; rw [mul_comm]) measurableSet_Ioi
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ => Real.exp (-α * t ^ 2) * t ^ (p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := p - 1) (b := α)
    (by norm_num) (by linarith) hα
  rw [show -(p - 1 + 1) / (2 : ℝ) = -(p / 2) by ring, show (p - 1 + 1) / 2 = p / 2 by ring] at h
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
    rw [Real.rpow_two, mul_comm]

/-- Summability of `n ↦ exp (-a * (n - c) ^ 2)` over `ℤ` for `a > 0` and any center `c ∈ ℝ`. -/
theorem summable_shifted_gaussian {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Summable (fun n : ℤ => Real.exp (-a * ((n : ℝ) - c) ^ 2)) := by
  have hdom : ∀ x : ℝ, Real.exp (-a * (x - c) ^ 2) ≤
      Real.exp (a * c ^ 2) * Real.exp (-(a / 2) * x ^ 2) := fun x => by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - 2 * c)])
  have hnat_le : ∀ n : ℕ, (n : ℝ) ≤ (n : ℝ) ^ 2 := fun n => by
    exact_mod_cast Nat.le_self_pow two_ne_zero n
  have hbase : Summable (fun n : ℤ => Real.exp (-(a / 2) * (n : ℝ) ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat := Real.summable_exp_nat_mul_of_ge (c := -(a / 2)) (by linarith)
      (f := fun n : ℕ => (n : ℝ) ^ 2) hnat_le
    exact ⟨by simpa using hnat, by simpa [Int.cast_neg, neg_sq] using hnat⟩
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => hdom (n : ℝ))
    (hbase.mul_left _)

/-- Poisson cosine-series expansion of `periodicGaussian1D y 0 θ` for `0 < y`. -/
theorem periodicGaussian1D_zero_poisson_cos {y : ℝ} (hy : 0 < y) (θ : ℝ) :
    periodicGaussian1D y 0 θ =
      ∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (n : ℝ) * θ) := by
  dsimp [periodicGaussian1D]
  simp only [sub_zero]
  let b : ℂ := -((θ : ℂ) * Complex.I)
  have hIb : Complex.I * b = (θ : ℂ) := by
    dsimp [b]; linear_combination -((θ : ℂ)) * Complex.I_mul_I
  have hterm : ∀ n : ℤ,
      Complex.exp (-(Real.pi : ℂ) / (y : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2)
        = (Real.exp (-Real.pi * (θ + (n : ℝ)) ^ 2 / y) : ℂ) := fun n => by
    rw [hIb, Complex.ofReal_exp]
    congr 1; push_cast; field_simp [hy.ne']; ring
  have hsqrt : (1 : ℂ) / (y : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt y : ℂ)⁻¹) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hy.le,
      ← Real.sqrt_eq_rpow, one_div]
  have hcast : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * b * (n : ℂ))) =
      ((∑' m : ℤ, (Real.sqrt y)⁻¹ *
          Real.exp (-Real.pi * (θ + (m : ℝ)) ^ 2 / y) : ℝ) : ℂ) := by
    rw [Complex.tsum_exp_neg_quadratic (a := (y : ℂ)) (by simpa using hy) b,
      tsum_congr hterm, hsqrt, ← Complex.ofReal_tsum]
    push_cast [tsum_mul_left]
    rfl
  let f : ℤ → ℂ := fun n => Complex.exp (-(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * b * (n : ℂ))
  have hre_arg : ∀ n : ℤ,
      (-(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (n : ℂ)).re =
        -Real.pi * y * (n : ℝ) ^ 2 := fun n => by
    simp [b, Complex.mul_re, Complex.I_re, Complex.I_im, pow_two]
  have him_arg : ∀ n : ℤ,
      (-(Real.pi : ℂ) * (y : ℂ) * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (n : ℂ)).im =
        -2 * Real.pi * (n : ℝ) * θ := fun n => by
    simp [b, Complex.mul_im, Complex.I_re, Complex.I_im, pow_two]; ring
  have hsumm_g : Summable (fun n : ℤ => Real.exp (-Real.pi * y * (n : ℝ) ^ 2)) :=
    (summable_shifted_gaussian (mul_pos Real.pi_pos hy) 0).congr fun n => by
      congr 1; ring
  have hsumm : Summable f := Summable.of_norm_bounded hsumm_g
    fun n => by rw [Complex.norm_exp, hre_arg n]
  have hfinal := congrArg Complex.re hcast
  rw [Complex.re_tsum hsumm, Complex.ofReal_re] at hfinal
  rw [← hfinal]
  refine tsum_congr fun n => ?_
  rw [Complex.exp_re, hre_arg n, him_arg n,
    show -2 * Real.pi * (n : ℝ) * θ = -(2 * Real.pi * (n : ℝ) * θ) by ring, Real.cos_neg]

/-- `periodicGaussian1D y ξ θ` is nonnegative for all `y, ξ, θ`. -/
theorem periodicGaussian1D_nonneg (y ξ θ : ℝ) : 0 ≤ periodicGaussian1D y ξ θ :=
  tsum_nonneg fun _ => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg y)) (Real.exp_pos _).le

/-- `periodicGaussian1D y 0` is even. -/
theorem periodicGaussian1D_zero_even (y θ : ℝ) :
    periodicGaussian1D y 0 (-θ) = periodicGaussian1D y 0 θ := by
  dsimp [periodicGaussian1D]
  simp only [sub_zero]
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m => ?_
  congr 2
  have harg : -θ + ((-m : ℤ) : ℝ) = -(θ + (m : ℝ)) := by push_cast; ring
  rw [Equiv.neg_apply, harg, neg_sq]

/-- Shift identity `periodicGaussian1D y ξ θ = periodicGaussian1D y 0 (θ - ξ)`. -/
theorem periodicGaussian1D_eq_zero_sub (y ξ θ : ℝ) :
    periodicGaussian1D y ξ θ = periodicGaussian1D y 0 (θ - ξ) := by
  simp [periodicGaussian1D]

/-- Unit integer periodicity `periodicGaussian1D y ξ (θ + k) = periodicGaussian1D y ξ θ`. -/
theorem periodicGaussian1D_periodic (y ξ θ : ℝ) (k : ℤ) :
    periodicGaussian1D y ξ (θ + (k : ℝ)) = periodicGaussian1D y ξ θ := by
  dsimp [periodicGaussian1D]
  rw [← (Equiv.addRight (-k)).tsum_eq]
  refine tsum_congr fun m => ?_
  congr 2
  simp only [Equiv.coe_addRight]
  push_cast
  ring

/-- `θ ↦ periodicGaussian1D y ξ θ` is measurable. -/
theorem measurable_periodicGaussian1D (y ξ : ℝ) : Measurable (periodicGaussian1D y ξ) := by
  unfold periodicGaussian1D
  exact Measurable.tsum fun _ => by measurability

/-- `θ ↦ periodicGaussian1D y 0 θ` is continuous for `0 < y`. -/
theorem continuous_periodicGaussian1D_zero {y : ℝ} (hy : 0 < y) :
    Continuous (periodicGaussian1D y 0) := by
  have hfun : periodicGaussian1D y 0 = fun θ : ℝ =>
      ∑' n : ℤ, Real.exp (-Real.pi * y * (n : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (n : ℝ) * θ) :=
    funext (periodicGaussian1D_zero_poisson_cos hy)
  rw [hfun]
  have hu : Summable (fun n : ℤ => Real.exp (-Real.pi * y * (n : ℝ) ^ 2)) :=
    (summable_shifted_gaussian (mul_pos Real.pi_pos hy) 0).congr fun n => by
      congr 1; ring
  refine continuous_tsum (fun n => continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))) hu fun n θ => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- `(periodicGaussian1D y ξ θ) ^ p * |θ| ^ (p - 1)` is integrable on `[-1 / 2, 1 / 2]` for
`0 < y`, `0 < p`, and any shift `ξ`. -/
theorem integrableOn_periodicGaussian1D_weighted {y p : ℝ} (hy : 0 < y) (hp0 : 0 < p) (ξ : ℝ) :
    IntegrableOn (fun θ : ℝ => (periodicGaussian1D y ξ θ) ^ p * |θ| ^ (p - 1))
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume := by
  have hcont : Continuous (periodicGaussian1D y ξ) := by
    rw [show periodicGaussian1D y ξ = fun t => periodicGaussian1D y 0 (t - ξ) from
      funext (periodicGaussian1D_eq_zero_sub y ξ)]
    exact (continuous_periodicGaussian1D_zero hy).comp (continuous_id.sub continuous_const)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ((integrableOn_abs_rpow_Icc hp0).const_mul ((max K 0) ^ p)).mono'
    (((measurable_periodicGaussian1D y ξ).pow_const p).mul
      (continuous_abs.measurable.pow_const (p - 1))).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_
  have hnn := periodicGaussian1D_nonneg y ξ t
  have hle : periodicGaussian1D y ξ t ≤ max K 0 :=
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hK t ht)).trans (le_max_left K 0)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hnn p)
    (Real.rpow_nonneg (abs_nonneg t) _))]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hnn hle hp0.le)
    (Real.rpow_nonneg (abs_nonneg t) _)

end Cslib.Analysis.Fourier.WeightedLpGaussian
