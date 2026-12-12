/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import CslibFrontier.Tactic.SumRing
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Power-Log Zero-Free Region and Stretched-Exponential PNT (Step toward de la Vallée Poussin)

This module is an intermediate step toward the classical quantitative Prime Number Theorem of
de la Vallée Poussin, **not** the classical `1 - c / log |t|` zero-free region or
`O(x * exp(-c * √(log x)))` error bound (#13863). It gives a self-contained elementary analytic
proof (requiring neither the residue theorem, Hadamard products, nor the Borel–Carathéodory
theorem) of a weaker power-log zero-free region `σ ≥ 1 - c / (log |t|) ^ 9` and the corresponding
stretched-exponential error term `O(x * exp(-c * (log x) ^ (1 / 10)))`, which already implies
`|ψ(x) - x| = O(x / (log x) ^ k)` and `|θ(x) - x| = O(x / (log x) ^ k)` for every `k : ℕ`:

1. **1st-order Euler–Maclaurin continuation (`0 < s.re`)**: proves the exact Euler–Maclaurin
   formulas for `riemannZeta s` and `deriv riemannZeta s` on `{s : ℂ | 0 < s.re}`, yielding
   explicit polynomial-in-`log |t|` bounds `‖riemannZeta s‖ ≤ 15 * log |t|` and
   `‖deriv riemannZeta s‖ ≤ 68 * (log |t|) ^ 2` for `|t| ≥ 3` and `1 - 1 / (2 * log |t|) ≤ σ ≤ 2`.
2. **Power-log zero-free region and `-ζ'/ζ` bound**: combines Mathlib's 3-4-1 trigonometric
   inequality (`DirichletCharacter.norm_LFunction_product_ge_one`) with the mean value theorem to
   prove non-vanishing and explicit bounds `‖riemannZeta s‖ ≥ c₃ / (log |t|) ^ 7` and
   `‖-deriv riemannZeta s / riemannZeta s‖ ≤ C₄ * (log |t|) ^ 9` in the region
   `σ ≥ 1 - logPowNineZeroFreeConst / (log |t|) ^ 9`, `|t| ≥ 3`.
3. **Exact smoothed Perron/Mellin representation**: expresses `chebyshevPsi1 x - (x - 1) ^ 2 / 2`
   as a vertical line integral of `(-ζ₁'/ζ₁)(s) * x ^ (s + 1) / (s * (s + 1))` using Mathlib's
   `mellinInv_mellin_eq` and `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`.
4. **Rectangle contour shift**: applies Cauchy's theorem on `[σ_T, c] × [-T, T]` with
   `T = exp((log x) ^ (1 / 10))` to obtain
   `|chebyshevPsi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * exp(-c * (log x) ^ (1 / 10))`.
5. **Monotone unsmoothing and stretched-exponential quantitative PNT**: recovers
   `|Chebyshev.psi x - x| ≤ C * x * exp(-c * (log x) ^ (1 / 10))`,
   `|Chebyshev.theta x - x| ≤ C * x * exp(-c * (log x) ^ (1 / 10))`, and
   `∀ k : ℕ, ∃ C x₀, ∀ x ≥ x₀, |Chebyshev.theta x - x| ≤ C * x / (log x) ^ k`.

The classical `1 - c / log |t|` zero-free region and `O(x * exp(-c * √(log x)))` error bound
remain open (#13863).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.NumberTheory.DeLaValleePoussinPNT

open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Filter Topology Set Finset

/-! ### 0. Smoothed Chebyshev Function `ψ₁` -/

/-- The integrated (smoothed) Chebyshev function `ψ₁(x) = ∑_{1 ≤ n ≤ ⌊x⌋₊} (x - n) Λ(n)`. -/
@[expose] public noncomputable def chebyshevPsi1 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n

/-! ### 1. 1st-Order Euler–Maclaurin Continuation and Bounds for `ζ(s)` and `ζ'(s)` -/

/-- Exact entire normalization `ζ₁(s) = (s - 1) ζ(s)` with `ζ₁(1) = 1`. -/
private noncomputable abbrev zetaOne : ℂ → ℂ :=
  DirichletCharacter.LFunctionTrivChar₁ 1

private lemma zetaOne_apply_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    zetaOne s = (s - 1) * riemannZeta s := by
  simp only [zetaOne, DirichletCharacter.LFunctionTrivChar₁,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
    Function.update_of_ne hs]

private lemma zetaOne_apply_one : zetaOne 1 = 1 := by
  simp only [zetaOne, DirichletCharacter.LFunctionTrivChar₁, Function.update_self,
    Nat.primeFactors_one, Finset.prod_empty]

private lemma deriv_zetaOne_apply_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    deriv zetaOne s = (s - 1) * deriv riemannZeta s + riemannZeta s := by
  have h := DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs
  simp only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq] at h
  exact h

private lemma zetaOne_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : zetaOne s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, zetaOne_apply_one]
    exact one_ne_zero
  · rw [zetaOne_apply_of_ne_one h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)

private lemma neg_logDeriv_zetaOne_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    -deriv zetaOne s / zetaOne s = -deriv riemannZeta s / riemannZeta s - 1 / (s - 1) := by
  rw [deriv_zetaOne_apply_of_ne_one hs, zetaOne_apply_of_ne_one hs]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hs1, hz]
  ring

private lemma measurable_intFract : Measurable (fun u : ℝ => Int.fract u) :=
  measurable_id.sub (measurable_from_top.comp Int.measurable_floor)

private lemma aesm_ofReal_cpow {a : ℝ} (ha : 0 < a) (z : ℂ) {S : Set ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Ioi a) :
    AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ z) (volume.restrict S) := by
  refine ContinuousOn.aestronglyMeasurable ?_ hS
  intro u hu
  exact (Complex.continuousAt_ofReal_cpow_const u z
    (Or.inr (ne_of_gt (lt_trans ha (hsub hu))))).continuousWithinAt

private lemma norm_fract_cpow_le {u : ℝ} (hu : 0 < u) (s : ℂ) :
    ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-s.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u),
    Complex.norm_cpow_eq_rpow_re_of_pos hu]
  have hre : (-s - 1).re = -s.re - 1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
  rw [hre]
  calc Int.fract u * u ^ (-s.re - 1)
      ≤ 1 * u ^ (-s.re - 1) :=
        mul_le_mul_of_nonneg_right (le_of_lt (Int.fract_lt_one u))
          (Real.rpow_nonneg (le_of_lt hu) _)
    _ = u ^ (-s.re - 1) := one_mul _

private lemma norm_fract_log_cpow_le {u : ℝ} (hu : 1 < u) (s : ℂ) :
    ‖((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      Real.log u * u ^ (-s.re - 1) := by
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hlu : 0 ≤ Real.log u := Real.log_nonneg (le_of_lt hu)
  rw [mul_right_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlu, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_fract_cpow_le hu0 s) hlu

private lemma integrableOn_Ioi_log_mul_rpow {a δ : ℝ} (ha : 1 ≤ a) (hδ : 0 < δ) :
    IntegrableOn (fun u : ℝ => Real.log u * u ^ (-δ - 1)) (Ioi a) volume := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hdom : IntegrableOn (fun u : ℝ => (2 / δ) * u ^ (-(δ / 2) - 1)) (Ioi a) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ha0).const_mul (2 / δ)
  refine hdom.mono' ?_ ?_
  · exact (Real.continuousOn_log.mono
      (fun u hu => ne_of_gt (lt_trans ha0 hu)) |>.aestronglyMeasurable
      measurableSet_Ioi).mul ((continuousOn_id.rpow_const fun u hu => Or.inl
        (ne_of_gt (lt_trans ha0 hu))).aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 < u := lt_of_le_of_lt ha hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu1
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (le_of_lt hu1)
    have hlog_le : Real.log u ≤ (2 / δ) * u ^ (δ / 2) := by
      have h1 : (δ / 2) * Real.log u ≤ u ^ (δ / 2) := by
        rw [Real.rpow_def_of_pos hu0]
        calc (δ / 2) * Real.log u ≤ Real.log u * (δ / 2) + 1 := by linarith
          _ ≤ Real.exp (Real.log u * (δ / 2)) := Real.add_one_le_exp _
      have h2 : Real.log u ≤ u ^ (δ / 2) / (δ / 2) := (le_div_iff₀' (half_pos hδ)).mpr h1
      have h3 : u ^ (δ / 2) / (δ / 2) = (2 / δ) * u ^ (δ / 2) := by ring
      exact le_trans h2 (le_of_eq h3)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlog_nn (Real.rpow_nonneg (le_of_lt hu0) _))]
    calc Real.log u * u ^ (-δ - 1)
        ≤ ((2 / δ) * u ^ (δ / 2)) * u ^ (-δ - 1) :=
          mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg (le_of_lt hu0) _)
      _ = (2 / δ) * (u ^ (δ / 2) * u ^ (-δ - 1)) := by ring
      _ = (2 / δ) * u ^ (-(δ / 2) - 1) := by
          rw [← Real.rpow_add hu0]
          congr 2
          ring

private lemma integral_Ioi_log_mul_rpow {a σ : ℝ} (ha : 1 ≤ a) (hσ : 0 < σ) :
    ∫ u in Ioi a, Real.log u * u ^ (-σ - 1) = (σ * Real.log a + 1) / (σ ^ 2 * a ^ σ) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let F : ℝ → ℝ := fun u => -(σ * Real.log u + 1) / (σ ^ 2) * u ^ (-σ)
  have hderiv : ∀ u ∈ Ici a, HasDerivAt F (Real.log u * u ^ (-σ - 1)) u := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le ha0 hu
    have h1 : HasDerivAt (fun x => -(σ * Real.log x + 1) / σ ^ 2)
        (-(σ * u⁻¹) / σ ^ 2) u :=
      (((Real.hasDerivAt_log (ne_of_gt hu0)).const_mul σ).add_const 1).neg.div_const (σ ^ 2)
    have h2 : HasDerivAt (fun x => x ^ (-σ)) ((-σ) * u ^ (-σ - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu0))
    refine (h1.mul h2).congr_deriv ?_
    have hpow : u⁻¹ * u ^ (-σ) = u ^ (-σ - 1) := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0]
      congr 1; ring
    have hσne : σ ≠ 0 := ne_of_gt hσ
    calc -(σ * u⁻¹) / σ ^ 2 * u ^ (-σ) +
          -(σ * Real.log u + 1) / σ ^ 2 * (-σ * u ^ (-σ - 1))
        = -(u⁻¹ * u ^ (-σ)) / σ + (σ * Real.log u + 1) / σ * u ^ (-σ - 1) := by field_simp [hσne]
      _ = -(u ^ (-σ - 1)) / σ + (σ * Real.log u + 1) / σ * u ^ (-σ - 1) := by rw [hpow]
      _ = Real.log u * u ^ (-σ - 1) := by field_simp [hσne]; ring
  have htend : Tendsto F atTop (nhds 0) := by
    have h0 : Tendsto (fun u : ℝ => u ^ (-σ)) atTop (nhds 0) := tendsto_rpow_neg_atTop hσ
    have h1 : Tendsto (fun u : ℝ => Real.log u * u ^ (-σ)) atTop (nhds 0) := by
      refine (isLittleO_log_rpow_atTop hσ).tendsto_div_nhds_zero.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [Real.rpow_neg (le_of_lt hu), div_eq_mul_inv]
    have h2 := (h1.const_mul (-1 / σ)).add (h0.const_mul (-1 / σ ^ 2))
    simp only [mul_zero, add_zero] at h2
    refine h2.congr fun u => ?_
    have hσne : σ ≠ 0 := ne_of_gt hσ
    dsimp only [F]
    field_simp [hσne]; ring
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_log_mul_rpow ha hσ) htend
  rw [hint, zero_sub]
  dsimp only [F]
  rw [Real.rpow_neg (le_of_lt ha0)]
  ring

private lemma integrableOn_fract_cpow {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))
      (Ioi (N : ℝ)) volume := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) hN0).mono' ?_ ?_
  · exact (Complex.continuous_ofReal.measurable.comp measurable_intFract).aestronglyMeasurable.mul
      (aesm_ofReal_cpow hN0 (-s - 1) measurableSet_Ioi subset_rfl)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_fract_cpow_le (lt_trans hN0 hu) s

private lemma integrableOn_fract_log_cpow {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1))
      (Ioi (N : ℝ)) volume := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  refine (integrableOn_Ioi_log_mul_rpow hN1 hs).mono' ?_ ?_
  · have hm1 : AEStronglyMeasurable (fun u : ℝ => ((Int.fract u : ℝ) : ℂ))
        (volume.restrict (Ioi (N : ℝ))) :=
      (Complex.continuous_ofReal.measurable.comp measurable_intFract).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun u : ℝ => (Real.log u : ℂ))
        (volume.restrict (Ioi (N : ℝ))) :=
      ContinuousOn.aestronglyMeasurable (fun u hu =>
        (Complex.continuous_ofReal.continuousAt.comp
          (Real.continuousAt_log (ne_of_gt (lt_trans hN0 hu)))).continuousWithinAt)
        measurableSet_Ioi
    exact (hm1.mul hm2).mul (aesm_ofReal_cpow hN0 (-s - 1) measurableSet_Ioi subset_rfl)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_fract_log_cpow_le (lt_of_le_of_lt hN1 hu) s

private lemma norm_integral_fract_cpow_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      1 / (s.re * (N : ℝ) ^ s.re) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  calc ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖
      ≤ ∫ u in Ioi (N : ℝ), ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (N : ℝ), u ^ (-s.re - 1) :=
        MeasureTheory.setIntegral_mono_on (integrableOn_fract_cpow hN hs).norm
          (integrableOn_Ioi_rpow_of_lt (by linarith) hN0) measurableSet_Ioi
          fun u hu => norm_fract_cpow_le (lt_trans hN0 hu) s
    _ = 1 / (s.re * (N : ℝ) ^ s.re) := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hN0]
        have h1 : -s.re - 1 + 1 = -s.re := by ring
        rw [h1, Real.rpow_neg (le_of_lt hN0)]
        field_simp [ne_of_gt hs, ne_of_gt (Real.rpow_pos_of_pos hN0 s.re)]

private lemma norm_integral_fract_log_cpow_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      (s.re * Real.log (N : ℝ) + 1) / (s.re ^ 2 * (N : ℝ) ^ s.re) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  calc ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖
      ≤ ∫ u in Ioi (N : ℝ), ‖((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi (N : ℝ), Real.log u * u ^ (-s.re - 1) :=
        MeasureTheory.setIntegral_mono_on (integrableOn_fract_log_cpow hN hs).norm
          (integrableOn_Ioi_log_mul_rpow hN1 hs) measurableSet_Ioi
          fun u hu => norm_fract_log_cpow_le (lt_of_le_of_lt hN1 hu) s
    _ = (s.re * Real.log (N : ℝ) + 1) / (s.re ^ 2 * (N : ℝ) ^ s.re) :=
        integral_Ioi_log_mul_rpow hN1 hs

private lemma intervalIntegrable_fract_cpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℂ) :
    IntervalIntegrable (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) volume a b := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ?_
  have hdom : IntegrableOn (fun _ : ℝ => max (a ^ (-s.re - 1)) (b ^ (-s.re - 1)))
      (Ioc a b) volume :=
    continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine hdom.mono' ?_ ?_
  · exact (Complex.continuous_ofReal.measurable.comp measurable_intFract).aestronglyMeasurable.mul
      (aesm_ofReal_cpow ha (-s - 1) measurableSet_Ioc fun _ hu => hu.left)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := lt_trans ha hu.left
    refine le_trans (norm_fract_cpow_le hu0 s) ?_
    by_cases hneg : -s.re - 1 ≤ 0
    · exact le_trans (Real.rpow_le_rpow_of_nonpos ha (le_of_lt hu.left) hneg) (le_max_left _ _)
    · exact le_trans (Real.rpow_le_rpow (le_of_lt hu0) hu.right (le_of_not_ge hneg))
        (le_max_right _ _)

private lemma hasDerivAt_eulerMaclaurin_antideriv {n : ℕ} {s : ℂ} (hs : s ≠ 1) {u : ℝ}
    (hu0 : 0 < u) :
    HasDerivAt
      (fun x : ℝ => ((x : ℂ) - (n : ℂ)) * (x : ℂ) ^ (-s) + (x : ℂ) ^ (1 - s) / (s - 1))
      (-s * ((((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))) u := by
  have hslit : (u : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa only [Complex.ofReal_re] using hu0)
  have hsub : HasDerivAt (fun x : ℝ => (x : ℂ) - (n : ℂ)) 1 u :=
    Complex.ofRealCLM.hasDerivAt.sub_const (n : ℂ)
  have hcp1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1) * 1) u :=
    (HasDerivAt.cpow_const (hasDerivAt_id (u : ℂ)) hslit).comp_ofReal
  have hcp2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s))
      ((1 - s) * (u : ℂ) ^ (1 - s - 1) * 1) u :=
    (HasDerivAt.cpow_const (hasDerivAt_id (u : ℂ)) hslit).comp_ofReal
  refine ((hsub.mul hcp1).add (hcp2.div_const (s - 1))).congr_deriv ?_
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hexp : (1 : ℂ) - s - 1 = -s := by ring
  rw [hexp, mul_one, mul_one, one_mul, Complex.ofReal_sub, Complex.ofReal_natCast]
  have hcancel : (1 - s) * (u : ℂ) ^ (-s) / (s - 1) = -(u : ℂ) ^ (-s) := by
    field_simp [hs1]; ring
  rw [hcancel]; ring

private lemma eulerMaclaurin_step {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s ≠ 1) :
    ((n + 1 : ℕ) : ℂ) ^ (-s) =
      (((n : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1)) -
        s * ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hIoo_eq : ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        (((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hfl : ⌊u⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff]
      refine ⟨le_of_lt (by simpa only [Int.cast_natCast] using hu.left), ?_⟩
      have h2 : u < (n : ℝ) + 1 := by simpa only [Nat.cast_add, Nat.cast_one] using hu.right
      simpa only [Int.cast_natCast] using h2
    simp only [Int.fract, hfl, Int.cast_natCast]
  rw [hIoo_eq]
  let F : ℝ → ℂ := fun u => ((u : ℂ) - (n : ℂ)) * (u : ℂ) ^ (-s) + (u : ℂ) ^ (1 - s) / (s - 1)
  have hderiv : ∀ u ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt F (-s * ((((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))) u := fun u hu =>
    hasDerivAt_eulerMaclaurin_antideriv hs (lt_of_lt_of_le hn0 ((Set.uIcc_of_le hle ▸ hu).left))
  have hcont : ContinuousOn
      (fun u : ℝ => -s * ((((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)))
      (uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have h1 : ContinuousAt (fun x : ℝ => (((x - (n : ℝ)) : ℝ) : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.sub continuousAt_const)
    have h2 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-s - 1)) u :=
      Complex.continuousAt_ofReal_cpow_const u (-s - 1)
        (Or.inr (ne_of_gt (lt_of_lt_of_le hn0 hu.left)))
    exact (continuousAt_const.mul (h1.mul h2)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  dsimp only [F] at hftc
  simp only [Complex.ofReal_natCast] at hftc
  have hdiff : (((n + 1 : ℕ) : ℂ) - (n : ℂ)) = 1 := by push_cast; ring
  rw [hdiff, one_mul, sub_self, zero_mul, zero_add] at hftc
  have hstep : -s * ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        (((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      ((n + 1 : ℕ) : ℂ) ^ (-s) +
        (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (s - 1) := by
    rw [hftc]; ring
  linear_combination -hstep

private lemma eulerMaclaurin_partial_sum {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    {s : ℂ} (hs : s ≠ 1) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) +
        ((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1) -
        s * ∫ u in (N : ℝ)..(M : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  induction M, hNM using Nat.le_induction with
  | base =>
    simp only [sub_self, zero_div, add_zero, intervalIntegral.integral_same, mul_zero, sub_zero]
  | succ k hk ih =>
    have hk1 : 1 ≤ k := le_trans hN hk
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ih, eulerMaclaurin_step hk1 hs]
    have hint1 := intervalIntegrable_fract_cpow
      (Nat.cast_pos.mpr (by omega : 0 < N)) (by exact_mod_cast hk : (N : ℝ) ≤ (k : ℝ)) s
    have hint2 := intervalIntegrable_fract_cpow
      (Nat.cast_pos.mpr (by omega : 0 < k))
      (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) s
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    ring

private lemma eulerMaclaurin_zeta_of_one_lt_re {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have hsne : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs; exact lt_irrefl _ hs
  have hspos : 0 < s.re := lt_trans zero_lt_one hs
  have hszero : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hspos; exact lt_irrefl _ hspos
  have hsum : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    refine (Summable.of_norm ?_).hasSum
    refine (Real.summable_one_div_nat_rpow.mpr hs).congr fun n => ?_
    by_cases hn : n = 0
    · simp only [hn, Nat.cast_zero, Real.zero_rpow (ne_of_gt hspos),
        Complex.zero_cpow hszero, div_zero, norm_zero]
    · rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn) s]
  have hlhs : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s))
      atTop (nhds (riemannZeta s)) := by
    refine (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun M => ?_
    have h0 : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ s = 0 := by
      rw [Nat.cast_zero, Complex.zero_cpow hszero, div_zero]
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_le_succ (Nat.zero_le M)), h0, zero_add]
    have hset : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hset]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [one_div, Complex.cpow_neg]
  have hpow : Tendsto (fun M : ℕ => (M : ℂ) ^ (1 - s)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hreal : Tendsto (fun M : ℕ => (M : ℝ) ^ (1 - s.re)) atTop (nhds 0) := by
      refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop).congr
        fun M => by dsimp only [Function.comp_apply]; congr 1; ring
    refine hreal.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < M) (1 - s)]
    simp only [Complex.sub_re, Complex.one_re]
  have hint := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (N : ℝ)
    (integrableOn_fract_cpow hN hspos) tendsto_natCast_atTop_atTop
  have hrhs : Tendsto
      (fun M : ℕ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) +
        ((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1) -
        s * ∫ u in (N : ℝ)..(M : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))
      atTop
      (nhds (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + ((N : ℂ) ^ (1 - s) - 0) / (s - 1) -
        s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))) :=
    (tendsto_const_nhds.add ((tendsto_const_nhds.sub hpow).div_const (s - 1))).sub
      (hint.const_mul s)
  rw [sub_zero] at hrhs
  have heq : (fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun M : ℕ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) +
        ((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1) -
        s * ∫ u in (N : ℝ)..(M : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) := by
    filter_upwards [eventually_ge_atTop N] with M hM
    exact eulerMaclaurin_partial_sum hN hM hsne
  exact tendsto_nhds_unique (hlhs.congr' heq) hrhs

private lemma hasDerivAt_fract_integral {N : ℕ} (hN : 1 ≤ N) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    HasDerivAt
      (fun s : ℂ => ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))
      (-∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s₀ - 1))
      s₀ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  set δ : ℝ := s₀.re / 2 with hδ_def
  have hδ : 0 < δ := half_pos hs₀
  let F : ℂ → ℝ → ℂ := fun s u => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)
  let F' : ℂ → ℝ → ℂ := fun s u =>
    -(((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1))
  have hball : Metric.ball s₀ δ ∈ nhds s₀ := Metric.ball_mem_nhds s₀ hδ
  have hre_ball : ∀ s ∈ Metric.ball s₀ δ, δ < s.re := by
    intro s hs
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have habs : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
    linarith [(abs_sub_le_iff.mp habs).right, hδ_def]
  have hmeasF : ∀ᶠ s in nhds s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioi (N : ℝ))) := by
    filter_upwards [hball] with s hs
    exact (integrableOn_fract_cpow hN (lt_trans hδ (hre_ball s hs))).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi (N : ℝ))) :=
    (integrableOn_fract_log_cpow hN hs₀).aestronglyMeasurable.neg
  have hbound : ∀ᵐ u ∂volume.restrict (Ioi (N : ℝ)),
      ∀ s ∈ Metric.ball s₀ δ, ‖F' s u‖ ≤ Real.log u * u ^ (-δ - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
    have hu1 : 1 < u := lt_of_le_of_lt hN1 hu
    have hre_s : δ < s.re := hre_ball s hs
    dsimp only [F']
    rw [norm_neg]
    exact le_trans (norm_fract_log_cpow_le hu1 s)
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt hu1) (by linarith))
        (Real.log_nonneg (le_of_lt hu1)))
  have hdiff : ∀ᵐ u ∂volume.restrict (Ioi (N : ℝ)),
      ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (fun z => F z u) (F' s u) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s _
    have hu0 : 0 < u := lt_trans hN0 hu
    have huc0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu0)
    have hcp := ((hasDerivAt_id s).neg.sub_const 1).const_cpow (Or.inl huc0)
    refine (hcp.const_mul ((Int.fract u : ℝ) : ℂ)).congr_deriv ?_
    dsimp only [F', Pi.neg_apply, id_eq]
    rw [← Complex.ofReal_log (le_of_lt hu0)]
    ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hmeasF
    (integrableOn_fract_cpow hN hs₀) hmeasF' hbound (integrableOn_Ioi_log_mul_rpow hN1 hδ) hdiff
  have hneg : ∫ u in Ioi (N : ℝ), F' s₀ u =
      -∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s₀ - 1) :=
    MeasureTheory.integral_neg _
  rw [hneg] at hres
  exact hres.right

/-- **1st-Order Euler–Maclaurin Continuation of `ζ(s)`**: exact identity on `{s | 0 < s.re}`
with `s ≠ 1` for every cutoff `N ≥ 1`. -/
public theorem riemannZeta_eq_eulerMaclaurin {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let G : ℂ → ℂ := fun z =>
    (z - 1) * ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z) + (N : ℂ) ^ (1 - z) -
      z * (z - 1) * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG_diff : DifferentiableOn ℂ G U := fun z hz => by
    have hsum : DifferentiableAt ℂ (fun w : ℂ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) z :=
      DifferentiableAt.fun_sum fun n hn =>
        ((hasDerivAt_id z).neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr
          (by have := (Finset.mem_Icc.mp hn).left; omega)))).differentiableAt
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w - 1) z :=
      differentiableAt_id.sub (differentiableAt_const 1)
    exact ((h1.mul hsum).add (((hasDerivAt_id z).const_sub 1).const_cpow
      (Or.inl hN0)).differentiableAt |>.sub ((differentiableAt_id.mul h1).mul
      (hasDerivAt_fract_integral hN hz).differentiableAt)).differentiableWithinAt
  have hev : G =ᶠ[nhds (2 : ℂ)] zetaOne := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz; exact lt_irrefl _ hz
    rw [zetaOne_apply_of_ne_one hz1, eulerMaclaurin_zeta_of_one_lt_re hN hz]
    dsimp only [G]; field_simp [sub_ne_zero.mpr hz1]
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hG_diff.analyticOnNhd hU_open)
    ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableOn.analyticOnNhd
      hU_open)
    (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected
    (show (0 : ℝ) < (2 : ℂ).re by norm_num) hev hs
  change G s = zetaOne s at hEq
  rw [zetaOne_apply_of_ne_one hs1] at hEq
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply mul_left_cancel₀ hsub
  rw [← hEq]; dsimp only [G]; field_simp [hsub]

/-- **1st-Order Euler–Maclaurin Formula for `ζ'(s)`**: exact derivative identity on
`{s | 0 < s.re}` with `s ≠ 1` for every cutoff `N ≥ 1`. -/
public theorem deriv_riemannZeta_eq_eulerMaclaurin {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    deriv riemannZeta s =
      -(∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) -
        (N : ℂ) ^ (1 - s) * (Real.log N : ℂ) / (s - 1) -
        (N : ℂ) ^ (1 - s) / (s - 1) ^ 2 -
        (∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) +
        s * ∫ u in Ioi (N : ℝ),
          ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1) := by
  let R : ℂ → ℂ := fun z =>
    ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z) + (N : ℂ) ^ (1 - z) / (z - 1) -
      z * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1)
  have hev : riemannZeta =ᶠ[nhds s] R := by
    filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).inter
      isOpen_compl_singleton).mem_nhds ⟨hs, hs1⟩] with z hz
    exact riemannZeta_eq_eulerMaclaurin hN hz.left hz.right
  rw [hev.deriv_eq]
  have hsum : HasDerivAt (fun z : ℂ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z))
      (-(∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s))) s := by
    rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hn).left; omega)
    have hn_ne : (n : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).left; omega)
    refine ((hasDerivAt_id s).neg.const_cpow (Or.inl hn_ne)).congr_deriv ?_
    dsimp only [Pi.neg_apply, id_eq]
    rw [show Complex.log (n : ℂ) = (Real.log n : ℂ) by
      simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (le_of_lt hn_pos)).symm]
    ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : HasDerivAt (fun z : ℂ => (N : ℂ) ^ (1 - z) / (z - 1))
      (-(N : ℂ) ^ (1 - s) * (Real.log N : ℂ) / (s - 1) - (N : ℂ) ^ (1 - s) / (s - 1) ^ 2) s := by
    refine ((((hasDerivAt_id s).const_sub 1).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).div
      ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)).congr_deriv ?_
    dsimp only [id_eq]
    rw [show Complex.log (N : ℂ) = (Real.log N : ℂ) by
      simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (le_of_lt hN_pos)).symm]
    field_simp [sub_ne_zero.mpr hs1]
  exact (((hsum.add hdiv).sub
    ((hasDerivAt_id s).mul (hasDerivAt_fract_integral hN hs))).congr_deriv
      (by dsimp only [id_eq]; ring)).deriv

private lemma harmonic_sum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one, Real.log_one, add_zero,
      le_refl]
  | succ k hk ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hsub := Real.one_sub_inv_le_log_of_pos (div_pos hk1 hk0)
    rw [show 1 - (((k : ℝ) + 1) / (k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) by
        field_simp [ne_of_gt hk0, ne_of_gt hk1]; ring,
      Real.log_div (ne_of_gt hk1) (ne_of_gt hk0)] at hsub
    rw [Nat.cast_add, Nat.cast_one]; linarith

private lemma log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  have h : Real.log (Real.exp 1) < Real.log 3 :=
    Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  rwa [Real.log_exp] at h

private lemma one_lt_log_of_three_le {y : ℝ} (hy : 3 ≤ y) : 1 < Real.log y :=
  lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) hy)

private lemma floor_abs_im_bounds {t : ℝ} (ht : 3 ≤ |t|) :
    3 ≤ ⌊|t|⌋₊ ∧ (2 / 3 : ℝ) * |t| ≤ (⌊|t|⌋₊ : ℝ) ∧ (⌊|t|⌋₊ : ℝ) ≤ |t| :=
  ⟨Nat.le_floor (by exact_mod_cast ht), by linarith [Nat.sub_one_lt_floor |t|],
    Nat.floor_le (abs_nonneg t)⟩

private lemma rpow_one_sub_re_le_two {N : ℕ} (hN : 1 ≤ N) {t σ : ℝ}
    (ht : 3 ≤ |t|) (hN_le : (N : ℝ) ≤ |t|) (hσ_lo : 1 - 1 / (2 * Real.log |t|) ≤ σ) :
    (N : ℝ) ^ (1 - σ) ≤ 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hlogt : 1 < Real.log |t| :=
    lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) ht)
  rw [Real.rpow_def_of_pos hN0]
  have hexp_le : Real.log (N : ℝ) * (1 - σ) ≤ 1 / 2 := by
    by_cases h1 : σ ≤ 1
    · exact le_trans (mul_le_mul (Real.log_le_log hN0 hN_le)
        (show 1 - σ ≤ 1 / (2 * Real.log |t|) by linarith) (by linarith) (by linarith))
        (le_of_eq (by field_simp [ne_of_gt (lt_trans zero_lt_one hlogt)]))
    · linarith [mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hN1) (show 1 - σ ≤ 0 by linarith)]
  have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num
      exact le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact le_trans (Real.exp_le_exp.mpr hexp_le) he

private lemma strip_geom_bounds {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - 1 / (2 * Real.log |s.im|) ≤ s.re) (hhi : s.re ≤ 2) :
    1 < Real.log |s.im| ∧ (1 / 2 : ℝ) < s.re ∧ s ≠ 1 ∧ |s.im| ≤ ‖s - 1‖ ∧
      ‖s‖ ≤ (5 / 3 : ℝ) * |s.im| := by
  have hlogt : 1 < Real.log |s.im| :=
    lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) ht)
  have hσ_half : (1 / 2 : ℝ) < s.re := by
    have : 1 / (2 * Real.log |s.im|) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  exact ⟨hlogt, hσ_half, fun h => by rw [h, Complex.one_im, abs_zero] at ht; linarith,
    by simpa only [Complex.sub_im, Complex.one_im, sub_zero] using Complex.abs_im_le_norm (s - 1),
    by have h1 := Complex.norm_le_abs_re_add_abs_im s
       rw [abs_of_pos (by linarith)] at h1; linarith⟩

private lemma rpow_neg_re_le_two_div {N n : ℕ} {σ : ℝ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hNpow : (N : ℝ) ^ (1 - σ) ≤ 2) : (n : ℝ) ^ (-σ) ≤ 2 * (1 / (n : ℝ)) := by
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1_r
  rw [show (n : ℝ) ^ (-σ) = (n : ℝ) ^ (1 - σ) * (1 / (n : ℝ)) by
    rw [one_div, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn0]; congr 1; ring]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  by_cases h1 : σ ≤ 1
  · exact le_trans (Real.rpow_le_rpow (le_of_lt hn0) (by exact_mod_cast hnN) (by linarith)) hNpow
  · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos hn1_r (by linarith)) (by norm_num)

private lemma strip_cutoff_bounds {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - 1 / (2 * Real.log |s.im|) ≤ s.re) :
    1 ≤ ⌊|s.im|⌋₊ ∧ (0 : ℝ) < (⌊|s.im|⌋₊ : ℝ) ∧ (2 / 3 : ℝ) * |s.im| ≤ (⌊|s.im|⌋₊ : ℝ) ∧
      (⌊|s.im|⌋₊ : ℝ) ≤ |s.im| ∧ (⌊|s.im|⌋₊ : ℝ) ^ (1 - s.re) ≤ 2 := by
  obtain ⟨hN3, hN_ge, hN_le⟩ := floor_abs_im_bounds ht
  have hN1 : 1 ≤ ⌊|s.im|⌋₊ := by omega
  exact ⟨hN1, Nat.cast_pos.mpr (by omega), hN_ge, hN_le, rpow_one_sub_re_le_two hN1 ht hN_le hlo⟩

/-- **Explicit Euler–Maclaurin Bound for `ζ(s)`**:
`‖riemannZeta s‖ ≤ 15 * Real.log |s.im|` for `|s.im| ≥ 3` and
`1 - 1 / (2 * Real.log |s.im|) ≤ s.re ≤ 2`. -/
public theorem norm_riemannZeta_le_of_re_ge {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - 1 / (2 * Real.log |s.im|) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖riemannZeta s‖ ≤ 15 * Real.log |s.im| := by
  obtain ⟨hlogt, hσ_half, hs1, hden, hs_norm⟩ := strip_geom_bounds ht hlo hhi
  have hs_pos : 0 < s.re := by linarith
  obtain ⟨hN1, hN0, hN_ge, hN_le, hNpow⟩ := strip_cutoff_bounds ht hlo
  set N : ℕ := ⌊|s.im|⌋₊
  rw [riemannZeta_eq_eulerMaclaurin hN1 hs_pos hs1]
  have hsum_bd : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 4 * Real.log |s.im| := by
    have hle : ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-s)‖ ≤
        2 * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hmem := Finset.mem_Icc.mp hn
      rw [Complex.norm_natCast_cpow_of_pos (by omega) (-s), Complex.neg_re]
      exact rpow_neg_re_le_two_div hmem.left hmem.right hNpow
    linarith [norm_sum_le (Finset.Icc 1 N) (fun n : ℕ => (n : ℂ) ^ (-s)),
      harmonic_sum_le_one_add_log hN1, Real.log_le_log hN0 hN_le]
  have hmid_bd : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 1 * Real.log |s.im| := by
    rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega) (1 - s),
      Complex.sub_re, Complex.one_re]
    have := le_trans (div_le_div₀ (by norm_num) hNpow (by linarith) hden)
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht)
    linarith
  have hint_bd :
      ‖s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
        10 * Real.log |s.im| := by
    rw [norm_mul]
    have hprod_eq : (N : ℝ) ^ (1 - s.re) / (s.re * (N : ℝ)) = 1 / (s.re * (N : ℝ) ^ s.re) := by
      rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one, Real.rpow_neg (le_of_lt hN0)]
      field_simp [ne_of_gt hs_pos, ne_of_gt hN0, ne_of_gt (Real.rpow_pos_of_pos hN0 s.re)]
    have hden_lo : (1 / 3 : ℝ) * |s.im| ≤ s.re * (N : ℝ) := by
      linarith [mul_le_mul (le_of_lt hσ_half) hN_ge (by linarith) (le_of_lt hs_pos)]
    calc ‖s‖ * ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖
        ≤ ((5 / 3 : ℝ) * |s.im|) * (1 / (s.re * (N : ℝ) ^ s.re)) :=
          mul_le_mul hs_norm (norm_integral_fract_cpow_le hN1 hs_pos) (norm_nonneg _) (by linarith)
      _ = ((5 / 3 : ℝ) * |s.im| * (N : ℝ) ^ (1 - s.re)) / (s.re * (N : ℝ)) := by
          rw [← hprod_eq]; ring
      _ ≤ ((5 / 3 : ℝ) * |s.im| * 2) / ((1 / 3 : ℝ) * |s.im|) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hNpow (by linarith))
            (by linarith) hden_lo
      _ = 10 := by field_simp [show |s.im| ≠ 0 by linarith]; norm_num
      _ ≤ 10 * Real.log |s.im| := by linarith
  linarith [norm_sub_le (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1))
    (s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)),
    norm_add_le (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) ((N : ℂ) ^ (1 - s) / (s - 1))]

private lemma norm_s_mul_integral_fract_log_cpow_le {s : ℂ} {N : ℕ} (ht : 3 ≤ |s.im|)
    (hhi : s.re ≤ 2) (hlogt : 1 < Real.log |s.im|) (hσ_half : (1 / 2 : ℝ) < s.re)
    (hs_norm : ‖s‖ ≤ (5 / 3 : ℝ) * |s.im|) (hN1 : 1 ≤ N)
    (hN_ge : (2 / 3 : ℝ) * |s.im| ≤ (N : ℝ)) (hN_le : (N : ℝ) ≤ |s.im|)
    (hNpow : (N : ℝ) ^ (1 - s.re) ≤ 2) :
    ‖s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      60 * (Real.log |s.im|) ^ 2 := by
  have hs_pos : 0 < s.re := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log |s.im| := Real.log_le_log hN0 hN_le
  rw [norm_mul]
  have hprod_eq : (N : ℝ) ^ (1 - s.re) * (s.re * Real.log (N : ℝ) + 1) / (s.re ^ 2 * (N : ℝ)) =
      (s.re * Real.log (N : ℝ) + 1) / (s.re ^ 2 * (N : ℝ) ^ s.re) := by
    rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one, Real.rpow_neg (le_of_lt hN0)]
    field_simp [ne_of_gt hs_pos, ne_of_gt hN0, ne_of_gt (Real.rpow_pos_of_pos hN0 s.re)]
  have hden_lo : (1 / 6 : ℝ) * |s.im| ≤ s.re ^ 2 * (N : ℝ) := by
    linarith [mul_le_mul (show (1 / 4 : ℝ) ≤ s.re ^ 2 by nlinarith) hN_ge
      (by linarith) (by positivity)]
  calc ‖s‖ * ‖∫ u in Ioi (N : ℝ),
        ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖
      ≤ ((5 / 3 : ℝ) * |s.im|) *
          ((s.re * Real.log (N : ℝ) + 1) / (s.re ^ 2 * (N : ℝ) ^ s.re)) :=
        mul_le_mul hs_norm (norm_integral_fract_log_cpow_le hN1 hs_pos)
          (norm_nonneg _) (by linarith)
    _ = ((5 / 3 : ℝ) * |s.im| * (N : ℝ) ^ (1 - s.re) * (s.re * Real.log (N : ℝ) + 1)) /
          (s.re ^ 2 * (N : ℝ)) := by rw [← hprod_eq]; ring
    _ ≤ ((5 / 3 : ℝ) * |s.im| * 2 * (3 * Real.log |s.im|)) / ((1 / 6 : ℝ) * |s.im|) :=
        div_le_div₀ (by positivity)
          (mul_le_mul (mul_le_mul_of_nonneg_left hNpow (by linarith)) (by nlinarith)
            (by positivity) (by positivity))
          (by linarith) hden_lo
    _ = 60 * Real.log |s.im| := by field_simp [show |s.im| ≠ 0 by linarith]; ring
    _ ≤ 60 * (Real.log |s.im|) ^ 2 := by nlinarith

/-- **Explicit Euler–Maclaurin Bound for `ζ'(s)`**:
`‖deriv riemannZeta s‖ ≤ 68 * (Real.log |s.im|) ^ 2` for `|s.im| ≥ 3` and
`1 - 1 / (2 * Real.log |s.im|) ≤ s.re ≤ 2`. -/
public theorem norm_deriv_riemannZeta_le_of_re_ge {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - 1 / (2 * Real.log |s.im|) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖deriv riemannZeta s‖ ≤ 68 * (Real.log |s.im|) ^ 2 := by
  obtain ⟨hlogt, hσ_half, hs1, hden, hs_norm⟩ := strip_geom_bounds ht hlo hhi
  have hlogt0 : 0 < Real.log |s.im| := lt_trans zero_lt_one hlogt
  set N : ℕ := ⌊|s.im|⌋₊
  obtain ⟨hN1, hN0, hN_ge, hN_le, hNpow⟩ := strip_cutoff_bounds ht hlo
  have hs_pos : 0 < s.re := by linarith
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1_r
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log |s.im| := Real.log_le_log hN0 hN_le
  have hN_cpow : ‖(N : ℂ) ^ (1 - s)‖ ≤ 2 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega) (1 - s), Complex.sub_re, Complex.one_re]
    exact hNpow
  rw [deriv_riemannZeta_eq_eulerMaclaurin hN1 hs_pos hs1]
  have hb1 : ‖-(∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s))‖ ≤
      4 * (Real.log |s.im|) ^ 2 := by
    rw [norm_neg]
    have hle : ∑ n ∈ Finset.Icc 1 N, ‖(Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
        Real.log |s.im| * (2 * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hmem := Finset.mem_Icc.mp hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmem.left
      have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1),
        Complex.norm_natCast_cpow_of_pos (by omega) (-s), Complex.neg_re]
      exact mul_le_mul (le_trans (Real.log_le_log hn0 (by exact_mod_cast hmem.right)) hlogN_le)
        (rpow_neg_re_le_two_div hmem.left hmem.right hNpow)
        (Real.rpow_nonneg (le_of_lt hn0) _) (le_of_lt hlogt0)
    nlinarith [norm_sum_le (Finset.Icc 1 N) (fun n : ℕ => (Real.log n : ℂ) * (n : ℂ) ^ (-s)),
      harmonic_sum_le_one_add_log hN1]
  have hb2 : ‖(N : ℂ) ^ (1 - s) * (Real.log N : ℂ) / (s - 1)‖ ≤ (Real.log |s.im|) ^ 2 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogN_nn]
    have := le_trans (div_le_div₀ (by positivity)
      (mul_le_mul hN_cpow hlogN_le hlogN_nn (by norm_num)) (by linarith) hden)
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) ht)
    nlinarith
  have hb3 : ‖(N : ℂ) ^ (1 - s) / (s - 1) ^ 2‖ ≤ (Real.log |s.im|) ^ 2 := by
    rw [norm_div, norm_pow]
    have := div_le_div₀ (by norm_num) hN_cpow (by norm_num)
      (show (9 : ℝ) ≤ ‖s - 1‖ ^ 2 by nlinarith)
    nlinarith
  have hb4 : ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      2 * (Real.log |s.im|) ^ 2 := by
    have hprod_ge : (1 / 2 : ℝ) ≤ s.re * (N : ℝ) ^ s.re := by
      nlinarith [Real.one_le_rpow hN1_r (le_of_lt hs_pos)]
    have := le_trans (norm_integral_fract_cpow_le hN1 hs_pos)
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hprod_ge)
    nlinarith
  have hb5 := norm_s_mul_integral_fract_log_cpow_le ht hhi hlogt hσ_half hs_norm hN1 hN_ge hN_le
    hNpow
  have htri : ∀ a b c d e : ℂ, ‖a - b - c - d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
    fun a b c d e => by
      linarith [norm_add_le (a - b - c - d) e, norm_sub_le (a - b - c) d,
        norm_sub_le (a - b) c, norm_sub_le a b]
  exact le_trans (htri _ _ _ _ _) (by linarith)

/-! ### 2. 3-4-1 Inequality, Zero-Free Region, and `-ζ'/ζ` Polynomial-Log Bound -/

/-- **Classical 3-4-1 Trigonometric Inequality for `ζ(s)`**:
for all `δ > 0` and `t : ℝ`, `1 ≤ ‖ζ(1 + δ)‖ ^ 3 * ‖ζ(1 + δ + i t)‖ ^ 4 * ‖ζ(1 + δ + 2 i t)‖`. -/
public theorem norm_riemannZeta_three_four_one {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    1 ≤ ‖riemannZeta (1 + δ)‖ ^ 3 * ‖riemannZeta (1 + δ + t * I)‖ ^ 4 *
      ‖riemannZeta (1 + δ + (2 * t) * I)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one (1 : DirichletCharacter ℂ 1) hδ t
  simp only [one_pow, DirichletCharacter.LFunction_modOne_eq, DirichletCharacter.LFunctionTrivChar,
    norm_mul, norm_pow] at h
  have h1 : (1 : ℂ) + (δ : ℂ) + I * (t : ℂ) = 1 + (δ : ℂ) + (t : ℂ) * I := by ring
  have h2 : (1 : ℂ) + (δ : ℂ) + 2 * I * (t : ℂ) = 1 + (δ : ℂ) + (2 * (t : ℂ)) * I := by ring
  rw [h1, h2] at h
  exact h

private lemma norm_riemannZeta_one_add_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖riemannZeta (1 + δ)‖ ≤ 3 / δ := by
  have hre_eq : (1 + (δ : ℂ)).re = 1 + δ := by
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
  have hre : 0 < (1 + (δ : ℂ)).re := by linarith
  have hne : (1 + (δ : ℂ)) ≠ 1 := fun h =>
    (ne_of_gt hδ) (Complex.ofReal_eq_zero.mp (by linear_combination h))
  rw [riemannZeta_eq_eulerMaclaurin (N := 1) le_rfl hre hne]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow,
    add_sub_cancel_left]
  set I₁ : ℂ := ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(1 + (δ : ℂ)) - 1)
  have hint_le : ‖(1 + (δ : ℂ)) * I₁‖ ≤ 1 := by
    rw [norm_mul, show (1 : ℂ) + (δ : ℂ) = ((1 + δ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hint := norm_integral_fract_cpow_le (N := 1) le_rfl hre
    simp only [Nat.cast_one, Real.one_rpow, mul_one, hre_eq] at hint
    exact le_trans (mul_le_mul_of_nonneg_left hint (by linarith))
      (le_of_eq (by field_simp [ne_of_gt (show 0 < 1 + δ by linarith)]))
  have h1div : ‖(1 : ℂ) / (δ : ℂ)‖ = 1 / δ := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have htri : ‖(1 : ℂ) + 1 / (δ : ℂ) - (1 + (δ : ℂ)) * I₁‖ ≤ 1 + 1 / δ + 1 := by
    linarith [norm_sub_le ((1 : ℂ) + 1 / (δ : ℂ)) ((1 + (δ : ℂ)) * I₁),
      norm_add_le (1 : ℂ) (1 / (δ : ℂ)), norm_one (α := ℂ), h1div, hint_le]
  exact le_trans htri (by
    rw [show (1 : ℝ) + 1 / δ + 1 = (2 * δ + 1) / δ by field_simp [ne_of_gt hδ]; ring]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ))

/-- Explicit width constant `c₂ > 0` for the `(log |t|) ^ (-9)` zero-free region (a weaker
power-log step toward the classical `1 - c / log |t|` de la Vallée Poussin zero-free region;
#13863). -/
@[expose] public noncomputable def logPowNineZeroFreeConst : ℝ :=
  min (1 / 2) (((810 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * 68)) ^ 4)

/-- `logPowNineZeroFreeConst` is strictly positive. -/
public theorem logPowNineZeroFreeConst_pos : 0 < logPowNineZeroFreeConst :=
  lt_min (by norm_num)
    (pow_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)) 4)

private lemma logPowNineZeroFreeConst_rpow_quarter_le :
    logPowNineZeroFreeConst ^ ((1 : ℝ) / 4) ≤ (810 : ℝ) ^ (-(1 / 4 : ℝ)) / (4 * 68) := by
  have h2 := Real.rpow_le_rpow (le_of_lt logPowNineZeroFreeConst_pos) (min_le_right _ _)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
  norm_num at h2 ⊢; exact h2

private lemma logPowNine_delta_le_half_inv_log {L : ℝ} (hL1 : 1 < L) :
    logPowNineZeroFreeConst / L ^ 9 ≤ 1 / (2 * L) := by
  have hL9 : L ≤ L ^ 9 := by
    simpa only [pow_one] using pow_le_pow_right₀ (le_of_lt hL1) (by norm_num : 1 ≤ 9)
  calc logPowNineZeroFreeConst / L ^ 9
      ≤ (1 / 2) / L := div_le_div₀ (by norm_num) (min_le_left _ _) (lt_trans zero_lt_one hL1) hL9
    _ = 1 / (2 * L) := by ring

private lemma norm_riemannZeta_add_delta_ge {s : ℂ} (ht : 3 ≤ |s.im|) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_half : δ ≤ 1 / 2) :
    (810 : ℝ) ^ (-(1 / 4 : ℝ)) * δ ^ ((3 : ℝ) / 4) * (Real.log |s.im|) ^ (-(1 : ℝ) / 4) ≤
      ‖riemannZeta (1 + (δ : ℂ) + (s.im : ℂ) * I)‖ := by
  set L : ℝ := Real.log |s.im|
  have hL0 : 0 < L := lt_trans zero_lt_one (one_lt_log_of_three_le ht)
  set s₁ : ℂ := 1 + (δ : ℂ) + (s.im : ℂ) * I
  have h341 := norm_riemannZeta_three_four_one hδ0 s.im
  have hbd1 : ‖riemannZeta (1 + δ)‖ ≤ 3 / δ := norm_riemannZeta_one_add_le hδ0 (by linarith)
  have hbd2 : ‖riemannZeta (1 + δ + (2 * s.im) * I)‖ ≤ 30 * L := by
    let w : ℂ := ⟨1 + δ, 2 * s.im⟩
    have hw_eq : (1 : ℂ) + (δ : ℂ) + (2 * (s.im : ℂ)) * I = w := Complex.ext
      (by simp only [w, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
        Complex.mul_im, Complex.re_ofNat, Complex.I_re, Complex.ofReal_im, Complex.im_ofNat,
        Complex.I_im]; ring)
      (by simp only [w, Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
        Complex.mul_re, Complex.re_ofNat, Complex.I_im, Complex.ofReal_re, Complex.im_ofNat,
        Complex.I_re]; ring)
    have hw_im : |w.im| = 2 * |s.im| := by
      change |2 * s.im| = 2 * |s.im|; rw [abs_mul, abs_of_pos two_pos]
    have hwt : 3 ≤ |w.im| := by rw [hw_im]; linarith
    have hlogw : 1 < Real.log |w.im| := one_lt_log_of_three_le hwt
    have hzeta := norm_riemannZeta_le_of_re_ge hwt
      (by change 1 - 1 / (2 * Real.log |w.im|) ≤ 1 + δ
          linarith [show 0 < 1 / (2 * Real.log |w.im|) by positivity])
      (by change 1 + δ ≤ 2; linarith)
    have hlog2 : Real.log |w.im| ≤ 2 * L := by
      rw [hw_im, Real.log_mul (by norm_num) (by linarith)]
      linarith [Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ |s.im| by linarith)]
    rw [hw_eq]; linarith
  have hprod := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbd1 3) hbd2
    (norm_nonneg _) (by positivity)
  have hdiv : 1 / ((3 / δ) ^ 3 * (30 * L)) ≤ ‖riemannZeta s₁‖ ^ 4 :=
    (div_le_iff₀' (by positivity)).mpr (le_trans (by linarith)
      (mul_le_mul_of_nonneg_right hprod (by positivity)))
  have heq_lhs : ((810 : ℝ) ^ (-(1 / 4 : ℝ)) * δ ^ ((3 : ℝ) / 4) * L ^ (-(1 : ℝ) / 4)) ^ 4 =
      1 / ((3 / δ) ^ 3 * (30 * L)) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hδ0),
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL0)]
    norm_num; rw [Real.rpow_neg_one]; field_simp [ne_of_gt hδ0, ne_of_gt hL0]; ring
  by_contra hlt; push Not at hlt
  linarith [pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num : 4 ≠ 0)]

private lemma norm_riemannZeta_sub_add_delta_le {s : ℂ} (ht : 3 ≤ |s.im|) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_halfL : δ ≤ 1 / (2 * Real.log |s.im|)) (hδ_half : δ ≤ 1 / 2)
    (hlo : 1 - δ ≤ s.re) (hhi : s.re ≤ 1 + δ) :
    ‖riemannZeta (1 + (δ : ℂ) + (s.im : ℂ) * I) - riemannZeta s‖ ≤
      68 * (Real.log |s.im|) ^ 2 * (2 * δ) := by
  set L : ℝ := Real.log |s.im|
  set s₁ : ℂ := 1 + (δ : ℂ) + (s.im : ℂ) * I with hs1_def
  have hseg_im : ∀ a b : ℝ, a + b = 1 → (a • s + b • s₁).im = s.im := fun a b hab => by
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hs1_def, Complex.one_im, Complex.I_re, Complex.I_im]
    linear_combination s.im * hab
  have hseg_diff : ∀ w ∈ segment ℝ s s₁, DifferentiableAt ℂ riemannZeta w := by
    rintro w ⟨a, b, _, _, hab, rfl⟩
    refine differentiableAt_riemannZeta fun h => ?_
    have := hseg_im a b hab; rw [h, Complex.one_im] at this; rw [← this, abs_zero] at ht; linarith
  have hseg_deriv : ∀ w ∈ segment ℝ s s₁, ‖deriv riemannZeta w‖ ≤ 68 * L ^ 2 := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    have hw_im := hseg_im a b hab
    have hw_re : (a • s + b • s₁).re = a * s.re + b * (1 + δ) := by
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hs1_def, Complex.one_re, Complex.I_re,
        Complex.I_im, mul_zero, add_zero]
    have hres := norm_deriv_riemannZeta_le_of_re_ge (by rwa [hw_im])
      (by rw [hw_im, hw_re]; nlinarith) (by rw [hw_re]; nlinarith)
    rwa [hw_im] at hres
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hseg_diff hseg_deriv
    (convex_segment s s₁) (left_mem_segment ℝ s s₁) (right_mem_segment ℝ s s₁)
  have hdist : ‖s₁ - s‖ ≤ 2 * δ := by
    have hsub : s₁ - s = ((1 + δ - s.re : ℝ) : ℂ) := Complex.ext
      (by simp only [hs1_def, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im]; ring)
      (by simp only [hs1_def, Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]; ring)
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  exact le_trans hmvt (mul_le_mul_of_nonneg_left hdist (by positivity))

/-- Step toward the classical de la Vallée Poussin zero-free region (proving a weaker
`(log |s.im|) ^ (-9)` zero-free strip rather than the classical `1 - c / log |s.im|` bound;
#13863): for `|s.im| ≥ 3` and `|s.re - 1| ≤ logPowNineZeroFreeConst / (log |s.im|) ^ 9`,
`‖riemannZeta s‖ ≥ (1 / 2) * 810 ^ (-1 / 4) * logPowNineZeroFreeConst ^ (3 / 4) / (log |s.im|) ^ 7`,
and `riemannZeta s ≠ 0` on `1 - logPowNineZeroFreeConst / (log |s.im|) ^ 9 ≤ s.re`. -/
public theorem riemannZeta_ne_zero_of_log_pow_nine_region {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - logPowNineZeroFreeConst / (Real.log |s.im|) ^ 9 ≤ s.re) :
    riemannZeta s ≠ 0 ∧
      (s.re ≤ 1 + logPowNineZeroFreeConst / (Real.log |s.im|) ^ 9 →
        (1 / 2) * (810 : ℝ) ^ (-(1 / 4 : ℝ)) * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) /
          (Real.log |s.im|) ^ 7 ≤ ‖riemannZeta s‖) := by
  set L : ℝ := Real.log |s.im|
  have hL1 : 1 < L := lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) ht)
  have hL0 : 0 < L := lt_trans zero_lt_one hL1
  set c₁ : ℝ := (810 : ℝ) ^ (-(1 / 4 : ℝ))
  set δ : ℝ := logPowNineZeroFreeConst / L ^ 9
  have hδ0 : 0 < δ := div_pos logPowNineZeroFreeConst_pos (pow_pos hL0 9)
  have hδ_halfL : δ ≤ 1 / (2 * L) := logPowNine_delta_le_half_inv_log hL1
  have hδ_half : δ ≤ 1 / 2 := le_trans hδ_halfL
    (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hlb_strip : s.re ≤ 1 + δ →
      (1 / 2) * c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) / L ^ 7 ≤ ‖riemannZeta s‖ := by
    intro hhi
    set s₁ : ℂ := 1 + (δ : ℂ) + (s.im : ℂ) * I
    have hs1_lb := norm_riemannZeta_add_delta_ge ht hδ0 hδ_half
    have hdiff_le := norm_riemannZeta_sub_add_delta_le ht hδ0 hδ_halfL hδ_half hlo hhi
    have hpow_eq : c₁ * δ ^ ((3 : ℝ) / 4) * L ^ (-(1 : ℝ) / 4) =
        c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) / L ^ 7 := by
      rw [Real.div_rpow (le_of_lt logPowNineZeroFreeConst_pos) (le_of_lt (pow_pos hL0 9)),
        show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (le_of_lt hL0)]
      have hLpow : (L ^ 9) ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L ^ 7 := by
        rw [← Real.rpow_natCast L 9, ← Real.rpow_mul (le_of_lt hL0), ← Real.rpow_add hL0]; norm_num
      rw [← hLpow]; field_simp [ne_of_gt (Real.rpow_pos_of_pos (pow_pos hL0 9) _),
        ne_of_gt (Real.rpow_pos_of_pos hL0 _)]
    have hhalf_le : 68 * L ^ 2 * (2 * δ) ≤
        (1 / 2) * c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) / L ^ 7 := by
      have hc2_split : logPowNineZeroFreeConst =
          logPowNineZeroFreeConst ^ ((1 : ℝ) / 4) * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add logPowNineZeroFreeConst_pos]; norm_num
      have hc2_bd : 136 * logPowNineZeroFreeConst ≤
          (1 / 2) * c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) := by
        conv_lhs => rw [hc2_split]
        linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          logPowNineZeroFreeConst_rpow_quarter_le (by norm_num : (0 : ℝ) ≤ 136))
          (Real.rpow_nonneg (le_of_lt logPowNineZeroFreeConst_pos) ((3 : ℝ) / 4))]
      rw [show 68 * L ^ 2 * (2 * δ) = (136 * logPowNineZeroFreeConst) / L ^ 7 by
        dsimp only [δ]; field_simp [ne_of_gt hL0]; ring]
      exact div_le_div_of_nonneg_right hc2_bd (by positivity)
    have htri := norm_add_le (riemannZeta s) (riemannZeta s₁ - riemannZeta s)
    rw [add_sub_cancel] at htri
    linarith [show (1 / 2) * c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) / L ^ 7 =
      (1 / 2) * (c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) / L ^ 7) by ring]
  refine ⟨?_, hlb_strip⟩
  by_cases hhi : s.re ≤ 1 + δ
  · intro hz; have hle := hlb_strip hhi; rw [hz, norm_zero] at hle
    have hpos : 0 < (1 / 2) * c₁ * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4) / L ^ 7 :=
      div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
        (Real.rpow_pos_of_pos logPowNineZeroFreeConst_pos _)) (pow_pos hL0 7)
    linarith
  · exact riemannZeta_ne_zero_of_one_le_re (by linarith)

/-- Uniform compact-box bound on `‖-deriv zetaOne s / zetaOne s‖` near the line `Re(s) = 1`,
`|Im(s)| ≤ 3`. -/
private lemma exists_compact_box_logDeriv_zetaOne_bound :
    ∃ η M₀ : ℝ, 0 < η ∧ η ≤ min (1 / 2) (logPowNineZeroFreeConst / (Real.log 3) ^ 9) ∧ 0 ≤ M₀ ∧
      (∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 2 → |s.im| ≤ 3 → zetaOne s ≠ 0) ∧
      (∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 2 → |s.im| ≤ 3 →
        ‖-deriv zetaOne s / zetaOne s‖ ≤ M₀) := by
  let K : Set ℂ := Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (-3 : ℝ) 3
  have hU_open : IsOpen {s : ℂ | zetaOne s ≠ 0} :=
    isOpen_ne.preimage (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous
  obtain ⟨r, hr0, hr_sub⟩ :=
    (isCompact_Icc.reProdIm isCompact_Icc : IsCompact K).exists_thickening_subset_open hU_open
      (fun s hs => zetaOne_ne_zero_of_one_le_re hs.left.left)
  set η : ℝ := min (r / 2) (min (1 / 2) (logPowNineZeroFreeConst / (Real.log 3) ^ 9))
  have hη0 : 0 < η := lt_min (half_pos hr0) (lt_min (by norm_num)
    (div_pos logPowNineZeroFreeConst_pos (pow_pos (lt_trans zero_lt_one log_three_gt_one) 9)))
  have hnz : ∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 2 → |s.im| ≤ 3 → zetaOne s ≠ 0 := by
    intro s hlo _ him
    by_cases h1 : 1 ≤ s.re
    · exact zetaOne_ne_zero_of_one_le_re h1
    · let z : ℂ := ⟨1, s.im⟩
      have hzK : z ∈ K := ⟨⟨le_rfl, by norm_num⟩, abs_le.mp him⟩
      have hdist : dist s z < r := by
        rw [dist_eq_norm, show s - z = ((s.re - 1 : ℝ) : ℂ) from Complex.ext
          (by simp only [z, Complex.sub_re, Complex.ofReal_re])
          (by simp only [z, Complex.sub_im, Complex.ofReal_im, sub_self]),
          Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [lt_of_le_of_lt (min_le_left _ _ : η ≤ r / 2) (half_lt_self hr0)]
      exact hr_sub (Metric.mem_thickening_iff.mpr ⟨z, hzK, hdist⟩)
  let Kη : Set ℂ := Set.Icc (1 - η) 2 ×ℂ Set.Icc (-3 : ℝ) 3
  have hcont : ContinuousOn (fun s : ℂ => ‖-deriv zetaOne s / zetaOne s‖) Kη := by
    refine ((DirichletCharacter.continuousOn_neg_logDeriv_LFunctionTrivChar₁ 1).mono ?_).norm
    intro s hs
    by_cases h1 : s = 1
    · exact Or.inl h1
    · right
      have hzs := hnz s hs.left.left hs.left.right (abs_le.mpr hs.right)
      rw [zetaOne_apply_of_ne_one h1] at hzs
      simpa only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
        using right_ne_zero_of_mul hzs
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨η, max M₀ 0, hη0, min_le_right _ _, le_max_right _ _, hnz, fun s hlo hhi him => ?_⟩
  have hbd := hM₀ s ⟨⟨hlo, hhi⟩, abs_le.mp him⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hbd
  exact le_trans hbd (le_max_left _ _)

private lemma norm_neg_logDeriv_riemannZeta_le_of_re_gt_one {M₀ : ℝ}
    (hM₀ : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ‖-deriv zetaOne (σ : ℂ) / zetaOne (σ : ℂ)‖ ≤ M₀)
    {s : ℂ} (h1 : 1 < s.re) (h2 : s.re ≤ 2) :
    ‖-deriv riemannZeta s / riemannZeta s‖ ≤ 1 / (s.re - 1) + M₀ := by
  have hre : 1 < ((s.re : ℝ) : ℂ).re := by simpa only [Complex.ofReal_re] using h1
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1]
  have hle_tsum : ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
    refine le_trans (norm_tsum_le_tsum_norm
      (ArithmeticFunction.LSeriesSummable_vonMangoldt h1).norm)
      (le_of_eq (tsum_congr fun n => ?_))
    by_cases hn : n = 0
    · simp only [hn, LSeries.term_zero, norm_zero, ArithmeticFunction.map_zero, zero_div]
    · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn) s]
  have hreal_eq : ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re : ℝ) : ℂ) =
      -deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ) := by
    rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]; unfold LSeries
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp only [hn, LSeries.term_zero, ArithmeticFunction.map_zero, zero_div, Complex.ofReal_zero]
    · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_natCast]
  have hnorm_re : ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re =
      ‖-deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)‖ := by
    rw [← hreal_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun n =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))]
  have hdecomp : -deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ) =
      1 / ((s.re : ℂ) - 1) + (-deriv zetaOne (s.re : ℂ) / zetaOne (s.re : ℂ)) := by
    have h := neg_logDeriv_zetaOne_eq
      (fun h => by have : s.re = 1 := (by exact_mod_cast h); linarith)
      (riemannZeta_ne_zero_of_one_le_re (le_of_lt hre))
    linear_combination -h
  have h1d : ‖(1 : ℂ) / ((s.re : ℂ) - 1)‖ = 1 / (s.re - 1) := by
    rw [norm_div, norm_one, show (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  calc ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s‖
      ≤ ‖-deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)‖ := hnorm_re ▸ hle_tsum
    _ ≤ ‖(1 : ℂ) / ((s.re : ℂ) - 1)‖ + ‖-deriv zetaOne (s.re : ℂ) / zetaOne (s.re : ℂ)‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ ≤ 1 / (s.re - 1) + M₀ := by rw [h1d]; linarith [hM₀ s.re (le_of_lt h1) h2]

private lemma neg_logDeriv_zetaOne_real_le_of_box {η M₀ : ℝ} (hη0 : 0 < η)
    (hbd : ∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 2 → |s.im| ≤ 3 →
      ‖-deriv zetaOne s / zetaOne s‖ ≤ M₀) :
    ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ‖-deriv zetaOne (σ : ℂ) / zetaOne (σ : ℂ)‖ ≤ M₀ :=
  fun σ hσ1 hσ2 => hbd (σ : ℂ) (by simp only [Complex.ofReal_re]; linarith)
    (by simp only [Complex.ofReal_re]; exact hσ2)
    (by simp only [Complex.ofReal_im, abs_zero]; norm_num)

/-- Step toward the classical logarithmic-derivative bound (in the weaker `(log |s.im|) ^ (-9)`
zero-free region rather than `1 - c / log |s.im|`; #13863): there exists `C > 0` such that for all
`s : ℂ` with `|s.im| ≥ 3` and `1 - logPowNineZeroFreeConst / (log |s.im|) ^ 9 ≤ s.re ≤ 2`,
`‖-deriv riemannZeta s / riemannZeta s‖ ≤ C * (log |s.im|) ^ 9`. -/
public theorem norm_neg_logDeriv_riemannZeta_le_of_log_pow_nine :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 3 ≤ |s.im| →
      1 - logPowNineZeroFreeConst / (Real.log |s.im|) ^ 9 ≤ s.re → s.re ≤ 2 →
      ‖-deriv riemannZeta s / riemannZeta s‖ ≤ C * (Real.log |s.im|) ^ 9 := by
  obtain ⟨η, M₀, hη0, _, hM₀_nn, _, hM₀_bd⟩ := exists_compact_box_logDeriv_zetaOne_bound
  set c₃ : ℝ := (1 / 2) * (810 : ℝ) ^ (-(1 / 4 : ℝ)) * logPowNineZeroFreeConst ^ ((3 : ℝ) / 4)
  have hc₃ : 0 < c₃ := mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
    (Real.rpow_pos_of_pos logPowNineZeroFreeConst_pos _)
  set C : ℝ := max (68 / c₃) (1 / logPowNineZeroFreeConst + M₀)
  refine ⟨C, lt_of_lt_of_le (div_pos (by norm_num) hc₃) (le_max_left _ _), fun s ht hlo hhi => ?_⟩
  set L : ℝ := Real.log |s.im|
  have hL1 : 1 < L := lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) ht)
  have hL0 : 0 < L := lt_trans zero_lt_one hL1
  set δ : ℝ := logPowNineZeroFreeConst / L ^ 9
  by_cases hstrip : s.re ≤ 1 + δ
  · have hδ_halfL : δ ≤ 1 / (2 * L) := logPowNine_delta_le_half_inv_log hL1
    have hnum := norm_deriv_riemannZeta_le_of_re_ge ht (by linarith) hhi
    have hden := (riemannZeta_ne_zero_of_log_pow_nine_region ht hlo).right hstrip
    rw [norm_div, norm_neg]
    exact le_trans (div_le_div₀ (by positivity) hnum (div_pos hc₃ (pow_pos hL0 7)) hden)
      (by rw [show (68 * L ^ 2) / (c₃ / L ^ 7) = (68 / c₃) * L ^ 9 by
            field_simp [ne_of_gt hc₃, ne_of_gt hL0]]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hstrip
    have hbd := norm_neg_logDeriv_riemannZeta_le_of_re_gt_one
      (neg_logDeriv_zetaOne_real_le_of_box hη0 hM₀_bd) (by linarith) hhi
    have h1 : 1 / (s.re - 1) ≤ (1 / logPowNineZeroFreeConst) * L ^ 9 := by
      have := div_le_div_of_nonneg_left zero_le_one
        (div_pos logPowNineZeroFreeConst_pos (pow_pos hL0 9)) (by linarith : δ ≤ s.re - 1)
      rw [show 1 / δ = (1 / logPowNineZeroFreeConst) * L ^ 9 by
        dsimp only [δ]; field_simp [ne_of_gt logPowNineZeroFreeConst_pos, ne_of_gt hL0]] at this
      exact this
    have hM_le : M₀ ≤ M₀ * L ^ 9 := le_mul_of_one_le_right hM₀_nn (one_le_pow₀ (le_of_lt hL1))
    exact le_trans (by linarith : ‖-deriv riemannZeta s / riemannZeta s‖ ≤
      (1 / logPowNineZeroFreeConst + M₀) * L ^ 9)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ### 3. Exact Smoothed Perron/Mellin Representation for `ψ₁(x)` -/

private noncomputable def perronKernel1 (u : ℝ) : ℂ := ((max (1 - u) 0 : ℝ) : ℂ)

private noncomputable def perronKernel2 (u : ℝ) : ℂ := ((max (1 - u) 0 ^ 2 / (2 * u) : ℝ) : ℂ)

private noncomputable def perronIntegrand (x : ℝ) (s : ℂ) : ℂ :=
  (-deriv zetaOne s / zetaOne s) * ((x : ℂ) ^ (s + 1) / (s * (s + 1)))

private lemma add_mul_I_re (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im]; ring

private lemma add_mul_I_im (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).im = b := by
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re]; ring

private lemma norm_s_mul_s_add_one_ge {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    (1 / 2 : ℝ) * (1 + s.im ^ 2) ≤ ‖s * (s + 1)‖ := by
  rw [norm_mul]
  have h1 : (1 / 4 : ℝ) + s.im ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  have h2 : (9 / 4 : ℝ) + s.im ^ 2 ≤ ‖s + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.add_im, Complex.one_im, add_zero]; nlinarith
  have hsq : ((1 / 2 : ℝ) * (1 + s.im ^ 2)) ^ 2 ≤ (‖s‖ * ‖s + 1‖) ^ 2 := by rw [mul_pow]; nlinarith
  nlinarith [mul_nonneg (norm_nonneg s) (norm_nonneg (s + 1)), sq_nonneg s.im]

private lemma inv_norm_s_mul_s_add_one_le {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    1 / ‖s * (s + 1)‖ ≤ 2 * (1 + s.im ^ 2)⁻¹ := by
  calc 1 / ‖s * (s + 1)‖
      ≤ 1 / ((1 / 2 : ℝ) * (1 + s.im ^ 2)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (norm_s_mul_s_add_one_ge hs)
    _ = 2 * (1 + s.im ^ 2)⁻¹ := by field_simp [show (1 : ℝ) + s.im ^ 2 ≠ 0 by positivity]

private lemma ofReal_div_cpow_neg_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    (((a / b : ℝ) : ℂ) ^ (-s)) * (b : ℂ) = (b : ℂ) ^ (s + 1) / (a : ℂ) ^ s := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb)
  have hab0 : ((a / b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos ha hb))
  rw [Complex.cpow_def_of_ne_zero hab0, Complex.cpow_def_of_ne_zero hb0,
    Complex.cpow_def_of_ne_zero ha0]
  conv_lhs => rhs; rw [← Complex.exp_log hb0]
  rw [← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  rw [← Complex.ofReal_log (le_of_lt (div_pos ha hb)), Real.log_div (ne_of_gt ha) (ne_of_gt hb),
    Complex.ofReal_sub, Complex.ofReal_log (le_of_lt ha), Complex.ofReal_log (le_of_lt hb)]
  ring

private lemma integral_Ioc_zero_one_cpow {r : ℂ} (hr : -1 < r.re) :
    ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ r = 1 / (r + 1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hr)]
  have hr1 : r + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; rw [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  rw [Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow, Complex.zero_cpow hr1, sub_zero]

private lemma integrableOn_Ioc_zero_one_cpow {r : ℂ} (hr : -1 < r.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ r) (Ioc 0 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_cpow' hr)

private lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 :=
  fun h => by rw [h, Complex.zero_re] at hz; linarith

private lemma continuous_add_mul_I (c : ℝ) :
    Continuous fun t : ℝ => (c : ℂ) + (t : ℂ) * I :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private lemma sub_one_le_norm_sub_one {s : ℂ} (hs : 1 < s.re) : s.re - 1 ≤ ‖s - 1‖ := by
  have h := Complex.abs_re_le_norm (s - 1)
  rwa [Complex.sub_re, Complex.one_re, abs_of_pos (sub_pos.mpr hs)] at h

private lemma cpow_sub_one_mul {z s : ℂ} (hz : z ≠ 0) : z ^ (s - 1) * z = z ^ s := by
  conv_lhs => rhs; rw [← Complex.cpow_one z]
  rw [← Complex.cpow_add _ _ hz, sub_add_cancel]

private lemma mellin_eq_setIntegral_Ioc_of_eqOn_Ioi_zero {f g : ℝ → ℂ} {s : ℂ}
    (hzero : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) (fun _ => 0) (Ioi 1))
    (hIoc : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) g (Ioc 0 1))
    (hg : IntegrableOn g (Ioc 0 1) volume) :
    MellinConvergent f s ∧ mellin f s = ∫ t in Ioc 0 1, g t := by
  have hIoc_int := hg.congr_fun hIoc.symm measurableSet_Ioc
  have hIoi1_int : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) (Ioi 1) volume :=
    integrableOn_zero.congr_fun hzero.symm measurableSet_Ioi
  refine ⟨by unfold MellinConvergent; rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
             exact hIoc_int.union hIoi1_int, ?_⟩
  unfold mellin
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc_int hIoi1_int,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hzero,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hIoc,
    MeasureTheory.integral_zero, add_zero]

private lemma mellin_perronKernel1 {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent perronKernel1 s ∧ mellin perronKernel1 s = 1 / (s * (s + 1)) := by
  have hzero : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • perronKernel1 t) (fun _ => 0) (Ioi 1) :=
    fun t ht => by
      simp only [perronKernel1, max_eq_right (show 1 - t ≤ 0 by linarith [Set.mem_Ioi.mp ht]),
        Complex.ofReal_zero, smul_zero]
  have hIoc : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • perronKernel1 t)
      (fun t : ℝ => (t : ℂ) ^ (s - 1) - (t : ℂ) ^ s) (Ioc 0 1) := fun t ht => by
    simp only [perronKernel1, smul_eq_mul, max_eq_left (show 0 ≤ 1 - t by linarith [ht.right]),
      Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination -cpow_sub_one_mul (s := s) (Complex.ofReal_ne_zero.mpr (ne_of_gt ht.left))
  have hs1_re : -1 < (s - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hi1 := integrableOn_Ioc_zero_one_cpow hs1_re
  have hi2 := integrableOn_Ioc_zero_one_cpow (r := s) (by linarith)
  obtain ⟨hconv, hval⟩ := mellin_eq_setIntegral_Ioc_of_eqOn_Ioi_zero hzero hIoc (hi1.sub hi2)
  refine ⟨hconv, ?_⟩
  rw [hval, MeasureTheory.integral_sub hi1 hi2, integral_Ioc_zero_one_cpow hs1_re,
    integral_Ioc_zero_one_cpow (by linarith), sub_add_cancel]
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  have hs1 : s + 1 ≠ 0 := ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith)
  field_simp [hs0, hs1]; ring

private lemma mellin_perronKernel2 {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent perronKernel2 s ∧ mellin perronKernel2 s = 1 / ((s - 1) * s * (s + 1)) := by
  have hzero : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • perronKernel2 t) (fun _ => 0) (Ioi 1) :=
    fun t ht => by
      simp only [perronKernel2, max_eq_right (show 1 - t ≤ 0 by linarith [Set.mem_Ioi.mp ht]),
        zero_pow (by norm_num : 2 ≠ 0), zero_div, Complex.ofReal_zero, smul_zero]
  have hIoc : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • perronKernel2 t)
      (fun t : ℝ => (1 / 2 : ℂ) * ((t : ℂ) ^ (s - 2) - 2 * (t : ℂ) ^ (s - 1) + (t : ℂ) ^ s))
      (Ioc 0 1) := fun t ht => by
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.left)
    simp only [perronKernel2, smul_eq_mul, max_eq_left (show 0 ≤ 1 - t by linarith [ht.right]),
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hmul2 : (t : ℂ) ^ (s - 1) / (t : ℂ) = (t : ℂ) ^ (s - 2) := by
      rw [div_eq_mul_inv, ← Complex.cpow_neg_one (t : ℂ), ← Complex.cpow_add _ _ htc]; congr 1; ring
    rw [← cpow_sub_one_mul (s := s) htc, ← hmul2]; field_simp [htc]; ring
  have hs2_re : -1 < (s - 2).re := by simp only [Complex.sub_re, Complex.re_ofNat]; linarith
  have hs1_re : -1 < (s - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hi0 := integrableOn_Ioc_zero_one_cpow hs2_re
  have hi1 := integrableOn_Ioc_zero_one_cpow hs1_re
  have hi2 := integrableOn_Ioc_zero_one_cpow (r := s) (by linarith)
  have hi01 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 2) - 2 * (t : ℂ) ^ (s - 1))
      (Ioc 0 1) volume := hi0.sub (hi1.const_mul 2)
  obtain ⟨hconv, hval⟩ := mellin_eq_setIntegral_Ioc_of_eqOn_Ioi_zero hzero hIoc
    ((hi01.add hi2).const_mul (1 / 2 : ℂ))
  refine ⟨hconv, ?_⟩
  rw [hval, MeasureTheory.integral_const_mul, MeasureTheory.integral_add hi01 hi2,
    MeasureTheory.integral_sub hi0 (hi1.const_mul 2), MeasureTheory.integral_const_mul,
    integral_Ioc_zero_one_cpow hs2_re, integral_Ioc_zero_one_cpow hs1_re,
    integral_Ioc_zero_one_cpow (by linarith), show s - 2 + 1 = s - 1 by ring, sub_add_cancel]
  have hs_sub1 : s - 1 ≠ 0 := ne_zero_of_re_pos (by rw [Complex.sub_re, Complex.one_re]; linarith)
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hs1 : s + 1 ≠ 0 := ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith)
  field_simp [hs_sub1, hs0, hs1]; ring

private lemma mul_eq_vertical_integral_of_mellinInv {f : ℝ → ℂ} {x y c : ℝ} (hy : 0 < y)
    (hconv : MellinConvergent f (c : ℂ)) (hvint : Complex.VerticalIntegrable (mellin f) c volume)
    (hcont : ContinuousAt f y) :
    (x : ℂ) * f y = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (x : ℂ) * ((y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
        mellin f ((c : ℂ) + (t : ℂ) * I)) := by
  have hinv := mellinInv_mellin_eq c f hy hconv hvint hcont
  rw [← hinv]; unfold mellinInv
  rw [Complex.real_smul, ← mul_assoc, mul_comm (x : ℂ) _, mul_assoc,
    ← MeasureTheory.integral_const_mul (x : ℂ)]
  refine congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  simp only [smul_eq_mul]

private lemma perronKernel1_eq_vertical_integral {x c : ℝ} (hx : 1 ≤ x) (hc : 1 < c) {n : ℕ}
    (hn : 1 ≤ n) :
    (x : ℂ) * perronKernel1 ((n : ℝ) / x) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          ((n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvint : Complex.VerticalIntegrable (mellin perronKernel1) c volume := by
    unfold Complex.VerticalIntegrable
    rw [show (fun t : ℝ => mellin perronKernel1 ((c : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => 1 / (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1)) from
      funext fun t => (mellin_perronKernel1 (by rw [add_mul_I_re]; linarith)).right]
    refine (integrable_inv_one_add_sq.const_mul 2).mono'
      (continuous_const.div ((continuous_add_mul_I c).mul
        ((continuous_add_mul_I c).add continuous_const)) fun t => norm_ne_zero_iff.mp
        (ne_of_gt (lt_of_lt_of_le (by positivity)
          (norm_s_mul_s_add_one_ge (by rw [add_mul_I_re]; linarith))))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [norm_div, norm_one]
        simpa only [add_mul_I_im] using inv_norm_s_mul_s_add_one_le (s := (c : ℂ) + (t : ℂ) * I)
          (by rw [add_mul_I_re]; linarith))
  rw [mul_eq_vertical_integral_of_mellinInv (div_pos hn0 hx0)
    (mellin_perronKernel1 (by rw [Complex.ofReal_re]; linarith)).left hvint
    (Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_id).max continuous_const)).continuousAt]
  refine congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  have hpow := ofReal_div_cpow_neg_mul hn0 hx0 ((c : ℂ) + (t : ℂ) * I)
  simp only [Complex.ofReal_natCast] at hpow
  dsimp only
  rw [(mellin_perronKernel1 (by rw [add_mul_I_re]; linarith)).right, ← mul_assoc,
    mul_comm (x : ℂ), hpow, div_mul_div_comm, mul_one]

private lemma sq_sub_one_div_two_eq_vertical_integral {x c : ℝ} (hx : 1 ≤ x) (hc : 1 < c) :
    (((x - 1) ^ 2 / 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (1 / (((c : ℂ) + (t : ℂ) * I) - 1)) *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hvint : Complex.VerticalIntegrable (mellin perronKernel2) c volume := by
    unfold Complex.VerticalIntegrable
    rw [show (fun t : ℝ => mellin perronKernel2 ((c : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => 1 / ((((c : ℂ) + (t : ℂ) * I) - 1) * ((c : ℂ) + (t : ℂ) * I) *
          (((c : ℂ) + (t : ℂ) * I) + 1)) from
      funext fun t => (mellin_perronKernel2 (by rw [add_mul_I_re]; exact hc)).right]
    refine (integrable_inv_one_add_sq.const_mul (2 / (c - 1))).mono' ?_
      (Filter.Eventually.of_forall fun t => ?_)
    · refine (continuous_const.div ((((continuous_add_mul_I c).sub continuous_const).mul
        (continuous_add_mul_I c)).mul ((continuous_add_mul_I c).add continuous_const))
        fun t => ?_).aestronglyMeasurable
      have hne1 : (c : ℂ) + (t : ℂ) * I - 1 ≠ 0 :=
        ne_zero_of_re_pos (by rw [Complex.sub_re, add_mul_I_re, Complex.one_re]; linarith)
      rw [mul_assoc]
      exact mul_ne_zero hne1 (norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by positivity)
        (norm_s_mul_s_add_one_ge (by rw [add_mul_I_re]; linarith)))))
    · rw [norm_div, norm_one, mul_assoc, norm_mul]
      have h1 : c - 1 ≤ ‖(c : ℂ) + (t : ℂ) * I - 1‖ := by
        simpa only [add_mul_I_re] using
          sub_one_le_norm_sub_one (s := (c : ℂ) + (t : ℂ) * I) (by rw [add_mul_I_re]; exact hc)
      have h2 := norm_s_mul_s_add_one_ge (s := (c : ℂ) + (t : ℂ) * I)
        (by rw [add_mul_I_re]; linarith)
      rw [add_mul_I_im] at h2
      exact le_trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul h1 h2 (by positivity) (norm_nonneg _)))
        (le_of_eq (by
          field_simp [ne_of_gt (sub_pos.mpr hc), show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]))
  have hcont : ContinuousAt perronKernel2 (1 / x) :=
    Complex.continuous_ofReal.continuousAt.comp
      ((((continuous_const.sub continuous_id).max continuous_const).pow 2).continuousAt.div
        (continuous_const.mul continuous_id).continuousAt
        (ne_of_gt (mul_pos two_pos (div_pos zero_lt_one hx0))))
  have hlhs : (x : ℂ) * perronKernel2 (1 / x) = (((x - 1) ^ 2 / 2 : ℝ) : ℂ) := by
    unfold perronKernel2
    rw [max_eq_left (show 0 ≤ 1 - 1 / x by linarith [div_le_one_of_le₀ hx (le_of_lt hx0)]),
      ← Complex.ofReal_mul]
    congr 1; field_simp [ne_of_gt hx0]
  rw [← hlhs, mul_eq_vertical_integral_of_mellinInv (div_pos zero_lt_one hx0)
    (mellin_perronKernel2 (by rw [Complex.ofReal_re]; exact hc)).left hvint hcont]
  refine congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  have hpow := ofReal_div_cpow_neg_mul zero_lt_one hx0 ((c : ℂ) + (t : ℂ) * I)
  rw [Complex.ofReal_one, Complex.one_cpow, div_one] at hpow
  dsimp only
  rw [(mellin_perronKernel2 (by rw [add_mul_I_re]; exact hc)).right, ← mul_assoc,
    mul_comm (x : ℂ), hpow, mul_assoc, div_mul_div_comm, one_mul, mul_one_div]

private lemma norm_perronKernel_vertical_le {x c : ℝ} (hx0 : 0 < x) (hc : (1 / 2 : ℝ) ≤ c)
    (t : ℝ) :
    ‖(x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) /
        (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1))‖ ≤
      2 * x ^ (c + 1) * (1 + t ^ 2)⁻¹ := by
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.add_re, add_mul_I_re,
    Complex.one_re, div_eq_mul_one_div]
  have hinv := inv_norm_s_mul_s_add_one_le (s := (c : ℂ) + (t : ℂ) * I)
    (by rw [add_mul_I_re]; exact hc)
  rw [add_mul_I_im] at hinv
  simpa only [mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg (le_of_lt hx0) (c + 1))

private lemma continuous_perronKernel_vertical {x c : ℝ} (hx0 : 0 < x) (hc : (1 / 2 : ℝ) ≤ c) :
    Continuous fun t : ℝ => (x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) /
      (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1)) := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx0)
  have hlin := continuous_add_mul_I c
  have hnum : Continuous fun t : ℝ => (x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) :=
    (Complex.continuous_exp.comp (continuous_const.mul (hlin.add continuous_const))).congr
      fun t => (Complex.cpow_def_of_ne_zero hxc _).symm
  exact hnum.div (hlin.mul (hlin.add continuous_const)) fun t => norm_ne_zero_iff.mp (ne_of_gt
    (lt_of_lt_of_le (by positivity)
      (norm_s_mul_s_add_one_ge (by rw [add_mul_I_re]; exact hc))))

private lemma continuous_neg_logDeriv_zetaOne_vertical {c : ℝ} (hc : 1 ≤ c) :
    Continuous fun t : ℝ =>
      -deriv zetaOne ((c : ℂ) + (t : ℂ) * I) / zetaOne ((c : ℂ) + (t : ℂ) * I) :=
  (DirichletCharacter.continuousOn_neg_logDeriv_LFunctionTrivChar₁ 1).comp_continuous
    (continuous_add_mul_I c) fun t => Or.inr (by
      simpa only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
        using riemannZeta_ne_zero_of_one_le_re (by rw [add_mul_I_re]; exact hc))

private lemma norm_vonMangoldt_term_vertical_eq (c : ℝ) (n : ℕ) (t : ℝ) :
    ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((c : ℂ) + (t : ℂ) * I) n‖ =
      ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖ := by
  by_cases hn : n = 0
  · simp only [hn, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      add_mul_I_re, Complex.ofReal_re]

private lemma integrable_vonMangoldt_term_mul_perronKernel {x c : ℝ} (hx0 : 0 < x) (hc : 1 < c)
    (n : ℕ) :
    Integrable (fun t : ℝ => LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      ((c : ℂ) + (t : ℂ) * I) n * ((x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) /
        (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1)))) volume := by
  let s : ℝ → ℂ := fun t => (c : ℂ) + (t : ℂ) * I
  let K : ℝ → ℂ := fun t => (x : ℂ) ^ (s t + 1) / (s t * (s t + 1))
  let Λc : ℕ → ℂ := fun k => (ArithmeticFunction.vonMangoldt k : ℂ)
  refine ((integrable_inv_one_add_sq.const_mul (2 * x ^ (c + 1))).const_mul
    ‖LSeries.term Λc (c : ℂ) n‖).mono' ?_ (Filter.Eventually.of_forall fun t => by
      rw [norm_mul, norm_vonMangoldt_term_vertical_eq]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (norm_perronKernel_vertical_le hx0 (by linarith) t)
          (norm_nonneg _))
  by_cases hn : n = 0
  · have h0 : (fun t : ℝ => LSeries.term Λc (s t) n * K t) = fun _ => 0 :=
      funext fun _ => by simp only [hn, LSeries.term_zero, zero_mul]
    rw [h0]; exact aestronglyMeasurable_const
  · have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpow : Continuous fun t : ℝ => (n : ℂ) ^ s t :=
      (Complex.continuous_exp.comp (continuous_const.mul (continuous_add_mul_I c))).congr
        fun t => (Complex.cpow_def_of_ne_zero hnc _).symm
    have heq : (fun t : ℝ => LSeries.term Λc (s t) n * K t) =
        fun t => (Λc n / (n : ℂ) ^ s t) * K t :=
      funext fun t => by rw [LSeries.term_of_ne_zero hn]
    rw [heq]
    exact ((continuous_const.div hpow fun t => by
      rw [Complex.cpow_def_of_ne_zero hnc]; exact Complex.exp_ne_zero _).mul
      (continuous_perronKernel_vertical hx0 (by linarith))).aestronglyMeasurable

private lemma chebyshevPsi1_eq_vertical_integral {x c : ℝ} (hx : 1 ≤ x) (hc : 1 < c) :
    (chebyshevPsi1 x : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (-deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
          riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
        ((x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) /
          (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let s : ℝ → ℂ := fun t => (c : ℂ) + (t : ℂ) * I
  let K : ℝ → ℂ := fun t => (x : ℂ) ^ (s t + 1) / (s t * (s t + 1))
  let Λc : ℕ → ℂ := fun k => (ArithmeticFunction.vonMangoldt k : ℂ)
  let F : ℕ → ℝ → ℂ := fun n t => LSeries.term Λc (s t) n * K t
  have hF_int : ∀ n, Integrable (F n) volume :=
    integrable_vonMangoldt_term_mul_perronKernel hx0 hc
  have hF_summable : Summable fun n => ∫ t : ℝ, ‖F n t‖ := by
    have hbase := (ArithmeticFunction.LSeriesSummable_vonMangoldt
      (by rw [Complex.ofReal_re]; exact hc)).norm.mul_right
      (∫ t : ℝ, 2 * x ^ (c + 1) * (1 + t ^ 2)⁻¹)
    refine Summable.of_nonneg_of_le (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) hbase
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono (hF_int n).norm
      ((integrable_inv_one_add_sq.const_mul (2 * x ^ (c + 1))).const_mul _) fun t => ?_
    dsimp only [F]; rw [norm_mul, norm_vonMangoldt_term_vertical_eq]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (norm_perronKernel_vertical_le hx0 (by linarith) t) (norm_nonneg _)
  have hterm_val : ∀ n, ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F n t =
      Λc n * ((x : ℂ) * perronKernel1 ((n : ℝ) / x)) := fun n => by
    by_cases hn : n = 0
    · simp only [hn, F, Λc, LSeries.term_zero, zero_mul, MeasureTheory.integral_zero, mul_zero,
        ArithmeticFunction.map_zero, Complex.ofReal_zero]
    · rw [perronKernel1_eq_vertical_integral hx hc (Nat.pos_of_ne_zero hn)]
      have hF_eq : F n = fun t => Λc n * ((x : ℂ) ^ (s t + 1) /
          ((n : ℂ) ^ s t * (s t * (s t + 1)))) := funext fun t => by
        dsimp only [F, K]; rw [LSeries.term_of_ne_zero hn, div_mul_div_comm, mul_div_assoc]
      rw [hF_eq, MeasureTheory.integral_const_mul]; ring
  have hsum_lhs : ∑' n, ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F n t =
      (chebyshevPsi1 x : ℂ) := by
    rw [show (fun n => ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F n t) = _ from
        funext hterm_val, tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊)]
    · unfold chebyshevPsi1; rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_le : (n : ℝ) ≤ x :=
        (Nat.le_floor_iff (le_of_lt hx0)).mp (Finset.mem_Ioc.mp hn).right
      unfold perronKernel1
      rw [max_eq_left (show 0 ≤ 1 - (n : ℝ) / x by linarith [(div_le_one hx0).mpr hn_le]),
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1; field_simp [ne_of_gt hx0]
    · intro n hn; simp only [Finset.mem_Ioc, not_and_or, not_le] at hn
      rcases hn with hn0 | hngt
      · simp only [show n = 0 by omega, Λc, ArithmeticFunction.map_zero, Complex.ofReal_zero,
          zero_mul]
      · have hxlt : x < (n : ℝ) := (Nat.floor_lt (le_of_lt hx0)).mp hngt
        simp only [perronKernel1, max_eq_right (show 1 - (n : ℝ) / x ≤ 0 by
          linarith [(one_lt_div hx0).mpr hxlt]), Complex.ofReal_zero, mul_zero]
  rw [← hsum_lhs, tsum_mul_left,
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_summable]
  refine congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  dsimp only [F]; rw [tsum_mul_right]
  exact congrArg (· * K t)
    (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (by rw [add_mul_I_re]; exact hc))

private lemma chebyshevPsi1_sub_eq_vertical_integral_zetaOne {x c : ℝ} (hx : 1 ≤ x) (hc : 1 < c) :
    ((chebyshevPsi1 x - (x - 1) ^ 2 / 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I) := by
  let s : ℝ → ℂ := fun t => (c : ℂ) + (t : ℂ) * I
  have hs_ne1 : ∀ t, s t ≠ 1 := fun t h => by
    have := congrArg Complex.re h; rw [add_mul_I_re, Complex.one_re] at this; linarith
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let K : ℝ → ℂ := fun t => (x : ℂ) ^ (s t + 1) / (s t * (s t + 1))
  have hinv_cont : Continuous fun t => (1 : ℂ) / (s t - 1) :=
    continuous_const.div ((continuous_add_mul_I c).sub continuous_const) fun t =>
      sub_ne_zero.mpr (hs_ne1 t)
  have hint_main : Integrable (fun t =>
      (-deriv riemannZeta (s t) / riemannZeta (s t)) * K t) volume := by
    let Λc : ℕ → ℂ := fun k => (ArithmeticFunction.vonMangoldt k : ℂ)
    let M : ℝ := ∑' n, ‖LSeries.term Λc (c : ℂ) n‖
    refine (integrable_inv_one_add_sq.const_mul (M * (2 * x ^ (c + 1)))).mono' ?_
      (Filter.Eventually.of_forall fun t => ?_)
    · have hEq : (fun t => (-deriv riemannZeta (s t) / riemannZeta (s t)) * K t) =
          fun t => (-deriv zetaOne (s t) / zetaOne (s t) + 1 / (s t - 1)) * K t :=
        funext fun t => by
          have h := neg_logDeriv_zetaOne_eq (hs_ne1 t)
            (riemannZeta_ne_zero_of_one_le_re (by rw [add_mul_I_re]; linarith))
          exact congrArg (· * K t) (by linear_combination -h)
      rw [hEq]
      exact (((continuous_neg_logDeriv_zetaOne_vertical (le_of_lt hc)).add hinv_cont).mul
        (continuous_perronKernel_vertical hx0 (by linarith))).aestronglyMeasurable
    · rw [norm_mul, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
        (by rw [add_mul_I_re]; exact hc)]
      have hL_le : ‖LSeries Λc (s t)‖ ≤ M :=
        le_trans (norm_tsum_le_tsum_norm (ArithmeticFunction.LSeriesSummable_vonMangoldt
          (by rw [add_mul_I_re]; exact hc)).norm)
          (le_of_eq (tsum_congr fun n => norm_vonMangoldt_term_vertical_eq c n t))
      simpa only [mul_assoc] using mul_le_mul hL_le
        (norm_perronKernel_vertical_le hx0 (by linarith) t) (norm_nonneg _)
        (tsum_nonneg fun _ => norm_nonneg _)
  have hint_pole : Integrable (fun t => (1 / (s t - 1)) * K t) volume := by
    refine (integrable_inv_one_add_sq.const_mul ((1 / (c - 1)) * (2 * x ^ (c + 1)))).mono'
      (hinv_cont.mul (continuous_perronKernel_vertical hx0 (by linarith))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_div, norm_one]
    have h1 : c - 1 ≤ ‖s t - 1‖ := by
      simpa only [s, add_mul_I_re] using
        sub_one_le_norm_sub_one (s := s t) (by rw [add_mul_I_re]; exact hc)
    simpa only [mul_assoc] using mul_le_mul (div_le_div_of_nonneg_left zero_le_one
      (sub_pos.mpr hc) h1) (norm_perronKernel_vertical_le hx0 (by linarith) t) (norm_nonneg _)
      (by positivity)
  rw [Complex.ofReal_sub, chebyshevPsi1_eq_vertical_integral hx hc,
    sq_sub_one_div_two_eq_vertical_integral hx hc, ← mul_sub,
    ← MeasureTheory.integral_sub hint_main hint_pole]
  refine congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  dsimp only [perronIntegrand, K]
  rw [neg_logDeriv_zetaOne_eq (hs_ne1 t)
    (riemannZeta_ne_zero_of_one_le_re (by rw [add_mul_I_re]; linarith))]
  ring

/-- **Exact Smoothed Perron/Mellin Representation for `ψ₁(x)`**: for all `x ≥ 1` and `c > 1`,
`chebyshevPsi1 x - (x - 1) ^ 2 / 2` equals the vertical line integral of
`(-ζ'/ζ(s) - 1/(s - 1)) * x^(s + 1) / (s * (s + 1))` on `Re(s) = c`. -/
public theorem chebyshevPsi1_sub_eq_vertical_integral {x c : ℝ} (hx : 1 ≤ x) (hc : 1 < c) :
    ((chebyshevPsi1 x - (x - 1) ^ 2 / 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (-deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
            riemannZeta ((c : ℂ) + (t : ℂ) * I) - 1 / (((c : ℂ) + (t : ℂ) * I) - 1)) *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
  rw [chebyshevPsi1_sub_eq_vertical_integral_zetaOne hx hc]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hsne : (c : ℂ) + (t : ℂ) * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [add_mul_I_re, Complex.one_re] at this; linarith
  dsimp only [perronIntegrand]
  rw [neg_logDeriv_zetaOne_eq hsne
    (riemannZeta_ne_zero_of_one_le_re (by rw [add_mul_I_re]; linarith))]

/-! ### 4. Rectangle Contour Shift for `ψ₁(x)` -/

private lemma poly_mul_exp_neg_le {k : ℕ} (hk : 1 ≤ k) {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    u ^ k * Real.exp (-a * u) ≤ ((k : ℝ) / a) ^ k := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set y : ℝ := a * u / (k : ℝ)
  have hy0 : 0 ≤ y := div_nonneg (mul_nonneg (le_of_lt ha) hu) (le_of_lt hk0)
  have hy_exp : y ≤ Real.exp y := le_trans (by linarith) (Real.add_one_le_exp y)
  have hpow : y ^ k ≤ Real.exp (a * u) := by
    calc y ^ k ≤ (Real.exp y) ^ k := pow_le_pow_left₀ hy0 hy_exp k
      _ = Real.exp ((k : ℝ) * y) := (Real.exp_natCast_mul k y).symm
      _ = Real.exp (a * u) := by congr 1; dsimp only [y]; field_simp [ne_of_gt hk0]
  have hu_eq : u ^ k = ((k : ℝ) / a) ^ k * y ^ k := by
    rw [← mul_pow]; congr 1; dsimp only [y]; field_simp [ne_of_gt ha, ne_of_gt hk0]
  calc u ^ k * Real.exp (-a * u)
      = ((k : ℝ) / a) ^ k * (y ^ k * Real.exp (-a * u)) := by rw [hu_eq]; ring
    _ ≤ ((k : ℝ) / a) ^ k * (Real.exp (a * u) * Real.exp (-a * u)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos _))) (by positivity)
    _ = ((k : ℝ) / a) ^ k := by
        rw [← Real.exp_add, show a * u + -a * u = 0 by ring, Real.exp_zero, mul_one]

private lemma norm_neg_logDeriv_zetaOne_le_of_re_gt_one {η M₀ : ℝ} (hη : 0 < η)
    (hbd₀ : ∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 2 → |s.im| ≤ 3 →
      ‖-deriv zetaOne s / zetaOne s‖ ≤ M₀) {s : ℂ} (h1 : 1 < s.re) (h2 : s.re ≤ 2) :
    ‖-deriv zetaOne s / zetaOne s‖ ≤ 2 / (s.re - 1) + M₀ := by
  have hne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at h1; linarith
  rw [neg_logDeriv_zetaOne_eq hne1 (riemannZeta_ne_zero_of_one_le_re (le_of_lt h1))]
  have h1_le : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 / (s.re - 1) := by
    rw [norm_div, norm_one]
    exact div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr h1) (sub_one_le_norm_sub_one h1)
  have hbd := norm_neg_logDeriv_riemannZeta_le_of_re_gt_one
    (neg_logDeriv_zetaOne_real_le_of_box hη hbd₀) h1 h2
  have htri := norm_sub_le (-deriv riemannZeta s / riemannZeta s) (1 / (s - 1))
  linarith [show 1 / (s.re - 1) + 1 / (s.re - 1) = 2 / (s.re - 1) by ring]

private lemma exists_unified_logDeriv_zetaOne_bound :
    ∃ η C : ℝ, 0 < η ∧ η ≤ min (1 / 2) logPowNineZeroFreeConst ∧ 0 < C ∧
      (∀ s : ℂ, 1 - η / (Real.log (max 3 |s.im|)) ^ 9 ≤ s.re → s.re ≤ 2 → zetaOne s ≠ 0) ∧
      (∀ s : ℂ, 1 - η / (Real.log (max 3 |s.im|)) ^ 9 ≤ s.re → s.re ≤ 2 →
        ‖-deriv zetaOne s / zetaOne s‖ ≤ C * (Real.log (max 3 |s.im|)) ^ 9) ∧
      (∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
        ‖-deriv zetaOne s / zetaOne s‖ ≤ 2 / (s.re - 1) + C) := by
  obtain ⟨η, M₀, hη0, hη_le, hM₀_nn, hnz₀, hbd₀⟩ := exists_compact_box_logDeriv_zetaOne_bound
  obtain ⟨C₁, _, hbd₁⟩ := norm_neg_logDeriv_riemannZeta_le_of_log_pow_nine
  have hlog3_pow : (1 : ℝ) ≤ (Real.log 3) ^ 9 := one_le_pow₀ (le_of_lt log_three_gt_one)
  have hη_zf : η ≤ logPowNineZeroFreeConst :=
    le_trans (le_trans hη_le (min_le_right _ _))
      (div_le_self (le_of_lt logPowNineZeroFreeConst_pos) hlog3_pow)
  have hη_div3 : η / (Real.log 3) ^ 9 ≤ η := div_le_self (le_of_lt hη0) hlog3_pow
  set C : ℝ := max (M₀ + 1) (C₁ + 1)
  have hC0 : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hgt3 : ∀ {s : ℂ}, 3 < |s.im| → 1 - η / (Real.log (max 3 |s.im|)) ^ 9 ≤ s.re →
      s ≠ 1 ∧ 1 - logPowNineZeroFreeConst / (Real.log |s.im|) ^ 9 ≤ s.re ∧ 1 < Real.log |s.im| := by
    intro s him hlo
    rw [max_eq_right (le_of_lt him)] at hlo
    have hL1 : 1 < Real.log |s.im| :=
      lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) (le_of_lt him))
    refine ⟨fun h => by rw [h, Complex.one_im, abs_zero] at him; linarith, ?_, hL1⟩
    have := div_le_div_of_nonneg_right hη_zf (le_of_lt (pow_pos (lt_trans zero_lt_one hL1) 9))
    linarith
  refine ⟨η, C, hη0, le_min (le_trans hη_le (min_le_left _ _)) hη_zf, hC0, ?_, ?_, ?_⟩
  · intro s hlo hhi
    by_cases him : |s.im| ≤ 3
    · rw [max_eq_left him] at hlo; exact hnz₀ s (by linarith) hhi him
    · push Not at him
      obtain ⟨hne1, hlo', _⟩ := hgt3 him hlo
      rw [zetaOne_apply_of_ne_one hne1]
      exact mul_ne_zero (sub_ne_zero.mpr hne1)
        (riemannZeta_ne_zero_of_log_pow_nine_region (le_of_lt him) hlo').left
  · intro s hlo hhi
    by_cases him : |s.im| ≤ 3
    · rw [max_eq_left him] at hlo ⊢
      exact le_trans (le_trans (hbd₀ s (by linarith) hhi him)
        (le_trans (by linarith) (le_max_left _ _)))
        (le_mul_of_one_le_right (le_of_lt hC0) hlog3_pow)
    · push Not at him
      obtain ⟨hne1, hlo', hL1⟩ := hgt3 him hlo
      rw [max_eq_right (le_of_lt him),
        neg_logDeriv_zetaOne_eq hne1
          (riemannZeta_ne_zero_of_log_pow_nine_region (le_of_lt him) hlo').left]
      have h1_le : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
        rw [norm_div, norm_one]
        have him_le := Complex.abs_im_le_norm (s - 1)
        rw [Complex.sub_im, Complex.one_im, sub_zero] at him_le
        exact div_le_one_of_le₀ (by linarith) (norm_nonneg _)
      have hbd := hbd₁ s (le_of_lt him) hlo' hhi
      have hpow1 : 1 ≤ (Real.log |s.im|) ^ 9 := one_le_pow₀ (le_of_lt hL1)
      have htri := norm_sub_le (-deriv riemannZeta s / riemannZeta s) (1 / (s - 1))
      have hC1 : C₁ + 1 ≤ C := le_max_right _ _
      nlinarith
  · intro s h1 h2
    have hbd := norm_neg_logDeriv_zetaOne_le_of_re_gt_one hη0 hbd₀ h1 h2
    have hM0C : M₀ ≤ C := le_trans (by linarith) (le_max_left _ _)
    linarith

private lemma integral_compl_Ioc_inv_one_add_sq_le {T : ℝ} (hT : 0 < T) :
    ∫ t in (Ioc (-T) T)ᶜ, (1 + t ^ 2)⁻¹ ≤ 2 / T := by
  have hcompl : (Ioc (-T) T)ᶜ = Iic (-T) ∪ Ioi T := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, not_and_or,
      not_lt, not_le]
  have hdisj : Disjoint (Iic (-T)) (Ioi T) :=
    disjoint_left.mpr fun t h1 h2 => by simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith
  have hioi : ∫ t in Ioi T, (1 + t ^ 2)⁻¹ ≤ 1 / T := by
    have hle : ∫ t in Ioi T, (1 + t ^ 2)⁻¹ ≤ ∫ t in Ioi T, t ^ (-2 : ℝ) := by
      refine MeasureTheory.setIntegral_mono_on integrable_inv_one_add_sq.integrableOn
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT) measurableSet_Ioi
        fun t ht => ?_
      have ht0 : 0 < t := lt_trans hT ht
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt ht0),
        Real.rpow_natCast]
      exact inv_anti₀ (pow_pos ht0 2) (by linarith)
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT,
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one] at hle
    linarith [show -T⁻¹ / -1 = 1 / T by ring]
  have hiic : ∫ t in Iic (-T), (1 + t ^ 2)⁻¹ = ∫ t in Ioi T, (1 + t ^ 2)⁻¹ := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio]
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioi T = Iio (-T) := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; exact lt_neg
    have hmp := (MeasureTheory.Measure.measurePreserving_neg
      (volume : Measure ℝ)).setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t : ℝ => (1 + t ^ 2)⁻¹) (Ioi T)
    change ∫ t in (fun x : ℝ => -x) ⁻¹' Ioi T, (1 + (-t) ^ 2)⁻¹ = _ at hmp
    rw [hpre] at hmp; simpa only [neg_sq] using hmp
  rw [hcompl, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    integrable_inv_one_add_sq.integrableOn integrable_inv_one_add_sq.integrableOn, hiic]
  linarith [show 1 / T + 1 / T = 2 / T by ring]

private lemma log_max_three_pow_le {y T η : ℝ} (hη0 : 0 < η) (hT : 3 ≤ T) (hy : |y| ≤ T) :
    (Real.log (max 3 |y|)) ^ 9 ≤ (Real.log T) ^ 9 ∧
      η / (Real.log T) ^ 9 ≤ η / (Real.log (max 3 |y|)) ^ 9 := by
  have hlog_pos : 0 < Real.log (max 3 |y|) :=
    lt_of_lt_of_le (lt_trans zero_lt_one log_three_gt_one)
      (Real.log_le_log (by norm_num) (le_max_left 3 |y|))
  have hpow_le : (Real.log (max 3 |y|)) ^ 9 ≤ (Real.log T) ^ 9 :=
    pow_le_pow_left₀ (le_of_lt hlog_pos)
      (Real.log_le_log (by positivity) (max_le hT hy)) 9
  exact ⟨hpow_le, div_le_div_of_nonneg_left (le_of_lt hη0) (pow_pos hlog_pos 9) hpow_le⟩

private lemma poly_mul_exp_neg_split_le {k : ℕ} (hk : 1 ≤ k) {a b η u : ℝ} (ha : 0 < a)
    (hb : η / 2 ≤ b) (hu : 0 ≤ u) :
    u ^ k * Real.exp (-(a + b) * u) ≤ ((k : ℝ) / a) ^ k * Real.exp (-(η / 2) * u) := by
  rw [show -(a + b) * u = -a * u + -b * u by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_mul (poly_mul_exp_neg_le hk ha hu)
    (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt (Real.exp_pos _)) (by positivity)

private lemma norm_setIntegral_le_mul_integral_inv_one_add_sq {g : ℝ → ℂ} {s : Set ℝ} {M : ℝ}
    (hs : MeasurableSet s) (hg : IntegrableOn g s volume)
    (hdom : ∀ t ∈ s, ‖g t‖ ≤ M * (1 + t ^ 2)⁻¹) :
    ‖∫ t in s, g t‖ ≤ M * ∫ t in s, (1 + t ^ 2)⁻¹ := by
  rw [← MeasureTheory.integral_const_mul]
  exact le_trans (MeasureTheory.norm_integral_le_integral_norm _)
    (MeasureTheory.setIntegral_mono_on hg.norm
      (integrable_inv_one_add_sq.const_mul M).integrableOn hs hdom)

private lemma norm_perronIntegrand_le {x w : ℝ} (hx0 : 0 < x) (hw : (1 / 2 : ℝ) ≤ w) (t : ℝ) :
    ‖perronIntegrand x ((w : ℂ) + (t : ℂ) * I)‖ ≤
      ‖-deriv zetaOne ((w : ℂ) + (t : ℂ) * I) / zetaOne ((w : ℂ) + (t : ℂ) * I)‖ *
        (2 * x ^ (w + 1) * (1 + t ^ 2)⁻¹) := by
  unfold perronIntegrand; rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_perronKernel_vertical_le hx0 hw t) (norm_nonneg _)

private lemma norm_perronIntegrand_vertical_le_dom {x c C : ℝ} (hx0 : 0 < x)
    (hc1 : 1 < c) (hc2 : c ≤ 2)
    (hbd_gt1 : ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      ‖-deriv zetaOne s / zetaOne s‖ ≤ 2 / (s.re - 1) + C) (t : ℝ) :
    ‖perronIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      ((2 / (c - 1) + C) * (2 * x ^ (c + 1))) * (1 + t ^ 2)⁻¹ := by
  have hz_le := hbd_gt1 ((c : ℂ) + (t : ℂ) * I) (by rw [add_mul_I_re]; exact hc1)
    (by rw [add_mul_I_re]; exact hc2)
  rw [add_mul_I_re] at hz_le
  calc ‖perronIntegrand x ((c : ℂ) + (t : ℂ) * I)‖
      ≤ (2 / (c - 1) + C) * (2 * x ^ (c + 1) * (1 + t ^ 2)⁻¹) :=
        le_trans (norm_perronIntegrand_le hx0 (by linarith) t)
          (mul_le_mul_of_nonneg_right hz_le (by positivity))
    _ = ((2 / (c - 1) + C) * (2 * x ^ (c + 1))) * (1 + t ^ 2)⁻¹ := by ring

private lemma integrable_perronIntegrand_vertical {x c C : ℝ} (hx0 : 0 < x)
    (hc1 : 1 < c) (hc2 : c ≤ 2)
    (hbd_gt1 : ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      ‖-deriv zetaOne s / zetaOne s‖ ≤ 2 / (s.re - 1) + C) :
    Integrable (fun t : ℝ => perronIntegrand x ((c : ℂ) + (t : ℂ) * I)) volume :=
  (integrable_inv_one_add_sq.const_mul _).mono'
    ((continuous_neg_logDeriv_zetaOne_vertical (le_of_lt hc1)).mul
      (continuous_perronKernel_vertical hx0 (by linarith))).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_perronIntegrand_vertical_le_dom hx0 hc1 hc2 hbd_gt1))

private lemma differentiableOn_perronIntegrand {x σ c T η : ℝ} (hx : 0 < x)
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hT : 3 ≤ T)
    (hσ : σ = 1 - η / (Real.log T) ^ 9) (hσc : σ ≤ c) (hc : c ≤ 2)
    (hnz : ∀ s : ℂ, 1 - η / (Real.log (max 3 |s.im|)) ^ 9 ≤ s.re → s.re ≤ 2 → zetaOne s ≠ 0) :
    DifferentiableOn ℂ (perronIntegrand x) (Set.uIcc σ c ×ℂ Set.uIcc (-T) T) := by
  have hlogT_pow : 1 ≤ (Real.log T) ^ 9 := one_le_pow₀ (le_of_lt (lt_of_lt_of_le log_three_gt_one
    (Real.log_le_log (by norm_num) hT)))
  have hσ_ge_half : (1 / 2 : ℝ) ≤ σ := by
    rw [hσ]; linarith [div_le_self (le_of_lt hη0) hlogT_pow]
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  intro s hs
  have h1 := hs.left; rw [Set.uIcc_of_le hσc] at h1
  have h2 := hs.right; rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at h2
  have hdiv_le := (log_max_three_pow_le hη0 hT (abs_le.mpr h2)).right
  have hzs : zetaOne s ≠ 0 := hnz s (by linarith [h1.left]) (by linarith [h1.right])
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by linarith [h1.left])
  have hs1 : s + 1 ≠ 0 :=
    ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith [h1.left])
  have hd_pow : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1)) s := by
    rw [show (fun z : ℂ => (x : ℂ) ^ (z + 1)) =
      fun z : ℂ => Complex.exp (Complex.log (x : ℂ) * (z + 1)) from
      funext fun z => Complex.cpow_def_of_ne_zero hxc (z + 1)]
    exact Complex.differentiableAt_exp.comp s
      ((differentiableAt_const _).mul (differentiableAt_id.add (differentiableAt_const _)))
  exact ((((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).deriv.differentiableAt.neg.div
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableAt hzs).mul
    (hd_pow.div (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const _)))
      (mul_ne_zero hs0 hs1)))).differentiableWithinAt

private lemma norm_perronIntegrand_tail_le {x c u η C : ℝ} (hx0 : 0 < x)
    (hη_half : η ≤ 1 / 2) (hC0 : 0 < C) (hu_ge2 : 2 ≤ u) (hu10 : u ^ 10 = Real.log x)
    (hc_eq : c = 1 + 1 / Real.log x) (hx_c1 : x ^ (c + 1) = Real.exp 1 * x ^ 2)
    (hc1 : 1 < c) (hc2 : c ≤ 2)
    (hbd_gt1 : ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      ‖-deriv zetaOne s / zetaOne s‖ ≤ 2 / (s.re - 1) + C) :
    ‖∫ t in (Ioc (-Real.exp u) (Real.exp u))ᶜ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (4 * Real.exp 1 * (2 + C) * (20 : ℝ) ^ 10) * x ^ 2 * Real.exp (-(η / 2) * u) := by
  have hlogx0 : 0 < Real.log x := by rw [← hu10]; positivity
  have hcoeff : 2 / (c - 1) + C ≤ (2 + C) * u ^ 10 := by
    have h1 : 2 / (c - 1) = 2 * Real.log x := by rw [hc_eq]; field_simp [ne_of_gt hlogx0]; ring
    rw [h1, ← hu10]; nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ u) (n := 10)]
  have h1 := norm_setIntegral_le_mul_integral_inv_one_add_sq
    (s := (Ioc (-Real.exp u) (Real.exp u))ᶜ) measurableSet_Ioc.compl
    (integrable_perronIntegrand_vertical hx0 hc1 hc2 hbd_gt1).integrableOn
    (fun t _ => norm_perronIntegrand_vertical_le_dom hx0 hc1 hc2 hbd_gt1 t)
  have h2 : ∫ t in (Ioc (-Real.exp u) (Real.exp u))ᶜ, (1 + t ^ 2)⁻¹ ≤ 2 * Real.exp (-u) := by
    simpa only [Real.exp_neg, div_eq_mul_inv] using
      integral_compl_Ioc_inv_one_add_sq_le (Real.exp_pos u)
  have hu10_exp : u ^ 10 * Real.exp (-u) ≤ (20 : ℝ) ^ 10 * Real.exp (-(η / 2) * u) := by
    have := poly_mul_exp_neg_split_le (k := 10) (a := 1 / 2) (b := 1 / 2) (η := η) (u := u)
      (by norm_num) (by norm_num) (by linarith) (by linarith)
    rw [show -(1 / 2 + 1 / 2 : ℝ) * u = -u by ring,
      show ((10 : ℕ) : ℝ) / (1 / 2 : ℝ) = 20 by norm_num] at this
    exact this
  calc ‖∫ t in (Ioc (-Real.exp u) (Real.exp u))ᶜ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I)‖
      ≤ ((2 + C) * u ^ 10 * (2 * (Real.exp 1 * x ^ 2))) * (2 * Real.exp (-u)) := by
        refine le_trans h1 (mul_le_mul ?_ h2
          (MeasureTheory.integral_nonneg fun _ => by positivity) (by positivity))
        rw [hx_c1]; exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = 4 * Real.exp 1 * (2 + C) * x ^ 2 * (u ^ 10 * Real.exp (-u)) := by ring
    _ ≤ 4 * Real.exp 1 * (2 + C) * x ^ 2 * ((20 : ℝ) ^ 10 * Real.exp (-(η / 2) * u)) :=
        mul_le_mul_of_nonneg_left hu10_exp (by positivity)
    _ = (4 * Real.exp 1 * (2 + C) * (20 : ℝ) ^ 10) * x ^ 2 * Real.exp (-(η / 2) * u) := by ring

private lemma norm_perronIntegrand_horiz_le {x σ c u η C sgn : ℝ} (hx1 : 1 ≤ x)
    (hη_half : η ≤ 1 / 2) (hC0 : 0 < C) (hu_ge2 : 2 ≤ u) (hσ_half : (1 / 2 : ℝ) ≤ σ)
    (hσ_eq : σ = 1 - η / u ^ 9) (hσc : σ < c) (hc2 : c ≤ 2)
    (hx_c1 : x ^ (c + 1) = Real.exp 1 * x ^ 2) (hsgn : |sgn| = Real.exp u)
    (hbd_zf : ∀ s : ℂ, 1 - η / (Real.log (max 3 |s.im|)) ^ 9 ≤ s.re → s.re ≤ 2 →
      ‖-deriv zetaOne s / zetaOne s‖ ≤ C * (Real.log (max 3 |s.im|)) ^ 9) :
    ‖∫ w in σ..c, perronIntegrand x ((w : ℂ) + (sgn : ℂ) * I)‖ ≤
      (4 * Real.exp 1 * C * (9 : ℝ) ^ 9) * x ^ 2 * Real.exp (-(η / 2) * u) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hT_ge3 : 3 ≤ Real.exp u :=
    le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_le_exp.mpr hu_ge2)
  have hbound : ∀ w ∈ Set.uIoc σ c, ‖perronIntegrand x ((w : ℂ) + (sgn : ℂ) * I)‖ ≤
      2 * Real.exp 1 * C * x ^ 2 * (u ^ 9 * Real.exp (-2 * u)) := fun w hw => by
    rw [Set.uIoc_of_le (le_of_lt hσc)] at hw
    have hmax : max (3 : ℝ) |((w : ℂ) + (sgn : ℂ) * I).im| = Real.exp u := by
      rw [add_mul_I_im, hsgn]; exact max_eq_right hT_ge3
    have hz := hbd_zf ((w : ℂ) + (sgn : ℂ) * I)
      (by rw [add_mul_I_re, hmax, Real.log_exp]; rw [hσ_eq] at hw; exact le_of_lt hw.left)
      (by rw [add_mul_I_re]; linarith [hw.right])
    rw [hmax, Real.log_exp] at hz
    have hxw : x ^ (w + 1) ≤ Real.exp 1 * x ^ 2 := by
      rw [← hx_c1]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hw.right])
    have hinv_t : (1 + sgn ^ 2)⁻¹ ≤ Real.exp (-2 * u) := by
      have hsq : sgn ^ 2 = Real.exp (2 * u) := by
        rw [← sq_abs, hsgn, ← Real.exp_natCast_mul, Nat.cast_ofNat]
      rw [hsq, show (-2 : ℝ) * u = -(2 * u) by ring, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) (by linarith)
    calc ‖perronIntegrand x ((w : ℂ) + (sgn : ℂ) * I)‖
        ≤ (C * u ^ 9) * (2 * x ^ (w + 1) * (1 + sgn ^ 2)⁻¹) :=
          le_trans (norm_perronIntegrand_le hx0 (by linarith [hw.left]) sgn)
            (mul_le_mul_of_nonneg_right hz (by positivity))
      _ ≤ (C * u ^ 9) * (2 * (Real.exp 1 * x ^ 2) * Real.exp (-2 * u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hxw (by norm_num))
            hinv_t (by positivity) (by positivity)) (by positivity)
      _ = 2 * Real.exp 1 * C * x ^ 2 * (u ^ 9 * Real.exp (-2 * u)) := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlen : |c - σ| ≤ 2 := by rw [abs_of_pos (sub_pos.mpr hσc)]; linarith
  have hu9_exp : u ^ 9 * Real.exp (-2 * u) ≤ (9 : ℝ) ^ 9 * Real.exp (-(η / 2) * u) := by
    have := poly_mul_exp_neg_split_le (k := 9) (a := 1) (b := 1) (η := η) (u := u)
      (by norm_num) zero_lt_one (by linarith) (by linarith)
    rw [show -(1 + 1 : ℝ) * u = -2 * u by ring, show ((9 : ℕ) : ℝ) / 1 = 9 by norm_num] at this
    exact this
  calc ‖∫ w in σ..c, perronIntegrand x ((w : ℂ) + (sgn : ℂ) * I)‖
      ≤ 2 * Real.exp 1 * C * x ^ 2 * (u ^ 9 * Real.exp (-2 * u)) * 2 :=
        le_trans hint_le (mul_le_mul_of_nonneg_left hlen (by positivity))
    _ = 4 * Real.exp 1 * C * x ^ 2 * (u ^ 9 * Real.exp (-2 * u)) := by ring
    _ ≤ 4 * Real.exp 1 * C * x ^ 2 * ((9 : ℝ) ^ 9 * Real.exp (-(η / 2) * u)) :=
        mul_le_mul_of_nonneg_left hu9_exp (by positivity)
    _ = (4 * Real.exp 1 * C * (9 : ℝ) ^ 9) * x ^ 2 * Real.exp (-(η / 2) * u) := by ring

private lemma norm_perronIntegrand_left_le {x σ c u η C : ℝ} (hx0 : 0 < x)
    (hη0 : 0 < η) (hC0 : 0 < C) (hu_ge2 : 2 ≤ u) (hσ_half : (1 / 2 : ℝ) ≤ σ)
    (hσ_eq : σ = 1 - η / u ^ 9) (hσc : σ < c) (hc2 : c ≤ 2)
    (hx_s1 : x ^ (σ + 1) = x ^ 2 * Real.exp (-η * u))
    (hdiff : DifferentiableOn ℂ (perronIntegrand x)
      (Set.uIcc σ c ×ℂ Set.uIcc (-Real.exp u) (Real.exp u)))
    (hbd_zf : ∀ s : ℂ, 1 - η / (Real.log (max 3 |s.im|)) ^ 9 ≤ s.re → s.re ≤ 2 →
      ‖-deriv zetaOne s / zetaOne s‖ ≤ C * (Real.log (max 3 |s.im|)) ^ 9) :
    ‖∫ t in (-Real.exp u)..(Real.exp u), perronIntegrand x ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (2 * Real.pi * C * (18 / η) ^ 9) * x ^ 2 * Real.exp (-(η / 2) * u) := by
  set T : ℝ := Real.exp u
  have hT_ge3 : 3 ≤ T :=
    le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_le_exp.mpr hu_ge2)
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hcont_l : ContinuousOn (fun t : ℝ => perronIntegrand x ((σ : ℂ) + (t : ℂ) * I))
      (Icc (-T) T) :=
    hdiff.continuousOn.comp (continuous_add_mul_I σ).continuousOn fun t ht =>
      ⟨by simp only [Set.mem_preimage, Set.uIcc_of_le (le_of_lt hσc), add_mul_I_re, Set.mem_Icc]
          exact ⟨le_refl σ, le_of_lt hσc⟩,
       by simp only [Set.mem_preimage, Set.uIcc_of_le (by linarith : -T ≤ T), add_mul_I_im]
          exact ht⟩
  have hdom_l : ∀ t ∈ Ioc (-T) T, ‖perronIntegrand x ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (2 * C * u ^ 9 * (x ^ 2 * Real.exp (-η * u))) * (1 + t ^ 2)⁻¹ := fun t ht => by
    obtain ⟨hpow_le, hdiv_le⟩ := log_max_three_pow_le hη0 hT_ge3
      (abs_le.mpr ⟨le_of_lt ht.left, ht.right⟩)
    rw [show Real.log T = u from Real.log_exp u] at hpow_le hdiv_le
    have hz' : ‖-deriv zetaOne ((σ : ℂ) + (t : ℂ) * I) / zetaOne ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        C * u ^ 9 := by
      refine le_trans (hbd_zf ((σ : ℂ) + (t : ℂ) * I) ?_ (by rw [add_mul_I_re]; linarith))
        (by rw [add_mul_I_im]; exact mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC0))
      rw [add_mul_I_re, add_mul_I_im, hσ_eq]; linarith
    calc ‖perronIntegrand x ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ (C * u ^ 9) * (2 * x ^ (σ + 1) * (1 + t ^ 2)⁻¹) :=
          le_trans (norm_perronIntegrand_le hx0 hσ_half t)
            (mul_le_mul_of_nonneg_right hz' (by positivity))
      _ = (2 * C * u ^ 9 * (x ^ 2 * Real.exp (-η * u))) * (1 + t ^ 2)⁻¹ := by rw [hx_s1]; ring
  have h1 := norm_setIntegral_le_mul_integral_inv_one_add_sq measurableSet_Ioc
    (hcont_l.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hdom_l
  have hpi : ∫ t in Ioc (-T) T, (1 + t ^ 2)⁻¹ ≤ Real.pi := by
    rw [← integral_univ_inv_one_add_sq]
    exact MeasureTheory.setIntegral_le_integral integrable_inv_one_add_sq
      (Filter.Eventually.of_forall fun _ => by positivity)
  have hu9_exp : u ^ 9 * Real.exp (-η * u) ≤ (18 / η) ^ 9 * Real.exp (-(η / 2) * u) := by
    have := poly_mul_exp_neg_split_le (k := 9) (a := η / 2) (b := η / 2) (η := η) (u := u)
      (by norm_num) (half_pos hη0) le_rfl (by linarith)
    rw [show -(η / 2 + η / 2) * u = -η * u by ring,
      show ((9 : ℕ) : ℝ) / (η / 2) = 18 / η by push_cast; field_simp [ne_of_gt hη0]; ring] at this
    exact this
  calc ‖∫ t in Ioc (-T) T, perronIntegrand x ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ (2 * C * u ^ 9 * (x ^ 2 * Real.exp (-η * u))) * Real.pi :=
        le_trans h1 (mul_le_mul_of_nonneg_left hpi (by positivity))
    _ = 2 * Real.pi * C * x ^ 2 * (u ^ 9 * Real.exp (-η * u)) := by ring
    _ ≤ 2 * Real.pi * C * x ^ 2 * ((18 / η) ^ 9 * Real.exp (-(η / 2) * u)) :=
        mul_le_mul_of_nonneg_left hu9_exp (by positivity)
    _ = (2 * Real.pi * C * (18 / η) ^ 9) * x ^ 2 * Real.exp (-(η / 2) * u) := by ring

private lemma norm_perronIntegrand_rect_le {x σ c u η C : ℝ} (hx1 : 1 ≤ x)
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hC0 : 0 < C) (hu_ge2 : 2 ≤ u)
    (hσ_half : (1 / 2 : ℝ) ≤ σ) (hσ_eq : σ = 1 - η / u ^ 9) (hσc : σ < c) (hc2 : c ≤ 2)
    (hx_c1 : x ^ (c + 1) = Real.exp 1 * x ^ 2) (hx_s1 : x ^ (σ + 1) = x ^ 2 * Real.exp (-η * u))
    (hnz : ∀ s : ℂ, 1 - η / (Real.log (max 3 |s.im|)) ^ 9 ≤ s.re → s.re ≤ 2 → zetaOne s ≠ 0)
    (hbd_zf : ∀ s : ℂ, 1 - η / (Real.log (max 3 |s.im|)) ^ 9 ≤ s.re → s.re ≤ 2 →
      ‖-deriv zetaOne s / zetaOne s‖ ≤ C * (Real.log (max 3 |s.im|)) ^ 9) :
    ‖∫ t in (-Real.exp u)..(Real.exp u), perronIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (2 * Real.pi * C * (18 / η) ^ 9 + 8 * Real.exp 1 * C * (9 : ℝ) ^ 9) *
        x ^ 2 * Real.exp (-(η / 2) * u) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  set T : ℝ := Real.exp u
  have hT_ge3 : 3 ≤ T :=
    le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_le_exp.mpr hu_ge2)
  have hdiff := differentiableOn_perronIntegrand hx0 hη0 hη_half hT_ge3
    (by rw [Real.log_exp]; exact hσ_eq) (le_of_lt hσc) hc2 hnz
  let z (w t : ℝ) : ℂ := (w : ℂ) + (t : ℂ) * I
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (perronIntegrand x) (z σ (-T)) (z c T)
    (by simpa only [z, add_mul_I_re, add_mul_I_im] using hdiff)
  simp only [z, add_mul_I_re, add_mul_I_im, smul_eq_mul] at hcauchy
  have hrect_eq : (∫ t in (-T)..T, perronIntegrand x (z c t)) =
      (∫ t in (-T)..T, perronIntegrand x (z σ t)) +
      (-I) * (∫ w in σ..c, perronIntegrand x (z w T)) +
      I * (∫ w in σ..c, perronIntegrand x (z w (-T))) := by
    have hmul := congrArg (fun q : ℂ => (-I) * q) hcauchy
    simp only [mul_zero, mul_sub, mul_add] at hmul
    have hI (q : ℂ) : (-I) * (I * q) = q := by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [hI, hI] at hmul; linear_combination hmul
  have hleft := norm_perronIntegrand_left_le hx0 hη0 hC0 hu_ge2 hσ_half hσ_eq hσc hc2 hx_s1
    hdiff hbd_zf
  have ht1 := norm_perronIntegrand_horiz_le hx1 hη_half hC0 hu_ge2 hσ_half hσ_eq hσc hc2 hx_c1
    (abs_of_pos (Real.exp_pos u)) hbd_zf
  have ht2 := norm_perronIntegrand_horiz_le hx1 hη_half hC0 hu_ge2 hσ_half hσ_eq hσc hc2 hx_c1
    (by rw [abs_neg, abs_of_pos (Real.exp_pos u)]) hbd_zf
  rw [hrect_eq]
  refine le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_)
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, one_mul]; linarith

private lemma abs_sq_sub_one_div_two_err_le {x u η : ℝ} (hx1 : 1 ≤ x) (hη_half : η ≤ 1 / 2)
    (hu_ge2 : 2 ≤ u) (hu10 : u ^ 10 = Real.log x) :
    |(x - 1) ^ 2 / 2 - x ^ 2 / 2| ≤ x ^ 2 * Real.exp (-(η / 2) * u) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have h1 : |(x - 1) ^ 2 / 2 - x ^ 2 / 2| ≤ x := by
    rw [show (x - 1) ^ 2 / 2 - x ^ 2 / 2 = -(x - 1 / 2) by ring, abs_neg,
      abs_of_nonneg (by linarith)]; linarith
  have h2 : x = x ^ 2 * Real.exp (-Real.log x) := by
    rw [Real.exp_neg, Real.exp_log hx0]; field_simp [ne_of_gt hx0]
  have hu_le : u ≤ u ^ 10 := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ u) (by norm_num : 1 ≤ 10)
  have hηu : (η / 2) * u ≤ u := by nlinarith only [hη_half, hu_ge2]
  have hexp : -Real.log x ≤ -(η / 2) * u := by rw [← hu10]; linarith only [hu_le, hηu]
  exact le_trans (h2 ▸ h1)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (sq_nonneg x))

private lemma contour_rpow_identities {x u η : ℝ} (hx0 : 0 < x) (hu0 : 0 < u)
    (hu10 : u ^ 10 = Real.log x) :
    x ^ (1 + 1 / Real.log x + 1) = Real.exp 1 * x ^ 2 ∧
      x ^ (1 - η / u ^ 9 + 1) = x ^ 2 * Real.exp (-η * u) := by
  have hlogx0 : 0 < Real.log x := by rw [← hu10]; positivity
  have hx2 : x ^ (2 : ℝ) = x ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨?_, ?_⟩
  · rw [show (1 + 1 / Real.log x + 1 : ℝ) = (2 : ℝ) + 1 / Real.log x by ring, Real.rpow_add hx0,
      hx2, Real.rpow_def_of_pos hx0,
      show Real.log x * (1 / Real.log x) = 1 by field_simp [ne_of_gt hlogx0]]; ring
  · rw [show (1 - η / u ^ 9 + 1 : ℝ) = (2 : ℝ) + -(η / u ^ 9) by ring, Real.rpow_add hx0, hx2,
      Real.rpow_def_of_pos hx0, ← hu10,
      show u ^ 10 * -(η / u ^ 9) = -η * u by field_simp [ne_of_gt hu0]]

/-- Step toward the classical de la Vallée Poussin bound for `ψ₁(x)` (proving the weaker
stretched-exponential error `exp(-c * (log x) ^ (1 / 10))`, not the classical
`exp(-c * √(log x))` bound; #13863): there exist `C, c > 0` and `x₀ ≥ 2` such that for all
`x ≥ x₀`, `|chebyshevPsi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * exp(-c * (log x) ^ (1 / 10))`. -/
public theorem exists_chebyshevPsi1_exp_log_tenth_bound :
    ∃ C c x₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        |chebyshevPsi1 x - x ^ 2 / 2| ≤
          C * x ^ 2 * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  obtain ⟨η, C, hη0, hη_le, hC0, hnz, hbd_zf, hbd_gt1⟩ := exists_unified_logDeriv_zetaOne_bound
  have hη_half : η ≤ 1 / 2 := le_trans hη_le (min_le_left _ _)
  set B_tail : ℝ := 4 * Real.exp 1 * (2 + C) * (20 : ℝ) ^ 10
  set B_hor : ℝ := 8 * Real.exp 1 * C * (9 : ℝ) ^ 9
  set B_left : ℝ := 2 * Real.pi * C * (18 / η) ^ 9
  set B : ℝ := (B_tail + B_hor + B_left) / (2 * Real.pi) + 1
  refine ⟨B, η / 2, Real.exp 1024, by positivity, half_pos hη0,
    by linarith [Real.add_one_le_exp (1024 : ℝ)], fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (1024 : ℝ)]
  have hx0 : 0 < x := by linarith
  have hlogx_ge : (1024 : ℝ) ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1024) hx
  have hlogx0 : 0 < Real.log x := by linarith
  set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
  have hu10 : u ^ 10 = Real.log x := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlogx0)]; norm_num
  have hu_ge2 : (2 : ℝ) ≤ u := by
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (le_of_lt hlogx0) _) (by norm_num : 10 ≠ 0)
    rw [hu10] at this; norm_num at this; linarith
  set T : ℝ := Real.exp u
  set c : ℝ := 1 + 1 / Real.log x
  have hc1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one hlogx0]
  have hc2 : c ≤ 2 := by
    dsimp only [c]
    linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ Real.log x) (le_of_lt hlogx0)]
  set σ : ℝ := 1 - η / u ^ 9
  have hσ_ge_half : (1 / 2 : ℝ) ≤ σ := by
    dsimp only [σ]
    linarith [div_le_self (le_of_lt hη0) (one_le_pow₀ (by linarith : (1 : ℝ) ≤ u) (n := 9))]
  have hσ_lt_c : σ < c := by linarith [div_pos hη0 (pow_pos (by linarith : 0 < u) 9)]
  obtain ⟨hx_c1, hx_s1⟩ := contour_rpow_identities (η := η) hx0 (by linarith) hu10
  have hsplit : ∫ t : ℝ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I) =
      (∫ t in (-T)..T, perronIntegrand x ((c : ℂ) + (t : ℂ) * I)) +
        ∫ t in (Ioc (-T) T)ᶜ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.exp_pos u] : -T ≤ T),
      MeasureTheory.integral_add_compl measurableSet_Ioc
        (integrable_perronIntegrand_vertical hx0 hc1 hc2 hbd_gt1)]
  have htail_le := norm_perronIntegrand_tail_le hx0 hη_half hC0 hu_ge2 hu10 rfl hx_c1 hc1 hc2
    hbd_gt1
  have hrect_norm := norm_perronIntegrand_rect_le hx1 hη0 hη_half hC0 hu_ge2 hσ_ge_half rfl
    hσ_lt_c hc2 hx_c1 hx_s1 hnz hbd_zf
  have hpsi1_sub : |chebyshevPsi1 x - (x - 1) ^ 2 / 2| ≤
      ((B_tail + B_hor + B_left) / (2 * Real.pi)) * x ^ 2 * Real.exp (-(η / 2) * u) := by
    rw [show |chebyshevPsi1 x - (x - 1) ^ 2 / 2| = ‖((chebyshevPsi1 x - (x - 1) ^ 2 / 2 : ℝ) : ℂ)‖
          by rw [Complex.norm_real, Real.norm_eq_abs],
      chebyshevPsi1_sub_eq_vertical_integral_zetaOne hx1 hc1, hsplit, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    have hsum := le_trans (norm_add_le _ _) (add_le_add hrect_norm htail_le)
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
    linarith [show (1 / (2 * Real.pi)) * ((B_hor + B_left) * x ^ 2 * Real.exp (-(η / 2) * u) +
        B_tail * x ^ 2 * Real.exp (-(η / 2) * u)) =
      ((B_tail + B_hor + B_left) / (2 * Real.pi)) * x ^ 2 * Real.exp (-(η / 2) * u) by ring]
  have hlin_err := abs_sq_sub_one_div_two_err_le hx1 hη_half hu_ge2 hu10
  have htri := abs_add_le (chebyshevPsi1 x - (x - 1) ^ 2 / 2) ((x - 1) ^ 2 / 2 - x ^ 2 / 2)
  rw [show (chebyshevPsi1 x - (x - 1) ^ 2 / 2) + ((x - 1) ^ 2 / 2 - x ^ 2 / 2) =
    chebyshevPsi1 x - x ^ 2 / 2 by ring] at htri
  dsimp only [B]; linarith

/-! ### 5. Monotone Unsmoothing and Stretched-Exponential Quantitative PNT -/

private lemma psi1_sub_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * Chebyshev.psi a ≤ chebyshevPsi1 b - chebyshevPsi1 a ∧
      chebyshevPsi1 b - chebyshevPsi1 a ≤ (b - a) * Chebyshev.psi b := by
  have hsub : Finset.Ioc 0 ⌊a⌋₊ ⊆ Finset.Ioc 0 ⌊b⌋₊ :=
    Finset.Ioc_subset_Ioc_right (Nat.floor_mono hab)
  have hdiff : chebyshevPsi1 b - chebyshevPsi1 a = (b - a) * Chebyshev.psi a +
      ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊a⌋₊,
        (b - (n : ℝ)) * ArithmeticFunction.vonMangoldt n := by
    rw [chebyshevPsi1, chebyshevPsi1, Chebyshev.psi, ← Finset.sum_sdiff hsub]
    sum_ring
  have hpsi_split : Chebyshev.psi b = Chebyshev.psi a +
      ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊a⌋₊, ArithmeticFunction.vonMangoldt n := by
    unfold Chebyshev.psi; rw [← Finset.sum_sdiff hsub]; ring
  constructor
  · rw [hdiff]
    have hnn : 0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊a⌋₊,
        (b - (n : ℝ)) * ArithmeticFunction.vonMangoldt n := Finset.sum_nonneg fun n hn => by
      have hnb := (Nat.le_floor_iff (le_trans ha hab)).mp
        (Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hn).left).right
      exact mul_nonneg (by linarith) ArithmeticFunction.vonMangoldt_nonneg
    linarith
  · rw [hdiff, hpsi_split, mul_add, Finset.mul_sum]
    have hle : ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊a⌋₊,
          (b - (n : ℝ)) * ArithmeticFunction.vonMangoldt n ≤
        ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊ \ Finset.Ioc 0 ⌊a⌋₊,
          (b - a) * ArithmeticFunction.vonMangoldt n := Finset.sum_le_sum fun n hn => by
      have hmem := Finset.mem_sdiff.mp hn
      have ha_lt : a < (n : ℝ) := (Nat.floor_lt ha).mp (Nat.lt_of_not_le fun h =>
        hmem.right (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hmem.left).left, h⟩))
      exact mul_le_mul_of_nonneg_right (by linarith) ArithmeticFunction.vonMangoldt_nonneg
    linarith

private lemma chebyshevPsi1_shift_bounds {C c x₀ x h : ℝ} (hC0 : 0 < C) (hc0 : 0 < c)
    (hx₀2 : 2 ≤ x₀) (hx_2x0 : 2 * x₀ ≤ x) (hlogx_ge4 : 4 ≤ Real.log x)
    (hh0 : 0 < h) (hh_le : h ≤ x / 2)
    (hpsi1 : ∀ y : ℝ, x₀ ≤ y → |chebyshevPsi1 y - y ^ 2 / 2| ≤
      C * y ^ 2 * Real.exp (-c * (Real.log y) ^ ((1 : ℝ) / 10))) :
    |chebyshevPsi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) ∧
      |chebyshevPsi1 (x + h) - (x + h) ^ 2 / 2| ≤
        4 * C * x ^ 2 * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) ∧
      |chebyshevPsi1 (x - h) - (x - h) ^ 2 / 2| ≤
        C * x ^ 2 * Real.exp (-(3 * c / 4) * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  have hx0 : 0 < x := by linarith
  have hlogx0 : 0 < Real.log x := by linarith
  set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hlogx0 _
  refine ⟨hpsi1 x (by linarith), ?_, ?_⟩
  · have hlog_ge := Real.rpow_le_rpow (le_of_lt hlogx0)
      (Real.log_le_log hx0 (by linarith : x ≤ x + h)) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have h1 := le_trans (hpsi1 (x + h) (by linarith))
      (mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith : (x + h) ^ 2 ≤ 4 * x ^ 2)
        (le_of_lt hC0))
        (Real.exp_le_exp.mpr (show -c * Real.log (x + h) ^ (1 / 10 : ℝ) ≤ -c * u by nlinarith))
        (le_of_lt (Real.exp_pos _)) (by positivity))
    linarith
  · have hlog2 : Real.log 2 ≤ 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hlog_mh : (3 / 4 : ℝ) * Real.log x ≤ Real.log (x - h) := by
      have h1 := Real.log_le_log (half_pos hx0) (by linarith : x / 2 ≤ x - h)
      rw [Real.log_div (ne_of_gt hx0) (by norm_num)] at h1; linarith
    have hu_mh : (3 / 4 : ℝ) * u ≤ (Real.log (x - h)) ^ ((1 : ℝ) / 10) := by
      have h34 : (3 / 4 : ℝ) ≤ (3 / 4 : ℝ) ^ ((1 : ℝ) / 10) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
          (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) (by norm_num : (1 : ℝ) / 10 ≤ 1)
      exact le_trans (mul_le_mul_of_nonneg_right h34 (le_of_lt hu0))
        (by rw [← Real.mul_rpow (by norm_num) (le_of_lt hlogx0)]
            exact Real.rpow_le_rpow (by positivity) hlog_mh (by norm_num))
    exact le_trans (hpsi1 (x - h) (by linarith))
      (mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith : (x - h) ^ 2 ≤ x ^ 2) (le_of_lt hC0))
        (Real.exp_le_exp.mpr (by nlinarith)) (le_of_lt (Real.exp_pos _)) (by positivity))

private lemma abs_chebyshevPsi_sub_le_of_psi1_shifts {x h C δ : ℝ} (hx0 : 0 < x)
    (hh0 : 0 < h) (hh_le : h ≤ x / 2) (hC0 : 0 < C) (hδ0 : 0 < δ) (hh_eq : h = δ * x)
    (hEx : |chebyshevPsi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * δ ^ 2)
    (hEx_plus : |chebyshevPsi1 (x + h) - (x + h) ^ 2 / 2| ≤ 4 * C * x ^ 2 * δ ^ 2)
    (hEx_minus : |chebyshevPsi1 (x - h) - (x - h) ^ 2 / 2| ≤ C * x ^ 2 * δ ^ 2) :
    |Chebyshev.psi x - x| ≤ (1 / 2 + 5 * C) * x * δ := by
  have htarget : h * ((1 / 2 + 5 * C) * x * δ) = h ^ 2 / 2 + 5 * C * x ^ 2 * δ ^ 2 := by
    rw [hh_eq]; ring
  have hlo := (psi1_sub_bounds (by linarith : 0 ≤ x - h) (by linarith : x - h ≤ x)).right
  rw [show x - (x - h) = h by ring] at hlo
  have hhi := (psi1_sub_bounds (le_of_lt hx0) (by linarith : x ≤ x + h)).left
  rw [show x + h - x = h by ring] at hhi
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hmul : h * (x - Chebyshev.psi x) ≤ h * ((1 / 2 + 5 * C) * x * δ) := by
      have h1 : (chebyshevPsi1 x - chebyshevPsi1 (x - h)) - (h * x - h ^ 2 / 2) =
          (chebyshevPsi1 x - x ^ 2 / 2) - (chebyshevPsi1 (x - h) - (x - h) ^ 2 / 2) := by ring
      linarith [neg_le_abs (chebyshevPsi1 x - x ^ 2 / 2),
        le_abs_self (chebyshevPsi1 (x - h) - (x - h) ^ 2 / 2),
        show (0 : ℝ) ≤ 3 * C * x ^ 2 * δ ^ 2 by positivity]
    linarith [le_of_mul_le_mul_left hmul hh0]
  · have hmul : h * (Chebyshev.psi x - x) ≤ h * ((1 / 2 + 5 * C) * x * δ) := by
      have h2 : (chebyshevPsi1 (x + h) - chebyshevPsi1 x) - (h * x + h ^ 2 / 2) =
          (chebyshevPsi1 (x + h) - (x + h) ^ 2 / 2) - (chebyshevPsi1 x - x ^ 2 / 2) := by ring
      linarith [le_abs_self (chebyshevPsi1 (x + h) - (x + h) ^ 2 / 2),
        neg_le_abs (chebyshevPsi1 x - x ^ 2 / 2)]
    exact le_of_mul_le_mul_left hmul hh0

/-- Step toward the classical de la Vallée Poussin Prime Number Theorem for `Chebyshev.psi`
(proving the weaker stretched-exponential error `exp(-c * (log x) ^ (1 / 10))`, not the classical
`exp(-c * √(log x))` bound; #13863): there exist `C, c > 0` and `x₀ ≥ 2` such that for all
`x ≥ x₀`, `|Chebyshev.psi x - x| ≤ C * x * exp(-c * (log x) ^ (1 / 10))`. -/
public theorem exists_chebyshevPsi_exp_log_tenth_bound :
    ∃ C c x₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        |Chebyshev.psi x - x| ≤
          C * x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  obtain ⟨C, c, x₀, hC0, hc0, hx₀2, hpsi1⟩ := exists_chebyshevPsi1_exp_log_tenth_bound
  set α : ℝ := c / 4
  have hα0 : 0 < α := by positivity
  set x₁ : ℝ := max (max (2 * x₀) (Real.exp 4)) (Real.exp ((4 / c) ^ 10))
  refine ⟨1 / 2 + 5 * C, α, x₁, by positivity, hα0,
    le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _)), fun x hx => ?_⟩
  have hx_2x0 : 2 * x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx_exp4 : Real.exp 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx_expα : Real.exp ((4 / c) ^ 10) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hlogx_ge4 : 4 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hx_exp4
  have hlogx_geα : (4 / c) ^ 10 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_expα
  set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by linarith) _
  have hu_ge : 4 / c ≤ u := by
    have h1 := Real.rpow_le_rpow (by positivity) hlogx_geα (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4 / c),
      show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  set δ : ℝ := Real.exp (-α * u)
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ_half : δ ≤ 1 / 2 := by
    have hαu : 1 ≤ α * u := by
      have : α * (4 / c) = 1 := by dsimp only [α]; field_simp [ne_of_gt hc0]
      nlinarith
    have h1 : δ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg] at h1
    exact le_trans h1 (le_trans (inv_anti₀ (by norm_num : (0 : ℝ) < 2)
      (by linarith [Real.add_one_le_exp (1 : ℝ)])) (by norm_num))
  set h : ℝ := δ * x
  have hh0 : 0 < h := mul_pos hδ0 hx0
  have hh_le : h ≤ x / 2 := by dsimp only [h]; nlinarith
  obtain ⟨hEx, hEx_plus, hEx_minus⟩ :=
    chebyshevPsi1_shift_bounds hC0 hc0 hx₀2 hx_2x0 hlogx_ge4 hh0 hh_le hpsi1
  have hexp_sq : ∀ {b : ℝ}, 2 * α ≤ b → Real.exp (-b * u) ≤ δ ^ 2 := fun {b} hb => by
    dsimp only [δ]; rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hδc := hexp_sq (show 2 * α ≤ c by dsimp only [α]; linarith)
  have hδ34 := hexp_sq (show 2 * α ≤ 3 * c / 4 by dsimp only [α]; linarith)
  exact abs_chebyshevPsi_sub_le_of_psi1_shifts hx0 hh0 hh_le hC0 hδ0 rfl
    (le_trans hEx (mul_le_mul_of_nonneg_left hδc (by positivity)))
    (le_trans hEx_plus (mul_le_mul_of_nonneg_left hδc (by positivity)))
    (le_trans hEx_minus (mul_le_mul_of_nonneg_left hδ34 (by positivity)))

/-- Step toward the classical de la Vallée Poussin Prime Number Theorem for `Chebyshev.theta`
(proving the weaker stretched-exponential error `exp(-c * (log x) ^ (1 / 10))`, not the classical
`exp(-c * √(log x))` bound; #13863): there exist `C, c > 0` and `x₀ ≥ 2` such that for all
`x ≥ x₀`, `|Chebyshev.theta x - x| ≤ C * x * exp(-c * (log x) ^ (1 / 10))`. -/
public theorem exists_chebyshevTheta_exp_log_tenth_bound :
    ∃ C c x₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        |Chebyshev.theta x - x| ≤
          C * x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  obtain ⟨C, c, x₀, hC0, hc0, hx₀2, hpsi⟩ := exists_chebyshevPsi_exp_log_tenth_bound
  set c' : ℝ := min c (1 / 4)
  have hc'0 : 0 < c' := lt_min hc0 (by norm_num)
  refine ⟨C + 8, c', max x₀ (Real.exp 1), by positivity, hc'0,
    le_trans hx₀2 (le_max_left _ _), fun x hx => ?_⟩
  have hx_x0 : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx_e : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx_e
  set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
  have hu1 : 1 ≤ u := Real.one_le_rpow hlog1 (by norm_num)
  have hu_le_log : u ≤ Real.log x := by
    have hu10 : u ^ 10 = Real.log x := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [← hu10]
    simpa only [pow_one] using pow_le_pow_right₀ hu1 (by norm_num : 1 ≤ 10)
  have hdiff : |Chebyshev.theta x - Chebyshev.psi x| ≤ 8 * x * Real.exp (-c' * u) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))]
    have hsqrt : Real.sqrt x = x * Real.exp (-(1 / 4 : ℝ) * Real.log x) *
        Real.exp (-(1 / 4 : ℝ) * Real.log x) := by
      rw [mul_assoc, ← Real.exp_add, show -(1 / 4 : ℝ) * Real.log x + -(1 / 4) * Real.log x =
        -(1 / 2) * Real.log x by ring, Real.sqrt_eq_rpow,
        show x * Real.exp (-(1 / 2 : ℝ) * Real.log x) = x ^ (1 : ℝ) * x ^ (-(1 / 2 : ℝ)) by
          rw [Real.rpow_one, Real.rpow_def_of_pos hx0]; ring_nf, ← Real.rpow_add hx0]; norm_num
    have hp := poly_mul_exp_neg_le (k := 1) le_rfl (a := 1 / 4) (by norm_num)
      (by linarith : 0 ≤ Real.log x)
    rw [pow_one, pow_one, show ((1 : ℕ) : ℝ) / (1 / 4 : ℝ) = 4 by norm_num] at hp
    have he2 : Real.exp (-(1 / 4 : ℝ) * Real.log x) ≤ Real.exp (-c' * u) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right c (1 / 4 : ℝ)])
    calc Chebyshev.psi x - Chebyshev.theta x ≤ 2 * Real.sqrt x * Real.log x :=
          Chebyshev.psi_sub_theta_le (by linarith)
      _ = 2 * x * ((Real.log x * Real.exp (-(1 / 4 : ℝ) * Real.log x)) *
            Real.exp (-(1 / 4 : ℝ) * Real.log x)) := by rw [hsqrt]; ring
      _ ≤ 2 * x * (4 * Real.exp (-c' * u)) := mul_le_mul_of_nonneg_left
            (mul_le_mul hp he2 (le_of_lt (Real.exp_pos _)) (by norm_num)) (by positivity)
      _ = 8 * x * Real.exp (-c' * u) := by ring
  have hpsi_bd : |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c' * u) :=
    le_trans (hpsi x hx_x0) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [min_le_left c (1 / 4 : ℝ)])) (by positivity))
  have htri := abs_add_le (Chebyshev.theta x - Chebyshev.psi x) (Chebyshev.psi x - x)
  rw [sub_add_sub_cancel] at htri; linarith

private lemma exp_neg_rpow_tenth_le_div_log_pow {c x : ℝ} (hc : 0 < c) (hx : 2 ≤ x) (k : ℕ) :
    Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) ≤
      (max 1 ((((10 * k : ℕ) : ℝ) / c) ^ (10 * k))) / (Real.log x) ^ k := by
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, div_one, Nat.mul_zero, max_self]
    exact Real.exp_le_one_iff.mpr
      (by nlinarith [Real.rpow_nonneg (le_of_lt hlog0) ((1 : ℝ) / 10)])
  · have hp := poly_mul_exp_neg_le (k := 10 * k) (by omega) hc
      (Real.rpow_nonneg (le_of_lt hlog0) ((1 : ℝ) / 10))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlog0),
      show ((1 : ℝ) / 10) * ((10 * k : ℕ) : ℝ) = (k : ℝ) by push_cast; ring,
      Real.rpow_natCast] at hp
    rw [le_div_iff₀' (pow_pos hlog0 k)]
    exact le_trans hp (le_max_right _ _)

private lemma exists_sub_le_div_log_pow_of_exp_log_tenth {f : ℝ → ℝ}
    (hf : ∃ C c x₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        |f x - x| ≤ C * x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))) (k : ℕ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → |f x - x| ≤ C * x / (Real.log x) ^ k := by
  obtain ⟨C, c, x₀, hC0, hc0, hx₀2, hbd⟩ := hf
  set M : ℝ := max 1 ((((10 * k : ℕ) : ℝ) / c) ^ (10 * k))
  refine ⟨C * M, x₀, mul_pos hC0 (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), hx₀2,
    fun x hx => ?_⟩
  rw [show C * M * x / (Real.log x) ^ k = C * x * (M / (Real.log x) ^ k) by ring]
  exact le_trans (hbd x hx) (mul_le_mul_of_nonneg_left
    (exp_neg_rpow_tenth_le_div_log_pow hc0 (by linarith) k)
    (mul_nonneg (le_of_lt hC0) (by linarith)))

/-- **Quantitative PNT for `Chebyshev.psi` with Arbitrary Inverse-Power-of-Log Error**:
for every `k : ℕ`, there exist `C > 0` and `x₀ ≥ 2` such that for all `x ≥ x₀`,
`|Chebyshev.psi x - x| ≤ C * x / (Real.log x) ^ k`. -/
public theorem exists_chebyshevPsi_sub_le_div_log_pow (k : ℕ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → |Chebyshev.psi x - x| ≤ C * x / (Real.log x) ^ k :=
  exists_sub_le_div_log_pow_of_exp_log_tenth exists_chebyshevPsi_exp_log_tenth_bound k

/-- **Quantitative PNT for `Chebyshev.theta` with Arbitrary Inverse-Power-of-Log Error**:
for every `k : ℕ`, there exist `C > 0` and `x₀ ≥ 2` such that for all `x ≥ x₀`,
`|Chebyshev.theta x - x| ≤ C * x / (Real.log x) ^ k`. -/
public theorem exists_chebyshevTheta_sub_le_div_log_pow (k : ℕ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → |Chebyshev.theta x - x| ≤ C * x / (Real.log x) ^ k :=
  exists_sub_le_div_log_pow_of_exp_log_tenth exists_chebyshevTheta_exp_log_tenth_bound k

end Cslib.NumberTheory.DeLaValleePoussinPNT
