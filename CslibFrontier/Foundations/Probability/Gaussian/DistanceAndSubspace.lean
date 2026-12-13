/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.IID
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import CslibFrontier.Foundations.Probability.Gaussian.Projection
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gaussian total variation bounds and subspace anti-concentration

Three analytic bridges for worst-case to average-case lattice reductions:

1. **Width-perturbation TV distance** ([Regev2009], Claim 2.2): centered one-dimensional
   Gaussians of widths `0 < α ≤ β` satisfy full-`L¹` distance `tvDist ≤ 2 * (1 - α / β)`
   (uniformly bounded by `2` for all `0 < α ≤ β`, strictly sharper than `2 * (β / α - 1)` and
   requiring no `β ≤ 2 * α` ratio cap), and the same bound pushes forward to `UnitAddCircle`.
2. **Shifted Gaussian TV distance**: translating a nondegenerate one-dimensional Gaussian
   between arbitrary means `μ₁, μ₂ : ℝ` at variance `v ≠ 0` moves it by at most
   `|μ₁ - μ₂| * √(2 / (π * v))` in full-`L¹` `tvDist`, and translating the normalized
   multivariate continuous Gaussian of width `s > 0` by `v : E` moves it by at most `2 * ‖v‖ / s`
   (half-`L¹` statistical distance `‖v‖ / s`).
3. **Proper-subspace anti-concentration and spanning probability** ([Regev2009], Lemma 3.15):
   above `2 * η_ε(L) ≤ r` with `0 < ε ≤ 1 / 16`, a sample from `D_{L, r}` lands in any fixed
   proper subspace `H ≠ ⊤` with probability at most `7 / 8`. Drawing `m * finrank ℝ E`
   independent samples via `Cslib.Probability.PMF.iid` fails to span `E` with probability at
   most `(finrank ℝ E : ℝ) * (7 / 8) ^ m`.

## Main results

* `ProbabilityTheory.tvDist_gaussianReal_le_of_le`: sharp `2 * (1 - α / β)` width bound on `ℝ`.
* `ProbabilityTheory.tvDist_map_mod_one_gaussianReal_le_of_le`: mod-one pushforward on
  `UnitAddCircle`.
* `ProbabilityTheory.tvDist_gaussianReal_shift_le`: 1-D shift bound `|μ₁ - μ₂| * √(2 / (π * v))`.
* `ProbabilityTheory.tvDist_gaussianWeight_shift_le`: multivariate shift bound `2 * ‖v‖ / s`.
* `ZLattice.discreteGaussian_mem_properSubspace_le`: proper-subspace anti-concentration `≤ 7 / 8`.
* `ZLattice.discreteGaussian_pi_not_span_le`: spanning failure bound for `m * finrank ℝ E` draws.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009],
  Claim 2.2, Corollary 3.10 (printed page 23 of the May 2, 2009 author version, via
  `Gaussian.Projection`), and Lemma 3.15. Statistical distance uses Mathlib's full-`L¹`
  `MeasureTheory.tvDist` convention (`[0, 2]`, equal to twice the half-`L¹` statistical distance).
  In Lean, `tvDist_gaussianReal_le_of_le` exposes the sharp density-ratio bound
  `2 * (1 - α / β) ≤ 2 * (β / α - 1)` for all `0 < α ≤ β` (compared to Claim 2.2's
  `O(β / α - 1)` bound under a ratio cap), and `discreteGaussian_mem_properSubspace_le` /
  `discreteGaussian_pi_not_span_le` use explicit parameters `0 < ε ≤ 1 / 16`, `2 * η_ε(L) ≤ r`,
  single-draw subspace bound `7 / 8`, and `m * finrank ℝ E` draws with failure bound
  `finrank ℝ E * (7 / 8) ^ m` (the primary May 2, 2009 PDF was not locally inspected for Claim 2.2
  and Lemma 3.15 page locators or verbatim source constants).
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Private measure-theoretic total variation and width helpers -/

section Helpers

private theorem tvDist_le_two_mul_one_sub_of_smul_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h : ENNReal.ofReal c • μ ≤ ν) :
    tvDist μ ν ≤ 2 * (1 - c) := by
  let ξ := ENNReal.ofReal c • μ
  have hξμ : ξ ≤ μ := Measure.le_iff'.mpr fun s => by
    simp only [ξ, smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr hc1)
  have _ : IsFiniteMeasure ξ := isFiniteMeasure_of_le μ hξμ
  have hξuniv : ξ.real Set.univ = c := by
    simp only [ξ, Measure.real, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.toReal_ofReal hc0]
  calc
    tvDist μ ν ≤ tvDist μ ξ + tvDist ξ ν := tvDist_triangle μ ξ ν
    _ = (μ.real Set.univ - ξ.real Set.univ) + (ν.real Set.univ - ξ.real Set.univ) := by
      rw [tvDist_of_ge hξμ, tvDist_of_le h]
    _ = 2 * (1 - c) := by
      rw [probReal_univ (μ := μ), probReal_univ (μ := ν), hξuniv]
      ring

private theorem isHahnDecomposition_withDensity_of_le {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} {f g : X → ℝ≥0∞} {s : Set X} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, f x ≤ g x) (hg : ∀ x ∈ sᶜ, g x ≤ f x) :
    IsHahnDecomposition (ρ.withDensity f) (ρ.withDensity g) s := by
  refine ⟨hs, Measure.le_iff.mpr fun u hu => ?_, Measure.le_iff.mpr fun u hu => ?_⟩
  · rw [Measure.restrict_apply hu, Measure.restrict_apply hu,
      withDensity_apply _ (hu.inter hs), withDensity_apply _ (hu.inter hs)]
    exact setLIntegral_mono' (hu.inter hs) fun x hx => hf x hx.2
  · rw [Measure.restrict_apply hu, Measure.restrict_apply hu,
      withDensity_apply _ (hu.inter hs.compl), withDensity_apply _ (hu.inter hs.compl)]
    exact setLIntegral_mono' (hu.inter hs.compl) fun x hx => hg x hx.2

private theorem tvDist_eq_two_mul_sub_of_isHahnDecomposition {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set X}
    (h : IsHahnDecomposition μ ν s) :
    tvDist μ ν = 2 * (ν.real s - μ.real s) := by
  rw [h.tvDist_eq, probReal_compl_eq_one_sub h.measurableSet,
    probReal_compl_eq_one_sub h.measurableSet]
  ring

private theorem toNNReal_sq_div_two_pi_ne_zero {w : ℝ} (hw : 0 < w) :
    (w ^ 2 / (2 * Real.pi)).toNNReal ≠ 0 :=
  ne_of_gt (Real.toNNReal_pos.mpr (by positivity))

private theorem sqrt_two_pi_mul_toNNReal_sq_div {w : ℝ} (hw : 0 < w) :
    Real.sqrt (2 * Real.pi * ((w ^ 2 / (2 * Real.pi)).toNNReal : ℝ)) = w := by
  rw [Real.coe_toNNReal _ (by positivity), mul_div_cancel₀ _ Real.two_pi_pos.ne',
    Real.sqrt_sq hw.le]

end Helpers

/-! ### 1. Centered 1-D Gaussian TV distance for different widths ([Regev2009], Claim 2.2) -/

namespace ProbabilityTheory

/-- Sharp width-perturbation bound for centered one-dimensional Gaussians ([Regev2009], Claim 2.2):
for `0 < α ≤ β`, `tvDist (D_α) (D_β) ≤ 2 * (1 - α / β)` (uniformly bounded by `2` for all
`0 < α ≤ β`, and strictly sharper than `2 * (β / α - 1)` without requiring `β ≤ 2 * α`). -/
theorem tvDist_gaussianReal_le_of_le {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    tvDist (gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal))
      (gaussianReal 0 ((β ^ 2 / (2 * Real.pi)).toNNReal)) ≤ 2 * (1 - α / β) := by
  have hβ : 0 < β := hα.trans_le hαβ
  refine tvDist_le_two_mul_one_sub_of_smul_le (div_nonneg hα.le hβ.le)
    ((div_le_one hβ).mpr hαβ) (Measure.le_iff'.mpr fun s => ?_)
  rw [smul_apply, smul_eq_mul, gaussianReal_apply 0 (toNNReal_sq_div_two_pi_ne_zero hα),
    gaussianReal_apply 0 (toNNReal_sq_div_two_pi_ne_zero hβ),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (div_nonneg hα.le hβ.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [gaussianPDFReal_def, sub_zero, sqrt_two_pi_mul_toNNReal_sq_div hα,
    sqrt_two_pi_mul_toNNReal_sq_div hβ]
  rw [← mul_assoc, show α / β * α⁻¹ = β⁻¹ by field_simp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    show -(x ^ 2) / (2 * (α ^ 2 / (2 * Real.pi))) = -(Real.pi * x ^ 2 / α ^ 2) by field_simp,
    show -(x ^ 2) / (2 * (β ^ 2 / (2 * Real.pi))) = -(Real.pi * x ^ 2 / β ^ 2) by field_simp,
    neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hα)
    (pow_le_pow_left₀ hα.le hαβ 2)

/-- Mod-one pushforward of `tvDist_gaussianReal_le_of_le` onto `UnitAddCircle` via data
processing ([Regev2009], Claim 2.2). -/
theorem tvDist_map_mod_one_gaussianReal_le_of_le {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    tvDist
      ((gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).map
        (fun x : ℝ ↦ (x : UnitAddCircle)))
      ((gaussianReal 0 ((β ^ 2 / (2 * Real.pi)).toNNReal)).map
        (fun x : ℝ ↦ (x : UnitAddCircle))) ≤ 2 * (1 - α / β) :=
  (Cslib.ForMathlib.MeasureTheory.tvDist_map_le _ _ (by fun_prop)).trans
    (tvDist_gaussianReal_le_of_le hα hαβ)

/-! ### 2. Shifted Gaussian TV distance (1-D and multivariate) -/

/-- Translating a nondegenerate one-dimensional Gaussian between means `μ₁, μ₂ : ℝ` at variance
`v ≠ 0` moves it by at most `|μ₁ - μ₂| * √(2 / (π * v))` in full-`L¹` total variation distance. -/
theorem tvDist_gaussianReal_shift_le (μ₁ μ₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist (gaussianReal μ₁ v) (gaussianReal μ₂ v) ≤
      |μ₁ - μ₂| * Real.sqrt (2 / (Real.pi * v)) := by
  wlog hle : μ₁ ≤ μ₂ generalizing μ₁ μ₂
  · rw [tvDist_comm, abs_sub_comm]
    exact this μ₂ μ₁ (le_of_not_ge hle)
  set μ : ℝ := μ₂ - μ₁
  have hμ : 0 ≤ μ := sub_nonneg.mpr hle
  have hhv : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hmap : tvDist (gaussianReal μ₁ v) (gaussianReal μ₂ v) ≤
      tvDist (gaussianReal 0 v) (gaussianReal μ v) := by
    have h := Cslib.ForMathlib.MeasureTheory.tvDist_map_le
      (gaussianReal 0 v) (gaussianReal μ v) (measurable_add_const μ₁)
    simpa only [gaussianReal_map_add_const, zero_add, sub_add_cancel, μ] using h
  have hpdf (a b x : ℝ) (h : (x - b) ^ 2 ≤ (x - a) ^ 2) :
      gaussianPDF a v x ≤ gaussianPDF b v x := by
    refine ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right h (by positivity)
  have hahn : IsHahnDecomposition (gaussianReal μ v) (gaussianReal 0 v) (Set.Iic (μ / 2)) := by
    rw [gaussianReal_of_var_ne_zero μ hv, gaussianReal_of_var_ne_zero 0 hv]
    refine isHahnDecomposition_withDensity_of_le measurableSet_Iic
      (fun x hx => hpdf μ 0 x (by nlinarith [Set.mem_Iic.mp hx]))
      (fun x hx => hpdf 0 μ x (by nlinarith [not_le.mp hx]))
  have hshift : (gaussianReal μ v).real (Set.Iic (μ / 2)) =
      (gaussianReal 0 v).real (Set.Iic (-μ / 2)) := by
    rw [show gaussianReal μ v = (gaussianReal 0 v).map (· + μ) by
          rw [gaussianReal_map_add_const, zero_add],
      map_measureReal_apply (measurable_add_const μ) measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hanti := gaussianReal_real_Iic_add_le 0 (-μ / 2) hv hμ
  rw [show -μ / 2 + μ = μ / 2 by ring] at hanti
  have hconst : 2 * (μ / Real.sqrt (2 * Real.pi * v)) =
      |μ₁ - μ₂| * Real.sqrt (2 / (Real.pi * v)) := by
    rw [abs_sub_comm, abs_of_nonneg hμ,
      show 2 * (μ / Real.sqrt (2 * Real.pi * v)) = μ * (2 / Real.sqrt (2 * Real.pi * v)) by ring]
    congr 1
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  rw [tvDist_comm (gaussianReal 0 v), tvDist_eq_two_mul_sub_of_isHahnDecomposition hahn,
    hshift] at hmap
  linarith

/-- Translating the normalized multivariate continuous Gaussian of width `s > 0` by `v : E` moves
it by at most `2 * ‖v‖ / s` in full-`L¹` total variation distance (half-`L¹` distance `‖v‖ / s`). -/
theorem tvDist_gaussianWeight_shift_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (hs : 0 < s) (v : E) :
    tvDist
      (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E)))
      ((volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))).map
        (· + v)) ≤
      2 * ‖v‖ / s := by
  by_cases hv : v = 0
  · subst v
    simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let ν₀ := volume.withDensity
    (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))
  have _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_gaussianWeight s hs
  let H : Set E := {x : E | ⟪v, x⟫ ≤ ‖v‖ ^ 2 / 2}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  have hgw (a b : E) (h : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2) :
      ENNReal.ofReal (gaussianWeight s a / s ^ finrank ℝ E) ≤
        ENNReal.ofReal (gaussianWeight s b / s ^ finrank ℝ E) := by
    refine ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_pos hs _).le)
    simp only [neg_mul, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h Real.pi_pos.le) (by positivity)
  have hahn : IsHahnDecomposition (ν₀.map (· + v)) ν₀ H := by
    change IsHahnDecomposition (Measure.map (fun x : E ↦ x + v) ν₀) ν₀ H
    rw [map_add_gaussianWeight_withDensity s v]
    refine isHahnDecomposition_withDensity_of_le hH
      (fun x hx => hgw (x - v) x (by
        linarith [norm_sub_sq_real x v, real_inner_comm v x, show ⟪v, x⟫ ≤ ‖v‖ ^ 2 / 2 from hx]))
      (fun x hx => hgw x (x - v) (by
        linarith [norm_sub_sq_real x v, real_inner_comm v x,
          not_le.mp (show ¬ ⟪v, x⟫ ≤ ‖v‖ ^ 2 / 2 from hx)]))
  set V : ℝ≥0 := ((s * ‖v‖) ^ 2 / (2 * Real.pi)).toNNReal
  have hproj : ν₀.map (fun x : E ↦ ⟪v, x⟫) = gaussianReal 0 V :=
    gaussianWeight_withDensity_map_inner s hs v
  have hμ0 : ν₀.real H = (gaussianReal 0 V).real (Set.Iic (‖v‖ ^ 2 / 2)) := by
    rw [← hproj, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    rfl
  have hμ1 : (ν₀.map (· + v)).real H = (gaussianReal 0 V).real (Set.Iic (-‖v‖ ^ 2 / 2)) := by
    rw [map_measureReal_apply (measurable_add_const v) hH, ← hproj,
      map_measureReal_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    simp only [H, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iic, inner_add_right,
      real_inner_self_eq_norm_sq]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hanti := gaussianReal_real_Iic_add_le 0 (-‖v‖ ^ 2 / 2)
    (toNNReal_sq_div_two_pi_ne_zero (mul_pos hs hn)) (sq_nonneg ‖v‖)
  rw [show -‖v‖ ^ 2 / 2 + ‖v‖ ^ 2 = ‖v‖ ^ 2 / 2 by ring,
    sqrt_two_pi_mul_toNNReal_sq_div (mul_pos hs hn)] at hanti
  have hval : 2 * (‖v‖ ^ 2 / (s * ‖v‖)) = 2 * ‖v‖ / s := by field_simp
  change tvDist ν₀ (ν₀.map (· + v)) ≤ 2 * ‖v‖ / s
  rw [tvDist_comm, tvDist_eq_two_mul_sub_of_isHahnDecomposition hahn, hμ0, hμ1]
  linarith

end ProbabilityTheory

/-! ### 3. Proper-subspace anti-concentration and spanning probability ([Regev2009], Lemma 3.15) -/

namespace ZLattice

open ProbabilityTheory

private theorem gaussianReal_unit_Icc_half_ge :
    (59 / 80 : ℝ) ≤
      (gaussianReal 0 ((1 / (2 * Real.pi)).toNNReal)).real (Set.Icc (-1 / 2) (1 / 2)) := by
  have hv₁ : (1 / (2 * Real.pi)).toNNReal ≠ 0 := by
    simpa only [one_pow] using toNNReal_sq_div_two_pi_ne_zero one_pos
  have hsqrt : Real.sqrt (2 * Real.pi * ((1 / (2 * Real.pi)).toNNReal : ℝ)) = 1 := by
    simpa only [one_pow] using sqrt_two_pi_mul_toNNReal_sq_div one_pos
  rw [Measure.real, gaussianReal_apply_eq_integral 0 hv₁,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ =>
      gaussianPDFReal_nonneg _ _ _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hint : ∫ x in (-1 / 2 : ℝ)..(1 / 2), (1 - Real.pi * x ^ 2) = 1 - Real.pi / 12 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun x : ℝ => Real.pi * x ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    simp only [smul_eq_mul, mul_one]
    ring
  have hmono : ∫ x in (-1 / 2 : ℝ)..(1 / 2), (1 - Real.pi * x ^ 2) ≤
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), gaussianPDFReal 0 ((1 / (2 * Real.pi)).toNNReal) x :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun x : ℝ => 1 - Real.pi * x ^ 2).intervalIntegrable _ _)
      ((continuous_gaussianPDFReal 0 _).intervalIntegrable _ _) fun x _ => by
        simp only [gaussianPDFReal_def, sub_zero, hsqrt, inv_one, one_mul]
        rw [Real.coe_toNNReal _ (div_nonneg zero_le_one Real.two_pi_pos.le),
          show -(x ^ 2) / (2 * (1 / (2 * Real.pi))) = -(Real.pi * x ^ 2) by field_simp]
        linarith [Real.add_one_le_exp (-(Real.pi * x ^ 2))]
  linarith [Real.pi_lt_d2]

/-- **Proper-subspace anti-concentration** ([Regev2009], Lemma 3.15): for any full-rank discrete
lattice `L`, any proper subspace `H ≠ ⊤`, `0 < ε ≤ 1 / 16`, and `2 * η_ε(L) ≤ r`, a sample from
`D_{L, r}` lies in `H` with probability at most `7 / 8`. -/
theorem discreteGaussian_mem_properSubspace_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 16)
    (hη : 2 * smoothingParameter L ε ≤ r)
    (H : Submodule ℝ E) (hH : H ≠ ⊤) :
    ((discreteGaussian L r hr 0).toOuterMeasure {v : L | (v : E) ∈ H}).toReal ≤ 7 / 8 := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp hH)
  let z : E := ‖w‖⁻¹ • w
  have hz_norm : ‖z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have hz_orth : ∀ x ∈ H, ⟪z, x⟫ = 0 := fun x hx => by
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      Submodule.inner_right_of_mem_orthogonal hx hw_mem, mul_zero]
  let α : ℝ := r / Real.sqrt 3
  have hα : 0 < α := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgap : 1 / Real.sqrt (1 / r ^ 2 + (‖z‖ / α) ^ 2) = r / 2 := by
    have hsum : 1 / r ^ 2 + (‖z‖ / α) ^ 2 = (2 / r) ^ 2 := by
      simp only [α, hz_norm, div_pow, one_pow, hsq3]
      field_simp
      ring
    rw [hsum, Real.sqrt_sq (by positivity), one_div_div]
  have hvar : (r * ‖z‖) ^ 2 + α ^ 2 = (2 * α) ^ 2 := by
    simp only [α, hz_norm, mul_one, mul_pow, div_pow, hsq3]
    ring
  have htv := tvDist_conv_map_inner_discreteGaussian_le_of_smoothingParameter_le L r α hr hα 0 z
    ε hε0 (by linarith) (by linarith [hgap])
  rw [neg_zero, hvar] at htv
  let μX : Measure ℝ :=
    (((discreteGaussian L r hr 0).toMeasure.map (fun v : L ↦ (v : E) + 0)).map (fun x ↦ ⟪z, x⟫))
  let μY : Measure ℝ := gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)
  let μZ : Measure ℝ := gaussianReal 0 (((2 * α) ^ 2 / (2 * Real.pi)).toNNReal)
  let A : Set ℝ := Set.Icc (-α / 2) (α / 2)
  have habs := Cslib.ForMathlib.MeasureTheory.abs_measureReal_sub_le_tvDist_div_two
    (Measure.conv μX μY) μZ (s := A) measurableSet_Icc
  have hconv_ge : μX.real {0} * μY.real A ≤ (Measure.conv μX μY).real A := by
    have hmeas : μX {0} * μY A ≤ Measure.conv μX μY A := by
      rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Icc, ← Measure.prod_prod]
      exact measure_mono fun ⟨x, y⟩ ⟨hx, hy⟩ => by
        rwa [Set.mem_preimage, Set.mem_singleton_iff.mp hx, zero_add]
    ennreal_to_real at hmeas
    exact hmeas
  have hH_le_μX : ((discreteGaussian L r hr 0).toOuterMeasure {v : L | (v : E) ∈ H}).toReal ≤
      μX.real {0} := by
    refine ENNReal.toReal_mono (measure_ne_top μX {0}) ?_
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
      Measure.map_apply (by fun_prop) ((measurableSet_singleton 0).preimage (by fun_prop)),
      PMF.toMeasure_apply_eq_toOuterMeasure]
    exact (discreteGaussian L r hr 0).toOuterMeasure.mono fun v hv => by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, add_zero] using hz_orth (v : E) hv
  have hμY_ge : (59 / 80 : ℝ) ≤ μY.real A := by
    have hscale : μY = (gaussianReal 0 ((1 / (2 * Real.pi)).toNNReal)).map (α * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero]
      refine congrArg (gaussianReal 0) (NNReal.eq ?_)
      simp only [NNReal.coe_mul, NNReal.coe_mk,
        Real.coe_toNNReal _ (div_nonneg zero_le_one Real.two_pi_pos.le),
        Real.coe_toNNReal _ (div_nonneg (sq_nonneg α) Real.two_pi_pos.le)]
      ring
    rw [hscale, map_measureReal_apply (by fun_prop) measurableSet_Icc,
      show (α * ·) ⁻¹' A = Set.Icc (-1 / 2) (1 / 2) by
        ext x
        simp only [A, Set.mem_preimage, Set.mem_Icc, show -α / 2 = α * (-1 / 2) by ring,
          show α / 2 = α * (1 / 2) by ring, mul_le_mul_iff_right₀ hα]]
    exact gaussianReal_unit_Icc_half_ge
  have hμZ_le : μZ.real A ≤ 1 / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) <|
      (gaussianReal_le_ofReal_mul_volume 0 (toNNReal_sq_div_two_pi_ne_zero (by positivity))
        A).trans_eq <| by
        rw [sqrt_two_pi_mul_toNNReal_sq_div (by positivity), Real.volume_Icc,
          show α / 2 - -α / 2 = α by ring, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
  linarith [(abs_le.mp habs).2, mul_le_mul hH_le_μX hμY_ge (by norm_num) ENNReal.toReal_nonneg]

private theorem iid_add_eq_bind_right {α : Type*} (μ : PMF α) (a b : ℕ) :
    Cslib.Probability.PMF.iid μ (a + b) =
      (Cslib.Probability.PMF.iid μ b).bind fun ys =>
        (Cslib.Probability.PMF.iid μ a).map (fun zs => Fin.append zs ys) := by
  classical
  ext xs
  let e := (Equiv.prodComm (Fin b → α) (Fin a → α)).trans (Fin.appendEquiv a b)
  rw [PMF.bind_apply]
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
  rw [← tsum_prod' (f := fun p : (Fin b → α) × (Fin a → α) =>
    if xs = Fin.append p.2 p.1 then
      Cslib.Probability.PMF.iid μ b p.1 * Cslib.Probability.PMF.iid μ a p.2 else 0)]
  have hiff (p : (Fin b → α) × (Fin a → α)) : (xs = Fin.append p.2 p.1) ↔ p = e.symm xs := by
    rw [e.eq_symm_apply, eq_comm (a := e p)]
    rfl
  simp_rw [hiff, tsum_ite_eq]
  conv_lhs => rw [← e.apply_symm_apply xs]
  simp [e, Fin.appendEquiv_apply, Cslib.Probability.PMF.iid_apply, Fin.prod_univ_add, mul_comm]

private theorem iid_sup_span_ne_top_le {α E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (μ : PMF α) (f : α → E) (c : ℝ≥0∞)
    (hsub : ∀ H : Submodule ℝ E, H ≠ ⊤ → μ.toOuterMeasure {a | f a ∈ H} ≤ c) (m : ℕ) :
    ∀ d : ℕ, ∀ V : Submodule ℝ E, finrank ℝ E - finrank ℝ V ≤ d →
      (Cslib.Probability.PMF.iid μ (m * d)).toOuterMeasure
        {xs : Fin (m * d) → α | V ⊔ Submodule.span ℝ (Set.range (f ∘ xs)) ≠ ⊤} ≤
        (d : ℝ≥0∞) * c ^ m := by
  intro d
  induction d with
  | zero =>
    intro V hd
    simp [Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le V) (by omega))]
  | succ d ih =>
    intro V hd
    by_cases hV : V = ⊤
    · simp [hV]
    rw [Nat.mul_succ, iid_add_eq_bind_right, PMF.toOuterMeasure_bind_apply]
    let B : Set (Fin m → α) := {ys | ∀ i, ys i ∈ {a | f a ∈ V}}
    have hpoint (ys : Fin m → α) :
        Cslib.Probability.PMF.iid μ m ys *
          ((Cslib.Probability.PMF.iid μ (m * d)).map (fun zs => Fin.append zs ys)).toOuterMeasure
            {xs | V ⊔ Submodule.span ℝ (Set.range (f ∘ xs)) ≠ ⊤} ≤
        B.indicator (Cslib.Probability.PMF.iid μ m) ys +
          Cslib.Probability.PMF.iid μ m ys * ((d : ℝ≥0∞) * c ^ m) := by
      by_cases hys : ys ∈ B
      · rw [Set.indicator_of_mem hys]
        exact (mul_le_of_le_one_right zero_le
          (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)).trans le_self_add
      · rw [Set.indicator_of_notMem hys, zero_add, PMF.toOuterMeasure_map_apply]
        obtain ⟨i₀, hi₀⟩ : ∃ i, f (ys i) ∉ V := by
          simpa only [B, Set.mem_ofPred_eq, not_forall] using hys
        let V' : Submodule ℝ E := V ⊔ Submodule.span ℝ (Set.range (f ∘ ys))
        have hfin : finrank ℝ V < finrank ℝ V' :=
          Submodule.finrank_lt_finrank_of_lt <| lt_of_le_of_ne le_sup_left fun hEq =>
            hi₀ (hEq ▸ Submodule.mem_sup_right (Submodule.subset_span ⟨i₀, rfl⟩))
        have hpre : (fun zs : Fin (m * d) → α => Fin.append zs ys) ⁻¹'
              {xs | V ⊔ Submodule.span ℝ (Set.range (f ∘ xs)) ≠ ⊤} =
            {zs : Fin (m * d) → α | V' ⊔ Submodule.span ℝ (Set.range (f ∘ zs)) ≠ ⊤} := by
          ext zs
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, not_iff_not]
          have hrange : Set.range (f ∘ Fin.append zs ys) =
              Set.range (f ∘ ys) ∪ Set.range (f ∘ zs) := by
            ext x
            simp only [Set.mem_range, Set.mem_union, Function.comp_apply]
            refine ⟨fun ⟨k, hk⟩ => ?_, fun h => h.elim
              (fun ⟨j, hj⟩ => ⟨Fin.natAdd _ j, by simpa using hj⟩)
              (fun ⟨i, hi⟩ => ⟨Fin.castAdd _ i, by simpa using hi⟩)⟩
            exact Fin.addCases (motive := fun k => f (Fin.append zs ys k) = x → _)
              (fun i hi => .inr ⟨i, by simpa using hi⟩)
              (fun j hj => .inl ⟨j, by simpa using hj⟩) k hk
          rw [hrange, Submodule.span_union, ← sup_assoc]
        rw [hpre]
        exact mul_le_mul_of_nonneg_left (ih V' (by omega)) zero_le
    calc
      ∑' ys, Cslib.Probability.PMF.iid μ m ys *
          ((Cslib.Probability.PMF.iid μ (m * d)).map (fun zs => Fin.append zs ys)).toOuterMeasure
            {xs | V ⊔ Submodule.span ℝ (Set.range (f ∘ xs)) ≠ ⊤}
        ≤ ∑' ys, (B.indicator (Cslib.Probability.PMF.iid μ m) ys +
            Cslib.Probability.PMF.iid μ m ys * ((d : ℝ≥0∞) * c ^ m)) := tsum_le_tsum hpoint
      _ = (μ.toOuterMeasure {a | f a ∈ V}) ^ m + (d : ℝ≥0∞) * c ^ m := by
          rw [tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            Cslib.Probability.PMF.toOuterMeasure_iid_forall]
      _ ≤ c ^ m + (d : ℝ≥0∞) * c ^ m :=
          add_le_add (pow_le_pow_left' (hsub V hV) m) le_rfl
      _ = ((d + 1 : ℕ) : ℝ≥0∞) * c ^ m := by
          push_cast
          ring

/-- **Spanning probability of independent discrete Gaussian samples** ([Regev2009], Lemma 3.15):
drawing `m * finrank ℝ E` independent samples from `D_{L, r}` (via `Cslib.Probability.PMF.iid`,
the arbitrary-type independent product PMF; see `Cslib.Probability.PMF.piFin_const`), the
probability that their `ℝ`-span fails to be `⊤` is at most
`(finrank ℝ E : ℝ) * (7 / 8) ^ m`. -/
theorem discreteGaussian_pi_not_span_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 16)
    (hη : 2 * smoothingParameter L ε ≤ r) (m : ℕ) :
    ((Cslib.Probability.PMF.iid (discreteGaussian L r hr 0) (m * finrank ℝ E)).toOuterMeasure
      {xs : Fin (m * finrank ℝ E) → L |
        Submodule.span ℝ (Set.range (fun i => (xs i : E))) ≠ ⊤}).toReal ≤
      (finrank ℝ E : ℝ) * (7 / 8 : ℝ) ^ m := by
  have hsub : ∀ H : Submodule ℝ E, H ≠ ⊤ →
      (discreteGaussian L r hr 0).toOuterMeasure {v : L | (v : E) ∈ H} ≤
        ENNReal.ofReal (7 / 8) := fun H hH => by
    have hle := discreteGaussian_mem_properSubspace_le L r hr ε hε0 hε hη H hH
    rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hle
  have hbound := iid_sup_span_ne_top_le (discreteGaussian L r hr 0) (fun v : L => (v : E))
    (ENNReal.ofReal (7 / 8)) hsub m (finrank ℝ E) ⊥ (by simp)
  have hevent : {xs : Fin (m * finrank ℝ E) → L |
      (⊥ : Submodule ℝ E) ⊔ Submodule.span ℝ (Set.range ((fun v : L => (v : E)) ∘ xs)) ≠ ⊤} =
      {xs : Fin (m * finrank ℝ E) → L |
        Submodule.span ℝ (Set.range (fun i => (xs i : E))) ≠ ⊤} := by
    ext xs
    simp [Function.comp_def]
  rw [hevent] at hbound
  ennreal_to_real at hbound
  exact hbound

end ZLattice
