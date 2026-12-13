/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.QuadrantFourthDeriv.Partials
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import CslibFrontier.Foundations.Probability.Gaussian.Real

/-!
# Exact 4th-order elliptical defect geometry and exponential `K₄(ρ)` lower bound

This module proves the exact 4th-order asymptotic expansion of the 2-point discrete Borell defect
`Δ_ρ(Φ(t), Φ(t'); r φ(t), r φ(t'))` along the `ρ`-Hessian null direction `(φ(t), φ(t'))` as
`r → 0`, characterizes the compact open ellipse on which the 4th-order coefficient `C₄(t, t'; ρ)`
is positive, and deduces a sharp exponential lower bound on any global quartic constant `K₄(ρ)`
satisfying `Δ_ρ(a, b; u, v) ≤ K₄(ρ) u² v²`.

## Main definitions

* `ProbabilityTheory.fourthOrderBorellCoeff`: the exact 4th-order coefficient
  `C₄(t, t'; ρ) = (ρ / 24) ψ_ρ(t, t')`
  `  * [4 - ((1 - ρ) / (1 + ρ)) (t + t')² - ((1 + ρ) / (1 - ρ)) (t - t')²]`.

## Main results

* `ProbabilityTheory.tendsto_twoPointBorellDefect_div_pow_four`: along the `ρ`-Hessian null
  direction `(r φ(t), r φ(t'))`, `Δ_ρ / r⁴ → C₄(t, t'; ρ)` as `r → 0`.
* `ProbabilityTheory.fourthOrderBorellCoeff_pos_iff`: `C₄(t, t'; ρ) > 0` if and only if
  `((1 - ρ) / (1 + ρ)) (t + t')² + ((1 + ρ) / (1 - ρ)) (t - t')² < 4`.
* `ProbabilityTheory.sq_lt_of_fourthOrderBorellCoeff_pos`: every point in the positive ellipse
  satisfies `t², t'² < 2 (1 + ρ²) / (1 - ρ²)`.
* `ProbabilityTheory.le_of_twoPointBorellDefect_le_mul_sq_mul_sq`: any global quartic constant `K`
  for `Δ_ρ` satisfies `max (16 (ρ / 4 - arcsin ρ / (2π)))`
  `((π ρ / (3 √(1 - ρ²))) ((1 - ρ) / (1 + 2ρ)) exp(3ρ / (1 - ρ))) ≤ K`.

## Implementation notes

The asymptotic limit uses the 4th-order ray Taylor inequality `twoPointBorellDefect_ray_taylor_le`
from `Partials` together with continuity of `defectD4` at `0` (assembled branch-by-branch via
`continuousAt_quadrantRayD4` and `borellCorrelatedAvg`). The diagonal null-direction calculation
for the exponential lower bound is factored into `fourthOrderBorellCoeff_diag_div_pdf_pow_four`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology

namespace ProbabilityTheory

open QuadrantFourthDeriv

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-- **Exact 4th-order Borell defect coefficient** along the `ρ`-Hessian null direction
`(u, v) = (r φ(t), r φ(t'))`:
`C₄(t, t'; ρ) = (ρ / 24) ψ_ρ(t, t') [4 - ((1 - ρ)/(1 + ρ))(t + t')² - ((1 + ρ)/(1 - ρ))(t - t')²]`.
-/
@[expose] noncomputable def fourthOrderBorellCoeff (ρ t t' : ℝ) : ℝ :=
  (ρ / 24) * bivariateGaussianPDF ρ t t' *
    (4 - (1 - ρ) / (1 + ρ) * (t + t') ^ 2 - (1 + ρ) / (1 - ρ) * (t - t') ^ 2)

section NullDirectionCalculus

variable {ρ a b u v : ℝ}

/-- Exact algebraic cancellation of `defectD4` at `r = 0` along `(φ(t), φ(t'))`. -/
private theorem defectD4_zero_null_dir (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (t t' : ℝ) :
    defectD4 ρ (Φ t) (Φ t') (φ t) (φ t') 0 = 24 * fourthOrderBorellCoeff ρ t t' := by
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  have h1pρ : 1 + ρ ≠ 0 := by linarith
  have h1ρ2 : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have hφ1 : φ t ≠ 0 := (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
  have hφ2 : φ t' ≠ 0 := (gaussianPDFReal_pos 0 1 t' one_ne_zero).ne'
  rw [defectD4_zero, gaussianQuantile_cdf, gaussianQuantile_cdf]
  unfold qAAAA qAAAB qAABB qABBB qBBBB bivarW fourthOrderBorellCoeff
  field_simp [h1ρ, h1pρ, h1ρ2, hφ1, hφ2]
  ring

private theorem defectD2_zero_null_dir (ρ t t' : ℝ) :
    defectD2 ρ (Φ t) (Φ t') (φ t) (φ t') 0 = 0 := by
  have hφ1 : φ t ≠ 0 := (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
  have hφ2 : φ t' ≠ 0 := (gaussianPDFReal_pos 0 1 t' one_ne_zero).ne'
  rw [defectD2_zero, gaussianQuantile_cdf, gaussianQuantile_cdf]
  unfold qAA qAB qBB
  field_simp [hφ1, hφ2]
  ring

/-- Continuity of one ray branch `quadrantRayD4` at `r = 0` when `(a, b) ∈ (0, 1)²`. -/
private theorem continuousAt_quadrantRayD4 (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (quadrantRayD4 ρ a b u v) 0 := by
  have hta : ContinuousAt (fun x => gaussianQuantile (a + x * u)) 0 :=
    (continuousAt_gaussianQuantile (by simpa using ha)).comp (by fun_prop)
  have htb : ContinuousAt (fun x => gaussianQuantile (b + x * v)) 0 :=
    (continuousAt_gaussianQuantile (by simpa using hb)).comp (by fun_prop)
  have hφa : ContinuousAt (fun x => φ (gaussianQuantile (a + x * u))) 0 :=
    (continuous_gaussianPDFReal 0 1).continuousAt.comp hta
  have hφb : ContinuousAt (fun x => φ (gaussianQuantile (b + x * v))) 0 :=
    (continuous_gaussianPDFReal 0 1).continuousAt.comp htb
  have hφa_ne : φ (gaussianQuantile (a + 0 * u)) ≠ 0 :=
    (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  have hφb_ne : φ (gaussianQuantile (b + 0 * v)) ≠ 0 :=
    (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
  unfold quadrantRayD4 qAAAA qAAAB qAABB qABBB qBBBB bivariateGaussianPDF bivarW
  fun_prop (disch := positivity)

private theorem continuousAt_defectD4_zero (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (defectD4 ρ a b u v) 0 := by
  unfold defectD4 borellCorrelatedAvg
  exact (continuousAt_const.mul
      ((continuousAt_quadrantRayD4 ha hb).add (continuousAt_quadrantRayD4 ha hb))).add
    (continuousAt_const.mul
      ((continuousAt_quadrantRayD4 ha hb).add (continuousAt_quadrantRayD4 ha hb)))

end NullDirectionCalculus

/-- **Theorem 5 (Part 1 — Exact 4th-order null-direction expansion)**: along the `ρ`-Hessian null
direction `(r φ(t), r φ(t'))`, the scaled 2-point defect converges to `C₄(t, t'; ρ)` as `r → 0`. -/
theorem tendsto_twoPointBorellDefect_div_pow_four {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (t t' : ℝ) :
    Tendsto (fun r : ℝ =>
        twoPointBorellDefect ρ (Φ t) (Φ t') (r * φ t) (r * φ t') / r ^ 4)
      (𝓝[≠] 0) (𝓝 (fourthOrderBorellCoeff ρ t t')) := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  set a := Φ t
  set b := Φ t'
  set u := φ t
  set v := φ t'
  have ha : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t,
      cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t⟩
  have hb : b ∈ Ioo (0 : ℝ) 1 :=
    ⟨cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t',
      cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t'⟩
  have hu : 0 < u := gaussianPDFReal_pos 0 1 t one_ne_zero
  have hv : 0 < v := gaussianPDFReal_pos 0 1 t' one_ne_zero
  -- Choose a radius `min δ₁ δ₂` keeping `defectD4` within `12 ε` and all four corners in `(0, 1)`.
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont := continuousAt_defectD4_zero (ρ := ρ) (u := u) (v := v) ha hb
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont (12 * ε) (by linarith)
  set δ₂ := min (min a (1 - a) / u) (min b (1 - b) / v) / 2
  have hδ₂_pos : 0 < δ₂ := by
    have h1 : 0 < min a (1 - a) := lt_min ha.1 (sub_pos.2 ha.2)
    have h2 : 0 < min b (1 - b) := lt_min hb.1 (sub_pos.2 hb.2)
    positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun r hr_ne hr_dist => ?_⟩
  rw [Real.dist_eq, sub_zero] at hr_dist
  set L := |r|
  have hL_pos : 0 < L := abs_pos.2 hr_ne
  have hL_lt1 : L < δ₁ := hr_dist.trans_le (min_le_left _ _)
  have hL_lt2 : L < δ₂ := hr_dist.trans_le (min_le_right _ _)
  -- Verify all four ray corners remain in `(0, 1)` for `x ∈ [0, L]`.
  have hL_mul {c w : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hw : 0 < w) (hδ : δ₂ ≤ min c (1 - c) / w / 2) :
      L * w < min c (1 - c) := by
    have hlt : L < min c (1 - c) / w := by linarith [div_pos (lt_min hc.1 (sub_pos.2 hc.2)) hw]
    exact (lt_div_iff₀ hw).1 hlt
  have hL_a := hL_mul ha hu (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hL_b := hL_mul hb hv (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hmem : ∀ x ∈ Icc 0 L, BorellStepMem (Ioo (0 : ℝ) 1) a b (x * u) (x * v) := fun x hx => by
    have hxu : x * u ≤ L * u := mul_le_mul_of_nonneg_right hx.2 hu.le
    have hxv : x * v ≤ L * v := mul_le_mul_of_nonneg_right hx.2 hv.le
    have hxu0 : 0 ≤ x * u := mul_nonneg hx.1 hu.le
    have hxv0 : 0 ≤ x * v := mul_nonneg hx.1 hv.le
    have ha1 := min_le_left a (1 - a)
    have ha2 := min_le_right a (1 - a)
    have hb1 := min_le_left b (1 - b)
    have hb2 := min_le_right b (1 - b)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- Apply upper and lower 4th-order Taylor bounds on `[0, L]` and use evenness in `r`.
  have hD4_band : ∀ x ∈ Icc 0 L,
      24 * fourthOrderBorellCoeff ρ t t' - 12 * ε < defectD4 ρ a b u v x ∧
        defectD4 ρ a b u v x < 24 * fourthOrderBorellCoeff ρ t t' + 12 * ε := fun x hx => by
    have hnear := hδ₁ <| by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact hx.2.trans_lt hL_lt1
    rw [Real.dist_eq, defectD4_zero_null_dir hρ0 hρ1 t t'] at hnear
    exact ⟨by linarith [(abs_lt.1 hnear).1], by linarith [(abs_lt.1 hnear).2]⟩
  have hupper := twoPointBorellDefect_ray_taylor_le hρ hL_pos.le 1 hmem
    (K := 24 * fourthOrderBorellCoeff ρ t t' + 12 * ε)
    (fun x hx => by simpa using (hD4_band x hx).2.le)
  have hlower := twoPointBorellDefect_ray_taylor_le hρ hL_pos.le (-1) hmem
    (K := -(24 * fourthOrderBorellCoeff ρ t t' - 12 * ε))
    (fun x hx => by linarith [(hD4_band x hx).1])
  rw [defectD2_zero_null_dir ρ t t'] at hupper hlower
  have heven : twoPointBorellDefect ρ a b (r * u) (r * v) =
      twoPointBorellDefect ρ a b (L * u) (L * v) := by
    rcases abs_cases r with ⟨hr, _⟩ | ⟨hr, _⟩
    · simp only [L, hr]
    · simp only [L, hr, neg_mul, twoPointBorellDefect_neg_neg]
  have hpow : r ^ 4 = L ^ 4 := (Even.pow_abs ⟨2, rfl⟩ r).symm
  rw [Real.dist_eq, heven, hpow]
  have hL4 : 0 < L ^ 4 := pow_pos hL_pos 4
  have h1 : twoPointBorellDefect ρ a b (L * u) (L * v) / L ^ 4 ≤
      fourthOrderBorellCoeff ρ t t' + ε / 2 := (div_le_iff₀ hL4).2 (by linarith)
  have h2 : fourthOrderBorellCoeff ρ t t' - ε / 2 ≤
      twoPointBorellDefect ρ a b (L * u) (L * v) / L ^ 4 := (le_div_iff₀ hL4).2 (by linarith)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- **Theorem 5 (Part 2a — Exact elliptical positive region)**: `C₄(t, t'; ρ) > 0` if and only if
`(t, t')` lies in the open ellipse
`((1 - ρ) / (1 + ρ)) (t + t')² + ((1 + ρ) / (1 - ρ)) (t - t')² < 4`. -/
theorem fourthOrderBorellCoeff_pos_iff {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (t t' : ℝ) :
    0 < fourthOrderBorellCoeff ρ t t' ↔
      (1 - ρ) / (1 + ρ) * (t + t') ^ 2 + (1 + ρ) / (1 - ρ) * (t - t') ^ 2 < 4 := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  unfold fourthOrderBorellCoeff
  have hfac : 0 < (ρ / 24) * bivariateGaussianPDF ρ t t' :=
    mul_pos (by linarith) (bivariateGaussianPDF_pos hρ t t')
  rw [mul_pos_iff_of_pos_left hfac]
  constructor <;> intro h <;> linarith

/-- **Theorem 5 (Part 2b — Compactness of the positive ellipse)**: every point in the positive
ellipse satisfies `t² < 2 (1 + ρ²) / (1 - ρ²)` and `t'² < 2 (1 + ρ²) / (1 - ρ²)`. -/
theorem sq_lt_of_fourthOrderBorellCoeff_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {t t' : ℝ}
    (h : 0 < fourthOrderBorellCoeff ρ t t') :
    t ^ 2 < 2 * (1 + ρ ^ 2) / (1 - ρ ^ 2) ∧ t' ^ 2 < 2 * (1 + ρ ^ 2) / (1 - ρ ^ 2) := by
  have hell := (fourthOrderBorellCoeff_pos_iff hρ0 hρ1 t t').1 h
  have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
  have h1p : 0 < 1 + ρ := by linarith
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hcs (x y : ℝ) :
      (x + y) ^ 2 ≤ ((1 + ρ) / (1 - ρ) + (1 - ρ) / (1 + ρ)) *
        ((1 - ρ) / (1 + ρ) * x ^ 2 + (1 + ρ) / (1 - ρ) * y ^ 2) := by
    have hsq : 0 ≤ ((1 - ρ) / (1 + ρ) * x - (1 + ρ) / (1 - ρ) * y) ^ 2 := sq_nonneg _
    have hid : ((1 + ρ) / (1 - ρ) + (1 - ρ) / (1 + ρ)) *
        ((1 - ρ) / (1 + ρ) * x ^ 2 + (1 + ρ) / (1 - ρ) * y ^ 2) - (x + y) ^ 2 =
        ((1 - ρ) / (1 + ρ) * x - (1 + ρ) / (1 - ρ) * y) ^ 2 := by
      field_simp [h1m.ne', h1p.ne']
      ring
    linarith
  have hsum : (1 + ρ) / (1 - ρ) + (1 - ρ) / (1 + ρ) = 2 * (1 + ρ ^ 2) / (1 - ρ ^ 2) := by
    field_simp [h1m.ne', h1p.ne', h1ρ2.ne']
    ring
  have hbound : ∀ x y : ℝ,
      (1 - ρ) / (1 + ρ) * x ^ 2 + (1 + ρ) / (1 - ρ) * y ^ 2 < 4 →
      ((x + y) / 2) ^ 2 < 2 * (1 + ρ ^ 2) / (1 - ρ ^ 2) := by
    intro x y hxy
    have h1 := hcs x y
    rw [hsum] at h1
    have hpos : 0 < 2 * (1 + ρ ^ 2) / (1 - ρ ^ 2) := by positivity
    have h2 : (x + y) ^ 2 < (2 * (1 + ρ ^ 2) / (1 - ρ ^ 2)) * 4 :=
      h1.trans_lt (mul_lt_mul_of_pos_left hxy hpos)
    have hquarter : ((x + y) / 2) ^ 2 = (x + y) ^ 2 / 4 := by ring
    linarith
  have ht_eq : ((t + t') + (t - t')) / 2 = t := by ring
  have ht'_eq : ((t + t') + (t' - t)) / 2 = t' := by ring
  have hdiff_sq : (t' - t) ^ 2 = (t - t') ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · simpa only [ht_eq] using hbound (t + t') (t - t') hell
  · have hell' : (1 - ρ) / (1 + ρ) * (t + t') ^ 2 + (1 + ρ) / (1 - ρ) * (t' - t) ^ 2 < 4 := by
      simpa only [hdiff_sq] using hell
    simpa only [ht'_eq] using hbound (t + t') (t' - t) hell'

/-- Closed-form evaluation of `C₄(t, t; ρ) / φ(t)⁴` at the diagonal maximizer
`t² = 3 ρ (1 + ρ) / ((1 - ρ) (1 + 2 ρ))`. -/
private theorem fourthOrderBorellCoeff_diag_div_pdf_pow_four {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht2 : t ^ 2 = 3 * ρ * (1 + ρ) / ((1 - ρ) * (1 + 2 * ρ))) :
    fourthOrderBorellCoeff ρ t t / φ t ^ 4 =
      (π * ρ / (3 * √(1 - ρ ^ 2))) * ((1 - ρ) / (1 + 2 * ρ)) * rexp (3 * ρ / (1 - ρ)) := by
  have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
  have h1p : 0 < 1 + ρ := by linarith
  have h12 : 0 < 1 + 2 * ρ := by linarith
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  have hφ4 : φ t ^ 4 = (4 * π ^ 2)⁻¹ * rexp (-2 * t ^ 2) := by
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    rw [mul_pow, inv_pow, ← Real.exp_natCast_mul]
    have hsq : √(2 * π) ^ 4 = 4 * π ^ 2 := by
      calc √(2 * π) ^ 4 = (√(2 * π) ^ 2) ^ 2 := by ring
        _ = (2 * π) ^ 2 := by rw [sq_sqrt (by positivity)]
        _ = 4 * π ^ 2 := by ring
    rw [hsq]
    congr 2
    ring
  have hq_diag : bivariateGaussianPDF ρ t t =
      (2 * π * √(1 - ρ ^ 2))⁻¹ * rexp (-(t ^ 2 / (1 + ρ))) := by
    unfold bivariateGaussianPDF
    congr 2
    have h1ρ2 : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
    rw [h1ρ2]
    field_simp [h1m.ne', h1p.ne']
    ring
  have hexp_ratio : rexp (-(t ^ 2 / (1 + ρ))) / rexp (-2 * t ^ 2) = rexp (3 * ρ / (1 - ρ)) := by
    rw [← Real.exp_sub, ht2]
    congr 1
    field_simp [h1m.ne', h1p.ne', h12.ne']
    ring
  have hfac_eq : 4 - (1 - ρ) / (1 + ρ) * (t + t) ^ 2 - (1 + ρ) / (1 - ρ) * (t - t) ^ 2 =
      4 * ((1 - ρ) / (1 + 2 * ρ)) := by
    have ht_sum : (t + t) ^ 2 = 4 * t ^ 2 := by ring
    rw [ht_sum, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero, ht2]
    field_simp [h1m.ne', h1p.ne', h12.ne']
    ring
  unfold fourthOrderBorellCoeff
  rw [hq_diag, hφ4, hfac_eq]
  have hpi : π ≠ 0 := pi_ne_zero
  have hexp_ne : rexp (-2 * t ^ 2) ≠ 0 := (exp_pos _).ne'
  calc ρ / 24 * ((2 * π * √(1 - ρ ^ 2))⁻¹ * rexp (-(t ^ 2 / (1 + ρ)))) *
        (4 * ((1 - ρ) / (1 + 2 * ρ))) / ((4 * π ^ 2)⁻¹ * rexp (-2 * t ^ 2))
      = (π * ρ / (3 * √(1 - ρ ^ 2))) * ((1 - ρ) / (1 + 2 * ρ)) *
          (rexp (-(t ^ 2 / (1 + ρ))) / rexp (-2 * t ^ 2)) := by
        field_simp [hpi, hs.ne', h12.ne', hexp_ne]
        ring
    _ = (π * ρ / (3 * √(1 - ρ ^ 2))) * ((1 - ρ) / (1 + 2 * ρ)) * rexp (3 * ρ / (1 - ρ)) := by
        rw [hexp_ratio]

/-- **Theorem 5 (Part 3 — Sharp exponential lower bound on any untruncated quartic constant
`K₄(ρ)`)**: if `Δ_ρ(a, b; u, v) ≤ K u² v²` for all feasible `a, b, u, v` with
`a ± u, b ± v ∈ [0, 1]`, then
`K ≥ max (16 (ρ / 4 - arcsin ρ / (2π)))`
`  ((π ρ / (3 √(1 - ρ²))) ((1 - ρ)/(1 + 2ρ)) exp(3ρ/(1 - ρ)))`. -/
theorem le_of_twoPointBorellDefect_le_mul_sq_mul_sq {ρ K : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hK : ∀ a b u v : ℝ,
      a + u ∈ Icc (0 : ℝ) 1 → a - u ∈ Icc (0 : ℝ) 1 →
      b + v ∈ Icc (0 : ℝ) 1 → b - v ∈ Icc (0 : ℝ) 1 →
      twoPointBorellDefect ρ a b u v ≤ K * u ^ 2 * v ^ 2) :
    max (16 * (ρ / 4 - arcsin ρ / (2 * π)))
      ((π * ρ / (3 * √(1 - ρ ^ 2))) * ((1 - ρ) / (1 + 2 * ρ)) * rexp (3 * ρ / (1 - ρ))) ≤ K := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1.le⟩
  refine max_le ?_ ?_
  · -- Branch 1: Dictator evaluation at `a = b = u = v = 1/2`.
    have hd := hK (1 / 2) (1 / 2) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    unfold twoPointBorellDefect at hd
    norm_num at hd
    rw [gaussianQuadrant_one_right ρ zero_le_one le_rfl,
      gaussianQuadrant_zero_left, gaussianQuadrant_zero_right, gaussianQuadrant_zero_left,
      gaussianQuadrant_half_half hρ, arccos_eq_pi_div_two_sub_arcsin] at hd
    have hpi : π ≠ 0 := pi_ne_zero
    have heq : (1 + ρ) / 4 * (1 + 0) + (1 - ρ) / 4 * (0 + 0) -
        (1 / 2 - (π / 2 - arcsin ρ) / (2 * π)) = ρ / 4 - arcsin ρ / (2 * π) := by
      field_simp [hpi]
      ring
    linarith [hd, heq]
  · -- Branch 2: Diagonal null-direction limit at `t = √(3ρ(1 + ρ) / ((1 - ρ)(1 + 2ρ)))`.
    set t := √(3 * ρ * (1 + ρ) / ((1 - ρ) * (1 + 2 * ρ)))
    have ha : Φ t ∈ Ioo (0 : ℝ) 1 :=
      ⟨cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t,
        cdf_lt_one (gaussianReal_absolutelyContinuous' 0 one_ne_zero) t⟩
    have hφ : 0 < φ t := gaussianPDFReal_pos 0 1 t one_ne_zero
    have hlim := tendsto_twoPointBorellDefect_div_pow_four hρ0 hρ1 t t
    have hle_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
        twoPointBorellDefect ρ (Φ t) (Φ t) (r * φ t) (r * φ t) / r ^ 4 ≤ K * φ t ^ 4 := by
      set δ := min (Φ t) (1 - Φ t) / φ t
      have hδ : 0 < δ := div_pos (lt_min ha.1 (sub_pos.2 ha.2)) hφ
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin]
        with r hr hne
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
      have hru : |r * φ t| < min (Φ t) (1 - Φ t) := by
        rw [abs_mul, abs_of_pos hφ]
        exact (lt_div_iff₀ hφ).1 hr
      have h1 := abs_lt.1 hru
      have hm1 := min_le_left (Φ t) (1 - Φ t)
      have hm2 := min_le_right (Φ t) (1 - Φ t)
      have hfeas1 : Φ t + r * φ t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hfeas2 : Φ t - r * φ t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hbound := hK (Φ t) (Φ t) (r * φ t) (r * φ t) hfeas1 hfeas2 hfeas1 hfeas2
      have hr4 : 0 < r ^ 4 := by
        have hsq : r ^ 4 = (r ^ 2) ^ 2 := by ring
        rw [hsq]
        exact sq_pos_of_pos (sq_pos_of_ne_zero hne)
      rw [div_le_iff₀ hr4]
      exact hbound.trans_eq (by ring)
    have hC4_le : fourthOrderBorellCoeff ρ t t ≤ K * φ t ^ 4 :=
      le_of_tendsto hlim hle_ev
    have hdiv : fourthOrderBorellCoeff ρ t t / φ t ^ 4 ≤ K :=
      (div_le_iff₀ (pow_pos hφ 4)).2 hC4_le
    have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
    have ht2 : t ^ 2 = 3 * ρ * (1 + ρ) / ((1 - ρ) * (1 + 2 * ρ)) := sq_sqrt (by positivity)
    rw [fourthOrderBorellCoeff_diag_div_pdf_pow_four hρ0 hρ1 ht2] at hdiv
    exact hdiv

end ProbabilityTheory
