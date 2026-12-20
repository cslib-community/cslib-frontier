/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.QuadrantFourthDeriv.Partials
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pointwise 2-point Borell defect bounds on the interior square `S_η`

This module establishes the uniform interior-square bounds on the second and fourth partials of
`Λ_ρ` and the pointwise estimates on the 2-point discrete Borell defect `Δ_ρ(a, b; u, v)`
(`ProbabilityTheory.twoPointBorellDefect`) on `S_η = [η, 1 - η]²` (`η ∈ (0, 1 / 8]`) used by the
direct discrete proof of Majority is Stablest
(`CslibFrontier.Foundations.BooleanAnalysis.DiscreteMajorityIsStablest`):

* uniform bounds `M₁₁ ≤ (√(2π) s φ(T))⁻¹` and `M₄ ≤ 6 ρ / (√(2π) s⁵ η³)` on `S_η`;
* opposite-sign negativity (`u v ≤ 0 ⇒ Δ_ρ ≤ 0`) via separate midpoint concavity and
  supermodularity of `Λ_ρ`;
* the sharpened bilinear bound `Δ_ρ ≤ (ρ / (2 √(1 - ρ²) η)) u v` via the exact rectangle-difference
  decomposition `Δ_ρ = Δ_0 + (ρ / 4) R`;
* quartic Taylor bounds in `(|u| + |v|)⁴` and `u⁴ + v⁴`;
* unbalanced-ratio negativity when `max(|u| / |v|, |v| / |u|) ≥ κ₁(ρ, η)`;
* both interpolated mixed-exponent bounds (`twoPointBorellDefect_le_mixed_zeroKappa` and
  `twoPointBorellDefect_le_mixed_rpow`).

## Main definitions

* `ProbabilityTheory.borellAspectThreshold`: the aspect-ratio threshold
  `κ₁(ρ, η) = (1 + √(1 - ρ²)) / (√(2π) ρ φ(Φ⁻¹(1 - η)))` beyond which `Δ_ρ ≤ 0` on `S_η`.
* `ProbabilityTheory.zeroKappaExponent`: the zero-`κ` interpolation exponent
  `θ₁(ρ) = (1 - ρ²) / (3 (1 + ρ²))`.
* `ProbabilityTheory.discreteBorellConst`: the sharp mixed-exponent prefactor
  `A₂*(ρ) = (ρ / 2)^((3ρ - 1) / (1 + ρ)) / (1 - ρ²)^((5 - 3ρ) / (2 (1 + ρ)))`.

## Main results

* `ProbabilityTheory.twoPointBorellDefect_le_zero_of_mul_nonpos`: opposite-sign negativity.
* `ProbabilityTheory.twoPointBorellDefect_le_bilinear`: exact bilinear mixed bound on `S_η`.
* `ProbabilityTheory.twoPointBorellDefect_le_quartic_add`,
  `ProbabilityTheory.twoPointBorellDefect_le_quartic`: quartic Taylor bounds on `S_η`.
* `ProbabilityTheory.twoPointBorellDefect_le_zero_of_unbalanced`: unbalanced-ratio negativity on
  `S_η`.
* `ProbabilityTheory.twoPointBorellDefect_le_mixed_zeroKappa`,
  `ProbabilityTheory.twoPointBorellDefect_le_mixed_rpow`: interpolated mixed-exponent bounds on
  `S_η`.

## Implementation notes

Uniform 4th-partial bounds (`FourthPolyBounds`, `FourthPartialsBounded`) and the rectangle
difference `quadrantRectDiff` are private to this module because no other module consumes them.
Four-corner domain hypotheses are transported internally via `BorellStepMem` while preserving the
flat four-hypothesis public signatures expected by `DiscreteMajorityIsStablest`.
`zeroKappaExponent` is an `abbrev` so `twoPointBorellDefect_le_mixed_zeroKappa` stays
definitionally identical to its expanded form.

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

/-! ### Uniform partial-derivative bounds on `S_η = [η, 1 - η]²` (Lemma 4.2) -/

section InteriorSquareBounds

variable {ρ η : ℝ}

/-- On `[η, 1 - η]` (`0 < η ≤ 1 / 2`), the Gaussian quantile is bounded by `Φ⁻¹(1 - η)`. -/
private theorem abs_gaussianQuantile_le_of_mem_Icc {a : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2)
    (ha : a ∈ Icc η (1 - η)) :
    |gaussianQuantile a| ≤ gaussianQuantile (1 - η) := by
  have hηI : η ∈ Ioo (0 : ℝ) 1 := ⟨hη0, by linarith⟩
  have h1ηI : 1 - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have haI : a ∈ Ioo (0 : ℝ) 1 := ⟨hη0.trans_le ha.1, ha.2.trans_lt (by linarith)⟩
  have hneg : gaussianQuantile η = -gaussianQuantile (1 - η) := by
    have h1 : Φ (-gaussianQuantile (1 - η)) = η := by
      rw [cdf_gaussianReal_neg one_ne_zero, cdf_gaussianQuantile h1ηI]
      ring
    conv_lhs => rw [← h1]
    exact gaussianQuantile_cdf _
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [← hneg]
    exact strictMonoOn_gaussianQuantile.monotoneOn hηI haI ha.1
  · exact strictMonoOn_gaussianQuantile.monotoneOn haI h1ηI ha.2

/-- Uniform bound on `qAB = ∂²Λ_ρ / ∂a∂b` when `b ∈ [η, 1 - η]`. -/
private theorem qAB_le_on_square {a b : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hb : b ∈ Icc η (1 - η)) :
    qAB ρ (gaussianQuantile a) (gaussianQuantile b) ≤
      (√(2 * π) * √(1 - ρ ^ 2) * φ (gaussianQuantile (1 - η)))⁻¹ := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  set t := gaussianQuantile a
  set t' := gaussianQuantile b
  set T := gaussianQuantile (1 - η)
  have hφt : 0 < φ t := gaussianPDFReal_pos 0 1 t one_ne_zero
  have hφt' : 0 < φ t' := gaussianPDFReal_pos 0 1 t' one_ne_zero
  have hφT : 0 < φ T := gaussianPDFReal_pos 0 1 T one_ne_zero
  have hge : φ T ≤ φ t' :=
    gaussianPDFReal_std_ge_of_abs_le (abs_gaussianQuantile_le_of_mem_Icc hη0 (by linarith) hb)
  unfold qAB
  calc bivariateGaussianPDF ρ t t' / (φ t * φ t')
      ≤ ((√(2 * π) * √(1 - ρ ^ 2))⁻¹ * φ t) / (φ t * φ t') :=
        div_le_div_of_nonneg_right (bivariateGaussianPDF_le_left hρ t t') (by positivity)
    _ = (√(2 * π) * √(1 - ρ ^ 2) * φ t')⁻¹ := by
        field_simp [hφt.ne', hφt'.ne', hs.ne']
    _ ≤ (√(2 * π) * √(1 - ρ ^ 2) * φ T)⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hge (by positivity))

/-- Polynomial prefactor bounds for `qAAAA`, `qAAAB`, and `qAABB` on `|x|, |y| ≤ T`. -/
private structure FourthPolyBounds (ρ T x y : ℝ) : Prop where
  aaaa : |-ρ * ((2 * x + ρ * bivarW ρ y x) * (x + ρ * bivarW ρ y x) +
      (1 - 2 * ρ ^ 2) / (1 - ρ ^ 2))| ≤ 6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2
  aaab : |ρ * bivarW ρ y x * (x + ρ * bivarW ρ y x) - ρ ^ 2 / (1 - ρ ^ 2)| ≤
      6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2
  aabb : |ρ ^ 2 * bivarW ρ x y * bivarW ρ y x + ρ / (1 - ρ ^ 2)| ≤
      6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2

/-- Elementary polynomial prefactor bounds for the fourth partials on `|x|, |y| ≤ T` (`T > 1`). -/
private theorem abs_fourth_poly_bounds {T x y : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hT1 : 1 < T) (hx : |x| ≤ T) (hy : |y| ≤ T) :
    FourthPolyBounds ρ T x y := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1ρ_le : 1 - ρ ^ 2 ≤ 1 := by nlinarith
  have hT0 : 0 < T := zero_lt_one.trans hT1
  have hT2 : 1 < T ^ 2 := by nlinarith
  -- Bound the building blocks `bivarW`, `x + ρ bivarW`, and `2x + ρ bivarW`.
  have hw_bound : ∀ u v : ℝ, |u| ≤ T → |v| ≤ T →
      |bivarW ρ u v| ≤ (1 + ρ) * T / (1 - ρ ^ 2) := fun u v hu hv => by
    unfold bivarW
    rw [abs_div, abs_of_pos h1ρ]
    refine div_le_div_of_nonneg_right ?_ h1ρ.le
    calc |u - ρ * v| ≤ |u| + |ρ * v| := abs_sub _ _
      _ = |u| + ρ * |v| := by rw [abs_mul, abs_of_pos hρ0]
      _ ≤ T + ρ * T := by nlinarith
      _ = (1 + ρ) * T := by ring
  have h12 : |1 - 2 * ρ ^ 2| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hshift : |x + ρ * bivarW ρ y x| ≤ (1 + ρ) * T / (1 - ρ ^ 2) := by
    have heq : x + ρ * bivarW ρ y x = ((1 - 2 * ρ ^ 2) * x + ρ * y) / (1 - ρ ^ 2) := by
      unfold bivarW
      field_simp [h1ρ.ne']
      ring
    rw [heq, abs_div, abs_of_pos h1ρ]
    refine div_le_div_of_nonneg_right ?_ h1ρ.le
    calc |(1 - 2 * ρ ^ 2) * x + ρ * y|
        ≤ |(1 - 2 * ρ ^ 2) * x| + |ρ * y| := abs_add_le _ _
      _ = |1 - 2 * ρ ^ 2| * |x| + ρ * |y| := by rw [abs_mul, abs_mul, abs_of_pos hρ0]
      _ ≤ 1 * T + ρ * T := by nlinarith [abs_nonneg x]
      _ = (1 + ρ) * T := by ring
  have h2shift : |2 * x + ρ * bivarW ρ y x| ≤ (9 / 4) * T / (1 - ρ ^ 2) := by
    have heq : 2 * x + ρ * bivarW ρ y x = x + (x + ρ * bivarW ρ y x) := by ring
    rw [heq]
    calc |x + (x + ρ * bivarW ρ y x)|
        ≤ |x| + |x + ρ * bivarW ρ y x| := abs_add_le _ _
      _ ≤ T + (1 + ρ) * T / (1 - ρ ^ 2) := add_le_add hx hshift
      _ = (2 + ρ - ρ ^ 2) * T / (1 - ρ ^ 2) := by
          field_simp [h1ρ.ne']
          ring
      _ ≤ (9 / 4) * T / (1 - ρ ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (ρ - 1 / 2)]) h1ρ.le
  have hwyx := hw_bound y x hy hx
  have hwxy := hw_bound x y hx hy
  have hden_le {c d : ℝ} (hc : |c| ≤ d) (hd : 0 ≤ d) :
      |c / (1 - ρ ^ 2)| ≤ d * T ^ 2 / (1 - ρ ^ 2) ^ 2 := by
    rw [abs_div, abs_of_pos h1ρ, div_le_div_iff₀ h1ρ (sq_pos_of_pos h1ρ)]
    have hmul : d * (1 - ρ ^ 2) ^ 2 ≤ d * T ^ 2 * (1 - ρ ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left (h1ρ_le.trans hT2.le) (mul_nonneg hd h1ρ.le)
      linarith
    have hmul' : |c| * (1 - ρ ^ 2) ^ 2 ≤ d * (1 - ρ ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    exact hmul'.trans hmul
  -- Combine the building blocks for each of the three fourth-partial prefactors.
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_neg, abs_of_pos hρ0]
    have ht1 : |(2 * x + ρ * bivarW ρ y x) * (x + ρ * bivarW ρ y x)| ≤
        (9 / 4) * (1 + ρ) * T ^ 2 / (1 - ρ ^ 2) ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul h2shift hshift (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp [h1ρ.ne'])
    have ht2 : |(1 - 2 * ρ ^ 2) / (1 - ρ ^ 2)| ≤ T ^ 2 / (1 - ρ ^ 2) ^ 2 := by
      simpa only [one_mul] using hden_le h12 zero_le_one
    have hsum : |(2 * x + ρ * bivarW ρ y x) * (x + ρ * bivarW ρ y x) +
        (1 - 2 * ρ ^ 2) / (1 - ρ ^ 2)| ≤ 6 * T ^ 2 / (1 - ρ ^ 2) ^ 2 := by
      calc _ ≤ (9 / 4) * (1 + ρ) * T ^ 2 / (1 - ρ ^ 2) ^ 2 + T ^ 2 / (1 - ρ ^ 2) ^ 2 :=
              (abs_add_le _ _).trans (add_le_add ht1 ht2)
        _ = ((9 / 4) * (1 + ρ) + 1) * T ^ 2 / (1 - ρ ^ 2) ^ 2 := by ring
        _ ≤ 6 * T ^ 2 / (1 - ρ ^ 2) ^ 2 :=
              div_le_div_of_nonneg_right (by nlinarith [sq_nonneg T]) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hsum hρ0.le).trans_eq (by ring)
  · have ht1 : |ρ * bivarW ρ y x * (x + ρ * bivarW ρ y x)| ≤
        ρ * (1 + ρ) ^ 2 * T ^ 2 / (1 - ρ ^ 2) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hρ0]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hwyx hρ0.le) hshift
        (abs_nonneg _) (by positivity)).trans_eq (by field_simp [h1ρ.ne'])
    have hρ2_le : |ρ ^ 2| ≤ ρ := by
      rw [abs_of_pos (sq_pos_of_pos hρ0)]
      nlinarith
    have ht2 := hden_le hρ2_le hρ0.le
    calc _ ≤ ρ * (1 + ρ) ^ 2 * T ^ 2 / (1 - ρ ^ 2) ^ 2 + ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2 :=
            (abs_sub _ _).trans (add_le_add ht1 ht2)
      _ = ((1 + ρ) ^ 2 + 1) * (ρ * T ^ 2) / (1 - ρ ^ 2) ^ 2 := by ring
      _ ≤ 6 * (ρ * T ^ 2) / (1 - ρ ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) (sq_nonneg _)
      _ = 6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2 := by ring
  · have ht1 : |ρ ^ 2 * bivarW ρ x y * bivarW ρ y x| ≤
        ρ ^ 2 * (1 + ρ) ^ 2 * T ^ 2 / (1 - ρ ^ 2) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hρ0)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hwxy (sq_nonneg ρ)) hwyx
        (abs_nonneg _) (by positivity)).trans_eq (by field_simp [h1ρ.ne'])
    have ht2 := hden_le (abs_of_pos hρ0).le hρ0.le
    have h1 : (1 + ρ) ^ 2 ≤ 4 := by nlinarith
    calc _ ≤ ρ ^ 2 * (1 + ρ) ^ 2 * T ^ 2 / (1 - ρ ^ 2) ^ 2 + ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2 :=
            (abs_add_le _ _).trans (add_le_add ht1 ht2)
      _ = (ρ * (1 + ρ) ^ 2 + 1) * (ρ * T ^ 2) / (1 - ρ ^ 2) ^ 2 := by ring
      _ ≤ 6 * (ρ * T ^ 2) / (1 - ρ ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) (sq_nonneg _)
      _ = 6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2 := by ring

/-- Uniform density-ratio bound `ψ_ρ(t, t') / (φ(t)^j φ(t')^k) ≤ (√(2π) s φ(T)³)⁻¹`
for `j + k = 4` and `|t|, |t'| ≤ T`. -/
private theorem bivariateGaussianPDF_div_pow_le {T t t' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht : |t| ≤ T) (ht' : |t'| ≤ T) {j k : ℕ} (hjk : j + k = 4) :
    bivariateGaussianPDF ρ t t' / (φ t ^ j * φ t' ^ k) ≤
      (√(2 * π) * √(1 - ρ ^ 2) * φ T ^ 3)⁻¹ := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  have hφT : 0 < φ T := gaussianPDFReal_pos 0 1 T one_ne_zero
  have hφt : φ T ≤ φ t := gaussianPDFReal_std_ge_of_abs_le ht
  have hφt' : φ T ≤ φ t' := gaussianPDFReal_std_ge_of_abs_le ht'
  have hφt_pos : 0 < φ t := hφT.trans_le hφt
  have hφt'_pos : 0 < φ t' := hφT.trans_le hφt'
  cases j with
  | zero =>
    have hk : k = 4 := by omega
    subst hk
    calc bivariateGaussianPDF ρ t t' / (φ t ^ 0 * φ t' ^ 4)
        ≤ ((√(2 * π) * √(1 - ρ ^ 2))⁻¹ * φ t') / (1 * φ t' ^ 4) := by
          rw [pow_zero]
          exact div_le_div_of_nonneg_right (bivariateGaussianPDF_le_right hρ t t') (by positivity)
      _ = (√(2 * π) * √(1 - ρ ^ 2) * φ t' ^ 3)⁻¹ := by field_simp [hφt'_pos.ne', hs.ne']
      _ ≤ (√(2 * π) * √(1 - ρ ^ 2) * φ T ^ 3)⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hφT.le hφt' 3) (by positivity))
  | succ j =>
    have hjk' : j + k = 3 := by omega
    calc bivariateGaussianPDF ρ t t' / (φ t ^ (j + 1) * φ t' ^ k)
        ≤ ((√(2 * π) * √(1 - ρ ^ 2))⁻¹ * φ t) / (φ t ^ (j + 1) * φ t' ^ k) :=
          div_le_div_of_nonneg_right (bivariateGaussianPDF_le_left hρ t t') (by positivity)
      _ = (√(2 * π) * √(1 - ρ ^ 2) * (φ t ^ j * φ t' ^ k))⁻¹ := by
          have h1 : φ t ^ j ≠ 0 := pow_ne_zero j hφt_pos.ne'
          have h2 : φ t' ^ k ≠ 0 := pow_ne_zero k hφt'_pos.ne'
          have h3 : φ t ^ (j + 1) = φ t * φ t ^ j := pow_succ' (φ t) j
          rw [h3]
          field_simp [hφt_pos.ne', h1, h2, hs.ne']
      _ ≤ (√(2 * π) * √(1 - ρ ^ 2) * φ T ^ 3)⁻¹ := by
          refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
          calc φ T ^ 3 = φ T ^ j * φ T ^ k := by rw [← pow_add, hjk']
            _ ≤ φ t ^ j * φ t' ^ k :=
                mul_le_mul (pow_le_pow_left₀ hφT.le hφt j) (pow_le_pow_left₀ hφT.le hφt' k)
                  (pow_nonneg hφT.le k) (pow_nonneg hφt_pos.le j)

/-- Uniform bound `M` on the absolute values of all five fourth partial derivatives of `Λ_ρ`
at quantile point `(t, t')`. -/
private structure FourthPartialsBounded (ρ t t' M : ℝ) : Prop where
  aaaa : |qAAAA ρ t t'| ≤ M
  aaab : |qAAAB ρ t t'| ≤ M
  aabb : |qAABB ρ t t'| ≤ M
  abbb : |qABBB ρ t t'| ≤ M
  bbbb : |qBBBB ρ t t'| ≤ M

/-- A uniform fourth-partial bound `M` implies the directional fourth derivative along
`(su * u, sv * v)` with `|su| = |sv| = 1` is at most `M (|u| + |v|)⁴`. -/
private theorem FourthPartialsBounded.directional_le {t t' M u v su sv : ℝ}
    (h : FourthPartialsBounded ρ t t' M) (hsu : |su| = 1) (hsv : |sv| = 1) :
    (su * u) ^ 4 * qAAAA ρ t t' + 4 * (su * u) ^ 3 * (sv * v) * qAAAB ρ t t' +
      6 * (su * u) ^ 2 * (sv * v) ^ 2 * qAABB ρ t t' +
      4 * (su * u) * (sv * v) ^ 3 * qABBB ρ t t' + (sv * v) ^ 4 * qBBBB ρ t t' ≤
      M * (|u| + |v|) ^ 4 := by
  have h1 : |su * u| = |u| := by rw [abs_mul, hsu, one_mul]
  have h2 : |sv * v| = |v| := by rw [abs_mul, hsv, one_mul]
  have hb_term : ∀ c q : ℝ, |q| ≤ M → c * q ≤ |c| * M := fun c q hq =>
    (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have t0 := hb_term ((su * u) ^ 4) _ h.aaaa
  have t1 := hb_term (4 * (su * u) ^ 3 * (sv * v)) _ h.aaab
  have t2 := hb_term (6 * (su * u) ^ 2 * (sv * v) ^ 2) _ h.aabb
  have t3 := hb_term (4 * (su * u) * (sv * v) ^ 3) _ h.abbb
  have t4 := hb_term ((sv * v) ^ 4) _ h.bbbb
  simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), h1, h2] at t0 t1 t2 t3 t4
  have hexp : M * (|u| + |v|) ^ 4 =
      |u| ^ 4 * M + 4 * |u| ^ 3 * |v| * M + 6 * |u| ^ 2 * |v| ^ 2 * M +
        4 * |u| * |v| ^ 3 * M + |v| ^ 4 * M := by ring
  linarith

/-- Uniform bound on all five fourth partial derivatives on `S_η = [η, 1 - η]²`:
each is bounded by `6 ρ T² / (√(2π) s⁵ φ(T)³) < 6 ρ / (√(2π) s⁵ η³)`. -/
private theorem abs_fourth_partials_le_on_square {t t' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (ht : |t| ≤ gaussianQuantile (1 - η)) (ht' : |t'| ≤ gaussianQuantile (1 - η)) :
    FourthPartialsBounded ρ t t' (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  have hs2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := sq_sqrt (by nlinarith)
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  set T := gaussianQuantile (1 - η)
  set M4 := 6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)
  have hT1 : 1 < T := one_lt_gaussianQuantile_one_sub hη0 hη8
  have hφT : 0 < φ T := gaussianPDFReal_pos 0 1 T one_ne_zero
  -- Exact cancellation of `T²`: `T² / φ(T)³ < 1 / η³` because `T > 1` and `T η < φ(T)`.
  have hcancel : T ^ 2 / φ T ^ 3 < 1 / η ^ 3 := by
    have hTη : T * η < φ T := mul_lt_gaussianPDFReal_gaussianQuantile_one_sub hη0 hη8
    have h1 : (T * η) ^ 3 < φ T ^ 3 := pow_lt_pow_left₀ hTη (by positivity) (by norm_num)
    rw [div_lt_div_iff₀ (pow_pos hφT 3) (pow_pos hη0 3)]
    have hT2 : 0 < T ^ 2 := sq_pos_of_pos (zero_lt_one.trans hT1)
    have hT2_lt : T ^ 2 < T ^ 3 := by nlinarith
    have h2 : T ^ 2 * η ^ 3 < T ^ 3 * η ^ 3 := mul_lt_mul_of_pos_right hT2_lt (pow_pos hη0 3)
    have h3 : (T * η) ^ 3 = T ^ 3 * η ^ 3 := by ring
    linarith
  have hbase_step : (√(2 * π) * √(1 - ρ ^ 2) * φ T ^ 3)⁻¹ *
      (6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2) ≤ M4 := by
    have h5 : √(1 - ρ ^ 2) ^ 5 = √(1 - ρ ^ 2) * (1 - ρ ^ 2) ^ 2 := by
      calc √(1 - ρ ^ 2) ^ 5 = √(1 - ρ ^ 2) * (√(1 - ρ ^ 2) ^ 2) ^ 2 := by ring
        _ = √(1 - ρ ^ 2) * (1 - ρ ^ 2) ^ 2 := by rw [hs2]
    have heq : (√(2 * π) * √(1 - ρ ^ 2) * φ T ^ 3)⁻¹ * (6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2) =
        (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5)) * (T ^ 2 / φ T ^ 3) := by
      rw [h5]
      field_simp [hs.ne', h1ρ.ne', hφT.ne']
    have heq2 : M4 = (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5)) * (1 / η ^ 3) := by
      simp only [M4]
      field_simp [hs.ne', hη0.ne']
    rw [heq, heq2]
    exact mul_le_mul_of_nonneg_left hcancel.le (by positivity)
  have hcomb : ∀ (P : ℝ) (j k : ℕ), j + k = 4 →
      |P| ≤ 6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2 →
      |P * bivariateGaussianPDF ρ t t' / (φ t ^ j * φ t' ^ k)| ≤ M4 := by
    intro P j k hjk hP
    have hq_pos : 0 < bivariateGaussianPDF ρ t t' / (φ t ^ j * φ t' ^ k) :=
      div_pos (bivariateGaussianPDF_pos hρ t t')
        (mul_pos (pow_pos (gaussianPDFReal_pos 0 1 t one_ne_zero) j)
          (pow_pos (gaussianPDFReal_pos 0 1 t' one_ne_zero) k))
    rw [mul_div_assoc, abs_mul, abs_of_pos hq_pos]
    calc |P| * (bivariateGaussianPDF ρ t t' / (φ t ^ j * φ t' ^ k))
        ≤ (6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2) * (√(2 * π) * √(1 - ρ ^ 2) * φ T ^ 3)⁻¹ :=
          mul_le_mul hP (bivariateGaussianPDF_div_pow_le hρ0 hρ1 ht ht' hjk)
            hq_pos.le (by positivity)
      _ = (√(2 * π) * √(1 - ρ ^ 2) * φ T ^ 3)⁻¹ * (6 * ρ * T ^ 2 / (1 - ρ ^ 2) ^ 2) :=
          mul_comm _ _
      _ ≤ M4 := hbase_step
  have hpb1 := abs_fourth_poly_bounds hρ0 hρ1 hT1 ht ht'
  have hpb2 := abs_fourth_poly_bounds hρ0 hρ1 hT1 ht' ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [qAAAA, pow_zero, mul_one] using hcomb _ 4 0 rfl hpb1.aaaa
  · simpa only [qAAAB, pow_one] using hcomb _ 3 1 rfl hpb1.aaab
  · exact hcomb _ 2 2 rfl hpb1.aabb
  · simpa only [qABBB, pow_one] using hcomb _ 1 3 rfl hpb2.aaab
  · simpa only [qBBBB, pow_zero, one_mul] using hcomb _ 0 4 rfl hpb2.aaaa

end InteriorSquareBounds

/-! ### Midpoint concavity and rectangle-difference decomposition -/

section RectDecomposition

variable {ρ a b u v : ℝ}

/-- The 2D rectangle second difference
`R(a, b; u, v) = Λ_ρ(a + u, b + v) - Λ_ρ(a + u, b - v) - Λ_ρ(a - u, b + v) + Λ_ρ(a - u, b - v)`. -/
private noncomputable def quadrantRectDiff (ρ a b u v : ℝ) : ℝ :=
  gaussianQuadrant ρ (a + u) (b + v) - gaussianQuadrant ρ (a + u) (b - v) -
    gaussianQuadrant ρ (a - u) (b + v) + gaussianQuadrant ρ (a - u) (b - v)

/-- Separate midpoint concavity of `Λ_ρ` in its first argument on `(0, 1)`. -/
private theorem gaussianQuadrant_midpoint_concavity_left (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (h0 : 0 ≤ u) (hap : a + u ∈ Ioo (0 : ℝ) 1) (ham : a - u ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    gaussianQuadrant ρ (a + u) b + gaussianQuadrant ρ (a - u) b -
      2 * gaussianQuadrant ρ a b ≤ 0 := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  let h : ℝ → ℝ := fun r =>
    gaussianQuadrant ρ (a + r) b + gaussianQuadrant ρ (a - r) b - 2 * gaussianQuadrant ρ a b
  have hmem : ∀ r ∈ Icc 0 u, a + r ∈ Ioo (0 : ℝ) 1 ∧ a - r ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    ⟨⟨by linarith [ham.1, hr.1], by linarith [hap.2, hr.2]⟩,
      ⟨by linarith [ham.1, hr.2], by linarith [hap.2, hr.1]⟩⟩
  -- Differentiate `r ↦ Λ_ρ(a + r, b) + Λ_ρ(a - r, b) - 2 Λ_ρ(a, b)` on `[0, u]`.
  have hderiv : ∀ r ∈ Icc 0 u, HasDerivAt h
      (deriv (fun α => gaussianQuadrant ρ α b) (a + r) -
        deriv (fun α => gaussianQuadrant ρ α b) (a - r)) r := fun r hr => by
    have h1 := (hasDerivAt_gaussianQuadrant_left hρ (hmem r hr).1 hb).comp r
      ((hasDerivAt_id r).const_add a)
    have h2 := (hasDerivAt_gaussianQuadrant_left hρ (hmem r hr).2 hb).comp r
      ((hasDerivAt_id r).const_sub a)
    rw [deriv_gaussianQuadrant_left hρ (hmem r hr).1 hb,
      deriv_gaussianQuadrant_left hρ (hmem r hr).2 hb]
    exact ((h1.add h2).sub_const _).congr_deriv (by ring)
  -- Because `∂²Λ_ρ / ∂a² < 0`, the first partial derivative is antitone, so `h' ≤ 0`.
  have hanti_d : AntitoneOn (fun α => deriv (fun x => gaussianQuadrant ρ x b) α)
      (Icc (a - u) (a + u)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · intro x hx
      have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨ham.1.trans_le hx.1, hx.2.trans_lt hap.2⟩
      exact (hasDerivAt_gaussianQuadrant_left_left hρ hxI hb).continuousAt.continuousWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨ham.1.trans_le hx'.1, hx'.2.trans_lt hap.2⟩
      exact (hasDerivAt_gaussianQuadrant_left_left hρ hxI hb)
        |>.differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨ham.1.trans_le hx'.1, hx'.2.trans_lt hap.2⟩
      exact (deriv_gaussianQuadrant_left_left_neg hρ0 hρ1 hxI hb).le
  have hanti : AntitoneOn h (Icc 0 u) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
      (fun r hr => (hderiv r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hderiv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        have hr' := interior_subset hr
        rw [(hderiv r hr').deriv, sub_nonpos]
        exact hanti_d ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
          ⟨by linarith [hr'.1], by linarith [hr'.2]⟩ (by linarith [hr'.1]))
  calc h u ≤ h 0 := hanti (left_mem_Icc.2 h0) (right_mem_Icc.2 h0) h0
    _ = 0 := by
        simp only [h, add_zero, sub_zero]
        ring

private theorem gaussianQuadrant_midpoint_concavity_right (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (h0 : 0 ≤ v) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hbp : b + v ∈ Ioo (0 : ℝ) 1) (hbm : b - v ∈ Ioo (0 : ℝ) 1) :
    gaussianQuadrant ρ a (b + v) + gaussianQuadrant ρ a (b - v) -
      2 * gaussianQuadrant ρ a b ≤ 0 := by
  have hρ : |ρ| ≤ 1 := (abs_lt.2 ⟨by linarith, hρ1⟩).le
  rw [gaussianQuadrant_comm hρ a (b + v), gaussianQuadrant_comm hρ a (b - v),
    gaussianQuadrant_comm hρ a b]
  exact gaussianQuadrant_midpoint_concavity_left hρ0 hρ1 h0 hbp hbm ha

/-- Mean-value representation of `quadrantRectDiff ρ a b u v` via the horizontal slice
derivative on `[a - u, a + u]`. -/
private theorem exists_quadrantRectDiff_eq_mul_sliceDeriv (hρ : |ρ| < 1)
    (hu : 0 < u) (hmem : BorellStepMem (Ioo (0 : ℝ) 1) a b u v) :
    ∃ ξ ∈ Icc (a - u) (a + u),
      quadrantRectDiff ρ a b u v =
        (deriv (fun α' => gaussianQuadrant ρ α' (b + v)) ξ -
          deriv (fun α' => gaussianQuadrant ρ α' (b - v)) ξ) * (2 * u) := by
  let ψ : ℝ → ℝ := fun α => gaussianQuadrant ρ α (b + v) - gaussianQuadrant ρ α (b - v)
  have hderiv : ∀ α ∈ Icc (a - u) (a + u),
      HasDerivAt ψ
        (deriv (fun α' => gaussianQuadrant ρ α' (b + v)) α -
          deriv (fun α' => gaussianQuadrant ρ α' (b - v)) α) α := fun α hα => by
    have hαI : α ∈ Ioo (0 : ℝ) 1 := ⟨hmem.sub_left.1.trans_le hα.1, hα.2.trans_lt hmem.add_left.2⟩
    rw [deriv_gaussianQuadrant_left hρ hαI hmem.add_right,
      deriv_gaussianQuadrant_left hρ hαI hmem.sub_right]
    exact (hasDerivAt_gaussianQuadrant_left hρ hαI hmem.add_right).sub
      (hasDerivAt_gaussianQuadrant_left hρ hαI hmem.sub_right)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ
    (fun α => deriv (fun α' => gaussianQuadrant ρ α' (b + v)) α -
      deriv (fun α' => gaussianQuadrant ρ α' (b - v)) α)
    (by linarith : a - u < a + u)
    (fun α hα => (hderiv α hα).continuousAt.continuousWithinAt)
    (fun α hα => hderiv α ⟨hα.1.le, hα.2.le⟩)
  have h2u : (a + u) - (a - u) = 2 * u := by ring
  rw [h2u, eq_div_iff (by linarith : 2 * u ≠ 0)] at hslope
  refine ⟨ξ, ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
  have hR : quadrantRectDiff ρ a b u v = ψ (a + u) - ψ (a - u) := by
    simp only [quadrantRectDiff, ψ]
    ring
  linarith

/-- Upper bound `R(a, b; u, v) ≤ 4 M₁₁ u v` when `0 ≤ u, v` and `Λ_{ab} ≤ M₁₁` on
`[a - u, a + u] × [b - v, b + v]`. -/
private theorem rect_diff_le {M11 : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hmem : BorellStepMem (Ioo (0 : ℝ) 1) a b u v)
    (hM : ∀ α ∈ Icc (a - u) (a + u), ∀ β ∈ Icc (b - v) (b + v),
      qAB ρ (gaussianQuantile α) (gaussianQuantile β) ≤ M11) :
    quadrantRectDiff ρ a b u v ≤ 4 * M11 * u * v := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [quadrantRectDiff]
  rcases hv.eq_or_lt with rfl | hv_pos
  · simp [quadrantRectDiff]
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  obtain ⟨α, hα, hR⟩ := exists_quadrantRectDiff_eq_mul_sliceDeriv hρ hu_pos hmem
  have hαI : α ∈ Ioo (0 : ℝ) 1 := ⟨hmem.sub_left.1.trans_le hα.1, hα.2.trans_lt hmem.add_left.2⟩
  have hqAB_eq : ∀ β ∈ Ioo (0 : ℝ) 1,
      deriv (fun β' => deriv (fun α' => gaussianQuadrant ρ α' β') α) β =
        qAB ρ (gaussianQuantile α) (gaussianQuantile β) := fun β hβ => by
    rw [(hasDerivAt_gaussianQuadrant_left_right hρ hαI hβ).deriv]
    unfold qAB
    rw [bivariateGaussianPDF_eq_mul hρ]
    have hφ1 : φ (gaussianQuantile α) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    have hφ2 : φ (gaussianQuantile β) ≠ 0 := (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne'
    field_simp [hs.ne', hφ1, hφ2]
  obtain ⟨β, hβ, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun β' => deriv (fun α' => gaussianQuadrant ρ α' β') α)
    (fun β' => qAB ρ (gaussianQuantile α) (gaussianQuantile β'))
    (by linarith : b - v < b + v)
    (fun β' hβ' => by
      have hβI : β' ∈ Ioo (0 : ℝ) 1 :=
        ⟨hmem.sub_right.1.trans_le hβ'.1, hβ'.2.trans_lt hmem.add_right.2⟩
      exact (hasDerivAt_gaussianQuadrant_left_right hρ hαI hβI).continuousAt.continuousWithinAt)
    (fun β' hβ' => by
      have hβI : β' ∈ Ioo (0 : ℝ) 1 :=
        ⟨hmem.sub_right.1.trans hβ'.1, hβ'.2.trans hmem.add_right.2⟩
      have hd := hasDerivAt_gaussianQuadrant_left_right hρ hαI hβI
      exact hd.congr_deriv (by rw [← hd.deriv, hqAB_eq β' hβI]))
  have h2v : (b + v) - (b - v) = 2 * v := by ring
  rw [h2v, eq_div_iff (by linarith : 2 * v ≠ 0)] at hslope
  have hle := hM α hα β ⟨hβ.1.le, hβ.2.le⟩
  rw [← hslope] at hR
  nlinarith [mul_pos hu_pos hv_pos]

/-- Exact algebraic decomposition `Δ_ρ(a, b; u, v) = Δ_0(a, b; u, v) + (ρ / 4) R(a, b; u, v)`. -/
private theorem twoPointBorellDefect_eq_add_quarter_rect (ρ a b u v : ℝ) :
    twoPointBorellDefect ρ a b u v =
      ((1 / 4) * (gaussianQuadrant ρ (a + u) (b + v) + gaussianQuadrant ρ (a + u) (b - v) +
          gaussianQuadrant ρ (a - u) (b + v) + gaussianQuadrant ρ (a - u) (b - v)) -
        gaussianQuadrant ρ a b) +
      (ρ / 4) * quadrantRectDiff ρ a b u v := by
  unfold twoPointBorellDefect quadrantRectDiff
  ring

private theorem deltaZero_nonpos (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hmem : BorellStepMem (Ioo (0 : ℝ) 1) a b u v) :
    (1 / 4) * (gaussianQuadrant ρ (a + u) (b + v) + gaussianQuadrant ρ (a + u) (b - v) +
        gaussianQuadrant ρ (a - u) (b + v) + gaussianQuadrant ρ (a - u) (b - v)) -
      gaussianQuadrant ρ a b ≤ 0 := by
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hmem.sub_right.1], by linarith [hmem.add_right.2]⟩
  have h1 := gaussianQuadrant_midpoint_concavity_right hρ0 hρ1 hv hmem.add_left
    hmem.add_right hmem.sub_right
  have h2 := gaussianQuadrant_midpoint_concavity_right hρ0 hρ1 hv hmem.sub_left
    hmem.add_right hmem.sub_right
  have h3 := gaussianQuadrant_midpoint_concavity_left hρ0 hρ1 hu hmem.add_left hmem.sub_left hb
  linarith

/-- The rectangle difference `R(a, b; u, v)` is nonnegative whenever `0 ≤ u, v` and the four
corners lie in `(0, 1)²` (supermodularity of `Λ_ρ`). -/
private theorem rect_diff_nonneg (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hmem : BorellStepMem (Ioo (0 : ℝ) 1) a b u v) :
    0 ≤ quadrantRectDiff ρ a b u v := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [quadrantRectDiff]
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  obtain ⟨α, hα, hR⟩ := exists_quadrantRectDiff_eq_mul_sliceDeriv hρ hu_pos hmem
  have hαI : α ∈ Ioo (0 : ℝ) 1 := ⟨hmem.sub_left.1.trans_le hα.1, hα.2.trans_lt hmem.add_left.2⟩
  rw [hR]
  refine mul_nonneg ?_ (by linarith)
  rw [deriv_gaussianQuadrant_left hρ hαI hmem.add_right,
    deriv_gaussianQuadrant_left hρ hαI hmem.sub_right, sub_nonneg]
  refine (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
    (div_le_div_of_nonneg_right ?_ (sqrt_pos.2 (by nlinarith : 0 < 1 - ρ ^ 2)).le)
  have hqle : gaussianQuantile (b - v) ≤ gaussianQuantile (b + v) :=
    strictMonoOn_gaussianQuantile.monotoneOn hmem.sub_right hmem.add_right (by linarith)
  linarith

end RectDecomposition

/-! ### Core pointwise 2-point defect bounds on `S_η = [η, 1 - η]²` (Lemma 4.3) -/

section PointwiseBounds

variable {ρ η a b u v : ℝ}

/-- **Lemma 4.3 (Part 1 — Opposite-sign negativity)**: if `u v ≤ 0` and the four corners lie in
`(0, 1)²`, then `Δ_ρ(a, b; u, v) ≤ 0`. -/
theorem twoPointBorellDefect_le_zero_of_mul_nonpos (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hap : a + u ∈ Ioo (0 : ℝ) 1) (ham : a - u ∈ Ioo (0 : ℝ) 1)
    (hbp : b + v ∈ Ioo (0 : ℝ) 1) (hbm : b - v ∈ Ioo (0 : ℝ) 1)
    (huv : u * v ≤ 0) :
    twoPointBorellDefect ρ a b u v ≤ 0 := by
  wlog hu : 0 ≤ u generalizing u v
  · have hneg := (BorellStepMem.mk hap ham hbp hbm).neg
    rw [← twoPointBorellDefect_neg_neg]
    exact this hneg.add_left hneg.sub_left hneg.add_right hneg.sub_right
      (by nlinarith) (by linarith)
  rcases hu.eq_or_lt with rfl | hu_pos
  · -- Degenerate case `u = 0`: reduces directly to midpoint concavity in `b`.
    have ha : a ∈ Ioo (0 : ℝ) 1 := by simpa using hap
    have hbp' : b + |v| ∈ Ioo (0 : ℝ) 1 := by
      rcases abs_cases v with ⟨hv, _⟩ | ⟨hv, _⟩
      · rwa [hv]
      · rwa [hv, ← sub_eq_add_neg]
    have hbm' : b - |v| ∈ Ioo (0 : ℝ) 1 := by
      rcases abs_cases v with ⟨hv, _⟩ | ⟨hv, _⟩
      · rwa [hv]
      · rwa [hv, sub_neg_eq_add]
    have hconc := gaussianQuadrant_midpoint_concavity_right hρ0 hρ1 (abs_nonneg v) ha hbp' hbm'
    have heq : twoPointBorellDefect ρ a b 0 v =
        (1 / 2) * (gaussianQuadrant ρ a (b + |v|) + gaussianQuadrant ρ a (b - |v|) -
          2 * gaussianQuadrant ρ a b) := by
      unfold twoPointBorellDefect
      simp only [add_zero, sub_zero]
      rcases abs_cases v with ⟨hv, _⟩ | ⟨hv, _⟩ <;> rw [hv]
      · ring
      · simp only [← sub_eq_add_neg, sub_neg_eq_add]
        ring
    rw [heq]
    linarith
  · -- Case `u > 0`, `v ≤ 0`: decompose via `w = -v ≥ 0` into `Δ_0 - (ρ / 4) R ≤ 0`.
    have hv : v ≤ 0 := nonpos_of_mul_nonpos_right huv hu_pos
    set w := -v
    have hw : 0 ≤ w := by linarith
    have hmem : BorellStepMem (Ioo (0 : ℝ) 1) a b u w :=
      ⟨hap, ham, by simpa [w, ← sub_eq_add_neg] using hbm,
        by simpa [w, sub_neg_eq_add] using hbp⟩
    have hdecomp : twoPointBorellDefect ρ a b u v =
        ((1 / 4) * (gaussianQuadrant ρ (a + u) (b + w) + gaussianQuadrant ρ (a + u) (b - w) +
            gaussianQuadrant ρ (a - u) (b + w) + gaussianQuadrant ρ (a - u) (b - w)) -
          gaussianQuadrant ρ a b) -
        (ρ / 4) * quadrantRectDiff ρ a b u w := by
      have hv' : v = -w := by simp [w]
      rw [hv']
      unfold twoPointBorellDefect quadrantRectDiff
      simp only [← sub_eq_add_neg, sub_neg_eq_add]
      ring
    rw [hdecomp]
    have h0 := deltaZero_nonpos hρ0 hρ1 hu_pos.le hw hmem
    have hR := rect_diff_nonneg hρ0 hρ1 hu_pos.le hw hmem
    nlinarith

/-- **Lemma 4.3 (Part 2 — Sharpened bilinear mixed bound)**: on `S_η = [η, 1 - η]²`
(`η ∈ (0, 1/8]`), when `0 ≤ u v`, `Δ_ρ(a, b; u, v) ≤ (ρ / (2 √(1 - ρ²) η)) u v`. -/
theorem twoPointBorellDefect_le_bilinear (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η))
    (huv : 0 ≤ u * v) :
    twoPointBorellDefect ρ a b u v ≤ ρ / (2 * √(1 - ρ ^ 2) * η) * (u * v) := by
  wlog hu : 0 ≤ u generalizing u v
  · have hneg := (BorellStepMem.mk hap ham hbp hbm).neg
    rw [← twoPointBorellDefect_neg_neg, ← neg_mul_neg u v]
    exact this hneg.add_left hneg.sub_left hneg.add_right hneg.sub_right
      (by nlinarith) (by linarith)
  have hmem : BorellStepMem (Ioo (0 : ℝ) 1) a b u v :=
    (BorellStepMem.mk hap ham hbp hbm).toIoo hη0
  rcases hu.eq_or_lt with rfl | hu_pos
  · have hle := twoPointBorellDefect_le_zero_of_mul_nonpos hρ0 hρ1
      hmem.add_left hmem.sub_left hmem.add_right hmem.sub_right (by simp)
    simpa only [zero_mul, mul_zero] using hle
  · have hv : 0 ≤ v := nonneg_of_mul_nonneg_right huv hu_pos
    have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
    set M11 := (√(2 * π) * √(1 - ρ ^ 2) * φ (gaussianQuantile (1 - η)))⁻¹
    have hR := rect_diff_le hρ0 hρ1 hu_pos.le hv hmem (M11 := M11) (fun _ _ β hβ =>
      qAB_le_on_square hρ0 hρ1 hη0 hη8 ⟨hbm.1.trans hβ.1, hβ.2.trans hbp.2⟩)
    have h0 := deltaZero_nonpos hρ0 hρ1 hu_pos.le hv hmem
    have hM11_le : M11 ≤ (2 * √(1 - ρ ^ 2) * η)⁻¹ := by
      have hφ_gt : η < φ (gaussianQuantile (1 - η)) :=
        lt_gaussianPDFReal_gaussianQuantile_one_sub hη0 hη8
      have h2pi : (2 : ℝ) < √(2 * π) := by linarith [sqrt_two_pi_gt_five_halves]
      refine inv_anti₀ (by positivity) ?_
      calc 2 * √(1 - ρ ^ 2) * η ≤ √(2 * π) * √(1 - ρ ^ 2) * η := by
            have hpos : 0 ≤ √(1 - ρ ^ 2) * η := mul_nonneg hs.le hη0.le
            nlinarith
        _ ≤ √(2 * π) * √(1 - ρ ^ 2) * φ (gaussianQuantile (1 - η)) :=
            mul_le_mul_of_nonneg_left hφ_gt.le (by positivity)
    rw [twoPointBorellDefect_eq_add_quarter_rect]
    calc _ ≤ 0 + (ρ / 4) * (4 * M11 * u * v) :=
            add_le_add h0 (mul_le_mul_of_nonneg_left hR (by positivity))
      _ = ρ * M11 * (u * v) := by ring
      _ ≤ ρ * (2 * √(1 - ρ ^ 2) * η)⁻¹ * (u * v) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM11_le hρ0.le)
              (mul_nonneg hu_pos.le hv)
      _ = ρ / (2 * √(1 - ρ ^ 2) * η) * (u * v) := by rw [div_eq_mul_inv]

/-- **Lemma 4.3 (Part 3a — Quartic Taylor bound in `(|u| + |v|)⁴`)**: on `S_η = [η, 1 - η]²`,
`Δ_ρ(a, b; u, v) ≤ (1 / 24) * (6 ρ / (√(2π) s⁵ η³)) * (|u| + |v|)⁴`. -/
theorem twoPointBorellDefect_le_quartic_add (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η)) :
    twoPointBorellDefect ρ a b u v ≤
      (1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) * (|u| + |v|) ^ 4 := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  set M4 := 6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)
  have hstep : BorellStepMem (Icc η (1 - η)) a b u v := ⟨hap, ham, hbp, hbm⟩
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, BorellStepMem (Ioo (0 : ℝ) 1) a b (r * u) (r * v) :=
    fun r hr => (hstep.scale_Icc hr).toIoo hη0
  -- Bound each of the four sign-branch 4th directional derivatives by `M4 * (|u| + |v|)⁴`.
  have hd4_le : ∀ r ∈ Icc (0 : ℝ) 1, defectD4 ρ a b u v r ≤ M4 * (|u| + |v|) ^ 4 := by
    intro r hr
    have hmc := hstep.scale_Icc hr
    have hbranch : ∀ su sv : ℝ, |su| = 1 → |sv| = 1 →
        a + r * (su * u) ∈ Icc η (1 - η) → b + r * (sv * v) ∈ Icc η (1 - η) →
        quadrantRayD4 ρ a b (su * u) (sv * v) r ≤ M4 * (|u| + |v|) ^ 4 :=
      fun su sv hsu hsv ha' hb' =>
        (abs_fourth_partials_le_on_square hρ0 hρ1 hη0 hη8
          (abs_gaussianQuantile_le_of_mem_Icc hη0 (by linarith) ha')
          (abs_gaussianQuantile_le_of_mem_Icc hη0 (by linarith) hb')).directional_le hsu hsv
    exact borellCorrelatedAvg_le hρ.le
      (hbranch 1 1 (by norm_num) (by norm_num)
        (by simpa using hmc.add_left) (by simpa using hmc.add_right))
      (hbranch (-1) (-1) (by norm_num) (by norm_num)
        (by simpa [← sub_eq_add_neg] using hmc.sub_left)
        (by simpa [← sub_eq_add_neg] using hmc.sub_right))
      (hbranch 1 (-1) (by norm_num) (by norm_num)
        (by simpa using hmc.add_left) (by simpa [← sub_eq_add_neg] using hmc.sub_right))
      (hbranch (-1) 1 (by norm_num) (by norm_num)
        (by simpa [← sub_eq_add_neg] using hmc.sub_left) (by simpa using hmc.add_right))
  have hmain := twoPointBorellDefect_ray_taylor_le hρ zero_le_one 1 hmem
    (K := M4 * (|u| + |v|) ^ 4) (fun r hr => by simpa using hd4_le r hr)
  have hd2 := defectD2_zero_nonpos (a := a) (b := b) (u := u) (v := v) hρ0 hρ1
  simp only [one_mul, one_pow, mul_one] at hmain
  linarith

/-- **Lemma 4.3 (Part 3b — Quartic bound in `u⁴ + v⁴`)**: on `S_η = [η, 1 - η]²`,
`Δ_ρ(a, b; u, v) ≤ (ρ / (s⁵ η³)) (u⁴ + v⁴)`. -/
theorem twoPointBorellDefect_le_quartic (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η)) :
    twoPointBorellDefect ρ a b u v ≤
      ρ / (√(1 - ρ ^ 2) ^ 5 * η ^ 3) * (u ^ 4 + v ^ 4) := by
  have hq := twoPointBorellDefect_le_quartic_add hρ0 hρ1 hη0 hη8 hap ham hbp hbm
  have h8 : (|u| + |v|) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
    have h1 : (|u| + |v|) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
      nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
    have h2 : (u ^ 2 + v ^ 2) ^ 2 ≤ 2 * (u ^ 4 + v ^ 4) := by
      nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
    calc (|u| + |v|) ^ 4 = ((|u| + |v|) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (u ^ 2 + v ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = 4 * (u ^ 2 + v ^ 2) ^ 2 := by ring
      _ ≤ 4 * (2 * (u ^ 4 + v ^ 4)) := by linarith
      _ = 8 * (u ^ 4 + v ^ 4) := by ring
  have h2pi : (2 : ℝ) < √(2 * π) := by linarith [sqrt_two_pi_gt_five_halves]
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  have hcoeff : (1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) * 8 ≤
      ρ / (√(1 - ρ ^ 2) ^ 5 * η ^ 3) := by
    have heq : (1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) * 8 =
        (2 / √(2 * π)) * (ρ / (√(1 - ρ ^ 2) ^ 5 * η ^ 3)) := by
      field_simp [hs.ne', hη0.ne']
      ring
    rw [heq]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 h2pi.le)
  calc twoPointBorellDefect ρ a b u v
      ≤ (1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) * (8 * (u ^ 4 + v ^ 4)) :=
        hq.trans (mul_le_mul_of_nonneg_left h8 (by positivity))
    _ = ((1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) * 8) * (u ^ 4 + v ^ 4) := by
        ring
    _ ≤ ρ / (√(1 - ρ ^ 2) ^ 5 * η ^ 3) * (u ^ 4 + v ^ 4) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)

/-- The aspect-ratio threshold `κ₁(ρ, η) = (1 + √(1 - ρ²)) / (√(2π) ρ φ(Φ⁻¹(1 - η)))` beyond
which the 2-point discrete Borell defect is strictly nonpositive on `S_η`. -/
@[expose] noncomputable def borellAspectThreshold (ρ η : ℝ) : ℝ :=
  (1 + √(1 - ρ ^ 2)) / (√(2 * π) * ρ * φ (gaussianQuantile (1 - η)))

/-- The positive-cross Hessian quadratic form `u² Λ_{aa} + 2 u v Λ_{ab} + v² Λ_{bb}` is nonpositive
on `S_η = [η, 1 - η]²` whenever `u ≥ κ₁(ρ, η) v > 0`. -/
private theorem hessian_quad_nonpos_of_aspect_ge {a' b' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hratio : borellAspectThreshold ρ η * v ≤ u)
    (hb' : b' ∈ Icc η (1 - η)) :
    u ^ 2 * qAA ρ (gaussianQuantile a') (gaussianQuantile b') +
      2 * u * v * qAB ρ (gaussianQuantile a') (gaussianQuantile b') +
      v ^ 2 * qBB ρ (gaussianQuantile a') (gaussianQuantile b') ≤ 0 := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  have hs2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := sq_sqrt (by nlinarith)
  set T := gaussianQuantile (1 - η)
  have hφT_pos : 0 < φ T := gaussianPDFReal_pos 0 1 T one_ne_zero
  set X := u / φ (gaussianQuantile a')
  set Y := v / φ (gaussianQuantile b')
  have hφ1 : 0 < φ (gaussianQuantile a') := gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hφ2 : 0 < φ (gaussianQuantile b') := gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hφ1_le : φ (gaussianQuantile a') ≤ (√(2 * π))⁻¹ := by
    simpa [NNReal.coe_one, mul_one] using gaussianPDFReal_le 0 1 (gaussianQuantile a')
  have hφ2_ge : φ T ≤ φ (gaussianQuantile b') :=
    gaussianPDFReal_std_ge_of_abs_le (abs_gaussianQuantile_le_of_mem_Icc hη0 (by linarith) hb')
  -- Lower bound the rescaled ratio `X / Y` by the larger quadratic root `(1 + √(1 - ρ²)) / ρ`.
  have hXY : (1 + √(1 - ρ ^ 2)) / ρ ≤ X / Y := by
    have h1 : borellAspectThreshold ρ η ≤ u / v := (le_div_iff₀ hv_pos).2 hratio
    have h2 : √(2 * π) * φ T ≤ φ (gaussianQuantile b') / φ (gaussianQuantile a') := by
      rw [le_div_iff₀ hφ1]
      exact ((mul_le_mul_of_nonneg_left hφ1_le (by positivity)).trans_eq
        (by field_simp)).trans hφ2_ge
    calc (1 + √(1 - ρ ^ 2)) / ρ = borellAspectThreshold ρ η * (√(2 * π) * φ T) := by
          unfold borellAspectThreshold
          simp only [T] at hφT_pos ⊢
          field_simp [hρ0.ne', hφT_pos.ne']
      _ ≤ (u / v) * (φ (gaussianQuantile b') / φ (gaussianQuantile a')) :=
          mul_le_mul h1 h2 (by positivity) (div_nonneg hu_pos.le hv_pos.le)
      _ = X / Y := by
          simp only [X, Y]
          field_simp [hφ1.ne', hφ2.ne', hv_pos.ne']
  -- Factor `-ρ L² + 2 L - ρ` around its two roots `(1 ± √(1 - ρ²)) / ρ`.
  have hquad : -ρ * (X / Y) ^ 2 + 2 * (X / Y) - ρ ≤ 0 := by
    set L := X / Y
    have hroot : -ρ * L ^ 2 + 2 * L - ρ =
        -ρ * ((L - (1 + √(1 - ρ ^ 2)) / ρ) * (L - (1 - √(1 - ρ ^ 2)) / ρ)) := by
      field_simp [hρ0.ne']
      nlinarith [hs2]
    rw [hroot]
    have hf1 : 0 ≤ L - (1 + √(1 - ρ ^ 2)) / ρ := sub_nonneg.2 hXY
    have hf2 : 0 ≤ L - (1 - √(1 - ρ ^ 2)) / ρ := by
      linarith [div_le_div_of_nonneg_right (by linarith : 1 - √(1 - ρ ^ 2) ≤ 1 + √(1 - ρ ^ 2))
        hρ0.le]
    nlinarith [mul_nonneg hf1 hf2]
  have hrew : u ^ 2 * qAA ρ (gaussianQuantile a') (gaussianQuantile b') +
      2 * u * v * qAB ρ (gaussianQuantile a') (gaussianQuantile b') +
      v ^ 2 * qBB ρ (gaussianQuantile a') (gaussianQuantile b') =
      bivariateGaussianPDF ρ (gaussianQuantile a') (gaussianQuantile b') * Y ^ 2 *
        (-ρ * (X / Y) ^ 2 + 2 * (X / Y) - ρ) := by
    unfold qAA qAB qBB
    simp only [X, Y]
    field_simp [hφ1.ne', hφ2.ne', hv_pos.ne']
    ring
  rw [hrew]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (bivariateGaussianPDF_pos hρ _ _).le (sq_nonneg Y)) hquad

/-- **Lemma 4.3 (Part 4 — Unbalanced-ratio negativity)**: on `S_η = [η, 1 - η]²`, if `0 < u v`
and `|u| ≥ κ₁ |v|` or `|v| ≥ κ₁ |u|`, then `Δ_ρ(a, b; u, v) ≤ 0`. -/
theorem twoPointBorellDefect_le_zero_of_unbalanced (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η))
    (huv : 0 < u * v)
    (hunbal : borellAspectThreshold ρ η * |v| ≤ |u| ∨ borellAspectThreshold ρ η * |u| ≤ |v|) :
    twoPointBorellDefect ρ a b u v ≤ 0 := by
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  wlog hu_pos : 0 < u generalizing u v
  · have hu_neg : u < 0 := lt_of_le_of_ne (not_lt.1 hu_pos) (fun h => by simp [h] at huv)
    have hneg := (BorellStepMem.mk hap ham hbp hbm).neg
    rw [← twoPointBorellDefect_neg_neg]
    exact this hneg.add_left hneg.sub_left hneg.add_right hneg.sub_right
      (by nlinarith) (by simpa only [abs_neg] using hunbal) (by linarith)
  have hv_pos : 0 < v := pos_of_mul_pos_right huv hu_pos.le
  wlog hratio : borellAspectThreshold ρ η * v ≤ u generalizing a b u v
  · rw [← twoPointBorellDefect_comm hρ.le]
    have hother : borellAspectThreshold ρ η * u ≤ v := by
      rw [abs_of_pos hu_pos, abs_of_pos hv_pos] at hunbal
      exact hunbal.resolve_left hratio
    exact this hbp hbm hap ham (by linarith)
      (Or.inl (by rwa [abs_of_pos hu_pos, abs_of_pos hv_pos])) hv_pos hu_pos hother
  -- Show each of the four branches of `defectD2` is nonpositive on `[0, 1]`.
  have hstep : BorellStepMem (Icc η (1 - η)) a b u v := ⟨hap, ham, hbp, hbm⟩
  have hQ_neg : ∀ a' b' : ℝ,
      u ^ 2 * qAA ρ (gaussianQuantile a') (gaussianQuantile b') -
        2 * u * v * qAB ρ (gaussianQuantile a') (gaussianQuantile b') +
        v ^ 2 * qBB ρ (gaussianQuantile a') (gaussianQuantile b') ≤ 0 := fun a' b' => by
    unfold qAA qAB qBB
    have hq : 0 ≤ bivariateGaussianPDF ρ (gaussianQuantile a') (gaussianQuantile b') :=
      (bivariateGaussianPDF_pos hρ _ _).le
    have h1 : 0 ≤ φ (gaussianQuantile a') := gaussianPDFReal_nonneg 0 1 _
    have h2 : 0 ≤ φ (gaussianQuantile b') := gaussianPDFReal_nonneg 0 1 _
    have ht1 : 0 ≤ u ^ 2 * (ρ * bivariateGaussianPDF ρ (gaussianQuantile a') (gaussianQuantile b') /
        φ (gaussianQuantile a') ^ 2) := by positivity
    have ht2 : 0 ≤ 2 * u * v * (bivariateGaussianPDF ρ (gaussianQuantile a') (gaussianQuantile b') /
        (φ (gaussianQuantile a') * φ (gaussianQuantile b'))) := by positivity
    have ht3 : 0 ≤ v ^ 2 * (ρ * bivariateGaussianPDF ρ (gaussianQuantile a') (gaussianQuantile b') /
        φ (gaussianQuantile b') ^ 2) := by positivity
    simp only [neg_mul, neg_div]
    linarith
  have hd2_nonpos : ∀ r ∈ Icc (0 : ℝ) 1, defectD2 ρ a b u v r ≤ 0 := fun r hr => by
    have hmc := hstep.scale_Icc hr
    refine borellCorrelatedAvg_le hρ.le ?_ ?_ ?_ ?_
    · simpa only [quadrantRayD2, one_mul] using
        hessian_quad_nonpos_of_aspect_ge (a' := a + r * u)
          hρ0 hρ1 hη0 hη8 hu_pos hv_pos hratio hmc.add_right
    · simpa only [quadrantRayD2, neg_mul, one_mul, neg_sq, mul_neg, neg_neg,
        ← sub_eq_add_neg] using
        hessian_quad_nonpos_of_aspect_ge (a' := a - r * u)
          hρ0 hρ1 hη0 hη8 hu_pos hv_pos hratio hmc.sub_right
    · simpa only [quadrantRayD2, one_mul, neg_mul, mul_neg, neg_sq, ← sub_eq_add_neg] using
        hQ_neg (a + r * u) (b - r * v)
    · simpa only [quadrantRayD2, one_mul, neg_mul, mul_neg, neg_sq, ← sub_eq_add_neg] using
        hQ_neg (a - r * u) (b + r * v)
  -- Integrate `defectD2 ≤ 0` twice from `r = 0` to `r = 1`.
  exact twoPointBorellDefect_le_zero_of_defectD2_nonpos hρ
    (fun r hr => (hstep.scale_Icc hr).toIoo hη0) hd2_nonpos

/-! ### Interpolated mixed-exponent pointwise bounds (Lemma 4.3, Part 5) -/

/-- A strictly positive 2-point Borell defect forces `0 < u * v`. -/
private theorem mul_pos_of_twoPointBorellDefect_pos (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η))
    (hpos : 0 < twoPointBorellDefect ρ a b u v) : 0 < u * v := by
  by_contra hle
  push Not at hle
  have hmem := (BorellStepMem.mk hap ham hbp hbm).toIoo hη0
  linarith [twoPointBorellDefect_le_zero_of_mul_nonpos hρ0 hρ1
    hmem.add_left hmem.sub_left hmem.add_right hmem.sub_right hle]

/-- Combine `x ^ p * x ^ q = x ^ r` for `0 < x` and `p + q = r`. -/
private theorem rpow_mul_rpow_of_add_eq {x p q r : ℝ} (hx : 0 < x) (h : p + q = r) :
    x ^ p * x ^ q = x ^ r := by
  rw [← Real.rpow_add hx, h]

/-- Geometric interpolation: if `0 < x` satisfies `x ≤ A` and `x ≤ B`, then
`x ≤ A ^ (1 - θ) * B ^ θ` for every `θ ∈ [0, 1]`. -/
private theorem le_rpow_mul_rpow_of_le {x A B θ : ℝ} (hx : 0 < x)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hA : x ≤ A) (hB : x ≤ B) :
    x ≤ A ^ (1 - θ) * B ^ θ := by
  calc x = x ^ (1 - θ) * x ^ θ := by
        rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
    _ ≤ A ^ (1 - θ) * B ^ θ :=
        mul_le_mul (Real.rpow_le_rpow hx.le hA (sub_nonneg.2 hθ1))
          (Real.rpow_le_rpow hx.le hB hθ0) (Real.rpow_nonneg hx.le _)
          (Real.rpow_nonneg (hx.le.trans hA) _)

/-- The zero-`κ` interpolation exponent `θ₁(ρ) = (1 - ρ²) / (3 (1 + ρ²))`. -/
noncomputable abbrev zeroKappaExponent (ρ : ℝ) : ℝ :=
  (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))

/-- **Lemma 4.3 (Part 5a — Zero-`κ` interpolated mixed bound)**: with
`θ₁ = zeroKappaExponent ρ = (1 - ρ²) / (3 (1 + ρ²)) ∈ (0, 1 / 3)`, on `S_η = [η, 1 - η]²`:
`Δ_ρ(a, b; u, v) ≤ 2^{-(1 - θ₁)} (ρ / (s^{1 + 4θ₁} η^{1 + 2θ₁}))`
`  (|u|^{1 + 3θ₁}|v|^{1 - θ₁} + |u|^{1 - θ₁}|v|^{1 + 3θ₁})`. -/
theorem twoPointBorellDefect_le_mixed_zeroKappa (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η)) :
    twoPointBorellDefect ρ a b u v ≤
      (2 : ℝ) ^ (-(1 - zeroKappaExponent ρ)) *
        (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * zeroKappaExponent ρ) *
          η ^ (1 + 2 * zeroKappaExponent ρ))) *
        (|u| ^ (1 + 3 * zeroKappaExponent ρ) * |v| ^ (1 - zeroKappaExponent ρ) +
          |u| ^ (1 - zeroKappaExponent ρ) * |v| ^ (1 + 3 * zeroKappaExponent ρ)) := by
  set θ₁ := zeroKappaExponent ρ
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  have hθ0 : 0 < θ₁ := div_pos (by nlinarith) (by positivity)
  have hθ1 : θ₁ < 1 / 3 := by
    simp only [θ₁, zeroKappaExponent]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  by_cases hpos : twoPointBorellDefect ρ a b u v ≤ 0
  · exact hpos.trans (by positivity)
  push Not at hpos
  -- Collect the bilinear and quartic bounds, which both apply because `Δ_ρ > 0 ⇒ u v > 0`.
  have huv_pos := mul_pos_of_twoPointBorellDefect_pos hρ0 hρ1 hη0 hap ham hbp hbm hpos
  have huv_abs : u * v = |u| * |v| := by rw [← abs_mul, abs_of_pos huv_pos]
  have hb := twoPointBorellDefect_le_bilinear hρ0 hρ1 hη0 hη8 hap ham hbp hbm huv_pos.le
  rw [huv_abs] at hb
  have hq := twoPointBorellDefect_le_quartic hρ0 hρ1 hη0 hη8 hap ham hbp hbm
  have hu_pos : 0 < |u| := abs_pos.2 (left_ne_zero_of_mul huv_pos.ne')
  have hv_pos : 0 < |v| := abs_pos.2 (right_ne_zero_of_mul huv_pos.ne')
  have hsub : (u ^ 4 + v ^ 4) ^ θ₁ ≤ |u| ^ (4 * θ₁) + |v| ^ (4 * θ₁) := by
    have hu4 : u ^ 4 = |u| ^ (4 : ℝ) := by rw [Real.rpow_ofNat, Even.pow_abs ⟨2, rfl⟩]
    have hv4 : v ^ 4 = |v| ^ (4 : ℝ) := by rw [Real.rpow_ofNat, Even.pow_abs ⟨2, rfl⟩]
    rw [hu4, hv4]
    refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hθ0.le
      (by linarith)).trans_eq ?_
    rw [← Real.rpow_mul (abs_nonneg u), ← Real.rpow_mul (abs_nonneg v)]
  -- Interpolate `(bilinear)^{1 - θ₁} * (quartic)^{θ₁}` and combine exponents.
  calc twoPointBorellDefect ρ a b u v
      ≤ (ρ / (2 * √(1 - ρ ^ 2) * η) * (|u| * |v|)) ^ (1 - θ₁) *
          (ρ / (√(1 - ρ ^ 2) ^ 5 * η ^ 3) * (u ^ 4 + v ^ 4)) ^ θ₁ :=
        le_rpow_mul_rpow_of_le hpos hθ0.le (by linarith) hb hq
    _ ≤ (ρ / (2 * √(1 - ρ ^ 2) * η) * (|u| * |v|)) ^ (1 - θ₁) *
          ((ρ / (√(1 - ρ ^ 2) ^ 5 * η ^ 3)) ^ θ₁ * (|u| ^ (4 * θ₁) + |v| ^ (4 * θ₁))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Real.mul_rpow (by positivity) (by positivity)]
        gcongr
    _ = (2 : ℝ) ^ (-(1 - θ₁)) *
          (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁))) *
          (|u| ^ (1 + 3 * θ₁) * |v| ^ (1 - θ₁) + |u| ^ (1 - θ₁) * |v| ^ (1 + 3 * θ₁)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (abs_nonneg u) (abs_nonneg v),
          Real.div_rpow hρ0.le (by positivity), Real.mul_rpow (by positivity) hη0.le,
          Real.mul_rpow (by norm_num) hs.le, Real.div_rpow hρ0.le (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast √(1 - ρ ^ 2) 5, ← Real.rpow_mul hs.le,
          ← Real.rpow_natCast η 3, ← Real.rpow_mul hη0.le, Real.rpow_neg (by norm_num)]
        have hρ_comb := rpow_mul_rpow_of_add_eq hρ0 (sub_add_cancel 1 θ₁)
        have hs_comb := rpow_mul_rpow_of_add_eq hs (by
          push_cast
          ring : (1 - θ₁) + (5 : ℕ) * θ₁ = 1 + 4 * θ₁)
        have hη_comb := rpow_mul_rpow_of_add_eq hη0 (by
          push_cast
          ring : (1 - θ₁) + (3 : ℕ) * θ₁ = 1 + 2 * θ₁)
        have hu_comb := rpow_mul_rpow_of_add_eq hu_pos (by ring : (1 - θ₁) + 4 * θ₁ = 1 + 3 * θ₁)
        have hv_comb := rpow_mul_rpow_of_add_eq hv_pos (by ring : (1 - θ₁) + 4 * θ₁ = 1 + 3 * θ₁)
        have hconst :
            ρ ^ (1 - θ₁) / ((2 : ℝ) ^ (1 - θ₁) * √(1 - ρ ^ 2) ^ (1 - θ₁) * η ^ (1 - θ₁)) *
              (ρ ^ θ₁ / (√(1 - ρ ^ 2) ^ ((5 : ℕ) * θ₁) * η ^ ((3 : ℕ) * θ₁))) =
            ((2 : ℝ) ^ (1 - θ₁))⁻¹ * (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁))) := by
          rw [div_mul_div_comm, hρ_comb, Real.rpow_one]
          have h2ne : (2 : ℝ) ^ (1 - θ₁) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
          have hdn : √(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁) ≠ 0 := by positivity
          rw [← hs_comb, ← hη_comb] at hdn ⊢
          field_simp [h2ne, hdn]
        have huv_exp : |u| ^ (1 - θ₁) * |v| ^ (1 - θ₁) * (|u| ^ (4 * θ₁) + |v| ^ (4 * θ₁)) =
            |u| ^ (1 + 3 * θ₁) * |v| ^ (1 - θ₁) + |u| ^ (1 - θ₁) * |v| ^ (1 + 3 * θ₁) := by
          rw [← hu_comb, ← hv_comb]
          ring
        rw [← hconst, ← huv_exp]
        ring

/-- The **sharp mixed-exponent prefactor** `A₂*(ρ)` for the direct discrete Borell and
Majority is Stablest theorem:
`A₂*(ρ) = (ρ / 2)^((3ρ - 1) / (1 + ρ)) / (1 - ρ²)^((5 - 3ρ) / (2 (1 + ρ)))`. -/
@[expose] noncomputable def discreteBorellConst (ρ : ℝ) : ℝ :=
  (ρ / 2) ^ ((3 * ρ - 1) / (1 + ρ)) / (1 - ρ ^ 2) ^ ((5 - 3 * ρ) / (2 * (1 + ρ)))

/-- Positivity of `discreteBorellConst ρ` for `ρ ∈ (0, 1)`. -/
theorem discreteBorellConst_pos (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < discreteBorellConst ρ := by
  unfold discreteBorellConst
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  positivity

/-- Balanced quartic bound on `S_η = [η, 1 - η]²`: whenever `0 < Δ_ρ(a, b; u, v)`, the aspect
ratio is bounded by `κ₁(ρ, η) < 2 / (√(2π) ρ η)`, yielding `Δ_ρ ≤ (2 / (ρ s⁵ η⁵)) u² v²`. -/
private theorem twoPointBorellDefect_le_balanced_quartic
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η))
    (hpos : 0 < twoPointBorellDefect ρ a b u v) :
    twoPointBorellDefect ρ a b u v ≤
      2 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5) * (u ^ 2 * v ^ 2) := by
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  have huv_pos := mul_pos_of_twoPointBorellDefect_pos hρ0 hρ1 hη0 hap ham hbp hbm hpos
  set κ := borellAspectThreshold ρ η
  -- Because `Δ_ρ > 0`, unbalanced negativity forces both `|u| < κ |v|` and `|v| < κ |u|`.
  have hbal1 : |u| < κ * |v| := by
    by_contra hge
    push Not at hge
    linarith [twoPointBorellDefect_le_zero_of_unbalanced hρ0 hρ1 hη0 hη8
      hap ham hbp hbm huv_pos (Or.inl hge)]
  have hbal2 : |v| < κ * |u| := by
    by_contra hge
    push Not at hge
    linarith [twoPointBorellDefect_le_zero_of_unbalanced hρ0 hρ1 hη0 hη8
      hap ham hbp hbm huv_pos (Or.inr hge)]
  -- Bracket the aspect-ratio threshold: `1 < κ < 2 / (√(2π) ρ η)`.
  set T := gaussianQuantile (1 - η)
  have hT1 : 1 < T := one_lt_gaussianQuantile_one_sub hη0 hη8
  have hφT_pos : 0 < φ T := gaussianPDFReal_pos 0 1 T one_ne_zero
  have hκ_gt_one : 1 < κ := by
    unfold κ borellAspectThreshold
    rw [one_lt_div (by positivity)]
    have h1 := sqrt_two_pi_mul_gaussianPDFReal_lt_one (by linarith : T ≠ 0)
    have h2 : √(2 * π) * ρ * φ T < 1 := by
      calc √(2 * π) * ρ * φ T = ρ * (√(2 * π) * φ T) := by ring
        _ < 1 * 1 := mul_lt_mul' hρ1.le h1 (by positivity) zero_lt_one
        _ = 1 := one_mul 1
    linarith
  have hκ_lt : κ < 2 / (√(2 * π) * ρ * η) := by
    unfold κ borellAspectThreshold
    have hφ_gt : η < φ T := lt_gaussianPDFReal_gaussianQuantile_one_sub hη0 hη8
    have hs_lt : √(1 - ρ ^ 2) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      nlinarith
    exact (div_lt_div_of_pos_right (by linarith) (by positivity)).trans
      (div_lt_div_of_pos_left two_pos (by positivity)
        (mul_lt_mul_of_pos_left hφ_gt (by positivity)))
  -- Convert `(|u| + |v|)⁴` into `16 κ² u² v²` and absorb `16 / ((2π) √(2π)) ≤ 2`.
  have hsum4_le : (|u| + |v|) ^ 4 ≤ 16 * κ ^ 2 * (u ^ 2 * v ^ 2) := by
    have hκ_pos : 0 < κ := zero_lt_one.trans hκ_gt_one
    have hprod_le : (|u| + |v|) ^ 2 ≤ 4 * κ * (|u| * |v|) := by
      have h1 : 0 ≤ (κ * |v| - |u|) * (κ * |u| - |v|) := mul_nonneg (by linarith) (by linarith)
      have h2 : |u| ^ 2 + |v| ^ 2 ≤ (κ + κ⁻¹) * (|u| * |v|) := by
        have hκ_eq : (κ + κ⁻¹) * (|u| * |v|) = (κ ^ 2 + 1) * (|u| * |v|) / κ := by
          field_simp [hκ_pos.ne']
        rw [hκ_eq, le_div_iff₀ hκ_pos]
        nlinarith
      have h3 : κ + 2 + κ⁻¹ ≤ 4 * κ := by linarith [inv_le_one_of_one_le₀ hκ_gt_one.le]
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (abs_nonneg u) (abs_nonneg v))
      nlinarith
    calc (|u| + |v|) ^ 4 = ((|u| + |v|) ^ 2) ^ 2 := by ring
      _ ≤ (4 * κ * (|u| * |v|)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hprod_le 2
      _ = 16 * κ ^ 2 * (u ^ 2 * v ^ 2) := by
          rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
          ring
  have hq := twoPointBorellDefect_le_quartic_add hρ0 hρ1 hη0 hη8 hap ham hbp hbm
  have hκ2 : κ ^ 2 ≤ 4 / (2 * π * ρ ^ 2 * η ^ 2) := by
    have hsq := pow_le_pow_left₀ (zero_lt_one.trans hκ_gt_one).le hκ_lt.le 2
    have hden : (√(2 * π) * ρ * η) ^ 2 = 2 * π * ρ ^ 2 * η ^ 2 := by
      rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
    rw [div_pow, hden] at hsq
    norm_num at hsq
    exact hsq
  have h2pi3 : (8 : ℝ) < (2 * π) * √(2 * π) := by nlinarith [pi_gt_d2, sqrt_two_pi_gt_five_halves]
  have h16 : 16 / ((2 * π) * √(2 * π)) ≤ 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  calc twoPointBorellDefect ρ a b u v
      ≤ (1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) *
          (16 * κ ^ 2 * (u ^ 2 * v ^ 2)) :=
        hq.trans (mul_le_mul_of_nonneg_left hsum4_le (by positivity))
    _ ≤ (1 / 24) * (6 * ρ / (√(2 * π) * √(1 - ρ ^ 2) ^ 5 * η ^ 3)) *
          (16 * (4 / (2 * π * ρ ^ 2 * η ^ 2)) * (u ^ 2 * v ^ 2)) := by gcongr
    _ = (16 / ((2 * π) * √(2 * π))) * (1 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5) * (u ^ 2 * v ^ 2)) := by
        field_simp [pi_ne_zero, hρ0.ne', hs.ne', hη0.ne']
        ring
    _ ≤ 2 * (1 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5) * (u ^ 2 * v ^ 2)) :=
        mul_le_mul_of_nonneg_right h16 (by positivity)
    _ = 2 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5) * (u ^ 2 * v ^ 2) := by ring

/-- **Lemma 4.3 (Part 5b — Exact hypercontractive-exponent mixed bound)**: on `S_η = [η, 1 - η]²`,
with `p_* = 2 / (1 + ρ)`,
`Δ_ρ(a, b; u, v) ≤ A₂*(ρ) η^{-(5 - 3ρ)/(1 + ρ)} |u|^{p_*} |v|^{p_*}`. -/
theorem twoPointBorellDefect_le_mixed_rpow (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    (hap : a + u ∈ Icc η (1 - η)) (ham : a - u ∈ Icc η (1 - η))
    (hbp : b + v ∈ Icc η (1 - η)) (hbm : b - v ∈ Icc η (1 - η)) :
    twoPointBorellDefect ρ a b u v ≤
      discreteBorellConst ρ * η ^ (-((5 - 3 * ρ) / (1 + ρ))) *
        |u| ^ (2 / (1 + ρ)) * |v| ^ (2 / (1 + ρ)) := by
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1p : 0 < 1 + ρ := by linarith
  have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
  by_cases hpos : twoPointBorellDefect ρ a b u v ≤ 0
  · have := discreteBorellConst_pos hρ0 hρ1
    exact hpos.trans (by positivity)
  push Not at hpos
  -- Collect the bilinear and balanced quartic bounds with weight `θ₂ = (1 - ρ) / (1 + ρ)`.
  have huv_pos := mul_pos_of_twoPointBorellDefect_pos hρ0 hρ1 hη0 hap ham hbp hbm hpos
  have hu_pos : 0 < |u| := abs_pos.2 (left_ne_zero_of_mul huv_pos.ne')
  have hv_pos : 0 < |v| := abs_pos.2 (right_ne_zero_of_mul huv_pos.ne')
  have hq_bal := twoPointBorellDefect_le_balanced_quartic hρ0 hρ1 hη0 hη8 hap ham hbp hbm hpos
  set θ₂ := (1 - ρ) / (1 + ρ)
  have hθ2_pos : 0 < θ₂ := div_pos h1m h1p
  have hθ2_le : θ₂ ≤ 1 := (div_le_one h1p).2 (by linarith)
  have hb := twoPointBorellDefect_le_bilinear hρ0 hρ1 hη0 hη8 hap ham hbp hbm huv_pos.le
  have huv_abs : u * v = |u| * |v| := by rw [← abs_mul, abs_of_pos huv_pos]
  have huv_sq : u ^ 2 * v ^ 2 = (|u| * |v|) ^ (2 : ℝ) := by
    rw [Real.rpow_two, mul_pow, sq_abs, sq_abs]
  rw [huv_abs] at hb
  rw [huv_sq] at hq_bal
  -- Interpolate `(bilinear)^{1 - θ₂} * (balanced quartic)^{θ₂}` and match each base exponent.
  calc twoPointBorellDefect ρ a b u v
      ≤ (ρ / (2 * √(1 - ρ ^ 2) * η) * (|u| * |v|)) ^ (1 - θ₂) *
          (2 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5) * (|u| * |v|) ^ (2 : ℝ)) ^ θ₂ :=
        le_rpow_mul_rpow_of_le hpos hθ2_pos.le hθ2_le hb hq_bal
    _ = discreteBorellConst ρ * η ^ (-((5 - 3 * ρ) / (1 + ρ))) *
          |u| ^ (2 / (1 + ρ)) * |v| ^ (2 / (1 + ρ)) := by
        have h1_base : ρ / (2 * √(1 - ρ ^ 2) * η) = (ρ / 2) * (√(1 - ρ ^ 2))⁻¹ * η⁻¹ := by
          field_simp [hs.ne', hη0.ne']
        have h2_base : 2 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5) =
            (ρ / 2)⁻¹ * (√(1 - ρ ^ 2) ^ 5)⁻¹ * (η ^ 5)⁻¹ := by
          field_simp [hρ0.ne', hs.ne', hη0.ne']
        rw [Real.mul_rpow (by positivity : 0 ≤ ρ / (2 * √(1 - ρ ^ 2) * η)) (by positivity),
          Real.mul_rpow (by positivity : 0 ≤ 2 / (ρ * √(1 - ρ ^ 2) ^ 5 * η ^ 5)) (by positivity),
          ← Real.rpow_mul (by positivity : 0 ≤ |u| * |v|), h1_base, h2_base,
          Real.mul_rpow (by positivity : 0 ≤ ρ / 2 * (√(1 - ρ ^ 2))⁻¹) (by positivity),
          Real.mul_rpow (by positivity : 0 ≤ ρ / 2) (by positivity),
          Real.mul_rpow (by positivity : 0 ≤ (ρ / 2)⁻¹ * (√(1 - ρ ^ 2) ^ 5)⁻¹) (by positivity),
          Real.mul_rpow (by positivity : 0 ≤ (ρ / 2)⁻¹) (by positivity),
          Real.inv_rpow hs.le, Real.inv_rpow hη0.le, Real.inv_rpow (by positivity),
          Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_natCast √(1 - ρ ^ 2) 5, ← Real.rpow_mul hs.le,
          ← Real.rpow_natCast η 5, ← Real.rpow_mul hη0.le]
        simp only [← Real.rpow_neg hs.le, ← Real.rpow_neg hη0.le,
          ← Real.rpow_neg (by positivity : 0 ≤ ρ / 2)]
        have hρ2_comb := rpow_mul_rpow_of_add_eq (by positivity : 0 < ρ / 2) (by
          simp only [θ₂]
          field_simp [h1p.ne']
          ring : (1 - θ₂) + (-θ₂) = (3 * ρ - 1) / (1 + ρ))
        have hs_comb : √(1 - ρ ^ 2) ^ (-(1 - θ₂)) * √(1 - ρ ^ 2) ^ (-((5 : ℕ) * θ₂)) =
            ((1 - ρ ^ 2) ^ ((5 - 3 * ρ) / (2 * (1 + ρ))))⁻¹ := by
          rw [← Real.rpow_add hs, Real.sqrt_eq_rpow, ← Real.rpow_mul h1ρ.le, ← Real.rpow_neg h1ρ.le]
          congr 1
          simp only [θ₂]
          push_cast
          field_simp [h1p.ne']
          ring
        have hη_comb := rpow_mul_rpow_of_add_eq hη0 (by
          simp only [θ₂]
          push_cast
          field_simp [h1p.ne']
          ring : -(1 - θ₂) + -((5 : ℕ) * θ₂) = -((5 - 3 * ρ) / (1 + ρ)))
        have huv_comb : (|u| * |v|) ^ (1 - θ₂) * (|u| * |v|) ^ (2 * θ₂) =
            |u| ^ (2 / (1 + ρ)) * |v| ^ (2 / (1 + ρ)) := by
          rw [rpow_mul_rpow_of_add_eq (mul_pos hu_pos hv_pos) (by
            simp only [θ₂]
            field_simp [h1p.ne']
            ring : (1 - θ₂) + 2 * θ₂ = 2 / (1 + ρ)),
            Real.mul_rpow (abs_nonneg u) (abs_nonneg v)]
        unfold discreteBorellConst
        rw [← hρ2_comb, div_eq_mul_inv _ ((1 - ρ ^ 2) ^ _), ← hs_comb, ← hη_comb,
          mul_assoc _ (|u| ^ _) (|v| ^ _), ← huv_comb]
        ring

end PointwiseBounds

end ProbabilityTheory
