/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.HypothesisTesting.CanonicalNoise
public import CslibFrontier.Probability.HypothesisTesting.GaussianTradeOff
import CslibFrontier.Foundations.Probability.Gaussian.Real

/-!
# Concrete canonical noise distributions: Gaussian and Tulap

This module instantiates the general theory of canonical noise distributions
(`CslibFrontier.Probability.HypothesisTesting.CanonicalNoise`) on the two principal families of
[AwanVadhan2023]:

* **Gaussian CND for `μ`-GDP** (`isCND_gaussianReal`, [AwanVadhan2023, Example 3.4, p. 8]):
  for every `0 < μ`, the centered Gaussian `𝒩(0, 1 / μ²)` is a canonical noise distribution for
  `gaussianTradeOff μ`. (Example 3.4 on p. 8 prints `N(0, 1/μ)` and `Φ(1/μ)` where Algorithm 1 on
  p. 19 writes `N(0, 1/μ²)`; the formalization uses the exact variance `1 / μ²` and CDF `Φ(μ x)`.)
* **Tulap CND for `(ε, δ)`-DP** (`tulapCDF_eq_cndCDF`, `isCND_tulap`, [AwanVadhan2023,
  Corollary 3.10, p. 10 & App. F, p. 13]): for `0 < ε` and `0 ≤ δ ≤ 1`, letting `b = exp (-ε)` and
  `q = 2 δ b / (1 - b + 2 δ b)`, the truncated-uniform-Laplace distribution `Tulap(0, b, q)`
  agrees pointwise with `cndCDF (approxDPTradeOff ε δ)` (including pure `ε`-DP at `δ = 0`, where
  `q = 0`) and is therefore a CND for `approxDPTradeOff ε δ`.

## Main definitions

* `Cslib.Probability.tulapZeroCDF`: CDF of `Tulap(0, b, 0)`.
* `Cslib.Probability.tulapCDF`: CDF of `Tulap(0, b, q)`.

## Main results

* `Cslib.Probability.isCND_gaussianReal`: `𝒩(0, 1 / μ²)` is a CND for `gaussianTradeOff μ`.
* `Cslib.Probability.tradeOffFixedPoint_approxDPTradeOff`: exact fixed point `(1 - δ) / (1 + e^ε)`
  of `approxDPTradeOff ε δ`.
* `Cslib.Probability.tulapCDF_eq_cndCDF`: `tulapCDF` equals `cndCDF (approxDPTradeOff ε δ)`.
* `Cslib.Probability.isCND_tulap`: `Tulap(0, b, q)` is a CND for `approxDPTradeOff ε δ`.

## References

* [AwanVadhan2023]
* [DongRothSu2022]
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Cslib.Probability

/-! ### Gaussian CND for `μ`-GDP (`Example 3.4`) -/

/-- **Example 3.4 (Gaussian CND for `μ`-GDP)** ([AwanVadhan2023, p. 8]): for `0 < μ`, the centered
Gaussian distribution `𝒩(0, 1 / μ²)` is a canonical noise distribution for `gaussianTradeOff μ`. -/
theorem isCND_gaussianReal {μ : ℝ} (hμ : 0 < μ) :
    IsCND (gaussianReal 0 ((1 / μ) ^ 2).toNNReal) (gaussianTradeOff μ) := by
  have hv : ((1 / μ) ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hsqrt : √(((1 / μ) ^ 2).toNNReal : ℝ) = 1 / μ := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq (div_pos one_pos hμ).le]
  have hcdf_scale : ∀ x : ℝ, cdf (gaussianReal 0 ((1 / μ) ^ 2).toNNReal) x =
      cdf (gaussianReal 0 1) (μ * x) := by
    intro x
    have hmap : gaussianReal 0 ((1 / μ) ^ 2).toNNReal =
        (gaussianReal 0 1).map (fun z => (1 / μ) * z) := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp only [Real.coe_toNNReal _ (sq_nonneg _), mul_one]
      rfl
    rw [hmap, cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic, cdf_eq_real]
    congr 1
    ext z
    simp only [mem_preimage, mem_Iic]
    rw [one_div_mul_eq_div, div_le_iff₀ hμ, mul_comm]
  refine ⟨inferInstance, continuous_cdf_gaussianReal 0 hv, ?_, ?_, ?_, ?_⟩
  · intro m hm α hα
    rw [gaussianReal_map_add_const, zero_add, tradeOff_gaussianReal 0 m hv hα, hsqrt,
      zero_sub, abs_neg, abs_of_nonneg hm.1, one_div, div_inv_eq_mul]
    exact gaussianTradeOff_anti_left (by nlinarith [hm.2]) α
  · intro α hα
    rw [gaussianReal_map_add_const, zero_add, tradeOff_gaussianReal 0 1 hv ⟨hα.1.le, hα.2.le⟩,
      hsqrt, zero_sub, abs_neg, abs_one, div_div_eq_mul_div, one_mul, div_one]
  · intro α hα
    rw [gaussianReal_map_add_const, zero_add, tradeOff_gaussianReal 0 1 hv ⟨hα.1.le, hα.2.le⟩,
      hsqrt, zero_sub, abs_neg, abs_one, div_div_eq_mul_div, one_mul, div_one,
      gaussianTradeOff_apply_of_mem_Ioo μ hα, hcdf_scale]
    have h1mα : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hq : cdfQuantile (cdf (gaussianReal 0 ((1 / μ) ^ 2).toNNReal)) (1 - α) =
        gaussianQuantile (1 - α) / μ := by
      have hF : cdf (gaussianReal 0 ((1 / μ) ^ 2).toNNReal) (gaussianQuantile (1 - α) / μ) =
          1 - α := by
        rw [hcdf_scale, mul_div_cancel₀ _ hμ.ne', cdf_gaussianQuantile h1mα]
      conv_lhs => rw [← hF]
      exact cdfQuantile_cdf_eq (monotone_cdf _)
        (fun _ _ _ _ hab => strictMono_cdf_gaussianReal 0 hv hab) (tendsto_cdf_atBot _)
        ⟨hF.symm ▸ h1mα.1, hF.symm ▸ h1mα.2⟩
    rw [hq, mul_sub, mul_div_cancel₀ _ hμ.ne', mul_one]
  · intro x
    rw [cdf_gaussianReal_neg hv]
    ring

/-! ### Tulap CND for `(ε, δ)`-DP (`Corollary 3.10`) -/

/-- The untruncated **Tulap(0, b, 0)** cumulative distribution function `F_{N₀}`
([AwanVadhan2023, Proof of Corollary 3.10, App. F, p. 13], using nearest integer `⌊x + 1 / 2⌋`). -/
@[expose] noncomputable def tulapZeroCDF (b x : ℝ) : ℝ :=
  let n : ℤ := ⌊x + 1 / 2⌋
  if x ≤ 0 then
    b ^ (-n) / (1 + b) * (b + (x - n + 1 / 2) * (1 - b))
  else
    1 - b ^ n / (1 + b) * (b + (n - x + 1 / 2) * (1 - b))

/-- The truncated-uniform-Laplace **Tulap(0, b, q)** cumulative distribution function `F_N`
([AwanVadhan2023, Proof of Corollary 3.10, App. F, p. 13]). -/
@[expose] noncomputable def tulapCDF (b q x : ℝ) : ℝ :=
  if tulapZeroCDF b x < q / 2 then 0
  else if tulapZeroCDF b x ≤ 1 - q / 2 then (tulapZeroCDF b x - q / 2) / (1 - q)
  else 1

/-- Exact fixed point of `approxDPTradeOff ε δ` for `0 ≤ ε` and `0 ≤ δ ≤ 1`:
`tradeOffFixedPoint (approxDPTradeOff ε δ) = (1 - δ) / (1 + exp ε)`. -/
theorem tradeOffFixedPoint_approxDPTradeOff {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    tradeOffFixedPoint (approxDPTradeOff ε δ) = (1 - δ) / (1 + Real.exp ε) := by
  have hpos : 0 < 1 + Real.exp ε := by positivity
  set c := (1 - δ) / (1 + Real.exp ε)
  have hc_mem : c ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hδ1) hpos.le, ?_⟩
    rw [div_le_one hpos]
    linarith [Real.one_le_exp hε]
  have hfc : approxDPTradeOff ε δ c = c := by
    have h1 : 1 - δ - Real.exp ε * c = c := by
      simp only [c]
      field_simp [hpos.ne']
      ring
    have h2 : Real.exp (-ε) * (1 - δ - c) = c := by
      rw [Real.exp_neg]
      simp only [c]
      field_simp [hpos.ne', (Real.exp_pos ε).ne']
      ring
    rw [approxDPTradeOff, h1, h2, max_self, max_eq_right hc_mem.1]
  exact (eq_tradeOffFixedPoint_of_eq (isSymmetricTradeOff_approxDPTradeOff hε hδ0).1
    hc_mem hfc).symm

/-- `approxDPTradeOff ε δ` is nontrivial whenever `0 < ε` and `0 ≤ δ`, or `0 ≤ ε` and `0 < δ`. -/
theorem isNontrivialTradeOff_approxDPTradeOff {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hpos : 0 < ε ∨ 0 < δ) : IsNontrivialTradeOff (approxDPTradeOff ε δ) := by
  refine ⟨(isSymmetricTradeOff_approxDPTradeOff hε hδ).1, 1 / 2, by norm_num, ?_⟩
  rw [approxDPTradeOff]
  refine max_lt (by norm_num) (max_lt ?_ ?_)
  · rcases hpos with hεp | hδp
    · linarith [Real.one_lt_exp_iff.mpr hεp]
    · linarith [Real.one_le_exp hε]
  · rcases hpos with hεp | hδp
    · have h1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have h2 : 0 < Real.exp (-ε) := Real.exp_pos _
      nlinarith
    · have h1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : 0 < Real.exp (-ε) := Real.exp_pos _
      nlinarith

/-- Zero-symmetry of `tulapZeroCDF b`: `tulapZeroCDF b (-x) = 1 - tulapZeroCDF b x` for `b > 0`. -/
theorem tulapZeroCDF_symm {b : ℝ} (hb : 0 < b) (x : ℝ) :
    tulapZeroCDF b (-x) = 1 - tulapZeroCDF b x := by
  have h1b : 1 + b ≠ 0 := by linarith
  by_cases hx0 : x = 0
  · subst hx0
    simp only [neg_zero, tulapZeroCDF, le_refl, ↓reduceIte, zero_add]
    have hfl : (⌊(1 / 2 : ℝ)⌋ : ℤ) = 0 := by norm_num
    rw [hfl, neg_zero, zpow_zero, Int.cast_zero, sub_zero]
    field_simp
    ring
  · have hpos_case : ∀ y : ℝ, 0 < y → tulapZeroCDF b (-y) = 1 - tulapZeroCDF b y := by
      intro y hy
      rw [tulapZeroCDF, ite_eq_left (by linarith : -y ≤ 0),
        tulapZeroCDF, ite_eq_right (not_le.mpr hy), sub_sub_cancel]
      by_cases hint : ∃ k : ℤ, y + 1 / 2 = k
      · obtain ⟨k, hk⟩ := hint
        have hfl_pos : (⌊y + 1 / 2⌋ : ℤ) = k := by rw [hk, Int.floor_intCast]
        have hfl_neg : (⌊-y + 1 / 2⌋ : ℤ) = 1 - k := by
          have hcast : -y + 1 / 2 = ((1 - k : ℤ) : ℝ) := by
            push_cast
            linarith
          rw [hcast, Int.floor_intCast]
        rw [hfl_pos, hfl_neg,
          show b ^ (-(1 - k)) = b ^ k / b by
            rw [show -(1 - k) = k + (-1 : ℤ) by ring, zpow_add₀ hb.ne',
              zpow_neg_one, div_eq_mul_inv],
          show y = (k : ℝ) - 1 / 2 by linarith]
        push_cast
        field_simp [hb.ne']
        ring
      · have hfl_neg : (⌊-y + 1 / 2⌋ : ℤ) = -⌊y + 1 / 2⌋ := by
          have hlt : (⌊y + 1 / 2⌋ : ℝ) < y + 1 / 2 :=
            lt_of_le_of_ne (Int.floor_le _) fun heq => hint ⟨⌊y + 1 / 2⌋, heq.symm⟩
          refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
          · push_cast
            linarith [Int.lt_floor_add_one (y + 1 / 2)]
          · push_cast
            linarith
        rw [hfl_neg, neg_neg]
        push_cast
        ring
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · have h := hpos_case (-x) (by linarith)
      rw [neg_neg] at h
      linarith
    · exact hpos_case x hgt

/-- Right-tail geometric recurrence for `tulapZeroCDF b` on `[1 / 2, ∞)`. -/
theorem tulapZeroCDF_step {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : 1 / 2 ≤ x) :
    1 - tulapZeroCDF b x = b * (1 - tulapZeroCDF b (x - 1)) := by
  have hfl : ⌊x + 1 / 2⌋ = ⌊(x - 1) + 1 / 2⌋ + 1 := by
    have hcast : x + 1 / 2 = ((x - 1) + 1 / 2) + (1 : ℤ) := by
      push_cast
      ring
    rw [hcast, Int.floor_add_intCast]
  rw [tulapZeroCDF, ite_eq_right (by linarith : ¬ x ≤ 0), sub_sub_cancel]
  by_cases hx1 : x ≤ 1
  · rw [tulapZeroCDF, ite_eq_left (by linarith : x - 1 ≤ 0)]
    have hfl0 : (⌊(x - 1) + 1 / 2⌋ : ℤ) = 0 := by
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
      · simp
        linarith
      · simp
        linarith
    rw [hfl, hfl0, zero_add, zpow_one, neg_zero, zpow_zero, Int.cast_one, Int.cast_zero]
    have h1b : 1 + b ≠ 0 := by linarith
    field_simp
    ring
  · rw [tulapZeroCDF, ite_eq_right (by linarith : ¬ x - 1 ≤ 0), sub_sub_cancel, hfl,
      zpow_add_one₀ hb.ne']
    push_cast
    ring

/-- Upper bound `tulapZeroCDF b t ≤ 1` for `0 < b < 1`. -/
theorem tulapZeroCDF_le_one {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (t : ℝ) :
    tulapZeroCDF b t ≤ 1 := by
  by_cases ht : t ≤ 0
  · rw [tulapZeroCDF, ite_eq_left ht]
    have hfl_ge : (0 : ℤ) ≤ -⌊t + 1 / 2⌋ := by
      have hfl0 : ⌊t + 1 / 2⌋ ≤ 0 := by
        refine Int.floor_le_iff.mpr ?_
        simp
        linarith
      omega
    have hbp : b ^ (-⌊t + 1 / 2⌋) ≤ 1 := by
      have : ((-⌊t + 1 / 2⌋).toNat : ℤ) = -⌊t + 1 / 2⌋ := by omega
      rw [← this, zpow_natCast]
      exact pow_le_one₀ hb0.le hb1.le
    have h0 : 0 ≤ t - (⌊t + 1 / 2⌋ : ℝ) + 1 / 2 := by linarith [Int.floor_le (t + 1 / 2)]
    have h1 : t - (⌊t + 1 / 2⌋ : ℝ) + 1 / 2 ≤ 1 := by linarith [Int.lt_floor_add_one (t + 1 / 2)]
    have hle1 : b + (t - (⌊t + 1 / 2⌋ : ℝ) + 1 / 2) * (1 - b) ≤ 1 := by nlinarith
    have hnn : 0 ≤ b + (t - (⌊t + 1 / 2⌋ : ℝ) + 1 / 2) * (1 - b) := by nlinarith
    rw [div_mul_eq_mul_div, div_le_one (by linarith)]
    calc b ^ (-⌊t + 1 / 2⌋) * (b + (t - (⌊t + 1 / 2⌋ : ℝ) + 1 / 2) * (1 - b))
        ≤ 1 * 1 := mul_le_mul hbp hle1 hnn zero_le_one
      _ ≤ 1 + b := by linarith
  · rw [tulapZeroCDF, ite_eq_right ht]
    have hbp : 0 ≤ b ^ ⌊t + 1 / 2⌋ := zpow_nonneg hb0.le _
    have h1 : 0 ≤ (⌊t + 1 / 2⌋ : ℝ) - t + 1 / 2 := by linarith [Int.lt_floor_add_one (t + 1 / 2)]
    have hnn : 0 ≤ b ^ ⌊t + 1 / 2⌋ / (1 + b) *
        (b + ((⌊t + 1 / 2⌋ : ℝ) - t + 1 / 2) * (1 - b)) :=
      mul_nonneg (div_nonneg hbp (by linarith)) (by nlinarith)
    linarith

/-- Affine formula for `tulapZeroCDF b` on the central interval `[-1 / 2, 1 / 2]`. -/
theorem tulapZeroCDF_of_mem_Icc {b : ℝ} (hb0 : 0 < b) {t : ℝ}
    (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    tulapZeroCDF b t = (b + (t + 1 / 2) * (1 - b)) / (1 + b) := by
  have h1b : 1 + b ≠ 0 := by linarith
  by_cases ht_le : t ≤ 0
  · rw [tulapZeroCDF, ite_eq_left ht_le]
    have hfl : (⌊t + 1 / 2⌋ : ℤ) = 0 := by
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
      · simp
        linarith [ht.1]
      · simp
        linarith
    rw [hfl, neg_zero, zpow_zero, Int.cast_zero, sub_zero]
    ring
  · rw [tulapZeroCDF, ite_eq_right ht_le]
    rcases ht.2.eq_or_lt with rfl | ht_lt
    · have hfl : (⌊(1 / 2 : ℝ) + 1 / 2⌋ : ℤ) = 1 := by norm_num
      rw [hfl, zpow_one, Int.cast_one]
      field_simp
      ring
    · have hfl : (⌊t + 1 / 2⌋ : ℤ) = 0 := by
        refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
        · simp
          linarith
        · simp
          linarith
      rw [hfl, zpow_zero, Int.cast_zero, zero_sub]
      field_simp
      ring

/-- Zero-symmetry of `tulapCDF b q` for `b > 0` and `q < 1`. -/
theorem tulapCDF_symm {b q : ℝ} (hb : 0 < b) (hq1 : q < 1) (t : ℝ) :
    tulapCDF b q (-t) = 1 - tulapCDF b q t := by
  rw [tulapCDF, tulapCDF, tulapZeroCDF_symm hb t]
  split_ifs with h1 h2 h3 h4
  · linarith
  · linarith
  · simp
  · linarith
  · field_simp [(sub_pos.mpr hq1).ne']
    ring
  · linarith
  · simp
  · linarith
  · linarith

/-- On `[-1 / 2, 1 / 2]`, `tulapCDF` matches `cndCDF (approxDPTradeOff ε δ)`. -/
theorem tulapCDF_of_mem_Icc {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    tulapCDF (Real.exp (-ε))
      (2 * δ * Real.exp (-ε) / (1 - Real.exp (-ε) + 2 * δ * Real.exp (-ε))) t =
      cndCDF (approxDPTradeOff ε δ) t := by
  set b := Real.exp (-ε)
  have hb0 : 0 < b := Real.exp_pos (-ε)
  have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - b + 2 * δ * b := by nlinarith
  set q := 2 * δ * b / (1 - b + 2 * δ * b)
  have h1mq : 1 - q = (1 - b) / (1 - b + 2 * δ * b) := by
    simp only [q]
    field_simp [hden.ne']
    ring
  have hq2 : q / 2 = δ * b / (1 - b + 2 * δ * b) := by
    simp only [q]
    field_simp [hden.ne']
  have hc : tradeOffFixedPoint (approxDPTradeOff ε δ) = (1 - δ) * b / (1 + b) := by
    rw [tradeOffFixedPoint_approxDPTradeOff hε.le hδ0 hδ1,
      show Real.exp ε = b⁻¹ by simp [b, Real.exp_neg]]
    field_simp [hb0.ne', (show 1 + b ≠ 0 by linarith)]
    ring
  have ht0 := tulapZeroCDF_of_mem_Icc hb0 ht
  have h1 : 0 ≤ b * (1 - b) * (1 - δ) := by
    have : 0 ≤ (1 - b) * (1 - δ) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hlo : q / 2 ≤ tulapZeroCDF b t := by
    rw [ht0, hq2, div_le_div_iff₀ hden (by linarith : 0 < 1 + b)]
    have h2 : 0 ≤ (t + 1 / 2) * (1 - b) * (1 - b + 2 * δ * b) :=
      mul_nonneg (mul_nonneg (by linarith [ht.1]) (by linarith)) hden.le
    linarith
  have hhi : tulapZeroCDF b t ≤ 1 - q / 2 := by
    rw [ht0, hq2, sub_div' hden.ne', div_le_div_iff₀ (by linarith : 0 < 1 + b) hden]
    have h2 : 0 ≤ (1 / 2 - t) * (1 - b) * (1 - b + 2 * δ * b) :=
      mul_nonneg (mul_nonneg (by linarith [ht.2]) (by linarith)) hden.le
    linarith
  rw [tulapCDF, ite_eq_right (not_lt.mpr hlo), ite_eq_left hhi, cndCDF_of_mem_Icc _ ht, hc, ht0,
    hq2, h1mq]
  have h1b : 1 + b ≠ 0 := by linarith
  have h1mb : 1 - b ≠ 0 := by linarith
  field_simp [hden.ne', h1b, h1mb]
  ring

/-- On `[(1 - δ) e^{-ε} / (1 + e^{-ε}), ∞)`, `approxDPTradeOff ε δ` reduces to its right linear
branch `max 0 (e^{-ε} (1 - δ - x))`. -/
theorem approxDPTradeOff_eq_right_branch {ε δ x : ℝ} (hε : 0 < ε)
    (hx : (1 - δ) * Real.exp (-ε) / (1 + Real.exp (-ε)) ≤ x) :
    approxDPTradeOff ε δ x = max 0 (Real.exp (-ε) * (1 - δ - x)) := by
  set b := Real.exp (-ε)
  have hb0 : 0 < b := Real.exp_pos (-ε)
  have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1b : 1 + b ≠ 0 := by linarith
  rw [approxDPTradeOff]
  have hlin : 1 - δ - Real.exp ε * x ≤ b * (1 - δ - x) := by
    rw [show Real.exp ε = b⁻¹ by simp [b, Real.exp_neg]]
    have hmul := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ (1 + b) / b)
    have hrhs : (1 + b) / b * ((1 - δ) * b / (1 + b)) = 1 - δ := by field_simp [hb0.ne', h1b]
    rw [hrhs] at hmul
    have hlhs : (1 + b) / b * x = b⁻¹ * x + x := by field_simp [hb0.ne']
    have hdiff : b * (1 - δ - x) - (1 - δ - b⁻¹ * x) = (1 - b) * (b⁻¹ * x + x - (1 - δ)) := by
      field_simp [hb0.ne']
      ring
    nlinarith
  rw [max_eq_right hlin]

/-- Recurrence step for `tulapCDF` matching `1 - approxDPTradeOff ε δ (tulapCDF · (t - 1))`
for `t > 1 / 2`. -/
theorem tulapCDF_recurrence_step {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    {t : ℝ} (ht : 1 / 2 < t)
    (hprev_ge : (1 - δ) * Real.exp (-ε) / (1 + Real.exp (-ε)) ≤
      tulapCDF (Real.exp (-ε))
        (2 * δ * Real.exp (-ε) / (1 - Real.exp (-ε) + 2 * δ * Real.exp (-ε))) (t - 1))
    (hprev_lo : 2 * δ * Real.exp (-ε) / (1 - Real.exp (-ε) + 2 * δ * Real.exp (-ε)) / 2 ≤
      tulapZeroCDF (Real.exp (-ε)) (t - 1)) :
    tulapCDF (Real.exp (-ε))
      (2 * δ * Real.exp (-ε) / (1 - Real.exp (-ε) + 2 * δ * Real.exp (-ε))) t =
      1 - approxDPTradeOff ε δ (tulapCDF (Real.exp (-ε))
        (2 * δ * Real.exp (-ε) / (1 - Real.exp (-ε) + 2 * δ * Real.exp (-ε))) (t - 1)) := by
  set b := Real.exp (-ε)
  have hb0 : 0 < b := Real.exp_pos (-ε)
  have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - b + 2 * δ * b := by nlinarith
  set q := 2 * δ * b / (1 - b + 2 * δ * b)
  have hq1 : q < 1 := (div_lt_one hden).mpr (by linarith)
  have h1mq : 1 - q = (1 - b) / (1 - b + 2 * δ * b) := by
    simp only [q]
    field_simp [hden.ne']
    ring
  have hq2 : q / 2 = δ * b / (1 - b + 2 * δ * b) := by
    simp only [q]
    field_simp [hden.ne']
  have hstep := tulapZeroCDF_step hb0 ht.le
  have hcur_lo : q / 2 ≤ tulapZeroCDF b t := by
    have hle1 := tulapZeroCDF_le_one hb0 hb1 (t - 1)
    nlinarith
  rw [approxDPTradeOff_eq_right_branch hε hprev_ge]
  have hrel : ∀ u : ℝ, (b * (1 - u) - q / 2) / (1 - q) =
      b * (1 - δ - (u - q / 2) / (1 - q)) := fun u => by
    rw [hq2, h1mq]
    have h1mb : 1 - b ≠ 0 := by linarith
    field_simp [hden.ne', h1mb]
    ring
  have hq0 : 0 ≤ q := div_nonneg (by positivity) hden.le
  by_cases hcur_hi : tulapZeroCDF b t ≤ 1 - q / 2
  · have hprev_hi : tulapZeroCDF b (t - 1) ≤ 1 - q / 2 := by
      have h2 := nonneg_of_mul_nonneg_right
        (hstep ▸ show 0 ≤ 1 - tulapZeroCDF b t by linarith) hb0
      nlinarith
    rw [tulapCDF, ite_eq_right (not_lt.mpr hcur_lo), ite_eq_left hcur_hi,
      tulapCDF, ite_eq_right (not_lt.mpr hprev_lo), ite_eq_left hprev_hi, ← hrel]
    have heq : 1 - (tulapZeroCDF b t - q / 2) / (1 - q) =
        (b * (1 - tulapZeroCDF b (t - 1)) - q / 2) / (1 - q) := by
      rw [← hstep]
      field_simp [(sub_pos.mpr hq1).ne']
      ring
    have hnn : 0 ≤ (b * (1 - tulapZeroCDF b (t - 1)) - q / 2) / (1 - q) := by
      rw [← heq]
      have : (tulapZeroCDF b t - q / 2) / (1 - q) ≤ 1 :=
        (div_le_one (sub_pos.mpr hq1)).mpr (by linarith)
      linarith
    rw [max_eq_right hnn, ← heq, sub_sub_cancel]
  · rw [tulapCDF, ite_eq_right (not_lt.mpr hcur_lo), ite_eq_right hcur_hi]
    have hneg : b * (1 - δ - tulapCDF b q (t - 1)) ≤ 0 := by
      rw [tulapCDF, ite_eq_right (not_lt.mpr hprev_lo)]
      split_ifs with hprev_hi
      · rw [← hrel, ← hstep]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hq1).le
      · nlinarith
    rw [max_eq_left hneg, sub_zero]

/-- **Corollary 3.10 (exact CDF coincidence)** ([AwanVadhan2023, p. 10 & App. F, p. 13]):
for `0 < ε` and `0 ≤ δ ≤ 1`, letting `b = exp (-ε)` and `q = 2 * δ * b / (1 - b + 2 * δ * b)`,
`tulapCDF b q` equals `cndCDF (approxDPTradeOff ε δ)` pointwise on `ℝ` (including pure `ε`-DP at
`δ = 0`, where `q = 0`). -/
theorem tulapCDF_eq_cndCDF {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x : ℝ) :
    tulapCDF (Real.exp (-ε))
      (2 * δ * Real.exp (-ε) / (1 - Real.exp (-ε) + 2 * δ * Real.exp (-ε))) x =
      cndCDF (approxDPTradeOff ε δ) x := by
  set b := Real.exp (-ε)
  have hb0 : 0 < b := Real.exp_pos (-ε)
  have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - b + 2 * δ * b := by nlinarith
  set q := 2 * δ * b / (1 - b + 2 * δ * b)
  have hq1 : q < 1 := (div_lt_one hden).mpr (by linarith)
  have htf := (isSymmetricTradeOff_approxDPTradeOff hε.le hδ0).1
  have hc : tradeOffFixedPoint (approxDPTradeOff ε δ) = (1 - δ) * b / (1 + b) := by
    rw [tradeOffFixedPoint_approxDPTradeOff hε.le hδ0 hδ1,
      show Real.exp ε = b⁻¹ by simp [b, Real.exp_neg]]
    field_simp [hb0.ne', (show 1 + b ≠ 0 by linarith)]
    ring
  have hlo_mid : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), q / 2 ≤ tulapZeroCDF b t := fun t ht => by
    have hq2 : q / 2 = δ * b / (1 - b + 2 * δ * b) := by
      simp only [q]
      field_simp [hden.ne']
    rw [tulapZeroCDF_of_mem_Icc hb0 ht, hq2, div_le_div_iff₀ hden (by linarith : 0 < 1 + b)]
    have h1 : 0 ≤ b * (1 - b) * (1 - δ) :=
      mul_nonneg (mul_nonneg hb0.le (by linarith)) (by linarith)
    have h2 : 0 ≤ (t + 1 / 2) * (1 - b) * (1 - b + 2 * δ * b) :=
      mul_nonneg (mul_nonneg (by linarith [ht.1]) (by linarith)) hden.le
    linarith
  have hpos_branch : ∀ n : ℕ, ∀ t ∈ Icc (-1 / 2 : ℝ) (n + 1 / 2),
      tulapCDF b q t = cndCDF (approxDPTradeOff ε δ) t ∧ q / 2 ≤ tulapZeroCDF b t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [Nat.cast_zero, zero_add] at ht
      exact ⟨tulapCDF_of_mem_Icc hε hδ0 hδ1 ht, hlo_mid t ht⟩
    | succ n ih =>
      intro t ht
      by_cases ht_half : t ≤ 1 / 2
      · exact ⟨tulapCDF_of_mem_Icc hε hδ0 hδ1 ⟨ht.1, ht_half⟩, hlo_mid t ⟨ht.1, ht_half⟩⟩
      · have hgt : 1 / 2 < t := not_le.mp ht_half
        have ht2 : t ≤ (n : ℝ) + 1 + 1 / 2 := by simpa [Nat.cast_add, Nat.cast_one] using ht.2
        obtain ⟨ih_eq, ih_lo⟩ := ih (t - 1) ⟨by linarith, by linarith⟩
        have hprev_ge : (1 - δ) * b / (1 + b) ≤ tulapCDF b q (t - 1) := by
          rw [ih_eq, ← hc]
          exact (cndCDF_mem_Icc_fixedPoint_one htf n (t - 1) ⟨by linarith, by linarith⟩).1
        refine ⟨?_, ?_⟩
        · rw [tulapCDF_recurrence_step hε hδ0 hgt hprev_ge ih_lo, ih_eq,
            cndCDF_of_half_lt _ hgt]
        · have hstep := tulapZeroCDF_step hb0 hgt.le
          have hle1 := tulapZeroCDF_le_one hb0 hb1 (t - 1)
          nlinarith
  have hle_ceil : ∀ y : ℝ, y ≤ ((⌈y⌉.toNat + 1 : ℕ) : ℝ) + 1 / 2 := fun y => by
    have h1 : y ≤ (⌈y⌉ : ℝ) := Int.le_ceil y
    have h2 : (⌈y⌉ : ℝ) ≤ (⌈y⌉.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat ⌈y⌉
    push_cast
    linarith
  by_cases hx : -1 / 2 ≤ x
  · exact (hpos_branch (⌈x⌉.toNat + 1) x ⟨hx, hle_ceil x⟩).1
  · have hpos_neg := (hpos_branch (⌈-x⌉.toNat + 1) (-x) ⟨by linarith, hle_ceil (-x)⟩).1
    have h1 := tulapCDF_symm hb0 hq1 (-x)
    rw [neg_neg] at h1
    rw [h1, hpos_neg, cndCDF_symm _ x]

/-- **Corollary 3.10 (Tulap CND for `(ε, δ)`-DP)** ([AwanVadhan2023, p. 10 & App. F, p. 13]):
for `0 < ε` and `0 ≤ δ ≤ 1`, `cndMeasure (approxDPTradeOff ε δ)` is a CND for
`approxDPTradeOff ε δ` whose CDF equals
`tulapCDF (exp (-ε)) (2 δ exp (-ε) / (1 - exp (-ε) + 2 δ exp (-ε)))`. -/
theorem isCND_tulap {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsCND (cndMeasure (approxDPTradeOff ε δ)) (approxDPTradeOff ε δ) ∧
      ∀ x : ℝ, cdf (cndMeasure (approxDPTradeOff ε δ)) x =
        tulapCDF (Real.exp (-ε))
          (2 * δ * Real.exp (-ε) / (1 - Real.exp (-ε) + 2 * δ * Real.exp (-ε))) x := by
  have hsym := isSymmetricTradeOff_approxDPTradeOff hε.le hδ0
  have hnt := isNontrivialTradeOff_approxDPTradeOff hε.le hδ0 (Or.inl hε)
  refine ⟨isCND_cndMeasure hsym hnt, fun x => ?_⟩
  rw [cdf_cndMeasure_eq hsym hnt x, tulapCDF_eq_cndCDF hε hδ0 hδ1 x]

end Cslib.Probability
