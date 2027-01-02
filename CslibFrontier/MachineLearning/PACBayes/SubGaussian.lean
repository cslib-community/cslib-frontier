/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACBayes.Basic
public import Mathlib.Probability.Moments.SubGaussian
import CslibFrontier.Probability.SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Geometric

/-!
# A PAC-Bayes bound for sub-Gaussian losses

An exponential moment of the squared generalization gap avoids a union bound
over temperatures. Choosing the coefficient `3m/2` bounds this moment by two,
independently of sample size.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 4.16, pp. 88–89.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.PACBayes

private lemma sqrt_gap_le {m b : ℝ} (hm : 0 < m) (hb : 1 ≤ b) :
    Real.sqrt ((b + Real.log 2) / (3 * m / 2)) ≤
      5 / 4 * Real.sqrt (b / (2 * m)) + 1 / Real.sqrt (10 * m) := by
  have h : Real.sqrt (4 / 3 * (b + Real.log 2)) ≤
      5 / 4 * Real.sqrt b + Real.sqrt (1 / 5) := by
    have h₁ : 1 ≤ Real.sqrt b := by simpa using Real.sqrt_le_sqrt hb
    have h₂ : 2 / 5 ≤ Real.sqrt (1 / 5) := by
      apply Real.le_sqrt (by norm_num) (by norm_num) |>.mpr
      norm_num
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ b by linarith),
      Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 5 by norm_num), Real.log_two_lt_d9,
      mul_le_mul h₁ h₂ (by norm_num) (Real.sqrt_nonneg b)]
  have he : (b + Real.log 2) / (3 * m / 2) = 4 / 3 * (b + Real.log 2) / (2 * m) := by
    field_simp
    ring
  rw [he, Real.sqrt_div (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity),
    Real.sqrt_div (by linarith : 0 ≤ b), show 10 * m = 5 * (2 * m) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5), ← div_div,
    ← Real.sqrt_one, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

variable {ι Z : Type*} [MeasurableSpace ι] [MeasurableSpace Z]
  {D : Measure Z} [IsProbabilityMeasure D] {ℓ : ι → Z → ℝ}

/-- Sub-Gaussian clause of Theorem 4.16. The gap is integrated as one function
because hypothesis-dependent offsets can make the two risks separately nonintegrable.
The posterior quantifier excludes infinite divergence, where the bound is automatic. -/
theorem measure_pi_exists_integral_gap_gt_of_subgaussian
    (hℓ : Measurable (Function.uncurry ℓ))
    (hsg : ∀ i, HasSubgaussianMGF (fun z => ℓ i z - trueRisk ℓ D i) (1 / 4) D)
    {m : ℕ} (hm : 0 < m) (P : Measure ι) [IsProbabilityMeasure P]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ Real.exp (-1)) :
    Measure.pi (fun _ : Fin m => D) {S | ∃ Q : Measure ι, IsProbabilityMeasure Q ∧
      klDiv Q P ≠ ⊤ ∧ (¬ Integrable (fun i => trueRisk ℓ D i - empiricalRisk ℓ S i) Q ∨
        5 / 4 * Real.sqrt (((klDiv Q P).toReal + Real.log (1 / δ)) / (2 * m)) +
          1 / Real.sqrt (10 * m) < ∫ i, trueRisk ℓ D i - empiricalRisk ℓ S i ∂Q)} ≤
      ENNReal.ofReal δ := by
  have hmR : (0 : ℝ) < m := by positivity
  have he : 1 - 2 * (3 * (m : ℝ) / 2) * ((1 / 4) / (m : ℝ)) = (1 / 2 : ℝ) ^ 2 := by
    field_simp
    ring
  refine (measure_mono fun S hS => ?_).trans
    (measure_pi_exists_integral_gap_gt (D := D) (m := m) hℓ
      (show 0 < 3 * (m : ℝ) / 2 by positivity) (B := 2) ?_ P hδ)
  · obtain ⟨Q, hQ, hQP, hlt⟩ := hS
    refine ⟨Q, hQ, hQP, hlt.imp_right (lt_of_le_of_lt ?_)⟩
    have hb : 1 ≤ (klDiv Q P).toReal + Real.log (1 / δ) := by
      rw [one_div, Real.log_inv]
      have h := Real.log_le_log hδ hδ1
      rw [Real.log_exp] at h
      linarith [ENNReal.toReal_nonneg (a := klDiv Q P)]
    rw [show Real.log (2 / δ) = Real.log (1 / δ) + Real.log 2 by
      rw [← Real.log_mul (by positivity) (by norm_num)]; ring_nf, ← add_assoc]
    exact sqrt_gap_le hmR hb
  intro i
  have hs := hsg i
  rw [trueRisk_def] at hs
  simp only [trueRisk_def, empiricalRisk_eq_sum_div]
  refine ((Probability.hasSubgaussianMGF_integral_sub_sum_div_of_subgaussian hs hm
    ).lintegral_exp_mul_sq_le (s := 3 * m / 2) (by positivity) ?_).trans_eq ?_
  · push_cast
    linarith
  · push_cast
    rw [he, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num

/-- Bounded-loss clause of Theorem 4.16, equation (4.37). With probability
at least `1 - δ`, every finite-divergence posterior satisfies the same bound
on its population risk, including posteriors chosen after seeing the sample. -/
theorem measure_pi_exists_integral_risk_gt_polyanskiyWu
    (hℓ : Measurable (Function.uncurry ℓ)) (hℓ01 : ∀ i z, ℓ i z ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 0 < m) (P : Measure ι) [IsProbabilityMeasure P]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ Real.exp (-1)) :
    Measure.pi (fun _ : Fin m => D) {S | ∃ Q : Measure ι, IsProbabilityMeasure Q ∧
      klDiv Q P ≠ ⊤ ∧ (∫ i, empiricalRisk ℓ S i ∂Q) +
        5 / 4 * Real.sqrt (((klDiv Q P).toReal + Real.log (1 / δ)) / (2 * m)) +
          1 / Real.sqrt (10 * m) < ∫ i, trueRisk ℓ D i ∂Q} ≤ ENNReal.ofReal δ := by
  refine (measure_mono fun S hS => ?_).trans
    (measure_pi_exists_integral_gap_gt_of_subgaussian (D := D) hℓ ?_ hm P hδ hδ1)
  · obtain ⟨Q, hQ, hQP, hlt⟩ := hS
    refine ⟨Q, hQ, hQP, Or.inr ?_⟩
    rw [integral_sub (integrable_trueRisk_of_measurable hℓ hℓ01 Q)
      (integrable_empiricalRisk_of_measurable hℓ hℓ01 S Q)]
    linarith
  intro i
  have hi : Measurable (ℓ i) := hℓ.comp (measurable_const.prodMk measurable_id)
  rw [trueRisk_def]
  convert hasSubgaussianMGF_of_mem_Icc hi.aemeasurable (ae_of_all D (hℓ01 i)) using 1
  rw [sub_zero, nnNorm_one]
  norm_num

-- Why the sub-Gaussian clause uses the gap. With a geometric prior and the
-- same posterior, alternating offsets have infinite positive and negative
-- integrals. Nevertheless every centered loss and every sample gap vanishes.
private example :
    ∃ (P : Measure ℕ) (L : ℕ → Unit → ℝ), IsProbabilityMeasure P ∧ klDiv P P = 0 ∧
      Measurable (Function.uncurry L) ∧
      (∀ i, HasSubgaussianMGF (fun z => L i z - trueRisk L (Measure.dirac ()) i)
        (1 / 4) (Measure.dirac ())) ∧
      (∀ S : Fin 1 → Unit, empiricalRisk L S = trueRisk L (Measure.dirac ())) ∧
      (∫⁻ i, ENNReal.ofReal (trueRisk L (Measure.dirac ()) i) ∂P) = ⊤ ∧
      (∫⁻ i, ENNReal.ofReal (-trueRisk L (Measure.dirac ()) i) ∂P) = ⊤ := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have h0 : p ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [p] at this
  have h1 : p ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num [p] at this
  let P := geometricMeasure p
  let a (n : ℕ) := (P.real {n})⁻¹
  let L (n : ℕ) (_ : Unit) := if n % 2 = 0 then a n else -a n
  have hr (n : ℕ) : trueRisk L (Measure.dirac ()) n = L n () := by
    rw [trueRisk_def, integral_dirac]
  have hd (f : ℕ → ℝ) (j : ℕ) (h : ∀ n, f (2 * n + j) = a (2 * n + j)) :
      (∫⁻ i, ENNReal.ofReal (f i) ∂P) = ⊤ := by
    rw [lintegral_countable', eq_top_iff]
    refine le_trans ?_ (tsum_comp_le_tsum_of_injective
      (show Function.Injective (fun n : ℕ => 2 * n + j) by intro x y he; dsimp at he; omega) _)
    have he (i : ℕ) : ENNReal.ofReal (a i) * P {i} = 1 := by
      have hp : 0 < P.real {i} := geometricMeasure_real_singleton_pos h0 h1 i
      unfold a
      rw [ENNReal.ofReal_inv_of_pos hp,
        Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.inv_mul_cancel]
      · exact fun hz => by simp [Measure.real, hz] at hp
      · exact measure_ne_top _ _
    simp only [h, he, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, le_refl]
  refine ⟨P, L, inferInstance, klDiv_self _, measurable_of_countable _, ?_, ?_,
    hd _ 0 (by intro n; simp [hr, L]), hd _ 1 (by intro n; simp [hr, L])⟩
  · intro i
    simp only [hr, L, sub_self]
    refine ⟨fun t => by simp, fun t => ?_⟩
    simp [mgf, show 0 ≤ (4 : ℝ)⁻¹ * t ^ 2 / 2 by positivity]
  · intro S
    funext i
    simp [hr, empiricalRisk_eq_sum_div, L]

end Cslib.MachineLearning.PACBayes
