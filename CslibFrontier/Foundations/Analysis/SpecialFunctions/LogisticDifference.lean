/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.LogisticMeasure
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Softplus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The logistic law from the positive-part price

In a pair law of site flags the price of two lines gives the mean positive part of their
biased difference. Differentiating that price recovers the law of the difference
[OpenAI2026HamiltonianPermanent, Section 10.2]. The argument treats strict thresholds directly:
the indicator of a strict exceedance is a subgradient of the positive part even at a tie.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.2][OpenAI2026HamiltonianPermanent]
-/

public section

open MeasureTheory Set Real Filter

namespace Cslib.Logistic

/-- Differentiability of the mean positive part identifies its derivative with the strict
upper tail. At a tie, zero is an admissible subgradient, so no atomlessness assumption is needed. -/
private theorem measureReal_Ioi_of_hasDerivAt_posPart (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hi : ∀ t : ℝ, Integrable (fun x => max 0 (x + t)) μ) {b p : ℝ}
    (hd : HasDerivAt (fun t => ∫ x, max 0 (x + t) ∂μ) p b) : μ.real (Ioi (-b)) = p := by
  let S := Ioi (-b)
  have hmin : IsLocalMin (fun t => (∫ x, max 0 (x + t) ∂μ) - μ.real S * t) b := by
    refine .of_forall fun t => ?_
    have hpt (x : ℝ) : max 0 (x + b) + S.indicator (fun _ => t - b) x ≤ max 0 (x + t) := by
      by_cases h : -b < x
      · rw [Set.indicator_of_mem (show x ∈ S from h), max_eq_right (by linarith : 0 ≤ x + b)]
        linarith [le_max_right 0 (x + t)]
      · rw [Set.indicator_of_notMem (show x ∉ S from h), max_eq_left (by linarith : x + b ≤ 0),
          zero_add]
        exact le_max_left _ _
    have hind : Integrable (S.indicator (fun _ => t - b)) μ :=
      (integrable_const _).indicator measurableSet_Ioi
    have h := integral_mono ((hi b).add hind) (hi t) hpt
    change (∫ x, max 0 (x + b) + S.indicator (fun _ => t - b) x ∂μ) ≤ _ at h
    rw [integral_add (hi b) hind, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul] at h
    change (∫ x, max 0 (x + b) ∂μ) - μ.real S * b ≤ (∫ x, max 0 (x + t) ∂μ) - μ.real S * t
    dsimp only [S] at *
    linarith
  have hz := hmin.hasDerivAt_eq_zero (hd.sub ((hasDerivAt_id b).const_mul (μ.real S)))
  simpa [S] using (sub_eq_zero.mp (by simpa using hz)).symm

/-- A positive-part price equal to the softplus at scale `r > 0` determines the entire
distribution, including its second moment. -/
theorem eq_scaledMeasure_of_posPart_price (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r)
    (hprice : ∀ t : ℝ, (∫ x, max 0 (x + t) ∂μ) = r * Real.softplus (t / r)) :
    μ = scaledMeasure r := by
  apply Measure.ext_of_Iic
  intro a
  have hder := ((Real.hasDerivAt_softplus (-a / r)).comp (-a)
    ((hasDerivAt_id (-a)).div_const r)).const_mul r
  have hd : HasDerivAt (fun t => ∫ x, max 0 (x + t) ∂μ) (Real.sigmoid (-a / r)) (-a) := by
    rw [funext hprice]
    change HasDerivAt (fun x => r * Real.softplus (x / r)) _ (-a) at hder
    convert hder using 1
    field_simp
  have hi (t : ℝ) : Integrable (fun x => max 0 (x + t)) μ := by
    by_contra h
    exact (mul_pos hr (Real.softplus_pos _)).ne' ((hprice t).symm.trans (integral_undef h))
  have htail := measureReal_Ioi_of_hasDerivAt_posPart μ hi hd
  rw [neg_neg] at htail
  have he : μ.real (Ioi a) = (scaledMeasure r).real (Ioi a) := by
    rw [htail, scaledMeasure_real_Ioi hr, neg_div]
  have hmeas : μ (Ioi a) = scaledMeasure r (Ioi a) :=
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp he
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), hmeas, measure_univ, measure_univ]

/-- Scaling the standard logistic law by a real factor scales the second moment by its square. -/
theorem integral_sq_scaledMeasure (r : ℝ) :
    (∫ x, x ^ 2 ∂scaledMeasure r) = r ^ 2 * ∫ x, x ^ 2 ∂measure := by
  rw [scaledMeasure,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul]

end Cslib.Logistic
