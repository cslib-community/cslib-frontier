/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Invariance
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Probability.ExponentialTail
import CslibFrontier.Probability.SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Variance proxies for Gaussian and sign laws

A centered Gaussian admits its variance as its least moment-generating function
proxy. The usual two-sided tail bound need not give the same proxy in reverse.
The reverse implication below uses a factor of 18. For small arguments convexity
controls the centered exponential remainder by a square exponential moment.
For large arguments a completed square suffices.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Definition 4.15 and
  subsequent observations, pp. 85–86.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Cslib.BitString
open scoped NNReal

/-- A centered Gaussian has optimal sub-Gaussian variance proxy equal to its variance. -/
theorem hasSubgaussianMGF_gaussianReal_iff {v c : ℝ≥0} :
    HasSubgaussianMGF id c (gaussianReal 0 v) ↔ v ≤ c := by
  constructor
  · intro h
    have hv := h.variance_le
    rw [variance_id_gaussianReal] at hv
    exact hv
  · intro h
    refine ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => ?_⟩
    simp only [mgf_id_gaussianReal, zero_mul, zero_add]
    gcongr

/-- A fair sign satisfies the two-sided tail estimate with proxy 3/4, yet the
MGF inequality fails with this proxy. Equivalence of sub-Gaussian criteria in the
discussion after Definition 4.15 must allow a change of constants. -/
theorem rademacher_tail_not_hasSubgaussianMGF :
    (∫ x, x ∂rademacher) = 0 ∧
    (∀ t : ℝ, 0 ≤ t → rademacher.real {x | t < |x|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (3 / 4 : ℝ)))) ∧
    ¬ HasSubgaussianMGF id (3 / 4) rademacher := by
  refine ⟨hasInvarianceMoments_rademacher.integral_id, fun t ht => ?_, fun h => ?_⟩
  · have hm : MeasurableSet {x : ℝ | t < |x|} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [← integral_indicator_one hm, integral_rademacher]
    by_cases h : t < 1
    · norm_num [h]
      have he : 0 ≤ Real.log 2 + -t ^ 2 / (3 / 2 : ℝ) := by
        nlinarith [Real.log_two_gt_d9, pow_le_one₀ ht h.le (n := 2)]
      simpa only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
        Real.one_le_exp he
    simp [h, (Real.exp_pos _).le]
  · have hv := h.variance_le
    rw [variance_eq_integral aemeasurable_id, integral_rademacher, integral_rademacher] at hv
    norm_num at hv

open Real

private lemma exp_le_add_exp_sq (x : ℝ) : exp x ≤ x + exp (x ^ 2) := by
  rcases le_or_gt |x| 1 with h | h
  · linarith [(le_abs_self _).trans (abs_exp_sub_one_sub_id_le h), add_one_le_exp (x ^ 2)]
  rcases lt_abs.mp h with hp | hn
  · exact (exp_le_exp.mpr (show x ≤ x ^ 2 by nlinarith)).trans (le_add_of_nonneg_left (by linarith))
  · linarith [exp_le_one_iff.mpr (show x ≤ 0 by linarith), add_one_le_exp (x ^ 2),
      show -x ≤ x ^ 2 by nlinarith]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

private lemma integral_exp_sq_of_tail (hX : AEMeasurable X μ) {c : ℝ} (hc : 0 < c)
    (htail : ∀ t : ℝ, 0 < t → μ.real {x | t < |X x|} ≤ 2 * exp (-t ^ 2 / (2 * c))) :
    Integrable (fun x => exp (X x ^ 2 / (4 * c))) μ ∧
      ∫ x, exp (X x ^ 2 / (4 * c)) ∂μ ≤ 3 := by
  have ht (t : ℝ) (ht : 0 < t) :
      μ {x | t < |X x ^ 2 / (2 * c)|} ≤ ENNReal.ofReal (2 * exp (-t)) := by
    have h := htail (√(t * (2 * c))) (by positivity)
    rw [sq_sqrt (by positivity), neg_div, mul_div_cancel_right₀ _ (by positivity)] at h
    refine (measure_mono ?_).trans ((ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal h))
    intro x hx
    simp only [Set.mem_ofPred_eq, abs_of_nonneg (by positivity : 0 ≤ X x ^ 2 / (2 * c))] at hx
    exact (Real.sqrt_lt (by positivity) (abs_nonneg _)).mpr
      (by rw [sq_abs]; exact (lt_div_iff₀ (by positivity)).mp hx)
  have h := integral_exp_abs_half_le_of_tail (X := fun x => X x ^ 2 / (2 * c)) (by fun_prop) ht
  have he (x : Ω) : |X x ^ 2 / (2 * c)| / 2 = X x ^ 2 / (4 * c) := by
    rw [abs_of_nonneg (by positivity)]
    ring
  simpa only [he] using h

private lemma mgf_of_integral_exp_sq (hi : Integrable X μ) (hz : ∫ x, X x ∂μ = 0)
    {c : ℝ} (hc : 0 < c) (he : Integrable (fun x => exp (X x ^ 2 / (4 * c))) μ)
    (hb : ∫ x, exp (X x ^ 2 / (4 * c)) ∂μ ≤ 3) (t : ℝ) :
    Integrable (fun x => exp (t * X x)) μ ∧ mgf X μ t ≤ exp (9 * c * t ^ 2) := by
  let a := c * t ^ 2
  let Z := fun x => X x ^ 2 / (4 * c)
  have ha : 0 ≤ a := by unfold a; positivity
  have hu (x : Ω) : exp (t * X x) ≤ exp a * exp (Z x) := by
    rw [← exp_add, exp_le_exp]
    unfold Z a
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (X x - 2 * c * t)]
  have ht : Integrable (fun x => exp (t * X x)) μ :=
    (he.const_mul (exp a)).mono' (by fun_prop) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact hu x)
  refine ⟨ht, ?_⟩
  change ∫ x, exp (t * X x) ∂μ ≤ _
  rw [mul_assoc 9 c, show c * t ^ 2 = a from rfl]
  rcases le_or_gt (4 * a) 1 with hs | hs
  · have hsmall (x : Ω) : exp (t * X x) ≤ t * X x + (4 * a * exp (Z x) + (1 - 4 * a)) := by
      have h := convexOn_exp.2 (Set.mem_univ (Z x)) (Set.mem_univ (0 : ℝ))
        (show 0 ≤ 4 * a by positivity) (sub_nonneg.mpr hs) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
      rw [show 4 * a * Z x = (t * X x) ^ 2 by unfold a Z; field_simp] at h
      exact (exp_le_add_exp_sq _).trans (by gcongr)
    have hi' := he.const_mul (4 * a)
    refine (integral_mono ht ((hi.const_mul t).add (hi'.add (integrable_const _))) hsmall).trans ?_
    rw [integral_add' (hi.const_mul t) (hi'.add (integrable_const _)),
      integral_add' hi' (integrable_const _), integral_const_mul, integral_const_mul,
      hz, integral_const, probReal_univ, one_smul]
    nlinarith [add_one_le_exp (9 * a), mul_le_mul_of_nonneg_left hb ha]
  · refine (integral_mono ht (he.const_mul (exp a)) hu).trans ?_
    rw [integral_const_mul, show 9 * a = a + 8 * a by ring, exp_add]
    exact mul_le_mul_of_nonneg_left (hb.trans (by linarith [add_one_le_exp (8 * a)]))
      (exp_pos _).le

/-- A centered variable with a Gaussian tail has a sub-Gaussian MGF after
enlarging the proxy. The factor 18 is an explicit sufficient constant from
the proof here, with no claim of optimality. Together with
`ProbabilityTheory.HasSubgaussianMGF.measure_abs_ge_le` this gives the
equivalence up to constants discussed after Definition 4.15. -/
theorem hasSubgaussianMGF_of_tail {c : ℝ≥0} (hc : 0 < c) (hX : AEMeasurable X μ)
    (hz : ∫ x, X x ∂μ = 0)
    (htail : ∀ t : ℝ, 0 < t → μ.real {x | t < |X x|} ≤ 2 * exp (-t ^ 2 / (2 * c))) :
    HasSubgaussianMGF X (18 * c) μ := by
  obtain ⟨he, hb⟩ := integral_exp_sq_of_tail hX (NNReal.coe_pos.mpr hc) htail
  have hi : Integrable X μ := by
    have hc' : 0 < 4 * (c : ℝ) := by positivity
    refine ((integrable_const (1 : ℝ)).add (he.const_mul (4 * (c : ℝ)))).mono'
      hX.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (X x ^ 2 / (4 * c))) hc'.le
    rw [mul_add, mul_div_cancel₀ _ hc'.ne'] at h
    nlinarith [sq_nonneg (|X x| - 1), sq_abs (X x)]
  have h := mgf_of_integral_exp_sq hi hz (NNReal.coe_pos.mpr hc) he hb
  refine ⟨fun t => (h t).1, fun t => (h t).2.trans_eq ?_⟩
  push_cast
  congr 1
  ring

end Cslib.Probability
