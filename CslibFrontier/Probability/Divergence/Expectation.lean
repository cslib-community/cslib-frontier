/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.ChangeOfMeasure
import CslibFrontier.Probability.Divergence.Mixture
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

/-!
# Convergence of expectations under vanishing relative entropy

We make the approximation in [PolyanskiyWu2025, Remark 4.4(1)] precise. Apply the
change-of-measure bound at a fixed positive scale, then use the derivative of the cumulant
generating function at zero to choose that scale. The two signs give both bounds.

We also prove convexity of the log partition functional on its finite domain.

For signed functions bounded in absolute value by one, the printed total variation bound
needs a factor of two with the book's convention. The range bound
`Cslib.ForMathlib.MeasureTheory.abs_integral_sub_le_tvDist_div_two` gives the correction
with endpoints −1 and 1. The opposite point masses below witness sharpness.
-/

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology

namespace Cslib.Probability

variable {α ι : Type*} [MeasurableSpace α] {l : Filter ι}
  {P : ι → Measure α} [∀ i, IsProbabilityMeasure (P i)] {Q : Measure α}
  [IsProbabilityMeasure Q] {f : α → ℝ} {s : ℝ}

private theorem eventually_integral_lt_of_klDiv
    (h : Tendsto (fun i => klDiv (P i) Q) l (𝓝 0)) (hf : Measurable f)
    (hs : 0 < s) (he : Integrable (fun x => Real.exp (s * |f x|)) Q)
    {b : ℝ} (hb : ∫ x, f x ∂Q < b) : ∀ᶠ i in l, ∫ x, f x ∂P i < b := by
  have hm : 0 ∈ interior (integrableExpSet f Q) := by
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.mpr hs) hs) ?_
    intro t ht
    change Integrable (fun x => Real.exp (t * f x)) Q
    refine he.mono (by fun_prop) (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact
        mul_le_mul_of_nonneg_right (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _))
  have hd := (analyticAt_cgf hm).differentiableAt.hasDerivAt.tendsto_slope_zero_right
  simp only [deriv_cgf_zero hm, probReal_univ, div_one, zero_add, cgf_zero, sub_zero,
    smul_eq_mul] at hd
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ∈ integrableExpSet f Q ∧
      t⁻¹ * cgf f Q t < b :=
    Eventually.and self_mem_nhdsWithin (Eventually.and
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hm))
      (hd.eventually (gt_mem_nhds hb)))
  obtain ⟨t, ht, hmem, hlt⟩ := hev.exists
  have hb' : 0 < t * b - cgf f Q t := sub_pos.mpr ((inv_mul_lt_iff₀ ht).mp hlt)
  have hk := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  filter_upwards [h.eventually (gt_mem_nhds ENNReal.zero_lt_top),
    hk.eventually (gt_mem_nhds (
      show ENNReal.toReal 0 < t * b - cgf f Q t by simpa using hb'))] with i hi hsmall
  have hi' := integrable_of_lintegral_exp_ne_top hi.ne
    (f := fun x => s * |f x|) (by fun_prop)
    (fun x => mul_nonneg hs.le (abs_nonneg _))
    ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp he.2).ne
  have hfi : Integrable f (P i) := (integrable_norm_iff hf.aestronglyMeasurable).mp
    ((integrable_const_mul_iff hs.ne'.isUnit _).mp hi')
  have hu := integral_le_toReal_klDiv_add_log_integral_exp hi.ne (hfi.const_mul t) hmem
  rw [integral_const_mul] at hu
  exact (mul_lt_mul_iff_right₀ ht).mp (hu.trans_lt (add_lt_of_lt_sub_right hsmall))

/-- For arbitrary probability laws approaching the reference in KL divergence, expectations
converge whenever the reference admits an exponential moment of the absolute value.
This is the limiting assertion of [PolyanskiyWu2025, Remark 4.4(1)]. -/
public theorem tendsto_integral_of_tendsto_klDiv_zero
    (h : Tendsto (fun i => klDiv (P i) Q) l (𝓝 0)) (hf : Measurable f)
    (hs : 0 < s) (he : Integrable (fun x => Real.exp (s * |f x|)) Q) :
    Tendsto (fun i => ∫ x, f x ∂P i) l (𝓝 (∫ x, f x ∂Q)) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun _ => eventually_integral_lt_of_klDiv h hf hs he⟩
  simpa [integral_neg] using eventually_integral_lt_of_klDiv h hf.neg hs (by simpa using he)
    (b := -b) (by simpa [integral_neg] using hb)

private example :
    let f : Bool → ℝ := fun x => if x then 1 else -1
    (∀ x, |f x| ≤ 1) ∧ tvDist (Measure.dirac true) (Measure.dirac false) / 2 <
      |(∫ x, f x ∂Measure.dirac true) - ∫ x, f x ∂Measure.dirac false| := by
  have h := tvDist_le_add (μ := Measure.dirac true) (ν := Measure.dirac false)
  simp only [probReal_univ] at h
  refine ⟨fun x => by cases x <;> simp, ?_⟩
  norm_num
  linarith

open scoped ENNReal in
-- Equation (4.15) includes null reference events and infinite divergence.
private example {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A) :
    (μ A : EReal) * (-ENNReal.log (ν A)) ≤ (klDiv μ ν : EReal) + Real.log 2 := by
  by_cases hk : klDiv μ ν = ⊤
  · simp [hk]
  rw [← EReal.coe_ennreal_toReal hk, ← EReal.coe_add]
  by_cases h : ν A = 0
  · rw [(klDiv_ne_top_iff.mp hk).1 h, EReal.coe_ennreal_zero, zero_mul]
    exact EReal.coe_nonneg.mpr (add_nonneg ENNReal.toReal_nonneg (Real.log_nonneg one_le_two))
  rw [ENNReal.log_pos_real h (measure_ne_top _ _),
    ← EReal.coe_ennreal_toReal (measure_ne_top μ A),
    ← EReal.coe_neg, ← Real.log_inv, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  simpa only [one_div, measureReal_def] using measureReal_mul_log_one_div_le hk hA
    (ENNReal.toReal_pos h (measure_ne_top _ _)) le_rfl

open Real

/-- The log partition functional is convex on its finite domain
[PolyanskiyWu2025, Remark 4.4(3)]. Normalizing both exponentials to have integral one
reduces the claim to convexity of the scalar exponential. -/
public theorem convexOn_log_integral_exp (μ : Measure α) [NeZero μ] :
    ConvexOn ℝ {f : α → ℝ | Integrable (fun x => exp (f x)) μ}
      (fun f => log (∫ x, exp (f x) ∂μ)) := by
  have aux {f g : α → ℝ} (hf : Integrable (fun x => exp (f x)) μ)
      (hg : Integrable (fun x => exp (g x)) μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hab : a + b = 1) :
      Integrable (fun x => exp (a * f x + b * g x)) μ ∧
      (∫ x, exp (a * f x + b * g x) ∂μ) ≤
        a * (∫ x, exp (f x) ∂μ) + b * (∫ x, exp (g x) ∂μ) := by
    have hm {k : α → ℝ} (hk : Integrable (fun x => exp (k x)) μ) :
        AEMeasurable k μ := by simpa using hk.aemeasurable.log
    have hfm := hm hf
    have hgm := hm hg
    have bound (x : α) : exp (a * f x + b * g x) ≤ a * exp (f x) + b * exp (g x) :=
      convexOn_exp.2 (Set.mem_univ (f x)) (Set.mem_univ (g x)) ha hb hab
    have hi : Integrable (fun x => exp (a * f x + b * g x)) μ := by
      refine ((hf.const_mul a).add (hg.const_mul b)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact bound x
    refine ⟨hi, ?_⟩
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hf.const_mul a) (hg.const_mul b)]
    exact integral_mono hi ((hf.const_mul a).add (hg.const_mul b)) bound
  refine ⟨fun f hf g hg _ _ ha hb hab => (aux (f := f) (g := g) hf hg ha hb hab).1, ?_⟩
  intro f hf g hg a b ha hb hab
  have hi := (aux (f := f) (g := g) hf hg ha hb hab).1
  have norm {k : α → ℝ} (hk : Integrable (fun x => exp (k x)) μ) :
      Integrable (fun x => exp (k x - log (∫ y, exp (k y) ∂μ))) μ ∧
      (∫ x, exp (k x - log (∫ y, exp (k y) ∂μ)) ∂μ) = 1 := by
    simp only [exp_sub, exp_log (integral_exp_pos hk)]
    exact ⟨hk.div_const _, by rw [integral_div, div_self (integral_exp_pos hk).ne']⟩
  obtain ⟨hfi, hfe⟩ := norm (k := f) hf
  obtain ⟨hgi, hge⟩ := norm (k := g) hg
  have h := (aux hfi hgi ha hb hab).2
  rw [hfe, hge, mul_one, mul_one, hab] at h
  simp_rw [mul_sub, sub_add_sub_comm, exp_sub, integral_div] at h
  exact (log_le_iff_le_exp (integral_exp_pos hi)).mpr ((div_le_one (exp_pos _)).mp h)

/-- A one-sided exponential moment does not suffice for expectation convergence in
[PolyanskiyWu2025, Remark 4.4(1)]. In this counterexample, moving weight 2⁻ⁿ to n
costs vanishing divergence but contributes −1 to the mean. -/
public theorem exists_tendsto_klDiv_zero_integral_sub_one :
    ∃ (Q : Measure ℕ) (P : ℕ → Measure ℕ) (f : ℕ → ℝ), IsProbabilityMeasure Q ∧
      (∀ n, IsProbabilityMeasure (P n)) ∧ Integrable f Q ∧ (∀ n, Integrable f (P n)) ∧
      Integrable (fun i => exp (f i)) Q ∧ Tendsto (fun n => klDiv (P n) Q) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ i, f i ∂P n) atTop (𝓝 ((∫ i, f i ∂Q) - 1)) := by
  let p : unitInterval := ⟨3 / 4, by norm_num⟩
  have hp : p ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [p] at this
  let Q := geometricMeasure p
  let f (n : ℕ) := -(2 ^ n : ℝ)
  let w (n : ℕ) := (1 / 2 : ℝ) ^ n
  let a (n : ℕ) := ENNReal.ofReal (w n)
  let b (n : ℕ) := ENNReal.ofReal (1 - w n)
  let P (n : ℕ) := a n • Measure.dirac n + b n • Q
  have hw (n) : 0 ≤ w n := by unfold w; positivity
  have hb (n) : 0 ≤ 1 - w n := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hab (n) : a n + b n = 1 := by
    rw [show a n + b n = _ from (ENNReal.ofReal_add (hw n) (hb n)).symm]
    simp
  have hi : Integrable f Q := by
    unfold Q
    rw [geometricMeasure_eq hp, integrable_sum_dirac_iff (by simp)]
    refine ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_right (3 / 4)).congr fun n => ?_
    simp only [p, f, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ n)]
    rw [ENNReal.toReal_ofReal (by exact mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)),
      mul_right_comm, ← mul_pow]
    norm_num
  have hd (n) : Integrable f (a n • Measure.dirac n) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hq (n) : Integrable f (b n • Q) := hi.smul_measure ENNReal.ofReal_ne_top
  refine ⟨Q, P, f, inferInstance, fun n => ⟨by simp [P, hab]⟩, hi,
    fun n => (hd n).add_measure (hq n), ?_, ?_, ?_⟩
  · exact (integrable_const (μ := Q) (1 : ℝ)).mono_nonneg
      (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun i => (exp_pos _).le)
      (ae_of_all _ fun i => exp_le_one_iff.mpr (by unfold f; simp))
  · have hs := summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (1 / 2 : ℝ)) (by norm_num)
    have ht := ((hs.mul_left (-log (1 / 4))).add
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).mul_left (-log (3 / 4)))).tendsto_atTop_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht)
      (fun _ => bot_le) ?_
    intro n
    have h := klDiv_smul_add_smul_le (Measure.dirac n) Q Q Q (hab n)
    rw [← add_smul, hab, one_smul, klDiv_self, mul_zero, add_zero] at h
    refine h.trans (le_of_eq ?_)
    have he : Q.real {n} = (1 / 4) ^ n * (3 / 4) := by
      rw [geometricMeasure_real_singleton hp]; norm_num [p]
    have hn : Q {n} ≠ 0 := by
      have ht' : 0 < Q.real {n} := by rw [he]; positivity
      exact fun hz => by simp [Measure.real, hz] at ht'
    rw [← ENNReal.ofReal_toReal (klDiv_dirac_ne_top hn), toReal_klDiv_dirac hn, he,
      Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    unfold a w
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)
    refine (show Tendsto (fun n => -1 + (1 - w n) * ∫ i, f i ∂Q) atTop
      (𝓝 ((∫ i, f i ∂Q) - 1)) from by
        simpa [w, sub_eq_add_neg, add_comm] using
          (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const
            (∫ i, f i ∂Q)).const_add (-1)).congr fun n => ?_
    rw [integral_add_measure (hd n) (hq n), integral_smul_measure, integral_smul_measure,
      integral_dirac, smul_eq_mul, smul_eq_mul]
    unfold a b
    rw [ENNReal.toReal_ofReal (hw n), ENNReal.toReal_ofReal (hb n)]
    simp [w, f]

end Cslib.Probability
