/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import CslibFrontier.Probability.Coding.GaussianNoise
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Probability.MutualInformation.Convexity
import CslibFrontier.Probability.Divergence.Gaussian

/-!
# Information through a Gaussian channel

Average the divergence from each translated noise law to the output law.
For Gaussian input the quadratic contribution cancels the variance ratio.
The input need not be centered or have positive variance.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, pp. 47–48, Examples 3.2–3.3,
  p. 68, Remark 4.1, pp. 98–99, Example 5.1, and pp. 100–101, Theorem 5.11(1–2).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Real
open Cslib.ForMathlib.ProbabilityTheory
open scoped ENNReal NNReal

private lemma mean_gaussian_kl {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (m : ℝ) {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0)
    (hi : Integrable (fun x => (x - m) ^ 2) μ) :
    (∫⁻ x, klDiv (gaussianNoise v x) (gaussianReal m w) ∂μ) =
      ENNReal.ofReal ((log (w / v) +
        ((v : ℝ) + ∫ x, (x - m) ^ 2 ∂μ) / w - 1) / 2) := by
  simp only [gaussianNoise_apply, klDiv_gaussianReal _ _ hv hw]
  have hj : Integrable (fun x => (v + (x - m) ^ 2) / (w : ℝ)) μ :=
    ((integrable_const (v : ℝ)).add hi).div_const (w : ℝ)
  have hk : Integrable (fun x => log (w / v) + (v + (x - m) ^ 2) / w) μ :=
    (integrable_const (log (w / v))).add hj
  have ha : Integrable (fun x => (log (w / v) + (v + (x - m) ^ 2) / w - 1) / 2)
      μ := (hk.sub (integrable_const 1)).div_const 2
  rw [← ofReal_integral_eq_lintegral_ofReal ha
    (Filter.Eventually.of_forall fun x => gaussianKL_nonneg (x - m) hv hw)]
  rw [integral_div, integral_sub hk (integrable_const _), integral_add (integrable_const _) hj,
    integral_div, integral_add (integrable_const _) hi]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma gaussian_projection {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (m : ℝ) (s : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0)
    (hi : Integrable (fun x => (x - m) ^ 2) μ) :
    measureMutualInfo (μ ⊗ₘ gaussianNoise v) +
        klDiv (gaussianNoise v ∘ₘ μ) (gaussianReal m (s + v)) =
      ENNReal.ofReal ((log (1 + (s : ℝ) / v) +
        ((∫ x, (x - m) ^ 2 ∂μ) - s) / (s + (v : ℝ))) / 2) := by
  have hw : s + v ≠ 0 := by positivity
  rw [← lintegral_klDiv_eq_measureMutualInfo_add, mean_gaussian_kl m hv hw hi, NNReal.coe_add]
  rw [add_div, div_self (by positivity), add_comm _ (1 : ℝ)]
  congr 1
  field_simp
  ring

/-- Information in nats from a Gaussian input through independent additive
Gaussian noise, as half the logarithm of one plus the signal-to-noise ratio. -/
theorem measureMutualInfo_gaussianNoise (m : ℝ) (s : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0) :
    measureMutualInfo (gaussianReal m s ⊗ₘ gaussianNoise v) =
      ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2) := by
  have h := gaussian_projection (μ := gaussianReal m s) m s hv
    (((memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const m)).integrable_sq)
  simpa only [gaussianNoise_comp_gaussianReal, klDiv_self, add_zero,
    integral_sub_mean_sq_gaussianReal, sub_self, zero_div] using h

/-- Theorem 5.11(2). Gaussian input maximizes information at a given variance
budget. The printed equality case needs the centering convention of the proof:
without centering, every translate of the Gaussian is optimal. -/
theorem gaussianNoise_optimal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s v : ℝ≥0} (hv : v ≠ 0) (hi : MemLp id 2 μ) (hs : Var[id; μ] ≤ s) :
    measureMutualInfo (μ ⊗ₘ gaussianNoise v) ≤ ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2) ∧
    (measureMutualInfo (μ ⊗ₘ gaussianNoise v) = ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2) ↔
      μ = gaussianReal (∫ x, x ∂μ) s) := by
  let m := ∫ x, x ∂μ
  have h := gaussian_projection (μ := μ) m s hv ((hi.sub (memLp_const m)).integrable_sq)
  rw [variance_eq_integral measurable_id.aemeasurable] at hs
  have hnon : ((∫ x, (x - m) ^ 2 ∂μ) - s) / (s + (v : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by positivity)
  have hb := h.le.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (add_le_of_nonpos_right hnon) zero_le_two))
  refine ⟨le_self_add.trans hb, ?_, fun hμ => ?_⟩
  · intro he
    rw [he] at hb
    have hk := (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
      (hb.trans_eq (add_zero _).symm)
    apply gaussianNoise_comp_injective v
    rw [gaussianNoise_comp_gaussianReal]
    exact klDiv_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hk)
  · rw [hμ, measureMutualInfo_gaussianNoise _ _ hv]

private lemma moment_about {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : MemLp id 2 μ) (m : ℝ) :
    (∫ x, (x - m) ^ 2 ∂μ) = Var[id; μ] + ((∫ x, x ∂μ) - m) ^ 2 := by
  have h := variance_eq_sub (hi.sub (memLp_const m))
  change Var[fun x => id x - m; μ] =
    (∫ x, (x - m) ^ 2 ∂μ) - (∫ x, x - m ∂μ) ^ 2 at h
  rw [variance_sub_const hi.aestronglyMeasurable,
    integral_sub (f := fun x : ℝ => x) (hi.integrable (by norm_num)) (integrable_const m),
    integral_const, probReal_univ, one_smul] at h
  exact (eq_sub_iff_add_eq.mp h).symm

/-- Remark 4.1. Among all Gaussian reference laws, including point masses,
the moment-matched output minimizes the mean divergence. Taking unit noise
variance gives the printed bound. -/
theorem isLeast_gaussianNoise_reference {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {v : ℝ≥0} (hv : v ≠ 0) (hi : MemLp id 2 μ) :
    IsLeast {d | ∃ (m : ℝ) (w : ℝ≥0),
      d = ∫⁻ x, klDiv (gaussianNoise v x) (gaussianReal m w) ∂μ}
      (ENNReal.ofReal (log (1 + Var[id; μ] / v) / 2)) := by
  let m := ∫ x, x ∂μ
  let s : ℝ≥0 := ⟨Var[id; μ], variance_nonneg _ _⟩
  let G := gaussianReal m s
  have hg : MemLp id 2 G := memLp_id_gaussianReal' 2 (by norm_num)
  have same (z : ℝ) (w : ℝ≥0) :
      (∫⁻ x, klDiv (gaussianNoise v x) (gaussianReal z w) ∂μ) =
       ∫⁻ x, klDiv (gaussianNoise v x) (gaussianReal z w) ∂G := by
    by_cases hw : w = 0
    · have ht (x : ℝ) : klDiv (gaussianNoise v x) (gaussianReal z w) = ⊤ := by
        have := nullSingletonClass_gaussianReal (μ := x) hv
        rw [gaussianNoise_apply, hw, gaussianReal_zero_var, klDiv_eq_top_iff]
        intro hac
        have h := hac (show Measure.dirac z {z}ᶜ = 0 by simp)
        simp [prob_compl_eq_one_sub (measurableSet_singleton z)] at h
      simp [ht]
    rw [mean_gaussian_kl z hv hw ((hi.sub (memLp_const z)).integrable_sq),
      mean_gaussian_kl z hv hw ((hg.sub (memLp_const z)).integrable_sq),
      moment_about hi, moment_about hg]
    unfold G
    rw [variance_id_gaussianReal, integral_id_gaussianReal]
    rfl
  change IsLeast _ (ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2))
  rw [← measureMutualInfo_gaussianNoise m s hv]
  constructor
  · refine ⟨m, s + v, ?_⟩
    rw [same, lintegral_klDiv_eq_measureMutualInfo_add]
    simp [G, gaussianNoise_comp_gaussianReal]
  rintro _ ⟨z, w, rfl⟩
  rw [same, lintegral_klDiv_eq_measureMutualInfo_add]
  exact le_self_add

private lemma fourth_moment (s : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal 0 s = 3 * (s : ℝ) ^ 2 := by
  have hm : (gaussianReal 0 1).map (√(s : ℝ) * ·) = gaussianReal 0 s := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) (NNReal.eq (Real.sq_sqrt s.coe_nonneg))
  rw [← hm, integral_map (by fun_prop : Measurable (√(s : ℝ) * ·)).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 4) _)]
  simp only [mul_pow, integral_const_mul, integral_pow_four_gaussianReal]
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt s.coe_nonneg, mul_comm]

private lemma moments_mix {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ≥0∞} (hab : a + b = 1) (hμ : MemLp id 4 μ) (hν : MemLp id 4 ν)
    (n : ℕ) (hn : n ≤ 4) :
    (∫ x, x ^ n ∂(a • μ + b • ν)) =
      a.toReal * (∫ x, x ^ n ∂μ) + b.toReal * (∫ x, x ^ n ∂ν) := by
  have hi (P : Measure ℝ) [IsProbabilityMeasure P] (hp : MemLp id 4 P) :
      Integrable (fun x => x ^ n) P := by
    by_cases hz : n = 0
    · simp [hz]
    have h : MemLp id (n : ℝ≥0∞) P := hp.mono_exponent (by exact_mod_cast hn)
    exact (integrable_norm_iff (by fun_prop)).mp (by simpa using h.integrable_norm_pow hz)
  rw [integral_add_measure ((hi μ hμ).smul_measure
      (ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq hab)))
    ((hi ν hν).smul_measure (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hab))),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]

private lemma excess_moments (s : ℝ≥0) (hs : s ≠ 0) {k : ℝ}
    (hk : 3 * (s : ℝ) ^ 2 < k) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp id 4 ν ∧ (∫ x, x ∂ν) = 0 ∧
      (∫ x, x ^ 2 ∂ν) = (s : ℝ) ∧ (∫ x, x ^ 4 ∂ν) = k := by
  have hs' : 0 < (s : ℝ) := by positivity
  have hk' : 0 < k := lt_of_le_of_lt (by positivity) hk
  let w : ℝ≥0 := ⟨k / (3 * s), by positivity⟩
  have hw : (s : ℝ) < w := (lt_div_iff₀ (by positivity : 0 < 3 * (s : ℝ))).mpr (by nlinarith)
  let t := (s : ℝ) / w
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr (div_le_one_of_le₀ hw.le (by positivity))
  let a := ENNReal.ofReal t
  let b := ENNReal.ofReal (1 - t)
  have hab : a + b = 1 := by
    unfold a b
    rw [← ENNReal.ofReal_add ht ht']
    simp
  have hm (v : ℝ≥0) : MemLp id 4 (gaussianReal 0 v) := memLp_id_gaussianReal' _ (by norm_num)
  refine ⟨a • gaussianReal 0 w + b • gaussianReal 0 0, ⟨by simp [hab]⟩,
    ((hm w).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hm 0).smul_measure ENNReal.ofReal_ne_top), ?_, ?_, ?_⟩
  · simpa [integral_id_gaussianReal] using moments_mix hab (hm w) (hm 0) 1 (by decide)
  · rw [moments_mix hab (hm w) (hm 0) 2 (by decide), integral_sq_gaussianReal_zero,
      integral_sq_gaussianReal_zero]
    simp [a, ENNReal.toReal_ofReal ht, t, div_mul_cancel₀ _ (hs'.trans hw).ne']
  · rw [moments_mix hab (hm w) (hm 0) 4 le_rfl, fourth_moment, fourth_moment]
    rw [show a.toReal = t from ENNReal.toReal_ofReal ht]
    simp only [t, show (w : ℝ) = k / (3 * s) from rfl, NNReal.coe_zero]
    field_simp
    ring

/-- Centered real probability laws with specified second and fourth moments.
The fourth-moment integrability requirement rules out the default value of
the Bochner integral on nonintegrable functions. -/
@[expose] def centeredMomentLaws (s : ℝ≥0) (k : ℝ) : Set (Measure ℝ) :=
  {μ | IsProbabilityMeasure μ ∧ MemLp id 4 μ ∧ (∫ x, x ∂μ) = 0 ∧
    (∫ x, x ^ 2 ∂μ) = (s : ℝ) ∧ (∫ x, x ^ 4 ∂μ) = k}

private lemma mix_member {s : ℝ≥0} (hs : s ≠ 0) {k : ℝ}
    (hk : 3 * (s : ℝ) ^ 2 < k) {a : ℝ≥0∞} (ha : a < 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      a • gaussianReal 0 s + (1 - a) • ν ∈ centeredMomentLaws s k := by
  let b := 1 - a
  have hab : a + b = 1 := add_tsub_cancel_of_le ha.le
  have hat := ne_top_of_le_ne_top ENNReal.one_ne_top ha.le
  have hbt := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hab)
  have hb : 0 < b.toReal := ENNReal.toReal_pos (tsub_pos_of_lt ha).ne' hbt
  have hr : a.toReal + b.toReal = 1 := by rw [← ENNReal.toReal_add hat hbt, hab, ENNReal.toReal_one]
  obtain ⟨ν, hν, hv, hm, h₂, h₄⟩ := excess_moments s hs
    (show 3 * (s : ℝ) ^ 2 < 3 * (s : ℝ) ^ 2 + (k - 3 * (s : ℝ) ^ 2) / b.toReal from
      lt_add_of_pos_right _ (div_pos (sub_pos.mpr hk) hb))
  have hg : MemLp id 4 (gaussianReal 0 s) := memLp_id_gaussianReal' _ (by norm_num)
  refine ⟨ν, hν, ⟨by simp [add_tsub_cancel_of_le ha.le]⟩,
    (hg.smul_measure hat).add_measure (hv.smul_measure hbt), ?_, ?_, ?_⟩
  · simpa [integral_id_gaussianReal, hm] using moments_mix hab hg hv 1 (by decide)
  · rw [moments_mix hab hg hv 2 (by decide), integral_sq_gaussianReal_zero, h₂,
      ← add_mul, hr, one_mul]
  · rw [moments_mix hab hg hv 4 le_rfl, fourth_moment, h₄, mul_add b.toReal,
      mul_div_cancel₀ _ hb.ne', ← add_assoc, ← add_mul, hr, one_mul, add_sub_cancel]

-- The single extra atom in Example 5.1 violates the zero-mean constraint
-- for every positive weight and every nonzero location.
private example (s : ℝ≥0) (k x : ℝ) (hx : x ≠ 0) {a b : ℝ≥0∞}
    (hab : a + b = 1) (hb : b ≠ 0) :
    a • gaussianReal 0 s + b • Measure.dirac x ∉ centeredMomentLaws s k := by
  rintro ⟨_, _, hm, _⟩
  have ht := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hab)
  have he := moments_mix (μ := gaussianReal 0 s) (ν := Measure.dirac x) hab
    (memLp_id_gaussianReal' 4 (by norm_num)) (memLp_dirac (by finiteness)) 1 (by decide)
  simp only [pow_one, hm, integral_id_gaussianReal, integral_dirac, mul_zero, zero_add] at he
  exact (mul_ne_zero (ENNReal.toReal_pos hb ht).ne' hx) he.symm

-- At zero power the positive fourth-moment constraint is infeasible.
private example {k : ℝ} (hk : 0 < k) : centeredMomentLaws 0 k = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro μ ⟨hμ, h4, _, h₂, h₄⟩
  have hi : MemLp id 2 μ := h4.mono_exponent (by norm_num)
  have he : (fun x : ℝ => x ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg x) hi.integrable_sq).mp h₂
  have h : (fun x : ℝ => x ^ 4) =ᵐ[μ] 0 := by
    filter_upwards [he] with x hx
    change x ^ 2 = 0 at hx
    simp [sq_eq_zero_iff.mp hx]
  rw [integral_congr_ae h, Pi.zero_def, integral_zero] at h₄
  exact hk.ne h₄

/-- Example 5.1. A fourth moment above the Gaussian value leaves the capacity
unchanged, but no feasible input attains it. The unique optimal reference is
the Gaussian output. This holds at any positive power and noise variance.

The printed single extra atom would change the mean. Instead
mix the original Gaussian with a small amount of a second centered law
of exactly the same variance, itself a mixture of zero and a wider Gaussian. -/
theorem gaussianNoise_fourth_moment {s v : ℝ≥0} (hs : s ≠ 0) (hv : v ≠ 0)
    {k : ℝ} (hk : 3 * (s : ℝ) ^ 2 < k) :
    let C := ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2)
    (⨆ μ ∈ centeredMomentLaws s k, measureMutualInfo (μ ⊗ₘ gaussianNoise v)) = C ∧
    (∀ μ ∈ centeredMomentLaws s k, measureMutualInfo (μ ⊗ₘ gaussianNoise v) < C) ∧
    ∀ R : Measure ℝ, IsProbabilityMeasure R →
      ((⨆ μ ∈ centeredMomentLaws s k, ∫⁻ x, klDiv (gaussianNoise v x) R ∂μ) = C ↔
        R = gaussianReal 0 (s + v)) := by
  intro C
  let κ := gaussianNoise v
  let G := gaussianReal 0 s
  have hg : measureMutualInfo (G ⊗ₘ κ) = C := measureMutualInfo_gaussianNoise _ _ hv
  have upper (μ : Measure ℝ) (hμ : μ ∈ centeredMomentLaws s k) :
      measureMutualInfo (μ ⊗ₘ κ) < C ∧
      (∫⁻ x, klDiv (κ x) (gaussianReal 0 (s + v)) ∂μ) = C := by
    obtain ⟨hprob, h4, hm, h₂, h₄⟩ := hμ
    have hi : MemLp id 2 μ := h4.mono_exponent (by norm_num)
    have hvar : Var[id; μ] = s := by
      rw [variance_eq_sub hi]
      change (∫ x, x ^ 2 ∂μ) - (∫ x, x ∂μ) ^ 2 = _
      simp [hm, h₂]
    obtain ⟨hle, he⟩ := gaussianNoise_optimal hv hi hvar.le
    refine ⟨lt_of_le_of_ne hle (fun h => ?_), ?_⟩
    · have heq := he.mp h
      rw [hm] at heq
      rw [heq, fourth_moment] at h₄
      exact hk.ne h₄
    rw [lintegral_klDiv_eq_measureMutualInfo_add, gaussian_projection 0 s hv
      ((hi.sub (memLp_const 0)).integrable_sq)]
    simp [h₂, C]
  refine ⟨le_antisymm (iSup₂_le fun μ hμ => (upper μ hμ).1.le) ?_,
    fun μ hμ => (upper μ hμ).1, fun R hR => ⟨fun he => ?_, fun he => ?_⟩⟩
  · refine ENNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
    obtain ⟨ν, hν, hm⟩ := mix_member hs hk ha
    rw [← hg]
    refine le_iSup_of_le _ (le_iSup_of_le hm ?_)
    exact le_self_add.trans (le_measureMutualInfo_smul_add_smul_compProd G ν κ
      (add_tsub_cancel_of_le ha.le))
  · have hb : (∫⁻ x, klDiv (κ x) R ∂G) ≤ C := by
      refine ENNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
      obtain ⟨ν, hν, hm⟩ := mix_member hs hk ha
      rw [← he]
      refine le_iSup_of_le _ (le_iSup_of_le hm ?_)
      rw [lintegral_add_measure, lintegral_smul_measure]
      exact le_self_add
    have h := hb.trans_eq hg.symm
    have heq := (lintegral_klDiv_eq_measureMutualInfo_iff G R κ).mp
      (le_antisymm h ((isLeast_lintegral_klDiv G κ).2 ⟨R, hR, rfl⟩))
    exact (heq.resolve_left (hg.trans_ne ENNReal.ofReal_ne_top)).symm.trans
      (gaussianNoise_comp_gaussianReal _ _ _)
  · subst R
    obtain ⟨ν, _, hm⟩ := mix_member hs hk zero_lt_one
    exact le_antisymm (iSup₂_le fun μ hμ => (upper μ hμ).2.le)
      (le_iSup_of_le _ (le_iSup_of_le hm (upper _ hm).2.ge))

-- A unit shift disproves the equality criterion in (5.22) without centering.
private example (s : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0) :
    Var[id; gaussianReal 1 s] = s ∧ gaussianReal 1 s ≠ gaussianReal 0 s ∧
      measureMutualInfo (gaussianReal 1 s ⊗ₘ gaussianNoise v) =
        measureMutualInfo (gaussianReal 0 s ⊗ₘ gaussianNoise v) := by
  simp [variance_id_gaussianReal, gaussianReal_ext_iff, measureMutualInfo_gaussianNoise _ _ hv]

/-- At zero noise the information is infinite for every nonconstant Gaussian input.
This is the extended-value endpoint of the capacity formula in Theorem 5.11(1). -/
theorem measureMutualInfo_gaussianNoise_zero (m : ℝ) {s : ℝ≥0} (hs : s ≠ 0) :
    measureMutualInfo (gaussianReal m s ⊗ₘ gaussianNoise 0) = ⊤ := by
  have : NullSingletonClass (gaussianReal m s) := nullSingletonClass_gaussianReal hs
  rw [gaussianNoise_zero, Measure.compProd_id]
  exact (measureMutualInfo_diagonal _ fun s hs => by
    simp [prob_compl_eq_one_sub hs.measurableSet, hs.measure_zero]).2

-- At zero noise, positive input variance need not exhaust the budget for equality.
private example :
    Var[id; gaussianReal 0 1] < (2 : ℝ) ∧
      measureMutualInfo (gaussianReal 0 1 ⊗ₘ gaussianNoise 0) =
        measureMutualInfo (gaussianReal 0 2 ⊗ₘ gaussianNoise 0) := by
  rw [measureMutualInfo_gaussianNoise_zero _ one_ne_zero,
    measureMutualInfo_gaussianNoise_zero _ (by norm_num), variance_id_gaussianReal]
  norm_num

/-- A zero input variance forces zero information at every noise level,
including when the channel is noiseless. -/
theorem measureMutualInfo_gaussianNoise_of_variance_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hi : MemLp id 2 μ) (hs : Var[id; μ] = 0) (v : ℝ≥0) :
    measureMutualInfo (μ ⊗ₘ gaussianNoise v) = 0 := by
  apply measureMutualInfo_eq_zero_of_fst_eq_dirac _ (x := μ[id])
  rw [Measure.fst_compProd]
  have h : id =ᵐ[μ] fun _ => μ[id] := ae_eq_integral_of_variance_eq_zero hi hs
  simpa using Measure.map_congr h

private theorem regression_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ}
    (a : ℝ) (ha : a ≠ 0) (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hc : cov[X, Y; P] = a * Var[X; P]) :
    measureMutualInfo (P.map fun ω => (X ω, Y ω)) =
      measureMutualInfo (gaussianReal (P[fun ω => a * X ω]) (a ^ 2 * Var[X; P]).toNNReal ⊗ₘ
        gaussianNoise (Var[Y - fun ω => a * X ω; P]).toNNReal) := by
  have := h.isProbabilityMeasure
  let U := fun ω => a * X ω
  let Z := Y - U
  have hg : HasGaussianLaw (fun ω => (X ω, Z ω)) P :=
    h.map_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ))
  have gu : HasGaussianLaw U P := h.fst.fun_smul a
  have hi : IndepFun X Z P := hg.indepFun_of_covariance_eq_zero (by
    rw [show Z = Y - U from rfl,
      covariance_sub_right h.fst.memLp_two h.snd.memLp_two gu.memLp_two]
    unfold U
    rw [covariance_const_mul_right, covariance_self h.fst.aemeasurable, hc, sub_self])
  let b := P[Z]
  let F := fun x : ℝ => a * x
  let G := fun y : ℝ => y - b
  have hf : MeasurableEmbedding F :=
    (show Measurable F by unfold F; fun_prop).measurableEmbedding (mul_right_injective₀ ha)
  have hg' : MeasurableEmbedding G :=
    (show Measurable G by unfold G; fun_prop).measurableEmbedding sub_left_injective
  have hind : IndepFun U (G ∘ Z) P := hi.comp hf.measurable hg'.measurable
  have hz := hg.snd.aemeasurable
  have hj := hind.map_prod_eq_prod_map_map gu.aemeasurable (hg'.measurable.comp_aemeasurable hz)
  rw [← AEMeasurable.map_map_of_aemeasurable hg'.measurable.aemeasurable hz,
    hg.snd.map_eq_gaussianReal, gu.map_eq_gaussianReal,
    show Var[U; P] = a ^ 2 * Var[X; P] from variance_const_mul a X P] at hj
  unfold G at hj
  rw [gaussianReal_map_sub_const, show P[Z] - b = 0 from sub_self _] at hj
  let T := fun p : ℝ × ℝ => (p.1, p.1 + p.2)
  have ht : Measurable T := by unfold T; fun_prop
  rw [← measureMutualInfo_map _ hf hg',
    AEMeasurable.map_map_of_aemeasurable (hf.prodMap hg').measurable.aemeasurable h.aemeasurable]
  congr 1
  rw [show Prod.map F G ∘ (fun ω => (X ω, Y ω)) =
      T ∘ (fun ω => (U ω, (G ∘ Z) ω)) by
        ext ω <;> simp only [Prod.map, Function.comp_apply, F, G, T, Z, U, Pi.sub_apply]
        ring,
    ← AEMeasurable.map_map_of_aemeasurable ht.aemeasurable
      (gu.aemeasurable.prodMk (hg'.measurable.comp_aemeasurable hz)), hj]
  refine Measure.ext_of_lintegral _ fun f hfm => ?_
  rw [lintegral_map hfm ht, lintegral_prod (fun z => f (T z)) (hfm.comp ht).aemeasurable,
    Measure.lintegral_compProd hfm]
  refine lintegral_congr fun x => ?_
  rw [gaussianNoise_apply, ← zero_add x, ← gaussianReal_map_const_add,
    lintegral_map (by fun_prop) (by fun_prop)]
  simp [T, Z, U]

/-- For jointly Gaussian variables of positive variance, information in nats is
half the log reciprocal of one minus the squared correlation. Perfect correlation
of either sign gives infinite information. -/
theorem measureMutualInfo_jointlyGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ}
    (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (vx : 0 < Var[X; P]) (vy : 0 < Var[Y; P]) :
    measureMutualInfo (P.map fun ω => (X ω, Y ω)) =
      if cov[X, Y; P] ^ 2 = Var[X; P] * Var[Y; P] then ⊤
      else ENNReal.ofReal (log (1 / (1 - cov[X, Y; P] ^ 2 / (Var[X; P] * Var[Y; P]))) / 2) := by
  have := h.isProbabilityMeasure
  have hx := h.fst.aemeasurable
  have hy := h.snd.aemeasurable
  by_cases hc : cov[X, Y; P] = 0
  · have hi := h.indepFun_of_covariance_eq_zero hc
    have he := hi.map_prod_eq_prod_map_map hx hy
    have hz : measureMutualInfo (P.map fun ω => (X ω, Y ω)) = 0 := by
      rw [measureMutualInfo_eq_zero_iff, Measure.fst_map_prodMk₀ hx hy,
        Measure.snd_map_prodMk₀ hx hy]
      exact he
    simp [hz, hc, vx.ne', vy.ne']
  let a := cov[X, Y; P] / Var[X; P]
  have ha : a ≠ 0 := div_ne_zero hc vx.ne'
  have he : cov[X, Y; P] = a * Var[X; P] := (div_mul_cancel₀ _ vx.ne').symm
  rw [regression_joint a ha h he]
  have hs : 0 < a ^ 2 * Var[X; P] := by positivity
  have hv : Var[Y - fun ω => a * X ω; P] = Var[Y; P] - a ^ 2 * Var[X; P] := by
    have hu : HasGaussianLaw (fun ω => a * X ω) P := h.fst.fun_smul a
    rw [variance_sub h.snd.memLp_two hu.memLp_two, variance_const_mul,
      covariance_const_mul_right, covariance_comm Y X, he]
    ring
  rw [hv]
  have hnneg := hv ▸ variance_nonneg (Y - fun ω => a * X ω) P
  have hi : cov[X, Y; P] ^ 2 = Var[X; P] * Var[Y; P] ↔ Var[Y; P] - a ^ 2 * Var[X; P] = 0 := by
    rw [he, ← mul_right_inj' vx.ne' (b := Var[Y; P] - a ^ 2 * Var[X; P]) (c := 0)]
    constructor <;> intro e <;> linarith
  simp only [hi]
  split
  next hzero =>
    rw [hzero, Real.toNNReal_zero]
    exact measureMutualInfo_gaussianNoise_zero _ (by positivity)
  next hn =>
    have hp := lt_of_le_of_ne hnneg (Ne.symm hn)
    rw [measureMutualInfo_gaussianNoise _ _ (Real.toNNReal_pos.mpr hp).ne',
      Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _ hnneg]
    congr 3
    rw [he, show (a * Var[X; P]) ^ 2 / (Var[X; P] * Var[Y; P]) =
      a ^ 2 * Var[X; P] / Var[Y; P] by field_simp, show 1 - a ^ 2 * Var[X; P] / Var[Y; P] =
        (Var[Y; P] - a ^ 2 * Var[X; P]) / Var[Y; P] by rw [sub_div, div_self vy.ne']]
    field_simp
    ring

end Cslib.Probability
