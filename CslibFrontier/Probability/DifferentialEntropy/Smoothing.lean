/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.DifferentialEntropy.Power
public import CslibFrontier.Probability.MutualInformation.GaussianMMSE
import CslibFrontier.Probability.DifferentialEntropy.Maximum
import CslibFrontier.Probability.Divergence.Continuous
import CslibFrontier.Probability.Divergence.LowerSemicontinuity
import CslibFrontier.Probability.Divergence.Product
import CslibFrontier.Probability.MutualInformation.GaussianShift
import CslibFrontier.Probability.ChangeOfMeasure
import CslibFrontier.Foundations.Probability.Gaussian.WishartSpectral
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Entropy power at zero noise

Averaging the variational formula over translations bounds the relative entropy
of the sum against a standard Gaussian. Weak lower semicontinuity gives the reverse
bound in the small-noise limit.
-/

open MeasureTheory ProbabilityTheory InformationTheory Module Real Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace Cslib.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P Q : Measure E} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]

private theorem entropy_shift (hP : MemLp id 2 P) (y : E) :
    extendedDiffEntropy P volume =
      some (((∫ x, ‖x + y‖ ^ 2 ∂P) / 2 + finrank ℝ E * (log (2 * π) / 2) : ℝ) -
        (klDiv P ((stdGaussian E).map (fun x => x - y)) : EReal)) := by
  have hi : Integrable (fun x => ‖(LinearEquiv.refl ℝ E).symm (x - -y)‖ ^ 2) P :=
    (hP.sub (memLp_const (-y))).norm.integrable_sq
  simpa [sub_eq_add_neg] using
    extendedDiffEntropy_eq_gaussian_loss_sub_klDiv (LinearEquiv.refl ℝ E) (-y) hi

private theorem shift_kl_eq (hP : MemLp id 2 P) (hk : klDiv P (stdGaussian E) ≠ ⊤) (y : E) :
    let k := klDiv P ((stdGaussian E).map (fun x => x - y))
    k ≠ ⊤ ∧ k.toReal = (klDiv P (stdGaussian E)).toReal +
      (∫ x, ‖x + y‖ ^ 2 ∂P) / 2 - (∫ x, ‖x‖ ^ 2 ∂P) / 2 := by
  intro k
  have h := Option.some.inj ((entropy_shift hP 0).symm.trans (entropy_shift hP y))
  simp only [add_zero, sub_zero, Measure.map_id', ← EReal.coe_ennreal_toReal hk,
    ← EReal.coe_sub] at h
  have ht : k ≠ ⊤ := by
    intro ht
    rw [show klDiv P ((stdGaussian E).map (fun x => x - y)) = ⊤ from ht,
      EReal.coe_ennreal_top, EReal.sub_top] at h
    exact EReal.coe_ne_bot _ h
  rw [← EReal.coe_ennreal_toReal ht, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h
  exact ⟨ht, by linarith⟩

private theorem add_kl_le (hP : MemLp id 2 P) (hQ : MemLp id 2 Q)
    (hk : klDiv P (stdGaussian E) ≠ ⊤) :
    0 ≤ (klDiv P (stdGaussian E)).toReal +
      (∫ p, ‖p.1 + p.2‖ ^ 2 ∂P.prod Q) / 2 - (∫ x, ‖x‖ ^ 2 ∂P) / 2 ∧
    klDiv ((P.prod Q).map (fun p => p.1 + p.2)) (stdGaussian E) ≤
      ENNReal.ofReal ((klDiv P (stdGaussian E)).toReal +
        (∫ p, ‖p.1 + p.2‖ ^ 2 ∂P.prod Q) / 2 - (∫ x, ‖x‖ ^ 2 ∂P) / 2) := by
  let F := fun p : E × E => p.1 + p.2
  let Z := stdGaussian E
  let c := (klDiv P Z).toReal
  let m := (∫ x, ‖x‖ ^ 2 ∂P) / 2
  have hm : Measurable F := by unfold F; fun_prop
  have : IsProbabilityMeasure ((P.prod Q).map F) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hx : MemLp Prod.fst 2 (P.prod Q) := hP.comp_measurePreserving measurePreserving_fst
  have hy : MemLp Prod.snd 2 (P.prod Q) := hQ.comp_measurePreserving measurePreserving_snd
  have hs : Integrable (fun p => ‖F p‖ ^ 2) (P.prod Q) := (hx.add hy).norm.integrable_sq
  constructor
  · have h (y : E) : 0 ≤ c + (∫ x, ‖x + y‖ ^ 2 ∂P) / 2 - m := by
      rw [← show _ = c + _ / 2 - m from (shift_kl_eq hP hk y).2]
      exact ENNReal.toReal_nonneg
    have hi := integral_nonneg (μ := Q) (f := fun y => c + (∫ x, ‖x + y‖ ^ 2 ∂P) / 2 - m) h
    erw [integral_sub ((integrable_const c).add (hs.integral_prod_right.div_const 2))
      (integrable_const m), integral_add (integrable_const c) (hs.integral_prod_right.div_const 2),
      integral_const, integral_const, probReal_univ, one_smul, one_smul, integral_div,
      ← integral_prod_symm _ hs] at hi
    exact hi
  rw [klDiv_eq_iSup_boundedContinuous]
  refine iSup_le fun f => ENNReal.ofReal_le_ofReal ?_
  let L := log (∫ x, exp (f x) ∂Z)
  have hf : Integrable (fun p => f (F p)) (P.prod Q) :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hm).aestronglyMeasurable
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  have hpoint (y : E) : (∫ x, f (x + y) ∂P) ≤ c + (∫ x, ‖x + y‖ ^ 2 ∂P) / 2 - m + L := by
    let g := fun x => f (x + y)
    let R := Z.map (fun x => x - y)
    have : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff
      (measurable_id.sub_const y).aemeasurable).mpr inferInstance
    have hg : Measurable g := f.continuous.measurable.comp (measurable_id.add_const y)
    have hg' : Integrable g P := (integrable_const ‖f‖).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    have he : Integrable (fun x => exp (g x)) R :=
      (integrable_const (exp ‖f‖)).mono' hg.exp.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_exp]
          exact exp_le_exp.mpr ((le_abs_self _).trans (f.norm_coe_le_norm _)))
    obtain ⟨ht, hv⟩ := shift_kl_eq hP hk y
    have hu := integral_le_toReal_klDiv_add_log_integral_exp ht hg' he
    erw [hv, integral_map (measurable_id.sub_const y).aemeasurable
      hg.exp.aestronglyMeasurable] at hu
    simpa only [g, id_eq, sub_add_cancel] using hu
  have hbound := integral_mono hf.integral_prod_right
    (((integrable_const c).add (hs.integral_prod_right.div_const 2)).sub
      (integrable_const m) |>.add (integrable_const L)) hpoint
  rw [integral_add' _ (integrable_const L), integral_sub' _ (integrable_const m),
    integral_add' (integrable_const c) (hs.integral_prod_right.div_const _), integral_div,
    ← integral_prod_symm _ hs, ← integral_prod_symm _ hf] at hbound
  · simp only [integral_const, probReal_univ, one_smul] at hbound
    erw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    exact sub_le_iff_le_add.mpr hbound
  all_goals first | exact (integrable_const _).add (hs.integral_prod_right.div_const _) |
    exact ((integrable_const _).add (hs.integral_prod_right.div_const _)).sub (integrable_const _)

/-- The second moment increases by the trace of the Gaussian noise covariance. -/
public theorem gaussianShift_second_moment (hP : MemLp id 2 P) (s : ℝ) :
    MemLp id 2 (gaussianShift s ∘ₘ P) ∧
      (∫ x, ‖x‖ ^ 2 ∂(gaussianShift s ∘ₘ P)) =
        (∫ x, ‖x‖ ^ 2 ∂P) + s ^ 2 * finrank ℝ E := by
  let R := P.prod (stdGaussian E)
  have hx : MemLp Prod.fst 2 R := hP.comp_measurePreserving measurePreserving_fst
  have hz : MemLp Prod.snd 2 R :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).comp_measurePreserving measurePreserving_snd
  have h : MemLp (fun p => p.1 + s • p.2) 2 R := hx.add (hz.const_smul s)
  rw [gaussianShift_comp_eq_map]
  refine ⟨(memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr h, ?_⟩
  rw [integral_map (by fun_prop) (by fun_prop), integral_prod _ h.norm.integrable_sq]
  have hpoint (x : E) : (∫ z, ‖x + s • z‖ ^ 2 ∂stdGaussian E) =
      ‖x‖ ^ 2 + s ^ 2 * finrank ℝ E := by
    have hi := IsGaussian.memLp_two_id (μ := stdGaussian E)
    have hi' := hi.integrable (by norm_num)
    simp_rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right]
    have hi₂ := ((hi'.const_inner (𝕜 := ℝ) x).const_mul s).const_mul 2
    erw [integral_add ((integrable_const (‖x‖ ^ 2)).add hi₂) (hi.norm.integrable_sq.const_mul _),
      integral_add (integrable_const _) hi₂, integral_const,
      integral_const_mul, integral_const_mul, integral_const_mul,
      Cslib.ForMathlib.ProbabilityTheory.integral_norm_sq_stdGaussian]
    have he := integral_inner (𝕜 := ℝ) hi' x
    simp only [id_eq, integral_id_stdGaussian, inner_zero_right] at he
    simp [he]
  simp_rw [hpoint]
  erw [integral_add hP.norm.integrable_sq (integrable_const _)]
  simp

private theorem shift_tendsto (P : Measure E) [IsProbabilityMeasure P] :
    Tendsto (fun s : ℝ => (⟨gaussianShift s ∘ₘ P, inferInstance⟩ : ProbabilityMeasure E))
      (𝓝 0) (@nhds (ProbabilityMeasure E) _ ⟨P, inferInstance⟩) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have h (s : ℝ) : (∫ x, f x ∂(gaussianShift s ∘ₘ P)) =
      ∫ p, f (p.1 + s • p.2) ∂P.prod (stdGaussian E) := by
    rw [gaussianShift_comp_eq_map, integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  change Tendsto (fun s : ℝ => ∫ x, f x ∂(gaussianShift s ∘ₘ P)) _ (𝓝 (∫ x, f x ∂P))
  simp_rw [h]
  have he : (∫ p, f p.1 ∂P.prod (stdGaussian E)) = ∫ x, f x ∂P := by
    simp [integral_fun_fst]
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (Eventually.of_forall fun s => (f.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    (integrable_const _) (Eventually.of_forall fun p => ?_)
  simpa using (show Continuous (fun s : ℝ => f (p.1 + s • p.2)) by fun_prop).tendsto 0

private theorem shift_kl_tendsto (hP : MemLp id 2 P) :
    Tendsto (fun s : ℝ => klDiv (gaussianShift s ∘ₘ P) (stdGaussian E)) (𝓝 0)
      (𝓝 (klDiv P (stdGaussian E))) := by
  let Q : ProbabilityMeasure E := ⟨stdGaussian E, inferInstance⟩
  refine tendsto_of_le_liminf_of_limsup_le
    (@klDiv_le_liminf_of_tendsto E ℝ _ _ _ Q _ _ _ _ _ ?_
      (shift_tendsto P) (tendsto_const_nhds (x := Q))) ?_
  · exact inferInstanceAs (P + stdGaussian E).WeaklyRegular
  by_cases hk : klDiv P (stdGaussian E) = ⊤
  · rw [hk]; exact le_top
  let k := (klDiv P (stdGaussian E)).toReal
  let m := ∫ x, ‖x‖ ^ 2 ∂P
  have ht : Tendsto (fun s : ℝ => ENNReal.ofReal
      (k + (m + s ^ 2 * finrank ℝ E) / 2 - m / 2)) (𝓝 0) (𝓝 (klDiv P (stdGaussian E))) := by
    simpa [k, ENNReal.ofReal_toReal hk] using
      (show Continuous (fun s : ℝ => ENNReal.ofReal
        (k + (m + s ^ 2 * finrank ℝ E) / 2 - m / 2)) by
          exact ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
  refine (limsup_le_limsup (Eventually.of_forall fun s => ?_)).trans_eq ht.limsup_eq
  let Z := stdGaussian E
  let g := fun z : E => s • z
  have hg : Measurable g := by unfold g; fun_prop
  have : IsProbabilityMeasure (Z.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hz : MemLp id 2 (Z.map g) :=
    (memLp_map_measure_iff (by fun_prop) hg.aemeasurable).mpr
      ((IsGaussian.memLp_two_id (μ := Z)).const_smul s)
  have he : (P.prod (Z.map g)).map (fun p => p.1 + p.2) = gaussianShift s ∘ₘ P := by
    have h := Measure.map_prod_map P Z measurable_id hg
    rw [Measure.map_id] at h
    rw [h, Measure.map_map (by fun_prop) (by fun_prop), gaussianShift_comp_eq_map]
    rfl
  have h := (add_kl_le hP hz hk).2
  have hm := (gaussianShift_second_moment hP s).2
  rw [← he, integral_map (by fun_prop) (by fun_prop)] at hm
  rw [he, hm] at h
  exact h

private theorem power_formula (hP : MemLp id 2 P) :
    entropyPower P = (EReal.exp (((2 / (finrank ℝ E : ℝ) : ℝ) : EReal) *
      (((∫ x, ‖x‖ ^ 2 ∂P) / 2 + finrank ℝ E * (log (2 * π) / 2) : ℝ) -
        (klDiv P (stdGaussian E) : EReal)))).toReal / (2 * π * exp 1) := by
  simp only [entropyPower, entropy_shift hP 0, add_zero, sub_zero, Measure.map_id',
    Option.getD_some]

variable [Nontrivial E]

/-- Gaussian smoothing preserves entropy power in the limit, including for laws of
entropy minus infinity. The parameter here is the signed noise amplitude. -/
public theorem tendsto_entropyPower_gaussianShift (hP : MemLp id 2 P) :
    Tendsto (fun s : ℝ => entropyPower (gaussianShift s ∘ₘ P)) (𝓝 0)
      (𝓝 (entropyPower P)) := by
  let n := (finrank ℝ E : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr finrank_pos
  let m := ∫ x, ‖x‖ ^ 2 ∂P
  let F := fun t : ℝ => (m + t ^ 2 * n) / 2 + n * (log (2 * π) / 2)
  have hf := EReal.tendsto_coe.mpr ((show Continuous F by unfold F; fun_prop).tendsto 0)
  have hk := EReal.tendsto_coe_ennreal.mpr (shift_kl_tendsto hP)
  have ha : 0 < ((2 / n : ℝ) : EReal) := EReal.coe_pos.mpr (by positivity)
  have hd := (EReal.continuousAt_add (p := ((F 0 : EReal), -(klDiv P (stdGaussian E) : EReal)))
    (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))).tendsto.comp
      (hf.prodMk_nhds hk.neg)
  have ht := EReal.Tendsto.mul tendsto_const_nhds hd (Or.inl ha.ne') (Or.inl ha.ne')
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  have he := (ENNReal.continuous_exp.tendsto _).comp ht
  have hne : EReal.exp (((2 / n : ℝ) : EReal) *
      ((F 0 : EReal) - (klDiv P (stdGaussian E) : EReal))) ≠ ⊤ := by
    rw [Ne, EReal.exp_eq_top_iff]
    by_cases h : klDiv P (stdGaussian E) = ⊤
    · rw [h, EReal.coe_ennreal_top, EReal.sub_top, EReal.mul_bot_of_pos ha]
      exact bot_ne_top
    rw [← EReal.coe_ennreal_toReal h, ← EReal.coe_sub, ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  simp_rw [power_formula hP, fun s => power_formula (gaussianShift_second_moment hP s).1,
    fun s => (gaussianShift_second_moment hP s).2]
  simpa only [Function.comp_def, F, n, m, zero_pow (by decide : 2 ≠ 0), zero_mul,
    add_zero, sub_eq_add_neg] using
    ((ENNReal.tendsto_toReal hne).comp he).div_const (2 * π * exp 1)

/-- The calculus equivalence in the Gaussian case of [PolyanskiyWu2025, Remark 3.8].
It suffices to differentiate at strictly positive variances. -/
public theorem gaussian_increment_iff_le_deriv {N : ℝ → ℝ}
    (hc : ContinuousOn N (Set.Ici 0)) (hd : ∀ x, 0 < x → DifferentiableAt ℝ N x) :
    (∀ x y, 0 ≤ x → x ≤ y → N x + (y - x) ≤ N y) ↔ ∀ x, 0 < x → 1 ≤ deriv N x := by
  constructor
  · intro h x hx
    have hm : MonotoneOn (fun t => N t - t) (Set.Ici 0) := by
      intro a ha b _ hab
      linarith [h a b ha hab]
    have he := hm.derivWithin_nonneg (x := x)
    have heq : HasDerivAt (fun t => N t - t) (deriv N x - 1) x :=
      (hd x hx).hasDerivAt.sub (hasDerivAt_id' x)
    rw [derivWithin_of_mem_nhds (s := Set.Ici 0) (le_mem_nhds hx), heq.deriv] at he
    exact sub_nonneg.mp he
  intro h x y hx hxy
  have hd' : DifferentiableOn ℝ N (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    exact fun z hz => (hd z hz).differentiableWithinAt
  have hi := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv hc hd'
    (C := 1) (by rw [interior_Ici]; exact h) x hx y (hx.trans hxy) hxy
  linarith

/-- Costa's concavity and the Gaussian increment inequality on the closed half-line,
including zero variance [PolyanskiyWu2025, Remark 3.8, p. 64]. The input has finite
second moment as in Theorem 3.16. -/
public theorem concaveOn_entropyPower_gaussianShift_Ici (hP : MemLp id 2 P) :
    let N := fun a : ℝ => entropyPower (gaussianShift (√a) ∘ₘ P)
    ConcaveOn ℝ (Set.Ici 0) N ∧ ∀ x y, 0 ≤ x → x ≤ y → N x + (y - x) ≤ N y := by
  intro N
  obtain ⟨hc, hd⟩ := concaveOn_entropyPower_gaussianShift hP
  have hdiff (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ N x :=
    differentiableAt_of_deriv_ne_zero (zero_lt_one.trans_le (hd x hx)).ne'
  have hcont (x : ℝ) (hx : 0 ≤ x) : ContinuousAt N x := by
    rcases hx.eq_or_lt with rfl | hx
    · have h0 : gaussianShift (0 : ℝ) ∘ₘ P = P := by
        rw [gaussianShift_comp_eq_map]
        simp [Measure.map_fst_prod]
      unfold ContinuousAt N
      simp only [sqrt_zero, h0]
      exact (tendsto_entropyPower_gaussianShift hP).comp
        (by simpa using continuous_sqrt.tendsto (0 : ℝ))
    exact (hdiff x hx).continuousAt
  constructor
  · refine ⟨convex_Ici _, ?_⟩
    intro x hx y hy a b ha hb hab
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    simp only [smul_eq_mul]
    have ht (z : ℝ) (hz : 0 ≤ z) : Tendsto (fun t => N (z + t)) (𝓝[>] 0) (𝓝 (N z)) :=
      (hcont z hz).tendsto.comp (by
        simpa using ((show Continuous (fun t : ℝ => z + t) by fun_prop).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    refine le_of_tendsto_of_tendsto
      (((ht x hx).const_mul a).add ((ht y hy).const_mul b))
      (ht (a * x + b * y) (by positivity)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have h := hc.2 (show x + t ∈ Set.Ioi 0 from add_pos_of_nonneg_of_pos hx ht')
      (show y + t ∈ Set.Ioi 0 from add_pos_of_nonneg_of_pos hy ht') ha hb hab
    simp only [smul_eq_mul, show a * (x + t) + b * (y + t) = a * x + b * y + t by
      linear_combination t * hab] at h
    exact h
  exact (gaussian_increment_iff_le_deriv
    (fun z hz => (hcont z hz).continuousWithinAt) hdiff).mpr hd

/-- Convolution preserves finite second moments. -/
public theorem memLp_id_conv {G : Type*} [NormedAddCommGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {P Q : Measure G} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hp : MemLp id 2 P) (hq : MemLp id 2 Q) :
    MemLp id 2 (P ∗ Q) := by
  have hx : MemLp Prod.fst 2 (P.prod Q) := hp.comp_measurePreserving measurePreserving_fst
  have hy : MemLp Prod.snd 2 (P.prod Q) := hq.comp_measurePreserving measurePreserving_snd
  exact (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr (hx.add hy)

/-- Adding independent noise cannot decrease entropy power under finite second moments. -/
public theorem entropyPower_le_conv (hp : MemLp id 2 P) (hq : MemLp id 2 Q) :
    entropyPower P ≤ entropyPower (P ∗ Q) := by
  have hr := memLp_id_conv hp hq
  rw [power_formula hp, power_formula hr]
  have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have ha : 0 < ((2 / (finrank ℝ E : ℝ) : ℝ) : EReal) := EReal.coe_pos.mpr (by positivity)
  by_cases hk : klDiv P (stdGaussian E) = ⊤
  · rw [hk, EReal.coe_ennreal_top, EReal.sub_top, EReal.mul_bot_of_pos ha, EReal.exp_bot]
    simp only [ENNReal.toReal_zero, zero_div]
    positivity
  obtain ⟨h0, h⟩ := add_kl_le hp hq hk
  have ht : klDiv (P ∗ Q) (stdGaussian E) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal h0] at hi
  rw [← EReal.coe_ennreal_toReal hk, ← EReal.coe_ennreal_toReal ht,
    ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
    EReal.exp_coe, EReal.exp_coe, ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (exp_pos _).le]
  refine div_le_div_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity)
  unfold Measure.conv
  rw [integral_map (by fun_prop) (by fun_prop)]
  linarith

/-- Entropy power scales quadratically under nonzero dilations, also for singular laws. -/
public theorem entropyPower_map_smul (hp : MemLp id 2 P) {a : ℝ} (ha : a ≠ 0) :
    entropyPower (P.map fun x => a • x) = a ^ 2 * entropyPower P := by
  let R := P.map fun x => a • x
  let A : E ≃ₗ[ℝ] E := LinearEquiv.smulOfUnit (Units.mk0 a ha)
  have hm : MeasurableEmbedding A :=
    (MeasurableEquiv.smul (α := E) (Units.mk0 a ha)).measurableEmbedding
  have : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hdet : A.toLinearMap = a • (LinearMap.id : E →ₗ[ℝ] E) := by ext; rfl
  have hi : Integrable (fun x => ‖A.symm (x - 0)‖ ^ 2) R := by
    apply hm.integrable_map_iff.mpr
    simpa [Function.comp_def] using hp.norm.integrable_sq
  have h := extendedDiffEntropy_eq_gaussian_loss_sub_klDiv A 0 hi
  change extendedDiffEntropy (P.map A) volume = _ at h
  rw [show R = P.map A from rfl, hm.integral_map, hdet, LinearMap.det_smul, LinearMap.det_id,
    mul_one, log_abs, log_pow] at h
  simp only [add_zero, sub_zero, LinearEquiv.symm_apply_apply,
    klDiv_map_measurableEmbedding hm] at h
  rw [power_formula hp, entropyPower]
  erw [h, Option.getD_some]
  by_cases hk : klDiv P (stdGaussian E) = ⊤
  · have ht : 0 < ((2 / (finrank ℝ E : ℝ) : ℝ) : EReal) := EReal.coe_pos.mpr (by positivity)
    simp [hk, EReal.mul_bot_of_pos ht]
  rw [← EReal.coe_ennreal_toReal hk, ← EReal.coe_sub, ← EReal.coe_sub,
    ← EReal.coe_mul, ← EReal.coe_mul, EReal.exp_coe, EReal.exp_coe,
    ENNReal.toReal_ofReal (exp_pos _).le, ENNReal.toReal_ofReal (exp_pos _).le,
    ← mul_div_assoc (a ^ 2), ← exp_log (sq_pos_of_ne_zero ha), ← exp_add, log_pow]
  congr 2
  field_simp
  ring

variable {a t : ℝ}

private theorem power_upper (hp : MemLp id 2 P) (ha : 0 < a)
    (hm : (∫ x, ‖x‖ ^ 2 ∂P) ≤ a) : entropyPower P ≤ a / finrank ℝ E := by
  let d := (finrank ℝ E : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr finrank_pos
  let c := 2 * π * exp 1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨h, he, hu⟩ := (gaussian_max_entropy_second_moment E finrank_pos ha).2.2.2
    P hp.norm.integrable_sq hm
  have h' := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ ((2 / d : ℝ) : EReal) from EReal.coe_nonneg.mpr (by positivity))
  have heq : 2 / d * (d / 2 * log (c * a / d)) = log (c * a / d) := by field_simp
  rw [← EReal.coe_mul, heq] at h'
  have hx := EReal.exp_le_exp_iff.mpr h'
  rw [EReal.exp_coe, exp_log (by positivity)] at hx
  rw [entropyPower, he, Option.getD_some]
  have hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  rw [ENNReal.toReal_ofReal (by positivity)] at hi
  refine (div_le_div_of_nonneg_right hi hc.le).trans_eq ?_
  change c * a / d / c = a / d
  field_simp

/-- Gaussian channel information in nats is bounded by half the signal energy
relative to unit noise variance. -/
public theorem gaussianChannelInfo_le (hp : MemLp id 2 P) (ht : 0 < t) :
    gaussianChannelInfo P t ≤ t * (∫ x, ‖x‖ ^ 2 ∂P) / 2 := by
  let m := ∫ x, ‖x‖ ^ 2 ∂P
  let d := (finrank ℝ E : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr finrank_pos
  have hm : 0 ≤ m := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hi, he⟩ := gaussianShift_second_moment hp (√(t⁻¹))
  rw [sq_sqrt (by positivity)] at he
  have hu := power_upper hi (show 0 < m + t⁻¹ * d by positivity) he.le
  rw [entropyPower_gaussianShift hp (by positivity), inv_inv] at hu
  change t⁻¹ * exp (2 / d * gaussianChannelInfo P t) ≤ _ at hu
  have hh := (mul_le_mul_of_nonneg_left
    (add_one_le_exp (2 / d * gaussianChannelInfo P t)) (inv_nonneg.mpr ht.le)).trans hu
  change t⁻¹ * _ ≤ (m + t⁻¹ * d) / d at hh
  field_simp at hh
  change _ ≤ t * m / 2
  linarith

end Cslib.Probability
