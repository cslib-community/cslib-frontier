/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.Probability.Moments.SubGaussian
import CslibFrontier.Probability.ChangeOfMeasure

/-!
# Conditional exponential bounds and selection bias

Center a score at the mean under an independent draw of the second coordinate.
A common subgaussian bound on these centered scores controls both the change of
expectation under dependence and the bias from selecting an index using the data.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, (4.27) on p. 82,
  Definition 4.15 on p. 85 and Exercises I.55–I.56 on p. 188.
-/

public section

namespace Cslib.Probability
open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} [IsProbabilityMeasure P] {f : X × Y → ℝ}

private lemma integrable_exp_prod {F : X × Y → ℝ} {b : ℝ}
    (ha : AEStronglyMeasurable (fun z => exp (F z)) (P.fst.prod P.snd))
    (he : ∀ᵐ x ∂P.fst, Integrable (fun y => exp (F (x, y))) P.snd ∧
      (∫ y, exp (F (x, y)) ∂P.snd) ≤ b) :
    Integrable (fun z => exp (F z)) (P.fst.prod P.snd) := by
  refine (integrable_prod_iff ha).mpr ⟨he.mono fun _ h => h.1, ?_⟩
  simp only [Real.norm_eq_abs, abs_exp]
  exact (integrable_const b).mono' ha.integral_prod_right'
    (he.mono fun x h => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => (exp_pos _).le)]
      exact h.2)

/-- Conditional exponential bound for mutual information. Taking the log moment
itself for `g` gives [PolyanskiyWu2025, (4.27)] when the expectations exist. -/
theorem integral_sub_le_measureMutualInfo {g : X → ℝ}
    (hi : Integrable f P) (hg : Integrable g P.fst)
    (hm : ∀ᵐ x ∂P.fst, Integrable (fun y => exp (f (x, y))) P.snd ∧
      (∫ y, exp (f (x, y)) ∂P.snd) ≤ exp (g x)) :
    ENNReal.ofReal ((∫ z, f z ∂P) - ∫ x, g x ∂P.fst) ≤ measureMutualInfo P := by
  by_cases ht : measureMutualInfo P = ⊤
  · exact ht ▸ le_top
  let F := fun z : X × Y => f z - g z.1
  have hF : Integrable F P := hi.sub (hg.comp_measurable measurable_fst)
  have he : ∀ᵐ x ∂P.fst, Integrable (fun y => exp (F (x, y))) P.snd ∧
      (∫ y, exp (F (x, y)) ∂P.snd) ≤ 1 := by
    filter_upwards [hm] with x hx
    simp only [F, exp_sub, integral_div]
    exact ⟨hx.1.div_const _, (div_le_one (exp_pos _)).mpr hx.2⟩
  have heF : (∫ z, F z ∂P) = (∫ z, f z ∂P) - ∫ x, g x ∂P.fst := by
    rw [show (∫ z, F z ∂P) = _ from integral_sub hi (hg.comp_measurable measurable_fst),
      ← integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable, Measure.fst]
  rw [ENNReal.ofReal_le_iff_le_toReal ht, ← heF]
  -- Outside the support of the joint density the original score need not
  -- be measurable under the product law. Give its exponential mass at most ε.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let R := P.fst.prod P.snd
  let T := {z | P.rnDeriv R z ≠ 0}
  have hT : MeasurableSet T := measurableSet_support (Measure.measurable_rnDeriv P R)
  let G := T.piecewise (hF.aemeasurable.mk F) (fun _ => log ε)
  have hG : Measurable G := hF.aemeasurable.measurable_mk.piecewise hT measurable_const
  have heq : F =ᵐ[P] G := by
    filter_upwards [Measure.rnDeriv_pos (klDiv_ne_top_iff.mp ht).1,
      hF.aemeasurable.ae_eq_mk] with z hz heq
    exact heq.trans (Set.piecewise_eq_of_mem T _ _ hz.ne').symm
  have hb : ∀ᵐ x ∂P.fst, Integrable (fun y => exp (G (x, y))) P.snd ∧
      (∫ y, exp (G (x, y)) ∂P.snd) ≤ 1 + ε := by
    filter_upwards [he, Measure.ae_ae_of_ae_prod
      (Measure.ae_rnDeriv_ne_zero_imp_of_ae R heq)] with x hx hxy
    have hle : ∀ᵐ y ∂P.snd, exp (G (x, y)) ≤ exp (F (x, y)) + ε := by
      filter_upwards [hxy] with y hy
      by_cases h : (x, y) ∈ T
      · rw [← hy h]
        exact le_add_of_nonneg_right hε.le
      rw [show G (x, y) = log ε from Set.piecewise_eq_of_notMem T _ _ h, exp_log hε]
      exact le_add_of_nonneg_left (exp_pos _).le
    have hu := hx.1.add (integrable_const ε)
    have hv : Integrable (fun y => exp (G (x, y))) P.snd :=
      hu.mono_nonneg (hG.exp.comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun _ => (exp_pos _).le) hle
    refine ⟨hv, (integral_mono_ae hv hu hle).trans ?_⟩
    rw [integral_add' hx.1 (integrable_const _), integral_const, probReal_univ, one_smul]
    exact add_le_add_left hx.2 _
  have hiG := integrable_exp_prod (P := P) (F := G) hG.exp.aestronglyMeasurable hb
  have hc : (∫ z, exp (G z) ∂R) ≤ 1 + ε := by
    rw [integral_prod _ hiG]
    simpa using integral_mono_ae hiG.integral_prod_left (integrable_const (1 + ε))
      (hb.mono fun _ h => h.2)
  rw [integral_congr_ae heq]
  refine (integral_le_toReal_klDiv_add_log_integral_exp ht (hF.congr heq) hiG).trans
    (add_le_add_right ((log_le_sub_one_of_pos (integral_exp_pos hiG)).trans ?_) _)
  linarith

private lemma centered_information_bound {c : ℝ≥0}
    (ht : measureMutualInfo P ≠ ⊤) (hf : Measurable f)
    (hs : ∀ᵐ x ∂P.fst, HasSubgaussianMGF (fun y => f (x, y)) c P.snd) :
    Integrable f P ∧ |∫ z, f z ∂P| ≤ √(2 * c * (measureMutualInfo P).toReal) := by
  have he (t : ℝ) : Integrable (fun z => exp (t * f z)) (P.fst.prod P.snd) :=
    integrable_exp_prod (P := P) (b := exp (c * t ^ 2 / 2)) (by fun_prop)
      (hs.mono fun _ h => ⟨h.integrable_exp_mul t, h.mgf_le t⟩)
  have ha : Integrable (fun z => exp |f z|) (P.fst.prod P.snd) := by
    simpa using integrable_exp_mul_abs (he 1) (he (-1))
  have hi : Integrable f P := by
    apply (integrable_norm_iff hf.aestronglyMeasurable).mp
    apply integrable_of_lintegral_exp_ne_top ht hf.norm (fun _ => norm_nonneg _)
    simp only [Real.norm_eq_abs]
    exact ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt ha.hasFiniteIntegral).ne
  refine ⟨hi, Real.abs_le_sqrt ?_⟩
  have hd (t : ℝ) :
      0 ≤ (c / 2 : ℝ) * (t * t) + (-(∫ z, f z ∂P)) * t + (measureMutualInfo P).toReal := by
    have h := integral_sub_le_measureMutualInfo (f := fun z => t * f z)
      (hi.const_mul t) (integrable_const ((c : ℝ) * t ^ 2 / 2))
      (hs.mono fun x hx => ⟨hx.integrable_exp_mul t, hx.mgf_le t⟩)
    rw [ENNReal.ofReal_le_iff_le_toReal ht, integral_const, probReal_univ, one_smul,
      integral_const_mul] at h
    linarith
  have h := discrim_le_zero hd
  unfold discrim at h
  linarith

/-- Replacing a dependent pair by independent copies changes the mean of a score
by at most the square root of twice the common variance proxy times the information
in nats. This two-sided version of [PolyanskiyWu2025, Exercise I.55] requires only the
independent mean and finite information. It also proves joint integrability. -/
theorem abs_integral_sub_prod_le_sqrt_measureMutualInfo {c : ℝ≥0}
    (ht : measureMutualInfo P ≠ ⊤)
    (hp : Integrable f (P.fst.prod P.snd))
    (hs : ∀ᵐ x ∂P.fst, HasSubgaussianMGF
      (fun y => f (x, y) - ∫ z, f (x, z) ∂P.snd) c P.snd) :
    Integrable f P ∧ |(∫ z, f z ∂P) - ∫ z, f z ∂P.fst.prod P.snd| ≤
      √(2 * c * (measureMutualInfo P).toReal) := by
  let m := fun x => ∫ y, f (x, y) ∂P.snd
  have hm := hp.integral_prod_left
  have hmi : Integrable (fun z => m z.1) P :=
    hp.integral_prod_left.comp_measurable measurable_fst
  have hc : Integrable (fun z => f z - m z.1) (P.fst.prod P.snd) := by
    exact hp.sub ((show Integrable m ((P.fst.prod P.snd).map Prod.fst) by
      rw [← Measure.fst, Measure.fst_prod]
      exact hm).comp_measurable measurable_fst)
  have he := hc.aemeasurable.ae_eq_mk
  obtain ⟨hi', hb⟩ := centered_information_bound ht hc.aemeasurable.measurable_mk
    ((Measure.ae_ae_eq_curry_of_prod he).mp (hs.mono fun _ hx he' => hx.congr he'))
  have he' := (klDiv_ne_top_iff.mp ht).1.ae_le he
  have hi := hi'.congr (Filter.EventuallyEq.symm he')
  rw [← integral_congr_ae he'] at hb
  have hj : Integrable f P := by simpa [Pi.add_def] using hi.add hmi
  rw [integral_sub hj hmi,
    ← integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable] at hb
  rw [integral_prod _ hp]
  exact ⟨hj, hb⟩

/-- Selection bias for a countable family, with each selected value centered at its
own marginal mean. Exercise I.56 omits this centering, which is essential under
Definition 4.15. The printed bound follows when every marginal mean is zero. -/
theorem abs_integral_selected_sub_mean_le {J : Type*} [Countable J]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    {Q : Measure (J × (J → ℝ))} [IsProbabilityMeasure Q] {c : ℝ≥0}
    (ht : measureMutualInfo Q ≠ ⊤)
    (hs : ∀ j, HasSubgaussianMGF (fun a => a j - ∫ b, b j ∂Q.snd) c Q.snd) :
    Integrable (fun z => z.2 z.1 - ∫ b, b z.1 ∂Q.snd) Q ∧
    |∫ z, z.2 z.1 - ∫ b, b z.1 ∂Q.snd ∂Q| ≤
      √(2 * c * (measureMutualInfo Q).toReal) := by
  refine centered_information_bound ht ?_ (ae_of_all _ hs)
  apply measurable_from_prod_countable_right
  exact fun j => (measurable_pi_apply j).sub (measurable_const (a := ∫ b, b j ∂Q.snd))

-- Constant one satisfies Definition 4.15 with proxy zero but violates the uncentered bound.
private example :
    ∃ Q : Measure (Unit × (Unit → ℝ)), IsProbabilityMeasure Q ∧
      measureMutualInfo Q = 0 ∧
      (∀ j, Integrable (fun a => a j) Q.snd ∧
        HasSubgaussianMGF (fun a => a j - ∫ b, b j ∂Q.snd) 0 Q.snd) ∧
      √(2 * 0 * (measureMutualInfo Q).toReal) < |∫ z, z.2 z.1 ∂Q| := by
  let Q : Measure (Unit × (Unit → ℝ)) := Measure.dirac ((), fun _ => 1)
  refine ⟨Q, inferInstance, (measureMutualInfo_eq_zero_iff Q).mpr ?_, fun j => ?_, ?_⟩
  · simp [Q, Measure.fst, Measure.snd, Measure.dirac_prod_dirac]
  · simp only [Q, Measure.snd, Measure.map_dirac, integral_dirac]
    exact ⟨integrable_dirac eNorm_lt_top,
      HasSubgaussianMGF.fun_zero.congr (by simp [Filter.EventuallyEq])⟩
  · simp [Q]

end Cslib.Probability
