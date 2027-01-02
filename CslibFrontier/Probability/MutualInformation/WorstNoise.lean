/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Coding.GaussianNoise
public import CslibFrontier.Probability.MutualInformation.Measure
import CslibFrontier.Probability.MutualInformation.GaussianChannel
import CslibFrontier.Probability.DonskerVaradhan
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Tactic.RealLog

/-!
# Worst uncorrelated noise for a Gaussian input

A Gaussian likelihood ratio tilts the product of the marginals to a model
with a linear Gaussian posterior. At equality the posterior is exact, so the
known input and Gaussian deconvolution determine the entire joint law.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 5.11(3), pp. 100–102.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Real
open Cslib.ForMathlib.ProbabilityTheory
open scoped NNReal ENNReal

variable {s v : ℝ≥0} (hs : s ≠ 0) (hv : v ≠ 0)

private noncomputable def score (s v : ℝ≥0) (p : ℝ × ℝ) :=
  log (1 + (s : ℝ) / v) / 2 + p.2 ^ 2 / (2 * (s + (v : ℝ))) -
    (p.2 - p.1) ^ 2 / (2 * (v : ℝ))

private lemma score_measurable (s v : ℝ≥0) : Measurable (score s v) := by
  unfold score
  fun_prop

include hs hv

private lemma score_posterior (y : ℝ) :
    (gaussianReal 0 s).withDensity (fun x => ENNReal.ofReal (exp (score s v (x, y)))) =
      gaussianReal ((s : ℝ) / (s + (v : ℝ)) * y) (s * v / (s + v)) := by
  rw [gaussianReal_of_var_ne_zero _ hs,
    gaussianReal_of_var_ne_zero _ (by positivity : s * v / (s + v) ≠ 0),
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold score; fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, score, NNReal.coe_add, NNReal.coe_div,
    NNReal.coe_mul]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hs' : (0 : ℝ) < s := by positivity
  have hv' : (0 : ℝ) < v := by positivity
  have hp := Real.pi_pos
  rw [show (1 : ℝ) + s / v = (s + (v : ℝ)) / v by field_simp; ring]
  real_log

private lemma score_forward (x : ℝ) :
    (gaussianReal 0 (s + v)).withDensity (fun y => ENNReal.ofReal (exp (score s v (x, y)))) =
      gaussianReal x v := by
  rw [gaussianReal_of_var_ne_zero _ (by positivity : s + v ≠ 0),
    gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold score; fun_prop)]
  congr 1
  funext y
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, score, NNReal.coe_add]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hs' : (0 : ℝ) < s := by positivity
  have hv' : (0 : ℝ) < v := by positivity
  have hp := Real.pi_pos
  rw [show (1 : ℝ) + s / v = (s + (v : ℝ)) / v by field_simp; ring]
  real_log

private noncomputable def weighted (s v : ℝ≥0) (ν : Measure ℝ) :=
  ((gaussianReal 0 s).prod ν).withDensity (fun p => ENNReal.ofReal (exp (score s v p)))

private lemma weighted_forward :
    weighted s v (gaussianReal 0 (s + v)) = gaussianReal 0 s ⊗ₘ gaussianNoise v := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [weighted, lintegral_withDensity_eq_lintegral_mul _
    (score_measurable s v).exp.ennreal_ofReal hf, lintegral_prod _
      (((score_measurable s v).exp.ennreal_ofReal.mul hf).aemeasurable),
    Measure.lintegral_compProd hf]
  refine lintegral_congr fun x => ?_
  rw [gaussianNoise_apply, ← score_forward hs hv]
  exact (lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun y => ENNReal.ofReal (exp (score s v (x, y)))) from
      ((score_measurable s v).comp measurable_prodMk_left).exp.ennreal_ofReal)
    (show Measurable fun y => f (x, y) from hf.comp measurable_prodMk_left)).symm

private lemma weighted_fst (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (weighted s v ν).fst =
      gaussianNoise (s * v / (s + v)) ∘ₘ ν.map (fun y => (s : ℝ) / (s + (v : ℝ)) * y) := by
  let K := gaussianNoise (s * v / (s + v))
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf₁ : Measurable (fun p : ℝ × ℝ => f p.1) := hf.comp measurable_fst
  rw [Measure.fst, lintegral_map hf measurable_fst, weighted,
    lintegral_withDensity_eq_lintegral_mul _ (score_measurable s v).exp.ennreal_ofReal
      hf₁, lintegral_prod_symm _
        (((score_measurable s v).exp.ennreal_ofReal.mul hf₁).aemeasurable),
    Measure.lintegral_bind K.aemeasurable hf.aemeasurable,
    lintegral_map (hf.lintegral_kernel (κ := K)) (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [gaussianNoise_apply, ← score_posterior hs hv]
  exact (lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun x => ENNReal.ofReal (exp (score s v (x, y)))) from
      ((score_measurable s v).comp measurable_prodMk_right).exp.ennreal_ofReal) hf).symm

private lemma weighted_unique (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : (weighted s v ν).fst = gaussianReal 0 s) :
    weighted s v ν = gaussianReal 0 s ⊗ₘ gaussianNoise v := by
  have he : (weighted s v ν).fst = (weighted s v (gaussianReal 0 (s + v))).fst := by
    rw [h, weighted_forward hs hv, Measure.fst_compProd]
  rw [weighted_fst hs hv, weighted_fst hs hv] at he
  have hb : (s : ℝ) / (s + (v : ℝ)) ≠ 0 := by positivity
  have hmul : Measurable (fun y : ℝ => (s : ℝ) / (s + (v : ℝ)) * y) := by fun_prop
  have hm := hmul.measurableEmbedding (mul_right_injective₀ hb)
  rw [hm.map_injective (gaussianNoise_comp_injective _ he), weighted_forward hs hv]

private lemma score_normalization (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Integrable (fun p => exp (score s v p)) ((gaussianReal 0 s).prod ν) ∧
    (∫ p, exp (score s v p) ∂(gaussianReal 0 s).prod ν) = 1 := by
  have h : (∫⁻ p, ENNReal.ofReal (exp (score s v p)) ∂(gaussianReal 0 s).prod ν) = 1 := by
    have ha : (weighted s v ν).fst Set.univ = 1 := by
      rw [weighted_fst hs hv, measure_univ]
    rwa [Measure.fst_univ, weighted, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ] at ha
  have hn := ae_of_all ((gaussianReal 0 s).prod ν) fun p => (exp_pos (score s v p)).le
  have hi : Integrable (fun p => exp (score s v p)) ((gaussianReal 0 s).prod ν) :=
    ⟨(score_measurable s v).exp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (h.trans_lt ENNReal.one_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at h
  refine ⟨hi, ?_⟩
  simpa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)] using congrArg ENNReal.toReal h

private lemma score_mean {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    (hx : P.fst = gaussianReal 0 s)
    (hn : MemLp (fun p => p.2 - p.1) 2 P)
    (ho : (∫ p, p.1 * (p.2 - p.1) ∂P) = 0)
    (he : (∫ p, (p.2 - p.1) ^ 2 ∂P) ≤ v) :
    Integrable (score s v) P ∧ log (1 + (s : ℝ) / v) / 2 ≤ ∫ p, score s v p ∂P := by
  have hi : MemLp Prod.fst 2 P := by
    have ht : MemLp id 2 P.fst := hx.symm ▸ memLp_id_gaussianReal' 2 (by norm_num)
    exact ht.comp_of_map measurable_fst.aemeasurable
  have h₂ : (∫ p, p.1 ^ 2 ∂P) = (s : ℝ) := by
    have h := integral_sub_mean_sq_gaussianReal 0 s
    rw [← hx, Measure.fst, integral_map measurable_fst.aemeasurable (by fun_prop)] at h
    simpa using h
  have hm := hi.integrable_mul hn
  have hy : MemLp Prod.snd 2 P := by
    convert hi.add hn using 1
    ext p
    simp
  have hy₂ : (∫ p, p.2 ^ 2 ∂P) = (s : ℝ) + ∫ p, (p.2 - p.1) ^ 2 ∂P := by
    erw [show (fun p : ℝ × ℝ => p.2 ^ 2) =
      fun p => p.1 ^ 2 + (p.2 - p.1) ^ 2 + 2 * (p.1 * (p.2 - p.1)) by funext p; ring,
      integral_add (hi.integrable_sq.add hn.integrable_sq) (hm.const_mul _),
      integral_add hi.integrable_sq hn.integrable_sq, integral_const_mul, ho, h₂]
    ring
  have ha := (integrable_const (μ := P) (log (1 + (s : ℝ) / v) / 2)).add
    (hy.integrable_sq.div_const (2 * (s + (v : ℝ))))
  have hb := hn.integrable_sq.div_const (2 * (v : ℝ))
  refine ⟨ha.sub hb, ?_⟩
  unfold score
  erw [integral_sub ha hb, integral_add (integrable_const _) (hy.integrable_sq.div_const _),
    integral_const, probReal_univ, one_smul, integral_div, integral_div, hy₂]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left he s.coe_nonneg]

/-- Gaussian noise is worst for Gaussian input, Theorem 5.11(3).
Here `P` is the law of `(X,Y)`, so the additive noise is `Y - X`.
Only a vanishing cross moment and a second moment budget are imposed on it.
The equality law says exactly that the noise is an independent centered
Gaussian of variance `v`. Both variances are positive: a constant input
would give zero information for every noise law. -/
theorem gaussianNoise_le_of_uncorrelated {P : Measure (ℝ × ℝ)}
    (hx : P.fst = gaussianReal 0 s)
    (hn : MemLp (fun p => p.2 - p.1) 2 P)
    (ho : (∫ p, p.1 * (p.2 - p.1) ∂P) = 0)
    (he : (∫ p, (p.2 - p.1) ^ 2 ∂P) ≤ v) :
    ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2) ≤ measureMutualInfo P ∧
    (measureMutualInfo P = ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2) ↔
      P = gaussianReal 0 s ⊗ₘ gaussianNoise v) := by
  have : IsProbabilityMeasure P := ⟨by rw [← Measure.fst_univ, hx, measure_univ]⟩
  have hback (h : P = gaussianReal 0 s ⊗ₘ gaussianNoise v) :
      measureMutualInfo P = ENNReal.ofReal (log (1 + (s : ℝ) / v) / 2) := by
    rw [h, measureMutualInfo_gaussianNoise _ _ hv]
  by_cases ht : measureMutualInfo P = ⊤
  · exact ⟨le_top.trans_eq ht.symm, fun h => (ENNReal.ofReal_ne_top (h.symm.trans ht)).elim, hback⟩
  have hkl : klDiv P ((gaussianReal 0 s).prod P.snd) ≠ ⊤ := by
    rw [← hx]
    exact ht
  obtain ⟨hi, hl⟩ := score_mean hs hv hx hn ho he
  obtain ⟨hi', hz⟩ := score_normalization hs hv P.snd
  have hd := integral_le_toReal_klDiv_add_log_integral_exp hkl hi hi'
  rw [hz, log_one, add_zero] at hd
  rw [measureMutualInfo, hx] at hback ⊢
  refine ⟨(ENNReal.ofReal_le_iff_le_toReal hkl).mpr (hl.trans hd), ?_, hback⟩
  intro heq
  have hle := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (by
    exact div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) zero_le_two)] at hle
  have he' := freeEnergy_eq_tilted_iff hkl zero_lt_one hi.neg (by simpa using hi')
  simp only [Pi.neg_apply, neg_mul, one_mul, neg_neg, div_one, integral_neg, hz, log_one] at he'
  have hw := he'.mp (by linarith)
  rw [Measure.tilted, hz] at hw
  simp only [div_one] at hw
  change P = weighted s v P.snd at hw
  exact hw.trans (weighted_unique hs hv P.snd ((congrArg Measure.fst hw.symm).trans hx))

omit hv in
/-- A zero noise budget forces the observation to be the input almost surely.
For a nonconstant Gaussian input, the common information value is infinite. -/
theorem gaussianNoise_of_zero_budget {P : Measure (ℝ × ℝ)} {m : ℝ}
    (hx : P.fst = gaussianReal m s) (hn : MemLp (fun p => p.2 - p.1) 2 P)
    (he : (∫ p, (p.2 - p.1) ^ 2 ∂P) ≤ 0) :
    P = gaussianReal m s ⊗ₘ gaussianNoise 0 ∧ measureMutualInfo P = ⊤ := by
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hn.integrable_sq).mp
    (le_antisymm he (integral_nonneg fun _ => sq_nonneg _))
  have hp : P = gaussianReal m s ⊗ₘ gaussianNoise 0 := by
    rw [gaussianNoise_zero, Measure.compProd_id, ← hx, Measure.fst,
      Measure.map_map (show Measurable (Function.diag : ℝ → ℝ × ℝ) from
        measurable_id.prodMk measurable_id) measurable_fst]
    refine Measure.map_id.symm.trans (Measure.map_congr (hz.mono fun p h => ?_))
    exact Prod.ext rfl (sub_eq_zero.mp (sq_eq_zero_iff.mp h))
  exact ⟨hp, hp ▸ measureMutualInfo_gaussianNoise_zero m hs⟩

-- At zero signal variance even deterministic zero noise attains the same
-- information as positive-variance Gaussian noise, contrary to unrestricted uniqueness.
omit hs hv in
private example {w : ℝ≥0} (hw : w ≠ 0) :
    let P := Measure.dirac ((0, 0) : ℝ × ℝ)
    P.fst = gaussianReal 0 0 ∧ MemLp (fun p => p.2 - p.1) 2 P ∧
      (∫ p, p.1 * (p.2 - p.1) ∂P) = 0 ∧ (∫ p, (p.2 - p.1) ^ 2 ∂P) ≤ w ∧
      measureMutualInfo P = measureMutualInfo (gaussianReal 0 0 ⊗ₘ gaussianNoise w) ∧
      P ≠ gaussianReal 0 0 ⊗ₘ gaussianNoise w := by
  intro P
  have hf : P.fst = gaussianReal 0 0 := by simp [P, Measure.fst, gaussianReal_zero_var]
  have ht : P.snd = gaussianReal 0 0 := by simp [P, Measure.snd, gaussianReal_zero_var]
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_⟩
  · exact memLp_dirac (by simp)
  · simp [P]
  · simp [P]
  · rw [measureMutualInfo_gaussianNoise _ _ hw]
    rw [gaussianReal_zero_var] at hf
    simp [measureMutualInfo_eq_zero_of_fst_eq_dirac P hf]
  · intro h
    rw [h, Measure.snd_compProd, gaussianNoise_comp_gaussianReal, gaussianReal_ext_iff] at ht
    exact hw (by simpa using ht.2)

end Cslib.Probability
