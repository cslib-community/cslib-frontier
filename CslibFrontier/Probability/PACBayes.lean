/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Measure
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import CslibFrontier.Probability.Divergence.Chain
import CslibFrontier.Probability.Divergence.Gibbs
import CslibFrontier.Probability.Divergence.Mixture
import CslibFrontier.Probability.Divergence.Product
import CslibFrontier.Probability.Divergence.Variational
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# PAC-Bayes for measurable scores

The same measurable event works for every posterior. It controls a prior
integral of exponentiated scores, avoiding a measurability assumption on
the choice of posterior.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Proposition 4.14, p. 84.
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Set
open scoped ENNReal

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure X) (π : Measure Θ) [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    {f : Θ × X → ℝ}

/-- The log score centered by its log exponential moment under the data law.
An infinite moment gives score negative infinity. -/
@[expose] noncomputable def pacBayesScore (μ : Measure X) (f : Θ × X → ℝ) (z : Θ × X) :
    EReal := (f z : EReal) - ENNReal.log (∫⁻ x, (f (z.1, x) : EReal).exp ∂μ)

omit [IsProbabilityMeasure μ] in
lemma measurable_pacBayesScore [SFinite μ] (hf : Measurable f) : Measurable (pacBayesScore μ f) :=
  hf.coe_real_ereal.sub ((hf.coe_real_ereal.ereal_exp.lintegral_prod_right
    (ν := μ) (f := fun θ x => (f (θ, x) : EReal).exp)).ennreal_log.comp measurable_fst)

omit [IsProbabilityMeasure μ] in
lemma pacBayesScore_ne_top [NeZero μ] (hf : Measurable f) (z : Θ × X) :
    pacBayesScore μ f z ≠ ⊤ := by
  have hz : (∫⁻ x, (f (z.1, x) : EReal).exp ∂μ) ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := ((lintegral_eq_zero_iff
      (hf.comp (measurable_const.prodMk measurable_id)).coe_real_ereal.ereal_exp).mp h).exists
    exact EReal.coe_ne_bot _ (EReal.exp_eq_zero_iff.mp hx)
  unfold pacBayesScore
  exact EReal.add_ne_top (EReal.coe_ne_top _) (by simpa using hz)

omit [IsProbabilityMeasure μ] in
/-- The exponential inequality behind (4.35), in its equivalent prior integral form.
The normalizer can be infinite on a set of positive prior mass. -/
theorem lintegral_exp_pacBayesScore_le_one (hf : Measurable f) :
    ∫⁻ θ, ∫⁻ x, (pacBayesScore μ f (θ, x)).exp ∂μ ∂π ≤ 1 := by
  refine le_trans (b := ∫⁻ _ : Θ, (1 : ℝ≥0∞) ∂π) (lintegral_mono fun θ => ?_) (by simp)
  let Z := ∫⁻ x, (f (θ, x) : EReal).exp ∂μ
  have he (x : X) : (pacBayesScore μ f (θ, x)).exp = (f (θ, x) : EReal).exp * Z⁻¹ := by
    rw [← ENNReal.log_eq_iff, EReal.log_exp, ENNReal.log_mul_add, EReal.log_exp, ENNReal.log_inv]
    rfl
  simp_rw [he]
  rw [lintegral_mul_const _ (show Measurable (fun x => (f (θ, x) : EReal).exp) from
    (hf.comp (measurable_const.prodMk measurable_id)).coe_real_ereal.ereal_exp)]
  exact ENNReal.mul_inv_le_one Z

private lemma prior_exp_bound (hf : Measurable f) :
    let L := fun x => ∫⁻ θ, (pacBayesScore μ f (θ, x)).exp ∂π
    Measurable L ∧ (∫⁻ x, L x ∂μ) ≤ 1 := by
  have hm := measurable_pacBayesScore μ hf
  refine ⟨hm.ereal_exp.lintegral_prod_left', ?_⟩
  rw [← lintegral_lintegral_swap (f := fun θ x => (pacBayesScore μ f (θ, x)).exp)
    hm.ereal_exp.aemeasurable]
  exact lintegral_exp_pacBayesScore_le_one μ π hf

-- The supremum in (4.35) is measurable even though its index is uncountable.
-- When both parts of an expectation are infinite, EReal subtraction gives ⊥,
-- so that including this posterior contributes zero to the supremum.
private example (hf : Measurable f) :
    let S := fun x => ⨆ (ρ : Measure Θ) (_ : IsProbabilityMeasure ρ) (_ : klDiv ρ π ≠ ⊤),
      EReal.exp ((↑(∫⁻ θ, (pacBayesScore μ f (θ, x)).toENNReal ∂ρ) : EReal) -
        ↑(∫⁻ θ, (-pacBayesScore μ f (θ, x)).toENNReal ∂ρ) - ↑(klDiv ρ π))
    Measurable S ∧ (∫⁻ x, S x ∂μ) ≤ 1 := by
  intro S
  have hm := measurable_pacBayesScore μ hf
  have he : S = fun x => ∫⁻ θ, (pacBayesScore μ f (θ, x)).exp ∂π := by
    funext x
    let g := fun θ => pacBayesScore μ f (θ, x)
    have hg : Measurable g := hm.comp (measurable_id.prodMk measurable_const)
    change _ = ∫⁻ θ, (g θ).exp ∂π
    apply ENNReal.log_eq_iff.mp
    rw [log_lintegral_exp_eq_iSup_ereal π hg (fun θ => pacBayesScore_ne_top μ hf (θ, x))]
    unfold S
    simp only [← ENNReal.logOrderIso_apply, OrderIso.map_iSup]
    simp only [ENNReal.logOrderIso_apply, EReal.log_exp]
    refine iSup_congr fun ρ => iSup_congr fun hρ => iSup_congr fun hk => ?_
    by_cases h : (∫⁻ θ, (g θ).toENNReal ∂ρ) ≠ ⊤ ∨ (∫⁻ θ, (-g θ).toENNReal ∂ρ) ≠ ⊤
    · exact le_antisymm (le_iSup_of_le h le_rfl) (iSup_le fun _ => le_rfl)
    push Not at h
    simp only [g] at h
    simp [g, h.1, h.2]
  rw [he]
  exact prior_exp_bound μ π hf

/-- Change of measure for an extended score with exponential moment at most
a positive finite bound. For finite divergence the positive part is integrable
by `lintegral_posPart_ne_top_of_klDiv_ne_top`. -/
private theorem expectation_le_klDiv_add_log {g : Θ → EReal}
    (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    (hg : Measurable g) (ht : ∀ θ, g θ ≠ ⊤) {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ⊤)
    (hb : ∫⁻ θ, (g θ).exp ∂π ≤ c) :
    (↑(∫⁻ θ, (g θ).toENNReal ∂ρ) : EReal) - ↑(∫⁻ θ, (-g θ).toENNReal ∂ρ) ≤
      ↑(klDiv ρ π) + ENNReal.log c := by
  have hl : ENNReal.log c ≠ ⊥ := mt ENNReal.log_eq_bot_iff.mp hc
  by_cases hk : klDiv ρ π = ⊤
  · rw [hk, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot hl]
    exact le_top
  have hp := lintegral_posPart_ne_top_of_klDiv_ne_top hk hg (ne_top_of_le_ne_top hct hb)
  rw [add_comm, ← EReal.sub_le_iff_le_add (Or.inr (mt ENNReal.log_eq_top_iff.mp hct)) (Or.inr hl)]
  refine le_trans ?_ (ENNReal.log_le_log hb)
  rw [log_lintegral_exp_eq_iSup_ereal π hg ht]
  exact le_iSup_of_le ρ (le_iSup_of_le inferInstance (le_iSup_of_le hk
    (le_iSup_of_le (Or.inl hp) le_rfl)))

/-- The simultaneous posterior bound (4.33). Outside one measurable exceptional
set of probability at most `δ`, every probability law satisfies the inequality.
When divergence is infinite the right side is infinite and the bound is automatic,
including when the difference of extended integrals is totalized. At zero the
penalty is infinite. At infinity the exceptional set may be the whole space. -/
theorem pacBayes (hf : Measurable f) (δ : ℝ≥0∞) :
    ∃ s : Set X, MeasurableSet s ∧ μ s ≤ δ ∧
      ∀ x ∉ s, ∀ ρ : Measure Θ, IsProbabilityMeasure ρ →
        (↑(∫⁻ θ, (pacBayesScore μ f (θ, x)).toENNReal ∂ρ) : EReal) -
          ↑(∫⁻ θ, (-pacBayesScore μ f (θ, x)).toENNReal ∂ρ) ≤
          ↑(klDiv ρ π) + ENNReal.log δ⁻¹ := by
  by_cases hδ : δ = 0
  · refine ⟨∅, MeasurableSet.empty, by simp, fun x _ ρ _ => ?_⟩
    rw [hδ, ENNReal.inv_zero, ENNReal.log_top, EReal.add_top_of_ne_bot (by simp)]
    exact le_top
  by_cases hδt : δ = ⊤
  · exact ⟨univ, MeasurableSet.univ, by simp [hδt], fun x hx => (hx (mem_univ x)).elim⟩
  let L := fun x => ∫⁻ θ, (pacBayesScore μ f (θ, x)).exp ∂π
  have hm := measurable_pacBayesScore μ hf
  obtain ⟨hL, hb⟩ : Measurable L ∧ (∫⁻ x, L x ∂μ) ≤ 1 := prior_exp_bound μ π hf
  have h0 := ENNReal.inv_ne_zero.mpr hδt
  have ht := ENNReal.inv_ne_top.mpr hδ
  refine ⟨{x | δ⁻¹ ≤ L x}, measurableSet_le measurable_const hL, ?_, ?_⟩
  · refine (meas_ge_le_lintegral_div hL.aemeasurable h0 ht).trans ?_
    simpa only [div_eq_mul_inv, inv_inv, one_mul] using
      (ENNReal.div_le_div_right hb δ⁻¹)
  intro x hx ρ hρ
  exact expectation_le_klDiv_add_log π ρ (hm.comp (measurable_id.prodMk measurable_const))
    (fun θ => pacBayesScore_ne_top μ hf (θ, x)) h0 ht (le_of_not_ge hx)

/-- Joint-law PAC-Bayes bound (4.34). The final divergence compares the joint
law to the prior times the data marginal. Disintegration over the data gives
the printed mean posterior divergence. This joint formulation works even in
the absence of regular conditional probabilities. -/
theorem pacBayes_joint (P : Measure (Θ × X)) [IsProbabilityMeasure P] (hf : Measurable f) :
    (↑(∫⁻ z, (pacBayesScore P.snd f z).toENNReal ∂P) : EReal) -
      ↑(∫⁻ z, (-pacBayesScore P.snd f z).toENNReal ∂P) ≤ ↑(measureMutualInfo P) ∧
    measureMutualInfo P ≤ klDiv P (π.prod P.snd) := by
  constructor
  · have hb : ∫⁻ z, (pacBayesScore P.snd f z).exp ∂P.fst.prod P.snd ≤ 1 := by
      rw [lintegral_prod _ (measurable_pacBayesScore P.snd hf).ereal_exp.aemeasurable]
      exact lintegral_exp_pacBayesScore_le_one P.snd P.fst hf
    simpa only [ENNReal.log_one, add_zero, measureMutualInfo] using
      expectation_le_klDiv_add_log (P.fst.prod P.snd) P (measurable_pacBayesScore P.snd hf)
        (pacBayesScore_ne_top P.snd hf) one_ne_zero ENNReal.one_ne_top hb
  rw [klDiv_prod_eq_add_fst]
  exact le_add_self

-- Recover the mean posterior divergence in (4.34) when a conditional law exists.
open ProbabilityTheory in
private example [StandardBorelSpace Θ]
    [Nonempty Θ] (P : Measure (Θ × X)) [IsProbabilityMeasure P]
    (π : Measure Θ) [IsProbabilityMeasure π] :
    klDiv P (π.prod P.snd) =
      ∫⁻ x, klDiv ((P.map Prod.swap).condKernel x) π ∂P.snd := by
  let R := P.map Prod.swap
  have h := klDiv_compProd_right_eq_lintegral R.fst R.condKernel (Kernel.const X π)
  rw [Measure.disintegrate, Measure.compProd_const] at h
  simp only [R, Measure.fst_map_swap, Kernel.const_apply] at h
  rw [← h]
  conv_rhs => rw [← Measure.prod_swap]
  exact (klDiv_map_measurableEmbedding MeasurableEquiv.prodComm.measurableEmbedding
    P (π.prod P.snd)).symm

end Cslib.Probability
