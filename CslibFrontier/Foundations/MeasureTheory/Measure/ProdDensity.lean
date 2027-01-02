/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib, product measures and Radon–Nikodym derivatives)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Densities against product measures

A common factor drops out of the Radon–Nikodym derivative, even if the other
factor has a singular part. This identifies the log density remaining after
replacing one factor of a product reference by the corresponding marginal.
-/

public section

open MeasureTheory MeasureTheory.Measure

namespace Cslib.ForMathlib.MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A common second factor leaves the first-coordinate derivative unchanged. -/
theorem rnDeriv_prod_left (P μ : Measure α) (Q : Measure β)
    [SigmaFinite P] [SigmaFinite μ] [SigmaFinite Q] :
    (P.prod Q).rnDeriv (μ.prod Q) =ᵐ[μ.prod Q] fun z => P.rnDeriv μ z.1 := by
  refine (eq_rnDeriv (s := (P.singularPart μ).prod Q)
    ((measurable_rnDeriv P μ).comp measurable_fst) ?_ ?_).symm
  · obtain ⟨s, hs, h₁, h₂⟩ := mutuallySingular_singularPart P μ
    exact ⟨Prod.fst ⁻¹' s, measurable_fst hs,
      quasiMeasurePreserving_fst.preimage_null h₁,
      quasiMeasurePreserving_fst.preimage_null h₂⟩
  · simp only [Function.comp_def]
    rw [← prod_withDensity_left (measurable_rnDeriv _ _), ← add_prod,
      singularPart_add_rnDeriv]

/-- A common first factor leaves the second-coordinate derivative unchanged. -/
theorem rnDeriv_prod_right (P : Measure α) (Q ν : Measure β)
    [SigmaFinite P] [SigmaFinite Q] [SigmaFinite ν] :
    (P.prod Q).rnDeriv (P.prod ν) =ᵐ[P.prod ν] fun z => Q.rnDeriv ν z.2 := by
  refine (eq_rnDeriv (s := P.prod (Q.singularPart ν))
    ((measurable_rnDeriv Q ν).comp measurable_snd) ?_ ?_).symm
  · obtain ⟨s, hs, h₁, h₂⟩ := mutuallySingular_singularPart Q ν
    exact ⟨Prod.snd ⁻¹' s, measurable_snd hs,
      quasiMeasurePreserving_snd.preimage_null h₁,
      quasiMeasurePreserving_snd.preimage_null h₂⟩
  · simp only [Function.comp_def]
    rw [← prod_withDensity_right (measurable_rnDeriv _ _), ← prod_add,
      singularPart_add_rnDeriv]

private theorem absolutelyContinuous_of_rnDeriv_pos {M N ρ : Measure α}
    (hm : M ≪ ρ)
    (hp : ∀ᵐ x ∂M, 0 < N.rnDeriv ρ x) : M ≪ N := by
  rw [← Measure.ae_le_iff_absolutelyContinuous]
  intro s hs
  change ∀ᵐ x ∂N, x ∈ s at hs
  have hw := ae_mono (Measure.withDensity_rnDeriv_le N ρ) hs
  change ∀ᵐ x ∂ρ.withDensity (N.rnDeriv ρ), x ∈ s at hw
  rw [ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at hw
  change ∀ᵐ x ∂M, x ∈ s
  filter_upwards [hm.ae_le hw, hp] with x hx hpos
  exact hx hpos.ne'

/-- A joint density gives a conditional density with respect to the first
reference and the actual second marginal. -/
theorem absolutelyContinuous_prod_snd {P : Measure (α × β)} [SigmaFinite P.snd]
    {μ : Measure α} [SigmaFinite μ] {ν : Measure β} [SigmaFinite ν]
    (h : P ≪ μ.prod ν) : P.snd ≪ ν ∧ P ≪ μ.prod P.snd := by
  have hy : P.snd ≪ ν :=
    (h.map measurable_snd).trans Measure.quasiMeasurePreserving_snd.absolutelyContinuous
  refine ⟨hy, ?_⟩
  have hpos := Measure.rnDeriv_pos hy
  apply absolutelyContinuous_of_rnDeriv_pos h
  filter_upwards [h.ae_le (rnDeriv_prod_right μ P.snd ν),
    ae_of_ae_map (f := Prod.snd) (μ := P) measurable_snd.aemeasurable
      hpos] with z hz hz'
  rw [hz]
  exact hz'

/-- Replacing the first reference by the first marginal subtracts its
log-likelihood ratio from the joint log density. -/
theorem llr_prod_fst {P : Measure (α × β)} [IsFiniteMeasure P]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    (h : P ≪ μ.prod ν) :
    P.fst ≪ μ ∧ P ≪ P.fst.prod ν ∧
    llr P (P.fst.prod ν) =ᵐ[P]
      fun z => llr P (μ.prod ν) z - llr P.fst μ z.1 := by
  have hx : P.fst ≪ μ :=
    (h.map measurable_fst).trans Measure.quasiMeasurePreserving_fst.absolutelyContinuous
  have he := rnDeriv_prod_left P.fst μ ν
  have hpos : ∀ᵐ z ∂P, 0 < P.fst.rnDeriv μ z.1 :=
    ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (Measure.rnDeriv_pos hx)
  have hac : P ≪ P.fst.prod ν := by
    apply absolutelyContinuous_of_rnDeriv_pos h
    filter_upwards [h.ae_le he, hpos] with z hz hp
    rwa [hz]
  have hl : llr P (P.fst.prod ν) =ᵐ[P]
      fun z => llr P (μ.prod ν) z - llr P.fst μ z.1 := by
    filter_upwards [hac.ae_le (Measure.rnDeriv_eq_div h (hx.prod .rfl)), h.ae_le he,
      Measure.rnDeriv_pos h, hpos, h.ae_le (Measure.rnDeriv_ne_top P _),
      ae_of_ae_map (f := Prod.fst) (μ := P) measurable_fst.aemeasurable
        (hx.ae_le (Measure.rnDeriv_ne_top P.fst μ))] with z hz hz' h₁ h₂ h₃ h₄
    rw [llr, hz, hz', ENNReal.toReal_div, Real.log_div (ENNReal.toReal_pos h₁.ne' h₃).ne'
      (ENNReal.toReal_pos h₂.ne' h₄).ne']
    rfl
  exact ⟨hx, hac, hl⟩

end Cslib.ForMathlib.MeasureTheory.Measure
