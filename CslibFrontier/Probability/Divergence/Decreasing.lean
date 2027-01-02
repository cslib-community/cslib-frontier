/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Foundations.Probability.ReverseConditionalExpectation
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Distributions.Geometric

/-!
# Relative entropy on decreasing σ-algebras
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology

variable {X : Type*} [m : MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private lemma integral_klFun_condExp {f : X → ℝ} (hf : Integrable f Q)
    (h₀ : 0 ≤ᵐ[Q] f) (hi : Integrable (klFun ∘ f) Q)
    {F : ℕ → MeasurableSpace X} (h : Antitone F) (hm : ∀ k, F k ≤ m) :
    Tendsto (fun k => ∫ x, klFun (Q[f | F k] x) ∂Q) atTop
      (𝓝 (∫ x, klFun (Q[f | ⨅ k, F k] x) ∂Q)) := by
  let g := fun M : MeasurableSpace X => klFun ∘ Q[f | M]
  have hg (M) : AEStronglyMeasurable (g M) Q :=
    continuous_klFun.comp_aestronglyMeasurable integrable_condExp.aestronglyMeasurable
  have hb (M) (hM : M ≤ m) : ∀ᵐ x ∂Q, ‖g M x‖ ≤ ‖Q[klFun ∘ f | M] x‖ := by
    have hj := convexOn_klFun.map_condExp_le hM continuous_klFun.continuousOn.lowerSemicontinuousOn
      h₀ isClosed_Ici hf hi
    filter_upwards [hj, condExp_nonneg (m := M) h₀] with x hx hx'
    rw [Real.norm_of_nonneg (show 0 ≤ g M x from klFun_nonneg hx')]
    exact hx.trans (le_abs_self _)
  have hgi (M) (hM : M ≤ m) : Integrable (g M) Q :=
    integrable_condExp.mono (hg M) (hb M hM)
  have hu : UnifIntegrable (fun k => g (F k)) 1 Q :=
    (hi.uniformIntegrable_condExp hm).unifIntegrable.ae_mono (fun _ => hg _)
      fun k => (hb _ (hm k)).mono fun x hx => by
        simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  have ht := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (tendsto_eLpNorm_condExp_antitone h hm hf)
  have hl : TendstoInMeasure Q (fun k => g (F k)) atTop (g (⨅ k, F k)) := by
    refine (exists_seq_tendstoInMeasure_atTop_iff (fun _ => hg _)).mpr fun ns hs => ?_
    obtain ⟨φ, hφ, ha⟩ := (ht.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    exact ⟨φ, hφ, ha.mono fun x hx => (continuous_klFun.tendsto _).comp hx⟩
  have ht' := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top (fun _ => hg _)
    (memLp_one_iff_integrable.mpr (hgi _ ((iInf_le F 0).trans (hm 0)))) hu hl
  exact tendsto_integral_of_L1 _ (hg _) (F := fun k => g (F k))
    (Eventually.of_forall fun k => hgi _ (hm k)) (ht'.congr fun k =>
      eLpNorm_one_eq_lintegral_eNorm ((hg _).sub (hg _)))

/-- Restricting both laws to a smaller σ-algebra cannot increase divergence. -/
theorem klDiv_trim_le (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {M : MeasurableSpace X} (hM : M ≤ m) :
    klDiv (P.trim hM) (Q.trim hM) ≤ klDiv P Q := by
  rw [trim_eq_map, trim_eq_map]
  exact klDiv_map_le P Q (show @Measurable X X m M id from fun _ hs => hM _ hs)

private lemma klDiv_trim_eq (hk : klDiv P Q ≠ ⊤) {M : MeasurableSpace X} (hM : M ≤ m) :
    klDiv (P.trim hM) (Q.trim hM) =
      ENNReal.ofReal (∫ x, klFun (Q[fun y => (P.rnDeriv Q y).toReal | M] x) ∂Q) := by
  have ht := ne_top_of_le_ne_top hk (klDiv_trim_le (m := m) P Q hM)
  have ha := (klDiv_ne_top_iff.mp hk).1
  have he := (toReal_rnDeriv_trim hM ha).fun_comp klFun
  rw [← ENNReal.ofReal_toReal ht, toReal_klDiv_eq_integral_klFun (klDiv_ne_top_iff.mp ht).1]
  congr 1
  exact (integral_congr_ae he).trans (integral_trim hM
    (continuous_klFun.comp_stronglyMeasurable stronglyMeasurable_condExp)).symm

/-- Decreasing σ-algebras, [PolyanskiyWu2025], CUP prepublication
2024-08-16, Proposition 4.12, pp. 80–81, equation (4.24). Take the
initial σ-algebra as ambient. The sequence can start at any subalgebra.
The finite initial divergence is essential. -/
theorem antitone_and_tendsto_klDiv_trim_iInf {F : ℕ → MeasurableSpace X} (h : Antitone F)
    (hm : ∀ k, F k ≤ m) (hk : klDiv P Q ≠ ⊤) :
    (Antitone fun k => klDiv (P.trim (hm k)) (Q.trim (hm k))) ∧
    Tendsto (fun k => klDiv (P.trim (hm k)) (Q.trim (hm k))) atTop
      (𝓝 (klDiv (P.trim ((iInf_le F 0).trans (hm 0))) (Q.trim ((iInf_le F 0).trans (hm 0))))) := by
  constructor
  · intro i j hij
    simpa only [trim_trim] using klDiv_trim_le (m := F i) (P.trim (hm i)) (Q.trim (hm i)) (h hij)
  obtain ⟨ha, hi⟩ := klDiv_ne_top_iff.mp hk
  have ht := integral_klFun_condExp (Q := Q) (f := fun x => (P.rnDeriv Q x).toReal)
    Measure.integrable_toReal_rnDeriv (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    ((integrable_klFun_rnDeriv_iff ha).mpr hi) h hm
  simp only [klDiv_trim_eq hk]
  exact ENNReal.tendsto_ofReal ht

-- Original counterexample for the finiteness condition in Proposition 4.12.
-- At stage n we merge the initial segment [0,n] into one atom. Every later
-- singleton still separates a geometric law from a point mass at zero, but
-- no two points can be distinguished in the intersection.
open ProbabilityTheory in
private example :
    ∃ F : ℕ → MeasurableSpace ℕ, Antitone F ∧ F 0 = ⊤ ∧
      ∃ P Q : Measure ℕ, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
        (∀ n, klDiv (P.trim (le_top (a := F n))) (Q.trim (le_top (a := F n))) = ⊤) ∧
        klDiv (P.trim (le_top (a := ⨅ n, F n))) (Q.trim (le_top (a := ⨅ n, F n))) = 0 := by
  let F := fun n : ℕ => MeasurableSpace.comap (fun i : ℕ => i - n) ⊤
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hp : p ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    norm_num [p] at this
  have hp' : p ≠ 1 := by
    intro h
    have := congrArg Subtype.val h
    norm_num [p] at this
  refine ⟨F, ?_, MeasurableSpace.comap_id, geometricMeasure p, Measure.dirac 0,
    inferInstance, inferInstance, ?_, ?_⟩
  · intro i j hij s hs
    obtain ⟨t, _, rfl⟩ := hs
    refine ⟨(fun x => x - (j - i)) ⁻¹' t, trivial, ?_⟩
    ext x
    simp only [mem_preimage]
    rw [show x - i - (j - i) = x - j by omega]
  · intro n
    have hs : MeasurableSet[F n] {n + 1} := by
      refine ⟨{1}, trivial, ?_⟩
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      omega
    apply klDiv_of_not_ac
    intro h
    have hz := h (s := {n + 1}) (by rw [trim_measurableSet_eq _ hs]; simp)
    rw [trim_measurableSet_eq _ hs, geometricMeasure_singleton hp] at hz
    exact (ENNReal.ofReal_pos.mpr (geometricMeasure_pos hp hp' _)).ne' hz
  · rw [klDiv_eq_zero_iff]
    refine @Measure.ext ℕ (⨅ n, F n) _ _ fun s hs => ?_
    rw [trim_measurableSet_eq _ hs, trim_measurableSet_eq _ hs]
    have he (x : ℕ) : x ∈ s ↔ 0 ∈ s := by
      obtain ⟨t, _, ht⟩ := MeasurableSpace.measurableSet_iInf.mp hs x
      rw [← ht]
      simp
    by_cases h : 0 ∈ s
    · rw [show s = univ from eq_univ_of_forall fun x => (he x).2 h]
      simp
    rw [show s = ∅ from eq_empty_of_forall_notMem fun x hx => h ((he x).1 hx)]
    simp

end Cslib.Probability
