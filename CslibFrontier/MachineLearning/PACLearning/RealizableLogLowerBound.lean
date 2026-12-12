/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.DescFactorialExp
import CslibFrontier.MachineLearning.PACLearning.VCLowerBound
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realizable `Ω(log (1 / δ) / ε)` PAC Confidence Lower Bound

This module formalizes the realizable confidence lower bound `Ω(log (1 / δ) / ε)` of
[ShalevShwartzBenDavid2014, Theorem 6.8] for arbitrary binary concept classes on domains with
measurable singletons, valid for both deterministic and randomized learners.

It also exports finite-sum `lintegral` lower-bound helpers (`finset_lintegral_le`,
`two_point_lintegral_le`) reused by the agnostic confidence and VC lower-bound modules.

## Main results

* `finset_lintegral_le`, `two_point_lintegral_le`: averaging bounds converting pointwise lower
  bounds on sums of `AEMeasurable` failure terms into expectation bounds.
* `realizable_log_lower_bound_of_dom`, `realizable_log_lower_bound_of_points_randomized`,
  `realizable_log_lower_bound_of_setShatters_randomized`:
  realizable `Ω(log (1 / δ) / ε)` confidence lower bounds.

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Theorem 6.8.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal unitInterval Cslib.Probability.PMF

namespace Cslib.MachineLearning.PACLearning

/-- If `c ≤ ∑ v, F v ω` pointwise on a probability space `(Ω, Q)` and each `F v` is
`AEMeasurable` with `∫⁻ ω, F v ω ∂Q ≤ δ`, then `c ≤ |ι| * δ`. -/
theorem finset_lintegral_le {Ω ι : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] [Fintype ι] {F : ι → Ω → ℝ≥0∞} {c δ : ℝ}
    (hδ0 : 0 ≤ δ) (hF_m : ∀ v, AEMeasurable (F v) Q)
    (hF : ∀ v, ∫⁻ ω, F v ω ∂Q ≤ ENNReal.ofReal δ)
    (hpt : ∀ ω, ENNReal.ofReal c ≤ ∑ v : ι, F v ω) :
    c ≤ (Fintype.card ι : ℝ) * δ := by
  have hint : ENNReal.ofReal c ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * δ) :=
    calc ENNReal.ofReal c
        = ∫⁻ _ : Ω, ENNReal.ofReal c ∂Q := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω, (∑ v : ι, F v ω) ∂Q := lintegral_mono hpt
      _ = ∑ v : ι, ∫⁻ ω, F v ω ∂Q := lintegral_finsetSum' Finset.univ fun v _ => hF_m v
      _ ≤ ∑ _v : ι, ENNReal.ofReal δ := Finset.sum_le_sum fun v _ => hF v
      _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * δ) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hint

/-- Two-term specialization of `finset_lintegral_le`: if `c ≤ f₀ ω + f₁ ω` pointwise and both
`f₀`, `f₁` are `AEMeasurable` with `lintegral` at most `δ`, then `c ≤ 2 * δ`. -/
theorem two_point_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {f₀ f₁ : Ω → ℝ≥0∞} {c δ : ℝ}
    (hδ0 : 0 ≤ δ) (hf₀_m : AEMeasurable f₀ Q) (hf₁_m : AEMeasurable f₁ Q)
    (hf₀ : ∫⁻ ω, f₀ ω ∂Q ≤ ENNReal.ofReal δ)
    (hf₁ : ∫⁻ ω, f₁ ω ∂Q ≤ ENNReal.ofReal δ)
    (hpt : ∀ ω, ENNReal.ofReal c ≤ f₀ ω + f₁ ω) :
    c ≤ 2 * δ := by
  have h := finset_lintegral_le Q hδ0 (F := ![f₀, f₁])
    (Fin.forall_fin_two.mpr ⟨hf₀_m, hf₁_m⟩)
    (Fin.forall_fin_two.mpr ⟨hf₀, hf₁⟩)
    fun ω => by simpa [Fin.sum_univ_two] using hpt ω
  simpa [Fintype.card_fin] using h

section Helpers

variable {α : Type*}

private theorem graphMap_apply [Finite α] (μ : PMF α) (g : α → Bool) (x : α) (y : Bool) :
    (μ.map fun u => (u, g u)) (x, y) = if y = g x then μ x else 0 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single x]
  · by_cases hyg : y = g x <;> simp [hyg]
  · intro u _ hux
    have hne' : x ≠ u := fun h => hux h.symm
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ x) h

private theorem isRealizableBy_graphMap [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) {C : ConceptClass α Bool}
    {g : α → Bool} (hg : g ∈ C) :
    IsRealizableBy (μ.map fun u => (u, g u)).toMeasure C := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  refine ⟨g, hg, ?_⟩
  rw [error, Cslib.Probability.PMF.pmf_toMeasure_apply_eq_toOuterMeasure,
    PMF.toOuterMeasure_apply_fintype]
  refine Finset.sum_eq_zero fun ⟨x, y⟩ _ => ?_
  by_cases hxy : y = g x
  · simp [hxy]
  · simp [Set.indicator_apply, hxy]

end Helpers

section RealizableLog

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

private theorem realizable_fail_prob_ge [Finite α] {C : ConceptClass α Bool} {m : ℕ}
    {ε : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (μ : PMF α) {x₀ x₁ : α} {y₁ : Bool}
    (hμ₀ : μ x₀ = ENNReal.ofReal (2 * (ε : ℝ)))
    (hμ₁ : μ x₁ = ENNReal.ofReal (1 - 2 * (ε : ℝ)))
    {g : α → Bool} (hg : g ∈ C) (hg1 : g x₁ = y₁)
    (h : Learner α Bool m) (hne' : h (fun _ => (x₁, y₁)) x₀ ≠ g x₀) :
    ENNReal.ofReal ((1 - 2 * (ε : ℝ)) ^ m) ≤
      (Measure.pi fun _ : Fin m => (μ.map fun u => (u, g u)).toMeasure)
        {S : LabeledSample α Bool m |
          optimalError (μ.map fun u => (u, g u)).toMeasure C + ↑ε.val <
            error (μ.map fun u => (u, g u)).toMeasure (h S)} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let Dg := (μ.map fun u => (u, g u)).toMeasure
  let S₁ : LabeledSample α Bool m := fun _ => (x₁, y₁)
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hε_lt : (↑ε.val : ℝ≥0∞) < ENNReal.ofReal (2 * (ε : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hmass : (μ.map fun u => (u, g u)) (x₀, g x₀) = ENNReal.ofReal (2 * (ε : ℝ)) := by
    simp only [graphMap_apply, ↓reduceIte, hμ₀]
  have herr : ENNReal.ofReal (2 * (ε : ℝ)) ≤ error Dg (h S₁) :=
    calc ENNReal.ofReal (2 * (ε : ℝ))
        = (μ.map fun u => (u, g u)) (x₀, g x₀) := hmass.symm
      _ = Dg {(x₀, g x₀)} := by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      _ ≤ error Dg (h S₁) := measure_mono (Set.singleton_subset_iff.mpr hne')
  have hSmem : S₁ ∈ {S : LabeledSample α Bool m |
      optimalError Dg C + ↑ε.val < error Dg (h S)} := by
    dsimp only [Dg]
    simp only [Set.mem_ofPred_eq, (isRealizableBy_graphMap μ hg).optimalError_eq_zero, zero_add]
    exact hε_lt.trans_le herr
  have hS₁_D : Cslib.Probability.PMF.iid (μ.map fun u => (u, g u)) m S₁ =
      ENNReal.ofReal ((1 - 2 * (ε : ℝ)) ^ m) := by
    rw [Cslib.Probability.PMF.iid_apply]
    have hpt : ∀ i : Fin m, (μ.map fun u => (u, g u)) (S₁ i) =
        ENNReal.ofReal (1 - 2 * (ε : ℝ)) :=
      fun _ => by simp only [S₁, hg1, graphMap_apply, ↓reduceIte, hμ₁]
    simp_rw [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by linarith : (0 : ℝ) ≤ 1 - 2 * (ε : ℝ))]
  rw [Cslib.Probability.PMF.measure_pi_toMeasure_eq_iid_toMeasure, ← hS₁_D,
    ← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact measure_mono (Set.singleton_subset_iff.mpr hSmem)

/-- Finite-domain realizable confidence lower bound under an `AEMeasurable` dominating family `G`
of failure probabilities. -/
theorem realizable_log_lower_bound_of_dom [Finite α] {C : ConceptClass α Bool}
    {x₀ x₁ : α} {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C)
    (heq : c₀ x₁ = c₁ x₁) (hdiff : c₀ x₀ ≠ c₁ x₀)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (A : Ω → Learner α Bool m) (G : Measure (α × Bool) → Ω → ℝ≥0∞)
    (hG : ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      AEMeasurable (G D) Q ∧ (∫⁻ ω, G D ω ∂Q ≤ ↑δ.val) ∧
      ∀ ω, (Measure.pi fun _ : Fin m => D)
        {S : LabeledSample α Bool m | optimalError D C + ↑ε.val < error D (A ω S)} ≤ G D ω) :
    Real.log (1 / (2 * (δ : ℝ))) / (4 * (ε : ℝ)) ≤ m := by
  classical
  have hne : x₀ ≠ x₁ := fun h => hdiff (h ▸ heq)
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hδ0 : (0 : ℝ) < δ := NNReal.coe_pos.2 δ.property.1
  let _ : Fintype α := Fintype.ofFinite α
  let q2ε : I := ⟨2 * (ε : ℝ), by positivity, by linarith⟩
  let μ : PMF α := (Cslib.Probability.PMF.coin q2ε).map fun b => if b then x₀ else x₁
  have hμ₀ : μ x₀ = ENNReal.ofReal (2 * (ε : ℝ)) := by
    simp only [μ, PMF.map_apply, tsum_fintype, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
      hne, Cslib.Probability.PMF.coin_apply, q2ε, add_zero]
  have hμ₁ : μ x₁ = ENNReal.ofReal (1 - 2 * (ε : ℝ)) := by
    simp only [μ, PMF.map_apply, tsum_fintype, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
      hne.symm, Cslib.Probability.PMF.coin_apply, q2ε, zero_add]
  let D₀ : PMF (α × Bool) := μ.map fun x => (x, c₀ x)
  let D₁ : PMF (α × Bool) := μ.map fun x => (x, c₁ x)
  have hG₀ := hG D₀.toMeasure (h𝒟 (isRealizableBy_graphMap μ hc₀))
  have hG₁ := hG D₁.toMeasure (h𝒟 (isRealizableBy_graphMap μ hc₁))
  have hpow_le : (1 - 2 * (ε : ℝ)) ^ m ≤ 2 * (δ : ℝ) := by
    refine two_point_lintegral_le Q hδ0.le hG₀.1 hG₁.1
      (by simpa [ENNReal.ofReal_coe_nnreal] using hG₀.2.1)
      (by simpa [ENNReal.ofReal_coe_nnreal] using hG₁.2.1) fun ω => ?_
    by_cases h0 : A ω (fun _ => (x₁, c₀ x₁)) x₀ ≠ c₀ x₀
    · exact ((realizable_fail_prob_ge hε μ hμ₀ hμ₁ hc₀ rfl (A ω) h0).trans (hG₀.2.2 ω)).trans
        le_self_add
    · push Not at h0
      have h1 : A ω (fun _ => (x₁, c₀ x₁)) x₀ ≠ c₁ x₀ := by rw [h0]; exact hdiff
      exact ((realizable_fail_prob_ge hε μ hμ₀ hμ₁ hc₁ heq.symm (A ω) h1).trans
        (hG₁.2.2 ω)).trans le_add_self
  have h1 : Real.exp (-(4 * (ε : ℝ))) ≤ 1 - 2 * (ε : ℝ) :=
    (Real.exp_neg_le_one_sub_div_two (x := 4 * (ε : ℝ)) (by positivity) (by linarith)).trans_eq
      (by ring)
  have h2 := (pow_le_pow_left₀ (Real.exp_nonneg _) h1 m).trans hpow_le
  real_log [h2]

/-- Two-point realizable confidence lower bound `Ω(log (1 / δ) / ε)` on arbitrary domains via
restriction to `{x₀, x₁}`. -/
theorem realizable_log_lower_bound_of_points_randomized.{u} {C : ConceptClass α Bool}
    {x₀ x₁ : α} {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C)
    (heq : c₀ x₁ = c₁ x₁) (hdiff : c₀ x₀ ≠ c₁ x₀)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟) :
    Real.log (1 / (2 * (δ : ℝ))) / (4 * (ε : ℝ)) ≤ m := by
  set s : Set α := {x₀, x₁}
  have hs_fin : s.Finite := Set.toFinite s
  let _ : Fintype s := hs_fin.fintype
  have hlearn' : IsRPACLearnerFor.{_, _, u} m ε δ (restrictDomain C s)
      (realizableDistributions (restrictDomain C s)) :=
    hlearn.restrictDomain fun _ hD => h𝒟 (isRealizableBy_map_inclusion hD)
  obtain ⟨Ω, _, Q, _, A, hA⟩ := hlearn'
  exact realizable_log_lower_bound_of_dom
    (x₀ := (⟨x₀, by simp [s]⟩ : s)) (x₁ := (⟨x₁, by simp [s]⟩ : s))
    (mem_restrictDomain.mpr ⟨c₀, hc₀, rfl⟩) (mem_restrictDomain.mpr ⟨c₁, hc₁, rfl⟩)
    heq hdiff hε subset_rfl Q A _ fun D _ hD =>
      ⟨(hA D hD).1, (hA D hD).2, fun _ => le_rfl⟩

/-- **Realizable confidence lower bound from a 2-point shattered set**: if `C` shatters a finite
set `W` of size `|W| ≥ 2`, every randomized `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`) over a family
containing the realizable distributions uses at least `log (1 / (2 δ)) / (4 ε)` examples. -/
theorem realizable_log_lower_bound_of_setShatters_randomized.{u} {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W) (hW2 : 2 ≤ W.card)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟) :
    Real.log (1 / (2 * (δ : ℝ))) / (4 * (ε : ℝ)) ≤ m := by
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
  obtain ⟨c₀, hc₀, h0⟩ := hW ∅ (Set.empty_subset _)
  obtain ⟨c₁, hc₁, h1⟩ := hW {x₀} (Set.singleton_subset_iff.mpr hx₀)
  have hc0_x₀ : c₀ x₀ = false :=
    Bool.eq_false_iff.mpr fun hc => Set.notMem_empty _ ((eval_eq_bool_of_inter_eq h0 hx₀).mp hc)
  have hc0_x₁ : c₀ x₁ = false :=
    Bool.eq_false_iff.mpr fun hc => Set.notMem_empty _ ((eval_eq_bool_of_inter_eq h0 hx₁).mp hc)
  have hc1_x₀ : c₁ x₀ = true := (eval_eq_bool_of_inter_eq h1 hx₀).mpr rfl
  have hc1_x₁ : c₁ x₁ = false :=
    Bool.eq_false_iff.mpr fun hc => hne.symm ((eval_eq_bool_of_inter_eq h1 hx₁).mp hc)
  exact realizable_log_lower_bound_of_points_randomized hc₀ hc₁ (by rw [hc0_x₁, hc1_x₁])
    (by rw [hc0_x₀, hc1_x₀]; decide) hε h𝒟 hlearn

end RealizableLog

end Cslib.MachineLearning.PACLearning
