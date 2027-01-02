/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Finset.Submodular
public import CslibFrontier.Foundations.Analysis.DifferentialEntropy
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Foundations.MeasureTheory.Measure.ProdDensity
import CslibFrontier.Probability.DifferentialEntropy.Chain
import CslibFrontier.Probability.DifferentialEntropy.Conditioning
import CslibFrontier.Probability.Shearer
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Submodularity of differential entropy

For disjoint coordinate sets the entropy deficit is mutual information.
Projecting away coordinates decreases this divergence and hence gives diminishing
returns for differential entropy, without requiring entropy to be monotone.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 2.7(e,f), p. 28.
-/

public section

namespace Cslib.Probability

open Cslib.ForMathlib.MeasureTheory.Measure
open MeasureTheory InformationTheory Cslib.ForMathlib.Analysis
open Cslib.Algorithms.Lean.Submodular

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- For finite marginal and joint entropies, the subadditivity deficit is the
finite divergence from the product of the two marginals. -/
theorem diffEntropy_add_sub_joint {P : Measure (α × β)} [IsProbabilityMeasure P]
    {μ : Measure α} [SigmaFinite μ] {ν : Measure β} [SigmaFinite ν]
    (h : P ≪ μ.prod ν) (hi : Integrable (llr P (μ.prod ν)) P)
    (hx : Integrable (llr P.fst μ) P.fst) (hj : Integrable (llr P.snd ν) P.snd) :
    klDiv P (P.fst.prod P.snd) ≠ ⊤ ∧
    diffEntropy μ (fun x => (P.fst.rnDeriv μ x).toReal) +
      diffEntropy ν (fun y => (P.snd.rnDeriv ν y).toReal) -
      diffEntropy (μ.prod ν) (fun z => (P.rnDeriv (μ.prod ν) z).toReal) =
        (klDiv P (P.fst.prod P.snd)).toReal := by
  obtain ⟨hy, hc⟩ := absolutelyContinuous_prod_snd h
  have hci : Integrable (llr P (μ.prod P.snd)) P := by
    refine (hi.sub (hj.comp_measurable measurable_snd)).congr ?_
    filter_upwards [llr_joint_eq_add hc hy] with z hz
    simp only [Pi.sub_apply, Function.comp_apply, hz, add_sub_cancel_right]
  obtain ⟨hf, he⟩ := diffEntropy_sub_conditional_eq_klDiv hc hci hx
  exact ⟨hf, by rw [(diffEntropy_joint_eq_add hc hy hci hj).2, add_sub_add_right_eq_sub, he]⟩

variable {ι : Type*} [DecidableEq ι]

/-- Differential entropy of the coordinates selected by a finite set, relative to
the product of the given reference measures. Intended for finite entropies. -/
@[expose] noncomputable def restrictionDiffEntropy (P : Measure (ι → α)) (μ : Measure α)
    (s : Finset ι) : ℝ :=
  let V := Measure.pi fun _ : s => μ
  diffEntropy V fun x => ((P.map s.restrict).rnDeriv V x).toReal

/-- Submodularity of differential entropy when every restriction has a density
and finite log moment. -/
theorem isSubmodular_restrictionDiffEntropy (P : Measure (ι → α)) [IsProbabilityMeasure P]
    (μ : Measure α) [SigmaFinite μ]
    (h : ∀ s : Finset ι, let V := Measure.pi fun _ : s => μ
      P.map s.restrict ≪ V ∧ Integrable (llr (P.map s.restrict) V) (P.map s.restrict)) :
    IsSubmodular (restrictionDiffEntropy P μ) := by
  let L (s : Finset ι) := P.map s.restrict
  let V (s : Finset ι) := Measure.pi fun _ : s => μ
  let J (s t : Finset ι) := P.map (fun x => (s.restrict x, t.restrict x))
  let H := restrictionDiffEntropy P μ
  have hm (s : Finset ι) : Measurable (s.restrict (π := fun _ => α)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hv (s : Finset ι) : SigmaFinite (V s) := by unfold V; infer_instance
  have hp (s : Finset ι) : IsProbabilityMeasure (L s) :=
    (Measure.isProbabilityMeasure_map_iff (hm s).aemeasurable).mpr inferInstance
  have gap (s t : Finset ι) (hd : Disjoint s t) :
      klDiv (J s t) ((L s).prod (L t)) ≠ ⊤ ∧
      H s + H t - H (s ∪ t) = (klDiv (J s t) ((L s).prod (L t))).toReal := by
    let e := (MeasurableEquiv.piFinsetUnion (fun _ => α) hd).symm
    have hv' : MeasurePreserving e (V (s ∪ t)) ((V s).prod (V t)) :=
      (measurePreserving_piFinsetUnion hd (fun _ => μ)).symm
    have he : (L (s ∪ t)).map e = J s t := by
      exact Measure.map_map e.measurable (hm _)
    have hj : IsProbabilityMeasure (J s t) :=
      (Measure.isProbabilityMeasure_map_iff ((hm s).prodMk (hm t)).aemeasurable).mpr inferInstance
    have ha : L (s ∪ t) ≪ V (s ∪ t) := (h _).1
    have hc : J s t ≪ (V s).prod (V t) := by
      rw [← he, ← hv'.map_eq]
      exact ha.map e.measurable
    obtain ⟨hu, heq⟩ := diffEntropy_map_embedding ha e.measurableEmbedding
    rw [he, hv'.map_eq] at hu heq
    have hi := heq.mp (h (s ∪ t)).2
    have hf : (J s t).fst = L s := Measure.map_map measurable_fst ((hm s).prodMk (hm t))
    have hg : (J s t).snd = L t := Measure.map_map measurable_snd ((hm s).prodMk (hm t))
    have hh := diffEntropy_add_sub_joint hc hi
      (by rw [hf]; exact (h s).2) (by rw [hg]; exact (h t).2)
    rw [hf, hg] at hh
    rw [← hu] at hh
    exact hh
  apply isSubmodular_of_insert_add_le
  intro s t i hst hit
  have his : i ∉ s := fun hi => hit (hst hi)
  obtain ⟨_, hs⟩ := gap {i} s (Finset.disjoint_singleton_left.mpr his)
  obtain ⟨hfin, ht⟩ := gap {i} t (Finset.disjoint_singleton_left.mpr hit)
  let g := Finset.restrict₂ (π := fun _ => α) hst
  have hg : Measurable g := Measurable.of_eval fun j : s =>
    measurable_pi_apply (⟨j.val, hst j.prop⟩ : t)
  have hj : (J {i} t).map (Prod.map id g) = J {i} s :=
    Measure.map_map (measurable_id.prodMap hg) ((hm _).prodMk (hm _))
  have hl : (L t).map g = L s := Measure.map_map hg (hm t)
  have hk := klDiv_map_le (J {i} t) ((L {i}).prod (L t)) (measurable_id.prodMap hg)
  rw [hj, ← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id, hl] at hk
  have hle := ENNReal.toReal_mono hfin hk
  rw [← hs, ← ht, Finset.singleton_union, Finset.singleton_union] at hle
  change H (insert i t) + H s ≤ H t + H (insert i s)
  linarith

omit [DecidableEq ι] in
/-- Han's inequality for differential entropy. After division by the subset size,
the average entropy decreases as the subset size increases. Denominators are cleared
and the comparison at zero is included. -/
theorem mul_expect_restrictionDiffEntropy_succ_le [Fintype ι]
    (P : Measure (ι → α)) [IsProbabilityMeasure P] (μ : Measure α) [SigmaFinite μ]
    (h : ∀ s : Finset ι, let V := Measure.pi fun _ : s => μ
      P.map s.restrict ≪ V ∧ Integrable (llr (P.map s.restrict) V) (P.map s.restrict))
    {k : ℕ} (hk : k < Fintype.card ι) :
    (k : ℝ) * (Finset.univ.powersetCard (k + 1)).expect (restrictionDiffEntropy P μ) ≤
      (k + 1 : ℝ) * (Finset.univ.powersetCard k).expect (restrictionDiffEntropy P μ) := by
  classical
  refine PMF.mul_expect_powersetCard_succ_le (isSubmodular_restrictionDiffEntropy P μ h) ?_ hk
  exact (diffEntropy_empty_tuple P μ (∅ : Finset ι).restrict).2.ge

end Cslib.Probability
