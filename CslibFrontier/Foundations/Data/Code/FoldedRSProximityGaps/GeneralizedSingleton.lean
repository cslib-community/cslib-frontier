/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import Mathlib.Algebra.CharP.Defs

import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.FoldedWronskian
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.HasseWronskian
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.IteratedShrinkage
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Polymatroid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Generalized Singleton Bounds for FRS and Multiplicity Codes

Weighted average-radius generalized Singleton bounds for multiplicative Folded Reed–Solomon (FRS)
codes and univariate multiplicity codes (`Cslib.Code.hasseJet`), deduced via a single factored
polymatroid-plus-nullity helper, together with an exact integer tightness construction for FRS
codes at `k = s + 1`.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.frs_weighted_generalized_singleton`: sharpened weighted
  average-radius generalized Singleton bound for multiplicative FRS codes.
* `Cslib.Code.FoldedRSProximityGaps.frs_generalized_singleton_tight`: exact integer tightness of
  the FRS generalized Singleton bound at `P.k = P.s + 1` for all `1 ≤ d ≤ min P.s P.D.card`.
* `Cslib.Code.FoldedRSProximityGaps.multiplicity_weighted_generalized_singleton`: sharpened
  weighted average-radius generalized Singleton bound for univariate multiplicity codes when
  `ringChar F = 0` or `k ≤ ringChar F`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial Finset Cslib.Code

/-! ### Factored Weighted Generalized Singleton Helper -/

/-- Generic weighted average-radius generalized Singleton bound for any additive block evaluation
family satisfying a Wronskian-type local-kernel nullity bound. -/
private theorem weighted_generalized_singleton_of_nullity_bound {F ι : Type*} [Field F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι]
    {s k : ℕ} (hs : 1 ≤ s)
    (ev : ι → F[X] → Fin s → F)
    (hev_sub : ∀ α f g, ev α (f - g) = ev α f - ev α g)
    (localKer : ι → (W : Submodule F F[X]) → Submodule F W)
    (hmem : ∀ (α : ι) (W : Submodule F F[X]) (w : W), w ∈ localKer α W ↔ ev α w.val = 0)
    (hnull : ∀ (U' : Submodule F F[X]), U' ≤ Polynomial.degreeLT F k →
      ∀ {u : ℕ}, Module.finrank F U' = u → 1 ≤ u → u ≤ k → u ≤ s →
        (s - u + 1) * ∑ α : ι, Module.finrank F (localKer α U') ≤ u * (k - u))
    (Lset : Finset F[X]) (hL : Lset.Nonempty)
    (hdeg : ∀ f ∈ Lset, f ∈ Polynomial.degreeLT F k) (hds : affDim F Lset ≤ s)
    (μ : ι → ℝ) (hμ : ∀ α, 0 ≤ μ α ∧ μ α ≤ 1) (w : ι → Fin s → F) :
    let agree : F[X] → Finset ι := fun f => Finset.univ.filter fun α => ev α f = w α
    ∑ f ∈ Lset, (∑ α ∈ agree f, μ α) ≤
      (∑ α ∈ Lset.biUnion agree, μ α) + ((Lset.card : ℝ) - 1) * MStar k s (affDim F Lset) := by
  classical
  intro agree
  obtain ⟨f0, hf0⟩ := hL
  let V : Submodule F F[X] := vectorSpan F (Lset : Set F[X])
  have hV_le : V ≤ Polynomial.degreeLT F k := vectorSpan_le_degreeLT Lset hdeg
  have hdegLT := degreeLT_finiteDimensional F k
  have : FiniteDimensional F (Polynomial.degreeLT F k) := hdegLT.left
  have : FiniteDimensional F V :=
    FiniteDimensional.of_injective (Submodule.inclusion hV_le) (Submodule.inclusion_injective hV_le)
  let d := affDim F Lset
  have hd_eq : Module.finrank F V = d := rfl
  have hdk : d ≤ k := (Submodule.finrank_mono hV_le).trans_eq hdegLT.right
  let shift : F[X] → V := fun f => if h : f - f0 ∈ V then ⟨f - f0, h⟩ else 0
  have hmem_shift : ∀ f ∈ Lset, f - f0 ∈ V := fun f hf => vsub_mem_vectorSpan F hf hf0
  have hshift_inj : Set.InjOn shift Lset := fun f1 hf1 f2 hf2 heq => by
    simp only [shift, hmem_shift f1 hf1, hmem_shift f2 hf2, ↓reduceDIte, Subtype.mk.injEq] at heq
    exact sub_left_inj.mp heq
  let Pset : Finset V := Lset.image shift
  have hPset_card : Pset.card = Lset.card := Finset.card_image_of_injOn hshift_inj
  have hPset_ne : Pset.Nonempty := ⟨shift f0, Finset.mem_image_of_mem shift hf0⟩
  let K : ι → Submodule F V := fun α => localKer α V
  let C : ι → Finset V := fun α => (Lset.filter fun f => α ∈ agree f).image shift
  have hC_card : ∀ α : ι, (C α).card = (Lset.filter fun f => α ∈ agree f).card := fun α =>
    Finset.card_image_of_injOn (hshift_inj.mono (Finset.filter_subset _ _))
  have hhb : IsHereditarilyBounded (Finset.univ : Finset ι) K μ (MStar k s d) :=
    isHereditarilyBounded_of_nullity_bound hs hdk hds V hV_le hd_eq localKer
      (fun α f => ev α f = 0) hmem hnull μ hμ
  have hcos : ∀ α ∈ (Finset.univ : Finset ι), ∃ x : V, ∀ y ∈ C α, y - x ∈ K α := fun α _ => by
    by_cases hne : (Lset.filter fun f => α ∈ agree f).Nonempty
    · obtain ⟨f1, hf1⟩ := hne
      obtain ⟨hf1L, hf1A⟩ := Finset.mem_filter.mp hf1
      refine ⟨shift f1, fun y hy => ?_⟩
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hfL, hfA⟩ := Finset.mem_filter.mp hf
      rw [hmem α V]
      have hval : (shift f - shift f1 : V).val = f - f1 := by
        simp only [shift, hmem_shift f hfL, hmem_shift f1 hf1L, ↓reduceDIte,
          AddSubgroupClass.coe_sub]
        abel
      rw [hval, hev_sub, (Finset.mem_filter.mp hfA).right,
        (Finset.mem_filter.mp hf1A).right, sub_self]
    · exact ⟨0, fun y hy => by
        obtain ⟨f, hf, _⟩ := Finset.mem_image.mp hy
        exact absurd ⟨f, hf⟩ hne⟩
  have hpoly := polymatroid_subspace_agreement Finset.univ K μ (MStar k s d) hhb
    Pset hPset_ne C (fun α _ => Finset.image_subset_image (Finset.filter_subset _ _)) hcos
  rw [hPset_card] at hpoly
  have hswap : ∑ f ∈ Lset, (∑ α ∈ agree f, μ α) = ∑ α : ι, μ α * ((C α).card : ℝ) := by
    calc ∑ f ∈ Lset, ∑ α ∈ agree f, μ α
        = ∑ f ∈ Lset, ∑ α : ι, if α ∈ agree f then μ α else 0 :=
          Finset.sum_congr rfl fun f _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ α : ι, ∑ f ∈ Lset, if α ∈ agree f then μ α else 0 := Finset.sum_comm
      _ = ∑ α : ι, μ α * ((C α).card : ℝ) :=
          Finset.sum_congr rfl fun α _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hC_card α, mul_comm]
  have hsplit : ∑ α : ι, μ α * ((C α).card : ℝ) =
      (∑ α ∈ Lset.biUnion agree, μ α) + ∑ α : ι, μ α * posSub (C α).card 1 := by
    have hbiU : ∑ α ∈ Lset.biUnion agree, μ α = ∑ α : ι, if (C α).Nonempty then μ α else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext α
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, C,
        Finset.image_nonempty]
      exact ⟨fun ⟨f, hf, hα⟩ => ⟨f, Finset.mem_filter.mpr ⟨hf, hα⟩⟩,
        fun ⟨f, hf⟩ => ⟨f, (Finset.mem_filter.mp hf).left, (Finset.mem_filter.mp hf).right⟩⟩
    rw [hbiU, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hne : (C α).Nonempty
    · have hpos : posSub (C α).card 1 = ((C α).card : ℝ) - 1 := by
        simpa only [Nat.cast_one] using posSub_eq_sub_of_ge hne.card_pos
      simp only [hne, ↓reduceIte, hpos]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne, posSub]
  rw [hswap, hsplit]
  linarith

/-! ### Main Theorems -/

/-- Sharpened weighted average-radius generalized Singleton bound for FRS codes. -/
theorem frs_weighted_generalized_singleton {F : Type*} [Field F] [DecidableEq F]
    (P : FRSParams F) (Lset : Finset F[X]) (hL : Lset.Nonempty)
    (hdeg : ∀ f ∈ Lset, f ∈ Polynomial.degreeLT F P.k) (hds : affDim F Lset ≤ P.s)
    (μ : P.D → ℝ) (hμ : ∀ α, 0 ≤ μ α ∧ μ α ≤ 1) (w : P.D → Fin P.s → F) :
    ∑ f ∈ Lset, frsWeightedAgr P μ w f ≤
      (∑ α ∈ Lset.biUnion (fun f => frsAgreeSet P w f), μ α) +
        ((Lset.card : ℝ) - 1) * MStar P.k P.s (affDim F Lset) :=
  weighted_generalized_singleton_of_nullity_bound P.hs
    (fun (α : P.D) f => frsEval P.s P.γ (α : F) f)
    (fun _ _ _ => by ext j; simp [frsEval])
    (fun (α : P.D) W => frsLocalKer P.s P.γ (α : F) W)
    (fun _ _ _ => Iff.rfl)
    (fun U' hU' _ hdim hu1 huk hus => folded_wronskian_nullity_bound P U' hU' hdim hu1 huk hus)
    Lset hL hdeg hds μ hμ w

/-- Exact integer tightness of `frs_weighted_generalized_singleton` at `k = s + 1` for all
`1 ≤ d ≤ min s |D|`. -/
theorem frs_generalized_singleton_tight {F : Type*} [Field F] [DecidableEq F]
    (P : FRSParams F) (hk : P.k = P.s + 1) {d : ℕ}
    (hd1 : 1 ≤ d) (hds : d ≤ P.s) (hdn : d ≤ P.D.card) :
    ∃ (w : P.D → Fin P.s → F) (Lset : Finset F[X]),
      Lset.card = d + 1 ∧ (∀ f ∈ Lset, f ∈ Polynomial.degreeLT F P.k) ∧
      affDim F Lset = d ∧
      ∑ f ∈ Lset, (frsAgreeSet P w f).card = P.D.card + d := by
  obtain ⟨α, v, -, hv_def, hv_lt, hv_monic, hv_deg, hv_li⟩ :=
    exists_tight_frs_polys P hk hd1 hds hdn
  let w : P.D → Fin P.s → F := fun _ _ => 0
  let Lset : Finset F[X] := insert 0 (Finset.univ.image v)
  have hv_inj : Function.Injective v := hv_li.injective
  have h0_not_mem : (0 : F[X]) ∉ Finset.univ.image v := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i hi => (hv_monic i).ne_zero hi
  have hLset_card : Lset.card = d + 1 := by
    rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injective _ hv_inj,
      Finset.card_univ, Fintype.card_fin]
  have hLset_deg : ∀ f ∈ Lset, f ∈ Polynomial.degreeLT F P.k := by
    intro f hf
    rw [Finset.mem_insert] at hf
    rcases hf with rfl | hf
    · exact Submodule.zero_mem _
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      exact hv_lt i
  have hspan_eq : vectorSpan F (Lset : Set F[X]) = Submodule.span F (Set.range v) := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro x ⟨f, hf, g, hg, rfl⟩
      have hmem_span : ∀ p ∈ Lset, p ∈ Submodule.span F (Set.range v) := by
        intro p hp
        rw [Finset.mem_insert] at hp
        rcases hp with rfl | hp
        · exact Submodule.zero_mem _
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
          exact Submodule.subset_span ⟨i, rfl⟩
      exact Submodule.sub_mem _ (hmem_span f hf) (hmem_span g hg)
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      have hsub : v i - 0 ∈ vectorSpan F (Lset : Set F[X]) :=
        vsub_mem_vectorSpan F
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ i)))
          (Finset.mem_insert_self 0 _)
      simpa using hsub
  have haff : affDim F Lset = d := by
    unfold affDim
    rw [hspan_eq, finrank_span_eq_card hv_li, Fintype.card_fin]
  have hagr0 : (frsAgreeSet P w 0).card = P.D.card := by
    have heq : frsAgreeSet P w 0 = Finset.univ := by
      ext β
      simp only [frsAgreeSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      funext j
      simp [frsEval, w]
    rw [heq, Finset.card_univ, Fintype.card_coe]
  have hagr_v : ∀ i : Fin d, frsAgreeSet P w (v i) = {α i} := by
    intro i
    ext β
    simp only [frsAgreeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hβ
      by_contra hne
      let pts : Finset F := ({α i, β} ×ˢ (Finset.univ : Finset (Fin P.s))).image
        fun p => P.γ ^ (p.snd : ℕ) * (p.fst : F)
      have hpts_card : pts.card = 2 * P.s := by
        rw [Finset.card_image_of_injective _ P.horb, Finset.card_product,
          Finset.card_pair (Ne.symm hne), Finset.card_univ, Fintype.card_fin]
      have hpts_sub : pts.val ⊆ (v i).roots := by
        intro x hx
        rw [Finset.mem_val] at hx
        obtain ⟨⟨γ0, j⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
        rw [Polynomial.mem_roots (hv_monic i).ne_zero, Polynomial.IsRoot.def]
        have hγ0 := (Finset.mem_product.mp hmem).left
        rw [Finset.mem_insert, Finset.mem_singleton] at hγ0
        rcases hγ0 with rfl | rfl
        · rw [hv_def i, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_range.mpr j.isLt) (by simp)
        · exact congrFun hβ j
      have hle : pts.card ≤ (v i).natDegree :=
        (Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hpts_sub)).trans
          (Polynomial.card_roots' (v i))
      rw [hpts_card, hv_deg i] at hle
      have := P.hs
      omega
    · rintro rfl
      ext j
      simp only [frsEval, w, hv_def i, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr j.isLt) (by simp)
  have hsum : ∑ f ∈ Lset, (frsAgreeSet P w f).card = P.D.card + d := by
    rw [Finset.sum_insert h0_not_mem, hagr0, Finset.sum_image fun _ _ _ _ h => hv_inj h]
    simp [hagr_v]
  exact ⟨w, Lset, hLset_card, hLset_deg, haff, hsum⟩

/-- Sharpened weighted average-radius generalized Singleton bound for univariate multiplicity
codes. -/
theorem multiplicity_weighted_generalized_singleton {F : Type*} [Field F] [DecidableEq F]
    {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hchar : ringChar F = 0 ∨ k ≤ ringChar F)
    (D : Finset F) (Lset : Finset F[X]) (hL : Lset.Nonempty)
    (hdeg : ∀ f ∈ Lset, f ∈ Polynomial.degreeLT F k) (hds : affDim F Lset ≤ s)
    (μ : D → ℝ) (hμ : ∀ α, 0 ≤ μ α ∧ μ α ≤ 1) (w : D → Fin s → F) :
    ∑ f ∈ Lset, (∑ α ∈ multAgreeSet s D w f, μ α) ≤
      (∑ α ∈ Lset.biUnion (fun f => multAgreeSet s D w f), μ α) +
        ((Lset.card : ℝ) - 1) * MStar k s (affDim F Lset) := by
  have _ := hk
  exact weighted_generalized_singleton_of_nullity_bound hs
    (fun (α : D) f => hasseJet s (α : F) f)
    (fun _ _ _ => by ext j; simp [hasseJet, map_sub])
    (fun (α : D) W => multLocalKer s (α : F) W)
    (fun _ _ _ => Iff.rfl)
    (fun U' hU' _ hdim hu1 huk hus =>
      hasse_wronskian_nullity_bound hchar D U' hU' hdim hu1 huk hus)
    Lset hL hdeg hds μ hμ w

end Cslib.Code.FoldedRSProximityGaps
