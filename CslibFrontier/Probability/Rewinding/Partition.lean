/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Analysis.Real.Sqrt

import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith

/-!
# Partition rewinding inequality for discrete distributions

Given a discrete distribution `ν` and a bad event `Bad` covered by a fallback event `B0`, an
intra-run event `Intra`, and finitely many classes `A i`, suppose `Pr[B0] ≤ ε` and
`Pr[B0] + Pr[A i] ≤ ε` for every `i`, while a two-sample event `GoodPair` contains `Intra × univ`
and every cross-pair `A i × A j` (`i ≠ j`). Then two independent samples from `ν` satisfy

`Pr[Bad] ≤ ε + √(2 * Pr[(x, y) ∈ GoodPair])` (`pmf_rewinding_partition_le_sqrt`),

with no disjointness hypothesis on `Intra` or the classes `A i`, and no dependence on `|ι|`.

The proof orders `ι` via `Fintype.equivFin ι` and replaces `A` by its disjointification
`A' k := A (e.symm k) \ (Intra ∪ ⋃ (m : Fin n) (_ : m < k), A (e.symm m))`, which preserves the
cover, individual bounds, and cross-pair inclusion while making `Intra` and the `A' k` pairwise
disjoint. A quadratic inequality (`rewinding_real_algebra`) then turns the sum of cross-products
`P^2 - ∑ p_k^2` into the `√(2 * c)` bound.

## Main results

* `Cslib.Probability.Rewinding.pmf_rewinding_partition_le_sqrt`:
  `Pr[Bad] ≤ ε + √(2 * Pr[(x, y) ∈ GoodPair])` for a finite-class cover under two independent draws.
-/

@[expose] public section

namespace Cslib.Probability.Rewinding

open MeasureTheory Probability.PMF
open scoped BigOperators ENNReal

private lemma rewinding_real_algebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    {pBad p0 pIntra c ε : ℝ} {pA : ι → ℝ} (hpIntra0 : 0 ≤ pIntra) (hpIntra1 : pIntra ≤ 1)
    (hpA0 : ∀ i, 0 ≤ pA i) (hbad : pBad ≤ p0 + pIntra + ∑ i, pA i) (hB0 : p0 ≤ ε)
    (hBA : ∀ i, p0 + pA i ≤ ε)
    (hc : pIntra + ∑ i, ∑ j ∈ Finset.univ.erase i, pA i * pA j ≤ c) :
    pBad ≤ ε + Real.sqrt (2 * c) := by
  set P : ℝ := ∑ i, pA i
  have hcross : ∑ i, ∑ j ∈ Finset.univ.erase i, pA i * pA j = P ^ 2 - ∑ i, pA i ^ 2 := by
    simp only [P, sq, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsq : ∑ i, pA i ^ 2 ≤ (ε - p0) * P := (Finset.mul_sum Finset.univ pA (ε - p0)).symm ▸
    Finset.sum_le_sum fun i _ => by nlinarith [hBA i, hpA0 i]
  have hnn : 0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, pA i * pA j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hpA0 i) (hpA0 j)
  have hd2 : max 0 (p0 + P - ε) ^ 2 ≤ c - pIntra := by
    rcases max_cases (0 : ℝ) (p0 + P - ε) with ⟨hd, _⟩ | ⟨hd, _⟩ <;>
      rw [hd] <;> nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => hpA0 i]
  linarith [le_max_right (0 : ℝ) (p0 + P - ε),
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (pIntra - max 0 (p0 + P - ε))] :
      (pIntra + max 0 (p0 + P - ε)) ^ 2 ≤ 2 * c)]

/-- **Two-run partition rewinding inequality**: for any distribution `ν`, if `Bad` is covered by a
fallback event `B0`, an intra-run event `Intra`, and finitely many classes `A i`, with
`Pr[B0] ≤ ε` and `Pr[B0] + Pr[A i] ≤ ε` for every `i`, and `GoodPair` contains `Intra × Set.univ`
and every cross-pair `A i × A j` (`i ≠ j`), then `Pr[Bad] ≤ ε + √(2 * Pr[(x, y) ∈ GoodPair])` over
two independent samples from `ν`. -/
theorem pmf_rewinding_partition_le_sqrt {β ι : Type*} [Finite ι]
    (ν : PMF β) (Bad B0 Intra : Set β) (A : ι → Set β) (GoodPair : Set (β × β)) {ε : ℝ}
    (hcover : Bad ⊆ B0 ∪ Intra ∪ ⋃ i, A i) (hB0 : (ν.toOuterMeasure B0).toReal ≤ ε)
    (hBA : ∀ i, (ν.toOuterMeasure B0).toReal + (ν.toOuterMeasure (A i)).toReal ≤ ε)
    (hpair_intra : ∀ x ∈ Intra, ∀ y, (x, y) ∈ GoodPair)
    (hpair_cross : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, (x, y) ∈ GoodPair) :
    (ν.toOuterMeasure Bad).toReal ≤
      ε + Real.sqrt (2 *
        ((ν.bind fun x => ν.map fun y => (x, y)).toOuterMeasure GoodPair).toReal) := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  let e := Fintype.equivFin ι
  let A' : Fin (Fintype.card ι) → Set β := fun k =>
    A (e.symm k) \ (Intra ∪ ⋃ (m : Fin (Fintype.card ι)) (_ : m < k), A (e.symm m))
  have hdisj_A' : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (A' k₁) (A' k₂) := fun k₁ k₂ hne =>
    Set.disjoint_left.mpr fun x h₁ h₂ => (lt_or_gt_of_ne hne).elim
      (fun hlt => h₂.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨k₁, hlt, h₁.1⟩)))
      (fun hgt => h₁.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨k₂, hgt, h₂.1⟩)))
  have hcover' : Bad ⊆ B0 ∪ Intra ∪ ⋃ k, A' k := fun x hx =>
    (hcover hx).elim Or.inl fun hU => by
      by_cases hI : x ∈ Intra
      · exact Or.inl (Or.inr hI)
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hU
        let S := Finset.univ.filter fun k => x ∈ A (e.symm k)
        have hS : S.Nonempty := ⟨e i, by simp [S, hi]⟩
        refine Or.inr (Set.mem_iUnion.mpr ⟨S.min' hS, (Finset.mem_filter.mp (S.min'_mem hS)).2, ?_⟩)
        rintro (hxI | hlt)
        · exact hI hxI
        · obtain ⟨m, hm, hxm⟩ := Set.mem_iUnion₂.mp hlt
          exact not_le_of_gt hm (S.min'_le m (by simp [S, hxm]))
  let μ₂ := ν.bind fun x => ν.map fun y => (x, y)
  have hbad : (ν.toOuterMeasure Bad).toReal ≤
      (ν.toOuterMeasure B0).toReal + (ν.toOuterMeasure Intra).toReal +
        ∑ k, (ν.toOuterMeasure (A' k)).toReal := by
    ennreal_to_real using
      ((measure_mono (μ := ν.toOuterMeasure) hcover').trans (measure_union_le _ _)).trans <|
        add_le_add (measure_union_le _ _) (by simpa using measure_biUnion_finset_le Finset.univ A')
  have hcE : ν.toOuterMeasure Intra +
      ∑ k, ∑ m ∈ Finset.univ.erase k, ν.toOuterMeasure (A' k) * ν.toOuterMeasure (A' m) ≤
      μ₂.toOuterMeasure GoodPair := by
    refine le_trans ?_ (measure_mono (s := Intra ×ˢ Set.univ ∪
        ⋃ k ∈ Finset.univ, ⋃ m ∈ Finset.univ.erase k, A' k ×ˢ A' m) ?_)
    · rw [toOuterMeasure_union_of_disjoint _ (by
        simp only [Set.disjoint_iUnion₂_right]
        exact fun k _ _ _ => Set.disjoint_prod.mpr
          (Or.inl (Set.disjoint_left.mpr fun _ hx hA => hA.2 (Or.inl hx))))]
      refine add_le_add (by
        rw [toOuterMeasure_bind_pair_prod,
          (ν.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _), mul_one]) ?_
      rw [toOuterMeasure_biUnion_finset μ₂ _ fun k₁ _ k₂ _ hne => by
        simp only [Set.disjoint_iUnion₂_left, Set.disjoint_iUnion₂_right]
        exact fun _ _ _ _ => Set.disjoint_prod.mpr (Or.inl (hdisj_A' k₁ k₂ hne))]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [toOuterMeasure_biUnion_finset μ₂ _ fun m₁ _ m₂ _ hne =>
        Set.disjoint_prod.mpr (Or.inr (hdisj_A' m₁ m₂ hne))]
      exact Finset.sum_le_sum fun m _ => le_of_eq (toOuterMeasure_bind_pair_prod ..).symm
    · rintro ⟨x, y⟩ (⟨hx, _⟩ | h)
      · exact hpair_intra x hx y
      · simp only [Set.mem_iUnion, Finset.mem_univ, Finset.mem_erase, Set.mem_prod] at h
        obtain ⟨k, _, m, ⟨hne, _⟩, hx, hy⟩ := h
        exact hpair_cross (e.symm k) (e.symm m) (e.symm.injective.ne hne.symm) x hx.1 y hy.1
  exact rewinding_real_algebra ENNReal.toReal_nonneg (toOuterMeasure_toReal_le_one _ _)
    (fun _ => ENNReal.toReal_nonneg) hbad hB0
    (fun k => (add_le_add le_rfl (toOuterMeasure_toReal_mono ν Set.sdiff_subset)).trans
      (hBA (e.symm k)))
    (by ennreal_to_real using hcE)

end Cslib.Probability.Rewinding
