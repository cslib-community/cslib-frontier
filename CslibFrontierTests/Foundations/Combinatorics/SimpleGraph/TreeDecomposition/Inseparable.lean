/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Inseparable
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for treewidth inseparability and weighted tree centroids

Concrete finite-graph witnesses exercising `SimpleGraph.induceComp`, `SimpleGraph.IsInseparable`,
`SimpleGraph.exists_isInseparable_of_lt_treewidth`, and `SimpleGraph.exists_weighted_tree_centroid`.
-/

namespace CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Inseparable

/-- On the empty graph on `Fin 4`, `Finset.univ` is not `1`-inseparable. -/
example : ¬ (⊥ : SimpleGraph (Fin 4)).IsInseparable 1 Finset.univ := by
  rintro ⟨-, h⟩
  obtain ⟨v, hv, hvbig⟩ := h ∅ (by simp)
  have hsub : SimpleGraph.induceComp (⊥ : SimpleGraph (Fin 4)) (Finset.univ \ ∅) v ⊆ {v} := by
    intro w hw
    obtain ⟨_, ⟨p⟩⟩ := (SimpleGraph.mem_induceComp hv).1 hw
    cases p with
    | nil => exact Finset.mem_singleton_self v
    | cons hadj _ => exact False.elim hadj
  have hle : (SimpleGraph.induceComp (⊥ : SimpleGraph (Fin 4)) (Finset.univ \ ∅) v ∩
      Finset.univ).card ≤ 1 := by
    rw [Finset.inter_univ]
    exact (Finset.card_le_card hsub).trans (by simp)
  omega

/-- Concrete `K₆` witness (`tw = 5 > 4`): `exists_isInseparable_of_lt_treewidth` yields a
`1`-inseparable set of size `4` in `⊤ : SimpleGraph (Fin 6)`. -/
example : ∃ W : Finset (Fin 6), (⊤ : SimpleGraph (Fin 6)).IsInseparable 1 W := by
  have htw : 4 < (⊤ : SimpleGraph (Fin 6)).treewidth := by
    rw [SimpleGraph.treewidth_top]
    decide
  exact SimpleGraph.exists_isInseparable_of_lt_treewidth (k := 1) htw

/-- Concrete `K₄` positive witness: `Finset.univ` is `1`-inseparable in
`⊤ : SimpleGraph (Fin 4)`. -/
example : (⊤ : SimpleGraph (Fin 4)).IsInseparable 1 Finset.univ := by
  refine ⟨by decide, fun S hS => ?_⟩
  have hcard : 3 ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ \ S).card)
  refine ⟨v, hv, ?_⟩
  have hsub : Finset.univ \ S ⊆
      SimpleGraph.induceComp (⊤ : SimpleGraph (Fin 4)) (Finset.univ \ S) v := by
    intro w hw
    rw [SimpleGraph.mem_induceComp hv]
    refine ⟨hw, ?_⟩
    by_cases hvw : v = w
    · subst hvw; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable hvw
  rw [Finset.inter_univ]
  exact lt_of_lt_of_le (by omega) (Finset.card_le_card hsub)

open scoped Classical in
/-- Weighted tree centroid witness on the 3-vertex path `0 - 1 - 2` with asymmetric weights
`![1, 0, 2]`: `exists_weighted_tree_centroid` yields a centroid, and because vertex `2` carries
weight `2 > 3 / 2`, vertex `2` satisfies the centroid bound and is the unique centroid. -/
example :
    let p : Fin 3 → Fin 3 := ![0, 0, 1]
    let T : SimpleGraph (Fin 3) := SimpleGraph.parentGraph p
    have hT : T.IsTree :=
      SimpleGraph.parentGraph_isTree_of_rank (r := (0 : Fin 3)) (rk := Fin.val) rfl (by decide)
    (∀ u : Fin 3, T.Adj 2 u →
      2 * (∑ x ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide u 2),
        (![1, 0, 2] : Fin 3 → ℕ) x) ≤ ∑ x : Fin 3, (![1, 0, 2] : Fin 3 → ℕ) x) ∧
    (∀ c : Fin 3,
      (∀ u : Fin 3, T.Adj c u →
        2 * (∑ x ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide u c),
          (![1, 0, 2] : Fin 3 → ℕ) x) ≤ ∑ x : Fin 3, (![1, 0, 2] : Fin 3 → ℕ) x) →
      c = 2) := by
  intro p T hT
  have hsum_tot : ∑ x : Fin 3, (![1, 0, 2] : Fin 3 → ℕ) x = 3 := by decide
  have hadj01 : T.Adj 0 1 :=
    (SimpleGraph.parentGraph_adj_of_rank (r := (0 : Fin 3)) (rk := Fin.val) rfl (by decide)).2
      (Or.inr ⟨by decide, rfl⟩)
  have hadj12 : T.Adj 1 2 :=
    (SimpleGraph.parentGraph_adj_of_rank (r := (0 : Fin 3)) (rk := Fin.val) rfl (by decide)).2
      (Or.inr ⟨by decide, rfl⟩)
  have huniq : ∀ c : Fin 3,
      (∀ u : Fin 3, T.Adj c u →
        2 * (∑ x ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide u c),
          (![1, 0, 2] : Fin 3 → ℕ) x) ≤ ∑ x : Fin 3, (![1, 0, 2] : Fin 3 → ℕ) x) →
      c = 2 := by
    intro c hc
    fin_cases c
    · have h : 2 * (∑ x ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide 1 0),
          (![1, 0, 2] : Fin 3 → ℕ) x) ≤ ∑ x : Fin 3, (![1, 0, 2] : Fin 3 → ℕ) x := hc 1 hadj01
      have h2 : (2 : Fin 3) ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide 1 0) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hT.treeSide_ssubset_of_adj hadj01.symm hadj12 (by decide)).subset
            (hT.self_mem_treeSide_of_adj hadj12.symm)⟩
      have hle : (![1, 0, 2] : Fin 3 → ℕ) 2 ≤
          ∑ x ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide 1 0), (![1, 0, 2] : Fin 3 → ℕ) x :=
        Finset.single_le_sum (f := (![1, 0, 2] : Fin 3 → ℕ)) (fun _ _ => Nat.zero_le _) h2
      have hv2 : (![1, 0, 2] : Fin 3 → ℕ) 2 = 2 := rfl
      omega
    · have h : 2 * (∑ x ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide 2 1),
          (![1, 0, 2] : Fin 3 → ℕ) x) ≤ ∑ x : Fin 3, (![1, 0, 2] : Fin 3 → ℕ) x := hc 2 hadj12
      have h2 : (2 : Fin 3) ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide 2 1) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hT.self_mem_treeSide_of_adj hadj12.symm⟩
      have hle : (![1, 0, 2] : Fin 3 → ℕ) 2 ≤
          ∑ x ∈ Finset.univ.filter (fun x => x ∈ hT.treeSide 2 1), (![1, 0, 2] : Fin 3 → ℕ) x :=
        Finset.single_le_sum (f := (![1, 0, 2] : Fin 3 → ℕ)) (fun _ _ => Nat.zero_le _) h2
      have hv2 : (![1, 0, 2] : Fin 3 → ℕ) 2 = 2 := rfl
      omega
    · rfl
  obtain ⟨c, hc⟩ := SimpleGraph.exists_weighted_tree_centroid hT ![1, 0, 2]
  exact ⟨huniq c hc ▸ hc, huniq⟩

end CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Inseparable
