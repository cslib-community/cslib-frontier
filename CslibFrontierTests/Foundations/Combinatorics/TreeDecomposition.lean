/-
Copyright (c) 2026 Samuel Schlesinger, Edward Lockhart, Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart, Anthropic, PBC, Aviv Bar Natan
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.BoundedDepth
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Inseparable
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.LinearMatchingWidth
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation

set_option linter.privateModule false

/-! # Tree decompositions and treewidth on small graphs

A concrete width-one rooted decomposition of the path on four vertices, checked by `decide`, and
the resulting treewidth; parent and bag data that violate connectivity and so form no rooted
decomposition; and the closed forms for complete graphs, cycles and edgeless graphs, together with
the characterization of forests by treewidth at most one. The empty vertex type has treewidth `0`,
and extended treewidth is `⊤` on the edgeless graph on `ℕ`.
-/

namespace Cslib.Tests.TreeDecomposition

open _root_.SimpleGraph

/-- The path `0 - 1 - 2 - 3` with bags `{0, 1}`, `{1, 2}`, `{2, 3}` along the node path
`0 - 1 - 2`. Every field is checked by `decide`. -/
def pathDecomposition : (pathGraph 4).RootedTreeDecomposition 2 where
  parent := ![0, 0, 1]
  parent_zero := by decide
  parent_lt := by decide
  bag := ![{0, 1}, {1, 2}, {2, 3}]
  exists_mem_bag := by decide
  exists_adj_mem_bag := by decide
  top_unique := by decide

example : pathDecomposition.width = 1 :=
  le_antisymm (pathDecomposition.width_le_iff.2 (by decide)) (by
    have h := pathDecomposition.card_bag_le 0
    have h2 : (pathDecomposition.bag 0).card = 2 := by decide
    omega)

/-- The path on four vertices has treewidth one. -/
example : (pathGraph 4).treewidth = 1 := by
  refine le_antisymm (treewidth_le_iff_exists_rooted.2
    ⟨2, pathDecomposition, pathDecomposition.width_le_iff.2 (by decide)⟩) ?_
  rw [Nat.one_le_iff_ne_zero, Ne, treewidth_eq_zero_iff]
  intro h
  have h01 : (pathGraph 4).Adj 0 1 := by decide
  rw [h] at h01
  exact h01

/-- Acyclicity of the path follows from its width-one decomposition. -/
example : (pathGraph 4).IsAcyclic :=
  treewidth_le_one_iff.1 (treewidth_le_iff_exists_rooted.2
    ⟨2, pathDecomposition, pathDecomposition.width_le_iff.2 (by decide)⟩)

/-- Vertex `0` occurs at nodes `0` and `2` but not at node `1` between them, so this data violates
connectivity and is not a rooted decomposition. -/
example : ¬∃ R : (⊥ : SimpleGraph (Fin 2)).RootedTreeDecomposition 2,
    R.parent = ![0, 0, 1] ∧ R.bag = ![{0}, {1}, {0}] := by
  rintro ⟨R, hp, hb⟩
  have h := R.top_unique 0 0 2
  rw [hp, hb] at h
  exact absurd (h (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- The complete graph on four vertices has treewidth three. -/
example : (⊤ : SimpleGraph (Fin 4)).treewidth = 3 := by
  rw [treewidth_top, Fintype.card_fin]

/-- The five-cycle has treewidth two, so it is not a forest. -/
example : (cycleGraph 5).treewidth = 2 := treewidth_cycleGraph 2

example : ¬(cycleGraph 5).IsAcyclic := fun h => by
  have h1 := treewidth_le_one_iff.2 h
  rw [treewidth_cycleGraph 2] at h1
  omega

/-- The edgeless graph has treewidth zero. -/
example : (⊥ : SimpleGraph (Fin 3)).treewidth = 0 := treewidth_bot

/-- The empty vertex type has treewidth zero, not `-1`. -/
example : (⊥ : SimpleGraph (Fin 0)).treewidth = 0 := treewidth_bot

/-- Extended treewidth is `⊤` on every infinite vertex type, even for the edgeless graph: it
records only that no decomposition with finitely many nodes exists. -/
example : (⊥ : SimpleGraph ℕ).etreewidth = ⊤ := etreewidth_eq_top_iff.2 inferInstance

end Cslib.Tests.TreeDecomposition

/-! ## Consolidated tests from `Combinatorics/SimpleGraph/TreeDecomposition/Inseparable.lean` -/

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

/-! ## Consolidated tests from `Combinatorics/SimpleGraph/TreeDecompositionBoundedDepth.lean` -/

/-!
# Tests for path decompositions, bounded-depth treewidth, and linear cut-matching width

* Concrete `PathDecomposition` of `pathGraph 4` (width `1`) and a negative witness violating the
  interval property.
* The infeasible boundaries (`Δ = 0` on `⊤ : SimpleGraph (Fin 3)` and infinite vertex types
  `⊤ : SimpleGraph ℕ`, `⊥ : SimpleGraph ℕ`): all four `ℕ∞`-valued bounded-width parameters equal
  `⊤`, contrasted with finite positive values at `Δ = 1`, `Δ = 3`, and the empty-graph boundary.
* Concrete full `d`-ary tree boundary at `Δ = 1` showing why Theorem 17 of
  [BhargavChenCurticapeanDwivedi2025] requires `2 ≤ Δ` (`tw_1(T_1) = 0 ≠ 1`, while
  `tw_0(T_1) = ⊤ ≥ d - 1`).
* Positive and negative `IsCutMatching` witnesses on `pathGraph 4` / `K₃` and a cross-module client
  feeding `exists_pathDecomposition_and_cutMatching` into `HasBoundedPathBagWidth`.
-/

namespace Cslib.Tests.TreeDecompositionBoundedDepth

open _root_.SimpleGraph Cslib.SimpleGraph Cslib.SimpleGraph.TreeDecomposition

/-! ### Path decompositions -/

/-- A width-`1`, length-`3` path decomposition of `pathGraph 4` with bags
`{0, 1}`, `{1, 2}`, `{2, 3}`. -/
def path4Decomp : PathDecomposition (pathGraph 4) 2 where
  bag := ![{0, 1}, {1, 2}, {2, 3}]
  exists_mem_bag := by decide
  exists_adj_mem_bag := by decide
  mem_bag_of_le := by decide

example : path4Decomp.width = 1 :=
  le_antisymm (path4Decomp.width_le_iff.2 (by decide)) (by
    have h := path4Decomp.card_bag_le 0
    have h2 : (path4Decomp.bag 0).card = 2 := by decide
    omega)

example : HasBoundedPathBagWidth (pathGraph 4) 3 2 :=
  hasBoundedPathBagWidth_iff.2
    ⟨2, path4Decomp, le_rfl, path4Decomp.maxBagSize_le_iff.2 (by decide)⟩

/-- Negative witness: vertex `0` lies in bags `0` and `2` but not in bag `1`, violating the
interval property. -/
example : ¬ ∃ P : PathDecomposition (⊥ : SimpleGraph (Fin 2)) 2,
    P.bag = ![{0}, {1}, {0}] := by
  rintro ⟨P, hbag⟩
  have h := P.mem_bag_of_le (v := (0 : Fin 2)) (a := (0 : Fin 3)) (b := 1) (c := 2)
    (by decide) (by decide)
  rw [hbag] at h
  exact absurd (h (by decide) (by decide)) (by decide)

/-! ### Boundaries at `Δ = 0`, infinite vertex types, and empty graphs -/

/-- At `Δ = 0`, no rooted tree decomposition exists, so `boundedBagWidth` and `boundedTreewidth`
on `K₃` equal `⊤` (and `⊤ + 1 = ⊤`). -/
example : boundedBagWidth (⊤ : SimpleGraph (Fin 3)) 0 = ⊤ ∧
    boundedTreewidth (⊤ : SimpleGraph (Fin 3)) 0 = ⊤ ∧
    boundedTreewidth (⊤ : SimpleGraph (Fin 3)) 0 + 1 =
      boundedBagWidth (⊤ : SimpleGraph (Fin 3)) 0 := by
  simp

/-- Likewise, at `Δ = 0`, `boundedPathBagWidth` and `boundedPathwidth` on `K₃` equal `⊤`. -/
example : boundedPathBagWidth (⊤ : SimpleGraph (Fin 3)) 0 = ⊤ ∧
    boundedPathwidth (⊤ : SimpleGraph (Fin 3)) 0 = ⊤ ∧
    boundedPathwidth (⊤ : SimpleGraph (Fin 3)) 0 + 1 =
      boundedPathBagWidth (⊤ : SimpleGraph (Fin 3)) 0 := by
  simp

/-- On an infinite vertex type `ℕ`, no finite-node finite-bag decomposition exists, so all four
bounded-width parameters equal `⊤` even at positive `Δ = 2` (both for the complete graph and for
the edgeless graph). -/
example : boundedBagWidth (⊤ : SimpleGraph ℕ) 2 = ⊤ ∧
    boundedTreewidth (⊤ : SimpleGraph ℕ) 2 = ⊤ ∧
    boundedPathBagWidth (⊥ : SimpleGraph ℕ) 2 = ⊤ ∧
    boundedPathwidth (⊥ : SimpleGraph ℕ) 2 = ⊤ := by
  refine ⟨boundedBagWidth_eq_top_iff.2 (Or.inr inferInstance),
    boundedTreewidth_eq_top_iff.2 (Or.inr inferInstance),
    boundedPathBagWidth_eq_top_iff.2 (Or.inr inferInstance),
    boundedPathwidth_eq_top_iff.2 (Or.inr inferInstance)⟩

/-- On an empty vertex type, `Δ = 1` yields `0` whereas `Δ = 0` yields `⊤`. -/
example : boundedBagWidth (⊥ : SimpleGraph Empty) 1 = 0 ∧
    boundedTreewidth (⊥ : SimpleGraph Empty) 1 = 0 ∧
    boundedBagWidth (⊥ : SimpleGraph Empty) 0 = ⊤ := by
  refine ⟨boundedBagWidth_of_isEmpty _ le_rfl, ?_, boundedBagWidth_zero _⟩
  rw [boundedTreewidth_one, Fintype.card_empty]
  rfl

/-- By contrast, at positive bound `Δ = 1`, `boundedBagWidth K₃ 1 = 3` and
`boundedTreewidth K₃ 1 = 2`, satisfying `tw_1(K₃) ≤ tw_0(K₃)` by height anti-monotonicity. -/
example : boundedBagWidth (⊤ : SimpleGraph (Fin 3)) 1 = 3 ∧
    boundedTreewidth (⊤ : SimpleGraph (Fin 3)) 1 = 2 ∧
    boundedTreewidth (⊤ : SimpleGraph (Fin 3)) 1 ≤
      boundedTreewidth (⊤ : SimpleGraph (Fin 3)) 0 := by
  refine ⟨?_, ?_, boundedTreewidth_anti (Nat.zero_le 1)⟩
  · rw [boundedBagWidth_one, Fintype.card_fin]
    rfl
  · rw [boundedTreewidth_one, Fintype.card_fin]
    rfl

/-- Concrete finite witness at `Δ = 3`: `pathGraph 4` has `boundedTreewidth (pathGraph 4) 3 = 1`. -/
example : boundedTreewidth (pathGraph 4) 3 = 1 := by
  refine le_antisymm ?_ ?_
  · exact boundedTreewidth_le_iff.2
      (HasBoundedPathBagWidth.hasBoundedBagWidth <|
        hasBoundedPathBagWidth_iff.2
          ⟨2, path4Decomp, le_rfl, path4Decomp.maxBagSize_le_iff.2 (by decide)⟩)
  · exact one_le_boundedTreewidth_of_adj (u := (0 : Fin 4)) (v := 1) (by decide) 3

/-- Concrete finite witness for `boundedTreewidth_fullDaryTree` at `d = 3`, `Δ = 2`. -/
example : boundedTreewidth (fullDaryTree 3 2) 2 = 1 ∧
    (2 : ℕ∞) ≤ boundedTreewidth (fullDaryTree 3 2) 1 :=
  boundedTreewidth_fullDaryTree (by decide) (by decide)

/-! ### Full `d`-ary tree boundary at `Δ = 1` -/

/-- At `Δ = 1`, `fullDaryTree 3 1` is a single isolated vertex: `tw_1(T_1) = 0 ≠ 1` (witnessing
why `boundedTreewidth_fullDaryTree` requires `2 ≤ Δ`), while `tw_0(T_1) = ⊤ ≥ 3 - 1`. -/
example : boundedTreewidth (fullDaryTree 3 1) 1 = 0 ∧
    boundedTreewidth (fullDaryTree 3 1) 0 = ⊤ := by
  refine ⟨?_, boundedTreewidth_zero _⟩
  rw [boundedTreewidth_one, card_daryVert]
  decide

/-! ### Cut matchings and linear matching width -/

/-- Across prefix cut `t = 2` of `pathGraph 4` in identity order, `{(1, 2)}` is a valid cut
matching. -/
example : IsCutMatching (pathGraph 4) (Equiv.refl (Fin 4)) 2 {(1, 2)} where
  mem_edge_crossing := by decide
  fst_inj := by decide
  snd_inj := by decide

/-- Negative witness: two edges sharing right endpoint `2` fail `IsCutMatching` injectivity. -/
example : ¬ IsCutMatching (⊤ : SimpleGraph (Fin 3)) (Equiv.refl (Fin 3)) 2 {(0, 2), (1, 2)} := by
  intro hM
  have heq := hM.snd_inj (0, 2) (by decide) (1, 2) (by decide) rfl
  exact absurd heq (by decide)

example : ∃ (t : ℕ) (_ : t ≤ 4) (M : Finset (Fin 4 × Fin 4)),
    IsCutMatching (pathGraph 4) (Equiv.refl (Fin 4)) t M ∧
    ∃ (m : ℕ) (P : PathDecomposition (pathGraph 4) m),
      P.width ≤ 2 * M.card ∧ HasBoundedPathBagWidth (pathGraph 4) (m + 1) (2 * M.card + 1) := by
  obtain ⟨t, ht, M, hM, m, P, hP⟩ :=
    exists_pathDecomposition_and_cutMatching (pathGraph 4) (Equiv.refl (Fin 4))
  refine ⟨t, ht, M, hM, m, P, hP, hasBoundedPathBagWidth_iff.2 ⟨m, P, le_rfl, ?_⟩⟩
  rw [← P.width_add_one_eq_maxBagSize]
  omega

end Cslib.Tests.TreeDecompositionBoundedDepth
