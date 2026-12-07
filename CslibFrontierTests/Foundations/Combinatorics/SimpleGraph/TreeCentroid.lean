/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeCentroid
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
import Mathlib.Data.Fin.VecNotation

set_option linter.privateModule false

/-!
# Tests for `CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeCentroid`

Concrete finite-tree witnesses for `SimpleGraph.exists_subtree_centroid`,
`SimpleGraph.subtreeSide`, `SimpleGraph.disjoint_subtreeSide`,
`SimpleGraph.mem_bag_of_mem_treeSide_and_notMem`, and `SimpleGraph.exists_treeDecomp_card_le`.
-/

open Finset SimpleGraph

namespace CslibFrontierTests.Foundations.Combinatorics.TreeCentroid

/-- Star tree on `Fin 4` centered at `0`, represented via `parentTree ![0, 0, 0, 0]`. -/
private def star4Parent : Fin 4 → Fin 4 := ![0, 0, 0, 0]

private theorem star4_isTree : (parentTree star4Parent).IsTree :=
  parentTree_isTree (p := star4Parent) (by decide)

private theorem star4_adj_zero_one : (parentTree star4Parent).Adj 0 1 :=
  (parentTree_adj_self (p := star4Parent) (i := 1) (by decide) (by decide)).symm

private theorem star4_adj_zero_two : (parentTree star4Parent).Adj 0 2 :=
  (parentTree_adj_self (p := star4Parent) (i := 2) (by decide) (by decide)).symm

/-- `exists_subtree_centroid` on the 4-vertex star yields a centroid whose `subtreeSide`s have
size at most `2`. -/
example :
    ∃ c ∈ (Finset.univ : Finset (Fin 4)),
      ∀ u ∈ (Finset.univ : Finset (Fin 4)),
        (parentTree star4Parent).Adj c u →
          (subtreeSide star4_isTree Finset.univ u c).card ≤ 2 :=
  exists_subtree_centroid star4_isTree Finset.univ_nonempty

/-- Distinct neighbors `1 ≠ 2` of the star center `0` determine disjoint nonempty `subtreeSide`s
not containing `0`. -/
example :
    Disjoint (subtreeSide star4_isTree Finset.univ 1 0)
      (subtreeSide star4_isTree Finset.univ 2 0) ∧
    (1 : Fin 4) ∈ subtreeSide star4_isTree Finset.univ 1 0 ∧
    (0 : Fin 4) ∉ subtreeSide star4_isTree Finset.univ 1 0 :=
  ⟨disjoint_subtreeSide star4_isTree star4_adj_zero_one star4_adj_zero_two (by decide),
    self_mem_subtreeSide star4_isTree (Finset.mem_univ _) star4_adj_zero_one,
    notMem_subtreeSide_self star4_isTree star4_adj_zero_one⟩

/-- A redundant 4-bag tree decomposition of the 2-vertex complete graph `⊤ : SimpleGraph (Fin 2)`
on `star4Parent` (all bags `Finset.univ`, width `1`) contracts via `exists_treeDecomp_card_le`
to at most `2 + 1 = 3` bags of width at most `1`. -/
private def redundantK2Decomp : (⊤ : SimpleGraph (Fin 2)).TreeDecomposition (Fin 4) where
  tree := parentTree star4Parent
  isTree := star4_isTree
  bag _ := Finset.univ
  exists_mem_bag _ := ⟨0, Finset.mem_univ _⟩
  exists_adj_mem_bag _ _ _ := ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
  preconnected_bag v := fun ⟨a, _⟩ ⟨b, _⟩ => by
    obtain ⟨w⟩ := star4_isTree.connected a b
    exact ⟨w.induce {t | v ∈ (Finset.univ : Finset (Fin 2))} fun _ _ => Finset.mem_univ v⟩

example :
    ∃ (m : ℕ) (D' : (⊤ : SimpleGraph (Fin 2)).TreeDecomposition (Fin m)),
      1 ≤ m ∧ m ≤ 3 ∧ D'.width ≤ redundantK2Decomp.width :=
  exists_treeDecomp_card_le redundantK2Decomp

/-- Running-intersection separator witness on `redundantK2Decomp`: a vertex present in leaf bags
`1` and `2` lies in the separator bags `0` and `1` along edge `0 - 1`. -/
example : (0 : Fin 2) ∈ redundantK2Decomp.bag 0 ∧ (0 : Fin 2) ∈ redundantK2Decomp.bag 1 := by
  have h1 : (1 : Fin 4) ∈ star4_isTree.treeSide 1 0 :=
    star4_isTree.self_mem_treeSide_of_adj star4_adj_zero_one.symm
  have h2 : (2 : Fin 4) ∉ star4_isTree.treeSide 1 0 :=
    Set.disjoint_left.mp
      (star4_isTree.disjoint_treeSide_of_adj star4_adj_zero_one star4_adj_zero_two (by decide)).symm
      (star4_isTree.self_mem_treeSide_of_adj star4_adj_zero_two.symm)
  exact mem_bag_of_mem_treeSide_and_notMem redundantK2Decomp star4_adj_zero_one h1 h2
    (Finset.mem_univ _) (Finset.mem_univ _)

end CslibFrontierTests.Foundations.Combinatorics.TreeCentroid
