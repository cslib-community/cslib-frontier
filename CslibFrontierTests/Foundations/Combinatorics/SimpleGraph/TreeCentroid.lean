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
`SimpleGraph.subtreeSide`, `SimpleGraph.disjoint_subtreeSide`, and
`SimpleGraph.mem_bag_of_mem_treeSide_and_notMem`.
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

/-- `exists_subtree_centroid` on the 4-vertex star yields a centroid whose `subtreeSide`s at
every neighbor `u : Fin 4` have size at most `2`. -/
example :
    ∃ c ∈ (Finset.univ : Finset (Fin 4)),
      ∀ u : Fin 4, (parentTree star4Parent).Adj c u →
        (subtreeSide star4_isTree Finset.univ u c).card ≤ 2 := by
  have : Nonempty ↥((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := ⟨⟨0, Finset.mem_univ _⟩⟩
  have hconn :
      ((parentTree star4Parent).induce
        ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))).Connected := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ := star4_isTree.connected a.val b.val
    exact ⟨w.induce _ fun _ _ => Finset.mem_univ _⟩
  exact exists_subtree_centroid star4_isTree hconn

/-- Proper connected subtree `{0, 1, 2}` of the 4-vertex star: `exists_subtree_centroid` quantifies
over ALL tree neighbors `u` (including the outside leaf `3`), bounding every branch by `1`. -/
example :
    ∃ c ∈ ({0, 1, 2} : Finset (Fin 4)),
      ∀ u : Fin 4, (parentTree star4Parent).Adj c u →
        (subtreeSide star4_isTree {0, 1, 2} u c).card ≤ 1 := by
  have : Nonempty ↥(({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := ⟨⟨0, by decide⟩⟩
  have hconn :
      ((parentTree star4Parent).induce (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))).Connected := by
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
    have h01 : ((parentTree star4Parent).induce (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))).Adj
        ⟨0, by decide⟩ ⟨1, by decide⟩ := star4_adj_zero_one
    have h02 : ((parentTree star4Parent).induce (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))).Adj
        ⟨0, by decide⟩ ⟨2, by decide⟩ := star4_adj_zero_two
    have to0 : ∀ x : ↥(({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)),
        ((parentTree star4Parent).induce (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))).Reachable
          x ⟨0, by decide⟩ := by
      rintro ⟨x, hx⟩
      fin_cases x
      · exact Reachable.refl _
      · exact h01.symm.reachable
      · exact h02.symm.reachable
      · exact absurd hx (by decide)
    exact (to0 ⟨a, ha⟩).trans (to0 ⟨b, hb⟩).symm
  exact exists_subtree_centroid star4_isTree hconn

/-- Distinct neighbors `1 ≠ 2` of the star center `0` determine disjoint `subtreeSide`s not
containing `0`. -/
example :
    Disjoint (subtreeSide star4_isTree Finset.univ 1 0)
      (subtreeSide star4_isTree Finset.univ 2 0) ∧
    (1 : Fin 4) ∈ subtreeSide star4_isTree Finset.univ 1 0 ∧
    (0 : Fin 4) ∉ subtreeSide star4_isTree Finset.univ 1 0 :=
  ⟨disjoint_subtreeSide star4_isTree star4_adj_zero_one star4_adj_zero_two (by decide),
    self_mem_subtreeSide star4_isTree (Finset.mem_univ _) star4_adj_zero_one,
    notMem_subtreeSide_self star4_isTree star4_adj_zero_one⟩

/-- Running-intersection separator witness on a 4-bag tree decomposition of `K₂` over `star4Parent`:
a vertex present in leaf bags `1` and `2` lies in the separator bags `0` and `1` along edge `0 - 1`.
-/
private def k2StarDecomp : (⊤ : SimpleGraph (Fin 2)).TreeDecomposition (Fin 4) where
  tree := parentTree star4Parent
  isTree := star4_isTree
  bag _ := Finset.univ
  exists_mem_bag _ := ⟨0, Finset.mem_univ _⟩
  exists_adj_mem_bag _ _ _ := ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
  preconnected_bag v := fun ⟨a, _⟩ ⟨b, _⟩ => by
    obtain ⟨w⟩ := star4_isTree.connected a b
    exact ⟨w.induce {t | v ∈ (Finset.univ : Finset (Fin 2))} fun _ _ => Finset.mem_univ v⟩

example : (0 : Fin 2) ∈ k2StarDecomp.bag 0 ∧ (0 : Fin 2) ∈ k2StarDecomp.bag 1 := by
  have h1 : (1 : Fin 4) ∈ star4_isTree.treeSide 1 0 :=
    star4_isTree.self_mem_treeSide_of_adj star4_adj_zero_one.symm
  have h2 : (2 : Fin 4) ∉ star4_isTree.treeSide 1 0 :=
    Set.disjoint_left.mp
      (star4_isTree.disjoint_treeSide_of_adj star4_adj_zero_one star4_adj_zero_two (by decide)).symm
      (star4_isTree.self_mem_treeSide_of_adj star4_adj_zero_two.symm)
  exact mem_bag_of_mem_treeSide_and_notMem k2StarDecomp star4_adj_zero_one h1 h2
    (Finset.mem_univ _) (Finset.mem_univ _)

end CslibFrontierTests.Foundations.Combinatorics.TreeCentroid
