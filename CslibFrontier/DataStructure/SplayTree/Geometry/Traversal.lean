/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SearchTree.Traversal
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid
public import CslibFrontier.DataStructure.SplayTree.Geometry.InitialTree
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.Basic
import CslibFrontier.DataStructure.SplayTree.Geometry.PatternLinear

/-!
# Linear Geometric Greedy bound on BST preorder traversals

This module bridges `SearchTree.Avoids231` and `SearchTree.Ordered.avoids231_preorder` to
`PermutationPattern.AvoidsPermutation pattern231 (initialGrid (SearchTree.preorder u))`, and
derives the uniform `O(n)` bound `exists_greedy_traversal_linear` for ordinary Geometric Greedy
on the preorder traversal of any full `Ordered` BST `u : BinaryTree (Fin n)`, starting from any
initial tree `t : BinaryTree (Fin n)`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.avoidsPermutation231_preorder`: every `Ordered` BST
  has a `pattern231`-avoiding preorder traversal.
* `Cslib.DataStructure.SplayTree.Geometry.exists_greedy_traversal_linear`: uniform `O(n)`
  positive-row Greedy bound on full `Ordered` BST preorder traversals from arbitrary initial trees.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.DataStructure.SearchTree
open Cslib.PermutationPattern

/-- List-level `231`-avoidance implies `pattern231`-avoidance on `initialGrid`. -/
private theorem avoidsPermutation231_of_avoids231 {n : ℕ} {xs : List (Fin n)} (h : Avoids231 xs) :
    AvoidsPermutation pattern231 (initialGrid xs) := by
  rw [avoidsPermutation_initialGrid_iff]
  rintro ⟨t, key, htime, hkey, hmem⟩
  obtain ⟨h0, hk0⟩ := List.getElem?_eq_some_iff.mp (hmem 0)
  obtain ⟨h1, hk1⟩ := List.getElem?_eq_some_iff.mp (hmem 1)
  obtain ⟨h2, hk2⟩ := List.getElem?_eq_some_iff.mp (hmem 2)
  refine h h0 h1 h2 (htime (by decide)) (htime (by decide)) ⟨?_, ?_⟩
  · simpa only [hk2, hk0] using hkey (by decide : pattern231 2 < pattern231 0)
  · simpa only [hk0, hk1] using hkey (by decide : pattern231 0 < pattern231 1)

/-- Every preorder traversal of an `Ordered` BST avoids `pattern231` on `initialGrid`. -/
theorem avoidsPermutation231_preorder {n : ℕ} {u : BinaryTree (Fin n)} (hu : Ordered u) :
    AvoidsPermutation pattern231 (initialGrid (preorder u)) :=
  avoidsPermutation231_of_avoids231 hu.avoids231_preorder

/-- One uniform constant bounds positive-row Geometric Greedy touches on the preorder traversal
of any full `Ordered` BST `u : BinaryTree (Fin n)`, starting from any initial tree `t`. -/
theorem exists_greedy_traversal_linear :
    ∃ C : ℕ, ∀ {n : ℕ} (t u : BinaryTree (Fin n)),
      Ordered u → elements u = Finset.univ →
      positiveRowCostFrom (initialHeights t) (preorder u) ≤ C * n := by
  obtain ⟨C, h⟩ := exists_positiveRowCostFrom_le_mul_length_of_avoidsPermutation 3
  refine ⟨C, fun {n} t u hu hfull => ?_⟩
  have hlen : (preorder u).length = n := by
    rw [length_preorder, ← card_elements hu, hfull, Finset.card_univ, Fintype.card_fin]
  simpa only [hlen] using h pattern231 n (initialStack t) (initialHeights t)
    (represents_initialStack t) (initialStack_historyBelow_one t)
    (preorder u) hlen (avoidsPermutation231_preorder hu)

end Cslib.DataStructure.SplayTree.Geometry
