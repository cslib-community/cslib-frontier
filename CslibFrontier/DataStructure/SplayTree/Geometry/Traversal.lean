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
initial tree `t : BinaryTree (Fin n)`. It also defines `IsPath` for path-shaped binary trees.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.IsPath`: every node of a binary tree has at most one
  nonempty child.
* `Cslib.DataStructure.SplayTree.Geometry.pattern231`: the permutation pattern `(2, 3, 1)` on
  `Fin 3` (`0 ↦ 1`, `1 ↦ 2`, `2 ↦ 0`).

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

/-- Every node of a binary tree has at most one nonempty child. -/
@[expose] def IsPath {α : Type*} : BinaryTree α → Prop
  | .nil => True
  | .node _ l r => (l = .nil ∨ r = .nil) ∧ IsPath l ∧ IsPath r

/-- The permutation pattern `231` on `Fin 3`, mapping `0 ↦ 1`, `1 ↦ 2`, and `2 ↦ 0`. -/
@[expose] def pattern231 : Equiv.Perm (Fin 3) :=
  (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2)

/-- List-level `231`-avoidance implies `pattern231`-avoidance on `initialGrid`. -/
private theorem avoidsPermutation231_of_avoids231 {n : ℕ} {xs : List (Fin n)} (h : Avoids231 xs) :
    AvoidsPermutation pattern231 (initialGrid xs) := by
  rintro ⟨rows, cols, hr, hc, hm⟩
  have each (a : Fin 3) : ∃ i : Fin xs.length,
      rows a = ((i.val + 1 : ℕ) : ℤ) ∧ cols (pattern231 a) = xs[i] := by
    obtain ⟨i, hi, eq⟩ := mem_initialGrid_iff.mp (hm a)
    exact ⟨⟨i, hi⟩, congrArg Prod.snd eq, congrArg Prod.fst eq⟩
  choose t ht hcol using each
  have htime : StrictMono t := fun a b hab => by
    have lt := hr hab
    rw [ht, ht] at lt
    change (t a).val < (t b).val
    omega
  have comparable (a b : Fin 3) (hab : pattern231 a < pattern231 b) : xs[t a] < xs[t b] := by
    simpa only [← hcol] using hc hab
  exact h (t 0).isLt (t 1).isLt (t 2).isLt (htime (by decide)) (htime (by decide))
    ⟨comparable 2 0 (by decide), comparable 0 1 (by decide)⟩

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
  obtain ⟨C, h⟩ := exists_greedy_linear_cost_of_avoidsPermutation 3
  refine ⟨C, fun {n} t u hu hfull => ?_⟩
  have hlen : (preorder u).length = n := by
    rw [length_preorder, ← card_elements hu, hfull, Finset.card_univ, Fintype.card_fin]
  simpa only [hlen] using
    (h pattern231).2 n t (preorder u) hlen (avoidsPermutation231_preorder hu)

end Cslib.DataStructure.SplayTree.Geometry
