/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SearchTree.Cost
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise

/-!
# Inorder, preorder, and depth for binary search trees

This module extends `Cslib.DataStructure.SearchTree` with inorder and preorder traversals of
`BinaryTree α`, the root-zero search depth `depth t x = searchVisits x t - 1`, and `pattern231`
avoidance (`AvoidsListPattern pattern231`) for BST preorder traversals. It stays in a separate
topic module so clients that only use `SearchTree.Basic` do not inherit list-traversal
dependencies.

## Main definitions

* `Cslib.DataStructure.SearchTree.inorder`: symmetric left-root-right traversal.
* `Cslib.DataStructure.SearchTree.preorder`: root-left-right traversal.
* `Cslib.DataStructure.SearchTree.depth`: zero-based root-to-key search depth reusing
  `SearchTree.searchVisits`.

## Main results

* `Cslib.DataStructure.SearchTree.inorder_map`, `Cslib.DataStructure.SearchTree.mem_inorder_node`:
  mapping and node-membership lemmas for `inorder`.
* `Cslib.DataStructure.SearchTree.ordered_iff_pairwise_inorder`: `Ordered t` holds iff
  `(inorder t).Pairwise (· < ·)`.
* `Cslib.DataStructure.SearchTree.preorder_perm_inorder`: `preorder t` is a permutation of
  `inorder t`.
* `Cslib.DataStructure.SearchTree.Ordered.avoids231_preorder`: every preorder traversal of an
  `Ordered` binary search tree satisfies `AvoidsListPattern pattern231`.
-/

public section

namespace Cslib.DataStructure.SearchTree

/-! ### Inorder and preorder traversals -/

section Traversals

variable {α : Type*}

/-- Symmetric (left, root, right) traversal of a binary tree. -/
@[expose] def inorder : BinaryTree α → List α
  | .nil => []
  | .node key left right => inorder left ++ key :: inorder right

@[simp] theorem inorder_nil : inorder (.nil : BinaryTree α) = [] := rfl

@[simp] theorem inorder_node (key : α) (left right : BinaryTree α) :
    inorder (.node key left right) = inorder left ++ key :: inorder right := rfl

/-- `inorder t` contains exactly `t.numNodes` entries. -/
@[simp] theorem length_inorder (t : BinaryTree α) : (inorder t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node _ left right ihL ihR =>
    simp only [inorder, List.length_append, List.length_cons, ihL, ihR, BinaryTree.numNodes]
    omega

/-- Preorder (root, left, right) traversal of a binary tree. -/
@[expose] def preorder : BinaryTree α → List α
  | .nil => []
  | .node key left right => key :: (preorder left ++ preorder right)

@[simp] theorem preorder_nil : preorder (.nil : BinaryTree α) = [] := rfl

@[simp] theorem preorder_node (key : α) (left right : BinaryTree α) :
    preorder (.node key left right) = key :: (preorder left ++ preorder right) := rfl

/-- `preorder t` is a permutation of `inorder t`. -/
theorem preorder_perm_inorder (t : BinaryTree α) : (preorder t).Perm (inorder t) := by
  induction t with
  | nil => simp
  | node key left right ihL ihR =>
    exact (List.Perm.cons key (ihL.append ihR)).trans List.perm_middle.symm

/-- Membership in `preorder t` agrees with membership in `inorder t`. -/
theorem mem_preorder_iff {x : α} {t : BinaryTree α} : x ∈ preorder t ↔ x ∈ inorder t :=
  (preorder_perm_inorder t).mem_iff

/-- Mapping a function over a tree commutes with `inorder`. -/
@[simp] theorem inorder_map {β : Type*} (f : α → β) (t : BinaryTree α) :
    inorder (t.map f) = (inorder t).map f := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [BinaryTree.map, hl, hr]

/-- Membership in `inorder (.node a l r)` splits across `l`, `a`, and `r`. -/
theorem mem_inorder_node {e a : α} {l r : BinaryTree α} :
    e ∈ inorder (.node a l r) ↔ e ∈ inorder l ∨ e = a ∨ e ∈ inorder r := by
  simp [inorder]

/-- `preorder t` contains exactly `t.numNodes` entries. -/
@[simp] theorem length_preorder (t : BinaryTree α) : (preorder t).length = t.numNodes := by
  rw [(preorder_perm_inorder t).length_eq, length_inorder]

end Traversals

/-! ### Relationship with `elements`, `Ordered`, and `searchVisits` -/

section OrderedTree

variable {α : Type*} [LinearOrder α]

/-- Membership in `inorder t` coincides with membership in `SearchTree.elements t`. -/
@[simp] theorem mem_inorder_iff_mem_elements {x : α} {t : BinaryTree α} :
    x ∈ inorder t ↔ x ∈ elements t := by
  induction t with
  | nil => simp [elements]
  | node a l r ihL ihR =>
    simp only [inorder, List.mem_append, List.mem_cons, mem_elements_node, ihL, ihR]
    tauto

/-- Membership in `preorder t` coincides with membership in `SearchTree.elements t`. -/
@[simp] theorem mem_preorder_iff_mem_elements {x : α} {t : BinaryTree α} :
    x ∈ preorder t ↔ x ∈ elements t :=
  mem_preorder_iff.trans mem_inorder_iff_mem_elements

/-- `SearchTree.Ordered` is equivalent to a strictly increasing inorder traversal. -/
theorem ordered_iff_pairwise_inorder {t : BinaryTree α} :
    Ordered t ↔ (inorder t).Pairwise (· < ·) := by
  induction t with
  | nil => simp [Ordered]
  | node a l r ihL ihR =>
    simp only [Ordered, inorder, List.pairwise_append, List.pairwise_cons, List.mem_cons,
      ihL, ihR, mem_inorder_iff_mem_elements]
    constructor
    · rintro ⟨hl, hr, hla, har⟩
      refine ⟨hl, ⟨har, hr⟩, fun x hxl y hy => ?_⟩
      rcases hy with rfl | hyr
      · exact hla x hxl
      · exact lt_trans (hla x hxl) (har y hyr)
    · rintro ⟨hl, ⟨har, hr⟩, hcross⟩
      exact ⟨hl, hr, fun x hxl => hcross x hxl a (.inl rfl), har⟩

/-- The inorder traversal of an `Ordered` tree has no duplicate keys. -/
theorem Ordered.nodup_inorder {t : BinaryTree α} (ht : Ordered t) : (inorder t).Nodup :=
  (ordered_iff_pairwise_inorder.mp ht).imp ne_of_lt

/-- The preorder traversal of an `Ordered` tree has no duplicate keys. -/
theorem Ordered.nodup_preorder {t : BinaryTree α} (ht : Ordered t) : (preorder t).Nodup :=
  (preorder_perm_inorder t).nodup_iff.mpr ht.nodup_inorder

/-- Zero-based search depth (`0` at the root, and `0` on `.nil` by `ℕ` subtraction), reusing
`SearchTree.searchVisits`. -/
@[expose] def depth (t : BinaryTree α) (x : α) : ℕ :=
  searchVisits x t - 1

@[simp] theorem depth_nil (x : α) : depth (.nil : BinaryTree α) x = 0 := rfl

@[simp] theorem depth_node_self (a : α) (l r : BinaryTree α) :
    depth (.node a l r) a = 0 := by
  simp [depth, searchVisits]

/-- Every non-empty tree visits at least one node on any search. -/
theorem searchVisits_pos_of_ne_nil {t : BinaryTree α} (ht : t ≠ .nil) (x : α) :
    0 < searchVisits x t := by
  cases t with
  | nil => exact (ht rfl).elim
  | node a l r => simp only [searchVisits]; omega

/-- For every non-empty tree, `depth t x + 1 = searchVisits x t`. -/
theorem depth_add_one_eq_searchVisits {t : BinaryTree α} (ht : t ≠ .nil) (x : α) :
    depth t x + 1 = searchVisits x t := by
  have hpos := searchVisits_pos_of_ne_nil ht x
  simp only [depth]
  omega

/-- Every key present in `t` yields `depth t x + 1 = searchVisits x t`. -/
theorem depth_add_one_eq_searchVisits_of_mem {t : BinaryTree α} {x : α} (hx : x ∈ elements t) :
    depth t x + 1 = searchVisits x t :=
  depth_add_one_eq_searchVisits (by rintro rfl; simp [elements] at hx) x

end OrderedTree

/-! ### `231`-avoidance of BST preorder traversals -/

open Cslib.PermutationPattern

private theorem avoidsListPattern231_iff {α : Type*} [Preorder α] {xs : List α} :
    AvoidsListPattern pattern231 xs ↔
      ∀ ⦃i j k : ℕ⦄ (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length),
        i < j → j < k → ¬ (xs[k]'hk < xs[i]'hi ∧ xs[i]'hi < xs[j]'hj) := by
  constructor
  · intro h i j k hi hj hk hij hjk ⟨hki, hij_val⟩
    refine h ⟨fun | 0 => i | 1 => j | 2 => k,
      fun | 0 => xs[k]'hk | 1 => xs[i]'hi | 2 => xs[j]'hj, ?_, ?_, ?_⟩
    · exact Fin.strictMono_iff_lt_succ.mpr fun | 0 => hij | 1 => hjk
    · exact Fin.strictMono_iff_lt_succ.mpr fun | 0 => hki | 1 => hij_val
    · intro a; match a with
      | 0 => exact List.getElem?_eq_getElem hi
      | 1 => exact List.getElem?_eq_getElem hj
      | 2 => exact List.getElem?_eq_getElem hk
  · rintro h ⟨t, key, htime, hkey, hmem⟩
    obtain ⟨h0, hk0⟩ := List.getElem?_eq_some_iff.mp (hmem 0)
    obtain ⟨h1, hk1⟩ := List.getElem?_eq_some_iff.mp (hmem 1)
    obtain ⟨h2, hk2⟩ := List.getElem?_eq_some_iff.mp (hmem 2)
    refine h h0 h1 h2 (htime (by decide)) (htime (by decide)) ⟨?_, ?_⟩
    · simpa only [hk2, hk0] using hkey (by decide : pattern231 2 < pattern231 0)
    · simpa only [hk0, hk1] using hkey (by decide : pattern231 0 < pattern231 1)

/-- Concatenating two `pattern231`-avoiding lists with strictly separated values preserves
`AvoidsListPattern pattern231`. -/
private theorem avoids231_append {α : Type*} [Preorder α] {xs ys : List α}
    (hxs : AvoidsListPattern pattern231 xs) (hys : AvoidsListPattern pattern231 ys)
    (hsplit : ∀ x ∈ xs, ∀ y ∈ ys, x < y) :
    AvoidsListPattern pattern231 (xs ++ ys) := by
  rw [avoidsListPattern231_iff] at hxs hys ⊢
  intro i j k hi hj hk hij hjk ⟨hki, hij_val⟩
  rw [List.length_append] at hi hj hk
  by_cases hi_xs : i < xs.length
  · have hxi : (xs ++ ys)[i] = xs[i]'hi_xs := List.getElem_append_left hi_xs
    by_cases hk_xs : k < xs.length
    · have hj_xs : j < xs.length := lt_trans hjk hk_xs
      rw [hxi, List.getElem_append_left hj_xs] at hij_val
      rw [hxi, List.getElem_append_left hk_xs] at hki
      exact hxs hi_xs hj_xs hk_xs hij hjk ⟨hki, hij_val⟩
    · have hk_ge : xs.length ≤ k := le_of_not_gt hk_xs
      have hk_ys : k - xs.length < ys.length := by omega
      have hlt := hsplit _ (List.getElem_mem hi_xs) _ (List.getElem_mem hk_ys)
      rw [hxi, List.getElem_append_right hk_ge] at hki
      exact lt_asymm hlt hki
  · have hi_ge : xs.length ≤ i := le_of_not_gt hi_xs
    have hj_ge : xs.length ≤ j := le_trans hi_ge hij.le
    have hk_ge : xs.length ≤ k := le_trans hj_ge hjk.le
    rw [List.getElem_append_right hi_ge, List.getElem_append_right hj_ge] at hij_val
    rw [List.getElem_append_right hi_ge, List.getElem_append_right hk_ge] at hki
    exact hys (by omega) (by omega) (by omega) (by omega) (by omega) ⟨hki, hij_val⟩

/-- Prepending `r` to a `pattern231`-avoiding list preserves `AvoidsListPattern pattern231` when
elements greater than `r` form a suffix. -/
private theorem avoids231_cons {α : Type*} [Preorder α] {r : α} {xs : List α}
    (hxs : AvoidsListPattern pattern231 xs)
    (hpart : ∀ j k (hj : j < xs.length) (hk : k < xs.length),
      j < k → r < xs[j]'hj → r < xs[k]'hk) :
    AvoidsListPattern pattern231 (r :: xs) := by
  rw [avoidsListPattern231_iff] at hxs ⊢
  intro i j k hi hj hk hij hjk ⟨hki, hij_val⟩
  simp only [List.length_cons] at hi hj hk
  cases i with
  | zero =>
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hij_val hki
    exact lt_asymm (hpart j' k' (by omega) (by omega) (by omega) hij_val) hki
  | succ i' =>
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [List.getElem_cons_succ] at hij_val hki
    exact hxs (by omega) (by omega) (by omega) (by omega) (by omega) ⟨hki, hij_val⟩

/-- Every preorder traversal of an `Ordered` binary search tree avoids `pattern231`. -/
theorem Ordered.avoids231_preorder {α : Type*} [LinearOrder α] {t : BinaryTree α}
    (ht : Ordered t) : AvoidsListPattern pattern231 (preorder t) := by
  induction t with
  | nil =>
    rw [avoidsListPattern231_iff]
    intro _ _ _ hi
    simp at hi
  | node root left right ihL ihR =>
    rw [preorder_node]
    have hL : ∀ x ∈ preorder left, x < root := fun x hx =>
      ht.2.2.1 x (mem_preorder_iff_mem_elements.mp hx)
    have hR : ∀ y ∈ preorder right, root < y := fun y hy =>
      ht.2.2.2 y (mem_preorder_iff_mem_elements.mp hy)
    refine avoids231_cons
      (avoids231_append (ihL ht.1) (ihR ht.2.1) fun x hx y hy => lt_trans (hL x hx) (hR y hy)) ?_
    intro j k hj hk hjk hrj
    rw [List.length_append] at hj hk
    by_cases hjl : j < (preorder left).length
    · rw [List.getElem_append_left hjl] at hrj
      exact (lt_asymm hrj (hL _ (List.getElem_mem hjl))).elim
    · have hjg : (preorder left).length ≤ j := le_of_not_gt hjl
      have hkg : (preorder left).length ≤ k := le_trans hjg hjk.le
      rw [List.getElem_append_right hkg]
      exact hR _ (List.getElem_mem (by omega))

end Cslib.DataStructure.SearchTree
