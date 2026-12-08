/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.List.SortBy

/-!
# Lists as balanced trees, for indexed lookup in the kernel

Reading position `i` of a list takes `i` steps, so a checker that the kernel evaluates
(`decide +kernel`) and that reads a list at many positions takes quadratic time. A
`List.IndexTree` holds the entries of a list in a balanced binary tree indexed by position (a
Braun tree): the root is position `0`, the left subtree holds the positions `1, 3, 5, …` and the
right subtree the positions `2, 4, 6, …`. `List.IndexTree.ofList l` builds it, with
`O(n log n)` steps for a list of length `n`, and `List.IndexTree.get?` reads a position `i` in
`O(log i)` steps of the tree and of arithmetic on `i`, which the kernel performs on binary
numerals. Both are structurally recursive, so the kernel evaluates them.

## Main definitions

* `List.IndexTree`: binary trees with entries at the nodes.
* `List.IndexTree.ofList`: the tree of a list.
* `List.IndexTree.get?`: the entry at a position.

## Main results

* `List.IndexTree.get?_ofList`: the tree of `l` reads `l[i]?` at position `i`.
-/

public section

namespace List

/-- A binary tree with entries at the nodes. Built by `List.IndexTree.ofList`, it holds the
entries of a list by position, as a Braun tree. -/
inductive IndexTree (α : Type*) where
  /-- The empty tree. -/
  | leaf
  /-- A node with an entry and two subtrees. -/
  | node (left : IndexTree α) (root : α) (right : IndexTree α)

namespace IndexTree

variable {α : Type*}

/-- The entry at position `i`: position `0` is the root, position `2 * j + 1` is position `j` of
the left subtree and position `2 * j + 2` position `j` of the right subtree. -/
@[expose] def get? : IndexTree α → ℕ → Option α
  | leaf, _ => none
  | node _ x _, 0 => some x
  | node l _ r, i + 1 => if i % 2 = 0 then get? l (i / 2) else get? r (i / 2)

/-- The tree of a list, to depth `fuel`. A loop of `List.IndexTree.ofList`, which supplies
enough fuel. -/
@[expose] def ofList.go : ℕ → List α → IndexTree α
  | 0, _ => leaf
  | _ + 1, [] => leaf
  | n + 1, x :: xs =>
    let p := splitAlternate xs
    node (ofList.go n p.1) x (ofList.go n p.2)

/-- **The tree of a list**, holding position `i` of the list at position `i` of the tree. -/
@[expose] def ofList (l : List α) : IndexTree α := ofList.go l.length l

private theorem get?_go : ∀ (n : ℕ) (l : List α), l.length ≤ n → ∀ i,
    (ofList.go n l).get? i = l[i]?
  | 0, [], _, _ => by simp [ofList.go, get?]
  | 0, _ :: _, h, _ => by simp at h
  | _ + 1, [], _, _ => by simp [ofList.go, get?]
  | n + 1, x :: xs, h, 0 => by simp [ofList.go, get?]
  | n + 1, x :: xs, h, i + 1 => by
    have hs := length_splitAlternate xs
    have he := getElem?_splitAlternate xs (i / 2)
    simp only [length_cons] at h
    simp only [ofList.go, get?, getElem?_cons_succ]
    split_ifs with hi
    · rw [get?_go n _ (by omega), he.1]
      congr 1
      omega
    · rw [get?_go n _ (by omega), he.2]
      congr 1
      omega

/-- **Reading the tree of a list**: position `i` of `ofList l` is `l[i]?`. -/
@[simp] theorem get?_ofList (l : List α) (i : ℕ) : (ofList l).get? i = l[i]? :=
  get?_go _ l le_rfl i

end IndexTree

end List
