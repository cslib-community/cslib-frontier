/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Perm.Basic

/-!
# A merge sort that the kernel evaluates

`List.mergeSort` is defined by well-founded recursion, and in the pinned core the merge it uses is
`noncomputable` with a run-time replacement, so the kernel does not evaluate it on concrete lists.
`List.sortBy le l` is a merge sort by a Boolean comparison `le`, written by structural recursion
on a fuel argument so that the kernel evaluates it: certificate checkers decided by
`decide +kernel` can sort with it. The fuel `l.length` is always enough, and then each merge is
`List.merge`.

The split takes the entries at even and at odd positions (`List.splitAlternate`), so the two
halves differ in length by at most one, and each merge is linear in the lengths of the runs it
merges.

Reading position `i` of a list takes `i` steps, so a checker that the kernel evaluates
(`decide +kernel`) and that reads a list at many positions takes quadratic time. A
`List.IndexTree` holds the entries of a list in a balanced binary tree indexed by position (a
Braun tree): the root is position `0`, the left subtree holds the positions `1, 3, 5, …` and the
right subtree the positions `2, 4, 6, …`. `List.IndexTree.ofList l` builds it, with
`O(n log n)` steps for a list of length `n`, and `List.IndexTree.get?` reads a position `i` in
`O(log i)` steps of the tree and of arithmetic on `i`, which the kernel performs on binary
numerals. Both are structurally recursive, so the kernel evaluates them.

## Main definitions

* `List.splitAlternate`: the entries at even and at odd positions.
* `List.sortBy`: merge sort by `le`, structurally recursive.
* `List.IndexTree`: binary trees with entries at the nodes.
* `List.IndexTree.ofList`: the tree of a list.
* `List.IndexTree.get?`: the entry at a position.

## Main results

* `List.getElem?_splitAlternate`: the entries at even and at odd positions are those at positions
  `2 * j` and `2 * j + 1`.
* `List.perm_sortBy`: the sort returns a permutation of its input.
* `List.pairwise_sortBy`: for a transitive and total `le`, the output is sorted by `le`.
* `List.IndexTree.get?_ofList`: the tree of `l` reads `l[i]?` at position `i`.
-/

public section

namespace List

variable {α : Type*}

/-- The entries of a list at even positions, and those at odd positions. -/
@[expose] def splitAlternate : List α → List α × List α
  | [] => ([], [])
  | x :: xs => let p := splitAlternate xs; (x :: p.2, p.1)

/-- The entries at even positions are those at the positions `2 * j`, and the entries at odd
positions those at the positions `2 * j + 1`. -/
theorem getElem?_splitAlternate (l : List α) (j : ℕ) :
    (splitAlternate l).1[j]? = l[2 * j]? ∧ (splitAlternate l).2[j]? = l[2 * j + 1]? := by
  induction l generalizing j with
  | nil => simp [splitAlternate]
  | cons x l ih =>
    refine ⟨?_, by simpa [splitAlternate] using (ih j).1⟩
    rcases j with _ | j
    · simp [splitAlternate]
    · simpa [splitAlternate, Nat.mul_succ] using (ih j).2

/-- For a list of length `n`, the halves have lengths `(n + 1) / 2` and `n / 2`. -/
theorem length_splitAlternate (l : List α) :
    (splitAlternate l).1.length = (l.length + 1) / 2 ∧
      (splitAlternate l).2.length = l.length / 2 := by
  induction l with
  | nil => simp [splitAlternate]
  | cons x l ih =>
    simp only [splitAlternate, length_cons]
    rw [ih.1, ih.2]
    omega

/-- The two halves together are a permutation of the list. -/
theorem perm_splitAlternate (l : List α) :
    ((splitAlternate l).1 ++ (splitAlternate l).2).Perm l := by
  induction l with
  | nil => simp [splitAlternate]
  | cons x l ih => exact (perm_append_comm.trans ih).cons x

variable (le : α → α → Bool)

/-- Merging two lists by `le` in at most `fuel` steps; when the fuel runs out, the rest is
appended. A loop of `List.sortBy`, which supplies enough fuel. -/
@[expose, specialize] def sortBy.merge : ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys =>
    if le x y then x :: sortBy.merge n xs (y :: ys) else y :: sortBy.merge n (x :: xs) ys

/-- Merge sort by `le` to recursion depth `fuel`. A loop of `List.sortBy`, which supplies enough
fuel. -/
@[expose, specialize] def sortBy.go : ℕ → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | n + 1, x :: y :: zs =>
    let p := splitAlternate (x :: y :: zs)
    sortBy.merge le (zs.length + 2) (sortBy.go n p.1) (sortBy.go n p.2)

/-- **Merge sort by `le`**, to the depth of the length of the list, which is enough. Unlike
`List.mergeSort`, it is structurally recursive, so the kernel evaluates it. -/
@[expose, specialize] def sortBy (xs : List α) : List α := sortBy.go le xs.length xs

/-- With enough fuel, the merge is `List.merge`. -/
private theorem sortBy.merge_eq : ∀ (n : ℕ) (xs ys : List α), xs.length + ys.length ≤ n →
    sortBy.merge le n xs ys = List.merge xs ys le
  | 0, [], [], _ => by simp [sortBy.merge]
  | 0, _ :: _, _, h | 0, [], _ :: _, h => by simp at h
  | _ + 1, [], _, _ => by simp [sortBy.merge]
  | _ + 1, _ :: _, [], _ => by simp [sortBy.merge]
  | n + 1, x :: xs, y :: ys, h => by
    simp only [length_cons] at h
    rw [sortBy.merge, cons_merge_cons]
    split
    · rw [sortBy.merge_eq n xs (y :: ys) (by simp; omega)]
    · rw [sortBy.merge_eq n (x :: xs) ys (by simp; omega)]

private theorem sortBy.perm_merge :
    ∀ (n : ℕ) (xs ys : List α), (sortBy.merge le n xs ys).Perm (xs ++ ys)
  | 0, _, _ => .rfl
  | _ + 1, [], _ => .rfl
  | _ + 1, _ :: _, [] => by simp [sortBy.merge]
  | n + 1, x :: xs, y :: ys => by
    rw [sortBy.merge]
    split
    · exact (sortBy.perm_merge n xs (y :: ys)).cons x
    · exact ((sortBy.perm_merge n (x :: xs) ys).cons y).trans perm_middle.symm

private theorem sortBy.perm_go : ∀ (n : ℕ) (l : List α), (sortBy.go le n l).Perm l
  | 0, _ => .rfl
  | _ + 1, [] => .rfl
  | _ + 1, [_] => .rfl
  | n + 1, x :: y :: zs => by
    rw [sortBy.go]
    exact (sortBy.perm_merge le _ _ _).trans
      (((sortBy.perm_go n _).append (sortBy.perm_go n _)).trans (perm_splitAlternate _))

/-- **The sort returns a permutation of its input.** -/
theorem perm_sortBy (l : List α) : (sortBy le l).Perm l := sortBy.perm_go le _ l

private theorem sortBy.pairwise_go (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) :
    ∀ (n : ℕ) (l : List α), l.length ≤ n → (sortBy.go le n l).Pairwise (le · ·)
  | 0, [], _ => by simp [sortBy.go]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => by simp [sortBy.go]
  | _ + 1, [_], _ => by simp [sortBy.go]
  | n + 1, x :: y :: zs, h => by
    have hs := length_splitAlternate (x :: y :: zs)
    simp only [length_cons] at hs h
    rw [sortBy.go, sortBy.merge_eq]
    · exact pairwise_merge trans total _ _
        (sortBy.pairwise_go trans total n _ (by omega))
        (sortBy.pairwise_go trans total n _ (by omega))
    · rw [(sortBy.perm_go le n _).length_eq, (sortBy.perm_go le n _).length_eq]
      omega

/-- **The sort sorts**: for a transitive and total `le`, the output is sorted by `le`. -/
theorem pairwise_sortBy (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a) (l : List α) : (sortBy le l).Pairwise (le · ·) :=
  sortBy.pairwise_go le trans total _ l le_rfl

end List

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
