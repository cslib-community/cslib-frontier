/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.DataStructure.BPlusTree.Erase.MinMax
public import CslibFrontier.DataStructure.BPlusTree.Height
public import CslibFrontier.DataStructure.BPlusTree.Insert
public import CslibFrontier.DataStructure.BPlusTree.OfSortedList
public import CslibFrontier.DataStructure.BPlusTree.PredSucc
public import CslibFrontier.DataStructure.BPlusTree.Range
public import CslibFrontier.DataStructure.BPlusTree.Rank

/-!
# B+-tree well-formedness, height, query, range, bulk-load, insert, and erase examples

Checked examples for `Cslib.DataStructure.BPlusTree`: separator convention, well-formedness,
height bounds, point queries (`slot`, `lookup`, `min?`/`max?`, `pred?`/`succ?`, `rank`, empty-child
`hollow` counterexample), range queries, bulk loading (`ofSortedList`), insertion (splits and small
minimum degrees), and erasure (retained separator, leaf/interior merges, root collapse,
`eraseMin?`/`eraseMax?`).
-/

public section

namespace CslibFrontierTests.BPlusTree

open Cslib Cslib.DataStructure Cslib.DataStructure.BPlusTree

/-! ### The separator convention -/

/-- A separator equal to the least key of the child it introduces is intended. Under the rejected
alternative, with separators bounding their child strictly from below, this tree would be
malformed. -/
example :
    IsWF 2 (BPlusTree.node (α := ℕ) (β := String) (.leaf [(1, "a")]) [(2, .leaf [(2, "b")])]) := by
  decide

/-- A separator above a key in the child it introduces violates the convention. -/
example :
    ¬ Separated
      (BPlusTree.node (α := ℕ) (β := String) (.leaf [(1, "a")]) [(3, .leaf [(2, "b")])]) := by
  decide

/-- A separator need not occur as a key in any leaf. -/
example :
    IsWF 2 (BPlusTree.node (α := ℕ) (β := String) (.leaf [(1, "a")]) [(2, .leaf [(3, "c")])]) := by
  decide

/-- A separator must be above every key of the children before it, not only of the child just
before it: here `5` is in the first child and the second separator is `4`. The entries are still
in key order child by child only if the convention holds, so sortedness fails too. -/
example :
    ¬ Separated (BPlusTree.node (α := ℕ) (β := Unit) (.leaf [(5, ())])
      [(6, .leaf [(6, ())]), (4, .leaf [(7, ())])]) := by
  decide

/-- The separator convention is not implied by sorted entries: these entries are in key order,
but the separator `1` is not above the key `1` of the first child. -/
example :
    (BPlusTree.node (α := ℕ) (β := Unit) (.leaf [(1, ())]) [(1, .leaf [(2, ())])]).toList
        = [(1, ()), (2, ())] ∧
      ¬ IsWF 2 (BPlusTree.node (α := ℕ) (β := Unit) (.leaf [(1, ())]) [(1, .leaf [(2, ())])]) := by
  decide

/-! ### Well-formedness -/

/-- The empty tree is the empty leaf, and it is well-formed. -/
example : IsWF 2 (BPlusTree.leaf [] : BPlusTree ℕ Unit) := by decide

/-- The minimum degree is at least `2`, so even the empty tree is not well-formed at `t = 1`. -/
example : ¬ IsWF 1 (BPlusTree.leaf [] : BPlusTree ℕ Unit) := by decide

/-- A root leaf may hold up to `2 * t - 1` entries and no more. -/
example :
    IsWF 2 (BPlusTree.leaf [(1, ()), (2, ()), (3, ())] : BPlusTree ℕ Unit) ∧
      ¬ IsWF 2 (BPlusTree.leaf [(1, ()), (2, ()), (3, ()), (4, ())] : BPlusTree ℕ Unit) := by
  decide

/-- Occupancy depends on `t`: one-entry leaves are full enough at `t = 2` and too sparse at
`t = 3`, where a non-root leaf needs at least two entries. -/
example :
    IsWF 2 (BPlusTree.node (α := ℕ) (β := Unit) (.leaf [(1, ())]) [(2, .leaf [(2, ())])]) ∧
      ¬ IsWF 3
        (BPlusTree.node (α := ℕ) (β := Unit) (.leaf [(1, ())]) [(2, .leaf [(2, ())])]) := by
  decide

/-- Two leaves of two entries under one separator are well-formed at `t = 3`. -/
example :
    IsWF 3 (BPlusTree.node (α := ℕ) (β := Unit) (.leaf [(1, ()), (2, ())])
      [(3, .leaf [(3, ()), (4, ())])]) := by
  decide

/-- An interior root needs at least one separator. -/
example : ¬ IsWF 2 (BPlusTree.node (α := ℕ) (β := Unit) (.leaf [(1, ())]) []) := by decide

/-- A node whose children differ in height is not well-formed for any `t`. -/
example (t : ℕ) :
    ¬ IsWF t (BPlusTree.node (α := ℕ) (β := Unit)
      (.node (.leaf [(1, ())]) [(2, .leaf [(2, ())])]) [(3, .leaf [(3, ())])]) :=
  fun h => absurd h.balanced (by decide)

/-- Entries out of key order within a leaf are not well-formed. -/
example : ¬ IsWF 2 (BPlusTree.leaf [(2, ()), (1, ())] : BPlusTree ℕ Unit) := by decide

/-! ### Leaves, size and height -/

/-- A tree of height `3` at `t = 2`: four leaves under two interior nodes. -/
def twoLevels : BPlusTree ℕ String :=
  .node (.node (.leaf [(1, "a")]) [(2, .leaf [(2, "b")])])
    [(3, .node (.leaf [(3, "c")]) [(5, .leaf [(5, "e"), (6, "f")])])]

example : IsWF 2 twoLevels := by decide

/-- `leaves` lists the leaves from left to right, and `toList` is their concatenation. -/
example :
    twoLevels.leaves = [[(1, "a")], [(2, "b")], [(3, "c")], [(5, "e"), (6, "f")]] ∧
      twoLevels.toList = [(1, "a"), (2, "b"), (3, "c"), (5, "e"), (6, "f")] := by
  decide

/-- A leaf has height `1`, and the empty tree has size `0`. -/
example :
    (BPlusTree.leaf [] : BPlusTree ℕ Unit).height = 1 ∧
      (BPlusTree.leaf [] : BPlusTree ℕ Unit).size = 0 := by
  decide

/-- The height bound at `twoLevels`: height `3`, size `5`, and `Nat.log 2 5 + 1 = 3`. -/
example : twoLevels.height = 3 ∧ twoLevels.size = 5 ∧ Nat.log 2 twoLevels.size + 1 = 3 := by
  decide

/-- The bounds applied to a well-formed tree. -/
example :
    twoLevels.height ≤ Nat.log 2 twoLevels.size + 1 ∧
      2 ^ (twoLevels.height - 1) ≤ twoLevels.size :=
  have h : IsWF 2 twoLevels := by decide
  ⟨h.height_le_log, h.pow_le_size (by decide)⟩

/-- Mapping over values keeps the keys and the shape. -/
example :
    (twoLevels.map String.length).toList = [(1, 1), (2, 1), (3, 1), (5, 1), (6, 1)] ∧
      (twoLevels.map String.length).height = 3 := by
  decide

/-! ### Shared fixtures -/

/-- A tree whose separator `2` is not a key. -/
def gap : BPlusTree ℕ String := .node (.leaf [(1, "a")]) [(2, .leaf [(3, "c")])]

/-- A tree with an empty child: satisfies `Separated` and sortedness, but not `IsWF`. -/
def hollow : BPlusTree ℕ String :=
  .node (.leaf [(1, "a")]) [(5, .leaf []), (3, .leaf [(3, "c")])]

/-! ### Point and range queries -/

section Queries

open Cslib.SortedAssoc (leI)

example : SearchInvariant 2 (.node (.leaf [(3, "c")]) []) :=
  (show IsWF 2 gap from by decide).searchInvariant.tail

example :
    slot 0 [(2, gap), (4, gap), (6, gap)] = 0 ∧ slot 4 [(2, gap), (4, gap), (6, gap)] = 2 ∧
      slot 5 [(2, gap), (4, gap), (6, gap)] = 2 ∧ slot 9 [(2, gap), (4, gap), (6, gap)] = 3 := by
  simp

example :
    lookup 1 twoLevels = some "a" ∧ lookup 6 twoLevels = some "f" ∧
      lookup 3 twoLevels = some "c" ∧ lookup 4 twoLevels = none := by
  simp [twoLevels, lookup_leaf, SortedAssoc.lookupM, leI]

example : lookup 2 gap = none ∧ lookup 3 gap = some "c" := by
  simp [gap, lookup_leaf, SortedAssoc.lookupM, leI]

example : contains 5 twoLevels = true ∧ contains 4 twoLevels = false := by
  simp [twoLevels, lookup_leaf, SortedAssoc.lookupM, leI]

-- Occupancy matters: `hollow` satisfies `Separated` and sortedness yet `lookup 3 hollow = none`.
example :
    Separated hollow ∧ hollow.toList.IsSortedAssoc ∧ ¬ IsWF 2 hollow ∧
      List.lookup 3 hollow.toList = some "c" := by
  decide

example : lookup 3 hollow = none := by
  simp [hollow, lookup_leaf, SortedAssoc.lookupM, leI]

example : min? twoLevels = some (1, "a") ∧ max? twoLevels = some (6, "f") := by
  simp [twoLevels]

example :
    min? (BPlusTree.leaf [] : BPlusTree ℕ String) = none ∧
      max? (BPlusTree.leaf [] : BPlusTree ℕ String) = none ∧
      max? (BPlusTree.node (α := ℕ) (β := String) (.leaf [(1, "a")]) [(2, .leaf [])]) = none := by
  simp

example : pred? 7 twoLevels = some (6, "f") ∧ pred? 6 twoLevels = some (5, "e") ∧
    pred? 1 twoLevels = none ∧ pred? 5 twoLevels = some (3, "c") ∧
    pred? 3 twoLevels = some (2, "b") := by
  simp [twoLevels, pred?_leaf, SortedAssoc.predM, leI]

example : succ? 0 twoLevels = some (1, "a") ∧ succ? 5 twoLevels = some (6, "f") ∧
    succ? 6 twoLevels = none ∧ succ? 3 twoLevels = some (5, "e") ∧
    succ? 2 twoLevels = some (3, "c") := by
  simp [twoLevels, succ?_leaf, SortedAssoc.succM, leI]

example :
    rank 1 twoLevels = 0 ∧ rank 3 twoLevels = 2 ∧ rank 4 twoLevels = 3 ∧
      rank 9 twoLevels = 5 := by
  simp [twoLevels, rank_leaf, SortedAssoc.rankM, leI, size_node]

example : range 2 4 twoLevels = [(2, "b"), (3, "c")] ∧
    range 3 5 twoLevels = [(3, "c"), (5, "e")] ∧
    range 0 9 twoLevels = [(1, "a"), (2, "b"), (3, "c"), (5, "e"), (6, "f")] ∧
    range 4 4 twoLevels = [] ∧ range 7 9 twoLevels = [] ∧ range 5 2 twoLevels = [] := by
  simp [twoLevels, range_node_cons, range_leaf, SortedAssoc.rangeM, SortedAssoc.takeUpToM, leI]

example :
    twoLevels.leaves = [[(1, "a")]] ++ [[(2, "b")], [(3, "c")], [(5, "e"), (6, "f")]] ++ [] ∧
      ([[(2, "b")], [(3, "c")], [(5, "e"), (6, "f")]].map (SortedAssoc.range 2 5)).flatten =
        [(2, "b"), (3, "c"), (5, "e")] := by
  decide

example (lo hi : ℕ) : range lo hi (BPlusTree.leaf [] : BPlusTree ℕ String) = [] := by
  simp [range_leaf, SortedAssoc.rangeM]

end Queries

/-! ### Bulk loading -/

section Bulk

/-- The sorted list with keys `1` to `n`. -/
def unit (n : ℕ) : List (ℕ × Unit) := (List.range n).map fun i => (i + 1, ())

example : chunkSizes 2 4 4 = [3, 1] ∧ chunkSizes 2 7 7 = [3, 3, 1] ∧
    chunkSizes 3 6 6 = [2, 4] ∧ chunkSizes 3 7 7 = [5, 2] := by decide

example : ofSortedList 2 ([] : List (ℕ × Unit)) = .leaf [] ∧
    ofSortedList 5 ([] : List (ℕ × Unit)) = .leaf [] := ⟨rfl, rfl⟩

example : (ofSortedList 2 (unit 3)).height = 1 ∧
    (ofSortedList 2 (unit 7)).leaves = [unit 3, (unit 6).drop 3, (unit 7).drop 6] ∧
    (ofSortedList 2 (unit 7)).height = 2 ∧
    (ofSortedList 2 (unit 13)).leaves.map List.length = [3, 3, 3, 3, 1] ∧
    (ofSortedList 2 (unit 13)).height = 3 ∧
    (ofSortedList 2 (unit 13)).width = 1 ∧
    IsWF 2 (ofSortedList 2 (unit 13)) ∧
    IsWF 3 (ofSortedList 3 (unit 13)) := by decide

example (l : List (ℕ × Unit)) :
    ofSortedList 0 l = ofSortedList 2 l ∧ ofSortedList 1 l = ofSortedList 2 l := ⟨rfl, rfl⟩

example :
    (ofSortedList 2 [(3, ()), (1, ()), (3, ()), (2, ())]).toList =
      [(3, ()), (1, ()), (3, ()), (2, ())] := by decide

end Bulk

/-! ### Insertion -/

section Insert

/-- A root with three separators over four full leaves, at `t = 2`. -/
def wide : BPlusTree ℕ String :=
  .node (.leaf [(1, "a"), (2, "b"), (3, "c")])
    [(4, .leaf [(4, "d"), (5, "e"), (6, "f")]), (7, .leaf [(7, "g"), (8, "h"), (9, "i")]),
      (10, .leaf [(10, "j"), (11, "k"), (12, "l")])]

example : IsWF 2 wide := by decide

example :
    (insert 2 1 "a" (.leaf [])).leaves = [[(1, "a")]] ∧
      (insert 2 1 "a" (.leaf [])).height = 1 ∧
      (insert 0 1 "a" (.leaf [])).toList = [(1, "a")] ∧
      (insert 1 2 "b" (.leaf [(1, "a")])).toList = [(1, "a"), (2, "b")] ∧
      (insert 1 2 "b" gap).toList = [(1, "a"), (2, "b"), (3, "c")] := by decide

example :
    (insert 2 4 "d" (.leaf [(1, "a"), (2, "b"), (3, "c")])).leaves =
        [[(1, "a"), (2, "b")], [(3, "c"), (4, "d")]] ∧
      (insert 2 4 "d" (.leaf [(1, "a"), (2, "b"), (3, "c")])).height = 2 ∧
      (insert 2 3 "z" gap).leaves = [[(1, "a")], [(3, "z")]] ∧
      (insert 2 0 "z" gap).leaves = [[(0, "z"), (1, "a")], [(3, "c")]] ∧
      (insert 2 2 "b" gap).leaves = [[(1, "a")], [(2, "b"), (3, "c")]] := by decide

example : ∃ l r, insert 2 4 "d" (.leaf [(1, "a"), (2, "b"), (3, "c")]) = .node l [(3, r)] :=
  ⟨_, _, rfl⟩

example :
    (insert 2 13 "m" wide).leaves =
        [[(1, "a"), (2, "b"), (3, "c")], [(4, "d"), (5, "e"), (6, "f")],
          [(7, "g"), (8, "h"), (9, "i")], [(10, "j"), (11, "k")], [(12, "l"), (13, "m")]] ∧
      (insert 2 13 "m" wide).height = 3 ∧
      IsWF 2 (insert 2 13 "m" wide) ∧
      IsWF 2 (insert 2 4 "d" twoLevels) ∧
      (insert 2 4 "d" twoLevels).toList = SortedAssoc.insert 4 "d" twoLevels.toList := by decide

example : ∃ l r, insert 2 13 "m" wide = .node l [(10, r)] := ⟨_, _, rfl⟩

end Insert

/-! ### Erasure -/

section Erase

/-- Two leaves at minimum occupancy for `t = 2`. -/
def pair : BPlusTree ℕ String := .node (.leaf [(1, "a")]) [(2, .leaf [(2, "b")])]

/-- The separator `2` is the first key of the second leaf. -/
def sep : BPlusTree ℕ String := .node (.leaf [(1, "a")]) [(2, .leaf [(2, "b"), (3, "c")])]

/-- A leaf at minimum occupancy beside a full leaf, at `t = 3`. -/
def lop : BPlusTree ℕ String :=
  .node (.leaf [(1, "a"), (2, "b")])
    [(3, .leaf [(3, "c"), (4, "d"), (5, "e"), (6, "f"), (7, "g")])]

example : (erase 2 2 sep).toList = [(1, "a"), (3, "c")] ∧ IsWF 2 (erase 2 2 sep) := by decide

example : ∃ l r, erase 2 2 sep = .node l [(2, r)] := ⟨_, _, rfl⟩

example : lookup 2 (erase 2 2 sep) = none := by
  rw [lookup_eq (t := 2) (by decide)]
  decide

example :
    (erase 2 1 (.leaf [] : BPlusTree ℕ String)).leaves = [[]] ∧
      (erase 2 4 twoLevels).leaves = twoLevels.leaves ∧
      IsWF 2 (erase 2 4 twoLevels) ∧
      (erase 0 1 pair).toList = [(2, "b")] ∧
      (erase 1 1 pair).toList = [(2, "b")] ∧
      (erase 2 2 gap).leaves = gap.leaves ∧
      (erase 2 1 pair).leaves = [[(2, "b")]] ∧
      (erase 2 1 pair).height = 1 ∧
      (erase 2 2 pair).leaves = [[(1, "a")]] ∧
      IsWF 3 lop ∧
      (erase 3 1 lop).leaves =
        [[(2, "b"), (3, "c"), (4, "d")], [(5, "e"), (6, "f"), (7, "g")]] ∧
      IsWF 3 (erase 3 1 lop) ∧
      (erase 2 1 twoLevels).leaves = [[(2, "b")], [(3, "c")], [(5, "e"), (6, "f")]] ∧
      (erase 2 1 twoLevels).height = 2 ∧
      IsWF 2 (erase 2 1 twoLevels) := by decide

example : ∃ l r, erase 3 1 lop = .node l [(5, r)] := ⟨_, _, rfl⟩

example : eraseMin? 2 (.leaf [] : BPlusTree ℕ String) = none ∧
    (eraseMin? 2 gap).map (fun p => (p.1, p.2.toList)) = some ((1, "a"), [(3, "c")]) := by decide

example : eraseMax? 2 (.leaf [] : BPlusTree ℕ String) = none := by
  simp [eraseMax?_eq_map_max?]

example : (eraseMax? 2 gap).map (fun p => (p.1, p.2.toList)) = some ((3, "c"), [(1, "a")]) := by
  have h : max? gap = some (3, "c") := by simp [gap]
  rw [eraseMax?_eq_map_max?, h]
  decide

end Erase

end CslibFrontierTests.BPlusTree
