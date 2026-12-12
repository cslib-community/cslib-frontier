/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Group.Basic

/-!
# Ordered exclusive scan on array ranges

`prescanRange` computes exclusive prefix products on a range of fixed-size arrays (`Vector`).
An indexed upsweep caches subtree products. The downsweep passes the incoming product to the
left child and its product with the left subtree's total to the right child, writing each leaf
to its original array position. Nearly equal halves handle every length without padding.

This is an executable functional refinement of the tree prescan in [Blelloch1993], §1.2,
Theorem 1.1 and Figure 1.4 (pp. 41–43), with immutable input and a separate output array.
The input operation may be noncommutative. The range and frame specifications, including
commutation for disjoint ranges, are original extensions of that correctness argument.
The implementation serializes the subtree traversals; a parallel execution graph and work/span
bounds remain to be proved in #11886.

## Main definitions

* `Cslib.Algorithms.Lean.prescanRange`: exclusive scan into a selected output range.
* `Cslib.Algorithms.Lean.prescan`: exclusive scan of a whole array.

## Main results

* `Cslib.Algorithms.Lean.getElem_prescanRange`: ordered prefixes inside the range and unchanged
  output outside it.
* `Cslib.Algorithms.Lean.prescanRange_comm`: scans into disjoint output ranges commute.
-/

public section

namespace Cslib.Algorithms.Lean

variable {α : Type*} {n : Nat}

private inductive PrescanTree (α : Type*) (n : Nat) where
  | empty
  | leaf (index : Fin n) (value : α)
  | node (total : α) (left right : PrescanTree α n)

private def PrescanTree.total [One α] : PrescanTree α n → α
  | .empty => 1
  | .leaf _ value => value
  | .node total _ _ => total

private def PrescanTree.join [One α] [Mul α]
    (left right : PrescanTree α n) : PrescanTree α n :=
  .node (left.total * right.total) left right

private def PrescanTree.upsweep [One α] [Mul α] (xs : Vector α n) (start count : Nat)
    (valid : start + count ≤ n) : PrescanTree α n :=
  match count with
  | 0 => .empty
  | 1 => .leaf ⟨start, by lia⟩ xs[start]
  | count + 2 =>
    let half := (count + 2) / 2
    join (upsweep xs start half (by dsimp [half]; lia))
      (upsweep xs (start + half) (count + 2 - half) (by dsimp [half]; lia))
termination_by count
decreasing_by all_goals dsimp [half]; lia

private def PrescanTree.downsweep [One α] [Mul α] :
    PrescanTree α n → α → Vector α n → Vector α n
  | .empty, _, out => out
  | .leaf index _, acc, out => out.set index.val acc index.isLt
  | .node _ left right, acc, out =>
    right.downsweep (acc * left.total) (left.downsweep acc out)

private theorem extract_prod_split [Monoid α] (xs : Array α) {start mid stop : Nat}
    (left : start ≤ mid) (right : mid ≤ stop) :
    (xs.extract start stop).prod = (xs.extract start mid).prod * (xs.extract mid stop).prod := by
  rw [← Array.prod_append, Array.extract_append_extract,
    Nat.min_eq_left left, Nat.max_eq_right right]

private theorem PrescanTree.upsweep_spec [Monoid α] (xs : Vector α n) (start count : Nat)
    (valid : start + count ≤ n) :
    (upsweep xs start count valid).total = (xs.toArray.extract start (start + count)).prod ∧
      ∀ (acc : α) (out : Vector α n) (i : Nat) (hi : i < n),
        ((upsweep xs start count valid).downsweep acc out)[i] =
          if start ≤ i ∧ i < start + count then
            acc * (xs.toArray.extract start i).prod else out[i] := by
  induction count using Nat.strong_induction_on generalizing start with
  | ind count ih =>
    match count with
    | 0 => simp [upsweep, total, downsweep, Array.extract_empty_of_stop_le_start le_rfl]
    | 1 =>
      have singleton : xs.toArray.extract start (start + 1) = #[xs[start]] := by
        rw [Array.extract_succ_right (by lia) (by simpa using (show start < n by lia)),
          Array.extract_empty_of_stop_le_start le_rfl]
        rfl
      constructor
      · simp [upsweep, total, singleton]
      · intro acc out i hi
        simp only [upsweep, downsweep, Vector.getElem_set]
        by_cases h : start = i
        · subst i
          simp [Array.extract_empty_of_stop_le_start le_rfl]
        · have outside : ¬ (start ≤ i ∧ i < start + 1) := by lia
          simp [h, outside]
    | count + 2 =>
      let half := (count + 2) / 2
      have hhalf : half < count + 2 := by dsimp [half]; lia
      have hrest : count + 2 - half < count + 2 := by dsimp [half]; lia
      have hend : start + half + (count + 2 - half) = start + (count + 2) := by
        dsimp [half]; lia
      obtain ⟨leftTotal, leftScan⟩ := ih half hhalf start (by lia)
      obtain ⟨rightTotal, rightScan⟩ := ih (count + 2 - half) hrest (start + half) (by lia)
      rw [upsweep]
      change (join (upsweep xs start half _) (upsweep xs (start + half) _ _)).total = _ ∧ _
      constructor
      · change (upsweep xs start half _).total *
          (upsweep xs (start + half) (count + 2 - half) _).total = _
        rw [leftTotal, rightTotal, hend]
        exact (extract_prod_split xs.toArray (by lia) (by lia)).symm
      · intro acc out i hi
        change ((upsweep xs (start + half) (count + 2 - half) _).downsweep
          (acc * (upsweep xs start half _).total)
          ((upsweep xs start half _).downsweep acc out))[i] = _
        rw [rightScan, leftScan, leftTotal, hend]
        by_cases hr : start + half ≤ i ∧ i < start + (count + 2)
        · have inside : start ≤ i ∧ i < start + (count + 2) := by lia
          rw [ite_eq_left hr, ite_eq_left inside]
          rw [extract_prod_split xs.toArray (by lia : start ≤ start + half) hr.1,
            mul_assoc]
        · by_cases hl : start ≤ i ∧ i < start + half
          · have inside : start ≤ i ∧ i < start + (count + 2) := by lia
            simp [hl, inside]
          · have outside : ¬ (start ≤ i ∧ i < start + (count + 2)) := by lia
            simp [hr, hl, outside]

/-- Write exclusive products of `xs[start … start + count)` into the corresponding cells of
`out`, beginning with `init`. The input and output are fixed-size arrays, and every indexed
read and write is checked. The other output cells are preserved. -/
def prescanRange [Monoid α] (xs : Vector α n) (start count : Nat) (init : α)
    (out : Vector α n) (valid : start + count ≤ n) : Vector α n :=
  (PrescanTree.upsweep xs start count valid).downsweep init out

/-- Inside the selected range, the output is the incoming product followed by all preceding
inputs in their original order. Every other output cell retains its original value. -/
theorem getElem_prescanRange [Monoid α] (xs : Vector α n) (start count : Nat) (init : α)
    (out : Vector α n) (valid : start + count ≤ n) (i : Nat) (hi : i < n) :
    (prescanRange xs start count init out valid)[i] =
      if start ≤ i ∧ i < start + count then
        init * (xs.toArray.extract start i).prod else out[i] :=
  (PrescanTree.upsweep_spec xs start count valid).2 init out i hi

/-- Scans with fixed input arrays and disjoint output ranges commute. This is a functional
statement about their writes; it does not posit a concurrent runtime or memory model. -/
theorem prescanRange_comm [Monoid α] (xs ys : Vector α n) (a ac b bc : Nat) (x y : α)
    (out : Vector α n) (ha : a + ac ≤ n) (hb : b + bc ≤ n)
    (disjoint : Disjoint (Set.Ico a (a + ac)) (Set.Ico b (b + bc))) :
    prescanRange xs a ac x (prescanRange ys b bc y out hb) ha =
      prescanRange ys b bc y (prescanRange xs a ac x out ha) hb := by
  ext i hi
  simp only [getElem_prescanRange]
  by_cases h : a ≤ i ∧ i < a + ac
  · have h' : ¬ (b ≤ i ∧ i < b + bc) := fun hb => Set.disjoint_left.mp disjoint h hb
    simp [h, h']
  · simp [h]

/-- Exclusive prefix products of a fixed-size array, computed by indexed upsweep and downsweep.
The first output is `1`; an empty input returns an empty array. -/
def prescan [Monoid α] (xs : Vector α n) : Vector α n :=
  prescanRange xs 0 n 1 xs (by lia)

/-- Each output is the ordered product of all inputs at strictly smaller indices. -/
theorem getElem_prescan [Monoid α] (xs : Vector α n) (i : Nat) (hi : i < n) :
    (prescan xs)[i] = (xs.toArray.extract 0 i).prod := by
  simp [prescan, getElem_prescanRange, hi]

end Cslib.Algorithms.Lean
