/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel

/-!
# Grafting a pair of leaves onto a weighted tree

An independent construction for the converse direction of [MaclaganSturmfels2014],
Lemma 4.3.6, p. 173. Instead of subdividing an existing edge, we expect the
recursive call to have already moved the retained leaf to the attachment point.
The two new edges may have length zero. The recursive construction appears in
`Reconstruct`.
-/

public section

namespace Cslib.Algorithms.Lean.TreeReconstruction

/-- A rooted binary tree with labelled leaves and nonnegative rational edge lengths.
The root only orients the edges. A reconstruction uses distinct leaf labels. -/
inductive WeightedTree (α : Type*) where
  /-- A single labelled vertex. -/
  | leaf (label : α)
  /-- Join the roots of two trees to a fresh root by edges of lengths `x` and `y`. -/
  | fork (x : ℚ≥0) (left : WeightedTree α) (y : ℚ≥0) (right : WeightedTree α)

namespace WeightedTree

variable {α : Type*}

/-- Leaf labels in traversal order, retaining multiplicities. -/
@[expose] def leaves : WeightedTree α → List α
  | leaf a => [a]
  | fork _ l _ r => l.leaves ++ r.leaves

variable [DecidableEq α]

/-- An edge of length `w` above the leaves `s` contributes exactly when it separates
the endpoints. -/
@[expose] def crossing (w : ℚ≥0) (s : List α) (a b : α) : ℚ :=
  if decide (a ∈ s) = decide (b ∈ s) then 0 else w

/-- Sum the lengths of edges separating `a` from `b`. For distinct leaf labels these
are exactly the edges of their unique path. Absent labels are placed at the root. -/
@[expose] def pathLength : WeightedTree α → α → α → ℚ
  | leaf _, _, _ => 0
  | fork x l y r, a, b =>
    l.pathLength a b + r.pathLength a b + crossing x l.leaves a b + crossing y r.leaves a b

/-- Replace each leaf labelled `j` with a fork carrying the new leaf `i` and the
retained leaf `j`, in that order. -/
def graft (t : WeightedTree α) (i j : α) (x y : ℚ≥0) : WeightedTree α :=
  match t with
  | leaf a => if a = j then fork x (leaf i) y (leaf j) else leaf a
  | fork u l v r => fork u (l.graft i j x y) v (r.graft i j x y)

private theorem crossing_project {s s' : List α} {i j : α} (hi : i ∉ s)
    (p : s'.Perm (if j ∈ s then i :: s else s)) (w : ℚ≥0) (a b : α) :
    crossing w s' a b = crossing w s (if a = i then j else a) (if b = i then j else b) := by
  have mem (z : α) : z ∈ s' ↔ (if z = i then j else z) ∈ s := by
    rw [p.mem_iff]
    by_cases hj : j ∈ s <;> by_cases hz : z = i <;> simp [hj, hz, hi]
  simp only [crossing, mem]

private theorem graft_spec_conditional (t : WeightedTree α) {i j : α} (x y : ℚ≥0)
    (hn : t.leaves.Nodup) (hi : i ∉ t.leaves) :
    (t.graft i j x y).leaves.Perm (if j ∈ t.leaves then i :: t.leaves else t.leaves) ∧
    ∀ a b, (t.graft i j x y).pathLength a b =
      t.pathLength (if a = i then j else a) (if b = i then j else b) +
        (if j ∈ t.leaves then crossing x [i] a b + crossing y [j] a b else 0) := by
  induction t with
  | leaf z =>
    by_cases hz : z = j
    · subst z
      simp [graft, leaves, pathLength]
    · simp [graft, leaves, pathLength, hz, Ne.symm hz]
  | fork u l v r ihl ihr =>
    simp only [leaves, List.nodup_append, List.mem_append, not_or] at hn hi
    obtain ⟨nl, nr, disj⟩ := hn
    obtain ⟨pl, dl⟩ := ihl nl hi.1
    obtain ⟨pr, dr⟩ := ihr nr hi.2
    have not_right (hl : j ∈ l.leaves) : j ∉ r.leaves := fun hr => disj j hl j hr rfl
    simp only [graft, leaves, List.mem_append]
    refine ⟨?_, fun a b => ?_⟩
    · have p := pl.append pr
      by_cases hl : j ∈ l.leaves
      · simpa [hl, not_right hl] using p
      · by_cases hr : j ∈ r.leaves
        · simp only [hl, hr, false_or, ite_false, ite_true] at p ⊢
          exact p.trans List.perm_middle
        · simpa [hl, hr] using p
    · rw [pathLength, pathLength, dl, dr, crossing_project hi.1 pl, crossing_project hi.2 pr]
      by_cases hl : j ∈ l.leaves
      · simp only [hl, not_right hl, true_or, ite_true, ite_false]
        abel
      · simp only [hl, false_or, ite_false]
        abel

/-- Grafting adds exactly one label. Every old edge sees the new label as `j`,
and only the two new pendant edges can contribute additional length. This also
covers coincident endpoints and zero limbs. -/
theorem graft_spec (t : WeightedTree α) {i j : α} (x y : ℚ≥0)
    (hn : t.leaves.Nodup) (hi : i ∉ t.leaves) (hj : j ∈ t.leaves) :
    (t.graft i j x y).leaves.Perm (i :: t.leaves) ∧
    ∀ a b, (t.graft i j x y).pathLength a b =
      t.pathLength (if a = i then j else a) (if b = i then j else b) +
        crossing x [i] a b + crossing y [j] a b := by
  simpa only [ite_eq_left hj, add_assoc] using graft_spec_conditional t (j := j) x y hn hi

-- Graft on the right with a zero retained limb. The left sibling path is unchanged.
private def sample : WeightedTree ℕ :=
  (fork 2 (fork 1 (leaf 0) 3 (leaf 1)) 4 (leaf 2)).graft 3 2 5 0

example : sample.leaves = [0, 1, 3, 2] := by decide +kernel
example : sample.pathLength 0 1 = 4 := by decide +kernel
example : sample.pathLength 0 3 = 12 := by decide +kernel
example : sample.pathLength 3 2 = 5 := by decide +kernel
example : sample.pathLength 3 3 = 0 := by decide +kernel
example : ((leaf 0 : WeightedTree ℕ).graft 1 0 0 0).pathLength 0 1 = 0 := by decide +kernel

end WeightedTree

end Cslib.Algorithms.Lean.TreeReconstruction
