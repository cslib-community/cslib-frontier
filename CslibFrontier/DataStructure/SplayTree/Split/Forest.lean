/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SearchTree.Traversal
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Fin.Basic

/-!
# Ordered split forests and preorder serialization

This module models chronological binary-search-tree split operations over a dynamic forest of
independent components (`Forest α σ`), where internal `cut` nodes store deleted pivots and leaves
hold live component states (`σ`).

## Main definitions

* `Cslib.DataStructure.SplayTree.Split.SplitOutcome`: left state, right state, and charged cost
  produced by splitting a single component.
* `Cslib.DataStructure.SplayTree.Split.Forest`: ordered forest of live components separated by
  previously deleted pivots.
* `Cslib.DataStructure.SplayTree.Split.Forest.step`, `Forest.run`, `Forest.map`: single-step
  split execution, multi-step chronological execution, and order-preserving relabeling.

## Main results

* `Cslib.DataStructure.SplayTree.Split.Forest.run_component_cons`: recurrence for the first split
  on a component and its two projected sub-runs.
* `Cslib.DataStructure.SplayTree.Split.Forest.run_cost_le_of_le`: cost monotonicity across split
  operations with matching child states.
* `Cslib.DataStructure.SplayTree.Split.Forest.run_map`: invariance of `Forest.run` under
  order-preserving relabeling.
* `Cslib.DataStructure.SplayTree.Split.splitTree_induct`: strong-induction principle for
  chronological pivot-tree splitting.
* `Cslib.DataStructure.SplayTree.Split.Forest.exists_full_preorder_cost_ge`: any chronological
  split schedule on `Fin n` is bounded in cost by a full `SearchTree.Ordered` preorder schedule.
-/

public section

namespace Cslib.DataStructure.SplayTree.Split

open Cslib.DataStructure.SearchTree (elements Ordered mem_elements_node preorder
  mem_preorder_iff_mem_elements)

/-- Result of splitting a single component at a pivot: left child state, right child state, and
charged cost. -/
structure SplitOutcome (σ : Type*) where
  /-- State of the left component (keys strictly less than the pivot). -/
  left : σ
  /-- State of the right component (keys strictly greater than the pivot). -/
  right : σ
  /-- Local cost charged by this split operation. -/
  cost : ℕ
  deriving DecidableEq, Repr

/-- An ordered split forest: leaves (`component`) hold live component states, while internal
separators (`cut`) route subsequent splits to keys strictly below or above deleted pivots. -/
inductive Forest (α σ : Type*) where
  /-- Live component holding state `state`. -/
  | component (state : σ)
  /-- Internal separator at deleted pivot `pivot` with left and right sub-forests. -/
  | cut (pivot : α) (left right : Forest α σ)
  deriving DecidableEq, Repr

namespace Forest

section Execution

variable {α σ : Type*} [LinearOrder α]

/-- Split the component containing `x` using `op` and charge its local cost. Revisiting an
already-deleted pivot produces no change and costs `0`. -/
@[expose] def step (op : σ → α → SplitOutcome σ) : Forest α σ → α → Forest α σ × ℕ
  | .component s, x =>
      let res := op s x
      (.cut x (.component res.left) (.component res.right), res.cost)
  | .cut p l r, x =>
      if x < p then
        let (l', c) := step op l x
        (.cut p l' r, c)
      else if p < x then
        let (r', c) := step op r x
        (.cut p l r', c)
      else (.cut p l r, 0)

/-- Final forest and sum of operation costs along a chronological sequence of pivots. -/
@[expose] def run (op : σ → α → SplitOutcome σ) (f : Forest α σ) : List α → Forest α σ × ℕ
  | [] => (f, 0)
  | x :: xs =>
      let (f', c) := step op f x
      let (f'', d) := run op f' xs
      (f'', c + d)

private theorem run_cut (op : σ → α → SplitOutcome σ) (p : α) (l r : Forest α σ) (xs : List α) :
    run op (.cut p l r) xs =
      (.cut p (run op l (xs.filter (· < p))).1 (run op r (xs.filter (p < ·))).1,
        (run op l (xs.filter (· < p))).2 + (run op r (xs.filter (p < ·))).2) := by
  induction xs generalizing l r with
  | nil => simp [run]
  | cons x xs ih =>
    rcases lt_trichotomy x p with h | rfl | h
    · simp [run, step, h, not_lt_of_gt h, ih, Nat.add_assoc]
    · simp [run, step, ih]
    · simp [run, step, h, not_lt_of_gt h, ih, Nat.add_left_comm]

/-- Recurrence for the first split on a component and its two projected sub-runs. -/
theorem run_component_cons (op : σ → α → SplitOutcome σ) (s : σ) (x : α) (xs : List α) :
    run op (.component s) (x :: xs) =
      (.cut x (run op (.component (op s x).left) (xs.filter (· < x))).1
          (run op (.component (op s x).right) (xs.filter (x < ·))).1,
        (op s x).cost + ((run op (.component (op s x).left) (xs.filter (· < x))).2 +
          (run op (.component (op s x).right) (xs.filter (x < ·))).2)) := by
  simp only [run, step, run_cut]

private theorem cost_prefix_le (op : σ → α → SplitOutcome σ) (f : Forest α σ) (xs ys : List α) :
    (run op f xs).2 ≤ (run op f (xs ++ ys)).2 := by
  induction xs generalizing f with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [List.cons_append, run]
    exact Nat.add_le_add_left (ih _) _

/-- If two split operations always agree on child states and `op₁` charges at most `op₂`, then
`run op₁` costs at most `run op₂`. -/
theorem run_cost_le_of_le {op₁ op₂ : σ → α → SplitOutcome σ}
    (hle : ∀ s x, (op₁ s x).left = (op₂ s x).left ∧ (op₁ s x).right = (op₂ s x).right ∧
      (op₁ s x).cost ≤ (op₂ s x).cost)
    (f : Forest α σ) (xs : List α) :
    (run op₁ f xs).2 ≤ (run op₂ f xs).2 := by
  have hstep : ∀ (f : Forest α σ) (x : α),
      (step op₁ f x).1 = (step op₂ f x).1 ∧ (step op₁ f x).2 ≤ (step op₂ f x).2 := by
    intro f x
    induction f with
    | component s =>
      obtain ⟨hl, hr, hc⟩ := hle s x
      simp [step, hl, hr, hc]
    | cut p l r ihl ihr =>
      simp only [step]
      split_ifs with h1 h2
      · exact ⟨congrArg (cut p · r) ihl.1, ihl.2⟩
      · exact ⟨congrArg (cut p l ·) ihr.1, ihr.2⟩
      · exact ⟨rfl, le_rfl⟩
  induction xs generalizing f with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [run]
    obtain ⟨hf, hc⟩ := hstep f x
    have htail := ih (step op₂ f x).1
    rw [hf]
    omega

end Execution

section Map

variable {α β σ τ : Type*} [LinearOrder α] [LinearOrder β]

/-- Map pivot and component-state functions over a `Forest`. -/
@[expose] def map (f : α → β) (g : σ → τ) : Forest α σ → Forest β τ
  | .component s => .component (g s)
  | .cut p l r => .cut (f p) (l.map f g) (r.map f g)

private theorem step_map (e : α ↪o β) (g : σ → τ)
    {op₁ : σ → α → SplitOutcome σ} {op₂ : τ → β → SplitOutcome τ}
    (hop : ∀ s x, op₂ (g s) (e x) =
      ⟨g (op₁ s x).left, g (op₁ s x).right, (op₁ s x).cost⟩)
    (f : Forest α σ) (x : α) :
    step op₂ (f.map e g) (e x) =
      ((step op₁ f x).1.map e g, (step op₁ f x).2) := by
  induction f with
  | component s => simp [step, map, hop]
  | cut p l r ihl ihr =>
    simp only [map, step, e.lt_iff_lt]
    split_ifs with h1 h2
    · simp [ihl, map]
    · simp [ihr, map]
    · simp [map]

/-- `Forest.run` commutes with order-embedding relabeling of pivots and state maps. -/
theorem run_map (e : α ↪o β) (g : σ → τ)
    {op₁ : σ → α → SplitOutcome σ} {op₂ : τ → β → SplitOutcome τ}
    (hop : ∀ s x, op₂ (g s) (e x) =
      ⟨g (op₁ s x).left, g (op₁ s x).right, (op₁ s x).cost⟩)
    (f : Forest α σ) (xs : List α) :
    run op₂ (f.map e g) (xs.map e) = ((run op₁ f xs).1.map e g, (run op₁ f xs).2) := by
  induction xs generalizing f with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [List.map_cons, run, step_map e g hop, ih]

end Map

end Forest

section SplitTree

variable {α : Type*} [LinearOrder α]

private def splitTree : List α → BinaryTree α
  | [] => .nil
  | x :: xs => .node x (splitTree (xs.filter (· < x))) (splitTree (xs.filter (x < ·)))
termination_by xs => xs.length
decreasing_by all_goals
  simp only [List.length_unattach]
  exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans_eq List.length_attach)

/-- Strong-induction principle matching the recursive `(< p)` / `(p < ·)` structure of
`splitTree`. -/
theorem splitTree_induct (P : List α → Prop) (hnil : P [])
    (hcons : ∀ p xs, P (xs.filter (· < p)) → P (xs.filter (p < ·)) → P (p :: xs))
    (xs : List α) : P xs := by
  suffices ∀ n (ys : List α), ys.length ≤ n → P ys from this xs.length xs le_rfl
  intro n
  induction n with
  | zero =>
    intro ys hy
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hy)
    exact hnil
  | succ n ih =>
    intro ys hy
    cases ys with
    | nil => exact hnil
    | cons p xs =>
      exact hcons p xs
        (ih _ ((List.length_filter_le _ _).trans (by simpa using hy)))
        (ih _ ((List.length_filter_le _ _).trans (by simpa using hy)))

private theorem mem_elements_splitTree (a : α) (xs : List α) :
    a ∈ elements (splitTree xs) ↔ a ∈ xs := by
  induction xs using splitTree_induct with
  | hnil => simp [splitTree, elements]
  | hcons p xs ihl ihr =>
    rw [splitTree]
    simp only [mem_elements_node, ihl, ihr, List.mem_filter, decide_eq_true_eq, List.mem_cons]
    grind

private theorem ordered_splitTree (xs : List α) : Ordered (splitTree xs) := by
  induction xs using splitTree_induct with
  | hnil => simp [splitTree, Ordered]
  | hcons p xs ihl ihr =>
    rw [splitTree]
    refine ⟨ihl, ihr, ?_, ?_⟩
    · intro a ha
      simpa using (List.mem_filter.mp ((mem_elements_splitTree a _).mp ha)).2
    · intro a ha
      simpa using (List.mem_filter.mp ((mem_elements_splitTree a _).mp ha)).2

private theorem filter_sides (p : α) (l r : List α)
    (below : ∀ a ∈ l, a < p) (above : ∀ a ∈ r, p < a) :
    (l ++ r).filter (· < p) = l ∧ (l ++ r).filter (p < ·) = r := by
  have ll : l.filter (· < p) = l := List.filter_eq_self.mpr (by simpa using below)
  have rr : r.filter (p < ·) = r := List.filter_eq_self.mpr (by simpa using above)
  have lr : l.filter (p < ·) = [] := List.filter_eq_nil_iff.mpr fun a ha =>
    by simpa using not_lt_of_gt (below a ha)
  have rl : r.filter (· < p) = [] := List.filter_eq_nil_iff.mpr fun a ha =>
    by simpa using not_lt_of_gt (above a ha)
  simp [List.filter_append, ll, rr, lr, rl]

private theorem run_preorder_splitTree {σ : Type*} (op : σ → α → SplitOutcome σ)
    (s : σ) (xs : List α) :
    Forest.run op (.component s) (preorder (splitTree xs)) =
      Forest.run op (.component s) xs := by
  induction xs using splitTree_induct generalizing s with
  | hnil => simp [splitTree]
  | hcons p xs ihl ihr =>
    have hl : ∀ a ∈ preorder (splitTree (xs.filter (· < p))), a < p := fun a ha => by
      simpa using (List.mem_filter.mp
        ((mem_elements_splitTree a _).mp (mem_preorder_iff_mem_elements.mp ha))).2
    have hr : ∀ a ∈ preorder (splitTree (xs.filter (p < ·))), p < a := fun a ha => by
      simpa using (List.mem_filter.mp
        ((mem_elements_splitTree a _).mp (mem_preorder_iff_mem_elements.mp ha))).2
    obtain ⟨left, right⟩ := filter_sides p _ _ hl hr
    rw [splitTree]
    simp only [preorder, Forest.run_component_cons, left, right, ihl, ihr]

/-- Every partial chronological schedule on `Fin n` is bounded in cost by the preorder traversal
of a full `SearchTree.Ordered` tree on `Fin n`. -/
theorem Forest.exists_full_preorder_cost_ge {σ : Type*} {n : ℕ}
    (op : σ → Fin n → SplitOutcome σ) (s : σ) (xs : List (Fin n)) :
    ∃ u : BinaryTree (Fin n), Ordered u ∧ elements u = Finset.univ ∧
      (Forest.run op (.component s) xs).2 ≤
        (Forest.run op (.component s) (preorder u)).2 := by
  let ys := xs ++ List.finRange n
  refine ⟨splitTree ys, ordered_splitTree ys, ?_, ?_⟩
  · ext a
    simp only [Finset.mem_univ, iff_true, mem_elements_splitTree]
    exact List.mem_append_right xs (List.mem_finRange a)
  · rw [run_preorder_splitTree]
    exact Forest.cost_prefix_le op (.component s) xs (List.finRange n)

end SplitTree

end Cslib.DataStructure.SplayTree.Split
