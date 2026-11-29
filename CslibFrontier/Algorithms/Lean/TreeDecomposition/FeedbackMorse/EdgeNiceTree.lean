/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Algorithms.Lean.TreeDecomposition.FeedbackMorse.Basic
import Mathlib.Tactic

/-!
# Edge-Refined Nice Tree Decompositions and Boundary Order Surgery

Refines rooted nice tree decompositions (`SimpleGraph.NiceTreeDecomposition`) with unary
arc-introduction nodes (`EdgeNiceTree`) for loopless digraphs and provides boundary-order
insertion and merging combinators for treewidth dynamic programming.

## Main definitions
* `EdgeNiceTree`, `EdgeNiceTree.Valid`, `refineNiceTree`, `extendOrderIntro`, `mergeAlongBoundary`.

## Main results
* `refineNiceTree_decomposition`: width-preserving linear-size refinement to a valid `EdgeNiceTree`.
-/

public section

namespace Cslib.Algorithms.Lean.TreeDecomposition.FeedbackMorse

/-! ### Sublist index-order preservation and `insertIdx` filtering -/

/-- Along any sublist of a duplicate-free list, relative `idxOf` order is preserved for elements of
the sublist. -/
theorem sublist_idxOf_lt_iff {V : Type*} [DecidableEq V] {l₁ l₂ : List V}
    (hsub : l₁.Sublist l₂) (hnodup : l₂.Nodup) {a b : V} (ha : a ∈ l₁) (hb : b ∈ l₁) :
    l₁.idxOf a < l₁.idxOf b ↔ l₂.idxOf a < l₂.idxOf b := by
  induction hsub with
  | slnil => simp at ha
  | @cons xs ys x h ih =>
    obtain ⟨hx_not_ys, hys_nodup⟩ := List.nodup_cons.mp hnodup
    have hax : a ≠ x := fun h' => hx_not_ys (h' ▸ h.subset ha)
    have hbx : b ≠ x := fun h' => hx_not_ys (h' ▸ h.subset hb)
    rw [List.idxOf_cons_ne ys hax.symm, List.idxOf_cons_ne ys hbx.symm]
    exact (ih hys_nodup ha hb).trans ⟨Nat.succ_lt_succ, Nat.lt_of_succ_lt_succ⟩
  | @cons_cons xs ys x h ih =>
    obtain ⟨hx_not_ys, hys_nodup⟩ := List.nodup_cons.mp hnodup
    have hx_not_xs : x ∉ xs := fun hmem => hx_not_ys (h.subset hmem)
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · simp
    · have hba : b ≠ a := fun h' => hx_not_xs (h' ▸ hb')
      rw [List.idxOf_cons_self, List.idxOf_cons_self,
        List.idxOf_cons_ne xs hba.symm, List.idxOf_cons_ne ys hba.symm]
      simp
    · have hab : a ≠ b := fun h' => hx_not_xs (h' ▸ ha')
      rw [List.idxOf_cons_self, List.idxOf_cons_self,
        List.idxOf_cons_ne xs hab.symm, List.idxOf_cons_ne ys hab.symm]
      simp
    · have hax : a ≠ x := fun h' => hx_not_xs (h' ▸ ha')
      have hbx : b ≠ x := fun h' => hx_not_xs (h' ▸ hb')
      rw [List.idxOf_cons_ne xs hax.symm, List.idxOf_cons_ne xs hbx.symm,
        List.idxOf_cons_ne ys hax.symm, List.idxOf_cons_ne ys hbx.symm]
      exact ⟨fun hlt => Nat.succ_lt_succ ((ih hys_nodup ha' hb').mp (Nat.lt_of_succ_lt_succ hlt)),
        fun hlt => Nat.succ_lt_succ ((ih hys_nodup ha' hb').mpr (Nat.lt_of_succ_lt_succ hlt))⟩

/-- Filtering `g.insertIdx i v` away from `v` recovers `g` whenever `v ∉ g` and `i ≤ g.length`. -/
theorem filter_ne_insertIdx {V : Type*} [DecidableEq V] {g : List V} {v : V} (hv : v ∉ g) :
    ∀ {i : ℕ}, i ≤ g.length → (g.insertIdx i v).filter (· ≠ v) = g := by
  induction g with
  | nil =>
    intro i hi
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simp
  | cons a gs ih =>
    intro i hi
    have hav : a ≠ v := fun h => hv (h ▸ List.mem_cons_self)
    have hv_gs : v ∉ gs := fun h => hv (List.mem_cons_of_mem a h)
    cases i with
    | zero =>
      simp only [List.insertIdx_zero, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, hav, not_false_eq_true, decide_true]
      congr 1
      exact List.filter_eq_self.mpr fun x hx => decide_eq_true (fun hxv => hv_gs (hxv ▸ hx))
    | succ j =>
      simp only [List.length_cons] at hi
      rw [List.insertIdx_succ_cons, List.filter_cons_of_pos (by simp [hav]),
        ih hv_gs (Nat.le_of_succ_le_succ hi)]

/-! ### Edge-refined nice tree decompositions (`EdgeNiceTree`) and `(T1)`–`(T5)` -/

/-- Rooted nice tree decomposition syntax refined with unary `introduceEdge u v` nodes. -/
inductive EdgeNiceTree (V : Type*) where
  | leaf : EdgeNiceTree V
  | introduceVertex (v : V) (child : EdgeNiceTree V) : EdgeNiceTree V
  | introduceEdge (u v : V) (child : EdgeNiceTree V) : EdgeNiceTree V
  | forgetVertex (v : V) (child : EdgeNiceTree V) : EdgeNiceTree V
  | join (left right : EdgeNiceTree V) : EdgeNiceTree V
  deriving DecidableEq, Repr

namespace EdgeNiceTree

variable {V : Type*}

/-- Number of nodes in an `EdgeNiceTree`. -/
@[expose] def size : EdgeNiceTree V → ℕ
  | .leaf => 1
  | .introduceVertex _ c => c.size + 1
  | .introduceEdge _ _ c => c.size + 1
  | .forgetVertex _ c => c.size + 1
  | .join l r => l.size + r.size + 1

@[simp] theorem size_leaf : (leaf : EdgeNiceTree V).size = 1 := rfl
@[simp] theorem size_introduceVertex (v : V) (c : EdgeNiceTree V) :
    (introduceVertex v c).size = c.size + 1 := rfl
@[simp] theorem size_introduceEdge (u v : V) (c : EdgeNiceTree V) :
    (introduceEdge u v c).size = c.size + 1 := rfl
@[simp] theorem size_forgetVertex (v : V) (c : EdgeNiceTree V) :
    (forgetVertex v c).size = c.size + 1 := rfl
@[simp] theorem size_join (l r : EdgeNiceTree V) :
    (join l r).size = l.size + r.size + 1 := rfl

/-- Single directed arc digraph `(u, v)`. -/
@[expose] def singleArc (u v : V) : _root_.Digraph V where
  Adj a b := a = u ∧ b = v

@[simp]
theorem singleArc_adj (u v a b : V) : (singleArc u v).Adj a b ↔ a = u ∧ b = v :=
  Iff.rfl

/-- Processed subgraph `G_t` at node `t`, consisting of all arcs introduced in the subtree
of `t`. -/
@[expose] def processedGraph : EdgeNiceTree V → _root_.Digraph V
  | .leaf => ⊥
  | .introduceVertex _ c => c.processedGraph
  | .introduceEdge u v c => c.processedGraph ⊔ singleArc u v
  | .forgetVertex _ c => c.processedGraph
  | .join l r => l.processedGraph ⊔ r.processedGraph

@[simp] theorem processedGraph_leaf : (leaf : EdgeNiceTree V).processedGraph = ⊥ := rfl
@[simp] theorem processedGraph_introduceVertex (v : V) (c : EdgeNiceTree V) :
    (introduceVertex v c).processedGraph = c.processedGraph := rfl
@[simp] theorem processedGraph_introduceEdge (u v : V) (c : EdgeNiceTree V) :
    (introduceEdge u v c).processedGraph = c.processedGraph ⊔ singleArc u v := rfl
@[simp] theorem processedGraph_forgetVertex (v : V) (c : EdgeNiceTree V) :
    (forgetVertex v c).processedGraph = c.processedGraph := rfl
@[simp] theorem processedGraph_join (l r : EdgeNiceTree V) :
    (join l r).processedGraph = l.processedGraph ⊔ r.processedGraph := rfl

section Decidable

variable [DecidableEq V]

/-- Bag `X_t` at the root of `t`. -/
@[expose] def bag : EdgeNiceTree V → Finset V
  | .leaf => ∅
  | .introduceVertex v c => insert v c.bag
  | .introduceEdge _ _ c => c.bag
  | .forgetVertex v c => c.bag.erase v
  | .join l _ => l.bag

@[simp] theorem bag_leaf : (leaf : EdgeNiceTree V).bag = ∅ := rfl
@[simp] theorem bag_introduceVertex (v : V) (c : EdgeNiceTree V) :
    (introduceVertex v c).bag = insert v c.bag := rfl
@[simp] theorem bag_introduceEdge (u v : V) (c : EdgeNiceTree V) :
    (introduceEdge u v c).bag = c.bag := rfl
@[simp] theorem bag_forgetVertex (v : V) (c : EdgeNiceTree V) :
    (forgetVertex v c).bag = c.bag.erase v := rfl
@[simp] theorem bag_join (l r : EdgeNiceTree V) :
    (join l r).bag = l.bag := rfl

/-- Maximum bag cardinality across all nodes of `t`. -/
@[expose] def maxBagCard : EdgeNiceTree V → ℕ
  | .leaf => 0
  | .introduceVertex v c => max (insert v c.bag).card c.maxBagCard
  | .introduceEdge _ _ c => max c.bag.card c.maxBagCard
  | .forgetVertex v c => max (c.bag.erase v).card c.maxBagCard
  | .join l r => max l.bag.card (max l.maxBagCard r.maxBagCard)

@[simp] theorem maxBagCard_leaf : (leaf : EdgeNiceTree V).maxBagCard = 0 := rfl
@[simp] theorem maxBagCard_introduceVertex (v : V) (c : EdgeNiceTree V) :
    (introduceVertex v c).maxBagCard = max (insert v c.bag).card c.maxBagCard := rfl
@[simp] theorem maxBagCard_introduceEdge (u v : V) (c : EdgeNiceTree V) :
    (introduceEdge u v c).maxBagCard = max c.bag.card c.maxBagCard := rfl
@[simp] theorem maxBagCard_forgetVertex (v : V) (c : EdgeNiceTree V) :
    (forgetVertex v c).maxBagCard = max (c.bag.erase v).card c.maxBagCard := rfl
@[simp] theorem maxBagCard_join (l r : EdgeNiceTree V) :
    (join l r).maxBagCard = max l.bag.card (max l.maxBagCard r.maxBagCard) := rfl

/-- Width of `t`: largest bag size minus one. -/
@[expose] def width (t : EdgeNiceTree V) : ℕ :=
  t.maxBagCard - 1

theorem width_eq_maxBagCard_sub_one (t : EdgeNiceTree V) : t.width = t.maxBagCard - 1 := rfl

theorem bag_card_le_maxBagCard (t : EdgeNiceTree V) : t.bag.card ≤ t.maxBagCard := by
  cases t <;> simp

/-- Subtree vertex set `W_t`. -/
@[expose] def subtreeVerts : EdgeNiceTree V → Finset V
  | .leaf => ∅
  | .introduceVertex v c => insert v c.subtreeVerts
  | .introduceEdge _ _ c => c.subtreeVerts
  | .forgetVertex _ c => c.subtreeVerts
  | .join l r => l.subtreeVerts ∪ r.subtreeVerts

@[simp] theorem subtreeVerts_leaf : (leaf : EdgeNiceTree V).subtreeVerts = ∅ := rfl
@[simp] theorem subtreeVerts_introduceVertex (v : V) (c : EdgeNiceTree V) :
    (introduceVertex v c).subtreeVerts = insert v c.subtreeVerts := rfl
@[simp] theorem subtreeVerts_introduceEdge (u v : V) (c : EdgeNiceTree V) :
    (introduceEdge u v c).subtreeVerts = c.subtreeVerts := rfl
@[simp] theorem subtreeVerts_forgetVertex (v : V) (c : EdgeNiceTree V) :
    (forgetVertex v c).subtreeVerts = c.subtreeVerts := rfl
@[simp] theorem subtreeVerts_join (l r : EdgeNiceTree V) :
    (join l r).subtreeVerts = l.subtreeVerts ∪ r.subtreeVerts := rfl

theorem bag_subset_subtreeVerts (t : EdgeNiceTree V) : t.bag ⊆ t.subtreeVerts := by
  induction t with
  | leaf => exact Finset.Subset.rfl
  | introduceVertex v _ ih => exact Finset.insert_subset_insert v ih
  | introduceEdge _ _ _ ih => exact ih
  | forgetVertex v _ ih => exact (Finset.erase_subset v _).trans ih
  | join _ _ ihL _ => exact ihL.trans Finset.subset_union_left

/-- Structural validity of an `EdgeNiceTree` capturing the nice tree invariants and properties
`(T1)`–`(T5)`. -/
@[expose] def Valid : EdgeNiceTree V → Prop
  | .leaf => True
  | .introduceVertex v c => v ∉ c.subtreeVerts ∧ c.Valid
  | .introduceEdge u v c =>
      u ∈ c.bag ∧ v ∈ c.bag ∧ u ≠ v ∧ ¬ c.processedGraph.Adj u v ∧ c.Valid
  | .forgetVertex v c => v ∈ c.bag ∧ c.Valid
  | .join l r =>
      l.bag = r.bag ∧
      Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts ∧
      (∀ u ∈ l.bag, ∀ v ∈ l.bag, l.processedGraph.Adj u v ↔ r.processedGraph.Adj u v) ∧
      l.Valid ∧ r.Valid

@[simp] theorem valid_leaf : (leaf : EdgeNiceTree V).Valid := trivial
theorem valid_introduceVertex_iff (v : V) (c : EdgeNiceTree V) :
    (introduceVertex v c).Valid ↔ v ∉ c.subtreeVerts ∧ c.Valid := Iff.rfl
theorem valid_introduceEdge_iff (u v : V) (c : EdgeNiceTree V) :
    (introduceEdge u v c).Valid ↔
      u ∈ c.bag ∧ v ∈ c.bag ∧ u ≠ v ∧ ¬ c.processedGraph.Adj u v ∧ c.Valid := Iff.rfl
theorem valid_forgetVertex_iff (v : V) (c : EdgeNiceTree V) :
    (forgetVertex v c).Valid ↔ v ∈ c.bag ∧ c.Valid := Iff.rfl
theorem valid_join_iff (l r : EdgeNiceTree V) :
    (join l r).Valid ↔
      l.bag = r.bag ∧ Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts ∧
      (∀ u ∈ l.bag, ∀ v ∈ l.bag, l.processedGraph.Adj u v ↔ r.processedGraph.Adj u v) ∧
      l.Valid ∧ r.Valid := Iff.rfl

/-- Every arc of `t.processedGraph` is loopless and has both endpoints inside `t.subtreeVerts`. -/
theorem Valid.adj_mem_subtreeVerts {t : EdgeNiceTree V} (ht : t.Valid) {a b : V}
    (hab : t.processedGraph.Adj a b) :
    a ∈ t.subtreeVerts ∧ b ∈ t.subtreeVerts ∧ a ≠ b := by
  induction t with
  | leaf => exact hab.elim
  | introduceVertex _ _ ih =>
    obtain ⟨ha, hb, hne⟩ := ih ht.2 hab
    exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb, hne⟩
  | introduceEdge u v c ih =>
    obtain ⟨hu, hv, hne_uv, _, hc⟩ := ht
    rcases hab with hc_ab | ⟨rfl, rfl⟩
    · exact ih hc hc_ab
    · exact ⟨c.bag_subset_subtreeVerts hu, c.bag_subset_subtreeVerts hv, hne_uv⟩
  | forgetVertex _ _ ih => exact ih ht.2 hab
  | join _ _ ihL ihR =>
    obtain ⟨_, _, _, hl, hr⟩ := ht
    rcases hab with hl_ab | hr_ab
    · obtain ⟨ha, hb, hne⟩ := ihL hl hl_ab
      exact ⟨Finset.mem_union_left _ ha, Finset.mem_union_left _ hb, hne⟩
    · obtain ⟨ha, hb, hne⟩ := ihR hr hr_ab
      exact ⟨Finset.mem_union_right _ ha, Finset.mem_union_right _ hb, hne⟩

/-- `t.processedGraph` is always loopless when `t.Valid`. -/
theorem Valid.isLoopless {t : EdgeNiceTree V} (ht : t.Valid) :
    MorseDigraph.IsLoopless t.processedGraph :=
  fun _ hvv => (ht.adj_mem_subtreeVerts hvv).2.2 rfl

end Decidable

end EdgeNiceTree

/-! ### Refining `SimpleGraph.NiceTreeDecomposition` into `EdgeNiceTree` -/

section Refinement

private def addArcList {V : Type*} : List (V × V) → EdgeNiceTree V → EdgeNiceTree V
  | [], t => t
  | (u, v) :: es, t => .introduceEdge u v (addArcList es t)

private theorem addArcList_bag {V : Type*} [DecidableEq V] (es : List (V × V))
    (t : EdgeNiceTree V) : (addArcList es t).bag = t.bag := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem addArcList_subtreeVerts {V : Type*} [DecidableEq V] (es : List (V × V))
    (t : EdgeNiceTree V) : (addArcList es t).subtreeVerts = t.subtreeVerts := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem addArcList_size {V : Type*} (es : List (V × V)) (t : EdgeNiceTree V) :
    (addArcList es t).size = t.size + es.length := by
  induction es with
  | nil => simp [addArcList]
  | cons _ _ ih =>
    simp only [addArcList, EdgeNiceTree.size, List.length_cons, ih]
    omega

private theorem addArcList_maxBagCard {V : Type*} [DecidableEq V] (es : List (V × V))
    (t : EdgeNiceTree V) : (addArcList es t).maxBagCard = t.maxBagCard := by
  induction es with
  | nil => rfl
  | cons _ _ ih =>
    simp only [addArcList, EdgeNiceTree.maxBagCard, addArcList_bag, ih]
    exact max_eq_right t.bag_card_le_maxBagCard

private theorem addArcList_processedGraph_adj {V : Type*} (es : List (V × V))
    (t : EdgeNiceTree V) (a b : V) :
    (addArcList es t).processedGraph.Adj a b ↔ t.processedGraph.Adj a b ∨ (a, b) ∈ es := by
  induction es with
  | nil => simp [addArcList]
  | cons e _ ih =>
    rcases e with ⟨u, v⟩
    simp only [addArcList, EdgeNiceTree.processedGraph, Digraph.sup_adj, ih,
      EdgeNiceTree.singleArc_adj, List.mem_cons, Prod.mk.injEq]
    tauto

private theorem addArcList_valid {V : Type*} [DecidableEq V] {es : List (V × V)}
    {t : EdgeNiceTree V} (hnodup : es.Nodup) (ht : t.Valid)
    (hes : ∀ p ∈ es, p.1 ∈ t.bag ∧ p.2 ∈ t.bag ∧ p.1 ≠ p.2 ∧ ¬ t.processedGraph.Adj p.1 p.2) :
    (addArcList es t).Valid := by
  induction es with
  | nil => exact ht
  | cons e es ih =>
    rcases e with ⟨u, v⟩
    obtain ⟨hnot_mem, hnd⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hu, hv, hne, hnot_adj⟩ := hes (u, v) (by simp)
    refine ⟨?_, ?_, hne, ?_, ih hnd fun p hp => hes p (List.mem_cons_of_mem _ hp)⟩
    · rw [addArcList_bag]; exact hu
    · rw [addArcList_bag]; exact hv
    · rw [addArcList_processedGraph_adj]
      rintro (hadj | hmem)
      · exact hnot_adj hadj
      · exact hnot_mem hmem

/-- Canonical introduce-edge refinement of a `SimpleGraph.NiceTree V` for a loopless digraph `D`:
immediately above each `introduce v child` node, introduce every arc of `D` between `v` and
`child.bag`. -/
noncomputable def refineNiceTree {V : Type*} [DecidableEq V] (D : _root_.Digraph V) :
    SimpleGraph.NiceTree V → EdgeNiceTree V
  | .leaf => .leaf
  | .introduce v child =>
      let _ : DecidableRel D.Adj := Classical.decRel D.Adj
      let c := refineNiceTree D child
      let bl := child.bag.toList
      let outArcs := (bl.filter fun w => decide (w ≠ v ∧ D.Adj v w)).map fun w => (v, w)
      let inArcs := (bl.filter fun w => decide (w ≠ v ∧ D.Adj w v)).map fun w => (w, v)
      addArcList (outArcs ++ inArcs) (.introduceVertex v c)
  | .forget v child => .forgetVertex v (refineNiceTree D child)
  | .join left right => .join (refineNiceTree D left) (refineNiceTree D right)

/-- Inductive correctness of `refineNiceTree`: preserves bags, subtree vertices, and width, bounds
size by `(2 * maxBagCard + 1) * T.size`, establishes `Valid` (`(T1)`–`(T5)`), and ensures
`processedGraph` equals the induced subdigraph of `D` on `T.subtreeVerts`. -/
theorem refineNiceTree_props {V : Type*} [DecidableEq V] {D : _root_.Digraph V}
    (hD : MorseDigraph.IsLoopless D) {T : SimpleGraph.NiceTree V} (hloc : T.LocalValid)
    (hedge : ∀ ⦃a b : V⦄, (underlyingGraph D).Adj a b →
      a ∈ T.subtreeVerts → b ∈ T.subtreeVerts → T.CoversFinset {a, b}) :
    (refineNiceTree D T).bag = T.bag ∧
    (refineNiceTree D T).subtreeVerts = T.subtreeVerts ∧
    (refineNiceTree D T).maxBagCard = T.maxBagCard ∧
    (refineNiceTree D T).size ≤ (2 * T.maxBagCard + 1) * T.size ∧
    (∀ a b : V, (refineNiceTree D T).processedGraph.Adj a b ↔
      a ∈ T.subtreeVerts ∧ b ∈ T.subtreeVerts ∧ D.Adj a b) ∧
    (refineNiceTree D T).Valid := by
  classical
  induction T with
  | leaf =>
    simp [refineNiceTree, SimpleGraph.NiceTree.bag, SimpleGraph.NiceTree.subtreeVerts,
      SimpleGraph.NiceTree.maxBagCard]
  | introduce v child ih =>
    obtain ⟨hv_not_sub, hc_loc⟩ := hloc
    have hedge_c : ∀ ⦃a b : V⦄, (underlyingGraph D).Adj a b →
        a ∈ child.subtreeVerts → b ∈ child.subtreeVerts → child.CoversFinset {a, b} := by
      intro a b hab ha hb
      rcases hedge hab (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) with hsub | hcov
      · refine SimpleGraph.NiceTree.coversFinset_of_subset_bag fun z hz => ?_
        rcases Finset.mem_insert.mp (hsub hz) with rfl | hzb
        · exfalso
          rcases Finset.mem_insert.mp hz with rfl | h2
          · exact hv_not_sub ha
          · rw [Finset.mem_singleton] at h2; subst h2; exact hv_not_sub hb
        · exact hzb
      · exact hcov
    obtain ⟨hbag, hsubv, hmax, hsz, hadj_c, hval_c⟩ := ih hc_loc hedge_c
    let c := refineNiceTree D child
    let bl := child.bag.toList
    let outArcs := (bl.filter fun w => decide (w ≠ v ∧ D.Adj v w)).map fun w => (v, w)
    let inArcs := (bl.filter fun w => decide (w ≠ v ∧ D.Adj w v)).map fun w => (w, v)
    have href : refineNiceTree D (.introduce v child) =
        addArcList (outArcs ++ inArcs) (.introduceVertex v c) := by
      simp [refineNiceTree, c, bl, outArcs, inArcs]
    rw [href]
    have hout_nd : outArcs.Nodup :=
      ((Finset.nodup_toList _).filter _).map fun _ _ h => by injection h
    have hin_nd : inArcs.Nodup :=
      ((Finset.nodup_toList _).filter _).map fun _ _ h => by injection h
    have hdisj_arcs : ∀ p₁ ∈ outArcs, ∀ p₂ ∈ inArcs, p₁ ≠ p₂ := by
      intro p₁ hp_out p₂ hp_in hp_eq
      subst hp_eq
      obtain ⟨w₁, _, rfl⟩ := List.mem_map.mp hp_out
      obtain ⟨w₂, hw₂, heq⟩ := List.mem_map.mp hp_in
      injection heq with hw₂v _
      exact (decide_eq_true_eq.mp (List.mem_filter.mp hw₂).2).1 hw₂v
    have hnd_all : (outArcs ++ inArcs).Nodup := List.nodup_append.mpr ⟨hout_nd, hin_nd, hdisj_arcs⟩
    have hbag_iv : (EdgeNiceTree.introduceVertex v c).bag = insert v child.bag := by
      simp [EdgeNiceTree.bag, c, hbag]
    have hlen_le : (outArcs ++ inArcs).length ≤ 2 * (insert v child.bag).card := by
      have h1 : outArcs.length ≤ child.bag.card := by
        simp only [outArcs, List.length_map]
        exact (List.length_filter_le _ _).trans (by simp [bl])
      have h2 : inArcs.length ≤ child.bag.card := by
        simp only [inArcs, List.length_map]
        exact (List.length_filter_le _ _).trans (by simp [bl])
      have h3 : child.bag.card ≤ (insert v child.bag).card :=
        Finset.card_le_card (Finset.subset_insert _ _)
      rw [List.length_append]
      omega
    have hmax_iv : (EdgeNiceTree.introduceVertex v c).maxBagCard =
        (SimpleGraph.NiceTree.introduce v child).maxBagCard := by
      simp [EdgeNiceTree.maxBagCard, SimpleGraph.NiceTree.maxBagCard, c, hbag, hmax]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [addArcList_bag, hbag_iv]; rfl
    · rw [addArcList_subtreeVerts]
      simp [EdgeNiceTree.subtreeVerts, SimpleGraph.NiceTree.subtreeVerts, c, hsubv]
    · rw [addArcList_maxBagCard, hmax_iv]
    · rw [addArcList_size]
      simp only [EdgeNiceTree.size, SimpleGraph.NiceTree.size_introduce]
      have hM : (insert v child.bag).card ≤ (SimpleGraph.NiceTree.introduce v child).maxBagCard :=
        le_max_left _ _
      have hM_c : child.maxBagCard ≤ (SimpleGraph.NiceTree.introduce v child).maxBagCard :=
        le_max_right _ _
      have hsz' : c.size ≤ (2 * (SimpleGraph.NiceTree.introduce v child).maxBagCard + 1) *
          child.size := hsz.trans (Nat.mul_le_mul_right _ (by omega))
      calc c.size + 1 + (outArcs ++ inArcs).length
          ≤ (2 * (SimpleGraph.NiceTree.introduce v child).maxBagCard + 1) * child.size + 1 +
              2 * (SimpleGraph.NiceTree.introduce v child).maxBagCard := by omega
        _ = (2 * (SimpleGraph.NiceTree.introduce v child).maxBagCard + 1) * (child.size + 1) := by
              ring
    · intro a b
      rw [addArcList_processedGraph_adj]
      simp only [EdgeNiceTree.processedGraph, c, hadj_c, List.mem_append,
        SimpleGraph.NiceTree.subtreeVerts]
      constructor
      · rintro (⟨ha, hb, hab⟩ | hp_out | hp_in)
        · exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb, hab⟩
        · obtain ⟨w, hw, heq⟩ := List.mem_map.mp hp_out
          rcases Prod.mk.inj heq with ⟨hva, hwb⟩
          rw [← hva, ← hwb]
          obtain ⟨hw_mem, hw_prop⟩ := List.mem_filter.mp hw
          change w ∈ child.bag.toList at hw_mem
          have hw_bag : w ∈ child.bag := Finset.mem_toList.mp hw_mem
          exact ⟨Finset.mem_insert_self v _,
            Finset.mem_insert_of_mem (child.bag_subset_subtreeVerts hw_bag),
            (decide_eq_true_eq.mp hw_prop).2⟩
        · obtain ⟨w, hw, heq⟩ := List.mem_map.mp hp_in
          rcases Prod.mk.inj heq with ⟨hwa, hvb⟩
          rw [← hwa, ← hvb]
          obtain ⟨hw_mem, hw_prop⟩ := List.mem_filter.mp hw
          change w ∈ child.bag.toList at hw_mem
          have hw_bag : w ∈ child.bag := Finset.mem_toList.mp hw_mem
          exact ⟨Finset.mem_insert_of_mem (child.bag_subset_subtreeVerts hw_bag),
            Finset.mem_insert_self v _,
            (decide_eq_true_eq.mp hw_prop).2⟩
      · rintro ⟨ha, hb, hab⟩
        have hne_ab : a ≠ b := fun h => hD a (h ▸ hab)
        rcases Finset.mem_insert.mp ha with rfl | ha_c <;>
          rcases Finset.mem_insert.mp hb with rfl | hb_c
        · exact (hne_ab rfl).elim
        · have hadj_ug : (underlyingGraph D).Adj a b :=
            (underlyingGraph_adj D a b).mpr ⟨hne_ab, Or.inl hab⟩
          rcases hedge hadj_ug (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hb_c) with
            hsub_bag | hcov_c
          · have hb_bag : b ∈ child.bag := by
              have hmem := hsub_bag (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
              exact (Finset.mem_insert.mp hmem).resolve_left hne_ab.symm
            refine Or.inr (Or.inl (List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩))
            · exact Finset.mem_toList.mpr hb_bag
            · simp [hne_ab.symm, hab]
          · exact (hv_not_sub (SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hcov_c
              (Finset.mem_insert_self _ _))).elim
        · have hadj_ug : (underlyingGraph D).Adj a b :=
            (underlyingGraph_adj D a b).mpr ⟨hne_ab, Or.inl hab⟩
          rcases hedge hadj_ug (Finset.mem_insert_of_mem ha_c) (Finset.mem_insert_self _ _) with
            hsub_bag | hcov_c
          · have ha_bag : a ∈ child.bag := by
              have hmem := hsub_bag (Finset.mem_insert_self a {b})
              exact (Finset.mem_insert.mp hmem).resolve_left hne_ab
            refine Or.inr (Or.inr (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩))
            · exact Finset.mem_toList.mpr ha_bag
            · simp [hne_ab, hab]
          · exact (hv_not_sub (SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hcov_c
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).elim
        · exact Or.inl ⟨ha_c, hb_c, hab⟩
    · have hv_not_c : v ∉ c.subtreeVerts := by rw [hsubv]; exact hv_not_sub
      refine addArcList_valid hnd_all ⟨hv_not_c, hval_c⟩ ?_
      intro p hp
      rw [hbag_iv]
      simp only [EdgeNiceTree.processedGraph, c, hadj_c]
      rcases List.mem_append.mp hp with hp_out | hp_in
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp_out
        obtain ⟨hw_mem, hw_prop⟩ := List.mem_filter.mp hw
        obtain ⟨hw_ne, _⟩ := decide_eq_true_eq.mp hw_prop
        exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_toList.mp hw_mem),
          hw_ne.symm, fun ⟨hv_sub, _, _⟩ => hv_not_sub hv_sub⟩
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp_in
        obtain ⟨hw_mem, hw_prop⟩ := List.mem_filter.mp hw
        obtain ⟨hw_ne, _⟩ := decide_eq_true_eq.mp hw_prop
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_toList.mp hw_mem), Finset.mem_insert_self _ _,
          hw_ne, fun ⟨_, hv_sub, _⟩ => hv_not_sub hv_sub⟩
  | forget v child ih =>
    obtain ⟨hv_bag, hc_loc⟩ := hloc
    have hedge_c : ∀ ⦃a b : V⦄, (underlyingGraph D).Adj a b →
        a ∈ child.subtreeVerts → b ∈ child.subtreeVerts → child.CoversFinset {a, b} := by
      intro a b hab ha hb
      rcases hedge hab ha hb with hsub | hcov
      · exact SimpleGraph.NiceTree.coversFinset_of_subset_bag (hsub.trans (Finset.erase_subset v _))
      · exact hcov
    obtain ⟨hbag, hsubv, hmax, hsz, hadj_c, hval_c⟩ := ih hc_loc hedge_c
    refine ⟨by simp [refineNiceTree, SimpleGraph.NiceTree.bag, hbag],
      by simp [refineNiceTree, SimpleGraph.NiceTree.subtreeVerts, hsubv],
      by simp [refineNiceTree, SimpleGraph.NiceTree.maxBagCard, hbag, hmax],
      ?_, hadj_c, ⟨hbag ▸ hv_bag, hval_c⟩⟩
    simp only [refineNiceTree, EdgeNiceTree.size, SimpleGraph.NiceTree.size_forget]
    have hM_c : child.maxBagCard ≤ (SimpleGraph.NiceTree.forget v child).maxBagCard :=
      le_max_right _ _
    have hsz' : (refineNiceTree D child).size ≤
        (2 * (SimpleGraph.NiceTree.forget v child).maxBagCard + 1) * child.size :=
      hsz.trans (Nat.mul_le_mul_right _ (by omega))
    nlinarith
  | join left right ihL ihR =>
    obtain ⟨hbag_eq, hdisj, hl_loc, hr_loc⟩ := hloc
    have hedge_L : ∀ ⦃a b : V⦄, (underlyingGraph D).Adj a b →
        a ∈ left.subtreeVerts → b ∈ left.subtreeVerts → left.CoversFinset {a, b} := by
      intro a b hab ha hb
      rcases hedge hab (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hb) with
        hp | hcovL | hcovR
      · exact SimpleGraph.NiceTree.coversFinset_of_subset_bag hp
      · exact hcovL
      · refine SimpleGraph.NiceTree.coversFinset_of_subset_bag fun x hx => ?_
        have hxL : x ∈ left.subtreeVerts := by
          rcases Finset.mem_insert.mp hx with rfl | hxb
          · exact ha
          · rw [Finset.mem_singleton] at hxb; subst hxb; exact hb
        have hxR : x ∈ right.subtreeVerts :=
          SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hcovR hx
        by_contra hnot
        exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hxL, hnot⟩) hxR
    have hdisj_R := SimpleGraph.NiceTree.disjoint_join_right hbag_eq hdisj
    have hedge_R : ∀ ⦃a b : V⦄, (underlyingGraph D).Adj a b →
        a ∈ right.subtreeVerts → b ∈ right.subtreeVerts → right.CoversFinset {a, b} := by
      intro a b hab ha hb
      rcases hedge hab (Finset.mem_union_right _ ha) (Finset.mem_union_right _ hb) with
        hp | hcovL | hcovR
      · exact SimpleGraph.NiceTree.coversFinset_of_subset_bag (hbag_eq ▸ hp)
      · refine SimpleGraph.NiceTree.coversFinset_of_subset_bag fun x hx => ?_
        have hxR : x ∈ right.subtreeVerts := by
          rcases Finset.mem_insert.mp hx with rfl | hxb
          · exact ha
          · rw [Finset.mem_singleton] at hxb; subst hxb; exact hb
        have hxL : x ∈ left.subtreeVerts :=
          SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hcovL hx
        by_contra hnot
        exact Finset.disjoint_left.mp hdisj_R (Finset.mem_sdiff.mpr ⟨hxR, hnot⟩) hxL
      · exact hcovR
    obtain ⟨hbagL, hsubL, hmaxL, hszL, hadjL, hvalL⟩ := ihL hl_loc hedge_L
    obtain ⟨hbagR, hsubR, hmaxR, hszR, hadjR, hvalR⟩ := ihR hr_loc hedge_R
    refine ⟨by simp [refineNiceTree, SimpleGraph.NiceTree.bag, hbagL],
      by simp [refineNiceTree, SimpleGraph.NiceTree.subtreeVerts, hsubL, hsubR],
      by simp [refineNiceTree, SimpleGraph.NiceTree.maxBagCard, hbagL, hmaxL, hmaxR], ?_, ?_, ?_⟩
    · simp only [refineNiceTree, EdgeNiceTree.size, SimpleGraph.NiceTree.size_join]
      have hML : left.maxBagCard ≤ (SimpleGraph.NiceTree.join left right).maxBagCard :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hMR : right.maxBagCard ≤ (SimpleGraph.NiceTree.join left right).maxBagCard :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hszL' : (refineNiceTree D left).size ≤
          (2 * (SimpleGraph.NiceTree.join left right).maxBagCard + 1) * left.size :=
        hszL.trans (Nat.mul_le_mul_right _ (by omega))
      have hszR' : (refineNiceTree D right).size ≤
          (2 * (SimpleGraph.NiceTree.join left right).maxBagCard + 1) * right.size :=
        hszR.trans (Nat.mul_le_mul_right _ (by omega))
      calc (refineNiceTree D left).size + (refineNiceTree D right).size + 1
          ≤ (2 * (SimpleGraph.NiceTree.join left right).maxBagCard + 1) * left.size +
              (2 * (SimpleGraph.NiceTree.join left right).maxBagCard + 1) * right.size + 1 := by
                omega
        _ ≤ (2 * (SimpleGraph.NiceTree.join left right).maxBagCard + 1) *
              (left.size + right.size + 1) := by nlinarith
    · intro a b
      simp only [refineNiceTree, EdgeNiceTree.processedGraph, Digraph.sup_adj, hadjL, hadjR,
        SimpleGraph.NiceTree.subtreeVerts, Finset.mem_union]
      constructor
      · rintro (⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩)
        · exact ⟨Or.inl ha, Or.inl hb, hab⟩
        · exact ⟨Or.inr ha, Or.inr hb, hab⟩
      · rintro ⟨ha, hb, hab⟩
        have hne_ab : a ≠ b := fun h => hD a (h ▸ hab)
        have hadj_ug : (underlyingGraph D).Adj a b :=
          (underlyingGraph_adj D a b).mpr ⟨hne_ab, Or.inl hab⟩
        rcases hedge hadj_ug (Finset.mem_union.mpr ha) (Finset.mem_union.mpr hb) with
          hp | hcovL | hcovR
        · exact Or.inl ⟨left.bag_subset_subtreeVerts (hp (Finset.mem_insert_self a {b})),
            left.bag_subset_subtreeVerts
              (hp (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))), hab⟩
        · have hsub := SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hcovL
          exact Or.inl ⟨hsub (Finset.mem_insert_self a {b}),
            hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), hab⟩
        · have hsub := SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hcovR
          exact Or.inr ⟨hsub (Finset.mem_insert_self a {b}),
            hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), hab⟩
    · refine ⟨by rw [hbagL, hbagR, hbag_eq], by rw [hsubL, hsubR, hbagL]; exact hdisj, ?_,
        hvalL, hvalR⟩
      intro u hu v hv
      rw [hbagL] at hu hv
      have huL : u ∈ left.subtreeVerts := left.bag_subset_subtreeVerts hu
      have hvL : v ∈ left.subtreeVerts := left.bag_subset_subtreeVerts hv
      have huR : u ∈ right.subtreeVerts := right.bag_subset_subtreeVerts (hbag_eq ▸ hu)
      have hvR : v ∈ right.subtreeVerts := right.bag_subset_subtreeVerts (hbag_eq ▸ hv)
      rw [hadjL, hadjR]
      simp [huL, hvL, huR, hvR]

/-- Root properties when refining a full `SimpleGraph.NiceTreeDecomposition` of `underlyingGraph D`:
empty root bag, `subtreeVerts = Finset.univ`, `processedGraph = D`, `width ≤ N.width`, and
`size ≤ (2 * N.width + 3) * N.size`. -/
theorem refineNiceTree_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    {D : _root_.Digraph V} (hD : MorseDigraph.IsLoopless D)
    (N : (underlyingGraph D).NiceTreeDecomposition) :
    let t := refineNiceTree D N.tree
    t.bag = ∅ ∧
    t.subtreeVerts = Finset.univ ∧
    t.processedGraph = D ∧
    t.Valid ∧
    t.maxBagCard ≤ N.width + 1 ∧
    t.size ≤ (2 * N.width + 3) * N.size := by
  obtain ⟨hbag, hsub, hmax, hsz, hadj, hval⟩ :=
    refineNiceTree_props hD N.localValid fun _ _ hab _ _ => N.exists_adj_mem_bag hab
  have hmax_le : N.tree.maxBagCard ≤ N.width + 1 :=
    (SimpleGraph.NiceTreeDecomposition.width_le_iff N).mp le_rfl
  refine ⟨hbag.trans N.bag_root, ?_, ?_, hval, hmax ▸ hmax_le, ?_⟩
  · ext v
    rw [hsub]
    exact ⟨fun _ => Finset.mem_univ v, fun _ => N.exists_mem_bag v⟩
  · ext a b
    rw [hadj]
    exact ⟨fun h => h.2.2, fun hab => ⟨N.exists_mem_bag a, N.exists_mem_bag b, hab⟩⟩
  · refine hsz.trans ?_
    change (2 * N.tree.maxBagCard + 1) * N.tree.size ≤ (2 * N.width + 3) * N.tree.size
    exact Nat.mul_le_mul_right _ (by omega)

end Refinement

/-! ### List surgery helpers (`extendOrderIntro` and `mergeAlongBoundary`) -/

section OrderSurgery

private def insertAfter {V : Type*} [DecidableEq V] (u v : V) : List V → List V
  | [] => [v]
  | x :: xs => if x = u then x :: v :: xs else x :: insertAfter u v xs

private theorem insertAfter_sublist {V : Type*} [DecidableEq V] (u v : V) (l : List V) :
    l.Sublist (insertAfter u v l) := by
  induction l with
  | nil => exact List.nil_sublist _
  | cons x xs ih =>
    simp only [insertAfter]
    split_ifs
    · exact List.Sublist.cons_cons x (List.Sublist.cons v (List.Sublist.refl xs))
    · exact List.Sublist.cons_cons x ih

private theorem mem_insertAfter_of_mem {V : Type*} [DecidableEq V] {u : V} (v : V) {l : List V}
    (hu : u ∈ l) (z : V) : z ∈ insertAfter u v l ↔ z = v ∨ z ∈ l := by
  induction l with
  | nil => simp at hu
  | cons x xs ih =>
    simp only [insertAfter]
    split_ifs with hxu
    · simp only [List.mem_cons]
      tauto
    · have hu_xs : u ∈ xs := (List.mem_cons.mp hu).resolve_left fun h => hxu h.symm
      simp only [List.mem_cons, ih hu_xs]
      tauto

private theorem nodup_insertAfter {V : Type*} [DecidableEq V] {u v : V} {l : List V}
    (hu : u ∈ l) (hnd : l.Nodup) (hv : v ∉ l) : (insertAfter u v l).Nodup := by
  induction l with
  | nil => simp at hu
  | cons x xs ih =>
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hvx : v ≠ x := fun h => hv (h ▸ List.mem_cons_self)
    have hv_xs : v ∉ xs := fun h => hv (List.mem_cons_of_mem x h)
    simp only [insertAfter]
    split_ifs with hxu
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hv_xs, hnd_xs⟩⟩
      rw [List.mem_cons]
      exact not_or.mpr ⟨hvx.symm, hx_not⟩
    · have hu_xs : u ∈ xs := (List.mem_cons.mp hu).resolve_left fun h => hxu h.symm
      refine List.nodup_cons.mpr ⟨?_, ih hu_xs hnd_xs hv_xs⟩
      rw [mem_insertAfter_of_mem v hu_xs]
      exact not_or.mpr ⟨hvx.symm, hx_not⟩

private theorem filter_insertAfter {V : Type*} [DecidableEq V] {X_s : Finset V} {u v : V}
    {l : List V} (hnd : l.Nodup) (hv_not_l : v ∉ l) (hu_X : u ∈ X_s) (hu_l : u ∈ l) :
    (insertAfter u v l).filter (· ∈ insert v X_s) =
      insertAfter u v (l.filter (· ∈ X_s)) := by
  induction l with
  | nil => simp at hu_l
  | cons x xs ih =>
    obtain ⟨_, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hvx : x ≠ v := fun h => hv_not_l (h ▸ List.mem_cons_self)
    have hv_xs : v ∉ xs := fun h => hv_not_l (List.mem_cons_of_mem x h)
    simp only [insertAfter]
    split_ifs with hxu
    · subst hxu
      have hfil_eq : xs.filter (· ∈ insert v X_s) = xs.filter (· ∈ X_s) := by
        refine List.filter_congr fun y hy => ?_
        have hyv : y ≠ v := fun h => hv_xs (h ▸ hy)
        simp [hyv]
      have hx_in : x ∈ insert v X_s := Finset.mem_insert_of_mem hu_X
      have hv_in : v ∈ insert v X_s := Finset.mem_insert_self v X_s
      rw [List.filter_cons_of_pos (by simp [hx_in]),
        List.filter_cons_of_pos (by simp [hv_in]), hfil_eq,
        List.filter_cons_of_pos (by simp [hu_X])]
      simp [insertAfter]
    · have hu_xs : u ∈ xs := (List.mem_cons.mp hu_l).resolve_left fun h => hxu h.symm
      by_cases hxX : x ∈ X_s
      · have hx_in : x ∈ insert v X_s := Finset.mem_insert_of_mem hxX
        rw [List.filter_cons_of_pos (by simp [hx_in]),
          List.filter_cons_of_pos (by simp [hxX]), ih hnd_xs hv_xs hu_xs]
        simp [insertAfter, hxu]
      · have hx_nin : x ∉ insert v X_s := by simp [hvx, hxX]
        rw [List.filter_cons_of_neg (by simp [hx_nin]),
          List.filter_cons_of_neg (by simp [hxX]), ih hnd_xs hv_xs hu_xs]

/-- Insert a fresh isolated vertex `v` into a child ordering `π_s` so that its restriction to
`insert v X_s` equals a given parent bag ordering `g'`. -/
def extendOrderIntro {V : Type*} [DecidableEq V] (v : V) (g' π_s : List V) : List V :=
  match g'.idxOf v with
  | 0 => v :: π_s
  | k + 1 =>
    match g'[k]? with
    | some u => insertAfter u v π_s
    | none => v :: π_s

theorem extendOrderIntro_props {V : Type*} [DecidableEq V] {W_s X_s : Finset V} {v : V}
    {g' π_s : List V} (hX_sub : X_s ⊆ W_s) (hv_not_W : v ∉ W_s)
    (hg' : IsVertexOrder (insert v X_s) g') (hπ_s : IsVertexOrder W_s π_s)
    (hfil : π_s.filter (· ∈ X_s) = g'.erase v) :
    let π_t := extendOrderIntro v g' π_s
    IsVertexOrder (insert v W_s) π_t ∧
      π_s.Sublist π_t ∧
      π_t.filter (· ∈ insert v X_s) = g' := by
  have hv_not_π : v ∉ π_s := fun h => hv_not_W ((hπ_s.2 v).mp h)
  have hv_mem_g' : v ∈ g' := (hg'.2 v).mpr (Finset.mem_insert_self v X_s)
  have hfil_ins : π_s.filter (· ∈ insert v X_s) = π_s.filter (· ∈ X_s) := by
    refine List.filter_congr fun x hx => ?_
    have hxv : x ≠ v := fun h => hv_not_π (h ▸ hx)
    simp [hxv]
  obtain ⟨g₁, g₂, hg'_eq, hv_not_g₁⟩ : ∃ g₁ g₂ : List V, g' = g₁ ++ v :: g₂ ∧ v ∉ g₁ := by
    obtain ⟨g₁, g₂, heq⟩ := List.append_of_mem hv_mem_g'
    refine ⟨g₁, g₂, heq, ?_⟩
    have hnd_app : (g₁ ++ v :: g₂).Nodup := heq ▸ hg'.1
    rw [List.nodup_append] at hnd_app
    exact fun hv₁ => hnd_app.2.2 v hv₁ v List.mem_cons_self rfl
  have hg'_nd : (g₁ ++ v :: g₂).Nodup := hg'_eq ▸ hg'.1
  have herase_eq : g'.erase v = g₁ ++ g₂ := by
    rw [hg'_eq, List.erase_append_right _ hv_not_g₁, List.erase_cons_head]
  have hidx_eq : g'.idxOf v = g₁.length := by
    rw [hg'_eq]
    clear hg'_eq herase_eq
    induction g₁ with
    | nil => simp
    | cons a as ih =>
      have hav : a ≠ v := fun h => hv_not_g₁ (h ▸ List.mem_cons_self)
      have hv_not_as : v ∉ as := fun h => hv_not_g₁ (List.mem_cons_of_mem a h)
      have hnd_tail : (as ++ v :: g₂).Nodup := (List.nodup_cons.mp hg'_nd).2
      rw [List.cons_append, List.idxOf_cons_ne _ hav, List.length_cons,
        ih hv_not_as hnd_tail]
  cases g₁ with
  | nil =>
    simp only [List.nil_append] at hg'_eq herase_eq
    have h0 : g'.idxOf v = 0 := by simpa using hidx_eq
    have hext : extendOrderIntro v g' π_s = v :: π_s := by simp [extendOrderIntro, h0]
    dsimp only
    rw [hext]
    refine ⟨⟨List.nodup_cons.mpr ⟨hv_not_π, hπ_s.1⟩, fun x => ?_⟩,
      List.Sublist.cons v (List.Sublist.refl π_s), ?_⟩
    · simp [hπ_s.2]
    · rw [List.filter_cons_of_pos (by simp), hfil_ins, hfil, herase_eq, hg'_eq]
  | cons a as =>
    let u := (a :: as).getLast (List.cons_ne_nil a as)
    have hlen_pos : (a :: as).length = as.length + 1 := rfl
    have hget : g'[as.length]? = some u := by
      rw [hg'_eq]
      have hlt : as.length < (a :: as).length := by simp
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      congr 1
      have hlast : (a :: as)[(a :: as).length - 1] = u := (List.getLast_eq_getElem _).symm
      simpa using hlast
    have hext : extendOrderIntro v g' π_s = insertAfter u v π_s := by
      unfold extendOrderIntro
      rw [hidx_eq, hlen_pos]
      dsimp only
      rw [hget]
    dsimp only
    rw [hext]
    have hu_g1 : u ∈ a :: as := List.getLast_mem (List.cons_ne_nil a as)
    have hu_g' : u ∈ g' := by rw [hg'_eq]; exact List.mem_append_left _ hu_g1
    have huv : u ≠ v := fun h => hv_not_g₁ (h ▸ hu_g1)
    have hu_X : u ∈ X_s := by
      rcases Finset.mem_insert.mp ((hg'.2 u).mp hu_g') with rfl | hX
      · exact (huv rfl).elim
      · exact hX
    have hu_π : u ∈ π_s := (hπ_s.2 u).mpr (hX_sub hu_X)
    refine ⟨⟨nodup_insertAfter hu_π hπ_s.1 hv_not_π, fun z => ?_⟩,
      insertAfter_sublist u v π_s, ?_⟩
    · rw [mem_insertAfter_of_mem v hu_π, Finset.mem_insert, hπ_s.2]
    · rw [filter_insertAfter hπ_s.1 hv_not_π hu_X hu_π, hfil, herase_eq, hg'_eq]
      have hnd12 : ((a :: as) ++ g₂).Nodup :=
        hg'_nd.sublist (List.Sublist.append (List.Sublist.refl (a :: as))
          (List.Sublist.cons v (List.Sublist.refl g₂)))
      suffices ∀ (xs : List V) (hne : xs ≠ []), (xs ++ g₂).Nodup →
          insertAfter (xs.getLast hne) v (xs ++ g₂) = xs ++ v :: g₂ from
        this (a :: as) (List.cons_ne_nil a as) hnd12
      intro xs
      induction xs with
      | nil => intro hne; exact (hne rfl).elim
      | cons x xs' ih =>
        intro _ hnd_x
        cases xs' with
        | nil => simp [insertAfter]
        | cons y ys' =>
          have hx_not : x ∉ (y :: ys') ++ g₂ := (List.nodup_cons.mp hnd_x).1
          have hnd_tail : ((y :: ys') ++ g₂).Nodup := (List.nodup_cons.mp hnd_x).2
          have hlast_mem : ((y :: ys').getLast (List.cons_ne_nil y ys')) ∈ (y :: ys') ++ g₂ :=
            List.mem_append_left _ (List.getLast_mem _)
          have hne_x : x ≠ (y :: ys').getLast (List.cons_ne_nil y ys') :=
            fun h => hx_not (h ▸ hlast_mem)
          rw [List.getLast_cons (List.cons_ne_nil y ys')]
          change (if x = (y :: ys').getLast (List.cons_ne_nil y ys') then
              x :: v :: ((y :: ys') ++ g₂)
            else x :: insertAfter ((y :: ys').getLast (List.cons_ne_nil y ys')) v
              ((y :: ys') ++ g₂)) = x :: ((y :: ys') ++ v :: g₂)
          simp only [hne_x, ↓reduceIte, ih (List.cons_ne_nil y ys') hnd_tail]

/-- Interleave two orderings `π₁` and `π₂` that agree on `X_t` (`g`) gap-by-gap along `g`. -/
def mergeAlongBoundary {V : Type*} [DecidableEq V] (X_t : Finset V) :
    List V → List V → List V → List V
  | [], π₁, π₂ => π₁ ++ π₂
  | x :: gs, π₁, π₂ =>
      let a₁ := π₁.takeWhile (· ∉ X_t)
      let b₁ := (π₁.dropWhile (· ∉ X_t)).tail
      let a₂ := π₂.takeWhile (· ∉ X_t)
      let b₂ := (π₂.dropWhile (· ∉ X_t)).tail
      a₁ ++ a₂ ++ (x :: mergeAlongBoundary X_t gs b₁ b₂)

private theorem takeWhile_dropWhile_not_mem_decomp {V : Type*} [DecidableEq V] {X_t : Finset V}
    {x : V} {gs π : List V} (hfil : π.filter (· ∈ X_t) = x :: gs) :
    π = π.takeWhile (· ∉ X_t) ++ (x :: (π.dropWhile (· ∉ X_t)).tail) ∧
      (∀ z ∈ π.takeWhile (· ∉ X_t), z ∉ X_t) ∧
      (π.dropWhile (· ∉ X_t)).tail.filter (· ∈ X_t) = gs := by
  induction π with
  | nil => simp at hfil
  | cons a as ih =>
    by_cases ha : a ∈ X_t
    · rw [List.filter_cons_of_pos (by simp [ha])] at hfil
      obtain ⟨rfl, hfil'⟩ := List.cons.inj hfil
      rw [List.takeWhile_cons_of_neg (by simp [ha]),
        List.dropWhile_cons_of_neg (by simp [ha])]
      exact ⟨rfl, fun _ h => (List.not_mem_nil h).elim, hfil'⟩
    · rw [List.filter_cons_of_neg (by simp [ha])] at hfil
      obtain ⟨heq, hnot, htail⟩ := ih hfil
      rw [List.takeWhile_cons_of_pos (by simp [ha]),
        List.dropWhile_cons_of_pos (by simp [ha])]
      refine ⟨by rw [List.cons_append, ← heq], fun z hz => ?_, htail⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ha
      · exact hnot z hz'

theorem mergeAlongBoundary_props {V : Type*} [DecidableEq V] {X_t W₁ W₂ : Finset V}
    (hdisj : Disjoint (W₁ \ X_t) W₂)
    {g π₁ π₂ : List V} (hg : IsVertexOrder X_t g)
    (hπ₁ : IsVertexOrder W₁ π₁) (hπ₂ : IsVertexOrder W₂ π₂)
    (hfil₁ : π₁.filter (· ∈ X_t) = g) (hfil₂ : π₂.filter (· ∈ X_t) = g) :
    let π := mergeAlongBoundary X_t g π₁ π₂
    IsVertexOrder (W₁ ∪ W₂) π ∧
      π₁.Sublist π ∧
      π₂.Sublist π ∧
      π.filter (· ∈ X_t) = g := by
  suffices ∀ (gs π₁ π₂ : List V),
      gs.Nodup → (∀ z ∈ gs, z ∈ X_t) →
      π₁.Nodup → π₂.Nodup →
      (∀ z ∈ π₁, z ∈ W₁) → (∀ z ∈ π₂, z ∈ W₂) →
      π₁.filter (· ∈ X_t) = gs → π₂.filter (· ∈ X_t) = gs →
      (let π := mergeAlongBoundary X_t gs π₁ π₂
       π.Nodup ∧
       (∀ z, z ∈ π ↔ z ∈ π₁ ∨ z ∈ π₂) ∧
       π₁.Sublist π ∧
       π₂.Sublist π ∧
       π.filter (· ∈ X_t) = gs) by
    obtain ⟨hnd, hmem, hsub₁, hsub₂, hfil⟩ :=
      this g π₁ π₂ hg.1 (fun z hz => (hg.2 z).mp hz) hπ₁.1 hπ₂.1
        (fun z hz => (hπ₁.2 z).mp hz) (fun z hz => (hπ₂.2 z).mp hz) hfil₁ hfil₂
    refine ⟨⟨hnd, fun z => ?_⟩, hsub₁, hsub₂, hfil⟩
    rw [hmem z, hπ₁.2, hπ₂.2, Finset.mem_union]
  intro gs
  induction gs with
  | nil =>
    intro π₁ π₂ _ _ hnd₁ hnd₂ hW₁ hW₂ hf₁ hf₂
    dsimp only [mergeAlongBoundary]
    have hnot₁ : ∀ z ∈ π₁, z ∉ X_t := fun z hz hzX => by
      have : z ∈ π₁.filter (· ∈ X_t) := List.mem_filter.mpr ⟨hz, decide_eq_true hzX⟩
      rw [hf₁] at this; exact List.not_mem_nil this
    have hdisj_list : List.Disjoint π₁ π₂ := fun z hz₁ hz₂ =>
      Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hW₁ z hz₁, hnot₁ z hz₁⟩) (hW₂ z hz₂)
    refine ⟨List.Nodup.append hnd₁ hnd₂ hdisj_list,
      fun _ => List.mem_append, List.sublist_append_left π₁ π₂,
      List.sublist_append_right π₁ π₂, ?_⟩
    rw [List.filter_append, hf₁, hf₂]; rfl
  | cons x gs ih =>
    intro π₁ π₂ hnd_gs hgsX hnd₁ hnd₂ hW₁ hW₂ hf₁ hf₂
    obtain ⟨_, hnd_gs'⟩ := List.nodup_cons.mp hnd_gs
    have hxX : x ∈ X_t := hgsX x List.mem_cons_self
    have hgsX' : ∀ z ∈ gs, z ∈ X_t := fun z hz => hgsX z (List.mem_cons_of_mem x hz)
    obtain ⟨heq₁, hnot₁, htail₁⟩ := takeWhile_dropWhile_not_mem_decomp hf₁
    obtain ⟨heq₂, hnot₂, htail₂⟩ := takeWhile_dropWhile_not_mem_decomp hf₂
    set A₁ := π₁.takeWhile (· ∉ X_t)
    set B₁ := (π₁.dropWhile (· ∉ X_t)).tail
    set A₂ := π₂.takeWhile (· ∉ X_t)
    set B₂ := (π₂.dropWhile (· ∉ X_t)).tail
    have hnd₁' : (A₁ ++ x :: B₁).Nodup := heq₁ ▸ hnd₁
    have hnd₂' : (A₂ ++ x :: B₂).Nodup := heq₂ ▸ hnd₂
    obtain ⟨hndA₁, hnd_xB₁, hdisjA₁⟩ := List.nodup_append.mp hnd₁'
    obtain ⟨hx_not_B₁, hndB₁⟩ := List.nodup_cons.mp hnd_xB₁
    obtain ⟨hndA₂, hnd_xB₂, hdisjA₂⟩ := List.nodup_append.mp hnd₂'
    obtain ⟨hx_not_B₂, hndB₂⟩ := List.nodup_cons.mp hnd_xB₂
    have hW_B₁ : ∀ z ∈ B₁, z ∈ W₁ := fun z hz =>
      hW₁ z (heq₁ ▸ List.mem_append_right _ (List.mem_cons_of_mem x hz))
    have hW_B₂ : ∀ z ∈ B₂, z ∈ W₂ := fun z hz =>
      hW₂ z (heq₂ ▸ List.mem_append_right _ (List.mem_cons_of_mem x hz))
    have hW_A₁ : ∀ z ∈ A₁, z ∈ W₁ := fun z hz =>
      hW₁ z (heq₁ ▸ List.mem_append_left _ hz)
    have hW_A₂ : ∀ z ∈ A₂, z ∈ W₂ := fun z hz =>
      hW₂ z (heq₂ ▸ List.mem_append_left _ hz)
    obtain ⟨ih_nd, ih_mem, ih_sub₁, ih_sub₂, ih_fil⟩ :=
      ih B₁ B₂ hnd_gs' hgsX' hndB₁ hndB₂ hW_B₁ hW_B₂ htail₁ htail₂
    set M := mergeAlongBoundary X_t gs B₁ B₂
    change (A₁ ++ A₂ ++ x :: M).Nodup ∧
      (∀ z, z ∈ A₁ ++ A₂ ++ x :: M ↔ z ∈ π₁ ∨ z ∈ π₂) ∧
      π₁.Sublist (A₁ ++ A₂ ++ x :: M) ∧
      π₂.Sublist (A₁ ++ A₂ ++ x :: M) ∧
      (A₁ ++ A₂ ++ x :: M).filter (· ∈ X_t) = x :: gs
    have hdisj_A₁A₂ : List.Disjoint A₁ A₂ := fun z hz₁ hz₂ =>
      Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hW_A₁ z hz₁, hnot₁ z hz₁⟩) (hW_A₂ z hz₂)
    have hx_not_M : x ∉ M := by
      rw [ih_mem]
      exact not_or.mpr ⟨hx_not_B₁, hx_not_B₂⟩
    have hnd_xM : (x :: M).Nodup := List.nodup_cons.mpr ⟨hx_not_M, ih_nd⟩
    have hdisj_A₁_xM : List.Disjoint A₁ (x :: M) := by
      intro z hzA hzM
      rcases List.mem_cons.mp hzM with rfl | hzM'
      · exact hnot₁ z hzA hxX
      · rcases (ih_mem z).mp hzM' with hzB₁ | hzB₂
        · exact hdisjA₁ z hzA z (List.mem_cons_of_mem x hzB₁) rfl
        · exact Finset.disjoint_left.mp hdisj
            (Finset.mem_sdiff.mpr ⟨hW_A₁ z hzA, hnot₁ z hzA⟩) (hW_B₂ z hzB₂)
    have hdisj_A₂_xM : List.Disjoint A₂ (x :: M) := by
      intro z hzA hzM
      rcases List.mem_cons.mp hzM with rfl | hzM'
      · exact hnot₂ z hzA hxX
      · rcases (ih_mem z).mp hzM' with hzB₁ | hzB₂
        · exact Finset.disjoint_left.mp hdisj
            (Finset.mem_sdiff.mpr ⟨hW_B₁ z hzB₁, fun hzX => by
              have hmem_gs : z ∈ gs := htail₁ ▸ List.mem_filter.mpr ⟨hzB₁, decide_eq_true hzX⟩
              exact hnot₂ z hzA (hgsX' z hmem_gs)⟩)
            (hW_A₂ z hzA)
        · exact hdisjA₂ z hzA z (List.mem_cons_of_mem x hzB₂) rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.append_assoc]
      exact List.Nodup.append hndA₁
        (List.Nodup.append hndA₂ hnd_xM hdisj_A₂_xM)
        (List.disjoint_append_right.mpr ⟨hdisj_A₁A₂, hdisj_A₁_xM⟩)
    · intro z
      rw [heq₁, heq₂]
      simp only [List.mem_append, List.mem_cons, ih_mem]
      tauto
    · rw [heq₁, List.append_assoc]
      exact List.Sublist.append (List.Sublist.refl A₁)
        ((List.Sublist.cons_cons x ih_sub₁).trans (List.sublist_append_right A₂ (x :: M)))
    · rw [heq₂, List.append_assoc]
      exact (List.Sublist.append (List.Sublist.refl A₂) (List.Sublist.cons_cons x ih_sub₂)).trans
        (List.sublist_append_right A₁ (A₂ ++ x :: M))
    · have hfA₁ : A₁.filter (· ∈ X_t) = [] :=
        List.filter_eq_nil_iff.mpr fun z hz => by simp [hnot₁ z hz]
      have hfA₂ : A₂.filter (· ∈ X_t) = [] :=
        List.filter_eq_nil_iff.mpr fun z hz => by simp [hnot₂ z hz]
      rw [List.filter_append, List.filter_append, hfA₁, hfA₂, List.nil_append, List.nil_append,
        List.filter_cons_of_pos (by simp [hxX]), ih_fil]

end OrderSurgery

end Cslib.Algorithms.Lean.TreeDecomposition.FeedbackMorse
