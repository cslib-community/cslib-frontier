/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Algorithms.Lean.TreeDecomposition.FeedbackMorse.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.EdgeNice
import CslibFrontier.Foundations.Data.List.InsertIdx
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith

/-!
# Edge-Refined Nice Tree Decompositions and Boundary Order Surgery

Refines rooted nice tree decompositions (`SimpleGraph.NiceTreeDecomposition`) with directed
arc-introduction semantics on `Cslib.SimpleGraph.EdgeNiceTree` for loopless digraphs and provides
boundary-order insertion and merging combinators for treewidth dynamic programming.

## Main definitions
* `processedGraph`, `DigraphValid`, `refineNiceTree`, `extendOrderIntro`, `mergeAlongBoundary`.

## Main results
* `refineNiceTree_decomposition`: width-preserving linear-size refinement to a `DigraphValid`
  `SimpleGraph.EdgeNiceTree`.
-/

public section

namespace Cslib.Algorithms.Lean.TreeDecomposition.FeedbackMorse

open Cslib.SimpleGraph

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
theorem filter_ne_insertIdx {V : Type*} [DecidableEq V] {g : List V} {v : V} (hv : v ∉ g)
    {i : ℕ} (hi : i ≤ g.length) : (g.insertIdx i v).filter (· ≠ v) = g := by
  rw [List.insertIdx_eq_take_append_cons_drop v hi, List.filter_append,
    List.filter_cons_of_neg (by simp)]
  have htake : (g.take i).filter (· ≠ v) = g.take i :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true fun h => hv (h ▸ List.mem_of_mem_take hx)
  have hdrop : (g.drop i).filter (· ≠ v) = g.drop i :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true fun h => hv (h ▸ List.mem_of_mem_drop hx)
  rw [htake, hdrop, List.take_append_drop]

/-! ### Directed arc semantics on `SimpleGraph.EdgeNiceTree` -/

section DirectedSemantics

variable {V : Type*}

/-- Single directed arc digraph `(u, v)`. -/
@[expose] def singleArc (u v : V) : _root_.Digraph V where
  Adj a b := a = u ∧ b = v

@[simp]
theorem singleArc_adj (u v a b : V) : (singleArc u v).Adj a b ↔ a = u ∧ b = v :=
  Iff.rfl

/-- Processed directed subgraph `G_t` at node `t`, consisting of all arcs introduced in the
subtree of `t`. -/
@[expose] def processedGraph : SimpleGraph.EdgeNiceTree V → _root_.Digraph V
  | .leaf => ⊥
  | .introduceVertex _ c => processedGraph c
  | .introduceEdge u v c => processedGraph c ⊔ singleArc u v
  | .forget _ c => processedGraph c
  | .join l r => processedGraph l ⊔ processedGraph r

@[simp] theorem processedGraph_leaf :
    processedGraph (SimpleGraph.EdgeNiceTree.leaf : SimpleGraph.EdgeNiceTree V) = ⊥ := rfl
@[simp] theorem processedGraph_introduceVertex (v : V) (c : SimpleGraph.EdgeNiceTree V) :
    processedGraph (.introduceVertex v c) = processedGraph c := rfl
@[simp] theorem processedGraph_introduceEdge (u v : V) (c : SimpleGraph.EdgeNiceTree V) :
    processedGraph (.introduceEdge u v c) = processedGraph c ⊔ singleArc u v := rfl
@[simp] theorem processedGraph_forget (v : V) (c : SimpleGraph.EdgeNiceTree V) :
    processedGraph (.forget v c) = processedGraph c := rfl
@[simp] theorem processedGraph_join (l r : SimpleGraph.EdgeNiceTree V) :
    processedGraph (.join l r) = processedGraph l ⊔ processedGraph r := rfl

section Decidable

variable [DecidableEq V]

/-- Structural validity of a `SimpleGraph.EdgeNiceTree` for directed feedback Morse DP:
each introduced vertex is fresh in its child subtree, each introduced arc connects distinct
vertices in the child bag without duplicating an earlier arc, each forgotten vertex belongs to
the child bag, and join children share identical bags, disjoint forgotten subtrees, and
identical induced arcs on their common bag. -/
@[expose] def DigraphValid : SimpleGraph.EdgeNiceTree V → Prop
  | .leaf => True
  | .introduceVertex v c => v ∉ c.subtreeVerts ∧ DigraphValid c
  | .introduceEdge u v c =>
      u ∈ c.bag ∧ v ∈ c.bag ∧ u ≠ v ∧ ¬ (processedGraph c).Adj u v ∧ DigraphValid c
  | .forget v c => v ∈ c.bag ∧ DigraphValid c
  | .join l r =>
      l.bag = r.bag ∧
      Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts ∧
      (∀ u ∈ l.bag, ∀ v ∈ l.bag, (processedGraph l).Adj u v ↔ (processedGraph r).Adj u v) ∧
      DigraphValid l ∧ DigraphValid r

@[simp] theorem digraphValid_leaf :
    DigraphValid (SimpleGraph.EdgeNiceTree.leaf : SimpleGraph.EdgeNiceTree V) := trivial
@[simp] theorem digraphValid_introduceVertex_iff (v : V) (c : SimpleGraph.EdgeNiceTree V) :
    DigraphValid (.introduceVertex v c) ↔ v ∉ c.subtreeVerts ∧ DigraphValid c := Iff.rfl
@[simp] theorem digraphValid_introduceEdge_iff (u v : V) (c : SimpleGraph.EdgeNiceTree V) :
    DigraphValid (.introduceEdge u v c) ↔
      u ∈ c.bag ∧ v ∈ c.bag ∧ u ≠ v ∧ ¬ (processedGraph c).Adj u v ∧ DigraphValid c := Iff.rfl
@[simp] theorem digraphValid_forget_iff (v : V) (c : SimpleGraph.EdgeNiceTree V) :
    DigraphValid (.forget v c) ↔ v ∈ c.bag ∧ DigraphValid c := Iff.rfl
@[simp] theorem digraphValid_join_iff (l r : SimpleGraph.EdgeNiceTree V) :
    DigraphValid (.join l r) ↔
      l.bag = r.bag ∧ Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts ∧
      (∀ u ∈ l.bag, ∀ v ∈ l.bag, (processedGraph l).Adj u v ↔ (processedGraph r).Adj u v) ∧
      DigraphValid l ∧ DigraphValid r := Iff.rfl

/-- Every arc of `processedGraph t` is loopless and has both endpoints inside `t.subtreeVerts`. -/
theorem DigraphValid.adj_mem_subtreeVerts {t : SimpleGraph.EdgeNiceTree V} (ht : DigraphValid t)
    {a b : V} (hab : (processedGraph t).Adj a b) :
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
  | forget _ _ ih => exact ih ht.2 hab
  | join _ _ ihL ihR =>
    obtain ⟨_, _, _, hl, hr⟩ := ht
    rcases hab with hl_ab | hr_ab
    · obtain ⟨ha, hb, hne⟩ := ihL hl hl_ab
      exact ⟨Finset.mem_union_left _ ha, Finset.mem_union_left _ hb, hne⟩
    · obtain ⟨ha, hb, hne⟩ := ihR hr hr_ab
      exact ⟨Finset.mem_union_right _ ha, Finset.mem_union_right _ hb, hne⟩

end Decidable

end DirectedSemantics

/-! ### Refining `SimpleGraph.NiceTreeDecomposition` into `SimpleGraph.EdgeNiceTree` -/

section Refinement

private def addArcList {V : Type*} :
    List (V × V) → SimpleGraph.EdgeNiceTree V → SimpleGraph.EdgeNiceTree V
  | [], t => t
  | (u, v) :: es, t => .introduceEdge u v (addArcList es t)

private theorem addArcList_bag {V : Type*} [DecidableEq V] (es : List (V × V))
    (t : SimpleGraph.EdgeNiceTree V) : (addArcList es t).bag = t.bag := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem addArcList_subtreeVerts {V : Type*} [DecidableEq V] (es : List (V × V))
    (t : SimpleGraph.EdgeNiceTree V) : (addArcList es t).subtreeVerts = t.subtreeVerts := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem addArcList_size {V : Type*} (es : List (V × V)) (t : SimpleGraph.EdgeNiceTree V) :
    (addArcList es t).size = t.size + es.length := by
  induction es with
  | nil => simp [addArcList]
  | cons _ _ ih =>
    simp only [addArcList, SimpleGraph.EdgeNiceTree.size, List.length_cons, ih]
    omega

private theorem addArcList_maxBagCard {V : Type*} [DecidableEq V] (es : List (V × V))
    (t : SimpleGraph.EdgeNiceTree V) : (addArcList es t).maxBagCard = t.maxBagCard := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem addArcList_processedGraph_adj {V : Type*} (es : List (V × V))
    (t : SimpleGraph.EdgeNiceTree V) (a b : V) :
    (processedGraph (addArcList es t)).Adj a b ↔ (processedGraph t).Adj a b ∨ (a, b) ∈ es := by
  induction es with
  | nil => simp [addArcList]
  | cons e _ ih =>
    rcases e with ⟨u, v⟩
    simp only [addArcList, processedGraph, Digraph.sup_adj, ih, singleArc_adj, List.mem_cons,
      Prod.mk.injEq]
    tauto

private theorem addArcList_valid {V : Type*} [DecidableEq V] {es : List (V × V)}
    {t : SimpleGraph.EdgeNiceTree V} (hnodup : es.Nodup) (ht : DigraphValid t)
    (hes : ∀ p ∈ es, p.1 ∈ t.bag ∧ p.2 ∈ t.bag ∧ p.1 ≠ p.2 ∧
      ¬ (processedGraph t).Adj p.1 p.2) :
    DigraphValid (addArcList es t) := by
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

/-- The arcs of `D` between `v` and the other vertices of `B`, in either direction. -/
private noncomputable def introArcs {V : Type*} [DecidableEq V] (D : _root_.Digraph V) (v : V)
    (B : Finset V) : Finset (V × V) :=
  haveI := Classical.decRel D.Adj
  (B.erase v ×ˢ {v} ∪ {v} ×ˢ B.erase v).filter fun p => D.Adj p.1 p.2

private theorem mem_introArcs {V : Type*} [DecidableEq V] {D : _root_.Digraph V} {v : V}
    {B : Finset V} {a b : V} :
    (a, b) ∈ introArcs D v B ↔ (a = v ∧ b ∈ B ∨ b = v ∧ a ∈ B) ∧ a ≠ b ∧ D.Adj a b := by
  simp only [introArcs, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
    Finset.mem_erase, Finset.mem_singleton]
  grind

private theorem card_introArcs_le {V : Type*} [DecidableEq V] (D : _root_.Digraph V) (v : V)
    (B : Finset V) : (introArcs D v B).card ≤ 2 * B.card := by
  classical
  finset_card [introArcs,
    (by rw [Finset.card_product, Finset.card_singleton, mul_one] : (B.erase v ×ˢ {v}).card = _),
    (by rw [Finset.card_product, Finset.card_singleton, one_mul] : ({v} ×ˢ B.erase v).card = _)]

/-- Canonical introduce-edge refinement of a `SimpleGraph.NiceTree V` for a loopless digraph `D`:
immediately above each `introduce v child` node, introduce every arc of `D` between `v` and
`child.bag`. -/
noncomputable def refineNiceTree {V : Type*} [DecidableEq V] (D : _root_.Digraph V) :
    SimpleGraph.NiceTree V → SimpleGraph.EdgeNiceTree V
  | .leaf => .leaf
  | .introduce v child =>
      addArcList (introArcs D v child.bag).toList (.introduceVertex v (refineNiceTree D child))
  | .forget v child => .forget v (refineNiceTree D child)
  | .join left right => .join (refineNiceTree D left) (refineNiceTree D right)

section RefineNiceTree

variable {V : Type*} [DecidableEq V] (D : _root_.Digraph V)

@[simp] private theorem refineNiceTree_bag (T : SimpleGraph.NiceTree V) :
    (refineNiceTree D T).bag = T.bag := by
  induction T <;> simp_all [refineNiceTree, SimpleGraph.NiceTree.bag,
    SimpleGraph.EdgeNiceTree.bag, addArcList_bag]

@[simp] private theorem refineNiceTree_subtreeVerts (T : SimpleGraph.NiceTree V) :
    (refineNiceTree D T).subtreeVerts = T.subtreeVerts := by
  induction T <;> simp_all [refineNiceTree, SimpleGraph.NiceTree.subtreeVerts,
    SimpleGraph.EdgeNiceTree.subtreeVerts, addArcList_subtreeVerts]

@[simp] private theorem refineNiceTree_maxBagCard (T : SimpleGraph.NiceTree V) :
    (refineNiceTree D T).maxBagCard = T.maxBagCard := by
  induction T <;> simp_all [refineNiceTree, SimpleGraph.NiceTree.maxBagCard,
    SimpleGraph.EdgeNiceTree.maxBagCard, addArcList_maxBagCard]

/-- Each node of `T` becomes at most `2 * M + 1` nodes, where `M` bounds the bag sizes of `T`. -/
private theorem refineNiceTree_size_le {T : SimpleGraph.NiceTree V} {M : ℕ}
    (hM : T.maxBagCard ≤ M) : (refineNiceTree D T).size ≤ (2 * M + 1) * T.size := by
  induction T with
  | leaf => simp [refineNiceTree, SimpleGraph.EdgeNiceTree.size]
  | introduce v child ih =>
    simp only [SimpleGraph.NiceTree.maxBagCard, max_le_iff] at hM
    have := card_introArcs_le D v child.bag
    have := child.bag.card_le_card (Finset.subset_insert v _)
    simp only [refineNiceTree, addArcList_size, Finset.length_toList,
      SimpleGraph.EdgeNiceTree.size, SimpleGraph.NiceTree.size_introduce]
    nlinarith [ih hM.2]
  | forget v child ih =>
    simp only [SimpleGraph.NiceTree.maxBagCard, max_le_iff] at hM
    simp only [refineNiceTree, SimpleGraph.EdgeNiceTree.size, SimpleGraph.NiceTree.size_forget]
    nlinarith [ih hM.2]
  | join left right ihL ihR =>
    simp only [SimpleGraph.NiceTree.maxBagCard, max_le_iff] at hM
    simp only [refineNiceTree, SimpleGraph.EdgeNiceTree.size, SimpleGraph.NiceTree.size_join]
    nlinarith [ihL hM.2.1, ihR hM.2.2]

end RefineNiceTree

/-- Inductive correctness of `refineNiceTree`: preserves bags, subtree vertices, and width, bounds
size by `(2 * maxBagCard + 1) * T.size`, establishes `DigraphValid`, and ensures `processedGraph`
equals the induced subdigraph of `D` on `T.subtreeVerts`. -/
private theorem refineNiceTree_props {V : Type*} [DecidableEq V] {D : _root_.Digraph V}
    (hD : MorseDigraph.IsLoopless D) {T : SimpleGraph.NiceTree V} (hloc : T.LocalValid)
    (hedge : ∀ ⦃a b : V⦄, (D.toSimpleGraphInclusive).Adj a b →
      a ∈ T.subtreeVerts → b ∈ T.subtreeVerts → T.CoversFinset {a, b}) :
    (refineNiceTree D T).bag = T.bag ∧
    (refineNiceTree D T).subtreeVerts = T.subtreeVerts ∧
    (refineNiceTree D T).maxBagCard = T.maxBagCard ∧
    (refineNiceTree D T).size ≤ (2 * T.maxBagCard + 1) * T.size ∧
    (∀ a b : V, (processedGraph (refineNiceTree D T)).Adj a b ↔
      a ∈ T.subtreeVerts ∧ b ∈ T.subtreeVerts ∧ D.Adj a b) ∧
    DigraphValid (refineNiceTree D T) := by
  refine ⟨refineNiceTree_bag D T, refineNiceTree_subtreeVerts D T, refineNiceTree_maxBagCard D T,
    refineNiceTree_size_le D le_rfl, ?_⟩
  change SimpleGraph.NiceTree.EdgesCovered _ T at hedge
  induction T with
  | leaf => simp [refineNiceTree, SimpleGraph.NiceTree.subtreeVerts]
  | introduce v child ih =>
    obtain ⟨hv, hloc⟩ := hloc
    obtain ⟨hadj, hval⟩ := ih hloc (hedge.of_introduce hv)
    -- an arc between `v` and the child subtree has its other end in the child bag
    have hB : ∀ {x : V}, x ∈ child.subtreeVerts → D.Adj v x ∨ D.Adj x v → x ∈ child.bag := by
      intro x hx h
      have hxv : x ≠ v := fun e => hv (e ▸ hx)
      have hcov := hedge ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hxv.symm, h⟩)
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hx)
      refine (Finset.mem_insert.1 ?_).resolve_left hxv
      exact hcov.subset_bag_of_introduce hv (by simp) (by simp)
    have hBs := child.bag_subset_subtreeVerts
    refine ⟨fun a b => ?_, addArcList_valid (Finset.nodup_toList _) ⟨by simpa, hval⟩ ?_⟩
    · rw [refineNiceTree, addArcList_processedGraph_adj]
      simp only [processedGraph, hadj, Finset.mem_toList, mem_introArcs,
        SimpleGraph.NiceTree.subtreeVerts, Finset.mem_insert]
      constructor
      · rintro (⟨ha, hb, hab⟩ | ⟨⟨rfl, hb⟩ | ⟨rfl, ha⟩, -, hab⟩)
        exacts [⟨Or.inr ha, Or.inr hb, hab⟩, ⟨Or.inl rfl, Or.inr (hBs hb), hab⟩,
          ⟨Or.inr (hBs ha), Or.inl rfl, hab⟩]
      · rintro ⟨rfl | ha, rfl | hb, hab⟩
        · exact (hD _ hab).elim
        · exact Or.inr ⟨Or.inl ⟨rfl, hB hb (Or.inl hab)⟩, fun h => hv (h ▸ hb), hab⟩
        · exact Or.inr ⟨Or.inr ⟨rfl, hB ha (Or.inr hab)⟩, fun h => hv (h ▸ ha), hab⟩
        · exact Or.inl ⟨ha, hb, hab⟩
    · rintro ⟨a, b⟩ hp
      obtain ⟨hend, hne, -⟩ := mem_introArcs.1 (Finset.mem_toList.1 hp)
      simp only [SimpleGraph.EdgeNiceTree.bag, processedGraph_introduceVertex, hadj,
        refineNiceTree_bag, Finset.mem_insert]
      rcases hend with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
      · exact ⟨Or.inl rfl, Or.inr hb, hne, fun h => hv h.1⟩
      · exact ⟨Or.inr ha, Or.inl rfl, hne, fun h => hv h.2.1⟩
  | forget v child ih =>
    obtain ⟨hadj, hval⟩ := ih hloc.2 hedge.of_forget
    exact ⟨hadj, by simpa using hloc.1, hval⟩
  | join left right ihL ihR =>
    obtain ⟨hbag, hdisj, hlL, hlR⟩ := hloc
    obtain ⟨hadjL, hvalL⟩ := ihL hlL (hedge.of_join_left hdisj)
    obtain ⟨hadjR, hvalR⟩ := ihR hlR (hedge.of_join_right hbag hdisj)
    refine ⟨fun a b => ?_, by simp [hbag], by simpa using hdisj, fun u hu w hw => ?_, hvalL, hvalR⟩
    · simp only [refineNiceTree, processedGraph_join, Digraph.sup_adj, hadjL, hadjR,
        SimpleGraph.NiceTree.subtreeVerts, Finset.mem_union]
      constructor
      · rintro (⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩)
        exacts [⟨Or.inl ha, Or.inl hb, hab⟩, ⟨Or.inr ha, Or.inr hb, hab⟩]
      · rintro ⟨ha, hb, hab⟩
        -- the bag covering the edge `{a, b}` lies on one side of the join
        have hK : {a, b} ⊆ left.subtreeVerts ∨ {a, b} ⊆ right.subtreeVerts := by
          rcases hedge ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hD _ (h ▸ hab), Or.inl hab⟩)
            (Finset.mem_union.2 ha) (Finset.mem_union.2 hb) with h | h | h
          exacts [Or.inl (h.trans left.bag_subset_subtreeVerts),
            Or.inl (SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts h),
            Or.inr (SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts h)]
        rcases hK with h | h
        exacts [Or.inl ⟨h (by simp), h (by simp), hab⟩, Or.inr ⟨h (by simp), h (by simp), hab⟩]
    · rw [refineNiceTree_bag] at hu hw
      rw [hadjL, hadjR]
      simp [left.bag_subset_subtreeVerts hu, left.bag_subset_subtreeVerts hw,
        right.bag_subset_subtreeVerts (hbag ▸ hu), right.bag_subset_subtreeVerts (hbag ▸ hw)]

/-- Root properties when refining a full `SimpleGraph.NiceTreeDecomposition` of
`D.toSimpleGraphInclusive`: empty root bag, `subtreeVerts = Finset.univ`, `processedGraph = D`,
`DigraphValid`, `width ≤ N.width`, and `size ≤ (2 * N.width + 3) * N.size`. -/
theorem refineNiceTree_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    {D : _root_.Digraph V} (hD : MorseDigraph.IsLoopless D)
    (N : (D.toSimpleGraphInclusive).NiceTreeDecomposition) :
    let t := refineNiceTree D N.tree
    t.bag = ∅ ∧
    t.subtreeVerts = Finset.univ ∧
    processedGraph t = D ∧
    DigraphValid t ∧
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
    rw [hg'_eq, List.idxOf_append_of_notMem hv_not_g₁, List.idxOf_cons_self, Nat.add_zero]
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
