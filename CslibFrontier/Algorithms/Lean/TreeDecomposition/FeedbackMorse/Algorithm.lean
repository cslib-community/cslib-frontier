/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Algorithms.Lean.TreeDecomposition.FeedbackMorse.EdgeNiceTree
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Dynamic Programming for Weighted Feedback Morse Matching on Bounded-Treewidth Digraphs

Implements and verifies a bottom-up dynamic program over edge-refined nice tree decompositions
(`EdgeNiceTree`) solving weighted feedback Morse matching and feedback Morse order optimization on
any finite loopless digraph of underlying treewidth at most $k$ in $2^{O(k \log k)} \cdot n$
transitions.

## Main definitions
* `dpLeaf`, `dpIntroVertex`, `dpIntroEdge`, `dpForgetVertex`, `dpJoin`, `dpTable`, `solveFMM`.
* `bagStateCount`, `nodeTransitions`, `totalTransitions`.

## Main results
* `dpTable_eq_rfmoOpt`, `solveFMM_eq_fmoOpt_and_fmmOpt`, `fmo_tw_algorithm`.

## Provenance, Resource Scope, and Representation Boundary

Original formalization of the tree-decomposition dynamic-programming algorithm for Feedback
Morse (weighted directed feedback / Morse edge selection). `fmo_tw_algorithm` selects a
width-bounded tree decomposition, proves the two optimum equalities, and bounds
`totalTransitions` on the refined tree; the resource bound is a candidate-transition budget
(counting one pair of child lookups per join split as one join transition, and not claiming a
running-time bound for finding a tree decomposition, comparing real weights, or executing a
transition). Unlike undirected edge-nice decompositions, the ordered-arc refinement here
distinguishes opposite directed arcs `(u, v)` and `(v, u)`.
-/

public section

namespace Cslib.Algorithms.Lean.TreeDecomposition.FeedbackMorse

open Cslib.SimpleGraph

/-! ### Dynamic-programming recurrences and inductive invariant (`dpTable_eq_rfmoOpt`) -/

section DynamicProgram

variable {V : Type*} [DecidableEq V]

/-- Leaf recurrence. -/
@[expose] def dpLeaf (g : List V) (U : Finset V) : WithTop ℝ :=
  if g = [] ∧ U = ∅ then (0 : ℝ) else ⊤

/-- Introduce-vertex recurrence. -/
@[expose] def dpIntroVertex (v : V) (X_s : Finset V) (childTbl : List V → Finset V → WithTop ℝ)
    (g' : List V) (U_t : Finset V) : WithTop ℝ :=
  if v ∈ U_t then ⊤ else childTbl (g'.erase v) (U_t ∩ X_s)

/-- Introduce-edge recurrence. -/
@[expose] def dpIntroEdge (u v : V) (childTbl : List V → Finset V → WithTop ℝ)
    (g : List V) (U_t : Finset V) : WithTop ℝ :=
  if g.idxOf u < g.idxOf v then
    childTbl g U_t
  else if g.idxOf v < g.idxOf u ∧ u ∈ U_t ∧ v ∈ U_t then
    childTbl g ((U_t.erase u).erase v)
  else
    ⊤

/-- Forget-vertex recurrence. -/
@[expose] def dpForgetVertex (ω : V → ℝ) (v : V) (childTbl : List V → Finset V → WithTop ℝ)
    (g : List V) (U_t : Finset V) : WithTop ℝ :=
  (Finset.range (g.length + 1)).inf fun i =>
    min (childTbl (g.insertIdx i v) U_t + (ω v : WithTop ℝ))
        (childTbl (g.insertIdx i v) (insert v U_t))

/-- Bag-internal matched vertices `M_I(g)` at a join bag. -/
@[expose] noncomputable def bagInternalMatched (G : _root_.Digraph V) (X : Finset V) (g : List V) :
    Finset V :=
  let _ : DecidablePred (fun x : V => ∃ y ∈ X,
      (G.Adj x y ∧ g.idxOf y < g.idxOf x) ∨ (G.Adj y x ∧ g.idxOf x < g.idxOf y)) :=
    Classical.decPred _
  X.filter fun x => ∃ y ∈ X,
    (G.Adj x y ∧ g.idxOf y < g.idxOf x) ∨ (G.Adj y x ∧ g.idxOf x < g.idxOf y)

private theorem bagInternalMatched_subset (G : _root_.Digraph V) (X : Finset V) (g : List V) :
    bagInternalMatched G X g ⊆ X := by
  let _ : DecidablePred (fun x : V => ∃ y ∈ X,
      (G.Adj x y ∧ g.idxOf y < g.idxOf x) ∨ (G.Adj y x ∧ g.idxOf x < g.idxOf y)) :=
    Classical.decPred _
  unfold bagInternalMatched
  exact Finset.filter_subset _ _

/-- Join recurrence. -/
@[expose] noncomputable def dpJoin (G : _root_.Digraph V) (X_t : Finset V)
    (leftTbl rightTbl : List V → Finset V → WithTop ℝ) (g : List V) (U_t : Finset V) :
    WithTop ℝ :=
  let MI := bagInternalMatched G X_t g
  if MI ⊆ U_t then
    ((U_t \ MI).powerset).inf fun A =>
      leftTbl g (MI ∪ A) + rightTbl g (MI ∪ ((U_t \ MI) \ A))
  else
    ⊤

/-- Bottom-up dynamic-programming evaluator over `SimpleGraph.EdgeNiceTree V`. -/
@[expose] noncomputable def dpTable (ω : V → ℝ) :
    EdgeNiceTree V → List V → Finset V → WithTop ℝ
  | .leaf => dpLeaf
  | .introduceVertex v c => dpIntroVertex v c.bag (dpTable ω c)
  | .introduceEdge u v c => dpIntroEdge u v (dpTable ω c)
  | .forget v c => dpForgetVertex ω v (dpTable ω c)
  | .join l r => dpJoin (processedGraph l) l.bag (dpTable ω l) (dpTable ω r)

private theorem listBackwardArcs_sup_singleArc {V : Type*} [DecidableEq V]
    (G : _root_.Digraph V) (u v : V) (π : List V) :
    listBackwardArcs (G ⊔ singleArc u v) π =
      if π.idxOf v < π.idxOf u then
        listBackwardArcs G π ⊔ singleArc u v
      else listBackwardArcs G π := by
  ext a b
  split_ifs with hvu
  · simp only [listBackwardArcs_adj, Digraph.sup_adj, singleArc_adj]
    constructor
    · rintro ⟨hab | ⟨rfl, rfl⟩, hlt⟩
      · exact Or.inl ⟨hab, hlt⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨hab, hlt⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl hab, hlt⟩
      · exact ⟨Or.inr ⟨rfl, rfl⟩, hvu⟩
  · simp only [listBackwardArcs_adj, Digraph.sup_adj, singleArc_adj]
    constructor
    · rintro ⟨hab | ⟨rfl, rfl⟩, hlt⟩
      · exact ⟨hab, hlt⟩
      · exact absurd hlt hvu
    · exact fun ⟨hab, hlt⟩ => ⟨Or.inl hab, hlt⟩

private theorem listBackwardArcs_sublist_eq {V : Type*} [DecidableEq V]
    {t : EdgeNiceTree V} (ht : DigraphValid t) {π₁ π₂ : List V}
    (hsub : π₁.Sublist π₂) (hnd : π₂.Nodup) (hvo : IsVertexOrder t.subtreeVerts π₁) :
    listBackwardArcs (processedGraph t) π₁ = listBackwardArcs (processedGraph t) π₂ := by
  ext a b
  simp only [listBackwardArcs_adj]
  refine and_congr_right fun hab => ?_
  obtain ⟨ha, hb, _⟩ := ht.adj_mem_subtreeVerts hab
  exact sublist_idxOf_lt_iff hsub hnd ((hvo.2 b).mpr hb) ((hvo.2 a).mpr ha)

private theorem isArcMatching_of_le {V : Type*}
    {G₁ G₂ M₁ M₂ : _root_.Digraph V} (hM : MorseDigraph.IsArcMatching G₂ M₂)
    (hle₁ : M₁ ≤ G₁) (hle : M₁ ≤ M₂) : MorseDigraph.IsArcMatching G₁ M₁ :=
  { le := hle₁
    out_unique := fun _ _ _ h₁ h₂ => hM.out_unique (hle h₁) (hle h₂)
    in_unique := fun _ _ _ h₁ h₂ => hM.in_unique (hle h₁) (hle h₂)
    no_consecutive := fun _ _ _ h₁ h₂ => hM.no_consecutive (hle h₁) (hle h₂) }

private theorem rfmoCost_forget_matched {V : Type*} [DecidableEq V] (ω : V → ℝ)
    {W X : Finset V} {v : V} {G : _root_.Digraph V} {π : List V}
    (hsdiff : W \ X.erase v = insert v (W \ X))
    (hv_mat : MorseDigraph.IsMatched (listBackwardArcs G π) v) :
    rfmoCost ω W (X.erase v) G π = rfmoCost ω W X G π := by
  classical
  rw [rfmoCost_eq_sum, rfmoCost_eq_sum, hsdiff, Finset.filter_insert]
  have hnot_u : ¬ MorseDigraph.IsUnmatched (listBackwardArcs G π) v := not_not.mpr hv_mat
  simp only [hnot_u, ↓reduceIte]

private theorem rfmoCost_forget_unmatched {V : Type*} [DecidableEq V] (ω : V → ℝ)
    {W X : Finset V} {v : V} {G : _root_.Digraph V} {π : List V}
    (hsdiff : W \ X.erase v = insert v (W \ X)) (hv_not_sdiff : v ∉ W \ X)
    (hv_unm : MorseDigraph.IsUnmatched (listBackwardArcs G π) v) :
    rfmoCost ω W (X.erase v) G π = rfmoCost ω W X G π + ω v := by
  classical
  rw [rfmoCost_eq_sum, rfmoCost_eq_sum, hsdiff, Finset.filter_insert]
  have hv_not_fil : v ∉ (W \ X).filter (fun z => MorseDigraph.IsUnmatched
      (listBackwardArcs G π) z) := fun h => hv_not_sdiff (Finset.mem_filter.mp h).1
  simp only [hv_unm, ↓reduceIte]
  rw [Finset.sum_insert hv_not_fil, add_comm]

private theorem rfmoCost_join_eq {V : Type*} [DecidableEq V] (ω : V → ℝ)
    {l r : EdgeNiceTree V} (hl : DigraphValid l) (hr : DigraphValid r)
    (hbag_eq : l.bag = r.bag) (hdisj : Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts)
    {π_l π_r π_t : List V}
    (hback_l : listBackwardArcs (processedGraph l) π_l =
      listBackwardArcs (processedGraph l) π_t)
    (hback_r : listBackwardArcs (processedGraph r) π_r =
      listBackwardArcs (processedGraph r) π_t) :
    rfmoCost ω l.subtreeVerts l.bag (processedGraph l) π_l +
      rfmoCost ω r.subtreeVerts r.bag (processedGraph r) π_r =
    rfmoCost ω (l.subtreeVerts ∪ r.subtreeVerts) l.bag
      (processedGraph l ⊔ processedGraph r) π_t := by
  classical
  have hsdiff_union : (l.subtreeVerts ∪ r.subtreeVerts) \ l.bag =
      (l.subtreeVerts \ l.bag) ∪ (r.subtreeVerts \ r.bag) := by
    rw [← hbag_eq, Finset.union_sdiff_distrib]
  have hsdiff_disj : Disjoint (l.subtreeVerts \ l.bag) (r.subtreeVerts \ r.bag) :=
    hdisj.mono_right Finset.sdiff_subset
  have hdisj_R : Disjoint (r.subtreeVerts \ r.bag) l.subtreeVerts := by
    rw [Finset.disjoint_left] at hdisj ⊢
    intro x hxR hxL
    exact hdisj (Finset.mem_sdiff.mpr ⟨hxL, hbag_eq ▸ (Finset.mem_sdiff.mp hxR).2⟩)
      (Finset.mem_sdiff.mp hxR).1
  have hback_sup : listBackwardArcs (processedGraph l ⊔ processedGraph r) π_t =
      listBackwardArcs (processedGraph l) π_l ⊔ listBackwardArcs (processedGraph r) π_r := by
    ext a b
    simp only [listBackwardArcs_adj, Digraph.sup_adj, or_and_right]
    change (listBackwardArcs (processedGraph l) π_t).Adj a b ∨
      (listBackwardArcs (processedGraph r) π_t).Adj a b ↔ _
    rw [← hback_l, ← hback_r]
    rfl
  have hside : ∀ {t₁ t₂ : EdgeNiceTree V} (ht₂ : DigraphValid t₂)
      (hd : Disjoint (t₁.subtreeVerts \ t₁.bag) t₂.subtreeVerts)
      {M₁ M₂ : _root_.Digraph V} (hM₂ : M₂ ≤ processedGraph t₂)
      (z : V), z ∈ t₁.subtreeVerts \ t₁.bag →
      (MorseDigraph.IsUnmatched (M₁ ⊔ M₂) z ↔ MorseDigraph.IsUnmatched M₁ z) := by
    intro t₁ t₂ ht₂ hd M₁ M₂ hM₂ z hz
    have hz_not : z ∉ t₂.subtreeVerts := Finset.disjoint_left.mp hd hz
    simp only [MorseDigraph.isUnmatched_iff_not_isMatched, MorseDigraph.isMatched_iff,
      Digraph.sup_adj]
    refine not_congr ⟨?_, ?_⟩
    · rintro (⟨w, hw₁ | hw₂⟩ | ⟨w, hw₁ | hw₂⟩)
      · exact Or.inl ⟨w, hw₁⟩
      · exact (hz_not (ht₂.adj_mem_subtreeVerts (hM₂ hw₂)).1).elim
      · exact Or.inr ⟨w, hw₁⟩
      · exact (hz_not (ht₂.adj_mem_subtreeVerts (hM₂ hw₂)).2.1).elim
    · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
      · exact Or.inl ⟨w, Or.inl hw⟩
      · exact Or.inr ⟨w, Or.inl hw⟩
  simp only [rfmoCost_eq_sum, hsdiff_union, Finset.filter_union, hback_sup]
  rw [Finset.sum_union (hsdiff_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  · refine Finset.sum_congr (Finset.filter_congr fun z hz => ?_) fun _ _ => rfl
    exact (hside hr hdisj (M₂ := listBackwardArcs (processedGraph r) π_r)
      (fun _ _ h => h.1) z hz).symm
  · refine Finset.sum_congr (Finset.filter_congr fun z hz => ?_) fun _ _ => rfl
    have hcomm : listBackwardArcs (processedGraph l) π_l ⊔ listBackwardArcs (processedGraph r) π_r =
        listBackwardArcs (processedGraph r) π_r ⊔ listBackwardArcs (processedGraph l) π_l :=
      sup_comm _ _
    rw [hcomm]
    exact (hside hl hdisj_R (M₂ := listBackwardArcs (processedGraph l) π_l)
      (fun _ _ h => h.1) z hz).symm

private theorem dpTable_eq_rfmoOpt_leaf (ω : V → ℝ)
    {g : List V} (hg : IsVertexOrder (EdgeNiceTree.leaf : EdgeNiceTree V).bag g)
    {U : Finset V} (hU : U ⊆ (EdgeNiceTree.leaf : EdgeNiceTree V).bag) :
    dpTable ω (.leaf : EdgeNiceTree V) g U =
      rfmoOpt (EdgeNiceTree.leaf : EdgeNiceTree V).subtreeVerts
        (processedGraph (.leaf : EdgeNiceTree V)) ω
        (EdgeNiceTree.leaf : EdgeNiceTree V).bag g U := by
  classical
  have hg_nil : g = [] := by
    cases g with
    | nil => rfl
    | cons a _ => exact (Finset.notMem_empty a ((hg.2 a).mp List.mem_cons_self)).elim
  have hU_emp : U = ∅ := Finset.subset_empty.mp hU
  subst hg_nil hU_emp
  simp only [dpTable, dpLeaf, and_self, ↓reduceIte, EdgeNiceTree.subtreeVerts,
    processedGraph_leaf, EdgeNiceTree.bag]
  apply le_antisymm
  · refine le_rfmoOpt_iff.mpr fun π hπ => ?_
    have hnil : π = [] := by
      cases π with
      | nil => rfl
      | cons a _ => exact (Finset.notMem_empty a ((hπ.1.1.2 a).mp List.mem_cons_self)).elim
    subst hnil
    rw [rfmoCost_eq_sum]
    simp
  · have hcons : IsConsistentRFMO (∅ : Finset V) ⊥ ∅ [] ∅ [] := by
      refine ⟨⟨⟨List.nodup_nil, by simp⟩, ?_⟩, rfl, by simp⟩
      have hbot : listBackwardArcs (⊥ : _root_.Digraph V) [] = ⊥ := by ext; simp
      rw [hbot]; exact MorseDigraph.IsArcMatching.bot ⊥
    refine (rfmoOpt_le_of_consistent hcons).trans ?_
    rw [rfmoCost_eq_sum]
    simp

private theorem dpTable_eq_rfmoOpt_introduceVertex (ω : V → ℝ) (v : V) (c : EdgeNiceTree V)
    (ht : DigraphValid (.introduceVertex v c))
    (ih : ∀ {g : List V}, IsVertexOrder c.bag g → ∀ {U : Finset V}, U ⊆ c.bag →
      dpTable ω c g U = rfmoOpt c.subtreeVerts (processedGraph c) ω c.bag g U)
    {g : List V} (hg : IsVertexOrder (EdgeNiceTree.introduceVertex v c).bag g)
    {U : Finset V} (hU : U ⊆ (EdgeNiceTree.introduceVertex v c).bag) :
    dpTable ω (.introduceVertex v c) g U =
      rfmoOpt (EdgeNiceTree.introduceVertex v c).subtreeVerts
        (processedGraph (.introduceVertex v c)) ω
        (EdgeNiceTree.introduceVertex v c).bag g U := by
  classical
  obtain ⟨hv_not_W, hc_val⟩ := ht
  rw [EdgeNiceTree.bag] at hg hU
  have hv_not_X : v ∉ c.bag := fun h => hv_not_W (c.bag_subset_subtreeVerts h)
  simp only [dpTable, dpIntroVertex, EdgeNiceTree.subtreeVerts,
    processedGraph_introduceVertex, EdgeNiceTree.bag]
  have hv_unmatched : ∀ π : List V,
      ¬ MorseDigraph.IsMatched (listBackwardArcs (processedGraph c) π) v := by
    rintro π (⟨w, hvw, _⟩ | ⟨u, huv, _⟩)
    · exact hv_not_W (hc_val.adj_mem_subtreeVerts hvw).1
    · exact hv_not_W (hc_val.adj_mem_subtreeVerts huv).2.1
  by_cases hvU : v ∈ U
  · simp only [hvU, ↓reduceIte]
    exact (rfmoOpt_eq_top_of_forall_not_consistent fun π hπ =>
      hv_unmatched π ((hπ.2.2 v (Finset.mem_insert_self _ _)).mp hvU)).symm
  · simp only [hvU, ↓reduceIte]
    have hU_sub_c : U ⊆ c.bag := fun x hx =>
      (Finset.mem_insert.mp (hU hx)).resolve_left fun hxv => hvU (hxv ▸ hx)
    have hU_inter : U ∩ c.bag = U := Finset.inter_eq_left.mpr hU_sub_c
    have hg_erase : IsVertexOrder c.bag (g.erase v) := by
      refine ⟨hg.1.erase v, fun x => ?_⟩
      rw [hg.1.mem_erase_iff, hg.2, Finset.mem_insert]
      exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne,
        fun hx => ⟨fun hxv => hv_not_X (hxv ▸ hx), Or.inr hx⟩⟩
    rw [hU_inter, ih hg_erase hU_sub_c]
    have hsdiff_eq : insert v c.subtreeVerts \ insert v c.bag = c.subtreeVerts \ c.bag := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hxv : x = v
      · subst hxv; simp [hv_not_W]
      · simp [hxv]
    apply le_antisymm
    · refine le_rfmoOpt_iff.mpr fun π_t hπ_t => ?_
      obtain ⟨⟨hvo_t, hmatch_t⟩, hfil_t, hmask_t⟩ := hπ_t
      let π_s := π_t.erase v
      have hvo_s : IsVertexOrder c.subtreeVerts π_s := by
        refine ⟨hvo_t.1.erase v, fun x => ?_⟩
        rw [hvo_t.1.mem_erase_iff, hvo_t.2, Finset.mem_insert]
        exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne,
          fun hx => ⟨fun hxv => hv_not_W (hxv ▸ hx), Or.inr hx⟩⟩
      have hsub : π_s.Sublist π_t := List.erase_sublist
      have hback_eq : listBackwardArcs (processedGraph c) π_s =
          listBackwardArcs (processedGraph c) π_t :=
        listBackwardArcs_sublist_eq hc_val hsub hvo_t.1 hvo_s
      have hfil_s : π_s.filter (· ∈ c.bag) = g.erase v := by
        have h1 : (π_t.filter (· ∈ insert v c.bag)).erase v = g.erase v := by rw [hfil_t]
        rw [← h1]
        have h2 : (π_t.filter (· ∈ insert v c.bag)).erase v =
            (π_t.filter (· ∈ insert v c.bag)).filter (· ≠ v) :=
          List.Nodup.erase_eq_filter (hvo_t.1.filter _) v
        have h3 : π_s = π_t.filter (· ≠ v) := hvo_t.1.erase_eq_filter v
        rw [h2, h3, List.filter_filter, List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        by_cases hxv : x = v <;> simp [hxv, hv_not_X]
      have hcons_s :
          IsConsistentRFMO c.subtreeVerts (processedGraph c) c.bag (g.erase v) U π_s := by
        refine ⟨⟨hvo_s, hback_eq ▸ hmatch_t⟩, hfil_s, fun x hx => ?_⟩
        rw [hback_eq]
        exact hmask_t x (Finset.mem_insert_of_mem hx)
      have hcost : rfmoCost ω c.subtreeVerts c.bag (processedGraph c) π_s =
          rfmoCost ω (insert v c.subtreeVerts) (insert v c.bag) (processedGraph c) π_t := by
        simp only [rfmoCost_eq_sum, hsdiff_eq, hback_eq]
      rw [← hcost]
      exact rfmoOpt_le_of_consistent hcons_s
    · refine le_rfmoOpt_iff.mpr fun π_s hπ_s => ?_
      obtain ⟨⟨hvo_s, hmatch_s⟩, hfil_s, hmask_s⟩ := hπ_s
      obtain ⟨hvo_t, hsub, hfil_t⟩ :=
        extendOrderIntro_props c.bag_subset_subtreeVerts hv_not_W hg hvo_s hfil_s
      let π_t := extendOrderIntro v g π_s
      have hback_eq : listBackwardArcs (processedGraph c) π_t =
          listBackwardArcs (processedGraph c) π_s :=
        (listBackwardArcs_sublist_eq hc_val hsub hvo_t.1 hvo_s).symm
      have hcons_t : IsConsistentRFMO (insert v c.subtreeVerts) (processedGraph c)
          (insert v c.bag) g U π_t := by
        refine ⟨⟨hvo_t, hback_eq ▸ hmatch_s⟩, hfil_t, fun x hx => ?_⟩
        rw [hback_eq]
        rcases Finset.mem_insert.mp hx with rfl | hx_c
        · exact ⟨fun h => (hvU h).elim, fun h => (hv_unmatched π_s h).elim⟩
        · exact hmask_s x hx_c
      have hcost : rfmoCost ω (insert v c.subtreeVerts) (insert v c.bag) (processedGraph c) π_t =
          rfmoCost ω c.subtreeVerts c.bag (processedGraph c) π_s := by
        simp only [rfmoCost_eq_sum, hsdiff_eq, hback_eq]
      rw [← hcost]
      exact rfmoOpt_le_of_consistent hcons_t

private theorem dpTable_eq_rfmoOpt_introduceEdge (ω : V → ℝ) (u v : V) (c : EdgeNiceTree V)
    (ht : DigraphValid (.introduceEdge u v c))
    (ih : ∀ {g : List V}, IsVertexOrder c.bag g → ∀ {U : Finset V}, U ⊆ c.bag →
      dpTable ω c g U = rfmoOpt c.subtreeVerts (processedGraph c) ω c.bag g U)
    {g : List V} (hg : IsVertexOrder (EdgeNiceTree.introduceEdge u v c).bag g)
    {U : Finset V} (hU : U ⊆ (EdgeNiceTree.introduceEdge u v c).bag) :
    dpTable ω (.introduceEdge u v c) g U =
      rfmoOpt (EdgeNiceTree.introduceEdge u v c).subtreeVerts
        (processedGraph (.introduceEdge u v c)) ω
        (EdgeNiceTree.introduceEdge u v c).bag g U := by
  classical
  obtain ⟨hu_bag, hv_bag, hne_uv, hnot_adj, hc_val⟩ := ht
  simp only [dpTable, dpIntroEdge, EdgeNiceTree.subtreeVerts,
    processedGraph_introduceEdge, EdgeNiceTree.bag]
  have hu_g : u ∈ g := (hg.2 u).mpr hu_bag
  have hv_g : v ∈ g := (hg.2 v).mpr hv_bag
  have hidx_ne : g.idxOf u ≠ g.idxOf v := fun heq =>
    hne_uv ((List.idxOf_inj hu_g).mp heq)
  have hback_update : ∀ {π : List V}, IsVertexOrder c.subtreeVerts π →
      π.filter (· ∈ c.bag) = g →
      listBackwardArcs ((processedGraph c) ⊔ singleArc u v) π =
        if g.idxOf v < g.idxOf u then
          listBackwardArcs (processedGraph c) π ⊔ singleArc u v
        else listBackwardArcs (processedGraph c) π := fun hvo hfil => by
    simp only [listBackwardArcs_sup_singleArc,
      sublist_idxOf_lt_iff (hfil ▸ List.filter_sublist) hvo.1 hv_g hu_g]
  by_cases hfwd : g.idxOf u < g.idxOf v
  · simp only [hfwd, ↓reduceIte]
    rw [ih hg hU]
    have hback_same : ∀ {π : List V} (_hvo : IsVertexOrder c.subtreeVerts π)
        (_hfil : π.filter (· ∈ c.bag) = g),
        listBackwardArcs ((processedGraph c) ⊔ singleArc u v) π =
          listBackwardArcs (processedGraph c) π := fun hvo hfil => by
      simpa [not_lt.mpr hfwd.le] using hback_update hvo hfil
    apply le_antisymm
    · refine le_rfmoOpt_iff.mpr fun π hπ => ?_
      obtain ⟨⟨hvo, hmatch⟩, hfil, hmask⟩ := hπ
      have hback := hback_same hvo hfil
      rw [hback] at hmatch hmask
      have hcons_c : IsConsistentRFMO c.subtreeVerts (processedGraph c) c.bag g U π :=
        ⟨⟨hvo, { hmatch with le := fun _ _ h => h.1 }⟩, hfil, hmask⟩
      have hcost : rfmoCost ω c.subtreeVerts c.bag (processedGraph c) π =
          rfmoCost ω c.subtreeVerts c.bag
            ((processedGraph c) ⊔ singleArc u v) π := by
        simp only [rfmoCost_eq_sum, hback]
      rw [← hcost]
      exact rfmoOpt_le_of_consistent hcons_c
    · refine le_rfmoOpt_iff.mpr fun π hπ => ?_
      obtain ⟨⟨hvo, hmatch⟩, hfil, hmask⟩ := hπ
      have hback := hback_same hvo hfil
      rw [← hback] at hmatch hmask
      have hcons_t : IsConsistentRFMO c.subtreeVerts
          ((processedGraph c) ⊔ singleArc u v) c.bag g U π :=
        ⟨⟨hvo, { hmatch with le := hmatch.le.trans le_sup_left }⟩, hfil, hmask⟩
      have hcost : rfmoCost ω c.subtreeVerts c.bag
          ((processedGraph c) ⊔ singleArc u v) π =
          rfmoCost ω c.subtreeVerts c.bag (processedGraph c) π := by
        simp only [rfmoCost_eq_sum, hback]
      rw [← hcost]
      exact rfmoOpt_le_of_consistent hcons_t
  · have hv_lt_u : g.idxOf v < g.idxOf u := lt_of_le_of_ne (not_lt.mp hfwd) hidx_ne.symm
    simp only [hfwd, hv_lt_u, true_and, ↓reduceIte]
    by_cases huvU : u ∈ U ∧ v ∈ U
    · simp only [huvU, and_self, ↓reduceIte]
      have hU' : (U.erase u).erase v ⊆ c.bag :=
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hU
      rw [ih hg hU']
      have hback_add : ∀ {π : List V} (_hvo : IsVertexOrder c.subtreeVerts π)
          (_hfil : π.filter (· ∈ c.bag) = g),
          listBackwardArcs ((processedGraph c) ⊔ singleArc u v) π =
            listBackwardArcs (processedGraph c) π ⊔ singleArc u v := fun hvo hfil => by
        simpa [hv_lt_u] using hback_update hvo hfil
      have hcost_same : ∀ π : List V,
          rfmoCost ω c.subtreeVerts c.bag (processedGraph c) π =
            rfmoCost ω c.subtreeVerts c.bag
              ((processedGraph c) ⊔ singleArc u v) π := by
        intro π
        rw [rfmoCost_eq_sum, rfmoCost_eq_sum]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext z
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        refine and_congr_right fun ⟨_, hz_not_bag⟩ => ?_
        have hzu : z ≠ u := fun h => hz_not_bag (h ▸ hu_bag)
        have hzv : z ≠ v := fun h => hz_not_bag (h ▸ hv_bag)
        simp only [MorseDigraph.isUnmatched_iff_not_isMatched, MorseDigraph.isMatched_iff,
          listBackwardArcs_adj, Digraph.sup_adj, singleArc_adj]
        constructor <;> intro hnot hmat <;> apply hnot
        · rcases hmat with ⟨w, hw | ⟨rfl, rfl⟩, hlt⟩ | ⟨y, hy | ⟨rfl, rfl⟩, hlt⟩
          · exact Or.inl ⟨w, hw, hlt⟩
          · exact (hzu rfl).elim
          · exact Or.inr ⟨y, hy, hlt⟩
          · exact (hzv rfl).elim
        · rcases hmat with ⟨w, ⟨hw, hlt⟩⟩ | ⟨y, ⟨hy, hlt⟩⟩
          · exact Or.inl ⟨w, Or.inl hw, hlt⟩
          · exact Or.inr ⟨y, Or.inl hy, hlt⟩
      apply le_antisymm
      · refine le_rfmoOpt_iff.mpr fun π hπ => ?_
        obtain ⟨⟨hvo, hmatch_t⟩, hfil, hmask_t⟩ := hπ
        rw [hback_add hvo hfil] at hmatch_t hmask_t
        have hmatch_s : MorseDigraph.IsArcMatching (processedGraph c)
            (listBackwardArcs (processedGraph c) π) :=
          isArcMatching_of_le hmatch_t (fun _ _ h => h.1) (fun _ _ h => Or.inl h)
        have hu_unm : ¬ MorseDigraph.IsMatched (listBackwardArcs (processedGraph c) π) u := by
          rintro (⟨w, hw⟩ | ⟨z, hz⟩)
          · have hveq : w = v := hmatch_t.out_unique (Or.inl hw) (Or.inr ⟨rfl, rfl⟩)
            exact hnot_adj (hveq ▸ hw.1)
          · exact hmatch_t.no_consecutive (Or.inl hz) (Or.inr ⟨rfl, rfl⟩)
        have hv_unm : ¬ MorseDigraph.IsMatched (listBackwardArcs (processedGraph c) π) v := by
          rintro (⟨w, hw⟩ | ⟨z, hz⟩)
          · exact hmatch_t.no_consecutive (Or.inr ⟨rfl, rfl⟩) (Or.inl hw)
          · have hueq : z = u := hmatch_t.in_unique (Or.inl hz) (Or.inr ⟨rfl, rfl⟩)
            exact hnot_adj (hueq ▸ hz.1)
        have hcons_s : IsConsistentRFMO c.subtreeVerts (processedGraph c) c.bag g
            ((U.erase u).erase v) π := by
          refine ⟨⟨hvo, hmatch_s⟩, hfil, fun x hx => ?_⟩
          by_cases hxu : x = u
          · subst hxu
            simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, and_false, false_iff]
            exact hu_unm
          by_cases hxv : x = v
          · subst hxv
            simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, false_iff]
            exact hv_unm
          have hxU_iff : x ∈ (U.erase u).erase v ↔ x ∈ U := by simp [hxu, hxv]
          rw [hxU_iff, hmask_t x hx]
          simp only [MorseDigraph.isMatched_iff, Digraph.sup_adj, singleArc_adj]
          constructor
          · rintro (⟨w, hw | ⟨rfl, rfl⟩⟩ | ⟨z, hz | ⟨rfl, rfl⟩⟩)
            · exact Or.inl ⟨w, hw⟩
            · exact (hxu rfl).elim
            · exact Or.inr ⟨z, hz⟩
            · exact (hxv rfl).elim
          · rintro (⟨w, hw⟩ | ⟨z, hz⟩)
            · exact Or.inl ⟨w, Or.inl hw⟩
            · exact Or.inr ⟨z, Or.inl hz⟩
        rw [← hcost_same π]
        exact rfmoOpt_le_of_consistent hcons_s
      · refine le_rfmoOpt_iff.mpr fun π hπ => ?_
        obtain ⟨⟨hvo, hmatch_s⟩, hfil, hmask_s⟩ := hπ
        have hu_not_U' : u ∉ (U.erase u).erase v := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        have hv_not_U' : v ∉ (U.erase u).erase v := fun h => (Finset.mem_erase.mp h).1 rfl
        have hu_unm : ¬ MorseDigraph.IsMatched (listBackwardArcs (processedGraph c) π) u :=
          fun h => hu_not_U' ((hmask_s u hu_bag).mpr h)
        have hv_unm : ¬ MorseDigraph.IsMatched (listBackwardArcs (processedGraph c) π) v :=
          fun h => hv_not_U' ((hmask_s v hv_bag).mpr h)
        have hcons_t : IsConsistentRFMO c.subtreeVerts
            ((processedGraph c) ⊔ singleArc u v) c.bag g U π := by
          refine ⟨⟨hvo, ?_⟩, hfil, fun x hx => ?_⟩
          · rw [hback_add hvo hfil]
            refine
              { le := sup_le (hmatch_s.le.trans le_sup_left) le_sup_right
                out_unique := fun a b₁ b₂ h₁ h₂ => ?_
                in_unique := fun a₁ a₂ b h₁ h₂ => ?_
                no_consecutive := fun a b d h₁ h₂ => ?_ }
            · rcases h₁ with h₁' | ⟨h₁a, h₁b⟩ <;> rcases h₂ with h₂' | ⟨h₂a, h₂b⟩
              · exact hmatch_s.out_unique h₁' h₂'
              · subst h₂a h₂b; exact (hu_unm (Or.inl ⟨b₁, h₁'⟩)).elim
              · subst h₁a h₁b; exact (hu_unm (Or.inl ⟨b₂, h₂'⟩)).elim
              · exact h₁b.trans h₂b.symm
            · rcases h₁ with h₁' | ⟨h₁a, h₁b⟩ <;> rcases h₂ with h₂' | ⟨h₂a, h₂b⟩
              · exact hmatch_s.in_unique h₁' h₂'
              · subst h₂a h₂b; exact (hv_unm (Or.inr ⟨a₁, h₁'⟩)).elim
              · subst h₁a h₁b; exact (hv_unm (Or.inr ⟨a₂, h₂'⟩)).elim
              · exact h₁a.trans h₂a.symm
            · rcases h₁ with h₁' | ⟨rfl, rfl⟩ <;> rcases h₂ with h₂' | ⟨heq, rfl⟩
              · exact hmatch_s.no_consecutive h₁' h₂'
              · subst heq; exact hu_unm (Or.inr ⟨a, h₁'⟩)
              · exact hv_unm (Or.inl ⟨d, h₂'⟩)
              · exact hne_uv heq.symm
          · rw [hback_add hvo hfil]
            by_cases hxu : x = u
            · subst hxu
              exact ⟨fun _ => Or.inl ⟨v, Or.inr ⟨rfl, rfl⟩⟩, fun _ => huvU.1⟩
            by_cases hxv : x = v
            · subst hxv
              exact ⟨fun _ => Or.inr ⟨u, Or.inr ⟨rfl, rfl⟩⟩, fun _ => huvU.2⟩
            have hxU_iff : x ∈ (U.erase u).erase v ↔ x ∈ U := by simp [hxu, hxv]
            rw [← hxU_iff, hmask_s x hx]
            simp only [MorseDigraph.isMatched_iff, Digraph.sup_adj,
              singleArc_adj]
            constructor
            · rintro (⟨w, hw⟩ | ⟨z, hz⟩)
              · exact Or.inl ⟨w, Or.inl hw⟩
              · exact Or.inr ⟨z, Or.inl hz⟩
            · rintro (⟨w, hw | ⟨rfl, rfl⟩⟩ | ⟨z, hz | ⟨rfl, rfl⟩⟩)
              · exact Or.inl ⟨w, hw⟩
              · exact (hxu rfl).elim
              · exact Or.inr ⟨z, hz⟩
              · exact (hxv rfl).elim
        rw [hcost_same π]
        exact rfmoOpt_le_of_consistent hcons_t
    · simp only [huvU, ↓reduceIte]
      refine (rfmoOpt_eq_top_of_forall_not_consistent fun π hπ => ?_).symm
      obtain ⟨⟨hvo, _⟩, hfil, hmask⟩ := hπ
      have hsub : g.Sublist π := hfil ▸ List.filter_sublist
      have hvu_π : π.idxOf v < π.idxOf u :=
        (sublist_idxOf_lt_iff hsub hvo.1 hv_g hu_g).mp hv_lt_u
      have hadj_back : (listBackwardArcs ((processedGraph c) ⊔ singleArc u v) π).Adj
          u v := ⟨Or.inr ⟨rfl, rfl⟩, hvu_π⟩
      have huU : u ∈ U := (hmask u hu_bag).mpr (Or.inl ⟨v, hadj_back⟩)
      have hvU : v ∈ U := (hmask v hv_bag).mpr (Or.inr ⟨u, hadj_back⟩)
      exact huvU ⟨huU, hvU⟩

private theorem dpTable_eq_rfmoOpt_forget (ω : V → ℝ) (v : V) (c : EdgeNiceTree V)
    (ht : DigraphValid (.forget v c))
    (ih : ∀ {g : List V}, IsVertexOrder c.bag g → ∀ {U : Finset V}, U ⊆ c.bag →
      dpTable ω c g U = rfmoOpt c.subtreeVerts (processedGraph c) ω c.bag g U)
    {g : List V} (hg : IsVertexOrder (EdgeNiceTree.forget v c).bag g)
    {U : Finset V} (hU : U ⊆ (EdgeNiceTree.forget v c).bag) :
    dpTable ω (.forget v c) g U =
      rfmoOpt (EdgeNiceTree.forget v c).subtreeVerts
        (processedGraph (.forget v c)) ω
        (EdgeNiceTree.forget v c).bag g U := by
  classical
  obtain ⟨hv_bag, hc_val⟩ := ht
  rw [EdgeNiceTree.bag] at hg hU
  simp only [dpTable, dpForgetVertex, EdgeNiceTree.subtreeVerts,
    processedGraph_forget, EdgeNiceTree.bag]
  have hv_not_g : v ∉ g := fun h => (Finset.mem_erase.mp ((hg.2 v).mp h)).1 rfl
  have hv_not_U : v ∉ U := fun h => (Finset.mem_erase.mp (hU h)).1 rfl
  have hins_vo : ∀ i ∈ Finset.range (g.length + 1),
      IsVertexOrder c.bag (g.insertIdx i v) := by
    intro i hi
    have hle : i ≤ g.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnd_ins : (g.insertIdx i v).Nodup :=
      (List.perm_insertIdx v g hle).nodup_iff.mpr (List.nodup_cons.mpr ⟨hv_not_g, hg.1⟩)
    refine ⟨hnd_ins, fun x => ?_⟩
    rw [List.mem_insertIdx hle, hg.2, Finset.mem_erase]
    by_cases hxv : x = v
    · subst hxv; simp [hv_bag]
    · simp [hxv]
  have hU_sub_c : U ⊆ c.bag := hU.trans (Finset.erase_subset v c.bag)
  have hU_ins_sub_c : insert v U ⊆ c.bag := Finset.insert_subset hv_bag hU_sub_c
  have hv_W : v ∈ c.subtreeVerts := c.bag_subset_subtreeVerts hv_bag
  have hsdiff_eq : c.subtreeVerts \ c.bag.erase v = insert v (c.subtreeVerts \ c.bag) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    by_cases hxv : x = v
    · subst hxv; simp [hv_W, hv_bag]
    · simp [hxv]
  have hv_not_sdiff : v ∉ c.subtreeVerts \ c.bag := fun h => (Finset.mem_sdiff.mp h).2 hv_bag
  have hrew : (Finset.range (g.length + 1)).inf (fun i =>
      min (dpTable ω c (g.insertIdx i v) U + (ω v : WithTop ℝ))
          (dpTable ω c (g.insertIdx i v) (insert v U))) =
      (Finset.range (g.length + 1)).inf (fun i =>
        min (rfmoOpt c.subtreeVerts (processedGraph c) ω c.bag (g.insertIdx i v) U +
              (ω v : WithTop ℝ))
            (rfmoOpt c.subtreeVerts (processedGraph c) ω c.bag (g.insertIdx i v)
              (insert v U))) := by
    refine Finset.inf_congr rfl fun i hi => ?_
    rw [ih (hins_vo i hi) hU_sub_c, ih (hins_vo i hi) hU_ins_sub_c]
  rw [hrew]
  apply le_antisymm
  · -- Completeness
    refine le_rfmoOpt_iff.mpr fun π hπ => ?_
    obtain ⟨⟨hvo, hmatch⟩, hfil, hmask⟩ := hπ
    let g_c := π.filter (· ∈ c.bag)
    have hg_c_nd : g_c.Nodup := hvo.1.filter _
    have hv_gc : v ∈ g_c :=
      List.mem_filter.mpr ⟨(hvo.2 v).mpr hv_W, decide_eq_true hv_bag⟩
    have herase_gc : g_c.erase v = g := by
      rw [hg_c_nd.erase_eq_filter v, List.filter_filter, ← hfil]
      refine List.filter_congr fun x _ => ?_
      by_cases hxv : x = v <;> simp [hxv]
    let i := g_c.idxOf v
    have hi_lt : i < g_c.length := List.idxOf_lt_length_of_mem hv_gc
    have hlen_gc : g_c.length = g.length + 1 := by
      rw [← herase_gc, List.length_erase_of_mem hv_gc]
      omega
    have hi_range : i ∈ Finset.range (g.length + 1) :=
      Finset.mem_range.mpr (hlen_gc ▸ hi_lt)
    have hins_gc : g.insertIdx i v = g_c := by
      rw [← herase_gc, ← List.eraseIdx_idxOf_eq_erase]
      simpa only [i, List.getElem_idxOf hi_lt] using List.insertIdx_eraseIdx_getElem hi_lt
    refine (Finset.inf_le hi_range).trans ?_
    by_cases hv_mat : MorseDigraph.IsMatched (listBackwardArcs (processedGraph c) π) v
    · refine (min_le_right _ _).trans ?_
      have hcons_c : IsConsistentRFMO c.subtreeVerts (processedGraph c) c.bag
          (g.insertIdx i v) (insert v U) π := by
        refine ⟨⟨hvo, hmatch⟩, hins_gc.symm, fun x hx => ?_⟩
        by_cases hxv : x = v
        · subst hxv
          simp only [Finset.mem_insert, true_or, true_iff]
          exact hv_mat
        · simp only [Finset.mem_insert, hxv, false_or]
          exact hmask x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
      have hcost : rfmoCost ω c.subtreeVerts c.bag (processedGraph c) π =
          rfmoCost ω c.subtreeVerts (c.bag.erase v) (processedGraph c) π :=
        (rfmoCost_forget_matched ω hsdiff_eq hv_mat).symm
      rw [← hcost]
      exact rfmoOpt_le_of_consistent hcons_c
    · refine (min_le_left _ _).trans ?_
      have hcons_c : IsConsistentRFMO c.subtreeVerts (processedGraph c) c.bag
          (g.insertIdx i v) U π := by
        refine ⟨⟨hvo, hmatch⟩, hins_gc.symm, fun x hx => ?_⟩
        by_cases hxv : x = v
        · subst hxv; exact ⟨fun h => (hv_not_U h).elim, fun h => (hv_mat h).elim⟩
        · exact hmask x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
      have hcost : rfmoCost ω c.subtreeVerts c.bag (processedGraph c) π + ω v =
          rfmoCost ω c.subtreeVerts (c.bag.erase v) (processedGraph c) π :=
        (rfmoCost_forget_unmatched ω hsdiff_eq hv_not_sdiff hv_mat).symm
      refine (add_le_add (rfmoOpt_le_of_consistent hcons_c) le_rfl).trans ?_
      rw [← WithTop.coe_add, hcost]
  · -- Soundness
    refine Finset.le_inf fun i hi => ?_
    have hle_i : i ≤ g.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfil_of_child : ∀ {π : List V}, π.filter (· ∈ c.bag) = g.insertIdx i v →
        π.filter (· ∈ c.bag.erase v) = g := by
      intro π hfil_c
      have h1 : (π.filter (· ∈ c.bag)).filter (· ≠ v) = g := by
        rw [hfil_c]
        exact filter_ne_insertIdx hv_not_g hle_i
      rw [← h1, List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      by_cases hxv : x = v <;> simp [hxv]
    refine le_min ?_ ?_
    · by_cases htop :
          rfmoOpt c.subtreeVerts (processedGraph c) ω c.bag (g.insertIdx i v) U = ⊤
      · simp [htop]
      obtain ⟨π, hcons_c, hmin⟩ := exists_consistent_eq_rfmoOpt htop
      rw [hmin]
      obtain ⟨⟨hvo, hmatch⟩, hfil_c, hmask_c⟩ := hcons_c
      have hcons_p : IsConsistentRFMO c.subtreeVerts (processedGraph c) (c.bag.erase v) g U π := by
        refine ⟨⟨hvo, hmatch⟩, hfil_of_child hfil_c, fun x hx => ?_⟩
        exact hmask_c x (Finset.erase_subset v c.bag hx)
      have hunm_v : MorseDigraph.IsUnmatched (listBackwardArcs (processedGraph c) π) v :=
        fun hmat => hv_not_U ((hmask_c v hv_bag).mpr hmat)
      have hcost : rfmoCost ω c.subtreeVerts (c.bag.erase v) (processedGraph c) π =
          rfmoCost ω c.subtreeVerts c.bag (processedGraph c) π + ω v :=
        rfmoCost_forget_unmatched ω hsdiff_eq hv_not_sdiff hunm_v
      refine (rfmoOpt_le_of_consistent hcons_p).trans ?_
      rw [hcost, WithTop.coe_add]
    · refine le_rfmoOpt_iff.mpr fun π hπ => ?_
      obtain ⟨⟨hvo, hmatch⟩, hfil_c, hmask_c⟩ := hπ
      have hcons_p : IsConsistentRFMO c.subtreeVerts (processedGraph c) (c.bag.erase v) g U π := by
        refine ⟨⟨hvo, hmatch⟩, hfil_of_child hfil_c, fun x hx => ?_⟩
        obtain ⟨hxv, hxc⟩ := Finset.mem_erase.mp hx
        have hmem_ins : x ∈ insert v U ↔ x ∈ U := by simp [hxv]
        rw [← hmem_ins]
        exact hmask_c x hxc
      have hmat_v : MorseDigraph.IsMatched (listBackwardArcs (processedGraph c) π) v :=
        (hmask_c v hv_bag).mp (Finset.mem_insert_self v U)
      have hcost : rfmoCost ω c.subtreeVerts (c.bag.erase v) (processedGraph c) π =
          rfmoCost ω c.subtreeVerts c.bag (processedGraph c) π :=
        rfmoCost_forget_matched ω hsdiff_eq hmat_v
      refine (rfmoOpt_le_of_consistent hcons_p).trans ?_
      rw [hcost]

private theorem dpTable_eq_rfmoOpt_join (ω : V → ℝ) (l r : EdgeNiceTree V)
    (ht : DigraphValid (.join l r))
    (ihL : ∀ {g : List V}, IsVertexOrder l.bag g → ∀ {U : Finset V}, U ⊆ l.bag →
      dpTable ω l g U = rfmoOpt l.subtreeVerts (processedGraph l) ω l.bag g U)
    (ihR : ∀ {g : List V}, IsVertexOrder r.bag g → ∀ {U : Finset V}, U ⊆ r.bag →
      dpTable ω r g U = rfmoOpt r.subtreeVerts (processedGraph r) ω r.bag g U)
    {g : List V} (hg : IsVertexOrder (EdgeNiceTree.join l r).bag g)
    {U : Finset V} (hU : U ⊆ (EdgeNiceTree.join l r).bag) :
    dpTable ω (.join l r) g U =
      rfmoOpt (EdgeNiceTree.join l r).subtreeVerts
        (processedGraph (.join l r)) ω
        (EdgeNiceTree.join l r).bag g U := by
  classical
  obtain ⟨hbag_eq, hdisj, hbag_edges, hl_val, hr_val⟩ := ht
  simp only [dpTable, dpJoin, EdgeNiceTree.subtreeVerts,
    processedGraph_join, EdgeNiceTree.bag]
  set MI := bagInternalMatched (processedGraph l) l.bag g
  have hMI_mem : ∀ {π : List V} (hnd : π.Nodup) (hfil : π.filter (· ∈ l.bag) = g)
      {x : V} (hx : x ∈ l.bag),
      x ∈ MI ↔ ∃ y ∈ l.bag,
        (listBackwardArcs (processedGraph l) π).Adj x y ∨
        (listBackwardArcs (processedGraph l) π).Adj y x := by
    intro π hnd hfil x hx
    have hsub : g.Sublist π := hfil ▸ List.filter_sublist
    simp only [MI, bagInternalMatched, Finset.mem_filter, hx, true_and, listBackwardArcs_adj]
    refine exists_congr fun y => and_congr_right fun hy => ?_
    have hxg : x ∈ g := (hg.2 x).mpr hx
    have hyg : y ∈ g := (hg.2 y).mpr hy
    rw [sublist_idxOf_lt_iff hsub hnd hyg hxg, sublist_idxOf_lt_iff hsub hnd hxg hyg]
  by_cases hMI_sub : MI ⊆ U
  · simp only [hMI_sub, ↓reduceIte]
    have hrew : ((U \ MI).powerset).inf (fun A =>
        dpTable ω l g (MI ∪ A) + dpTable ω r g (MI ∪ ((U \ MI) \ A))) =
        ((U \ MI).powerset).inf (fun A =>
          rfmoOpt l.subtreeVerts (processedGraph l) ω l.bag g (MI ∪ A) +
          rfmoOpt r.subtreeVerts (processedGraph r) ω r.bag g (MI ∪ ((U \ MI) \ A))) := by
      refine Finset.inf_congr rfl fun A hA => ?_
      have hA_sub : A ⊆ U \ MI := Finset.mem_powerset.mp hA
      have hUL : MI ∪ A ⊆ l.bag :=
        Finset.union_subset (hMI_sub.trans hU) ((hA_sub.trans Finset.sdiff_subset).trans hU)
      have hUR : MI ∪ ((U \ MI) \ A) ⊆ r.bag := hbag_eq ▸
        Finset.union_subset (hMI_sub.trans hU)
          ((Finset.sdiff_subset.trans Finset.sdiff_subset).trans hU)
      rw [ihL hg hUL, ihR (hbag_eq ▸ hg) hUR]
    rw [hrew]
    apply le_antisymm
    · refine le_rfmoOpt_iff.mpr fun π_t hπ_t => ?_
      obtain ⟨⟨hvo_t, hmatch_t⟩, hfil_t, hmask_t⟩ := hπ_t
      let π_l := π_t.filter (· ∈ l.subtreeVerts)
      let π_r := π_t.filter (· ∈ r.subtreeVerts)
      have hvo_l : IsVertexOrder l.subtreeVerts π_l := by
        refine ⟨hvo_t.1.filter _, fun x => ?_⟩
        rw [List.mem_filter, hvo_t.2, Finset.mem_union, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun hx => ⟨Or.inl hx, hx⟩⟩
      have hvo_r : IsVertexOrder r.subtreeVerts π_r := by
        refine ⟨hvo_t.1.filter _, fun x => ?_⟩
        rw [List.mem_filter, hvo_t.2, Finset.mem_union, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun hx => ⟨Or.inr hx, hx⟩⟩
      have hback_l_eq : listBackwardArcs (processedGraph l) π_l =
          listBackwardArcs (processedGraph l) π_t :=
        listBackwardArcs_sublist_eq hl_val List.filter_sublist hvo_t.1 hvo_l
      have hback_r_eq : listBackwardArcs (processedGraph r) π_r =
          listBackwardArcs (processedGraph r) π_t :=
        listBackwardArcs_sublist_eq hr_val List.filter_sublist hvo_t.1 hvo_r
      have hback_l : ∀ a b, (listBackwardArcs (processedGraph l) π_l).Adj a b ↔
          (listBackwardArcs (processedGraph l) π_t).Adj a b := fun a b => by
        rw [hback_l_eq]
      have hback_r : ∀ a b, (listBackwardArcs (processedGraph r) π_r).Adj a b ↔
          (listBackwardArcs (processedGraph r) π_t).Adj a b := fun a b => by
        rw [hback_r_eq]
      have hfil_l : π_l.filter (· ∈ l.bag) = g := by
        dsimp only [π_l]
        rw [List.filter_filter, ← hfil_t]
        refine List.filter_congr fun x _ => ?_
        by_cases hx : x ∈ l.bag
        · simp [hx, l.bag_subset_subtreeVerts hx]
        · simp [hx]
      have hfil_r : π_r.filter (· ∈ r.bag) = g := by
        dsimp only [π_r]
        rw [List.filter_filter, ← hbag_eq, ← hfil_t]
        refine List.filter_congr fun x _ => ?_
        by_cases hx : x ∈ l.bag
        · have hxR : x ∈ r.subtreeVerts := r.bag_subset_subtreeVerts (hbag_eq ▸ hx)
          simp [hx, hxR]
        · simp [hx]
      have hsub_l : listBackwardArcs (processedGraph l) π_l ≤
          listBackwardArcs ((processedGraph l) ⊔ (processedGraph r)) π_t :=
        fun a b h => ⟨Or.inl ((hback_l a b).mp h).1, ((hback_l a b).mp h).2⟩
      have hsub_r : listBackwardArcs (processedGraph r) π_r ≤
          listBackwardArcs ((processedGraph l) ⊔ (processedGraph r)) π_t :=
        fun a b h => ⟨Or.inr ((hback_r a b).mp h).1, ((hback_r a b).mp h).2⟩
      have hmatch_l : MorseDigraph.IsArcMatching (processedGraph l)
          (listBackwardArcs (processedGraph l) π_l) :=
        isArcMatching_of_le hmatch_t (fun _ _ h => h.1) hsub_l
      have hmatch_r : MorseDigraph.IsArcMatching (processedGraph r)
          (listBackwardArcs (processedGraph r) π_r) :=
        isArcMatching_of_le hmatch_t (fun _ _ h => h.1) hsub_r
      let U_l := l.bag.filter fun x =>
        MorseDigraph.IsMatched (listBackwardArcs (processedGraph l) π_l) x
      let A := U_l \ MI
      have hA_sub : A ⊆ U \ MI := by
        intro x hx
        obtain ⟨hxUl, hxnotMI⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hxbag, hxmat_l⟩ := Finset.mem_filter.mp hxUl
        refine Finset.mem_sdiff.mpr ⟨(hmask_t x hxbag).mpr ?_, hxnotMI⟩
        rcases hxmat_l with ⟨y, hxy⟩ | ⟨y, hyx⟩
        · exact Or.inl ⟨y, hsub_l hxy⟩
        · exact Or.inr ⟨y, hsub_l hyx⟩
      have hMI_sub_Ul : MI ⊆ U_l := by
        intro x hxMI
        have hxbag : x ∈ l.bag := bagInternalMatched_subset _ _ _ hxMI
        obtain ⟨y, _, hxy | hyx⟩ := (hMI_mem hvo_t.1 hfil_t hxbag).mp hxMI
        · exact Finset.mem_filter.mpr ⟨hxbag, Or.inl ⟨y, (hback_l x y).mpr hxy⟩⟩
        · exact Finset.mem_filter.mpr ⟨hxbag, Or.inr ⟨y, (hback_l y x).mpr hyx⟩⟩
      have hUl_eq : MI ∪ A = U_l := Finset.union_sdiff_of_subset hMI_sub_Ul
      have hUr_iff : ∀ x ∈ r.bag, x ∈ MI ∪ ((U \ MI) \ A) ↔
          MorseDigraph.IsMatched (listBackwardArcs (processedGraph r) π_r) x := by
        intro x hxRbag
        have hxbag : x ∈ l.bag := hbag_eq.symm ▸ hxRbag
        by_cases hxMI : x ∈ MI
        · simp only [Finset.mem_union, hxMI, true_or, true_iff]
          obtain ⟨y, hybag, hxy | hyx⟩ := (hMI_mem hvo_t.1 hfil_t hxbag).mp hxMI
          · exact Or.inl ⟨y, (hback_r x y).mpr ⟨(hbag_edges x hxbag y hybag).mp hxy.1, hxy.2⟩⟩
          · exact Or.inr ⟨y, (hback_r y x).mpr ⟨(hbag_edges y hybag x hxbag).mp hyx.1, hyx.2⟩⟩
        · simp only [Finset.mem_union, hxMI, false_or, Finset.mem_sdiff, A, U_l,
            Finset.mem_filter, hxbag, true_and, not_false_eq_true, and_true]
          constructor
          · rintro ⟨hxU, hnot_l⟩
            have hxmat_t := (hmask_t x hxbag).mp hxU
            rcases hxmat_t with ⟨y, ⟨hyL | hyR, hlt⟩⟩ | ⟨y, ⟨hyL | hyR, hlt⟩⟩
            · exact (hnot_l (Or.inl ⟨y, (hback_l x y).mpr ⟨hyL, hlt⟩⟩)).elim
            · exact Or.inl ⟨y, (hback_r x y).mpr ⟨hyR, hlt⟩⟩
            · exact (hnot_l (Or.inr ⟨y, (hback_l y x).mpr ⟨hyL, hlt⟩⟩)).elim
            · exact Or.inr ⟨y, (hback_r y x).mpr ⟨hyR, hlt⟩⟩
          · intro hxmat_r
            have hxmat_t : MorseDigraph.IsMatched
                (listBackwardArcs ((processedGraph l) ⊔ (processedGraph r)) π_t) x := by
              rcases hxmat_r with ⟨y, hxy⟩ | ⟨y, hyx⟩
              · exact Or.inl ⟨y, hsub_r hxy⟩
              · exact Or.inr ⟨y, hsub_r hyx⟩
            refine ⟨(hmask_t x hxbag).mpr hxmat_t, fun hxmat_l => ?_⟩
            have hnot_bag_l : ∀ y, (listBackwardArcs (processedGraph l) π_l).Adj x y ∨
                (listBackwardArcs (processedGraph l) π_l).Adj y x → y ∈ l.subtreeVerts \ l.bag := by
              rintro y (hxy | hyx)
              · have hyW := (hl_val.adj_mem_subtreeVerts hxy.1).2.1
                exact Finset.mem_sdiff.mpr ⟨hyW, fun hyb =>
                  hxMI ((hMI_mem hvo_t.1 hfil_t hxbag).mpr
                    ⟨y, hyb, Or.inl ((hback_l x y).mp hxy)⟩)⟩
              · have hyW := (hl_val.adj_mem_subtreeVerts hyx.1).1
                exact Finset.mem_sdiff.mpr ⟨hyW, fun hyb =>
                  hxMI ((hMI_mem hvo_t.1 hfil_t hxbag).mpr
                    ⟨y, hyb, Or.inr ((hback_l y x).mp hyx)⟩)⟩
            have hmem_r : ∀ y, (listBackwardArcs (processedGraph r) π_r).Adj x y ∨
                (listBackwardArcs (processedGraph r) π_r).Adj y x → y ∈ r.subtreeVerts := by
              rintro y (hxy | hyx)
              · exact (hr_val.adj_mem_subtreeVerts hxy.1).2.1
              · exact (hr_val.adj_mem_subtreeVerts hyx.1).1
            rcases hxmat_l with ⟨y₁, hy₁⟩ | ⟨y₁, hy₁⟩ <;>
              rcases hxmat_r with ⟨y₂, hy₂⟩ | ⟨y₂, hy₂⟩
            · have heq := hmatch_t.out_unique (hsub_l hy₁) (hsub_r hy₂)
              exact Finset.disjoint_left.mp hdisj (hnot_bag_l y₁ (Or.inl hy₁))
                (heq ▸ hmem_r y₂ (Or.inl hy₂))
            · exact hmatch_t.no_consecutive (hsub_r hy₂) (hsub_l hy₁)
            · exact hmatch_t.no_consecutive (hsub_l hy₁) (hsub_r hy₂)
            · have heq := hmatch_t.in_unique (hsub_l hy₁) (hsub_r hy₂)
              exact Finset.disjoint_left.mp hdisj (hnot_bag_l y₁ (Or.inr hy₁))
                (heq ▸ hmem_r y₂ (Or.inr hy₂))
      have hcons_l : IsConsistentRFMO l.subtreeVerts (processedGraph l) l.bag g (MI ∪ A) π_l := by
        refine ⟨⟨hvo_l, hmatch_l⟩, hfil_l, fun x hx => ?_⟩
        rw [hUl_eq]
        simp [U_l, hx]
      have hcons_r : IsConsistentRFMO r.subtreeVerts (processedGraph r) r.bag g
          (MI ∪ ((U \ MI) \ A)) π_r :=
        ⟨⟨hvo_r, hmatch_r⟩, hfil_r, hUr_iff⟩
      have hcost_sum : rfmoCost ω l.subtreeVerts l.bag (processedGraph l) π_l +
          rfmoCost ω r.subtreeVerts r.bag (processedGraph r) π_r =
          rfmoCost ω (l.subtreeVerts ∪ r.subtreeVerts) l.bag
            ((processedGraph l) ⊔ (processedGraph r)) π_t :=
        rfmoCost_join_eq ω hl_val hr_val hbag_eq hdisj hback_l_eq hback_r_eq
      refine (Finset.inf_le (Finset.mem_powerset.mpr hA_sub)).trans ?_
      have h1 : rfmoOpt l.subtreeVerts (processedGraph l) ω l.bag g (MI ∪ A) ≤
          (rfmoCost ω l.subtreeVerts l.bag (processedGraph l) π_l : WithTop ℝ) :=
        rfmoOpt_le_of_consistent hcons_l
      have h2 : rfmoOpt r.subtreeVerts (processedGraph r) ω r.bag g (MI ∪ ((U \ MI) \ A)) ≤
          (rfmoCost ω r.subtreeVerts r.bag (processedGraph r) π_r : WithTop ℝ) :=
        rfmoOpt_le_of_consistent hcons_r
      refine (add_le_add h1 h2).trans ?_
      rw [← WithTop.coe_add, hcost_sum]
    · -- Soundness
      refine Finset.le_inf fun A hA => ?_
      have hA_sub : A ⊆ U \ MI := Finset.mem_powerset.mp hA
      by_cases htopL : rfmoOpt l.subtreeVerts (processedGraph l) ω l.bag g (MI ∪ A) = ⊤
      · simp [htopL]
      by_cases htopR :
          rfmoOpt r.subtreeVerts (processedGraph r) ω r.bag g (MI ∪ ((U \ MI) \ A)) = ⊤
      · simp [htopR]
      obtain ⟨π_l, hcons_l, hmin_l⟩ := exists_consistent_eq_rfmoOpt htopL
      obtain ⟨π_r, hcons_r, hmin_r⟩ := exists_consistent_eq_rfmoOpt htopR
      rw [hmin_l, hmin_r]
      obtain ⟨⟨hvo_l, hmatch_l⟩, hfil_l, hmask_l⟩ := hcons_l
      obtain ⟨⟨hvo_r, hmatch_r⟩, hfil_r, hmask_r⟩ := hcons_r
      have hfil_r' : π_r.filter (· ∈ l.bag) = g := hbag_eq ▸ hfil_r
      rw [EdgeNiceTree.bag] at hg
      obtain ⟨hvo_t, hsub_l, hsub_r, hfil_t⟩ :=
        mergeAlongBoundary_props hdisj hg hvo_l hvo_r hfil_l hfil_r'
      let π_t := mergeAlongBoundary l.bag g π_l π_r
      have hback_l : listBackwardArcs (processedGraph l) π_t =
          listBackwardArcs (processedGraph l) π_l :=
        (listBackwardArcs_sublist_eq hl_val hsub_l hvo_t.1 hvo_l).symm
      have hback_r : listBackwardArcs (processedGraph r) π_t =
          listBackwardArcs (processedGraph r) π_r :=
        (listBackwardArcs_sublist_eq hr_val hsub_r hvo_t.1 hvo_r).symm
      have hback_t : listBackwardArcs ((processedGraph l) ⊔ (processedGraph r)) π_t =
          listBackwardArcs (processedGraph l) π_l ⊔ listBackwardArcs (processedGraph r) π_r := by
        ext a b
        simp only [listBackwardArcs_adj, Digraph.sup_adj, or_and_right]
        change (listBackwardArcs (processedGraph l) π_t).Adj a b ∨
          (listBackwardArcs (processedGraph r) π_t).Adj a b ↔ _
        rw [hback_l, hback_r]
        rfl
      have hboth_bag : ∀ a ∈ l.bag, ∀ b ∈ l.bag,
          (listBackwardArcs (processedGraph l) π_l).Adj a b ↔
            (listBackwardArcs (processedGraph r) π_r).Adj a b := by
        intro a ha b hb
        rw [← hback_l, ← hback_r]
        simp only [listBackwardArcs_adj]
        exact and_congr_left' (hbag_edges a ha b hb)
      have hdisj_R : Disjoint (r.subtreeVerts \ r.bag) l.subtreeVerts := by
        rw [Finset.disjoint_left] at hdisj ⊢
        intro x hxR hxL
        exact hdisj (Finset.mem_sdiff.mpr ⟨hxL, hbag_eq ▸ (Finset.mem_sdiff.mp hxR).2⟩)
          (Finset.mem_sdiff.mp hxR).1
      have hmatch_t : MorseDigraph.IsArcMatching ((processedGraph l) ⊔ (processedGraph r))
          (listBackwardArcs ((processedGraph l) ⊔ (processedGraph r)) π_t) := by
        rw [hback_t]
        have hcross_eq : ∀ {a₁ b₁ a₂ b₂ : V},
            (listBackwardArcs (processedGraph l) π_l).Adj a₁ b₁ →
            (listBackwardArcs (processedGraph r) π_r).Adj a₂ b₂ →
            (a₁ = a₂ ∨ a₁ = b₂ ∨ b₁ = a₂ ∨ b₁ = b₂) →
            a₁ = a₂ ∧ b₁ = b₂ := by
          intro a₁ b₁ a₂ b₂ h₁ h₂ hshare
          obtain ⟨ha₁W, hb₁W, _⟩ := hl_val.adj_mem_subtreeVerts h₁.1
          obtain ⟨ha₂W, hb₂W, _⟩ := hr_val.adj_mem_subtreeVerts h₂.1
          have hmem_bag_of_both : ∀ x, x ∈ l.subtreeVerts → x ∈ r.subtreeVerts → x ∈ l.bag := by
            intro x hxL hxR
            by_contra hxnot
            exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hxL, hxnot⟩) hxR
          obtain ⟨x, hx_eq₁, hx_eq₂, hx_bag⟩ :
              ∃ x, (x = a₁ ∨ x = b₁) ∧ (x = a₂ ∨ x = b₂) ∧ x ∈ l.bag := by
            rcases hshare with rfl | rfl | rfl | rfl
            · exact ⟨a₁, Or.inl rfl, Or.inl rfl, hmem_bag_of_both a₁ ha₁W ha₂W⟩
            · exact ⟨a₁, Or.inl rfl, Or.inr rfl, hmem_bag_of_both a₁ ha₁W hb₂W⟩
            · exact ⟨b₁, Or.inr rfl, Or.inl rfl, hmem_bag_of_both b₁ hb₁W ha₂W⟩
            · exact ⟨b₁, Or.inr rfl, Or.inr rfl, hmem_bag_of_both b₁ hb₁W hb₂W⟩
          have hxmat_l :
              MorseDigraph.IsMatched (listBackwardArcs (processedGraph l) π_l) x := by
            rcases hx_eq₁ with rfl | rfl
            · exact Or.inl ⟨b₁, h₁⟩
            · exact Or.inr ⟨a₁, h₁⟩
          have hxmat_r :
              MorseDigraph.IsMatched (listBackwardArcs (processedGraph r) π_r) x := by
            rcases hx_eq₂ with rfl | rfl
            · exact Or.inl ⟨b₂, h₂⟩
            · exact Or.inr ⟨a₂, h₂⟩
          have hx_in_MI : x ∈ MI := by
            by_contra hxnotMI
            have hx_MA : x ∈ MI ∪ A := (hmask_l x hx_bag).mpr hxmat_l
            have hx_A : x ∈ A := (Finset.mem_union.mp hx_MA).resolve_left hxnotMI
            have hx_MB : x ∈ MI ∪ ((U \ MI) \ A) :=
              (hmask_r x (hbag_eq ▸ hx_bag)).mpr hxmat_r
            have hx_sdiff : x ∈ (U \ MI) \ A :=
              (Finset.mem_union.mp hx_MB).resolve_left hxnotMI
            exact (Finset.mem_sdiff.mp hx_sdiff).2 hx_A
          obtain ⟨y, hy_bag, hxy_t | hyx_t⟩ := (hMI_mem hvo_t.1 hfil_t hx_bag).mp hx_in_MI
          · have hxy_l : (listBackwardArcs (processedGraph l) π_l).Adj x y := by
              rw [← hback_l]; exact hxy_t
            have hxy_r : (listBackwardArcs (processedGraph r) π_r).Adj x y :=
              (hboth_bag x hx_bag y hy_bag).mp hxy_l
            have heq₁ : a₁ = x ∧ b₁ = y := by
              rcases hx_eq₁ with rfl | rfl
              · exact ⟨rfl, hmatch_l.out_unique h₁ hxy_l⟩
              · exact (hmatch_l.no_consecutive h₁ hxy_l).elim
            have heq₂ : a₂ = x ∧ b₂ = y := by
              rcases hx_eq₂ with rfl | rfl
              · exact ⟨rfl, hmatch_r.out_unique h₂ hxy_r⟩
              · exact (hmatch_r.no_consecutive h₂ hxy_r).elim
            exact ⟨heq₁.1.trans heq₂.1.symm, heq₁.2.trans heq₂.2.symm⟩
          · have hyx_l : (listBackwardArcs (processedGraph l) π_l).Adj y x := by
              rw [← hback_l]; exact hyx_t
            have hyx_r : (listBackwardArcs (processedGraph r) π_r).Adj y x :=
              (hboth_bag y hy_bag x hx_bag).mp hyx_l
            have heq₁ : a₁ = y ∧ b₁ = x := by
              rcases hx_eq₁ with rfl | rfl
              · exact (hmatch_l.no_consecutive hyx_l h₁).elim
              · exact ⟨hmatch_l.in_unique h₁ hyx_l, rfl⟩
            have heq₂ : a₂ = y ∧ b₂ = x := by
              rcases hx_eq₂ with rfl | rfl
              · exact (hmatch_r.no_consecutive hyx_r h₂).elim
              · exact ⟨hmatch_r.in_unique h₂ hyx_r, rfl⟩
            exact ⟨heq₁.1.trans heq₂.1.symm, heq₁.2.trans heq₂.2.symm⟩
        refine
          { le := sup_le (hmatch_l.le.trans le_sup_left) (hmatch_r.le.trans le_sup_right)
            out_unique := fun a b₁ b₂ h₁ h₂ => ?_
            in_unique := fun a₁ a₂ b h₁ h₂ => ?_
            no_consecutive := fun a b d h₁ h₂ => ?_ }
        · rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
          · exact hmatch_l.out_unique h₁ h₂
          · exact (hcross_eq h₁ h₂ (Or.inl rfl)).2
          · exact (hcross_eq h₂ h₁ (Or.inl rfl)).2.symm
          · exact hmatch_r.out_unique h₁ h₂
        · rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
          · exact hmatch_l.in_unique h₁ h₂
          · exact (hcross_eq h₁ h₂ (Or.inr (Or.inr (Or.inr rfl)))).1
          · exact (hcross_eq h₂ h₁ (Or.inr (Or.inr (Or.inr rfl)))).1.symm
          · exact hmatch_r.in_unique h₁ h₂
        · rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
          · exact hmatch_l.no_consecutive h₁ h₂
          · have heq := hcross_eq h₁ h₂ (Or.inr (Or.inr (Or.inl rfl)))
            exact hmatch_l.isLoopless a (heq.1 ▸ h₁)
          · have heq := hcross_eq h₂ h₁ (Or.inr (Or.inl rfl))
            exact hmatch_r.isLoopless b (heq.1 ▸ h₁)
          · exact hmatch_r.no_consecutive h₁ h₂
      have hcons_t : IsConsistentRFMO (l.subtreeVerts ∪ r.subtreeVerts)
          ((processedGraph l) ⊔ (processedGraph r)) l.bag g U π_t := by
        refine ⟨⟨hvo_t, hmatch_t⟩, hfil_t, fun x hx => ?_⟩
        rw [hback_t]
        have hmat_sup : MorseDigraph.IsMatched
            (listBackwardArcs (processedGraph l) π_l ⊔ listBackwardArcs (processedGraph r) π_r) x ↔
            MorseDigraph.IsMatched (listBackwardArcs (processedGraph l) π_l) x ∨
            MorseDigraph.IsMatched (listBackwardArcs (processedGraph r) π_r) x := by
          simp only [MorseDigraph.isMatched_iff, Digraph.sup_adj, exists_or]
          tauto
        rw [hmat_sup, ← hmask_l x hx, ← hmask_r x (hbag_eq ▸ hx)]
        by_cases hxMI : x ∈ MI
        · simp [hxMI, hMI_sub hxMI]
        · constructor
          · intro hxU
            have hx_sdiff : x ∈ U \ MI := Finset.mem_sdiff.mpr ⟨hxU, hxMI⟩
            by_cases hxA : x ∈ A
            · exact Or.inl (Finset.mem_union_right _ hxA)
            · exact Or.inr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx_sdiff, hxA⟩))
          · rintro (hxL | hxR)
            · exact (Finset.mem_sdiff.mp (hA_sub ((Finset.mem_union.mp hxL).resolve_left hxMI))).1
            · exact (Finset.mem_sdiff.mp
                (Finset.mem_sdiff.mp ((Finset.mem_union.mp hxR).resolve_left hxMI)).1).1
      have hcost_sum : rfmoCost ω (l.subtreeVerts ∪ r.subtreeVerts) l.bag
          ((processedGraph l) ⊔ (processedGraph r)) π_t =
          rfmoCost ω l.subtreeVerts l.bag (processedGraph l) π_l +
          rfmoCost ω r.subtreeVerts r.bag (processedGraph r) π_r :=
        (rfmoCost_join_eq ω hl_val hr_val hbag_eq hdisj hback_l.symm hback_r.symm).symm
      refine (rfmoOpt_le_of_consistent hcons_t).trans ?_
      rw [← WithTop.coe_add, hcost_sum]
  · simp only [hMI_sub, ↓reduceIte]
    refine (rfmoOpt_eq_top_of_forall_not_consistent fun π_t hπ_t => ?_).symm
    obtain ⟨⟨hvo_t, _⟩, hfil_t, hmask_t⟩ := hπ_t
    apply hMI_sub
    intro x hxMI
    have hxbag : x ∈ l.bag := bagInternalMatched_subset _ _ _ hxMI
    obtain ⟨y, _, hxy | hyx⟩ := (hMI_mem hvo_t.1 hfil_t hxbag).mp hxMI
    · exact (hmask_t x hxbag).mpr (Or.inl ⟨y, Or.inl hxy.1, hxy.2⟩)
    · exact (hmask_t x hxbag).mpr (Or.inr ⟨y, Or.inl hyx.1, hyx.2⟩)

/-- **Main DP Invariant**: for every valid `SimpleGraph.EdgeNiceTree` `t`, every bag ordering `g`
of `t.bag`, and every subset `U ⊆ t.bag`, the dynamic programming table value `dpTable ω t g U`
equals the exact Restricted Feedback Morse Order optimum
`rfmoOpt t.subtreeVerts (processedGraph t) ω t.bag g U`. -/
theorem dpTable_eq_rfmoOpt (ω : V → ℝ) {t : EdgeNiceTree V} (ht : DigraphValid t)
    {g : List V} (hg : IsVertexOrder t.bag g) {U : Finset V} (hU : U ⊆ t.bag) :
    dpTable ω t g U = rfmoOpt t.subtreeVerts (processedGraph t) ω t.bag g U := by
  induction t generalizing g U with
  | leaf => exact dpTable_eq_rfmoOpt_leaf ω hg hU
  | introduceVertex v c ih =>
    exact dpTable_eq_rfmoOpt_introduceVertex ω v c ht (fun {_} hg' {_} hU' => ih ht.2 hg' hU') hg hU
  | introduceEdge u v c ih =>
    exact dpTable_eq_rfmoOpt_introduceEdge ω u v c ht
      (fun {_} hg' {_} hU' => ih ht.2.2.2.2 hg' hU') hg hU
  | forget v c ih =>
    exact dpTable_eq_rfmoOpt_forget ω v c ht (fun {_} hg' {_} hU' => ih ht.2 hg' hU') hg hU
  | join l r ihL ihR =>
    exact dpTable_eq_rfmoOpt_join ω l r ht
      (fun {_} hg' {_} hU' => ihL ht.2.2.2.1 hg' hU')
      (fun {_} hg' {_} hU' => ihR ht.2.2.2.2 hg' hU') hg hU

end DynamicProgram

/-! ### Global Correctness and $2^{O(k \log k)} n$ Transition-Budget Bound -/

section GlobalAndRuntime

/-- Complete algorithm solving **FMM** / **FMO** on `(D, ω)` given a `NiceTreeDecomposition` of
`underlyingGraph D`. -/
noncomputable def solveFMM {V : Type*} [DecidableEq V] (D : _root_.Digraph V) (ω : V → ℝ)
    (N : (underlyingGraph D).NiceTreeDecomposition) : WithTop ℝ :=
  dpTable ω (refineNiceTree D N.tree) [] ∅

/-- **Global Correctness**: on any finite loopless
digraph `D` and nice tree decomposition `N` of `underlyingGraph D`, `solveFMM D ω N` equals both
`fmoOpt D ω` and `fmmOpt D ω`.
-/
theorem solveFMM_eq_fmoOpt_and_fmmOpt {V : Type*} [Fintype V] [DecidableEq V]
    {D : _root_.Digraph V} (hD : MorseDigraph.IsLoopless D) (ω : V → ℝ)
    (N : (underlyingGraph D).NiceTreeDecomposition) :
    solveFMM D ω N = fmoOpt D ω ∧ solveFMM D ω N = fmmOpt D ω := by
  obtain ⟨hbag, hsub, hproc, hval, _, _⟩ := refineNiceTree_decomposition hD N
  have hg_emp : IsVertexOrder (refineNiceTree D N.tree).bag ([] : List V) := by
    rw [hbag]
    exact ⟨List.nodup_nil, by simp⟩
  have hU_emp : (∅ : Finset V) ⊆ (refineNiceTree D N.tree).bag := Finset.empty_subset _
  have hroot := dpTable_eq_rfmoOpt ω hval hg_emp hU_emp
  change solveFMM D ω N = _ at hroot
  rw [hbag, hsub, hproc, rfmoOpt_empty_eq_fmoOpt] at hroot
  exact ⟨hroot, hroot.trans (fmmOpt_eq_fmoOpt hD ω).symm⟩

/-- Number of DP states `(g, U)` at a bag `X`. -/
noncomputable def bagStateCount {V : Type*} [DecidableEq V] (X : Finset V) : ℕ :=
  (vertexOrders X ×ˢ X.powerset).card

/-- **Per-bag state-space bound**: for any bag `X` of cardinality at
most `k + 1`, `bagStateCount X ≤ (k + 1)! * 2 ^ (k + 1)`. -/
theorem bagStateCount_le {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}
    (hcard : X.card ≤ k + 1) :
    bagStateCount X ≤ (k + 1).factorial * 2 ^ (k + 1) := by
  rw [bagStateCount, Finset.card_product, Finset.card_powerset]
  exact Nat.mul_le_mul ((card_vertexOrders_le X).trans (Nat.factorial_le hcard))
    (Nat.pow_le_pow_right (by omega) hcard)

/-- Candidate-transition budget at the root node of an `EdgeNiceTree` (counting one pair of child
lookups per join split as one join transition, and using a uniform upper bound on splits per
state). -/
noncomputable def nodeTransitions {V : Type*} [DecidableEq V] : EdgeNiceTree V → ℕ
  | .leaf => 1
  | .introduceVertex v c => bagStateCount (insert v c.bag)
  | .introduceEdge _ _ c => bagStateCount c.bag
  | .forget v c => 2 * ((c.bag.erase v).card + 1) * bagStateCount (c.bag.erase v)
  | .join l _ => 2 ^ l.bag.card * bagStateCount l.bag

/-- Total candidate-transition budget summed over all nodes of an `EdgeNiceTree`. -/
noncomputable def totalTransitions {V : Type*} [DecidableEq V] : EdgeNiceTree V → ℕ
  | .leaf => 1
  | .introduceVertex v c => nodeTransitions (.introduceVertex v c) + totalTransitions c
  | .introduceEdge u v c => nodeTransitions (.introduceEdge u v c) + totalTransitions c
  | .forget v c => nodeTransitions (.forget v c) + totalTransitions c
  | .join l r => nodeTransitions (.join l r) + totalTransitions l + totalTransitions r

private theorem nodeTransitions_le {V : Type*} [DecidableEq V] (t : EdgeNiceTree V) {k : ℕ}
    (hk : t.maxBagCard ≤ k + 1) :
    nodeTransitions t ≤ 2 * (k + 2).factorial * 4 ^ (k + 1) := by
  have hbag_k : t.bag.card ≤ k + 1 := t.card_bag_le_maxBagCard.trans hk
  have hfac_pos : 1 ≤ (k + 2).factorial := Nat.factorial_pos _
  have hpow_pos : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  cases t with
  | leaf =>
    dsimp only [nodeTransitions]
    nlinarith
  | introduceVertex v c =>
    dsimp only [nodeTransitions]
    have hst := bagStateCount_le (X := insert v c.bag) hbag_k
    have hfac : (k + 1).factorial ≤ (k + 2).factorial := Nat.factorial_le (by omega)
    have hpow : 2 ^ (k + 1) ≤ 4 ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    nlinarith [Nat.mul_le_mul hfac hpow]
  | introduceEdge u v c =>
    dsimp only [nodeTransitions]
    have hst := bagStateCount_le (X := c.bag) hbag_k
    have hfac : (k + 1).factorial ≤ (k + 2).factorial := Nat.factorial_le (by omega)
    have hpow : 2 ^ (k + 1) ≤ 4 ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    nlinarith [Nat.mul_le_mul hfac hpow]
  | forget v c =>
    dsimp only [nodeTransitions]
    change (c.bag.erase v).card ≤ k + 1 at hbag_k
    have hst := bagStateCount_le (X := c.bag.erase v) hbag_k
    have hcard_le : (c.bag.erase v).card + 1 ≤ k + 2 := by omega
    have h1 : ((c.bag.erase v).card + 1) * (k + 1).factorial ≤ (k + 2).factorial := by
      calc ((c.bag.erase v).card + 1) * (k + 1).factorial
          ≤ (k + 2) * (k + 1).factorial := Nat.mul_le_mul_right _ hcard_le
        _ = (k + 2).factorial := (Nat.factorial_succ (k + 1)).symm
    have hpow : 2 ^ (k + 1) ≤ 4 ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    calc 2 * ((c.bag.erase v).card + 1) * bagStateCount (c.bag.erase v)
        ≤ 2 * ((c.bag.erase v).card + 1) * ((k + 1).factorial * 2 ^ (k + 1)) :=
          Nat.mul_le_mul_left _ hst
      _ = 2 * (((c.bag.erase v).card + 1) * (k + 1).factorial) * 2 ^ (k + 1) := by ring
      _ ≤ 2 * (k + 2).factorial * 4 ^ (k + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) hpow
  | join l r =>
    dsimp only [nodeTransitions]
    change l.bag.card ≤ k + 1 at hbag_k
    have hst := bagStateCount_le (X := l.bag) hbag_k
    have hfac : (k + 1).factorial ≤ (k + 2).factorial := Nat.factorial_le (by omega)
    have hpow : 2 ^ l.bag.card * 2 ^ (k + 1) ≤ 4 ^ (k + 1) := by
      calc 2 ^ l.bag.card * 2 ^ (k + 1)
          ≤ 2 ^ (k + 1) * 2 ^ (k + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hbag_k)
        _ = (2 * 2) ^ (k + 1) := (Nat.mul_pow 2 2 (k + 1)).symm
        _ = 4 ^ (k + 1) := rfl
    calc 2 ^ l.bag.card * bagStateCount l.bag
        ≤ 2 ^ l.bag.card * ((k + 1).factorial * 2 ^ (k + 1)) := Nat.mul_le_mul_left _ hst
      _ = (k + 1).factorial * (2 ^ l.bag.card * 2 ^ (k + 1)) := by ring
      _ ≤ (k + 2).factorial * 4 ^ (k + 1) := Nat.mul_le_mul hfac hpow
      _ ≤ 2 * (k + 2).factorial * 4 ^ (k + 1) := by nlinarith

theorem totalTransitions_le {V : Type*} [DecidableEq V] (t : EdgeNiceTree V) {k : ℕ}
    (hk : t.maxBagCard ≤ k + 1) :
    totalTransitions t ≤ (2 * (k + 2).factorial * 4 ^ (k + 1)) * t.size := by
  induction t with
  | leaf =>
    dsimp only [totalTransitions, EdgeNiceTree.size]
    have := Nat.factorial_pos (k + 2)
    have : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  | introduceVertex v c ih =>
    have hkc : c.maxBagCard ≤ k + 1 := (le_max_right _ _).trans hk
    have hnode := nodeTransitions_le (.introduceVertex v c) hk
    have hih := ih hkc
    dsimp only [totalTransitions, EdgeNiceTree.size]
    nlinarith
  | introduceEdge u v c ih =>
    have hkc : c.maxBagCard ≤ k + 1 := hk
    have hnode := nodeTransitions_le (.introduceEdge u v c) hk
    have hih := ih hkc
    dsimp only [totalTransitions, EdgeNiceTree.size]
    nlinarith
  | forget v c ih =>
    have hkc : c.maxBagCard ≤ k + 1 := (le_max_right _ _).trans hk
    have hnode := nodeTransitions_le (.forget v c) hk
    have hih := ih hkc
    dsimp only [totalTransitions, EdgeNiceTree.size]
    nlinarith
  | join l r ihL ihR =>
    have hkl : l.maxBagCard ≤ k + 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
    have hkr : r.maxBagCard ≤ k + 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
    have hnode := nodeTransitions_le (.join l r) hk
    have hihL := ihL hkl
    have hihR := ihR hkr
    dsimp only [totalTransitions, EdgeNiceTree.size]
    nlinarith

/-- Concrete $2^{O(k \log k)}$ upper bound on `(2 * k + 3) * (3 * k + 5) * 2 * (k + 2)! * 4^(k+1)`
via `m! ≤ m^m ≤ (2 ^ (log_2 m + 1))^m`. -/
private theorem factorial_exp_bound (k : ℕ) :
    (2 * k + 3) * (3 * k + 5) * (2 * (k + 2).factorial * 4 ^ (k + 1)) ≤
      2 ^ (12 * (k + 2) * (Nat.log 2 (k + 2) + 1)) := by
  set m := k + 2
  have hm_ge2 : 2 ≤ m := by omega
  have hlog_pos : 1 ≤ Nat.log 2 m := Nat.log_pos Nat.one_lt_two (by omega)
  have hm_lt : m ≤ 2 ^ (Nat.log 2 m + 1) := (Nat.lt_pow_succ_log_self Nat.one_lt_two m).le
  have hfac_pow : m.factorial ≤ m ^ m := Nat.factorial_le_pow m
  have hfac_2 : m.factorial ≤ 2 ^ ((Nat.log 2 m + 1) * m) := by
    calc m.factorial ≤ m ^ m := hfac_pow
      _ ≤ (2 ^ (Nat.log 2 m + 1)) ^ m := Nat.pow_le_pow_left hm_lt m
      _ = 2 ^ ((Nat.log 2 m + 1) * m) := (Nat.pow_mul 2 (Nat.log 2 m + 1) m).symm
  have h2k3 : 2 * k + 3 ≤ 2 ^ (2 * m) := by
    have h1 : 2 * k + 3 ≤ 2 * m := by omega
    have h2 : 2 * m ≤ 2 ^ (2 * m) := (Nat.lt_two_pow_self (n := 2 * m)).le
    exact h1.trans h2
  have h3k5 : 3 * k + 5 ≤ 2 ^ (3 * m) := by
    have h1 : 3 * k + 5 ≤ 3 * m := by omega
    have h2 : 3 * m ≤ 2 ^ (3 * m) := (Nat.lt_two_pow_self (n := 3 * m)).le
    exact h1.trans h2
  have h4pow : 2 * 4 ^ (k + 1) ≤ 2 ^ (3 * m) := by
    have heq : 2 * 4 ^ (k + 1) = 2 ^ (2 * k + 3) := by
      have h4 : 4 ^ (k + 1) = (2 ^ 2) ^ (k + 1) := rfl
      rw [h4, ← Nat.pow_mul]
      calc 2 * 2 ^ (2 * (k + 1)) = 2 ^ 1 * 2 ^ (2 * k + 2) := by ring_nf
        _ = 2 ^ (2 * k + 3) := by rw [← Nat.pow_add]; ring_nf
    rw [heq]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc (2 * k + 3) * (3 * k + 5) * (2 * m.factorial * 4 ^ (k + 1))
      = (2 * k + 3) * (3 * k + 5) * (2 * 4 ^ (k + 1)) * m.factorial := by ring
    _ ≤ 2 ^ (2 * m) * 2 ^ (3 * m) * 2 ^ (3 * m) * 2 ^ ((Nat.log 2 m + 1) * m) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2k3 h3k5) h4pow) hfac_2
    _ = 2 ^ (2 * m + 3 * m + 3 * m + (Nat.log 2 m + 1) * m) := by
        simp only [Nat.pow_add]
    _ ≤ 2 ^ (12 * m * (Nat.log 2 m + 1)) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        nlinarith

/-- For any finite loopless digraph `D = (V, E)` whose underlying undirected graph has treewidth
`≤ k` and any real vertex weights `ω : V → ℝ`, there exists a nice tree decomposition `N` of
`underlyingGraph D` of width `≤ k` on which `solveFMM D ω N` computes the exact optimum of
**Feedback Morse Matching** (`fmmOpt D ω`) and **Feedback Morse Order** (`fmoOpt D ω`) with
candidate-transition budget `totalTransitions` at most
`2 ^ (12 * (k + 2) * (log_2 (k + 2) + 1)) * (|V| + 1)` (`2^{O(k log k)} * n`, counting one pair of
child lookups per join split as one join transition). -/
theorem fmo_tw_algorithm {V : Type*} [Fintype V] [DecidableEq V] {D : _root_.Digraph V}
    (hD : MorseDigraph.IsLoopless D) {k : ℕ} (htw : digraphTreewidth D ≤ k) (ω : V → ℝ) :
    ∃ N : (underlyingGraph D).NiceTreeDecomposition,
      N.width ≤ k ∧
      solveFMM D ω N = fmmOpt D ω ∧
      solveFMM D ω N = fmoOpt D ω ∧
      totalTransitions (refineNiceTree D N.tree) ≤
        2 ^ (12 * (k + 2) * (Nat.log 2 (k + 2) + 1)) * (Fintype.card V + 1) := by
  obtain ⟨m, TD, hTD_eq⟩ := SimpleGraph.exists_width_eq_treewidth (G := underlyingGraph D)
  have hTD_le : TD.width ≤ k := by
    rw [hTD_eq]
    exact htw
  obtain ⟨N, hNw, hNsz⟩ := TD.exists_niceTreeDecomposition
  have hNw_k : N.width ≤ k := hNw.trans hTD_le
  obtain ⟨_, _, _, _, hmax, hsz_ref⟩ := refineNiceTree_decomposition hD N
  obtain ⟨heq_fmo, heq_fmm⟩ := solveFMM_eq_fmoOpt_and_fmmOpt hD ω N
  refine ⟨N, hNw_k, heq_fmm, heq_fmo, ?_⟩
  have hmax_k : (refineNiceTree D N.tree).maxBagCard ≤ k + 1 := hmax.trans (by omega)
  have htot := totalTransitions_le (refineNiceTree D N.tree) hmax_k
  have hsz_bound : (refineNiceTree D N.tree).size ≤
      (2 * k + 3) * (3 * k + 5) * (Fintype.card V + 1) := by
    calc (refineNiceTree D N.tree).size
        ≤ (2 * N.width + 3) * N.size := hsz_ref
      _ ≤ (2 * k + 3) * ((3 * TD.width + 5) * (Fintype.card V + 1)) :=
          Nat.mul_le_mul (by omega) hNsz
      _ ≤ (2 * k + 3) * ((3 * k + 5) * (Fintype.card V + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = (2 * k + 3) * (3 * k + 5) * (Fintype.card V + 1) := by ring
  calc totalTransitions (refineNiceTree D N.tree)
      ≤ (2 * (k + 2).factorial * 4 ^ (k + 1)) * (refineNiceTree D N.tree).size := htot
    _ ≤ (2 * (k + 2).factorial * 4 ^ (k + 1)) *
          ((2 * k + 3) * (3 * k + 5) * (Fintype.card V + 1)) := Nat.mul_le_mul_left _ hsz_bound
    _ = ((2 * k + 3) * (3 * k + 5) * (2 * (k + 2).factorial * 4 ^ (k + 1))) *
          (Fintype.card V + 1) := by ring
    _ ≤ 2 ^ (12 * (k + 2) * (Nat.log 2 (k + 2) + 1)) * (Fintype.card V + 1) :=
        Nat.mul_le_mul_right _ (factorial_exp_bound k)

end GlobalAndRuntime

end Cslib.Algorithms.Lean.TreeDecomposition.FeedbackMorse
