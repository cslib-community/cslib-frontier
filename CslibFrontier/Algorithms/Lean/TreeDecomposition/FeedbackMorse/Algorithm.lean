/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Algorithms.Lean.TreeDecomposition.FeedbackMorse.EdgeNiceTree
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Dynamic Programming Specification for Weighted Feedback Morse Matching

Specifies and verifies the bottom-up dynamic-programming recurrences over directed edge-refined
nice tree decompositions (`SimpleGraph.EdgeNiceTree`) for weighted feedback Morse matching and
feedback Morse order optimization on finite loopless digraphs, after
[Philip and Vågset][PhilipVagset2026].

## Main definitions
* `dpLeaf`, `dpIntroVertex`, `dpIntroEdge`, `dpForgetVertex`, `dpJoin`, `dpTable`, `solveFMM`.

## Main results
* `dpTable_eq_rfmoOpt`, `solveFMM_eq_fmoOpt_and_fmmOpt`,
  `exists_niceTreeDecomposition_solveFMM`.

## Provenance, Scope, and Representation Boundary

Pure mathematical dynamic-programming specification and correctness step after
[Philip and Vågset][PhilipVagset2026] (arXiv:2603.05406, SoCG 2026). `dpTable` and `solveFMM`
are `noncomputable` real-valued recurrences over `WithTop ℝ`: `dpTable_eq_rfmoOpt` proves exact
agreement with `rfmoOpt`, and `exists_niceTreeDecomposition_solveFMM` establishes existence of a
width-`≤ k` nice tree decomposition with a linear refined-tree size bound on which `solveFMM`
equals `fmmOpt` and `fmoOpt`. No executable FPT program or machine (Word-RAM / Turing-machine)
running-time bound is proved here. Unlike undirected edge-nice decompositions, the ordered-arc
refinement distinguishes opposite directed arcs `(u, v)` and `(v, u)`.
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

private theorem listBackwardArcs_sup {V : Type*} [DecidableEq V]
    (G₁ G₂ : _root_.Digraph V) (π : List V) :
    listBackwardArcs (G₁ ⊔ G₂) π = listBackwardArcs G₁ π ⊔ listBackwardArcs G₂ π := by
  ext a b
  simp only [listBackwardArcs_adj, Digraph.sup_adj, or_and_right]

private theorem isMatched_sup_singleArc_of_ne {V : Type*}
    {M : _root_.Digraph V} {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    MorseDigraph.IsMatched (M ⊔ singleArc u v) x ↔ MorseDigraph.IsMatched M x := by
  refine MorseDigraph.isMatched_sup.trans (or_iff_left ?_)
  rintro (⟨w, hw⟩ | ⟨z, hz⟩)
  exacts [hxu hw.1, hxv hz.2]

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
    rw [listBackwardArcs_sup, hback_l, hback_r]
  have hside : ∀ {t₁ t₂ : EdgeNiceTree V} (ht₂ : DigraphValid t₂)
      (hd : Disjoint (t₁.subtreeVerts \ t₁.bag) t₂.subtreeVerts)
      {M₁ M₂ : _root_.Digraph V} (hM₂ : M₂ ≤ processedGraph t₂)
      (z : V), z ∈ t₁.subtreeVerts \ t₁.bag →
      (MorseDigraph.IsUnmatched (M₁ ⊔ M₂) z ↔ MorseDigraph.IsUnmatched M₁ z) := by
    intro t₁ t₂ ht₂ hd M₁ M₂ hM₂ z hz
    refine not_congr (MorseDigraph.isMatched_sup.trans (or_iff_left fun hm => ?_))
    obtain ⟨a, b, hab, rfl | rfl⟩ := MorseDigraph.isMatched_iff_exists_adj.mp hm
    exacts [Finset.disjoint_left.mp hd hz (ht₂.adj_mem_subtreeVerts (hM₂ hab)).1,
      Finset.disjoint_left.mp hd hz (ht₂.adj_mem_subtreeVerts (hM₂ hab)).2.1]
  simp only [rfmoCost_eq_sum, hsdiff_union, Finset.filter_union, hback_sup]
  rw [Finset.sum_union (hsdiff_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  · refine Finset.sum_congr (Finset.filter_congr fun z hz => ?_) fun _ _ => rfl
    exact (hside hr hdisj (M₂ := listBackwardArcs (processedGraph r) π_r)
      (fun _ _ h => h.1) z hz).symm
  · refine Finset.sum_congr (Finset.filter_congr fun z hz => ?_) fun _ _ => rfl
    rw [sup_comm]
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
        rw [MorseDigraph.isUnmatched_iff_not_isMatched, MorseDigraph.isUnmatched_iff_not_isMatched]
        refine not_congr ?_
        have hsup := listBackwardArcs_sup_singleArc (processedGraph c) u v π
        by_cases hvu : π.idxOf v < π.idxOf u
        · simp only [hsup, hvu, ↓reduceIte]
          exact (isMatched_sup_singleArc_of_ne hzu hzv).symm
        · simp only [hsup, hvu, ↓reduceIte]
      apply le_antisymm
      · refine le_rfmoOpt_iff.mpr fun π hπ => ?_
        obtain ⟨⟨hvo, hmatch_t⟩, hfil, hmask_t⟩ := hπ
        rw [hback_add hvo hfil] at hmatch_t hmask_t
        have hmatch_s : MorseDigraph.IsArcMatching (processedGraph c)
            (listBackwardArcs (processedGraph c) π) :=
          isArcMatching_of_le hmatch_t (fun _ _ h => h.1) (fun _ _ h => Or.inl h)
        -- An arc of the child at `u` or `v` would coincide with the new arc `(u, v)`.
        have hunm : ∀ x, (x = u ∨ x = v) →
            ¬ MorseDigraph.IsMatched (listBackwardArcs (processedGraph c) π) x := by
          intro x hx hm
          obtain ⟨a, b, hab, hxab⟩ := MorseDigraph.isMatched_iff_exists_adj.mp hm
          obtain ⟨rfl, rfl⟩ := hmatch_t.eq_of_adj (Or.inl hab) (Or.inr ⟨rfl, rfl⟩) hxab hx
          exact hnot_adj hab.1
        have hcons_s : IsConsistentRFMO c.subtreeVerts (processedGraph c) c.bag g
            ((U.erase u).erase v) π := by
          refine ⟨⟨hvo, hmatch_s⟩, hfil, fun x hx => ?_⟩
          by_cases hxu : x = u
          · subst hxu
            simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, and_false, false_iff]
            exact hunm _ (Or.inl rfl)
          by_cases hxv : x = v
          · subst hxv
            simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, false_iff]
            exact hunm _ (Or.inr rfl)
          have hxU_iff : x ∈ (U.erase u).erase v ↔ x ∈ U := by simp [hxu, hxv]
          rw [hxU_iff, hmask_t x hx]
          exact isMatched_sup_singleArc_of_ne hxu hxv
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
            have hsingle : MorseDigraph.IsArcMatching (singleArc u v) (singleArc u v) :=
              .of_eq_of_adj le_rfl (fun _ h => hne_uv (h.1.symm.trans h.2))
                fun _ _ _ _ _ h₁ h₂ _ _ => ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
            refine hmatch_s.sup hsingle fun a b c d x hab hcd hx₁ hx₂ => ?_
            obtain ⟨rfl, rfl⟩ := hcd
            have hm := MorseDigraph.isMatched_iff_exists_adj.mpr ⟨a, b, hab, hx₁⟩
            rcases hx₂ with rfl | rfl
            exacts [(hu_unm hm).elim, (hv_unm hm).elim]
          · rw [hback_add hvo hfil]
            by_cases hxu : x = u
            · subst hxu
              exact ⟨fun _ => Or.inl ⟨v, Or.inr ⟨rfl, rfl⟩⟩, fun _ => huvU.1⟩
            by_cases hxv : x = v
            · subst hxv
              exact ⟨fun _ => Or.inr ⟨u, Or.inr ⟨rfl, rfl⟩⟩, fun _ => huvU.2⟩
            have hxU_iff : x ∈ (U.erase u).erase v ↔ x ∈ U := by simp [hxu, hxv]
            rw [← hxU_iff, hmask_s x hx]
            exact (isMatched_sup_singleArc_of_ne hxu hxv).symm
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

/-- Membership in `bagInternalMatched G X g`, read off any order `π` restricting to `g` on `X`:
`x` is an endpoint of a backward arc of `G` inside `X`. -/
private theorem mem_bagInternalMatched_iff {G : _root_.Digraph V} {X : Finset V} {g π : List V}
    (hg : IsVertexOrder X g) (hnd : π.Nodup) (hfil : π.filter (· ∈ X) = g) {x : V}
    (hx : x ∈ X) :
    x ∈ bagInternalMatched G X g ↔
      ∃ a ∈ X, ∃ b ∈ X, (listBackwardArcs G π).Adj a b ∧ (x = a ∨ x = b) := by
  have hlt : ∀ a ∈ X, ∀ b ∈ X, g.idxOf b < g.idxOf a ↔ π.idxOf b < π.idxOf a :=
    fun a ha b hb => sublist_idxOf_lt_iff (hfil ▸ List.filter_sublist) hnd
      ((hg.2 b).mpr hb) ((hg.2 a).mpr ha)
  simp only [bagInternalMatched, Finset.mem_filter, hx, true_and, listBackwardArcs_adj]
  constructor
  · rintro ⟨y, hy, ⟨h, hyx⟩ | ⟨h, hxy⟩⟩
    exacts [⟨x, hx, y, hy, ⟨h, (hlt x hx y hy).mp hyx⟩, Or.inl rfl⟩,
      ⟨y, hy, x, hx, ⟨h, (hlt y hy x hx).mp hxy⟩, Or.inr rfl⟩]
  · rintro ⟨a, ha, b, hb, ⟨h, hab⟩, rfl | rfl⟩
    exacts [⟨b, hb, Or.inl ⟨h, (hlt _ ha b hb).mpr hab⟩⟩,
      ⟨a, ha, Or.inr ⟨h, (hlt a ha _ hb).mpr hab⟩⟩]

/-- Restricting an order `π` whose backward arcs form an arc matching of `G ≥ processedGraph s` to
the subtree of `s` gives a consistent R-FMO order on `s` with the same backward arcs of
`processedGraph s`. -/
private theorem isConsistentRFMO_filter {s : EdgeNiceTree V} (hs : DigraphValid s)
    {W : Finset V} {G : _root_.Digraph V} {g π : List V} {U : Finset V}
    (hvo : IsVertexOrder W π) (hW : s.subtreeVerts ⊆ W) (hle : processedGraph s ≤ G)
    (hmatch : MorseDigraph.IsArcMatching G (listBackwardArcs G π))
    (hfil : π.filter (· ∈ s.bag) = g)
    (hU : ∀ x ∈ s.bag,
      x ∈ U ↔ MorseDigraph.IsMatched (listBackwardArcs (processedGraph s) π) x) :
    IsConsistentRFMO s.subtreeVerts (processedGraph s) s.bag g U
        (π.filter (· ∈ s.subtreeVerts)) ∧
      listBackwardArcs (processedGraph s) (π.filter (· ∈ s.subtreeVerts)) =
        listBackwardArcs (processedGraph s) π := by
  have hvo_s : IsVertexOrder s.subtreeVerts (π.filter (· ∈ s.subtreeVerts)) := by
    refine ⟨hvo.1.filter _, fun x => ?_⟩
    rw [List.mem_filter, hvo.2, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨hW hx, hx⟩⟩
  have hback := listBackwardArcs_sublist_eq hs List.filter_sublist hvo.1 hvo_s
  refine ⟨⟨⟨hvo_s, hback ▸ isArcMatching_of_le hmatch (fun _ _ h => h.1)
    fun _ _ h => ⟨hle h.1, h.2⟩⟩, ?_, hback ▸ hU⟩, hback⟩
  rw [List.filter_filter, ← hfil]
  refine List.filter_congr fun x _ => ?_
  by_cases hx : x ∈ s.bag
  · simp [hx, s.bag_subset_subtreeVerts hx]
  · simp [hx]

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
  rw [EdgeNiceTree.bag] at hg hU
  simp only [dpTable, dpJoin, EdgeNiceTree.subtreeVerts,
    processedGraph_join, EdgeNiceTree.bag]
  set MI := bagInternalMatched (processedGraph l) l.bag g
  have hMI : ∀ {π : List V}, π.Nodup → π.filter (· ∈ l.bag) = g → ∀ {x : V}, x ∈ l.bag →
      (x ∈ MI ↔ ∃ a ∈ l.bag, ∃ b ∈ l.bag,
        (listBackwardArcs (processedGraph l) π).Adj a b ∧ (x = a ∨ x = b)) :=
    fun hnd hfil _ hx => mem_bagInternalMatched_iff hg hnd hfil hx
  -- A vertex of both subtrees lies in the common bag.
  have hin : ∀ y ∈ r.subtreeVerts, y ∈ l.subtreeVerts → y ∈ l.bag := fun y hyR hyL => by
    by_contra hy
    exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hyL, hy⟩) hyR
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
    · -- Completeness: split an optimal order on the join into its two children.
      refine le_rfmoOpt_iff.mpr fun π_t hπ_t => ?_
      obtain ⟨⟨hvo_t, hmatch_t⟩, hfil_t, hmask_t⟩ := hπ_t
      simp only [listBackwardArcs_sup, MorseDigraph.isMatched_sup] at hmask_t
      set M_l := listBackwardArcs (processedGraph l) π_t
      set M_r := listBackwardArcs (processedGraph r) π_t
      have hMI_l : ∀ x ∈ MI, MorseDigraph.IsMatched M_l x := fun x hx => by
        obtain ⟨a, _, b, _, h, hxab⟩ :=
          (hMI hvo_t.1 hfil_t (bagInternalMatched_subset _ _ _ hx)).mp hx
        exact MorseDigraph.isMatched_iff_exists_adj.mpr ⟨a, b, h, hxab⟩
      have hMI_r : ∀ x ∈ MI, MorseDigraph.IsMatched M_r x := fun x hx => by
        obtain ⟨a, ha, b, hb, h, hxab⟩ :=
          (hMI hvo_t.1 hfil_t (bagInternalMatched_subset _ _ _ hx)).mp hx
        exact MorseDigraph.isMatched_iff_exists_adj.mpr
          ⟨a, b, ⟨(hbag_edges a ha b hb).mp h.1, h.2⟩, hxab⟩
      -- A bag vertex matched on both sides is matched by one arc inside the bag.
      have hboth : ∀ x ∈ l.bag, MorseDigraph.IsMatched M_l x → MorseDigraph.IsMatched M_r x →
          x ∈ MI := by
        intro x hx hl hr
        obtain ⟨a, b, hab, hxab⟩ := MorseDigraph.isMatched_iff_exists_adj.mp hl
        obtain ⟨c, d, hcd, hxcd⟩ := MorseDigraph.isMatched_iff_exists_adj.mp hr
        obtain ⟨rfl, rfl⟩ :=
          hmatch_t.eq_of_adj ⟨Or.inl hab.1, hab.2⟩ ⟨Or.inr hcd.1, hcd.2⟩ hxab hxcd
        obtain ⟨haL, hbL, _⟩ := hl_val.adj_mem_subtreeVerts hab.1
        obtain ⟨haR, hbR, _⟩ := hr_val.adj_mem_subtreeVerts hcd.1
        exact (hMI hvo_t.1 hfil_t hx).mpr ⟨a, hin a haR haL, b, hin b hbR hbL, hab, hxab⟩
      let A := (U \ MI).filter (MorseDigraph.IsMatched M_l)
      have hU_l : ∀ x ∈ l.bag, x ∈ MI ∪ A ↔ MorseDigraph.IsMatched M_l x := by
        intro x hx
        have := hmask_t x hx
        have := hMI_l x
        simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        grind
      have hU_r : ∀ x ∈ r.bag, x ∈ MI ∪ ((U \ MI) \ A) ↔ MorseDigraph.IsMatched M_r x := by
        intro x hx
        rw [← hbag_eq] at hx
        have := hmask_t x hx
        have := hMI_r x
        have := hboth x hx
        simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        grind
      obtain ⟨hcons_l, hback_l⟩ := isConsistentRFMO_filter hl_val hvo_t
        Finset.subset_union_left le_sup_left hmatch_t hfil_t hU_l
      obtain ⟨hcons_r, hback_r⟩ := isConsistentRFMO_filter hr_val hvo_t
        Finset.subset_union_right le_sup_right hmatch_t (hbag_eq ▸ hfil_t) hU_r
      have hA_sub : A ⊆ U \ MI := Finset.filter_subset _ _
      refine (Finset.inf_le (Finset.mem_powerset.mpr hA_sub)).trans ?_
      refine (add_le_add (rfmoOpt_le_of_consistent hcons_l)
        (rfmoOpt_le_of_consistent hcons_r)).trans ?_
      rw [← WithTop.coe_add, rfmoCost_join_eq ω hl_val hr_val hbag_eq hdisj hback_l hback_r]
    · -- Soundness: merge optimal orders of the two children along the bag.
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
      obtain ⟨hvo_t, hsub_l, hsub_r, hfil_t⟩ :=
        mergeAlongBoundary_props hdisj hg hvo_l hvo_r hfil_l (hbag_eq ▸ hfil_r)
      set π_t := mergeAlongBoundary l.bag g π_l π_r
      have hback_l := listBackwardArcs_sublist_eq hl_val hsub_l hvo_t.1 hvo_l
      have hback_r := listBackwardArcs_sublist_eq hr_val hsub_r hvo_t.1 hvo_r
      rw [hback_l] at hmatch_l hmask_l
      rw [hback_r] at hmatch_r hmask_r
      -- Arcs of the two sides sharing an endpoint `x` are the bag arc matching `x ∈ MI`.
      have hcross : ∀ ⦃a b c d x : V⦄, (listBackwardArcs (processedGraph l) π_t).Adj a b →
          (listBackwardArcs (processedGraph r) π_t).Adj c d → (x = a ∨ x = b) →
          (x = c ∨ x = d) → a = c ∧ b = d := by
        intro a b c d x hab hcd hx₁ hx₂
        obtain ⟨haL, hbL, _⟩ := hl_val.adj_mem_subtreeVerts hab.1
        obtain ⟨hcR, hdR, _⟩ := hr_val.adj_mem_subtreeVerts hcd.1
        have hx : x ∈ l.bag := hin x (by rcases hx₂ with rfl | rfl <;> assumption)
          (by rcases hx₁ with rfl | rfl <;> assumption)
        have hxMI : x ∈ MI := by
          have h₁ := (hmask_l x hx).mpr
            (MorseDigraph.isMatched_iff_exists_adj.mpr ⟨a, b, hab, hx₁⟩)
          have h₂ := (hmask_r x (hbag_eq ▸ hx)).mpr
            (MorseDigraph.isMatched_iff_exists_adj.mpr ⟨c, d, hcd, hx₂⟩)
          simp only [Finset.mem_union, Finset.mem_sdiff] at h₁ h₂
          grind
        obtain ⟨p, hp, q, hq, hpq, hxpq⟩ := (hMI hvo_t.1 hfil_t hx).mp hxMI
        obtain ⟨rfl, rfl⟩ := hmatch_l.eq_of_adj hab hpq hx₁ hxpq
        exact (hmatch_r.eq_of_adj hcd ⟨(hbag_edges a hp b hq).mp hpq.1, hpq.2⟩ hx₂
          hxpq).imp Eq.symm Eq.symm
      have hcons_t : IsConsistentRFMO (l.subtreeVerts ∪ r.subtreeVerts)
          ((processedGraph l) ⊔ (processedGraph r)) l.bag g U π_t := by
        rw [IsConsistentRFMO, IsSubgraphFMO, listBackwardArcs_sup]
        refine ⟨⟨hvo_t, hmatch_l.sup hmatch_r hcross⟩, hfil_t, fun x hx => ?_⟩
        rw [MorseDigraph.isMatched_sup, ← hmask_l x hx,
          ← hmask_r x (hbag_eq ▸ hx)]
        have : x ∈ A → x ∈ U ∧ x ∉ MI := fun h => Finset.mem_sdiff.mp (hA_sub h)
        have : x ∈ MI → x ∈ U := fun h => hMI_sub h
        simp only [Finset.mem_union, Finset.mem_sdiff]
        grind
      refine (rfmoOpt_le_of_consistent hcons_t).trans ?_
      rw [← WithTop.coe_add, rfmoCost_join_eq ω hl_val hr_val hbag_eq hdisj hback_l hback_r]
  · simp only [hMI_sub, ↓reduceIte]
    refine (rfmoOpt_eq_top_of_forall_not_consistent fun π_t hπ_t =>
      hMI_sub fun x hxMI => ?_).symm
    obtain ⟨⟨hvo_t, _⟩, hfil_t, hmask_t⟩ := hπ_t
    have hx := bagInternalMatched_subset _ _ _ hxMI
    obtain ⟨a, _, b, _, h, hxab⟩ := (hMI hvo_t.1 hfil_t hx).mp hxMI
    exact (hmask_t x hx).mpr
      (MorseDigraph.isMatched_iff_exists_adj.mpr ⟨a, b, ⟨Or.inl h.1, h.2⟩, hxab⟩)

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

/-! ### Global Correctness -/

section GlobalCorrectness

/-- Dynamic-programming evaluator for **FMM** / **FMO** on `(D, ω)` given a
`NiceTreeDecomposition` of `D.toSimpleGraphInclusive`. -/
noncomputable def solveFMM {V : Type*} [DecidableEq V] (D : _root_.Digraph V) (ω : V → ℝ)
    (N : D.toSimpleGraphInclusive.NiceTreeDecomposition) : WithTop ℝ :=
  dpTable ω (refineNiceTree D N.tree) [] ∅

/-- **Global Correctness**: on any finite loopless digraph `D` and nice tree decomposition `N` of
`D.toSimpleGraphInclusive`, `solveFMM D ω N` equals both `fmoOpt D ω` and `fmmOpt D ω`. -/
theorem solveFMM_eq_fmoOpt_and_fmmOpt {V : Type*} [Fintype V] [DecidableEq V]
    {D : _root_.Digraph V} (hD : MorseDigraph.IsLoopless D) (ω : V → ℝ)
    (N : D.toSimpleGraphInclusive.NiceTreeDecomposition) :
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

/-- For any finite loopless digraph `D = (V, E)` whose underlying undirected graph
`D.toSimpleGraphInclusive` has treewidth `≤ k` and any real vertex weights `ω : V → ℝ`, there
exists a nice tree decomposition `N` of width `≤ k` on which `solveFMM D ω N` equals both
`fmmOpt D ω` and `fmoOpt D ω`, with refined-tree size `(refineNiceTree D N.tree).size ≤
(2 * k + 3) * (3 * k + 5) * (|V| + 1)`. -/
theorem exists_niceTreeDecomposition_solveFMM {V : Type*} [Fintype V] [DecidableEq V]
    {D : _root_.Digraph V} (hD : MorseDigraph.IsLoopless D) {k : ℕ}
    (htw : digraphTreewidth D ≤ k) (ω : V → ℝ) :
    ∃ N : D.toSimpleGraphInclusive.NiceTreeDecomposition,
      N.width ≤ k ∧
      solveFMM D ω N = fmmOpt D ω ∧
      solveFMM D ω N = fmoOpt D ω ∧
      (refineNiceTree D N.tree).size ≤ (2 * k + 3) * (3 * k + 5) * (Fintype.card V + 1) := by
  obtain ⟨m, TD, hTD_eq⟩ := SimpleGraph.exists_width_eq_treewidth (G := D.toSimpleGraphInclusive)
  have hTD_le : TD.width ≤ k := by
    rw [hTD_eq]
    exact htw
  obtain ⟨N, hNw, hNsz⟩ := TD.exists_niceTreeDecomposition
  have hNw_k : N.width ≤ k := hNw.trans hTD_le
  obtain ⟨_, _, _, _, _, hsz_ref⟩ := refineNiceTree_decomposition hD N
  obtain ⟨heq_fmo, heq_fmm⟩ := solveFMM_eq_fmoOpt_and_fmmOpt hD ω N
  refine ⟨N, hNw_k, heq_fmm, heq_fmo, ?_⟩
  calc (refineNiceTree D N.tree).size
      ≤ (2 * N.width + 3) * N.size := hsz_ref
    _ ≤ (2 * k + 3) * ((3 * TD.width + 5) * (Fintype.card V + 1)) :=
        Nat.mul_le_mul (by omega) hNsz
    _ ≤ (2 * k + 3) * ((3 * k + 5) * (Fintype.card V + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = (2 * k + 3) * (3 * k + 5) * (Fintype.card V + 1) := by ring

end GlobalCorrectness

end Cslib.Algorithms.Lean.TreeDecomposition.FeedbackMorse
