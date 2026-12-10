/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice

/-!
# Edge-Nice Tree Decompositions

This module extends nice tree decompositions (`SimpleGraph.NiceTreeDecomposition`) with explicit
`introduceEdge` bags, modeling tree decompositions whose nodes are `leaf`, `introduceVertex`,
`introduceEdge`, `forget`, and `join` bags where every edge of `G` is introduced exactly once.

## Scope and Provenance

The underlying 4-type nice tree decomposition conversion (`leaf`, `introduce`, `forget`, `join`) is
provided by `CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice` following
[CyganEtAl2015, Section 7.2, Lemma 7.4]. The extension with `introduceEdge` bags introducing each
undirected edge of `G` exactly once follows [CyganEtAl2015, Section 7.3.3] (Steiner Tree; see also
[CyganEtAl2015, Section 11.1] for Cut & Count). Unlike the convention that attaches `introduceEdge`
nodes immediately below `forget` bags, the construction here (`insertEdges`) attaches
`introduceEdge` nodes at `introduceVertex` nodes once both endpoints belong to the bag, still
introducing every edge of `G` exactly once without increasing width. The theorems establish
existence, width, and node-count bounds only, with no running-time claim. Intended for undirected
treewidth dynamic programming consumers that introduce each undirected edge of `G` exactly once
(distinct from ordered-arc `NiceTree` refinements that distinguish arc orientations), with
`exists_pinnedEdgeNiceTree` supporting two-terminal / 2-separator dynamic programming where a
prescribed pair `{a, b}` is pinned at the root bag.

## Main definitions and results

* `Cslib.SimpleGraph.EdgeNiceTree`: inductive syntax with `size`, `bag`, `maxBagCard`,
  `width`, `subtreeVerts`, `subtreeEdges`, and `LocalValid`.
* `Cslib.SimpleGraph.EdgeNiceTreeDecomposition`: bundled edge-nice tree decomposition
  covering every vertex and introducing every edge of `G` exactly once.
* `Cslib.SimpleGraph.exists_edgeNiceTreeDecomposition`: converts any finite tree
  decomposition into an `EdgeNiceTreeDecomposition` without increasing width.
* `Cslib.SimpleGraph.exists_pinnedEdgeNiceTree`: constructs a valid `EdgeNiceTree` whose
  root bag is a prescribed pair `{a, b}` without exceeding `width + 2`, for two-terminal /
  2-separator dynamic programming.

## References

* [M. Cygan et al., *Parameterized Algorithms*, Sections 7.2, 7.3.3, and 11.1][CyganEtAl2015]
-/

public section

namespace Cslib.SimpleGraph

section EdgeNiceTreeDecomp

variable {V : Type*}

/-- Inductive syntax of an edge-nice tree decomposition:
an inductive tree whose nodes are `leaf`, `introduceVertex`, `introduceEdge`, `forget`, and
`join` bags. -/
inductive EdgeNiceTree (V : Type*) where
  | leaf : EdgeNiceTree V
  | introduceVertex (v : V) (child : EdgeNiceTree V) : EdgeNiceTree V
  | introduceEdge (u v : V) (child : EdgeNiceTree V) : EdgeNiceTree V
  | forget (v : V) (child : EdgeNiceTree V) : EdgeNiceTree V
  | join (left right : EdgeNiceTree V) : EdgeNiceTree V

/-- Number of nodes in an `EdgeNiceTree`. -/
@[expose] def EdgeNiceTree.size : EdgeNiceTree V → ℕ
  | .leaf => 1
  | .introduceVertex _ c => c.size + 1
  | .introduceEdge _ _ c => c.size + 1
  | .forget _ c => c.size + 1
  | .join l r => l.size + r.size + 1

section DecidableEdgeNice

variable [DecidableEq V]

/-- Root bag `B_i ⊆ V` of an `EdgeNiceTree`. -/
@[expose] def EdgeNiceTree.bag : EdgeNiceTree V → Finset V
  | .leaf => ∅
  | .introduceVertex v c => insert v c.bag
  | .introduceEdge _ _ c => c.bag
  | .forget v c => c.bag.erase v
  | .join l _ => l.bag

/-- Maximum bag cardinality over all nodes in `T`. -/
@[expose] def EdgeNiceTree.maxBagCard : EdgeNiceTree V → ℕ
  | .leaf => 0
  | .introduceVertex v c => max (insert v c.bag).card c.maxBagCard
  | .introduceEdge _ _ c => c.maxBagCard
  | .forget v c => max (c.bag.erase v).card c.maxBagCard
  | .join l r => max l.bag.card (max l.maxBagCard r.maxBagCard)

/-- Width `max |B_i| - 1` of an `EdgeNiceTree`. -/
@[expose] def EdgeNiceTree.width (T : EdgeNiceTree V) : ℕ :=
  T.maxBagCard - 1

/-- Subtree vertex set `V_i ⊆ V`. -/
@[expose] def EdgeNiceTree.subtreeVerts : EdgeNiceTree V → Finset V
  | .leaf => ∅
  | .introduceVertex v c => insert v c.subtreeVerts
  | .introduceEdge _ _ c => c.subtreeVerts
  | .forget _ c => c.subtreeVerts
  | .join l r => l.subtreeVerts ∪ r.subtreeVerts

/-- List of edges introduced in descendants of `T`. -/
@[expose] def EdgeNiceTree.subtreeEdges : EdgeNiceTree V → List (Sym2 V)
  | .leaf => []
  | .introduceVertex _ c => c.subtreeEdges
  | .introduceEdge u v c => s(u, v) :: c.subtreeEdges
  | .forget _ c => c.subtreeEdges
  | .join l r => l.subtreeEdges ++ r.subtreeEdges

theorem EdgeNiceTree.bag_subset_subtreeVerts (T : EdgeNiceTree V) : T.bag ⊆ T.subtreeVerts := by
  induction T with
  | leaf => exact Finset.Subset.rfl
  | introduceVertex v c ih => exact Finset.insert_subset_insert v ih
  | introduceEdge _ _ c ih => exact ih
  | forget v c ih => exact (Finset.erase_subset v _).trans ih
  | join l _ ihL _ => exact ihL.trans Finset.subset_union_left

theorem EdgeNiceTree.card_bag_le_maxBagCard (T : EdgeNiceTree V) : T.bag.card ≤ T.maxBagCard := by
  induction T with
  | introduceEdge _ _ _ ih => exact ih
  | _ => simp [bag, maxBagCard]

/-- Local validity of an `EdgeNiceTree` for a simple graph `G`:
* every introduced vertex is fresh in the child's subtree,
* every introduced edge belongs to `G`, has both endpoints in the current bag, and is fresh in
  the child's subtree,
* every forgotten vertex belongs to the child bag,
* every join combines children with identical bags, disjoint forgotten vertex sets, and disjoint
  introduced edge lists. -/
@[expose] def EdgeNiceTree.LocalValid (G : SimpleGraph V) : EdgeNiceTree V → Prop
  | .leaf => True
  | .introduceVertex v c => v ∉ c.subtreeVerts ∧ c.LocalValid G
  | .introduceEdge u v c =>
      G.Adj u v ∧ u ∈ c.bag ∧ v ∈ c.bag ∧ s(u, v) ∉ c.subtreeEdges ∧ c.LocalValid G
  | .forget v c => v ∈ c.bag ∧ c.LocalValid G
  | .join l r =>
      l.bag = r.bag ∧
      Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts ∧
      List.Disjoint l.subtreeEdges r.subtreeEdges ∧
      l.LocalValid G ∧ r.LocalValid G

theorem EdgeNiceTree.subtreeEdges_nodup_of_localValid {G : SimpleGraph V} {T : EdgeNiceTree V}
    (h : T.LocalValid G) : T.subtreeEdges.Nodup := by
  induction T with
  | leaf => exact List.nodup_nil
  | introduceVertex _ c ih => exact ih h.2
  | introduceEdge u v c ih =>
    exact List.nodup_cons.mpr ⟨h.2.2.2.1, ih h.2.2.2.2⟩
  | forget _ c ih => exact ih h.2
  | join l r ihL ihR =>
    exact List.nodup_append.mpr
      ⟨ihL h.2.2.2.1, ihR h.2.2.2.2, fun a ha b hb hab => h.2.2.1 ha (hab ▸ hb)⟩

theorem EdgeNiceTree.mem_subtreeEdges_endpoints {G : SimpleGraph V} {T : EdgeNiceTree V}
    (h : T.LocalValid G) {u v : V} (he : s(u, v) ∈ T.subtreeEdges) :
    G.Adj u v ∧ u ∈ T.subtreeVerts ∧ v ∈ T.subtreeVerts := by
  induction T with
  | leaf => cases he
  | introduceVertex w c ih =>
    obtain ⟨hadj, hu, hv⟩ := ih h.2 he
    exact ⟨hadj, Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hv⟩
  | introduceEdge a b c ih =>
    rcases List.mem_cons.mp he with heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h.1, c.bag_subset_subtreeVerts h.2.1, c.bag_subset_subtreeVerts h.2.2.1⟩
      · exact ⟨h.1.symm, c.bag_subset_subtreeVerts h.2.2.1, c.bag_subset_subtreeVerts h.2.1⟩
    · exact ih h.2.2.2.2 hmem
  | forget _ c ih => exact ih h.2 he
  | join l r ihL ihR =>
    rcases List.mem_append.mp he with hL | hR
    · obtain ⟨hadj, hu, hv⟩ := ihL h.2.2.2.1 hL
      exact ⟨hadj, Finset.mem_union_left _ hu, Finset.mem_union_left _ hv⟩
    · obtain ⟨hadj, hu, hv⟩ := ihR h.2.2.2.2 hR
      exact ⟨hadj, Finset.mem_union_right _ hu, Finset.mem_union_right _ hv⟩

/-- A valid `EdgeNiceTree` with empty root bag covering all vertices of `G` and introducing every
edge of `G` exactly once. -/
structure EdgeNiceTreeDecomposition (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] where
  /-- Underlying rooted edge-nice tree. -/
  tree : EdgeNiceTree V
  /-- Local validity at every bag. -/
  localValid : tree.LocalValid G
  /-- Root bag is empty (`B_r = ∅`). -/
  bag_root : tree.bag = ∅
  /-- Every vertex of `G` appears in some bag. -/
  verts_eq : tree.subtreeVerts = Finset.univ
  /-- Every edge of `G` is introduced at least once (and hence exactly once by `localValid`). -/
  edges_cover : ∀ e : Sym2 V, e ∈ tree.subtreeEdges ↔ e ∈ G.edgeFinset

/-- Width of an `EdgeNiceTreeDecomposition`. -/
@[expose] def EdgeNiceTreeDecomposition.width {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (E : EdgeNiceTreeDecomposition G) : ℕ :=
  E.tree.width

/-- Node count of an `EdgeNiceTreeDecomposition`. -/
@[expose] def EdgeNiceTreeDecomposition.size {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (E : EdgeNiceTreeDecomposition G) : ℕ :=
  E.tree.size

/-- Wrap a tree with a list of `introduceEdge` bags for a given list of edges. -/
private noncomputable def wrapEdges : List (Sym2 V) → EdgeNiceTree V → EdgeNiceTree V
  | [], T => T
  | e :: rest, T => .introduceEdge e.out.1 e.out.2 (wrapEdges rest T)

private theorem wrapEdges_bag (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).bag = T.bag := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem wrapEdges_subtreeVerts (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).subtreeVerts = T.subtreeVerts := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem wrapEdges_maxBagCard (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).maxBagCard = T.maxBagCard := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

omit [DecidableEq V] in
private theorem wrapEdges_size (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).size = T.size + es.length := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp only [wrapEdges, EdgeNiceTree.size, List.length_cons, ih, Nat.add_assoc]

omit [DecidableEq V] in
private theorem wrapEdges_subtreeEdges (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).subtreeEdges = es ++ T.subtreeEdges := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [wrapEdges, EdgeNiceTree.subtreeEdges, Sym2.mk_fst_out_snd_out, ih, List.cons_append]

private theorem wrapEdges_localValid {G : SimpleGraph V} (es : List (Sym2 V))
    (T : EdgeNiceTree V) (hT : T.LocalValid G) (hnd : es.Nodup)
    (hdisj : List.Disjoint es T.subtreeEdges)
    (hG : ∀ e ∈ es, G.Adj e.out.1 e.out.2 ∧ e.out.1 ∈ T.bag ∧ e.out.2 ∈ T.bag) :
    (wrapEdges es T).LocalValid G := by
  induction es with
  | nil => exact hT
  | cons e rest ih =>
    obtain ⟨hnot_r, hnd_r⟩ := List.nodup_cons.mp hnd
    obtain ⟨hadj, hu, hv⟩ := hG e List.mem_cons_self
    refine ⟨hadj, wrapEdges_bag rest T ▸ hu, wrapEdges_bag rest T ▸ hv, ?_,
      ih hnd_r (fun _ hx => hdisj (List.mem_cons_of_mem _ hx))
        (fun _ hx => hG _ (List.mem_cons_of_mem _ hx))⟩
    rw [wrapEdges_subtreeEdges, Sym2.mk_fst_out_snd_out, List.mem_append, not_or]
    exact ⟨hnot_r, hdisj List.mem_cons_self⟩

/-- Bottom-up insertion of available edges into a `SimpleGraph.NiceTree V`, returning the
resulting `EdgeNiceTree V` and the remaining unintroduced edges. -/
private noncomputable def insertEdges :
    SimpleGraph.NiceTree V → Finset (Sym2 V) → EdgeNiceTree V × Finset (Sym2 V)
  | .leaf, avail => (.leaf, avail)
  | .introduce v c, avail =>
    let res := insertEdges c avail
    let ready := res.2.filter fun e => e.out.1 ∈ insert v c.bag ∧ e.out.2 ∈ insert v c.bag
    (wrapEdges ready.toList (.introduceVertex v res.1), res.2 \ ready)
  | .forget v c, avail =>
    let res := insertEdges c avail
    (.forget v res.1, res.2)
  | .join l r, avail =>
    let resL := insertEdges l avail
    let resR := insertEdges r resL.2
    (.join resL.1 resR.1, resR.2)

/-- Combined invariants of `insertEdges` proved by one structural induction on `T`. -/
private theorem insertEdges_invariants (G : SimpleGraph V)
    (T : SimpleGraph.NiceTree V) (hvalid : T.LocalValid)
    (avail : Finset (Sym2 V)) (havail : ∀ e ∈ avail, e ∈ G.edgeSet) :
    let res := insertEdges T avail
    res.1.bag = T.bag ∧
    res.1.subtreeVerts = T.subtreeVerts ∧
    res.1.maxBagCard = T.maxBagCard ∧
    res.2 ⊆ avail ∧
    (∀ e : Sym2 V, e ∈ res.1.subtreeEdges ↔ e ∈ avail \ res.2) ∧
    res.1.LocalValid G ∧
    res.1.size = T.size + (avail \ res.2).card ∧
    (∀ u v : V, s(u, v) ∈ avail → T.CoversFinset {u, v} → s(u, v) ∉ res.2) := by
  induction T generalizing avail with
  | leaf =>
    refine ⟨rfl, rfl, rfl, Finset.Subset.rfl,
      fun _ => by simp [insertEdges, EdgeNiceTree.subtreeEdges],
      trivial, by simp [insertEdges, EdgeNiceTree.size],
      fun u _ _ hcov _ => Finset.notMem_empty u (hcov (by simp))⟩
  | introduce v c ih =>
    dsimp only [insertEdges]
    obtain ⟨hbag, hverts, hmax, hsub, hedge, hlv, hsz, hcov⟩ := ih hvalid.2 avail havail
    set res := insertEdges c avail
    set ready := res.2.filter fun e => e.out.1 ∈ insert v c.bag ∧ e.out.2 ∈ insert v c.bag
    have hready_sub : ready ⊆ res.2 := Finset.filter_subset _ _
    have hsdiff_eq : (avail \ res.2) ∪ ready = avail \ (res.2 \ ready) := by
      simpa only [Finset.sdiff_sdiff_eq_self hready_sub] using
        Finset.sdiff_union_sdiff_cancel hsub (Finset.sdiff_subset (t := ready))
    have hdisj_sr : Disjoint (avail \ res.2) ready :=
      disjoint_sdiff_self_left.mono_right hready_sub
    refine ⟨(wrapEdges_bag _ _).trans (congrArg (insert v) hbag),
      (wrapEdges_subtreeVerts _ _).trans (congrArg (insert v) hverts),
      by simp only [wrapEdges_maxBagCard, EdgeNiceTree.maxBagCard,
        SimpleGraph.NiceTree.maxBagCard, hbag, hmax],
      Finset.sdiff_subset.trans hsub, ?_, ?_, ?_, ?_⟩
    · intro e
      simp only [wrapEdges_subtreeEdges, EdgeNiceTree.subtreeEdges,
        List.mem_append, Finset.mem_toList, ← hsdiff_eq, Finset.mem_union, hedge e, or_comm]
    · refine wrapEdges_localValid ready.toList (.introduceVertex v res.1)
        ⟨hverts.symm ▸ hvalid.1, hlv⟩ (Finset.nodup_toList ready)
        (fun e he hmem => Finset.disjoint_right.mp hdisj_sr
          (Finset.mem_toList.mp he) ((hedge e).mp hmem)) fun e he => ?_
      obtain ⟨hre2, hu, hv⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp he)
      rw [EdgeNiceTree.bag, hbag]
      exact ⟨G.mem_edgeSet.mp ((Sym2.mk_fst_out_snd_out e).symm ▸ havail e (hsub hre2)), hu, hv⟩
    · simp only [wrapEdges_size, Finset.length_toList, EdgeNiceTree.size,
        SimpleGraph.NiceTree.size_introduce, hsz, ← hsdiff_eq,
        Finset.card_union_of_disjoint hdisj_sr]
      omega
    · intro u w he hcov_uw hmem
      obtain ⟨hmem2, hnotr⟩ := Finset.mem_sdiff.mp hmem
      rcases hcov_uw with hbag_uw | hc_uw
      · have hmem_pair : ∀ x ∈ s(u, w), x ∈ insert v c.bag :=
          fun x hx => hbag_uw (by simpa using hx)
        exact hnotr (Finset.mem_filter.mpr
          ⟨hmem2, hmem_pair _ (Sym2.out_fst_mem _), hmem_pair _ (Sym2.out_snd_mem _)⟩)
      · exact hcov u w he hc_uw hmem2
  | forget v c ih =>
    dsimp only [insertEdges]
    obtain ⟨hbag, hverts, hmax, hsub, hedge, hlv, hsz, hcov⟩ := ih hvalid.2 avail havail
    refine ⟨congrArg (·.erase v) hbag, hverts,
      by simp only [EdgeNiceTree.maxBagCard, SimpleGraph.NiceTree.maxBagCard, hbag, hmax],
      hsub, hedge, ⟨hbag.symm ▸ hvalid.1, hlv⟩,
      by simp only [EdgeNiceTree.size, SimpleGraph.NiceTree.size_forget, hsz, Nat.add_right_comm],
      fun u w he hcov_uw => hcov u w he (hcov_uw.elim
        (fun h => SimpleGraph.NiceTree.coversFinset_of_subset_bag
          (h.trans (Finset.erase_subset v _)))
        id)⟩
  | join l r ihL ihR =>
    dsimp only [insertEdges]
    obtain ⟨hbagL, hvertsL, hmaxL, hsubL, hedgeL, hlvL, hszL, hcovL⟩ :=
      ihL hvalid.2.2.1 avail havail
    set resL := insertEdges l avail
    obtain ⟨hbagR, hvertsR, hmaxR, hsubR, hedgeR, hlvR, hszR, hcovR⟩ :=
      ihR hvalid.2.2.2 resL.2 fun e he => havail e (hsubL he)
    set resR := insertEdges r resL.2
    have hsdiff_eq : (avail \ resL.2) ∪ (resL.2 \ resR.2) = avail \ resR.2 :=
      Finset.sdiff_union_sdiff_cancel hsubL hsubR
    have hdisj_lr : Disjoint (avail \ resL.2) (resL.2 \ resR.2) :=
      disjoint_sdiff_self_left.mono_right Finset.sdiff_subset
    refine ⟨hbagL, congrArg₂ (· ∪ ·) hvertsL hvertsR,
      by simp only [EdgeNiceTree.maxBagCard, SimpleGraph.NiceTree.maxBagCard, hbagL, hmaxL, hmaxR],
      hsubR.trans hsubL, ?_, ?_, ?_, ?_⟩
    · intro e
      simp only [EdgeNiceTree.subtreeEdges, List.mem_append,
        hedgeL e, hedgeR e, ← hsdiff_eq, Finset.mem_union]
    · exact ⟨hbagL.trans (hvalid.1.trans hbagR.symm),
        by simpa only [hvertsL, hbagL, hvertsR] using hvalid.2.1,
        fun e hL hR => Finset.disjoint_left.mp hdisj_lr ((hedgeL e).mp hL) ((hedgeR e).mp hR),
        hlvL, hlvR⟩
    · simp only [EdgeNiceTree.size, SimpleGraph.NiceTree.size_join,
        hszL, hszR, ← hsdiff_eq, Finset.card_union_of_disjoint hdisj_lr]
      omega
    · intro u w he hcov_uw hmem
      rcases hcov_uw with hbag_uw | hL_uw | hR_uw
      · exact hcovL u w he (SimpleGraph.NiceTree.coversFinset_of_subset_bag hbag_uw) (hsubR hmem)
      · exact hcovL u w he hL_uw (hsubR hmem)
      · exact hcovR u w (hsubR hmem) hR_uw hmem

private theorem insertEdges_complete [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : SimpleGraph.NiceTree V) (hPlv : P.LocalValid)
    (hPcov : ∀ ⦃u v : V⦄, G.Adj u v → P.CoversFinset {u, v}) :
    let res := insertEdges P G.edgeFinset
    res.1.LocalValid G ∧
    res.1.bag = P.bag ∧
    res.1.subtreeVerts = P.subtreeVerts ∧
    (∀ e : Sym2 V, e ∈ res.1.subtreeEdges ↔ e ∈ G.edgeFinset) ∧
    res.1.maxBagCard = P.maxBagCard ∧
    res.1.size = P.size + G.edgeFinset.card := by
  obtain ⟨hbag, hverts, hmax, hsub, hedge, hlv, hsz, hcov⟩ :=
    insertEdges_invariants G P hPlv G.edgeFinset fun _ h => SimpleGraph.mem_edgeFinset.mp h
  set res := insertEdges P G.edgeFinset
  have hrem_empty : res.2 = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
    induction e using Sym2.ind with
    | _ u v => exact hcov u v (hsub he) (hPcov (SimpleGraph.mem_edgeFinset.mp (hsub he))) he
  refine ⟨hlv, hbag, hverts, fun e => ?_, hmax, ?_⟩
  · rw [hedge e, hrem_empty, Finset.sdiff_empty]
  · rw [hsz, hrem_empty, Finset.sdiff_empty]

/-- **Existence of an `EdgeNiceTreeDecomposition` of width `≤ D.width`**:
for every finite graph `G` and tree decomposition `D` of `G`, there exists an edge-nice tree
decomposition `E` of width `≤ D.width` and size `≤ (3 * D.width + 5) * (|V| + 1) + |E(G)|`. -/
theorem exists_edgeNiceTreeDecomposition {ι : Type*} [Fintype ι] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : G.TreeDecomposition ι) :
    ∃ E : EdgeNiceTreeDecomposition G,
      E.width ≤ D.width ∧
      E.size ≤ (3 * D.width + 5) * (Fintype.card V + 1) + G.edgeFinset.card := by
  obtain ⟨N, hNw, hNs⟩ := D.exists_niceTreeDecomposition
  obtain ⟨hlv, hbag, hverts, hedge, hmax, hsz⟩ :=
    insertEdges_complete N.tree N.localValid fun _ _ h => N.exists_adj_mem_bag h
  exact ⟨⟨(insertEdges N.tree G.edgeFinset).1, hlv, hbag.trans N.bag_root,
      Finset.eq_univ_iff_forall.mpr fun v => hverts.symm ▸ N.exists_mem_bag v, hedge⟩,
    by simpa only [EdgeNiceTreeDecomposition.width, EdgeNiceTree.width,
      SimpleGraph.NiceTreeDecomposition.width, SimpleGraph.NiceTree.width, hmax] using hNw,
    by simpa only [EdgeNiceTreeDecomposition.size, SimpleGraph.NiceTreeDecomposition.size,
      hsz] using Nat.add_le_add_right hNs _⟩

/-- Pin two distinct vertices `a, b` into every bag of a `SimpleGraph.NiceTree V`, producing a
valid `NiceTree V` whose root bag is `insert a (insert b T.bag)` and whose maximum bag size
increases by at most `2`. -/
private def pinPairNiceTree (a b : V) : SimpleGraph.NiceTree V → SimpleGraph.NiceTree V
  | .leaf => .introduce a (.introduce b .leaf)
  | .introduce v c =>
      if v = a ∨ v = b then pinPairNiceTree a b c else .introduce v (pinPairNiceTree a b c)
  | .forget v c =>
      if v = a ∨ v = b then pinPairNiceTree a b c else .forget v (pinPairNiceTree a b c)
  | .join l r => .join (pinPairNiceTree a b l) (pinPairNiceTree a b r)

private theorem card_insert_insert_le (a b : V) (s : Finset V) :
    (insert a (insert b s)).card ≤ s.card + 2 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)

private theorem subset_insert_insert (a b : V) (s : Finset V) :
    s ⊆ insert a (insert b s) :=
  (Finset.subset_insert b s).trans (Finset.subset_insert a _)

private theorem max_card_insert_insert_le (a b : V) (s : Finset V) {m n : ℕ}
    (hm : m ≤ n + 2) :
    max (insert a (insert b s)).card m ≤ max s.card n + 2 :=
  max_le ((card_insert_insert_le a b s).trans (Nat.add_le_add_right (le_max_left _ _) 2))
    (hm.trans (Nat.add_le_add_right (le_max_right _ _) 2))

private theorem pinPairNiceTree_invariants (a b : V) (hab : a ≠ b) (T : SimpleGraph.NiceTree V)
    (hvalid : T.LocalValid) :
    let P := pinPairNiceTree a b T
    P.bag = insert a (insert b T.bag) ∧
    P.subtreeVerts = insert a (insert b T.subtreeVerts) ∧
    P.maxBagCard ≤ T.maxBagCard + 2 ∧
    P.LocalValid ∧
    P.size ≤ 3 * T.size ∧
    (∀ K : Finset V, T.CoversFinset K → P.CoversFinset K) := by
  have hcov_bag {P : SimpleGraph.NiceTree V} {B K : Finset V}
      (hP : P.bag = insert a (insert b B)) (hsub : K ⊆ B) : P.CoversFinset K :=
    SimpleGraph.NiceTree.coversFinset_of_subset_bag (hsub.trans (hP ▸ subset_insert_insert a b B))
  have hsz_step {m n : ℕ} (h : m ≤ 3 * n) : m + 1 ≤ 3 * (n + 1) := by omega
  induction T with
  | leaf =>
    refine ⟨rfl, rfl,
      max_le (card_insert_insert_le a b ∅)
        (by simp [SimpleGraph.NiceTree.maxBagCard, SimpleGraph.NiceTree.bag]),
      ⟨by simp [SimpleGraph.NiceTree.subtreeVerts, hab],
        ⟨by simp [SimpleGraph.NiceTree.subtreeVerts], trivial⟩⟩,
      by simp [pinPairNiceTree], fun _ => hcov_bag rfl⟩
  | introduce v c ih =>
    obtain ⟨hbag, hverts, hmax, hlv, hsz, hcov⟩ := ih hvalid.2
    dsimp only [pinPairNiceTree]
    by_cases hv : v = a ∨ v = b
    · simp only [hv, ↓reduceIte]
      have hpin (s : Finset V) : insert a (insert b (insert v s)) = insert a (insert b s) := by
        rw [Finset.insert_comm b v, Finset.insert_comm a v]
        exact Finset.insert_eq_of_mem
          (Finset.mem_insert.mpr (hv.imp_right fun h => Finset.mem_insert.mpr (Or.inl h)))
      have hbag' : (pinPairNiceTree a b c).bag = insert a (insert b (insert v c.bag)) :=
        hbag.trans (hpin c.bag).symm
      refine ⟨hbag', hverts.trans (hpin c.subtreeVerts).symm,
        hmax.trans (Nat.add_le_add_right (le_max_right _ _) 2), hlv,
        hsz.trans (Nat.mul_le_mul_left 3 (Nat.le_succ _)),
        fun K hK => hK.elim (hcov_bag hbag') (hcov K)⟩
    · simp only [hv, ↓reduceIte]
      obtain ⟨hva, hvb⟩ : v ≠ a ∧ v ≠ b := not_or.mp hv
      have hpin (s : Finset V) :
          insert v (insert a (insert b s)) = insert a (insert b (insert v s)) := by
        rw [Finset.insert_comm v a, Finset.insert_comm v b]
      have hbag' : insert v (pinPairNiceTree a b c).bag = insert a (insert b (insert v c.bag)) := by
        rw [hbag, hpin]
      refine ⟨hbag', by simp only [SimpleGraph.NiceTree.subtreeVerts, hverts, hpin],
        by simpa only [SimpleGraph.NiceTree.maxBagCard, hbag'] using
          max_card_insert_insert_le a b _ hmax,
        ⟨by simp [hverts, hva, hvb, hvalid.1], hlv⟩,
        hsz_step hsz, fun K hK => hK.elim (hcov_bag hbag') (Or.inr ∘ hcov K)⟩
  | forget v c ih =>
    obtain ⟨hbag, hverts, hmax, hlv, hsz, hcov⟩ := ih hvalid.2
    dsimp only [pinPairNiceTree]
    by_cases hv : v = a ∨ v = b
    · simp only [hv, ↓reduceIte]
      have hbag_eq : insert a (insert b (c.bag.erase v)) = insert a (insert b c.bag) := by
        rcases hv with rfl | rfl
        · rw [Finset.insert_comm v b, Finset.insert_erase_eq_insert, Finset.insert_comm b v]
        · rw [Finset.insert_erase_eq_insert]
      have hbag' : (pinPairNiceTree a b c).bag = insert a (insert b (c.bag.erase v)) :=
        hbag.trans hbag_eq.symm
      refine ⟨hbag', hverts,
        hmax.trans (Nat.add_le_add_right (le_max_right _ _) 2), hlv,
        hsz.trans (Nat.mul_le_mul_left 3 (Nat.le_succ _)),
        fun K hK => hK.elim (hcov_bag hbag') (hcov K)⟩
    · simp only [hv, ↓reduceIte]
      obtain ⟨hva, hvb⟩ : v ≠ a ∧ v ≠ b := not_or.mp hv
      have hbag' :
          (pinPairNiceTree a b c).bag.erase v = insert a (insert b (c.bag.erase v)) := by
        rw [hbag, Finset.erase_insert_of_ne hva.symm, Finset.erase_insert_of_ne hvb.symm]
      refine ⟨hbag', hverts,
        by simpa only [SimpleGraph.NiceTree.maxBagCard, hbag'] using
          max_card_insert_insert_le a b _ hmax,
        ⟨hbag ▸ subset_insert_insert a b c.bag hvalid.1, hlv⟩,
        hsz_step hsz, fun K hK => hK.elim (hcov_bag hbag') (Or.inr ∘ hcov K)⟩
  | join l r ihL ihR =>
    obtain ⟨hbagL, hvertsL, hmaxL, hlvL, hszL, hcovL⟩ := ihL hvalid.2.2.1
    obtain ⟨hbagR, hvertsR, hmaxR, hlvR, hszR, hcovR⟩ := ihR hvalid.2.2.2
    refine ⟨hbagL, ?_,
      by simpa only [pinPairNiceTree, SimpleGraph.NiceTree.maxBagCard, hbagL] using
        max_card_insert_insert_le a b l.bag
          ((max_le_max hmaxL hmaxR).trans_eq (max_add_add_right _ _ 2)),
      ?_, by
        simp only [pinPairNiceTree, SimpleGraph.NiceTree.size_join]
        omega,
      fun K hK => hK.elim (hcov_bag hbagL) (Or.inr ∘ Or.imp (hcovL K) (hcovR K))⟩
    · simp only [pinPairNiceTree, SimpleGraph.NiceTree.subtreeVerts, hvertsL, hvertsR]
      rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem,
        Finset.insert_union, Finset.union_insert, Finset.insert_idem]
    · refine ⟨by rw [hbagL, hbagR, hvalid.1], ?_, hlvL, hlvR⟩
      rw [hvertsL, hbagL, hvertsR, Finset.disjoint_insert_right, Finset.disjoint_insert_right]
      refine ⟨by simp, by simp, hvalid.2.1.mono_left fun x hx => ?_⟩
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx ⊢
      exact ⟨(hx.1.resolve_left hx.2.1).resolve_left hx.2.2.1, hx.2.2.2⟩

/-- **Pinned Edge-Nice Tree Decomposition**: for any `G : SimpleGraph V`, tree decomposition `D`,
and distinct vertices `a, b : V`, there exists a valid `EdgeNiceTree V` whose root bag is `{a, b}`,
covering all vertices and introducing every edge of `G` exactly once, with width `≤ D.width + 2`
and size `≤ 3 * (3 * D.width + 5) * (|V| + 1) + |E(G)|`. Intended for two-terminal / 2-separator
dynamic programming where `{a, b}` remains pinned at the root bag. -/
theorem exists_pinnedEdgeNiceTree {ι : Type*} [Fintype ι] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : G.TreeDecomposition ι)
    (a b : V) (hab : a ≠ b) :
    ∃ T : EdgeNiceTree V,
      T.LocalValid G ∧
      T.bag = {a, b} ∧
      T.subtreeVerts = Finset.univ ∧
      (∀ e : Sym2 V, e ∈ T.subtreeEdges ↔ e ∈ G.edgeFinset) ∧
      T.width ≤ D.width + 2 ∧
      T.size ≤ 3 * ((3 * D.width + 5) * (Fintype.card V + 1)) + G.edgeFinset.card := by
  obtain ⟨N, hNw, hNs⟩ := D.exists_niceTreeDecomposition
  obtain ⟨hPbag, hPverts, hPmax, hPlv, hPsz, hPcov⟩ :=
    pinPairNiceTree_invariants a b hab N.tree N.localValid
  set P := pinPairNiceTree a b N.tree
  obtain ⟨hlv, hbag, hverts, hedge, hmax, hsz⟩ :=
    insertEdges_complete P hPlv fun _ _ h => hPcov _ (N.exists_adj_mem_bag h)
  refine ⟨(insertEdges P G.edgeFinset).1, hlv,
    (hbag.trans hPbag).trans (congrArg (fun s => insert a (insert b s)) N.bag_root),
    Finset.eq_univ_iff_forall.mpr fun v =>
      hverts.symm ▸ hPverts.symm ▸ subset_insert_insert a b _ (N.exists_mem_bag v),
    hedge, ?_,
    hsz.symm ▸ Nat.add_le_add_right (hPsz.trans (Nat.mul_le_mul_left 3 hNs)) _⟩
  simp only [EdgeNiceTree.width, hmax]
  have hNw' : N.tree.maxBagCard - 1 ≤ D.width := hNw
  omega

end DecidableEdgeNice

end EdgeNiceTreeDecomp

end Cslib.SimpleGraph
