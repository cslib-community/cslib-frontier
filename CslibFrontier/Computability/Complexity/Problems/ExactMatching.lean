/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Positions
public import Mathlib.Combinatorics.SimpleGraph.Matching
import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Exact Matching

Given an undirected graph `G` with a designated subset of *red* edges and an integer `k`, the
*Exact Matching* problem (`Cslib.Complexity.ExactMatching`,
[Papadimitriou and Yannakakis][PapadimitriouYannakakis1982]) asks whether `G` admits a perfect
matching containing **exactly `k`** red edges. Mulmuley, Vazirani, and Vazirani
[MulmuleyVaziraniVazirani1987] placed Exact Matching in `RNC²` (hence `RP`) via the Isolating Lemma
(`CslibFrontier/Probability/Isolation.lean`, with the bipartite perfect-matching core formalized in
`CslibFrontier/Algorithms/Matching/MVV.lean`), while whether Exact Matching belongs to deterministic
polynomial time (`ExactMatching ∈ P encExactMatchingInstance`, [El Maalouly][ElMaalouly2023])
remains a longstanding open problem.

This module defines `Cslib.Complexity.ExactMatchingInstance` and `Cslib.Complexity.ExactMatching` on
the library's canonical `Cslib.Complexity.Graph` and `SimpleGraph.Subgraph.IsPerfectMatching`
representation, proves that empty red edges with target `k = 0` recover Perfect Matching
(`mem_ExactMatching_nil_zero`), expresses the red-edge count via `Graph.positions`
(`card_redEdgeSet_eq_positions`), and proves **`ExactMatching ∈ NP`** (`ExactMatching_mem_NP`).

## Main definitions

* `Cslib.Complexity.ExactMatchingInstance`, `Cslib.Complexity.encExactMatchingInstance`: encoded
  instances `(graph, redEdges, k)`.
* `Cslib.Complexity.ExactMatchingInstance.isRedPair`,
  `Cslib.Complexity.ExactMatchingInstance.IsRedEdge`: undirected red-edge predicate.
* `Cslib.Complexity.ExactMatching`: existence of a perfect matching of `x.graph.induced` with
  exactly `x.k` red edges [PapadimitriouYannakakis1982].

## Main results

* `Cslib.Complexity.mem_ExactMatching_nil_zero`: `⟨G, [], 0⟩ ∈ ExactMatching` iff `G.induced` has a
  perfect matching.
* `Cslib.Complexity.card_redEdgeSet_eq_positions`: the red-edge count of a subgraph equals the
  number of red edge positions in `Graph.positions M`.
* `Cslib.Complexity.ExactMatching_mem_NP`: `ExactMatching ∈ NP encExactMatchingInstance`.

## References

* [N. El Maalouly, *Exact matching: algorithms and related problems*][ElMaalouly2023]
* [K. Mulmuley, U. V. Vazirani, V. V. Vazirani, *Matching is as easy as matrix
  inversion*][MulmuleyVaziraniVazirani1987]
* [C. H. Papadimitriou, M. Yannakakis, *The complexity of restricted spanning tree
  problems*][PapadimitriouYannakakis1982]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

/-- An instance of Exact Matching: an undirected graph `graph`, a list `redEdges` of red edge pairs,
and a target red-edge count `k`. -/
@[ext]
structure ExactMatchingInstance where
  /-- The underlying undirected graph. -/
  graph : Graph
  /-- Pairs `(u, v)` marking red edges (read undirectedly). -/
  redEdges : List (ℕ × ℕ)
  /-- Target number of red edges in the perfect matching. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `ExactMatchingInstance`: framed `encGraph` first, then the framed list of
binary vertex pairs `encEdgeList` (`encList (encProd encNat encNat)`) for `redEdges`, and finally
the binary target `encNat` for `k`. -/
enc_structure encExactMatchingInstance : ExactMatchingInstance where
  graph : encGraph,
  redEdges : encEdgeList,
  k : encNat

attribute [fun_prop] encExactMatchingInstance_graph_polyTime
  encExactMatchingInstance_redEdges_polyTime encExactMatchingInstance_k_polyTime
  encExactMatchingInstance_mk_polyTime

namespace ExactMatchingInstance

/-- Executable undirected test whether pair `e = (u, v)` appears in `x.redEdges` in either
orientation. -/
@[expose] def isRedPair (x : ExactMatchingInstance) (e : ℕ × ℕ) : Bool :=
  x.redEdges.any fun r => decide (r = e) || decide (r = (e.2, e.1))

theorem isRedPair_swap (x : ExactMatchingInstance) (u v : ℕ) :
    x.isRedPair (u, v) = x.isRedPair (v, u) := by
  simp only [isRedPair]
  refine congrArg (x.redEdges.any ·) (funext fun r => ?_)
  rw [Bool.or_comm]

/-- Symmetric red-edge predicate on unordered vertex pairs of `x.graph.induced`. -/
@[expose] def IsRedEdge (x : ExactMatchingInstance) :
    Sym2 {v // v ∈ x.graph.vertices} → Prop :=
  Sym2.lift ⟨fun u v => x.isRedPair (u.val, v.val) = true, fun u v => by
    simp only [isRedPair_swap]⟩

@[simp] theorem isRedEdge_mk (x : ExactMatchingInstance) (u v : {v // v ∈ x.graph.vertices}) :
    x.IsRedEdge s(u, v) ↔ x.isRedPair (u.val, v.val) = true :=
  Iff.rfl

@[fun_prop]
theorem computableInPolyTime_isRedPair :
    ComputableInPolyTime (fun p : ExactMatchingInstance × (ℕ × ℕ) => p.1.isRedPair p.2)
      (encProd encExactMatchingInstance (encProd encNat encNat)) encBool := by
  unfold isRedPair
  fun_prop

end ExactMatchingInstance

/-- **Exact Matching** [PapadimitriouYannakakis1982]: instances `(G, R, k)` such that `G.induced`
has a perfect matching containing exactly `k` red edges. -/
@[expose] def ExactMatching : Set ExactMatchingInstance :=
  {x | ∃ M : x.graph.induced.Subgraph,
    M.IsPerfectMatching ∧ Nat.card {e ∈ M.edgeSet | x.IsRedEdge e} = x.k}

/-- With no red edges (`redEdges = []`) and target `k = 0`, `ExactMatching` asks whether
`G.induced` has a perfect matching. -/
@[simp] theorem mem_ExactMatching_nil_zero (G : Graph) :
    (⟨G, [], 0⟩ : ExactMatchingInstance) ∈ ExactMatching ↔
      ∃ M : G.induced.Subgraph, M.IsPerfectMatching := by
  simp only [ExactMatching, Set.mem_ofPred_eq]
  refine exists_congr fun M => and_iff_left_of_imp fun _ => ?_
  have hemp : IsEmpty {e ∈ M.edgeSet | (⟨G, [], 0⟩ : ExactMatchingInstance).IsRedEdge e} := by
    refine ⟨fun ⟨e, he⟩ => ?_⟩
    have hred : (⟨G, [], 0⟩ : ExactMatchingInstance).IsRedEdge e := he.2
    induction e using Sym2.ind with
    | _ u v => cases hred
  exact @Nat.card_of_isEmpty _ hemp

private theorem nodup_edgeList (G : Graph) : G.edgeList.Nodup :=
  (Graph.pairwise_edgeList G).imp fun h => h.1.symm

/-- The number of red edges in a subgraph `M` of `x.graph.induced` equals the number of red edge
positions in `Graph.positions M`. -/
theorem card_redEdgeSet_eq_positions (x : ExactMatchingInstance)
    (M : x.graph.induced.Subgraph) :
    Nat.card {e ∈ M.edgeSet | x.IsRedEdge e} =
      ((Graph.positions M).filter fun i =>
        x.isRedPair (x.graph.edgeList.getD i (0, 0)) = true).card := by
  classical
  let S := (Graph.positions M).filter fun i =>
    x.isRedPair (x.graph.edgeList.getD i (0, 0)) = true
  have hmem (i : ℕ) (hi : i ∈ S) :
      ∃ (hu : (x.graph.edgeList.getD i (0, 0)).1 ∈ x.graph.vertices)
        (hw : (x.graph.edgeList.getD i (0, 0)).2 ∈ x.graph.vertices),
        s((⟨_, hu⟩ : {v // v ∈ x.graph.vertices}), ⟨_, hw⟩) ∈ M.edgeSet ∧
        x.IsRedEdge s(⟨_, hu⟩, ⟨_, hw⟩) := by
    obtain ⟨hipos, hred⟩ := Finset.mem_filter.1 hi
    obtain ⟨_, hu, hw, hadj⟩ := Graph.mem_positions.1 hipos
    exact ⟨hu, hw, M.mem_edgeSet.2 hadj, hred⟩
  let toEdge : S → {e ∈ M.edgeSet | x.IsRedEdge e} := fun ⟨i, hi⟩ =>
    ⟨s(⟨_, (hmem i hi).choose⟩, ⟨_, (hmem i hi).choose_spec.choose⟩),
      (hmem i hi).choose_spec.choose_spec⟩
  have hbij : Function.Bijective toEdge := by
    constructor
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
      have hsym := congrArg Subtype.val heq
      have hilt := (Graph.mem_positions.1 (Finset.mem_filter.1 hi).1).1
      have hjlt := (Graph.mem_positions.1 (Finset.mem_filter.1 hj).1).1
      refine Subtype.ext (Graph.eq_of_getD_edgeList hilt hjlt ?_)
      rcases Sym2.eq_iff.1 hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
      · exact .inr (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
    · rintro ⟨e, heM, hred⟩
      refine Sym2.ind (fun u w heM hred => ?_) e heM hred
      have hadj : M.Adj u w := M.mem_edgeSet.1 heM
      obtain ⟨i, hilt, hor⟩ := Graph.exists_getD_edgeList_of_adj (M.adj_sub hadj)
      have hipos : i ∈ Graph.positions M := by
        refine Graph.mem_positions.2 ⟨hilt, ?_⟩
        rcases hor with heq | heq <;> rw [heq]
        · exact ⟨u.property, w.property, hadj⟩
        · exact ⟨w.property, u.property, hadj.symm⟩
      have hired : x.isRedPair (x.graph.edgeList.getD i (0, 0)) = true := by
        rcases hor with heq | heq <;> rw [heq]
        · exact hred
        · rwa [ExactMatchingInstance.isRedPair_swap]
      refine ⟨⟨i, Finset.mem_filter.2 ⟨hipos, hired⟩⟩, Subtype.ext ?_⟩
      dsimp only [toEdge]
      rcases hor with heq | heq
      · congr 1 <;> exact Subtype.ext (by simp only [heq])
      · rw [Sym2.eq_swap]
        congr 1 <;> exact Subtype.ext (by simp only [heq])
  rw [← Nat.card_congr (Equiv.ofBijective toEdge hbij), Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem mem_ExactMatching_to_edgeSubset (x : ExactMatchingInstance)
    (hx : x ∈ ExactMatching) :
    ∃ E : Finset (ℕ × ℕ), (∀ e ∈ E, e ∈ x.graph.edgeList) ∧
      (∀ v ∈ x.graph.vertices, ∃! e, e ∈ E ∧ Graph.incident e v = true) ∧
      (E.filter fun e => x.isRedPair e = true).card = x.k := by
  classical
  have hnd := nodup_edgeList x.graph
  obtain ⟨M, hM, hcard⟩ := hx
  let S := Graph.positions M
  have hS_lt : ∀ i ∈ S, i < x.graph.edgeList.length :=
    fun i hi => (Graph.mem_positions.1 hi).1
  have hS_cov : ∀ v ∈ x.graph.vertices, ∃! i, i < x.graph.edgeList.length ∧
      Graph.incident (x.graph.edgeList.getD i (0, 0)) v = true ∧ i ∈ S :=
    fun v hv => Graph.cover_positions hM.1 v hv (hM.2 ⟨v, hv⟩)
  let E : Finset (ℕ × ℕ) := S.image fun i => x.graph.edgeList.getD i (0, 0)
  have hidx_eq {i : ℕ} (hi : i ∈ S) :
      x.graph.edgeList.idxOf (x.graph.edgeList.getD i (0, 0)) = i := by
    rw [List.getD_eq_getElem _ _ (hS_lt i hi), hnd.idxOf_getElem i (hS_lt i hi)]
  refine ⟨E, fun e he => ?_, fun v hv => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    exact Graph.getD_edgeList_mem (hS_lt i hi)
  · obtain ⟨i, ⟨_, hinc, hiS⟩, huniq⟩ := hS_cov v hv
    refine ⟨x.graph.edgeList.getD i (0, 0), ⟨Finset.mem_image.2 ⟨i, hiS, rfl⟩, hinc⟩, ?_⟩
    rintro e ⟨heE, heinc⟩
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.1 heE
    rw [huniq j ⟨hS_lt j hjS, heinc, hjS⟩]
  · rw [← hcard, card_redEdgeSet_eq_positions]
    refine Finset.card_bij (fun e _ => x.graph.edgeList.idxOf e)
      (fun e he => ?_) (fun e₁ he₁ e₂ he₂ hidx => ?_) (fun i hi => ?_)
    · obtain ⟨heE, hered⟩ := Finset.mem_filter.1 he
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.1 heE
      rw [hidx_eq hiS]
      exact Finset.mem_filter.2 ⟨hiS, hered⟩
    · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 he₁).1
      obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 he₂).1
      rw [hidx_eq hi₁, hidx_eq hi₂] at hidx
      rw [hidx]
    · obtain ⟨hiS, hired⟩ := Finset.mem_filter.1 hi
      exact ⟨x.graph.edgeList.getD i (0, 0),
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, hiS, rfl⟩, hired⟩, hidx_eq hiS⟩

private theorem mem_ExactMatching_of_edgeSubset (x : ExactMatchingInstance)
    (hE : ∃ E : Finset (ℕ × ℕ), (∀ e ∈ E, e ∈ x.graph.edgeList) ∧
      (∀ v ∈ x.graph.vertices, ∃! e, e ∈ E ∧ Graph.incident e v = true) ∧
      (E.filter fun e => x.isRedPair e = true).card = x.k) :
    x ∈ ExactMatching := by
  classical
  obtain ⟨E, hEsub, hcov, hred_card⟩ := hE
  let S : Finset ℕ := (Finset.range x.graph.edgeList.length).filter fun i =>
    x.graph.edgeList.getD i (0, 0) ∈ E
  have hS1 : ∀ i ∈ S, i < x.graph.edgeList.length :=
    fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  have hS2 : ∀ v ∈ x.graph.vertices, ∃! i, i < x.graph.edgeList.length ∧
      Graph.incident (x.graph.edgeList.getD i (0, 0)) v = true ∧ i ∈ S := by
    intro v hv
    obtain ⟨e, ⟨heE, heinc⟩, huniq⟩ := hcov v hv
    obtain ⟨i, hilt, hie⟩ := Graph.exists_getD_edgeList (hEsub e heE)
    refine ⟨i, ⟨hilt, hie ▸ heinc, Finset.mem_filter.2 ⟨Finset.mem_range.2 hilt, hie ▸ heE⟩⟩, ?_⟩
    rintro j ⟨hjlt, hjinc, hjS⟩
    have hje := huniq _ ⟨(Finset.mem_filter.1 hjS).2, hjinc⟩
    exact Graph.eq_of_getD_edgeList hjlt hilt (.inl (hje.trans hie.symm))
  let M := Graph.ofPositions x.graph S
  have hpos : Graph.positions M = S := by
    ext i
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · obtain ⟨hilt, _, _, ⟨-, j, hj, he⟩⟩ := Graph.mem_positions.1 hi
      have hpair : x.graph.edgeList.getD j (0, 0) = x.graph.edgeList.getD i (0, 0) ∨
          x.graph.edgeList.getD j (0, 0) = (x.graph.edgeList.getD i (0, 0)).swap := by
        rcases he with he | he
        · exact .inl (by simp only [he])
        · exact .inr (by simp only [he, Prod.swap])
      exact (Graph.eq_of_getD_edgeList (hS1 j hj) hilt hpair) ▸ hj
    · have hlt := hS1 i hi
      obtain ⟨hG, hne, h1, h2⟩ := Graph.of_mem_edgeList (Graph.getD_edgeList_mem hlt)
      refine Graph.mem_positions.2 ⟨hlt, h1, h2, ?_, i, hi, .inl rfl⟩
      exact (Graph.induced_adj.trans Graph.toSimpleGraph_adj).2 ⟨hne, .inl hG⟩
  refine ⟨M, Graph.isPerfectMatching_ofPositions hS1 hS2, ?_⟩
  rw [card_redEdgeSet_eq_positions, hpos, ← hred_card]
  refine Finset.card_bij (fun i _ => x.graph.edgeList.getD i (0, 0))
    (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_) (fun e he => ?_)
  · obtain ⟨hiS, hired⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hiS).2, hired⟩
  · exact Graph.eq_of_getD_edgeList (hS1 i₁ (Finset.mem_filter.1 hi₁).1)
      (hS1 i₂ (Finset.mem_filter.1 hi₂).1) (.inl heq)
  · obtain ⟨heE, hered⟩ := Finset.mem_filter.1 he
    obtain ⟨i, hilt, hie⟩ := Graph.exists_getD_edgeList (hEsub e heE)
    exact ⟨i, Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 hilt, hie ▸ heE⟩, hie ▸ hered⟩, hie⟩

/-- **`ExactMatching` belongs to `NP`**: a candidate subset of `x.graph.edgeList` is verified in
polynomial time by checking exact degree `1` at every declared vertex together with red-edge count
`x.k`. -/
theorem ExactMatching_mem_NP : ExactMatching ∈ NP encExactMatchingInstance := by
  let vs : ExactMatchingInstance → List (ℕ × ℕ) := fun x => x.graph.edgeList
  let check : ExactMatchingInstance × List (ℕ × ℕ) → Bool := fun p =>
    (p.1.graph.distinctVertices.all fun v =>
      decide ((p.2.filter fun e => Graph.incident e v).length = 1)) &&
    decide ((p.2.filter fun e => p.1.isRedPair e).length = p.1.k)
  have hvs : ComputableInPolyTime vs encExactMatchingInstance encEdgeList :=
    Graph.computableInPolyTime_edgeList.comp (encExactMatchingInstance_graph_polyTime id')
  have hcheck : ComputableInPolyTime check
      (encWithEntries encExactMatchingInstance (encProd encNat encNat)) encBool := by
    unfold check Graph.incident
    fun_prop
  have hset : ExactMatching =
      {x : ExactMatchingInstance | ∃ E : Finset (ℕ × ℕ),
        (∀ e ∈ E, e ∈ vs x) ∧
        (∀ v ∈ x.graph.vertices, ∃! e, e ∈ E ∧ Graph.incident e v = true) ∧
        (E.filter fun e => x.isRedPair e = true).card = x.k} :=
    Set.ext fun x => ⟨mem_ExactMatching_to_edgeSubset x, mem_ExactMatching_of_edgeSubset x⟩
  rw [hset]
  refine mem_NP_of_subsetWitness hvs hcheck fun x l hnd _ => ?_
  have hlen (p : ℕ × ℕ → Bool) :
      (l.filter p).length = (l.toFinset.filter fun e => p e = true).card := by
    rw [← List.toFinset_card_of_nodup (hnd.filter p)]
    congr 1
    ext e
    simp
  simp only [check, Bool.and_eq_true, List.all_eq_true, Graph.mem_distinctVertices,
    decide_eq_true_eq, hlen]
  refine and_congr (forall₂_congr fun v _ => ?_) Iff.rfl
  rw [Finset.card_eq_one]
  refine exists_congr fun e => ?_
  rw [Finset.ext_iff]
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun h => ⟨(h e).2 rfl, fun e' he' => (h e').1 he'⟩,
    fun ⟨he, huniq⟩ e' => ⟨huniq e', fun h => h ▸ he⟩⟩

end Cslib.Complexity
