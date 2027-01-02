/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.WeightedSpanningTrees
public import CslibFrontier.Computability.Complexity.Classes.NP
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import CslibFrontier.Tactic.PolyTime

/-!
# Steiner tree in graphs

`SteinerTree` is `STEINER TREE`, problem 16 of the Main Theorem of [Karp][Karp1972] (p. 95): given
a graph `G`, a set `R` of its vertices, a weight function on its edges with values in `ℤ` and a
positive integer `k`, does `G` have a subtree of weight at most `k` containing `R`? See also
[Garey and Johnson, Problem ND12][GareyJohnson1979].

An instance (`Cslib.Complexity.SteinerTreeInstance`, encoded by `Cslib.Complexity.encSteinerTree`)
is a `WeightedGraph` (declared vertices and integer-weighted edges), a list of terminals and an
integer bound. Its graph is `WeightedGraph.toGraph` read as a simple graph on `ℕ`
(`Graph.toSimpleGraph`), and the weight of an edge is `WeightedGraph.symWeight`, which adds the
weights of parallel entries. A subtree is a finite set `U` of declared vertices with a finite set
`E` of edges of the graph such that the graph with vertex set `U` and edge set `E` is a tree
(`SteinerTree.IsTreeOn`). Any integer bound is allowed, and a terminal that is not declared is in
no subtree.

`NP` membership uses `subsetVerifier`: the certificate selects the edges of the tree among the
listed edges, each written as the pair of its endpoints in increasing order. The vertices of the
tree are then the terminals and the endpoints of the selected edges, or a single declared vertex
when both are empty (`SteinerTree.treeVerts`). The check tests the edges, the weight, connectivity
by forward chaining over the selected edges (`SteinerTree.reachable`), and the count
`|E| + 1 = |U|`, which for a connected graph characterizes trees
(`SteinerTree.isTreeOn_iff`, from `SimpleGraph.isTree_iff_connected_and_card`).

## Main definitions

* `Cslib.Complexity.SteinerTreeInstance`, `Cslib.Complexity.encSteinerTree`.
* `Cslib.Complexity.SteinerTree.IsTreeOn`: a set of edges forming a tree on a set of vertices.
* `Cslib.Complexity.SteinerTree`: the decision problem.
* `Cslib.Complexity.SteinerTree.reachable`: the vertices reached from a start vertex over a list
  of pairs by passes of neighbour expansion.

## Main results

* `Cslib.Complexity.SteinerTree.isTreeOn_iff`: a set of edges is a tree on a vertex set exactly
  when the vertex set is nonempty and connected by the edges, and has one more vertex than edges.
* `Cslib.Complexity.SteinerTree.mem_reachable_iff`: the passes compute reachability.
* `Cslib.Complexity.SteinerTree.mem_NP`: `SteinerTree ∈ NP encSteinerTree`.

## References

* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972], problem 16 of the Main
  Theorem (p. 95).
* [M. R. Garey and D. S. Johnson, *Computers and Intractability*][GareyJohnson1979], Problem ND12.
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime SimpleGraph

/-- An instance of **Steiner tree**: an integer-weighted graph, the terminals and the bound. -/
@[ext]
structure SteinerTreeInstance where
  /-- The graph: its declared vertices and its integer-weighted edges. -/
  graph : WeightedGraph
  /-- The vertices that the tree has to contain. -/
  terminals : List ℕ
  /-- The largest total weight of the edges of the tree. -/
  bound : ℤ
  deriving DecidableEq, Repr

/-- Framed `encWeightedGraph`, binary `encNat` list and binary `encIntBin` bound, encoding
`SteinerTreeInstance`. -/
enc_structure encSteinerTree : SteinerTreeInstance where
  graph : encWeightedGraph,
  terminals : (encList encNat),
  bound : encIntBin

attribute [fun_prop] encSteinerTree_graph_polyTime encSteinerTree_terminals_polyTime
  encSteinerTree_bound_polyTime encSteinerTree_mk_polyTime

namespace SteinerTree

/-- The edges `E` form a tree on the vertices `U`: every edge of `E` has both endpoints in `U`, and
the graph with vertex set `U` and edge set `E` is a tree. -/
def IsTreeOn (U : Finset ℕ) (E : Finset (Sym2 ℕ)) : Prop :=
  (∀ e ∈ E, ∀ v ∈ e, v ∈ U) ∧ ((fromEdgeSet (↑E : Set (Sym2 ℕ))).induce (↑U : Set ℕ)).IsTree

end SteinerTree

/-- **Steiner tree** [Karp1972, problem 16 of the Main Theorem]: the instances whose graph has a
subtree containing every terminal of weight at most the bound. A subtree is a set `U` of declared
vertices and a set `E` of edges of the graph that form a tree on `U`; its weight is the sum of the
weights `WeightedGraph.symWeight` of its edges. -/
def SteinerTree : Set SteinerTreeInstance :=
  {x | ∃ U : Finset ℕ, ∃ E : Finset (Sym2 ℕ), (∀ v ∈ U, v ∈ x.graph.vertices) ∧
    (↑E : Set (Sym2 ℕ)) ⊆ x.graph.toGraph.toSimpleGraph.edgeSet ∧ SteinerTree.IsTreeOn U E ∧
    (∀ t ∈ x.terminals, t ∈ U) ∧ ∑ e ∈ E, x.graph.symWeight e ≤ x.bound}

namespace SteinerTree

/-! ### Trees by counting -/

private theorem edgeSet_fromEdgeSet_finset {E : Finset (Sym2 ℕ)} (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    (fromEdgeSet (↑E : Set (Sym2 ℕ))).edgeSet = ↑E := by
  ext e
  simp only [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
  exact ⟨fun h => h.1, fun h => ⟨h, hE e h⟩⟩

/-- **Trees by counting**: edges without loops whose endpoints lie in `U` form a tree on `U`
exactly when `U` is nonempty, every two vertices of `U` are connected by the edges, and `U` has
one more vertex than there are edges. -/
theorem isTreeOn_iff {U : Finset ℕ} {E : Finset (Sym2 ℕ)} (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    IsTreeOn U E ↔ (∀ e ∈ E, ∀ v ∈ e, v ∈ U) ∧ U.Nonempty ∧
      (∀ u ∈ U, ∀ v ∈ U, (fromEdgeSet (↑E : Set (Sym2 ℕ))).Reachable u v) ∧
        E.card + 1 = U.card := by
  classical
  refine and_congr_right fun hU => ?_
  set G := fromEdgeSet (↑E : Set (Sym2 ℕ))
  have hsupp : G.support ⊆ (↑U : Set ℕ) := by
    rintro v ⟨w, hvw⟩
    exact hU _ ((fromEdgeSet_adj _).1 hvw).1 v (Sym2.mem_mk_left v w)
  have hclosed : ∀ ⦃a b : ℕ⦄, G.Adj a b → a ∈ (↑U : Set ℕ) → b ∈ (↑U : Set ℕ) :=
    fun a b hab _ => hU _ ((fromEdgeSet_adj _).1 hab).1 b (Sym2.mem_mk_right a b)
  have hrange : G.edgeSet ⊆ Set.range (Sym2.map ((↑) : (↑U : Set ℕ) → ℕ)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := (mem_edgeSet G).1 he
      exact ⟨s(⟨a, hsupp ⟨b, hadj⟩⟩, ⟨b, hsupp ⟨a, hadj.symm⟩⟩), rfl⟩
  have hcard : Nat.card (G.induce (↑U : Set ℕ)).edgeSet = E.card := by
    rw [edgeSet_induce, Nat.card_coe_set_eq,
      Set.ncard_preimage_of_injective_subset_range (Sym2.map.injective Subtype.val_injective)
        hrange, edgeSet_fromEdgeSet_finset hE, Set.ncard_coe_finset]
  have hU' : Nat.card (↑U : Set ℕ) = U.card := by simp
  rw [isTree_iff_connected_and_card, hcard, hU']
  constructor
  · rintro ⟨hconn, hc⟩
    obtain ⟨⟨u, hu⟩⟩ := hconn.nonempty
    exact ⟨⟨u, hu⟩, fun a ha b hb =>
      (hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩).map (Embedding.induce _).toHom, hc⟩
  · rintro ⟨⟨u, hu⟩, hr, hc⟩
    have : Nonempty (↑U : Set ℕ) := ⟨⟨u, hu⟩⟩
    exact ⟨⟨fun a b => (hr a.val a.property b.val b.property).induce_of_closed hclosed a.property
      b.property⟩, hc⟩

/-- In a tree on `U` with a vertex other than `u`, the vertex `u` is an endpoint of an edge. -/
theorem exists_mem_of_isTreeOn {U : Finset ℕ} {E : Finset (Sym2 ℕ)} (hT : IsTreeOn U E)
    {u v : ℕ} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) : ∃ e ∈ E, u ∈ e := by
  have hr := hT.2.connected.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  rcases ((reachable_iff_reflTransGen _ _).1 hr).cases_head with h | ⟨w, hadj, -⟩
  · exact absurd (congrArg Subtype.val h) huv
  · rw [comap_adj, Function.Embedding.coe_subtype, fromEdgeSet_adj] at hadj
    exact ⟨_, hadj.1, Sym2.mem_mk_left _ _⟩

/-! ### Reachability by forward chaining -/

/-- The graph on `ℕ` whose edges join the two entries of each pair of `P` (loops are dropped). -/
def pairGraph (P : Set (ℕ × ℕ)) : SimpleGraph ℕ :=
  fromEdgeSet ((fun p : ℕ × ℕ => s(p.1, p.2)) '' P)

/-- Adjacency in `pairGraph`: two distinct vertices are the entries of a pair, in either order. -/
theorem pairGraph_adj {P : Set (ℕ × ℕ)} {x y : ℕ} :
    (pairGraph P).Adj x y ↔ x ≠ y ∧ ∃ p ∈ P, (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) := by
  simp only [pairGraph, fromEdgeSet_adj, Set.mem_image, Sym2.eq_iff]
  exact and_comm

/-- The vertices that matter for the start vertex `a` and the pairs `P`: `a` and the entries. -/
def vertices (P : List (ℕ × ℕ)) (a : ℕ) : List ℕ := a :: P.flatMap fun p => [p.1, p.2]

theorem mem_vertices {P : List (ℕ × ℕ)} {a v : ℕ} :
    v ∈ vertices P a ↔ v = a ∨ ∃ p ∈ P, v = p.1 ∨ v = p.2 := by
  simp [vertices, List.mem_flatMap]

/-- Whether the pair `p` joins a vertex of `s` to `v`. -/
def expands (s : List ℕ) (v : ℕ) (p : ℕ × ℕ) : Bool :=
  (s.contains p.1 && decide (v = p.2)) || (s.contains p.2 && decide (v = p.1))

/-- One pass of neighbour expansion: the vertices of the list `vertices P a` that are in `s` or
are joined to a vertex of `s` by a pair of `P`. -/
def step (q : List (ℕ × ℕ) × ℕ) (s : List ℕ) : List ℕ :=
  (vertices q.1 q.2).filter fun v => s.contains v || q.1.any fun p => expands s v p

theorem mem_step {q : List (ℕ × ℕ) × ℕ} {s : List ℕ} {v : ℕ} :
    v ∈ step q s ↔ v ∈ vertices q.1 q.2 ∧
      (v ∈ s ∨ ∃ p ∈ q.1, (p.1 ∈ s ∧ v = p.2) ∨ (p.2 ∈ s ∧ v = p.1)) := by
  simp [step, expands, List.mem_filter, List.any_eq_true]

/-- The vertices reached from the start vertex `q.2` over the pairs `q.1` after `n` passes. -/
def reach (q : List (ℕ × ℕ) × ℕ) (n : ℕ) : List ℕ := (step q)^[n] [q.2]

theorem reach_zero (q : List (ℕ × ℕ) × ℕ) : reach q 0 = [q.2] := rfl

theorem reach_succ (q : List (ℕ × ℕ) × ℕ) (n : ℕ) : reach q (n + 1) = step q (reach q n) :=
  Function.iterate_succ_apply' _ _ _

/-- Every state is a sublist of the list of vertices. -/
theorem reach_sublist (q : List (ℕ × ℕ) × ℕ) (n : ℕ) :
    (reach q n).Sublist (vertices q.1 q.2) := by
  cases n with
  | zero => exact (List.cons_sublist_cons.2 (List.nil_sublist _))
  | succ n =>
    rw [reach_succ]
    exact List.filter_sublist

theorem reach_subset_succ (q : List (ℕ × ℕ) × ℕ) (n : ℕ) : reach q n ⊆ reach q (n + 1) :=
  fun _ hv => by
    rw [reach_succ]
    exact mem_step.2 ⟨(reach_sublist q n).subset hv, Or.inl hv⟩

theorem start_mem_reach (q : List (ℕ × ℕ) × ℕ) (n : ℕ) : q.2 ∈ reach q n := by
  induction n with
  | zero => simp [reach_zero]
  | succ n ih => exact reach_subset_succ q n ih

private theorem step_congr (q : List (ℕ × ℕ) × ℕ) {s t : List ℕ}
    (h : ∀ v, v ∈ s ↔ v ∈ t) : step q s = step q t := by
  have he : ∀ v, s.contains v = t.contains v := by grind
  simp only [step, expands, he]

/-- The passes reach a fixed point within the number of vertices plus one passes. -/
theorem reach_fixed (q : List (ℕ × ℕ) × ℕ) :
    step q (reach q ((vertices q.1 q.2).length + 1)) = reach q ((vertices q.1 q.2).length + 1) := by
  classical
  let s (n : ℕ) := (reach q n).toFinset
  have hincl (n) : s n ⊆ s (n + 1) := fun v hv =>
    List.mem_toFinset.mpr (reach_subset_succ q n (List.mem_toFinset.mp hv))
  have hbound (n) : (s n).card ≤ (vertices q.1 q.2).toFinset.card := Finset.card_le_card fun v hv =>
    List.mem_toFinset.mpr ((reach_sublist q n).subset (List.mem_toFinset.mp hv))
  have hnext (n) (h : (s n).card = (s (n + 1)).card) : reach q (n + 1) = reach q (n + 2) := by
    have heq := Finset.eq_of_subset_of_card_le (hincl n) h.ge
    have hm (v) : v ∈ reach q n ↔ v ∈ reach q (n + 1) := by
      simpa only [s, List.mem_toFinset] using Finset.ext_iff.mp heq v
    simpa only [reach_succ] using step_congr q hm
  set B := (vertices q.1 q.2).toFinset.card with hB
  have hc := Nat.stabilises_of_monotone
    (monotone_nat_of_le_succ fun n => Finset.card_le_card (hincl n)) hbound
    (fun n h => by simp only [s, hnext n h]) (n := B + 1) (by omega)
  have hfix : step q (reach q (B + 1)) = reach q (B + 1) :=
    (reach_succ q (B + 1)).symm.trans (hnext B hc.symm).symm
  have hall : ∀ m, B + 1 ≤ m → reach q m = reach q (B + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih => rw [reach_succ, ih, hfix]
  have hlen : B + 1 ≤ (vertices q.1 q.2).length + 1 := by
    have := List.toFinset_card_le (vertices q.1 q.2)
    omega
  rw [hall _ hlen, hfix]

/-- Every vertex that is reached is reachable from the start vertex in the graph of the pairs. -/
theorem reach_sound {q : List (ℕ × ℕ) × ℕ} {n v : ℕ} (hv : v ∈ reach q n) :
    (pairGraph {p | p ∈ q.1}).Reachable q.2 v := by
  induction n generalizing v with
  | zero =>
    rw [reach_zero, List.mem_singleton] at hv
    subst hv
    exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    rw [reach_succ] at hv
    obtain ⟨-, hv | ⟨p, hp, h⟩⟩ := mem_step.1 hv
    · exact ih hv
    · rcases h with ⟨hu, rfl⟩ | ⟨hu, rfl⟩
      · by_cases hne : p.1 = p.2
        · exact hne ▸ ih hu
        · exact (ih hu).trans (SimpleGraph.Adj.reachable
            (pairGraph_adj.2 ⟨hne, p, hp, Or.inl ⟨rfl, rfl⟩⟩))
      · by_cases hne : p.2 = p.1
        · exact hne ▸ ih hu
        · exact (ih hu).trans (SimpleGraph.Adj.reachable
            (pairGraph_adj.2 ⟨hne, p, hp, Or.inr ⟨rfl, rfl⟩⟩))

/-- After enough passes, every reachable vertex has been reached. -/
theorem reach_complete {q : List (ℕ × ℕ) × ℕ} {v : ℕ}
    (hv : (pairGraph {p | p ∈ q.1}).Reachable q.2 v) :
    v ∈ reach q ((vertices q.1 q.2).length + 1) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hv
  induction hv with
  | refl => exact start_mem_reach q _
  | @tail x y _ hadj ih =>
    obtain ⟨-, p, hp, h | h⟩ := pairGraph_adj.1 hadj
    · have hy : y ∈ step q (reach q ((vertices q.1 q.2).length + 1)) :=
        mem_step.2 ⟨mem_vertices.2 (Or.inr ⟨p, hp, Or.inr h.2.symm⟩),
          Or.inr ⟨p, hp, Or.inl ⟨h.1 ▸ ih, h.2.symm⟩⟩⟩
      rwa [reach_fixed] at hy
    · have hy : y ∈ step q (reach q ((vertices q.1 q.2).length + 1)) :=
        mem_step.2 ⟨mem_vertices.2 (Or.inr ⟨p, hp, Or.inl h.1.symm⟩),
          Or.inr ⟨p, hp, Or.inr ⟨h.2 ▸ ih, h.1.symm⟩⟩⟩
      rwa [reach_fixed] at hy

/-- The vertices reached after `|vertices| + 1` passes. -/
def reachable (q : List (ℕ × ℕ) × ℕ) : List ℕ := reach q ((vertices q.1 q.2).length + 1)

/-- **The passes compute reachability**: a vertex is in `reachable (P, a)` exactly when it is
reachable from `a` in the graph of the pairs `P`. -/
theorem mem_reachable_iff {q : List (ℕ × ℕ) × ℕ} {v : ℕ} :
    v ∈ reachable q ↔ (pairGraph {p | p ∈ q.1}).Reachable q.2 v :=
  ⟨reach_sound, reach_complete⟩

/-! ### Polynomial time of the passes -/

/-- Listing the vertices is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_vertices :
    ComputableInPolyTime (fun q : List (ℕ × ℕ) × ℕ => vertices q.1 q.2)
      (encProd encEdgeList encNat) (encList encNat) := by
  unfold vertices
  fun_prop

/-- One pass is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_step :
    ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × List ℕ => step q.1 q.2)
      (encProd (encProd encEdgeList encNat) (encList encNat)) (encList encNat) := by
  unfold step expands
  fun_prop

/-- The whole closure is polynomial-time: every state is a sublist of the list of vertices. -/
@[fun_prop]
theorem computableInPolyTime_reachable :
    ComputableInPolyTime reachable (encProd encEdgeList encNat) (encList encNat) := by
  have hcount : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × ℕ => (vertices q.1 q.2).length + 1)
      (encProd encEdgeList encNat) encUnary := by
    simpa [Function.comp_def] using ComputableInDegree.unary_succ.computableInPolyTime.comp
      (ComputableInPolyTime.length_list' computableInPolyTime_vertices)
  have hinit : ComputableInPolyTime (fun q : List (ℕ × ℕ) × ℕ => [q.2])
      (encProd encEdgeList encNat) (encList encNat) := by fun_prop
  exact ComputableInPolyTime.iterateWith
    (encIn := encProd encEdgeList encNat) (encState := encList encNat)
    (encPar := encProd encEdgeList encNat) (par := id)
    (count := fun q : List (ℕ × ℕ) × ℕ => (vertices q.1 q.2).length + 1)
    (init := fun q : List (ℕ × ℕ) × ℕ => [q.2])
    (step := fun (q : List (ℕ × ℕ) × ℕ) (s : List ℕ) => step q s)
    ComputableInPolyTime.id' hcount hinit computableInPolyTime_step
    (bound := fun q => (encList encNat (vertices q.1 q.2)).length)
    computableInPolyTime_vertices.polyBounded_length
    (fun q n _ => length_encList_sublist encNat (reach_sublist q n))

/-! ### The certificate -/

/-- The pair `(a, b)` with its entries in increasing order. -/
private def orderedPair (a b : ℕ) : ℕ × ℕ := if a ≤ b then (a, b) else (b, a)

private theorem orderedPair_comm (a b : ℕ) : orderedPair a b = orderedPair b a := by
  unfold orderedPair
  split_ifs with h1 h2 h2
  · rw [le_antisymm h1 h2]
  · rfl
  · rfl
  · omega

private theorem orderedPair_le (a b : ℕ) : (orderedPair a b).1 ≤ (orderedPair a b).2 := by
  unfold orderedPair
  split_ifs with h
  · exact h
  · simp only
    omega

private theorem mk_orderedPair (a b : ℕ) :
    s((orderedPair a b).1, (orderedPair a b).2) = s(a, b) := by
  unfold orderedPair
  split_ifs
  · rfl
  · exact Sym2.eq_swap

/-- The candidate edges of a certificate: the listed edges, each written as the pair of its
endpoints in increasing order. -/
private def candidates (x : SteinerTreeInstance) : List (ℕ × ℕ) :=
  x.graph.edges.map fun e => orderedPair e.u e.v

/-- The edges of a selection `S` of pairs. -/
private def treeEdges (S : Finset (ℕ × ℕ)) : Finset (Sym2 ℕ) := S.image fun p => s(p.1, p.2)

/-- The vertices of the tree of a selection `S`: the terminals and the entries of the pairs of
`S`, or the first declared vertex when both are empty. -/
private def treeVerts (x : SteinerTreeInstance) (S : Finset (ℕ × ℕ)) : Finset ℕ :=
  if S = ∅ ∧ x.terminals = [] then (x.graph.vertices.take 1).toFinset
  else x.terminals.toFinset ∪ S.biUnion fun p => {p.1, p.2}

/-- `treeVerts` on a list of pairs. -/
private def treeVertices (x : SteinerTreeInstance) (S : List (ℕ × ℕ)) : List ℕ :=
  if S.isEmpty && x.terminals.isEmpty then x.graph.vertices.take 1
  else x.terminals ++ S.flatMap fun p => [p.1, p.2]

private theorem toFinset_treeVertices (x : SteinerTreeInstance) (S : List (ℕ × ℕ)) :
    (treeVertices x S).toFinset = treeVerts x S.toFinset := by
  have hc : (S.isEmpty && x.terminals.isEmpty) = true ↔ S.toFinset = ∅ ∧ x.terminals = [] := by
    simp [List.isEmpty_iff]
  unfold treeVertices treeVerts
  by_cases h : S.toFinset = ∅ ∧ x.terminals = []
  · rw [ite_eq_left (hc.2 h), ite_eq_left h]
  · rw [ite_eq_right (mt hc.1 h), ite_eq_right h]
    ext v
    simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton]

/-- What the check tests on a selection `S`: the vertices of its tree are declared, its pairs are
edges of the graph that form a tree on those vertices, and their weight is within the bound. -/
private def IsCertificate (x : SteinerTreeInstance) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ v ∈ treeVerts x S, v ∈ x.graph.vertices) ∧
    (↑(treeEdges S) : Set (Sym2 ℕ)) ⊆ x.graph.toGraph.toSimpleGraph.edgeSet ∧
    IsTreeOn (treeVerts x S) (treeEdges S) ∧ ∑ e ∈ treeEdges S, x.graph.symWeight e ≤ x.bound

/-- The check of a selection `q.2` of pairs for the instance `q.1`: every pair is an edge of the
graph, the vertices of the tree are declared and reached from the first one over the pairs, there
is one more vertex than there are pairs, and the weight is within the bound. -/
private def check (q : SteinerTreeInstance × List (ℕ × ℕ)) : Bool :=
  (q.2.all fun p => decide (p.1 ≠ p.2) &&
      (q.1.graph.toGraph.edges.contains (p.1, p.2) ||
        q.1.graph.toGraph.edges.contains (p.2, p.1))) &&
    ((treeVertices q.1 q.2).all fun v => q.1.graph.vertices.contains v &&
      (reachable (q.2, (treeVertices q.1 q.2).headD 0)).contains v) &&
    decide (q.2.length + 1 = (treeVertices q.1 q.2).dedup.length) &&
    decide ((q.2.map fun p => q.1.graph.pairWeight p.1 p.2).sum ≤ q.1.bound)

@[local fun_prop]
private theorem computableInPolyTime_pairWeight_comp {γ : Type} {enc : γ ↪ List Bool}
    {WG : γ → WeightedGraph} {u v : γ → ℕ}
    (hWG : ComputableInPolyTime WG enc encWeightedGraph)
    (hu : ComputableInPolyTime u enc encNat) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => (WG x).pairWeight (u x) (v x)) enc encIntBin :=
  WeightedGraph.computableInPolyTime_pairWeight.comp ((hWG.prod hu).prod hv)

private theorem computableInPolyTime_treeVertices :
    ComputableInPolyTime (fun q : SteinerTreeInstance × List (ℕ × ℕ) => treeVertices q.1 q.2)
      (encProd encSteinerTree encEdgeList) (encList encNat) := by
  unfold treeVertices
  fun_prop

private theorem computableInPolyTime_check :
    ComputableInPolyTime check (encProd encSteinerTree encEdgeList) encBool := by
  have ht := computableInPolyTime_treeVertices
  have hd := ComputableInPolyTime.dedup ht
  unfold check
  fun_prop

/-! ### The check is correct -/

private theorem mem_candidates {x : SteinerTreeInstance} {p : ℕ × ℕ} (hp : p ∈ candidates x) :
    p.1 ≤ p.2 := by
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hp
  exact orderedPair_le _ _

/-- On pairs written in increasing order, the edge determines the pair. -/
private theorem mk_injOn {S : Set (ℕ × ℕ)} (hS : ∀ p ∈ S, p.1 ≤ p.2) :
    S.InjOn fun p : ℕ × ℕ => s(p.1, p.2) := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
  have h1 := hS _ hab
  have h2 := hS _ hcd
  simp only [Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · simp only at h1 h2
    have : a = b := le_antisymm h1 h2
    subst this
    rfl

private theorem card_treeEdges {S : Finset (ℕ × ℕ)} (hS : ∀ p ∈ S, p.1 ≤ p.2) :
    (treeEdges S).card = S.card :=
  Finset.card_image_of_injOn (mk_injOn fun p hp => hS p hp)

private theorem mem_edgeSet_iff {x : SteinerTreeInstance} {p : ℕ × ℕ} :
    s(p.1, p.2) ∈ x.graph.toGraph.toSimpleGraph.edgeSet ↔
      p.1 ≠ p.2 ∧ ((p.1, p.2) ∈ x.graph.toGraph.edges ∨ (p.2, p.1) ∈ x.graph.toGraph.edges) :=
  (mem_edgeSet _).trans Graph.toSimpleGraph_adj

private theorem pairGraph_eq (S : List (ℕ × ℕ)) :
    pairGraph {p | p ∈ S} = fromEdgeSet (↑(treeEdges S.toFinset) : Set (Sym2 ℕ)) := by
  simp only [pairGraph, treeEdges, Finset.coe_image, List.coe_toFinset]

private theorem mem_treeVerts_of_mem {x : SteinerTreeInstance} {S : Finset (ℕ × ℕ)}
    {e : Sym2 ℕ} (he : e ∈ treeEdges S) {v : ℕ} (hv : v ∈ e) : v ∈ treeVerts x S := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hp
  unfold treeVerts
  rw [ite_eq_right (fun h => hne h.1)]
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, ?_⟩)
  rcases Sym2.mem_iff.1 hv with rfl | rfl <;> simp

private theorem not_isDiag_of_subset {x : SteinerTreeInstance} {S : Finset (ℕ × ℕ)}
    (h : (↑(treeEdges S) : Set (Sym2 ℕ)) ⊆ x.graph.toGraph.toSimpleGraph.edgeSet) :
    ∀ e ∈ treeEdges S, ¬ e.IsDiag :=
  fun _ he => x.graph.toGraph.toSimpleGraph.not_isDiag_of_mem_edgeSet (h he)

/-- **The check is correct**: on a duplicate-free selection of candidate pairs, the check holds
exactly when the selection is a certificate. -/
private theorem check_iff (x : SteinerTreeInstance) {l : List (ℕ × ℕ)} (hl : l.Nodup)
    (hsub : ∀ p ∈ l, p ∈ candidates x) : check (x, l) = true ↔ IsCertificate x l.toFinset := by
  classical
  have hle : ∀ p ∈ l.toFinset, p.1 ≤ p.2 :=
    fun p hp => mem_candidates (hsub p (List.mem_toFinset.1 hp))
  have hU := toFinset_treeVertices x l
  have hE : ∀ e ∈ treeEdges l.toFinset, ∀ v ∈ e, v ∈ treeVerts x l.toFinset :=
    fun e he v hv => mem_treeVerts_of_mem he hv
  have hedges : (∀ p ∈ l, p.1 ≠ p.2 ∧
      ((p.1, p.2) ∈ x.graph.toGraph.edges ∨ (p.2, p.1) ∈ x.graph.toGraph.edges)) ↔
      (↑(treeEdges l.toFinset) : Set (Sym2 ℕ)) ⊆ x.graph.toGraph.toSimpleGraph.edgeSet := by
    simp only [treeEdges, Finset.coe_image, List.coe_toFinset, Set.image_subset_iff]
    exact forall₂_congr fun p _ => mem_edgeSet_iff.symm
  have hweight : (l.map fun p => x.graph.pairWeight p.1 p.2).sum =
      ∑ e ∈ treeEdges l.toFinset, x.graph.symWeight e := by
    rw [treeEdges, Finset.sum_image (mk_injOn fun p hp => hle p hp), ← List.sum_toFinset _ hl]
    simp only [WeightedGraph.symWeight_mk]
  have hcount : (l.length + 1 = (treeVertices x l).dedup.length) ↔
      (treeEdges l.toFinset).card + 1 = (treeVerts x l.toFinset).card := by
    rw [card_treeEdges hle, List.toFinset_card_of_nodup hl, ← hU, List.card_toFinset]
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.contains_iff_mem, mem_reachable_iff, pairGraph_eq, ne_eq]
  rw [hweight, hcount]
  unfold IsCertificate
  constructor
  · rintro ⟨⟨⟨hed, hvr⟩, hc⟩, hw⟩
    have hsubE := hedges.1 hed
    refine ⟨fun v hv => (hvr v (by rwa [← hU, List.mem_toFinset] at hv)).1, hsubE,
      (isTreeOn_iff (not_isDiag_of_subset hsubE)).2 ⟨hE, ?_, fun u hu v hv => ?_, hc⟩, hw⟩
    · exact Finset.card_pos.1 (by omega)
    · have hu' := (hvr u (by rwa [← hU, List.mem_toFinset] at hu)).2
      have hv' := (hvr v (by rwa [← hU, List.mem_toFinset] at hv)).2
      exact hu'.symm.trans hv'
  · rintro ⟨hdecl, hsubE, hT, hw⟩
    obtain ⟨-, hne, hr, hc⟩ := (isTreeOn_iff (not_isDiag_of_subset hsubE)).1 hT
    have hhead : (treeVertices x l).headD 0 ∈ treeVerts x l.toFinset := by
      obtain ⟨u, hu⟩ := hne
      rw [← hU, List.mem_toFinset] at hu
      obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu)
      rw [← hU, List.mem_toFinset, ht]
      exact List.mem_cons_self ..
    refine ⟨⟨⟨hedges.2 hsubE, fun v hv => ⟨hdecl v ?_, hr _ hhead v ?_⟩⟩, hc⟩, hw⟩ <;>
      rwa [← hU, List.mem_toFinset]

/-! ### Membership in `NP` -/

private def norm (e : Sym2 ℕ) : ℕ × ℕ := Sym2.lift ⟨orderedPair, orderedPair_comm⟩ e

private theorem mk_norm (e : Sym2 ℕ) : s((norm e).1, (norm e).2) = e := by
  induction e using Sym2.ind with
  | _ a b => exact mk_orderedPair a b

private theorem norm_mem_candidates {x : SteinerTreeInstance} {e : Sym2 ℕ}
    (he : e ∈ x.graph.toGraph.toSimpleGraph.edgeSet) : norm e ∈ candidates x := by
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨-, h | h⟩ := Graph.toSimpleGraph_adj.1 ((mem_edgeSet _).1 he)
    · obtain ⟨w, hw, hwe⟩ := List.mem_map.1 h
      refine List.mem_map.2 ⟨w, hw, ?_⟩
      simp only [Prod.mk.injEq] at hwe
      simp only [norm, Sym2.lift_mk, hwe.1, hwe.2]
    · obtain ⟨w, hw, hwe⟩ := List.mem_map.1 h
      refine List.mem_map.2 ⟨w, hw, ?_⟩
      simp only [Prod.mk.injEq] at hwe
      simp only [norm, Sym2.lift_mk, hwe.1, hwe.2]
      exact orderedPair_comm _ _

/-- The problem is the set of instances with a certificate among the candidates. -/
private theorem steinerTree_eq :
    SteinerTree = {x | ∃ S : Finset (ℕ × ℕ), (∀ p ∈ S, p ∈ candidates x) ∧ IsCertificate x S} := by
  classical
  ext x
  constructor
  · rintro ⟨U, E, hdecl, hsubE, hT, hterm, hw⟩
    set S := E.image norm
    have hES : treeEdges S = E := by
      ext e
      simp only [treeEdges, S, Finset.mem_image]
      constructor
      · rintro ⟨p, ⟨e', he', rfl⟩, rfl⟩
        rwa [mk_norm]
      · intro he
        exact ⟨norm e, ⟨e, he, rfl⟩, mk_norm e⟩
    have hSc : ∀ p ∈ S, p ∈ candidates x := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
      exact norm_mem_candidates (hsubE he)
    refine ⟨S, hSc, ?_⟩
    have hdiag := not_isDiag_of_subset (S := S) (x := x) (hES ▸ hsubE)
    rw [hES] at hdiag
    obtain ⟨hEU, hne, hr, hc⟩ := (isTreeOn_iff hdiag).1 hT
    by_cases hspecial : S = ∅ ∧ x.terminals = []
    · -- No edge and no terminal: the tree of the certificate is the first declared vertex.
      have hE0 : E = ∅ := by rw [← hES, hspecial.1]; rfl
      obtain ⟨u, hu⟩ := hne
      obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (hdecl u hu))
      have hV : treeVerts x S = {a} := by
        simp only [treeVerts, ite_eq_left hspecial, ht, List.take_succ_cons, List.take_zero,
          List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      unfold IsCertificate
      rw [hV, hES, hE0]
      refine ⟨fun v hv => ?_, by simp, (isTreeOn_iff (by simp)).2 ⟨by simp, ⟨a, by simp⟩,
        fun u hu v hv => ?_, by simp⟩, ?_⟩
      · rw [Finset.mem_singleton.1 hv, ht]
        exact List.mem_cons_self ..
      · rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv]
      · simpa [hE0] using hw
    · have hV : treeVerts x S = U := by
        rw [treeVerts, ite_eq_right hspecial]
        ext v
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_biUnion, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (hv | ⟨p, hp, hv⟩)
          · exact hterm v hv
          · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
            refine hEU e he v ?_
            rw [← mk_norm e]
            rcases hv with rfl | rfl <;> simp
        · intro hv
          by_cases hcard : U.card = 1
          · -- A single vertex: there is no edge, so some terminal is that vertex.
            have hE0 : E = ∅ := Finset.card_eq_zero.1 (by omega)
            have hS0 : S = ∅ := by simp [S, hE0]
            have ht : x.terminals ≠ [] := fun h => hspecial ⟨hS0, h⟩
            obtain ⟨t, htm⟩ := List.exists_mem_of_ne_nil _ ht
            obtain ⟨w, hw'⟩ := Finset.card_eq_one.1 hcard
            have htw : t = w := Finset.mem_singleton.1 (hw' ▸ hterm t htm)
            have hvw : v = w := Finset.mem_singleton.1 (hw' ▸ hv)
            exact Or.inl (hvw ▸ htw ▸ htm)
          · obtain ⟨w, hw', hwv⟩ : ∃ w ∈ U, w ≠ v := by
              by_contra hno
              push Not at hno
              have : U ⊆ {v} := fun w hw' => Finset.mem_singleton.2 (hno w hw')
              have := Finset.card_le_card this
              have := Finset.card_pos.2 hne
              simp at *
              omega
            obtain ⟨e, he, hve⟩ := exists_mem_of_isTreeOn hT hv hw' hwv.symm
            refine Or.inr ⟨norm e, Finset.mem_image.2 ⟨e, he, rfl⟩, ?_⟩
            rw [← mk_norm e] at hve
            rcases Sym2.mem_iff.1 hve with h | h
            · exact Or.inl h
            · exact Or.inr h
      unfold IsCertificate
      rw [hV, hES]
      exact ⟨hdecl, hsubE, hT, hw⟩
  · rintro ⟨S, -, hdecl, hsubE, hT, hw⟩
    refine ⟨treeVerts x S, treeEdges S, hdecl, hsubE, hT, fun t ht => ?_, hw⟩
    unfold treeVerts
    rw [ite_eq_right (fun h => by simp [h.2] at ht)]
    exact Finset.mem_union_left _ (List.mem_toFinset.2 ht)

/-- **`SteinerTree` is in `NP`**: a certificate selects the edges of the tree among the listed
edges (`mem_NP_of_subsetWitness`), and the check tests the edges, the weight, connectivity by the
reachability passes and the count `|E| + 1 = |U|`. -/
theorem mem_NP : SteinerTree ∈ NP encSteinerTree := by
  have hvs : ComputableInPolyTime candidates encSteinerTree encEdgeList := by
    unfold candidates orderedPair
    fun_prop
  rw [steinerTree_eq]
  exact mem_NP_of_subsetWitness (encγ := encProd encNat encNat) (vs := candidates)
    (P := IsCertificate) hvs computableInPolyTime_check fun x l hl hsub => check_iff x hl hsub

end SteinerTree

end Cslib.Complexity
