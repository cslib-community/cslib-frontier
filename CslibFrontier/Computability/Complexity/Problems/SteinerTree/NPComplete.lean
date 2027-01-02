/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SteinerTree
public import CslibFrontier.Computability.Complexity.Problems.SetCover.NPComplete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Steiner tree is NP-complete

`SteinerTree` (`Cslib.Complexity.SteinerTree`) is `NP`-hard by a reduction from `SetCover`, with
unit weights and the bound in binary. With membership (`Cslib.Complexity.SteinerTree.mem_NP`) this
proves that Karp's `STEINER TREE` is `NP`-complete [Karp1972, problem 16]. Karp reduces from
`EXACT COVER` on the same graph, with weight `|Sⱼ|` on the edge from the root to `Sⱼ`, weight `0`
on the other edges and bound the number of elements (p. 99); that reduction is not formalized.

## The reduction

A set cover instance with `m` sets `S₀, …, S_{m-1}` and a ground list `g₀, …, g_{r-1}` becomes the
graph on the vertices `0, …, m + r` with a root `0`, a vertex `i + 1` for each set `S_i`, and a
vertex `m + 1 + p` for each ground *position* `p` (`Cslib.Complexity.SteinerTree.ofSetCover`).
Each edge weighs `1`: the root is joined to every set vertex, and the set vertex `i + 1` to the
position vertex `m + 1 + p` when `g_p ∈ S_i`. The terminals are the root and the position
vertices, and the bound is `r + budget`. No two listed edges join the same two vertices, so every
edge has weight `1` and the weight of a tree is its number of edges.

A cover `C` of at most `budget` sets gives the tree with the edges from the root to the sets of
`C`, and one edge from a set of `C` containing each position to that position: `|C| + r` edges on
`1 + |C| + r` vertices, connected through the root. In the other direction, in a tree containing
the terminals each position vertex is an endpoint of an edge, which joins it to a set containing
the position; those sets are in the tree and cover the ground list. The tree has the root, the `r`
position vertices and the vertices of those sets, so it has at least `|C| + r` edges, which bounds
the number of sets by `budget`.

## Main definitions

* `Cslib.Complexity.SteinerTree.ofSetCover`: the reduction.

## Main results

* `Cslib.Complexity.SteinerTree.ofSetCover_mem_iff`,
  `Cslib.Complexity.SteinerTree.computableInPolyTime_ofSetCover`,
  `Cslib.Complexity.polyTimeReducible_SetCover_SteinerTree`: the reduction is correct and
  polynomial-time.
* `Cslib.Complexity.SteinerTree_npHard`, `Cslib.Complexity.SteinerTree_npComplete`:
  `SteinerTree` is `NP`-complete.

## References

* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972], problem 16 of the Main
  Theorem (p. 95) and `EXACT COVER ∝ STEINER TREE` (p. 99).
* [M. R. Garey and D. S. Johnson, *Computers and Intractability*][GareyJohnson1979], Problem ND12.
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime SimpleGraph

namespace SteinerTree

/-! ### The reduction from set cover -/

/-- The edges from the root `0` to the set vertices `i + 1`, `i < m`. -/
def rootEdges (m : ℕ) : List WeightedEdge := (List.range m).map fun i => ⟨0, i + 1, 1⟩

/-- The edges from the set vertex `i + 1` to the element vertices `m + 1 + p` of the positions
`p` of the ground list whose element belongs to the `i`-th set. -/
def memberEdges (x : SetCoverInstance) : List WeightedEdge :=
  (List.range x.system.sets.length).flatMap fun i =>
    ((List.range x.system.ground.length).filter fun p =>
      decide (x.system.ground.getD p 0 ∈ x.system.sets.getD i [])).map fun p =>
        ⟨i + 1, x.system.sets.length + 1 + p, 1⟩

/-- The element vertices `m + 1 + p` of the ground positions `p < r`. -/
def elementVertices (x : SetCoverInstance) : List ℕ :=
  (List.range x.system.ground.length).map fun p => x.system.sets.length + 1 + p

/-- The Steiner tree instance of a set cover instance with `m` sets and `r` ground positions: the
vertices are `0, …, m + r`, the root is `0`, the `i`-th set is the vertex `i + 1`, and the `p`-th
ground position is the vertex `m + 1 + p`. All edges weigh `1`, the terminals are the root and the
element vertices, and the bound is `r + budget`. -/
def ofSetCover (x : SetCoverInstance) : SteinerTreeInstance where
  graph := ⟨0 :: ((List.range x.system.sets.length).map (· + 1) ++ elementVertices x),
    rootEdges x.system.sets.length ++ memberEdges x⟩
  terminals := 0 :: elementVertices x
  bound := ((x.system.ground.length + x.budget : ℕ) : ℤ)

private theorem computableInPolyTime_elementVertices :
    ComputableInPolyTime elementVertices encSetCover (encList encNat) := by
  unfold elementVertices
  fun_prop

private theorem computableInPolyTime_rootEdges :
    ComputableInPolyTime (fun x : SetCoverInstance => rootEdges x.system.sets.length) encSetCover
      (encList encWeightedEdge) := by
  unfold rootEdges
  fun_prop

private theorem computableInPolyTime_memberEdges :
    ComputableInPolyTime memberEdges encSetCover (encList encWeightedEdge) := by
  unfold memberEdges
  fun_prop

/-- The reduction is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_ofSetCover :
    ComputableInPolyTime ofSetCover encSetCover encSteinerTree := by
  have hb : ComputableInPolyTime (fun x : SetCoverInstance =>
      ((x.system.ground.length + x.budget : ℕ) : ℤ)) encSetCover encIntBin :=
    intBin_natCast.comp (by fun_prop)
  have he := computableInPolyTime_elementVertices
  have hr := computableInPolyTime_rootEdges
  have hm := computableInPolyTime_memberEdges
  have hv : ComputableInPolyTime (fun x : SetCoverInstance =>
      0 :: ((List.range x.system.sets.length).map (· + 1) ++ elementVertices x))
      encSetCover (encList encNat) := by fun_prop
  have hE : ComputableInPolyTime (fun x : SetCoverInstance =>
      rootEdges x.system.sets.length ++ memberEdges x) encSetCover (encList encWeightedEdge) := by
    fun_prop
  have hG : ComputableInPolyTime (fun x : SetCoverInstance =>
      (⟨0 :: ((List.range x.system.sets.length).map (· + 1) ++ elementVertices x),
        rootEdges x.system.sets.length ++ memberEdges x⟩ : WeightedGraph))
      encSetCover encWeightedGraph := encWeightedGraph_mk_polyTime hv hE
  have ht : ComputableInPolyTime (fun x : SetCoverInstance => 0 :: elementVertices x)
      encSetCover (encList encNat) := by fun_prop
  exact encSteinerTree_mk_polyTime hG ht hb

section Correctness

variable {x : SetCoverInstance}

theorem mem_edges_ofSetCover {e : WeightedEdge} :
    e ∈ (ofSetCover x).graph.edges ↔
      (∃ i < x.system.sets.length, e = ⟨0, i + 1, 1⟩) ∨
      ∃ i < x.system.sets.length, ∃ p < x.system.ground.length,
        x.system.ground.getD p 0 ∈ x.system.sets.getD i [] ∧
          e = ⟨i + 1, x.system.sets.length + 1 + p, 1⟩ := by
  simp only [ofSetCover, rootEdges, memberEdges, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, p, ⟨hp, hmem⟩, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, p, hp, hmem, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, p, hp, hmem, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, p, ⟨hp, hmem⟩, rfl⟩

theorem mem_terminals_ofSetCover {t : ℕ} :
    t ∈ (ofSetCover x).terminals ↔
      t = 0 ∨ ∃ p < x.system.ground.length, t = x.system.sets.length + 1 + p := by
  simp only [ofSetCover, elementVertices, List.mem_cons, List.mem_map, List.mem_range]
  constructor
  · rintro (h | ⟨p, hp, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, rfl⟩
  · rintro (h | ⟨p, hp, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, hp, rfl⟩

/-- The edges of the graph: each is a root edge or a member edge. -/
theorem mem_edgeSet_ofSetCover {a b : ℕ} :
    s(a, b) ∈ (ofSetCover x).graph.toGraph.toSimpleGraph.edgeSet ↔
      ∃ e ∈ (ofSetCover x).graph.edges, s(e.u, e.v) = s(a, b) := by
  rw [mem_edgeSet, Graph.toSimpleGraph_adj]
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨-, ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩⟩
    · exact ⟨e, he, rfl⟩
    · exact ⟨e, he, Sym2.eq_swap⟩
  · rintro ⟨e, he, h⟩
    have hne : e.u ≠ e.v := by
      rcases mem_edges_ofSetCover.1 he with ⟨i, -, rfl⟩ | ⟨i, hi, p, -, -, rfl⟩ <;>
        (dsimp only; omega)
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, Or.inl ⟨e, he, rfl, rfl⟩⟩
    · exact ⟨hne.symm, Or.inr ⟨e, he, rfl, rfl⟩⟩

/-- No two listed edges join the same two vertices. -/
theorem nodup_map_edges_ofSetCover :
    ((ofSetCover x).graph.edges.map fun e => s(e.u, e.v)).Nodup := by
  simp only [ofSetCover, rootEdges, memberEdges, List.map_append, List.map_map, List.map_flatMap]
  refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
  · refine List.Nodup.map (fun i j h => ?_) List.nodup_range
    simp only [Function.comp_apply, Sym2.eq_iff] at h
    omega
  · refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · refine List.Nodup.map_on (fun p _ q _ h => ?_) (List.nodup_range.filter _)
      simp only [Function.comp_apply, Sym2.eq_iff] at h
      omega
    · refine List.nodup_range.pairwise_of_forall_ne fun i hi j hj hij => ?_
      have hi' := List.mem_range.1 hi
      have hj' := List.mem_range.1 hj
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro e he he'
      simp only [List.mem_map, List.mem_filter, List.mem_range, Function.comp_apply] at he he'
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := he
      obtain ⟨q, ⟨hq, -⟩, h⟩ := he'
      simp only [Sym2.eq_iff] at h
      omega
  · intro e he e' he' h
    subst h
    simp only [List.mem_map, List.mem_range, Function.comp_apply, List.mem_flatMap,
      List.mem_filter] at he he'
    obtain ⟨i, -, rfl⟩ := he
    obtain ⟨j, -, p, -, h⟩ := he'
    simp only [Sym2.eq_iff] at h
    omega

/-- **Every edge weighs `1`**: it is listed exactly once, with weight `1`. -/
theorem symWeight_ofSetCover {e : Sym2 ℕ}
    (he : e ∈ (ofSetCover x).graph.toGraph.toSimpleGraph.edgeSet) :
    (ofSetCover x).graph.symWeight e = 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := (mem_edgeSet _).1 he |>.ne
    obtain ⟨e₀, he₀, h₀⟩ := mem_edgeSet_ofSetCover.1 he
    set L := (ofSetCover x).graph.edges
    set F := L.filter fun e => decide ((e.u = a ∧ e.v = b) ∨ (e.u = b ∧ e.v = a))
    have hmatch : ∀ e ∈ F, s(e.u, e.v) = s(a, b) := fun e hef => by
      have := (List.mem_filter.1 hef).2
      simp only [decide_eq_true_eq] at this
      exact Sym2.eq_iff.2 this
    have hone : ∀ e ∈ F, e.weight = 1 := fun e hef => by
      rcases mem_edges_ofSetCover.1 (List.mem_filter.1 hef).1 with
        ⟨i, -, rfl⟩ | ⟨i, -, p, -, -, rfl⟩ <;> rfl
    have hnd : (F.map fun e => s(e.u, e.v)).Nodup :=
      (nodup_map_edges_ofSetCover (x := x)).sublist ((List.filter_sublist).map _)
    have hle : F.length ≤ 1 := by
      have hrep : F.map (fun e => s(e.u, e.v)) = List.replicate F.length s(a, b) := by
        rw [List.eq_replicate_iff]
        exact ⟨List.length_map _, fun z hz => by
          obtain ⟨e, hef, rfl⟩ := List.mem_map.1 hz
          exact hmatch e hef⟩
      rw [hrep, List.nodup_replicate] at hnd
      omega
    have hpos : 0 < F.length := by
      refine List.length_pos_of_mem (a := e₀) (List.mem_filter.2 ⟨he₀, ?_⟩)
      simp only [decide_eq_true_eq]
      exact Sym2.eq_iff.1 h₀
    have hsum : (F.map WeightedEdge.weight).sum = F.length := by
      rw [List.map_congr_left hone, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]
    simp only [WeightedGraph.symWeight_mk, WeightedGraph.pairWeight, hab, ↓reduceIte]
    change (F.map WeightedEdge.weight).sum = 1
    rw [hsum]
    omega

/-- A set of edges of the graph weighs its number of edges. -/
theorem sum_symWeight_eq_card {E : Finset (Sym2 ℕ)}
    (hE : (↑E : Set (Sym2 ℕ)) ⊆ (ofSetCover x).graph.toGraph.toSimpleGraph.edgeSet) :
    ∑ e ∈ E, (ofSetCover x).graph.symWeight e = E.card := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_congr rfl fun e he => by rw [symWeight_ofSetCover (hE he)]; rfl

/-- **From a cover to a Steiner tree**: the edges from the root to the chosen sets, and one edge
from a chosen set containing each ground position to that position, form a tree on the root, the
chosen sets and the positions, with `|C| + r ≤ r + budget` edges. -/
theorem mem_SteinerTree_of_mem_SetCover (h : x ∈ SetCover) : ofSetCover x ∈ SteinerTree := by
  classical
  obtain ⟨C, hC, hcard⟩ := h
  have hex : ∀ p : Fin x.system.ground.length, ∃ i : Fin x.system.sets.length, i ∈ C ∧
      x.system.ground[p] ∈ x.system.sets[i] :=
    fun p => hC _ (List.getElem_mem p.isLt)
  choose c hcC hcmem using hex
  let E₁ : Finset (Sym2 ℕ) := C.image fun i => s(0, i.val + 1)
  let E₂ : Finset (Sym2 ℕ) := Finset.univ.image fun p : Fin x.system.ground.length =>
    s((c p).val + 1, x.system.sets.length + 1 + p.val)
  let E : Finset (Sym2 ℕ) := E₁ ∪ E₂
  let B : Finset ℕ := C.image fun i => i.val + 1
  let A : Finset ℕ :=
    (Finset.range x.system.ground.length).image fun p => x.system.sets.length + 1 + p
  let U : Finset ℕ := insert 0 (B ∪ A)
  have hedge₁ (i : Fin x.system.sets.length) :
      s(0, i.val + 1) ∈ (ofSetCover x).graph.toGraph.toSimpleGraph.edgeSet :=
    mem_edgeSet_ofSetCover.2 ⟨_, mem_edges_ofSetCover.2 (Or.inl ⟨i.val, i.isLt, rfl⟩), rfl⟩
  have hedge₂ (p : Fin x.system.ground.length) :
      s((c p).val + 1, x.system.sets.length + 1 + p.val) ∈
        (ofSetCover x).graph.toGraph.toSimpleGraph.edgeSet := by
    refine mem_edgeSet_ofSetCover.2 ⟨_, mem_edges_ofSetCover.2
      (Or.inr ⟨(c p).val, (c p).isLt, p.val, p.isLt, ?_, rfl⟩), rfl⟩
    rw [List.getD_eq_getElem _ _ (c p).isLt, List.getD_eq_getElem _ _ p.isLt]
    simpa only [Fin.getElem_fin] using hcmem p
  have hsubE : (↑E : Set (Sym2 ℕ)) ⊆ (ofSetCover x).graph.toGraph.toSimpleGraph.edgeSet := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
      exact hedge₁ i
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
      exact hedge₂ p
  have hdiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he =>
    (ofSetCover x).graph.toGraph.toSimpleGraph.not_isDiag_of_mem_edgeSet (hsubE he)
  have hEU : ∀ e ∈ E, ∀ v ∈ e, v ∈ U := by
    intro e he v hv
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 he
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hcC p)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨p.val, Finset.mem_range.2 p.isLt, rfl⟩))
  -- Every vertex of `U` is reached from the root.
  have hadj₁ (i : Fin x.system.sets.length) (hi : i ∈ C) :
      (fromEdgeSet (↑E : Set (Sym2 ℕ))).Adj 0 (i.val + 1) :=
    (fromEdgeSet_adj _).2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), by omega⟩
  have hadj₂ (p : Fin x.system.ground.length) :
      (fromEdgeSet (↑E : Set (Sym2 ℕ))).Adj ((c p).val + 1) (x.system.sets.length + 1 + p.val) :=
    (fromEdgeSet_adj _).2 ⟨Finset.mem_union_right _
      (Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩), by have := (c p).isLt; omega⟩
  have hroot : ∀ v ∈ U, (fromEdgeSet (↑E : Set (Sym2 ℕ))).Reachable 0 v := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact Reachable.refl _
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      exact (hadj₁ i hi).reachable
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      let q : Fin x.system.ground.length := ⟨p, Finset.mem_range.1 hp⟩
      exact (hadj₁ (c q) (hcC q)).reachable.trans (hadj₂ q).reachable
  -- Counting edges and vertices.
  have hE₁ : E₁.card = C.card :=
    Finset.card_image_of_injective _ fun i j h => Fin.ext (by simp at h; omega)
  have hE₂ : E₂.card = x.system.ground.length := by
    rw [Finset.card_image_of_injective _ fun p q h => Fin.ext (by
      simp only [Sym2.eq_iff] at h
      have := (c p).isLt
      have := (c q).isLt
      omega), Finset.card_univ, Fintype.card_fin]
  have hdisjE : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he₁
    obtain ⟨p, -, h⟩ := Finset.mem_image.1 he₂
    simp only [Sym2.eq_iff] at h
    omega
  have hEcard : E.card = C.card + x.system.ground.length := by
    rw [Finset.card_union_of_disjoint hdisjE, hE₁, hE₂]
  have hB : B.card = C.card :=
    Finset.card_image_of_injective _ fun i j h => Fin.ext (by simpa using h)
  have hA : A.card = x.system.ground.length := by
    rw [Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_range]
  have hdisj : Disjoint B A := by
    rw [Finset.disjoint_left]
    intro v hvB hvA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvB
    obtain ⟨p, -, h⟩ := Finset.mem_image.1 hvA
    have := i.isLt
    omega
  have h0 : 0 ∉ B ∪ A := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨i, -, h⟩ := Finset.mem_image.1 h
      omega
    · obtain ⟨p, -, h⟩ := Finset.mem_image.1 h
      omega
  have hUcard : U.card = C.card + x.system.ground.length + 1 := by
    rw [Finset.card_insert_of_notMem h0, Finset.card_union_of_disjoint hdisj, hA, hB]
  refine ⟨U, E, fun v hv => ?_, hsubE, (isTreeOn_iff hdiag).2 ⟨hEU, ⟨0, Finset.mem_insert_self _ _⟩,
    fun u hu v hv => (hroot u hu).symm.trans (hroot v hv), by omega⟩, fun t ht => ?_, ?_⟩
  · simp only [ofSetCover, elementVertices, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_range]
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact Or.inl rfl
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact Or.inr (Or.inl ⟨i.val, i.isLt, rfl⟩)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      exact Or.inr (Or.inr ⟨p, Finset.mem_range.1 hp, rfl⟩)
  · rcases mem_terminals_ofSetCover.1 ht with rfl | ⟨p, hp, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨p, Finset.mem_range.2 hp, rfl⟩))
  · rw [sum_symWeight_eq_card hsubE, hEcard]
    simp only [ofSetCover]
    push_cast
    have : (C.card : ℤ) ≤ x.budget := by exact_mod_cast hcard
    omega

/-- The element vertex of a ground position lies only on edges to the set vertices of the sets
that contain the position. -/
theorem exists_set_of_mem {e : Sym2 ℕ}
    (he : e ∈ (ofSetCover x).graph.toGraph.toSimpleGraph.edgeSet) {p : ℕ}
    (hp : x.system.sets.length + 1 + p ∈ e) :
    ∃ i < x.system.sets.length, e = s(i + 1, x.system.sets.length + 1 + p) ∧
      x.system.ground.getD p 0 ∈ x.system.sets.getD i [] := by
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨e₀, he₀, h⟩ := mem_edgeSet_ofSetCover.1 he
    rw [← h] at hp ⊢
    rcases mem_edges_ofSetCover.1 he₀ with ⟨i, hi, rfl⟩ | ⟨i, hi, q, hq, hmem, rfl⟩
    · rcases Sym2.mem_iff.1 hp with h | h <;> dsimp only at h <;> omega
    · rcases Sym2.mem_iff.1 hp with h | h
      · dsimp only at h
        omega
      · dsimp only at h
        have hqp : q = p := by omega
        subst hqp
        exact ⟨i, hi, rfl, hmem⟩

/-- **From a Steiner tree to a cover**: the sets whose vertices are in the tree cover every
position, and the tree has the root, the `r` positions and those sets, so at least
`|cover| + r` edges. -/
theorem mem_SetCover_of_mem_SteinerTree (h : ofSetCover x ∈ SteinerTree) : x ∈ SetCover := by
  classical
  obtain ⟨U, E, -, hsubE, hT, hterm, hw⟩ := h
  have hdiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he =>
    (ofSetCover x).graph.toGraph.toSimpleGraph.not_isDiag_of_mem_edgeSet (hsubE he)
  obtain ⟨hEU, -, -, hc⟩ := (isTreeOn_iff hdiag).1 hT
  have hEcard : E.card ≤ x.system.ground.length + x.budget := by
    rw [sum_symWeight_eq_card hsubE] at hw
    simp only [ofSetCover] at hw
    exact_mod_cast hw
  have h0 : 0 ∈ U := hterm 0 (mem_terminals_ofSetCover.2 (Or.inl rfl))
  have hpos : ∀ p < x.system.ground.length, x.system.sets.length + 1 + p ∈ U := fun p hp =>
    hterm _ (mem_terminals_ofSetCover.2 (Or.inr ⟨p, hp, rfl⟩))
  let C : Finset (Fin x.system.sets.length) := Finset.univ.filter fun i => i.val + 1 ∈ U
  have hcover : x.system.IsCover C := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.1 hu
    obtain ⟨e, he, hpe⟩ := exists_mem_of_isTreeOn hT (hpos p hp) h0 (by omega)
    obtain ⟨i, hi, rfl, hmem⟩ := exists_set_of_mem (hsubE he) hpe
    refine ⟨⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hEU _ he _ (Sym2.mem_mk_left _ _)⟩,
      ?_⟩
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hi] at hmem
    simpa only [Fin.getElem_fin] using hmem
  let A : Finset ℕ :=
    (Finset.range x.system.ground.length).image fun p => x.system.sets.length + 1 + p
  let B : Finset ℕ := C.image fun i => i.val + 1
  have hsub : insert 0 (A ∪ B) ⊆ U := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact h0
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      exact hpos p (Finset.mem_range.1 hp)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      exact (Finset.mem_filter.1 hi).2
  have hA : A.card = x.system.ground.length := by
    rw [Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_range]
  have hB : B.card = C.card :=
    Finset.card_image_of_injective _ fun i j h => Fin.ext (by simpa using h)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hvA
    obtain ⟨i, -, h⟩ := Finset.mem_image.1 hvB
    have := i.isLt
    omega
  have hn0 : 0 ∉ A ∪ B := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨p, -, h⟩ := Finset.mem_image.1 h
      omega
    · obtain ⟨i, -, h⟩ := Finset.mem_image.1 h
      omega
  have hcardU : x.system.ground.length + C.card + 1 ≤ U.card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hn0, Finset.card_union_of_disjoint hdisj, hA, hB] at this
    exact this
  exact ⟨C, hcover, by omega⟩

/-- **Correctness of the reduction**: at most `budget` sets cover the ground list exactly when the
graph has a subtree containing the root and the positions with at most `r + budget` edges. -/
theorem ofSetCover_mem_iff (x : SetCoverInstance) : ofSetCover x ∈ SteinerTree ↔ x ∈ SetCover :=
  ⟨mem_SetCover_of_mem_SteinerTree, mem_SteinerTree_of_mem_SetCover⟩

end Correctness

end SteinerTree

/-- `SetCover` reduces to `SteinerTree` in polynomial time via `SteinerTree.ofSetCover`. -/
theorem polyTimeReducible_SetCover_SteinerTree :
    PolyTimeReducible encSetCover encSteinerTree SetCover SteinerTree :=
  ⟨SteinerTree.ofSetCover, SteinerTree.computableInPolyTime_ofSetCover,
    fun x => (SteinerTree.ofSetCover_mem_iff x).symm⟩

/-- `SteinerTree` is `NP`-hard, even with unit weights. -/
theorem SteinerTree_npHard : NPHard encSteinerTree SteinerTree :=
  SetCover_npHard.trans polyTimeReducible_SetCover_SteinerTree

/-- **Karp's `STEINER TREE` is `NP`-complete** [Karp1972, problem 16 of the Main Theorem], with
integer weights and any integer bound, both in binary; see also
[Garey and Johnson, Problem ND12][GareyJohnson1979]. -/
theorem SteinerTree_npComplete : NPComplete encSteinerTree SteinerTree :=
  ⟨SteinerTree.mem_NP, SteinerTree_npHard⟩

end Cslib.Complexity
