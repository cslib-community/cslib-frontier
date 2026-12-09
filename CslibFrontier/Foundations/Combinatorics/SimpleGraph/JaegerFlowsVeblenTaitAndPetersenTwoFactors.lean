/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

/-!
# Jaeger's 4-Flow and 8-Flow Theorems, Veblen, Tait, Petersen's Snark, and 2-Factorizations

This module develops computable finite-multigraph nowhere-zero flow theory and even-regular
factorization without `Real` or `Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
and with all public definitions computable:

1. **Multigraph spanning-tree packing (C. St. J. A. Nash-Williams and W. T. Tutte, 1961):**
   Defines finite edge-indexed multigraphs `FinLoopMultigraph n m` permitting parallel edges and
   self-loops, embeds `SimpleGraph (Fin n)` via `ofSimpleGraphMulti`, characterizes forests by
   acyclicity (`isMultiForest_iff_acyclic`), proves the multigraph Nash-Williams–Tutte
   spanning-tree packing theorem (`nash_williams_tutte_tree_packing_iff`) via Edmonds's matroid
   partitioning, and derives the `2 k`-edge-connected corollary
   (`spanning_trees_of_two_mul_edgeConn`), which powers the doubled-multigraph step in Jaeger's
   `8`-flow theorem.
2. **Veblen's `2`-flow theorem (O. Veblen, 1912), Jaeger's `4`-flow (F. Jaeger, 1976) and
   universal `8`-flow theorems (F. Jaeger, 1979), Tait's equivalence (P. G. Tait, 1880), and
   Petersen's snark (J. Petersen, 1898):**
   Establishes orientation invariance and the bridge obstruction
   (`nowhereZeroFlow_flip_and_not_bridge`), Veblen's even-degree `2`-flow characterization
   (`veblen_two_flow_iff_even_degree`), Jaeger's `4`-flow theorem on `4`-edge-connected
   multigraphs (`jaeger_four_flow_theorem`), Jaeger's universal `8`-flow theorem characterizing
   bridgeless multigraphs (`jaeger_eight_flow_iff_bridgeless`), Tait's loopless cubic `4`-flow
   and `3`-edge-colorability equivalence (`tait_cubic_four_flow_iff_three_edge_colorable`), and
   exact sharpness on the Petersen snark (`petersenSnarkMulti_flow_sharpness`: `3`-edge-connected,
   no `2`-, `3`-, or `4`-flow, not `3`-edge-colorable, explicit `5`-flow `petersenFiveFlow`).
3. **Petersen's `2`-factorization theorem (J. Petersen, 1891):**
   Decomposes every finite `2 r`-regular multigraph (allowing self-loops, parallel edges, and
   disconnected components) into `r` pairwise edge-disjoint spanning `2`-factors via Eulerian
   balanced orientation and Hall's marriage theorem (`petersen_even_regular_two_factorization`).

## Scope and relation to sibling modules

* `CslibFrontier/Foundations/Combinatorics/Multigraph.lean`,
  `CslibFrontier/Foundations/Combinatorics/Multigraph/MinimumSpanningForest.lean`, and
  `CslibFrontier/Foundations/Combinatorics/Multigraph/CutSpace.lean` (`Cslib.Multigraph`)
  represent multigraphs via unoriented `ends : E → Sym2 V`, and
  `CslibFrontier/Foundations/Combinatorics/TuttePolynomialAndStanleyReciprocity.lean` develops
  the Tutte polynomial and `#NZF_H(G)` flow-polynomial counting over `EdgeGraph`. Here, Kirchhoff
  group and integer flows (`IsKirchhoffFlow`, `flipEdgeOrient`) require per-edge reference
  orientations `(tail, head)` that unoriented `Sym2 V` lacks, while `FinLoopMultigraph n m` avoids
  `Quotient` and keeps `MvPolynomial`/`Polynomial` out of the `public import` cone.
* `CslibFrontier/Foundations/Combinatorics/SimpleGraph/BondyChvatalEdmondsGallaiAndRedei.lean`
  covers the cubic `1`-factor half of Petersen (1891) on simple graphs (with Sylvester's `3`-bridge
  sharpness graph), alongside
  `CslibFrontier/Foundations/Combinatorics/SimpleGraph/TutteBerge.lean` (Tutte–Berge matching
  duality) and `CslibFrontier/Foundations/Combinatorics/SimpleGraph/CubicMatching.lean` (`7/8`
  subcubic matching coverage). This module proves the `2 r`-regular multigraph `2`-factorization
  half and Petersen's (1898) snark `5`-flow sharpness.
* `CslibFrontier/Foundations/Combinatorics/SimpleGraph/CubicEdgeColoring.lean`
  (`Cslib.CubicEdgeColoring`) equips simple cubic graphs with a given `3`-edge-coloring
  (`mate : Fin 3 → V → V`) and publicly imports `Real`; here `IsProperMultiEdgeColorable` and
  `tait_cubic_four_flow_iff_three_edge_colorable` characterize existence of `3`-edge-colorings on
  loopless cubic multigraphs (permitting parallel edges) with zero `Real`.

## Main definitions

* `FinLoopMultigraph`, `IsLooplessMulti`, `simpleGraphCanonEdges`, `ofSimpleGraphMulti`:
  computable finite multigraphs with parallel edges and self-loops, plus the canonical embedding
  from `SimpleGraph (Fin n)`.
* `MultiEdgeAdj`, `MultiWalkIn`, `multiReachFrontier`, `MultiEdgeConn`, `multiCompCount`,
  `IsMultiForest`, `IsMultiSpanningTree`: edge-subset reachability (with tabulated BFS frontier
  decidability), component count, forests, and spanning trees.
* `IsFinVertPartition`, `crossMultiEdgeSet`, `crossMultiEdgeCount`, `HasDisjointSpanningTrees`,
  `cutMultiEdgeSet`, `cutMultiEdgeCount`, `IsMultiKEdgeConn`: vertex partitions, cut sizes,
  `c`-edge-connectivity, and disjoint spanning-tree packings.
* `multiVertDegree`, `IsBridgeMultiEdge`, `IsBridgelessMulti`, `IsKirchhoffFlow`,
  `IsNowhereZeroGroupFlow`, `HasNowhereZeroGroupFlow`, `IsNowhereZeroIntFlow`,
  `HasNowhereZeroIntFlow`, `flipEdgeOrient`: multigraph degrees, bridges, Kirchhoff flows,
  nowhere-zero group and integer flows, and edge-orientation flips.
* `IsProperMultiEdgeColorable`, `petersenSnarkMulti`, `petersenFiveFlow`, `IsMultiKFactor`:
  proper edge colorings, the Petersen snark witness with its explicit `5`-flow, and spanning
  `r`-factors.
* Computable `Decidable` instances: `instDecidableIsLooplessMulti`, `instDecidableMultiEdgeAdj`,
  `instDecidableMultiWalkIn`, `instDecidableMultiEdgeConn`, `instDecidableIsMultiForest`,
  `instDecidableIsMultiSpanningTree`, `instDecidableIsFinVertPartition`,
  `instDecidableIsMultiKEdgeConn`, `instDecidableIsBridgeMultiEdge`,
  `instDecidableIsBridgelessMulti`, `instDecidableIsMultiKFactor`.

## Main results

* `ofSimpleGraphMulti_loopless_and_card`: `ofSimpleGraphMulti` is loopless, preserves edge count,
  and reflects adjacency.
* `isMultiForest_iff_acyclic`: `IsMultiForest G F` iff deleting any `e ∈ F` disconnects its
  endpoints.
* `nash_williams_tutte_tree_packing_iff`: multigraph Nash-Williams–Tutte spanning-tree packing
  theorem (`1 ≤ n`).
* `spanning_trees_of_two_mul_edgeConn`: every `2 k`-edge-connected multigraph on `n ≥ 1` vertices
  contains `k` pairwise edge-disjoint spanning trees.
* `nowhereZeroFlow_flip_and_not_bridge`: orientation invariance of group and integer flows, and
  bridgelessness of any multigraph admitting a nowhere-zero group flow.
* `veblen_two_flow_iff_even_degree`: Veblen's characterization of nowhere-zero `2`-flows and
  `ZMod 2`-flows by all-even vertex degrees.
* `jaeger_four_flow_theorem`: Jaeger's `4`-flow theorem on `4`-edge-connected multigraphs.
* `jaeger_eight_flow_iff_bridgeless`: Jaeger's universal `8`-flow theorem characterizing
  bridgeless multigraphs via `(ZMod 2)^3`-flows and integer `8`-flows.
* `tait_cubic_four_flow_iff_three_edge_colorable`: Tait's equivalence between nowhere-zero
  `4`-flows and proper `3`-edge-colorings on loopless cubic multigraphs.
* `petersenSnarkMulti_flow_sharpness`: the Petersen snark is loopless, cubic, `3`-edge-connected,
  bridgeless, admits no `2`-, `3`-, or `4`-flow or `3`-edge-coloring, and admits `petersenFiveFlow`.
* `petersen_even_regular_two_factorization`: Petersen's `2`-factorization of every `2 r`-regular
  multigraph into `r` pairwise edge-disjoint spanning `2`-factors.

## References

* P. G. Tait, *On the colouring of maps*, Proc. Roy. Soc. Edinburgh 10 (1880), 501–503;
  *Note on a theorem in geometry of position*, Trans. Roy. Soc. Edinburgh 29 (1880), 657–660.
* J. Petersen, *Die Theorie der regulären graphs*, Acta Math. 15 (1891), 193–220.
* J. Petersen, *Sur le théorème de Tait*, Interméd. Math. 5 (1898), 225–227.
* O. Veblen, *An application of modular equations in analysis situs*,
  Ann. of Math. (2) 14 (1912–1913), 86–94.
* C. St. J. A. Nash-Williams, *Edge-disjoint spanning trees of finite graphs*,
  J. London Math. Soc. 36 (1961), 445–450.
* W. T. Tutte, *On the problem of decomposing a graph into n connected factors*,
  J. London Math. Soc. 36 (1961), 221–230.
* F. Jaeger, *On nowhere-zero flows in multigraphs*, in Proc. Fifth British Combinatorial Conf.
  (Aberdeen, 1975), Congr. Numer. XV, Utilitas Math., Winnipeg (1976), 373–378.
* F. Jaeger, *Flows and generalized coloring theorems in graphs*,
  J. Combin. Theory Ser. B 26 (1979), no. 2, 205–216.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors

open scoped BigOperators

universe u

/-! ### 1. Computable finite multigraphs, forests, and multigraph spanning-tree packing -/

/-- A finite edge-indexed multigraph on `Fin n` with `m` oriented reference edges, permitting
parallel edges and self-loops. -/
structure FinLoopMultigraph (n m : ℕ) where
  /-- Source vertex of each reference-oriented edge. -/
  tail : Fin m → Fin n
  /-- Target vertex of each reference-oriented edge. -/
  head : Fin m → Fin n
  deriving DecidableEq

/-- Predicate that a multigraph has no self-loops. -/
@[expose] def IsLooplessMulti {n m : ℕ} (G : FinLoopMultigraph n m) : Prop :=
  ∀ e : Fin m, G.tail e ≠ G.head e

instance instDecidableIsLooplessMulti {n m : ℕ} (G : FinLoopMultigraph n m) :
    Decidable (IsLooplessMulti G) :=
  inferInstanceAs (Decidable (∀ e : Fin m, G.tail e ≠ G.head e))

/-- Canonical computable list of ordered pairs `(u, v)` with `u < v` and `G.Adj u v`. -/
@[expose] def simpleGraphCanonEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (u < v ∧ G.Adj u v)).map fun v => (u, v)

/-- Canonical embedding of a `SimpleGraph (Fin n)` as a loopless `FinLoopMultigraph`. -/
@[expose] def ofSimpleGraphMulti {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    FinLoopMultigraph n (simpleGraphCanonEdges G).length where
  tail e := (simpleGraphCanonEdges G)[e.val].fst
  head e := (simpleGraphCanonEdges G)[e.val].snd

private theorem mem_simpleGraphCanonEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {p : Fin n × Fin n} :
    p ∈ simpleGraphCanonEdges G ↔ p.fst < p.snd ∧ G.Adj p.fst p.snd := by
  rcases p with ⟨u, v⟩
  simp only [simpleGraphCanonEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨u', v', ⟨hlt, hadj⟩, rfl, rfl⟩
    exact ⟨hlt, hadj⟩
  · rintro ⟨hlt, hadj⟩
    exact ⟨u, v, ⟨hlt, hadj⟩, rfl, rfl⟩

private theorem nodup_simpleGraphCanonEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (simpleGraphCanonEdges G).Nodup := by
  unfold simpleGraphCanonEdges
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · refine ((List.nodup_finRange n).filter _).map ?_
    intro a b hab
    exact (Prod.mk.inj hab).right
  · refine (List.nodup_finRange n).imp fun {u v} huv => List.disjoint_left.mpr fun p hp1 hp2 => ?_
    rw [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨a, _, rfl⟩
    rcases hp2 with ⟨b, _, hEq⟩
    exact huv (Prod.mk.inj hEq).left.symm

/-- `ofSimpleGraphMulti G` is loopless, has `G.edgeFinset.card` edges, and preserves adjacency. -/
theorem ofSimpleGraphMulti_loopless_and_card {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    IsLooplessMulti (ofSimpleGraphMulti G) ∧
      (simpleGraphCanonEdges G).length = G.edgeFinset.card ∧
      ∀ u v : Fin n, G.Adj u v ↔
        ∃ e : Fin (simpleGraphCanonEdges G).length,
          ((ofSimpleGraphMulti G).tail e = u ∧ (ofSimpleGraphMulti G).head e = v) ∨
            ((ofSimpleGraphMulti G).tail e = v ∧ (ofSimpleGraphMulti G).head e = u) := by
  have hnodup := nodup_simpleGraphCanonEdges G
  refine ⟨?_, ?_, ?_⟩
  · intro e
    have hmem : ((ofSimpleGraphMulti G).tail e, (ofSimpleGraphMulti G).head e) ∈
        simpleGraphCanonEdges G := by
      simpa only [ofSimpleGraphMulti, Prod.mk.eta] using List.getElem_mem e.isLt
    exact ne_of_lt ((mem_simpleGraphCanonEdges G).mp hmem).left
  · rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij (fun p _ => s(p.fst, p.snd)) ?_ ?_ ?_
    · intro p hp
      rw [List.mem_toFinset, mem_simpleGraphCanonEdges] at hp
      rw [SimpleGraph.mem_edgeFinset]
      exact hp.right
    · intro p₁ hp₁ p₂ hp₂ hEq
      rw [List.mem_toFinset, mem_simpleGraphCanonEdges] at hp₁ hp₂
      rcases p₁ with ⟨u₁, v₁⟩
      rcases p₂ with ⟨u₂, v₂⟩
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd (lt_trans hp₁.left hp₂.left) (lt_irrefl _)
    · intro a ha
      rw [SimpleGraph.mem_edgeFinset] at ha
      induction a using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := ha
        have hne : u ≠ v := G.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(u, v), (List.mem_toFinset.mpr ((mem_simpleGraphCanonEdges G).mpr ⟨hlt, hadj⟩)),
            rfl⟩
        · exact ⟨(v, u),
            (List.mem_toFinset.mpr ((mem_simpleGraphCanonEdges G).mpr
              ⟨hgt, (G.adj_comm u v).mp hadj⟩)),
            Sym2.eq_swap⟩
  · intro u v
    constructor
    · intro hadj
      have hne : u ≠ v := G.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : (u, v) ∈ simpleGraphCanonEdges G :=
          (mem_simpleGraphCanonEdges G).mpr ⟨hlt, hadj⟩
        rcases List.getElem_of_mem hmem with ⟨i, hi, hget⟩
        refine ⟨⟨i, hi⟩, Or.inl ?_⟩
        simp only [ofSimpleGraphMulti, hget, and_self]
      · have hmem : (v, u) ∈ simpleGraphCanonEdges G :=
          (mem_simpleGraphCanonEdges G).mpr ⟨hgt, (G.adj_comm u v).mp hadj⟩
        rcases List.getElem_of_mem hmem with ⟨i, hi, hget⟩
        refine ⟨⟨i, hi⟩, Or.inr ?_⟩
        simp only [ofSimpleGraphMulti, hget, and_self]
    · rintro ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
      · have hmem : (u, v) ∈ simpleGraphCanonEdges G := by
          rw [← ht, ← hh]
          simpa only [ofSimpleGraphMulti, Prod.mk.eta] using List.getElem_mem e.isLt
        exact ((mem_simpleGraphCanonEdges G).mp hmem).right
      · have hmem : (v, u) ∈ simpleGraphCanonEdges G := by
          rw [← ht, ← hh]
          simpa only [ofSimpleGraphMulti, Prod.mk.eta] using List.getElem_mem e.isLt
        exact (G.adj_comm v u).mp ((mem_simpleGraphCanonEdges G).mp hmem).right

/-- Undirected adjacency of vertices `u` and `v` using an edge in `F`. -/
@[expose] def MultiEdgeAdj {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (u v : Fin n) : Prop :=
  ∃ e ∈ F, (G.tail e = u ∧ G.head e = v) ∨ (G.tail e = v ∧ G.head e = u)

instance instDecidableMultiEdgeAdj {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (u v : Fin n) : Decidable (MultiEdgeAdj G F u v) :=
  inferInstanceAs (Decidable (∃ e ∈ F, (G.tail e = u ∧ G.head e = v) ∨
    (G.tail e = v ∧ G.head e = u)))

/-- Bounded-length reachability in at most `d` steps using edges from `F`. -/
@[expose] def MultiWalkIn {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) :
    ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | d + 1, u, v =>
      MultiWalkIn G F d u v ∨ ∃ w : Fin n, MultiWalkIn G F d u w ∧ MultiEdgeAdj G F w v

/-- Tabulated `d`-step BFS reachability frontier from vertex set `S` along undirected edges in
`F`, with fixed-point early termination. -/
@[expose] def multiReachFrontier {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) :
    ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, S => S
  | d + 1, S =>
      let S' := S ∪ ((F.filter fun e => G.tail e ∈ S).image G.head ∪
        (F.filter fun e => G.head e ∈ S).image G.tail)
      if S' = S then S else multiReachFrontier G F d S'

private theorem mem_multiReachStep_iff {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (S : Finset (Fin n)) (v : Fin n) :
    v ∈ S ∪ ((F.filter fun e => G.tail e ∈ S).image G.head ∪
      (F.filter fun e => G.head e ∈ S).image G.tail) ↔
      v ∈ S ∨ ∃ w ∈ S, MultiEdgeAdj G F w v := by
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, MultiEdgeAdj]
  constructor
  · rintro (hv | ⟨e, ⟨he, ht⟩, rfl⟩ | ⟨e, ⟨he, hh⟩, rfl⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨G.tail e, ht, e, he, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨G.head e, hh, e, he, Or.inr ⟨rfl, rfl⟩⟩
  · rintro (hv | ⟨w, hw, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl hv
    · exact Or.inr (Or.inl ⟨e, ⟨he, hw⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨e, ⟨he, hw⟩, rfl⟩)

private theorem multiWalkIn_succ_iff_first {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (d : ℕ) (u v : Fin n) :
    MultiWalkIn G F (d + 1) u v ↔
      MultiWalkIn G F d u v ∨ ∃ w : Fin n, MultiEdgeAdj G F u w ∧ MultiWalkIn G F d w v := by
  induction d generalizing u v with
  | zero =>
    constructor
    · rintro (rfl | ⟨w, rfl, hadj⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨v, hadj, rfl⟩
    · rintro (rfl | ⟨w, hadj, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨u, rfl, hadj⟩
  | succ d ih =>
    constructor
    · rintro (h | ⟨x, hx, hxv⟩)
      · exact Or.inl h
      · rcases (ih u x).mp hx with hdx | ⟨w, huw, hwx⟩
        · exact Or.inl (Or.inr ⟨x, hdx, hxv⟩)
        · exact Or.inr ⟨w, huw, Or.inr ⟨x, hwx, hxv⟩⟩
    · rintro (h | ⟨w, huw, hwv⟩)
      · exact Or.inl h
      · rcases hwv with hdw | ⟨x, hwx, hxv⟩
        · exact Or.inl ((ih u v).mpr (Or.inr ⟨w, huw, hdw⟩))
        · exact Or.inr ⟨x, (ih u x).mpr (Or.inr ⟨w, huw, hwx⟩), hxv⟩

private theorem mem_multiReachFrontier_iff {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (d : ℕ) (S : Finset (Fin n)) (v : Fin n) :
    v ∈ multiReachFrontier G F d S ↔ ∃ u ∈ S, MultiWalkIn G F d u v := by
  induction d generalizing S with
  | zero =>
    simp only [multiReachFrontier, MultiWalkIn]
    exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨u, hu, h⟩ => h ▸ hu⟩
  | succ d ih =>
    dsimp only [multiReachFrontier]
    let S' := S ∪ ((F.filter fun e => G.tail e ∈ S).image G.head ∪
      (F.filter fun e => G.head e ∈ S).image G.tail)
    change v ∈ (if S' = S then S else multiReachFrontier G F d S') ↔ _
    by_cases hfix : S' = S
    · simp only [hfix, ↓reduceIte]
      have hclosed : ∀ w ∈ S, ∀ x : Fin n, MultiEdgeAdj G F w x → x ∈ S := by
        intro w hw x hwx
        have hxS' : x ∈ S' := (mem_multiReachStep_iff G F S x).mpr (Or.inr ⟨w, hw, hwx⟩)
        rwa [hfix] at hxS'
      have hwalk : ∀ k : ℕ, ∀ u ∈ S, ∀ x : Fin n, MultiWalkIn G F k u x → x ∈ S := by
        intro k
        induction k with
        | zero => intro u hu x hux; exact hux ▸ hu
        | succ k ihk =>
          intro u hu x hux
          rcases hux with h1 | ⟨w, huw, hwx⟩
          · exact ihk u hu x h1
          · exact hclosed w (ihk u hu w huw) x hwx
      constructor
      · intro hv
        refine ⟨v, hv, ?_⟩
        clear hfix hclosed hwalk ih S'
        induction (d + 1) with
        | zero => rfl
        | succ k ihk => exact Or.inl ihk
      · rintro ⟨u, hu, huv⟩
        exact hwalk (d + 1) u hu v huv
    · simp only [hfix, ↓reduceIte, ih S']
      constructor
      · rintro ⟨w, hw, hwd⟩
        rcases (mem_multiReachStep_iff G F S w).mp hw with hwS | ⟨u, huS, huw⟩
        · exact ⟨w, hwS, Or.inl hwd⟩
        · exact ⟨u, huS, (multiWalkIn_succ_iff_first G F d u v).mpr (Or.inr ⟨w, huw, hwd⟩)⟩
      · rintro ⟨u, huS, huv⟩
        rcases (multiWalkIn_succ_iff_first G F d u v).mp huv with hduv | ⟨w, huw, hwd⟩
        · exact ⟨u, (mem_multiReachStep_iff G F S u).mpr (Or.inl huS), hduv⟩
        · exact ⟨w, (mem_multiReachStep_iff G F S w).mpr (Or.inr ⟨u, huS, huw⟩), hwd⟩

private theorem mem_multiReachFrontier_singleton_iff {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (d : ℕ) (u v : Fin n) :
    v ∈ multiReachFrontier G F d {u} ↔ MultiWalkIn G F d u v := by
  rw [mem_multiReachFrontier_iff]
  simp only [Finset.mem_singleton, exists_eq_left]

instance instDecidableMultiWalkIn {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (d : ℕ) (u v : Fin n) : Decidable (MultiWalkIn G F d u v) :=
  decidable_of_iff (v ∈ multiReachFrontier G F d {u})
    (by exact mem_multiReachFrontier_singleton_iff G F d u v)

/-- Reachability between `u` and `v` in `(Fin n, F)` (stabilized at `n` steps). -/
@[expose] def MultiEdgeConn {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (u v : Fin n) : Prop :=
  MultiWalkIn G F n u v

instance instDecidableMultiEdgeConn {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (u v : Fin n) : Decidable (MultiEdgeConn G F u v) :=
  instDecidableMultiWalkIn G F n u v

/-- Number of connected components of `(Fin n, F)`, counted via minimum-vertex representatives. -/
@[expose] def multiCompCount {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun v => ∀ u : Fin n, MultiEdgeConn G F v u → v ≤ u).card

/-- Predicate that `F` is a forest in `G` (`|F| + c(F) = n`). -/
@[expose] def IsMultiForest {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) : Prop :=
  F.card + multiCompCount G F = n

instance instDecidableIsMultiForest {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) :
    Decidable (IsMultiForest G F) :=
  inferInstanceAs (Decidable (F.card + multiCompCount G F = n))

/-- Predicate that `T` is a spanning tree of `G` (a forest with exactly one component). -/
@[expose] def IsMultiSpanningTree {n m : ℕ} (G : FinLoopMultigraph n m)
    (T : Finset (Fin m)) : Prop :=
  IsMultiForest G T ∧ multiCompCount G T = 1

instance instDecidableIsMultiSpanningTree {n m : ℕ} (G : FinLoopMultigraph n m)
    (T : Finset (Fin m)) : Decidable (IsMultiSpanningTree G T) :=
  inferInstanceAs (Decidable (IsMultiForest G T ∧ multiCompCount G T = 1))

/-! #### Private connectivity, component, forest, and fundamental-circuit lemmas -/

private theorem multiEdgeAdj_symm {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u v : Fin n} (h : MultiEdgeAdj G F u v) : MultiEdgeAdj G F v u := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

private theorem multiEdgeAdj_mono {n m : ℕ} {G : FinLoopMultigraph n m} {F₁ F₂ : Finset (Fin m)}
    (hsub : F₁ ⊆ F₂) {u v : Fin n} (h : MultiEdgeAdj G F₁ u v) : MultiEdgeAdj G F₂ u v := by
  rcases h with ⟨e, he, hend⟩
  exact ⟨e, hsub he, hend⟩

private theorem multiWalkIn_refl {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (d : ℕ) (u : Fin n) : MultiWalkIn G F d u u := by
  induction d with
  | zero => rfl
  | succ d ih => exact Or.inl ih

private theorem multiWalkIn_mono_steps {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {u v : Fin n} (h : MultiWalkIn G F d₁ u v) :
    MultiWalkIn G F d₂ u v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem multiWalkIn_mono_edges {n m : ℕ} {G : FinLoopMultigraph n m}
    {F₁ F₂ : Finset (Fin m)} (hsub : F₁ ⊆ F₂) {d : ℕ} {u v : Fin n}
    (h : MultiWalkIn G F₁ d u v) : MultiWalkIn G F₂ d u v := by
  induction d generalizing v with
  | zero => exact h
  | succ d ih =>
    rcases h with h | ⟨w, hw, hadj⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨w, ih hw, multiEdgeAdj_mono hsub hadj⟩

private theorem multiWalkIn_trans {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {d₁ d₂ : ℕ} {u w v : Fin n} (h₁ : MultiWalkIn G F d₁ u w) (h₂ : MultiWalkIn G F d₂ w v) :
    MultiWalkIn G F (d₁ + d₂) u v := by
  induction d₂ generalizing v with
  | zero =>
    change w = v at h₂
    subst h₂
    simpa only [Nat.add_zero] using h₁
  | succ d₂ ih =>
    rcases h₂ with h₂ | ⟨x, hx, hadj⟩
    · exact Or.inl (ih h₂)
    · exact Or.inr ⟨x, ih hx, hadj⟩

private theorem multiWalkIn_of_adj {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u v : Fin n} (h : MultiEdgeAdj G F u v) : MultiWalkIn G F 1 u v :=
  Or.inr ⟨u, rfl, h⟩

private theorem multiWalkIn_symm {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {d : ℕ} {u v : Fin n} (h : MultiWalkIn G F d u v) : MultiWalkIn G F d v u := by
  induction d generalizing u v with
  | zero => exact h.symm
  | succ d ih =>
    rcases h with h | ⟨w, hw, hadj⟩
    · exact Or.inl (ih h)
    · have h1 : MultiWalkIn G F 1 v w := multiWalkIn_of_adj (multiEdgeAdj_symm hadj)
      have h2 : MultiWalkIn G F (1 + d) v u := multiWalkIn_trans h1 (ih hw)
      simpa only [Nat.add_comm] using h2

private def reachSet {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (d : ℕ) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => MultiWalkIn G F d u v

private theorem reachSet_subset_succ {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (d : ℕ) (u : Fin n) : reachSet G F d u ⊆ reachSet G F (d + 1) u := by
  intro v hv
  simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact Or.inl hv

private theorem reachSet_stable {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    {d : ℕ} {u : Fin n} (heq : reachSet G F d u = reachSet G F (d + 1) u) :
    ∀ k : ℕ, reachSet G F (d + k) u = reachSet G F d u
  | 0 => rfl
  | k + 1 => by
    have ih := reachSet_stable G F heq k
    apply Finset.Subset.antisymm
    · intro v hv
      simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hv' : v ∈ reachSet G F (d + 1) u := by
        simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hv with hv | ⟨w, hw, hadj⟩
        · have hmem : v ∈ reachSet G F (d + k) u :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
          rw [ih] at hmem
          exact Or.inl (Finset.mem_filter.mp hmem).right
        · have hmem : w ∈ reachSet G F (d + k) u :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
          rw [ih] at hmem
          exact Or.inr ⟨w, (Finset.mem_filter.mp hmem).right, hadj⟩
      rwa [← heq] at hv'
    · intro v hv
      simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact multiWalkIn_mono_steps (Nat.le_add_right d (k + 1)) hv

private theorem multiWalkIn_stabilizes {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (d : ℕ) (u v : Fin n) (h : MultiWalkIn G F d u v) : MultiEdgeConn G F u v := by
  by_cases hle : d ≤ n
  · exact multiWalkIn_mono_steps hle h
  · have hex : ∃ t < n, reachSet G F t u = reachSet G F (t + 1) u := by
      by_contra hno
      push Not at hno
      have hgrow : ∀ t ≤ n, t + 1 ≤ (reachSet G F t u).card := by
        intro t ht
        induction t with
        | zero =>
          have hu : u ∈ reachSet G F 0 u := by
            simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact multiWalkIn_refl G F 0 u
          exact Finset.card_pos.mpr ⟨u, hu⟩
        | succ t iht =>
          have hlt : t < n := by omega
          have hss : reachSet G F t u ⊂ reachSet G F (t + 1) u :=
            lt_of_le_of_ne (reachSet_subset_succ G F t u) (hno t hlt)
          have hc := Finset.card_lt_card hss
          have ih' := iht (by omega)
          omega
      have hbound : (reachSet G F n u).card ≤ n := by
        have := Finset.card_le_univ (reachSet G F n u)
        simpa only [Fintype.card_fin] using this
      have hn1 := hgrow n le_rfl
      omega
    rcases hex with ⟨t, ht, heq⟩
    have hv : v ∈ reachSet G F d u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hd_eq : d = t + (d - t) := by omega
    rw [hd_eq, reachSet_stable G F heq (d - t)] at hv
    have hv_t : MultiWalkIn G F t u v := (Finset.mem_filter.mp hv).right
    exact multiWalkIn_mono_steps (le_of_lt ht) hv_t

private theorem multiEdgeConn_refl {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (u : Fin n) : MultiEdgeConn G F u u :=
  multiWalkIn_refl G F n u

private theorem multiEdgeConn_symm {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u v : Fin n} (h : MultiEdgeConn G F u v) : MultiEdgeConn G F v u :=
  multiWalkIn_symm h

private theorem multiEdgeConn_trans {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u w v : Fin n} (h₁ : MultiEdgeConn G F u w) (h₂ : MultiEdgeConn G F w v) :
    MultiEdgeConn G F u v :=
  multiWalkIn_stabilizes G F (n + n) u v (multiWalkIn_trans h₁ h₂)

private theorem multiEdgeConn_of_adj {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u v : Fin n} (h : MultiEdgeAdj G F u v) : MultiEdgeConn G F u v :=
  multiWalkIn_stabilizes G F 1 u v (multiWalkIn_of_adj h)

private theorem multiEdgeConn_of_mem {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {e : Fin m} (he : e ∈ F) : MultiEdgeConn G F (G.tail e) (G.head e) :=
  multiEdgeConn_of_adj ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

private theorem multiEdgeConn_mono {n m : ℕ} {G : FinLoopMultigraph n m} {F₁ F₂ : Finset (Fin m)}
    (hsub : F₁ ⊆ F₂) {u v : Fin n} (h : MultiEdgeConn G F₁ u v) : MultiEdgeConn G F₂ u v :=
  multiWalkIn_mono_edges hsub h

private theorem multiEdgeConn_of_forall_edge {n m : ℕ} {G : FinLoopMultigraph n m}
    {F₁ F₂ : Finset (Fin m)} (hstep : ∀ e ∈ F₁, MultiEdgeConn G F₂ (G.tail e) (G.head e))
    {u v : Fin n} (h : MultiEdgeConn G F₁ u v) : MultiEdgeConn G F₂ u v := by
  have hwalk : ∀ d x y, MultiWalkIn G F₁ d x y → MultiEdgeConn G F₂ x y := by
    intro d
    induction d with
    | zero =>
      intro x y hxy
      change x = y at hxy
      subst hxy
      exact multiEdgeConn_refl G F₂ x
    | succ d ih =>
      intro x y hxy
      rcases hxy with hxy | ⟨w, hw, e, he, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
      · exact ih x y hxy
      · subst ht; subst hh
        exact multiEdgeConn_trans (ih x (G.tail e) hw) (hstep e he)
      · subst ht; subst hh
        exact multiEdgeConn_trans (ih x (G.head e) hw) (multiEdgeConn_symm (hstep e he))
  exact hwalk n u v h

private def multiComp {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => MultiEdgeConn G F v u

private theorem mem_multiComp_self {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (v : Fin n) : v ∈ multiComp G F v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, multiEdgeConn_refl G F v⟩

private def multiCompRep {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (v : Fin n) : Fin n :=
  (multiComp G F v).min' ⟨v, mem_multiComp_self G F v⟩

private def compReps {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∀ u : Fin n, MultiEdgeConn G F v u → v ≤ u

private theorem multiCompRep_conn {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (v : Fin n) : MultiEdgeConn G F v (multiCompRep G F v) :=
  (Finset.mem_filter.mp (Finset.min'_mem (multiComp G F v) ⟨v, mem_multiComp_self G F v⟩)).right

private theorem multiCompRep_le {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    {v u : Fin n} (h : MultiEdgeConn G F v u) : multiCompRep G F v ≤ u :=
  Finset.min'_le _ u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

private theorem multiCompRep_mem_compReps {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (v : Fin n) : multiCompRep G F v ∈ compReps G F := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
  exact multiCompRep_le G F (multiEdgeConn_trans (multiCompRep_conn G F v) hu)

private theorem multiCompRep_eq_of_conn {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u v : Fin n} (h : MultiEdgeConn G F u v) : multiCompRep G F u = multiCompRep G F v := by
  apply le_antisymm
  · exact multiCompRep_le G F (multiEdgeConn_trans h (multiCompRep_conn G F v))
  · exact multiCompRep_le G F (multiEdgeConn_trans (multiEdgeConn_symm h) (multiCompRep_conn G F u))

private theorem multiCompRep_eq_iff {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {u v : Fin n} : multiCompRep G F u = multiCompRep G F v ↔ MultiEdgeConn G F u v :=
  ⟨fun h => multiEdgeConn_trans (multiCompRep_conn G F u)
    (h ▸ multiEdgeConn_symm (multiCompRep_conn G F v)), multiCompRep_eq_of_conn⟩

private theorem mem_compReps_iff {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {v : Fin n} : v ∈ compReps G F ↔ multiCompRep G F v = v := by
  constructor
  · intro hv
    have hv' := (Finset.mem_filter.mp hv).right
    exact le_antisymm (multiCompRep_le G F (multiEdgeConn_refl G F v))
      (hv' _ (multiCompRep_conn G F v))
  · intro h
    rw [← h]
    exact multiCompRep_mem_compReps G F v

private theorem multiCompCount_eq_card_compReps {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) : multiCompCount G F = (compReps G F).card := rfl

private theorem multiCompCount_empty {n m : ℕ} (G : FinLoopMultigraph n m) :
    multiCompCount G ∅ = n := by
  have hconn : ∀ u v : Fin n, MultiEdgeConn G ∅ u v ↔ u = v := by
    intro u v
    constructor
    · intro h
      have hwalk : ∀ d x y, MultiWalkIn G ∅ d x y → x = y := by
        intro d
        induction d with
        | zero => intro x y hxy; exact hxy
        | succ d ih =>
          intro x y hxy
          rcases hxy with hxy | ⟨w, _, e, he, _⟩
          · exact ih x y hxy
          · exact absurd he (Finset.notMem_empty e)
      exact hwalk n u v h
    · rintro rfl
      exact multiEdgeConn_refl G ∅ u
  have hfilt : compReps G ∅ = Finset.univ := by
    ext v
    simp only [compReps, Finset.mem_filter, Finset.mem_univ, true_and, hconn]
    exact ⟨fun _ => trivial, fun _ u huv => huv ▸ le_rfl⟩
  rw [multiCompCount_eq_card_compReps, hfilt, Finset.card_univ, Fintype.card_fin]

private theorem multiCompCount_pos {n m : ℕ} (hn : 1 ≤ n) (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) : 1 ≤ multiCompCount G F := by
  rw [multiCompCount_eq_card_compReps]
  exact Finset.card_pos.mpr ⟨multiCompRep G F ⟨0, hn⟩, multiCompRep_mem_compReps G F ⟨0, hn⟩⟩

private theorem multiEdgeConn_insert_iff {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (e : Fin m) (x y : Fin n) :
    MultiEdgeConn G (insert e F) x y ↔
      MultiEdgeConn G F x y ∨
        (MultiEdgeConn G F x (G.tail e) ∧ MultiEdgeConn G F (G.head e) y) ∨
        (MultiEdgeConn G F x (G.head e) ∧ MultiEdgeConn G F (G.tail e) y) := by
  constructor
  · intro h
    have hwalk : ∀ d a b, MultiWalkIn G (insert e F) d a b →
        MultiEdgeConn G F a b ∨
          (MultiEdgeConn G F a (G.tail e) ∧ MultiEdgeConn G F (G.head e) b) ∨
          (MultiEdgeConn G F a (G.head e) ∧ MultiEdgeConn G F (G.tail e) b) := by
      intro d
      induction d with
      | zero =>
        intro a b hab
        change a = b at hab
        subst hab
        exact Or.inl (multiEdgeConn_refl G F a)
      | succ d ih =>
        intro a b hab
        rcases hab with hab | ⟨w, hw, e', he', hend⟩
        · exact ih a b hab
        · have ihw := ih a w hw
          rcases Finset.mem_insert.mp he' with rfl | he'F
          · rcases hend with ⟨ht, hh⟩ | ⟨ht, hh⟩
            · subst ht; subst hh
              rcases ihw with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inr (Or.inl ⟨h1, multiEdgeConn_refl G F _⟩)
              · exact Or.inr (Or.inl ⟨h1, multiEdgeConn_refl G F _⟩)
              · exact Or.inl h1
            · subst ht; subst hh
              rcases ihw with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Or.inr (Or.inr ⟨h1, multiEdgeConn_refl G F _⟩)
              · exact Or.inl h1
              · exact Or.inr (Or.inr ⟨h1, multiEdgeConn_refl G F _⟩)
          · have hadj : MultiEdgeConn G F w b := multiEdgeConn_of_adj ⟨e', he'F, hend⟩
            rcases ihw with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (multiEdgeConn_trans h1 hadj)
            · exact Or.inr (Or.inl ⟨h1, multiEdgeConn_trans h2 hadj⟩)
            · exact Or.inr (Or.inr ⟨h1, multiEdgeConn_trans h2 hadj⟩)
    exact hwalk n x y h
  · intro h
    have hsub : F ⊆ insert e F := Finset.subset_insert e F
    have he : MultiEdgeConn G (insert e F) (G.tail e) (G.head e) :=
      multiEdgeConn_of_mem (Finset.mem_insert_self e F)
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact multiEdgeConn_mono hsub h
    · exact multiEdgeConn_trans (multiEdgeConn_mono hsub h1)
        (multiEdgeConn_trans he (multiEdgeConn_mono hsub h2))
    · exact multiEdgeConn_trans (multiEdgeConn_mono hsub h1)
        (multiEdgeConn_trans (multiEdgeConn_symm he) (multiEdgeConn_mono hsub h2))

private theorem multiCompCount_insert_of_conn {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (e : Fin m) (hc : MultiEdgeConn G F (G.tail e) (G.head e)) :
    multiCompCount G (insert e F) = multiCompCount G F := by
  have heq : ∀ x y, MultiEdgeConn G (insert e F) x y ↔ MultiEdgeConn G F x y := by
    intro x y
    rw [multiEdgeConn_insert_iff]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h
      · exact multiEdgeConn_trans h1 (multiEdgeConn_trans hc h2)
      · exact multiEdgeConn_trans h1 (multiEdgeConn_trans (multiEdgeConn_symm hc) h2)
    · exact Or.inl
  simp only [multiCompCount, heq]

private theorem multiCompCount_insert_of_not_conn {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (e : Fin m) (hnc : ¬ MultiEdgeConn G F (G.tail e) (G.head e)) :
    multiCompCount G (insert e F) + 1 = multiCompCount G F := by
  set ru := multiCompRep G F (G.tail e)
  set rv := multiCompRep G F (G.head e)
  have hne : ru ≠ rv := fun h => hnc (multiCompRep_eq_iff.mp h)
  have hstep : ∀ (a b : Fin n),
      a ∈ compReps G F → b ∈ compReps G F → a < b →
      ((MultiEdgeConn G F a (G.tail e) ∧ MultiEdgeConn G F b (G.head e)) ∨
        (MultiEdgeConn G F a (G.head e) ∧ MultiEdgeConn G F b (G.tail e))) →
      compReps G (insert e F) = (compReps G F).erase b := by
    intro a b ha hb hlt hab
    ext x
    simp only [Finset.mem_erase]
    constructor
    · intro hx
      have hxF : x ∈ compReps G F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
        exact (Finset.mem_filter.mp hx).right u (multiEdgeConn_mono (Finset.subset_insert e F) hu)
      refine ⟨?_, hxF⟩
      intro hxb
      subst hxb
      have hba : MultiEdgeConn G (insert e F) x a := by
        rw [multiEdgeConn_insert_iff]
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨h2, multiEdgeConn_symm h1⟩)
        · exact Or.inr (Or.inl ⟨h2, multiEdgeConn_symm h1⟩)
      have hle := (Finset.mem_filter.mp hx).right a hba
      exact not_lt_of_ge hle hlt
    · rintro ⟨hxb, hxF⟩
      have hrep_eq : ∀ {w z : Fin n}, w ∈ compReps G F →
          MultiEdgeConn G F x z → MultiEdgeConn G F w z → x = w := fun hw hxz hwz => by
        have h := multiCompRep_eq_of_conn (multiEdgeConn_trans hxz (multiEdgeConn_symm hwz))
        rwa [mem_compReps_iff.mp hxF, mem_compReps_iff.mp hw] at h
      have hle_via : ∀ {u z₁ z₂ : Fin n}, MultiEdgeConn G F x z₁ → MultiEdgeConn G F a z₁ →
          MultiEdgeConn G F b z₂ → MultiEdgeConn G F z₂ u → x ≤ u := fun h1 ha1 hb2 h2 => by
        rw [hrep_eq ha h1 ha1]
        exact le_trans (le_of_lt hlt)
          ((Finset.mem_filter.mp hb).right _ (multiEdgeConn_trans hb2 h2))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
      rw [multiEdgeConn_insert_iff] at hu
      rcases hu with hu | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (Finset.mem_filter.mp hxF).right u hu
      · rcases hab with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
        · exact hle_via h1 ha1 hb2 h2
        · exact absurd (hrep_eq hb h1 hb1) hxb
      · rcases hab with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
        · exact absurd (hrep_eq hb h1 hb2) hxb
        · exact hle_via h1 ha2 hb1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hEq := hstep ru rv (multiCompRep_mem_compReps G F _) (multiCompRep_mem_compReps G F _) hlt
      (Or.inl ⟨multiEdgeConn_symm (multiCompRep_conn G F _),
        multiEdgeConn_symm (multiCompRep_conn G F _)⟩)
    rw [multiCompCount_eq_card_compReps, multiCompCount_eq_card_compReps, hEq]
    exact Finset.card_erase_add_one (multiCompRep_mem_compReps G F _)
  · have hEq := hstep rv ru (multiCompRep_mem_compReps G F _) (multiCompRep_mem_compReps G F _) hgt
      (Or.inr ⟨multiEdgeConn_symm (multiCompRep_conn G F _),
        multiEdgeConn_symm (multiCompRep_conn G F _)⟩)
    rw [multiCompCount_eq_card_compReps, multiCompCount_eq_card_compReps, hEq]
    exact Finset.card_erase_add_one (multiCompRep_mem_compReps G F _)

private theorem le_card_add_multiCompCount {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) : n ≤ F.card + multiCompCount G F := by
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, multiCompCount_empty, zero_add]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he]
    by_cases hc : MultiEdgeConn G s (G.tail e) (G.head e)
    · rw [multiCompCount_insert_of_conn G s e hc]
      omega
    · have hdec := multiCompCount_insert_of_not_conn G s e hc
      omega

private theorem isMultiForest_insert_iff {n m : ℕ} (G : FinLoopMultigraph n m)
    {F : Finset (Fin m)} {e : Fin m} (he : e ∉ F) :
    IsMultiForest G (insert e F) ↔
      IsMultiForest G F ∧ ¬ MultiEdgeConn G F (G.tail e) (G.head e) := by
  unfold IsMultiForest
  rw [Finset.card_insert_of_notMem he]
  have hle := le_card_add_multiCompCount G F
  by_cases hc : MultiEdgeConn G F (G.tail e) (G.head e)
  · rw [multiCompCount_insert_of_conn G F e hc]
    constructor
    · intro h; omega
    · rintro ⟨_, hnc⟩; exact absurd hc hnc
  · have hdec := multiCompCount_insert_of_not_conn G F e hc
    constructor
    · intro h; exact ⟨by omega, hc⟩
    · rintro ⟨h, _⟩; omega

private theorem isMultiForest_subset {n m : ℕ} {G : FinLoopMultigraph n m}
    {F₁ F₂ : Finset (Fin m)} (hF₂ : IsMultiForest G F₂) (hsub : F₁ ⊆ F₂) :
    IsMultiForest G F₁ := by
  have haux : ∀ k (A B : Finset (Fin m)), B.card = k → A ⊆ B → IsMultiForest G B →
      IsMultiForest G A := by
    intro k
    induction k with
    | zero =>
      intro A B hB hAB hfor
      rw [Finset.card_eq_zero.mp hB] at hAB hfor
      rwa [Finset.subset_empty.mp hAB]
    | succ k ih =>
      intro A B hB hAB hfor
      by_cases hEq : A = B
      · rwa [hEq]
      · have hex : ∃ e ∈ B, e ∉ A := by
          by_contra hno
          push Not at hno
          exact hEq (Finset.Subset.antisymm hAB hno)
        rcases hex with ⟨e, heB, heA⟩
        have hB' : insert e (B.erase e) = B := Finset.insert_erase heB
        rw [← hB'] at hfor
        have hfor' := ((isMultiForest_insert_iff G (Finset.notMem_erase e B)).mp hfor).left
        have hcard : (B.erase e).card = k := by
          have := Finset.card_erase_of_mem heB
          omega
        have hsub' : A ⊆ B.erase e := fun x hx =>
          Finset.mem_erase.mpr ⟨fun hxe => heA (hxe ▸ hx), hAB hx⟩
        exact ih A (B.erase e) hcard hsub' hfor'
  exact haux F₂.card F₁ F₂ rfl hsub hF₂

/-- A finite edge set `F` is a forest in `G` iff deleting any edge of `F` disconnects its
endpoints. -/
theorem isMultiForest_iff_acyclic {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) :
    IsMultiForest G F ↔ ∀ e ∈ F, ¬ MultiEdgeConn G (F.erase e) (G.tail e) (G.head e) := by
  constructor
  · intro hF e he
    have hins : insert e (F.erase e) = F := Finset.insert_erase he
    rw [← hins] at hF
    exact ((isMultiForest_insert_iff G (Finset.notMem_erase e F)).mp hF).right
  · induction F using Finset.induction_on with
    | empty =>
      intro _
      unfold IsMultiForest
      rw [Finset.card_empty, multiCompCount_empty, zero_add]
    | insert e s he ih =>
      intro hacyc
      rw [isMultiForest_insert_iff G he]
      refine ⟨ih fun e' he' => ?_, ?_⟩
      · have hsub : s.erase e' ⊆ (insert e s).erase e' := fun x hx =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).left,
            Finset.mem_insert_of_mem (Finset.mem_erase.mp hx).right⟩
        exact fun hc => hacyc e' (Finset.mem_insert_of_mem he') (multiEdgeConn_mono hsub hc)
      · have her : (insert e s).erase e = s := Finset.erase_insert he
        simpa only [her] using hacyc e (Finset.mem_insert_self e s)

/-! #### Fundamental circuits, chordless swap, and Edmonds matroid partitioning -/

private theorem multiEdgeConn_eq_of_compCount_eq {n m : ℕ} {G : FinLoopMultigraph n m}
    {F₁ F₂ : Finset (Fin m)} (himp : ∀ x y, MultiEdgeConn G F₁ x y → MultiEdgeConn G F₂ x y)
    (hcard : multiCompCount G F₁ = multiCompCount G F₂) :
    ∀ x y, MultiEdgeConn G F₁ x y ↔ MultiEdgeConn G F₂ x y := by
  have hsub : compReps G F₂ ⊆ compReps G F₁ := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
    exact (Finset.mem_filter.mp hv).right u (himp v u hu)
  have heq_reps : compReps G F₂ = compReps G F₁ :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [← multiCompCount_eq_card_compReps, ← multiCompCount_eq_card_compReps, hcard])
  intro x y
  refine ⟨himp x y, fun hxy => ?_⟩
  set r₁ := multiCompRep G F₁ x
  set r₂ := multiCompRep G F₁ y
  have hr₁ : r₁ ∈ compReps G F₂ := heq_reps ▸ multiCompRep_mem_compReps G F₁ x
  have hr₂ : r₂ ∈ compReps G F₂ := heq_reps ▸ multiCompRep_mem_compReps G F₁ y
  have hr₁₂ : MultiEdgeConn G F₂ r₁ r₂ :=
    multiEdgeConn_trans (himp _ _ (multiEdgeConn_symm (multiCompRep_conn G F₁ x)))
      (multiEdgeConn_trans hxy (himp _ _ (multiCompRep_conn G F₁ y)))
  have h12 : r₁ ≤ r₂ := (Finset.mem_filter.mp hr₁).right r₂ hr₁₂
  have h21 : r₂ ≤ r₁ := (Finset.mem_filter.mp hr₂).right r₁ (multiEdgeConn_symm hr₁₂)
  have hreq : r₁ = r₂ := le_antisymm h12 h21
  have hr₁y : MultiEdgeConn G F₁ r₁ y := hreq ▸ multiEdgeConn_symm (multiCompRep_conn G F₁ y)
  exact multiEdgeConn_trans (multiCompRep_conn G F₁ x) hr₁y

private def fundPath {n m : ℕ} (G : FinLoopMultigraph n m) (I : Finset (Fin m))
    (u v : Fin n) : Finset (Fin m) :=
  I.filter fun y => ¬ MultiEdgeConn G (I.erase y) u v

private theorem fundPath_spec {n m : ℕ} {G : FinLoopMultigraph n m} {I : Finset (Fin m)}
    (hI : IsMultiForest G I) {u v : Fin n} (huv : MultiEdgeConn G I u v) :
    MultiEdgeConn G (fundPath G I u v) u v ∧
      ∀ y ∈ fundPath G I u v, ¬ MultiEdgeConn G ((fundPath G I u v).erase y) u v := by
  let cands := I.powerset.filter fun K => MultiEdgeConn G K u v
  have hne : cands.Nonempty := ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, huv⟩⟩
  rcases Finset.exists_min_image cands Finset.card hne with ⟨K, hKc, hKmin⟩
  have hKsub : K ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hKc).left
  have hKconn : MultiEdgeConn G K u v := (Finset.mem_filter.mp hKc).right
  have hKeq : K = fundPath G I u v := by
    apply Finset.Subset.antisymm
    · intro y hyK
      refine Finset.mem_filter.mpr ⟨hKsub hyK, fun hIy => ?_⟩
      have hKnc : ¬ MultiEdgeConn G (K.erase y) u v := by
        intro hc
        have hmem : K.erase y ∈ cands :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.erase_subset y K |>.trans hKsub),
            hc⟩
        have hle := hKmin (K.erase y) hmem
        have hlt := Finset.card_erase_lt_of_mem hyK
        omega
      have hins : MultiEdgeConn G (insert y (K.erase y)) u v := by
        rwa [Finset.insert_erase hyK]
      rw [multiEdgeConn_insert_iff] at hins
      have hsub_er : K.erase y ⊆ I.erase y := Finset.erase_subset_erase y hKsub
      rcases hins with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hKnc h0
      · have h1' := multiEdgeConn_mono hsub_er h1
        have h2' := multiEdgeConn_mono hsub_er h2
        have hcyc : MultiEdgeConn G (I.erase y) (G.tail y) (G.head y) :=
          multiEdgeConn_trans (multiEdgeConn_symm h1')
            (multiEdgeConn_trans hIy (multiEdgeConn_symm h2'))
        exact (isMultiForest_iff_acyclic G I).mp hI y (hKsub hyK) hcyc
      · have h1' := multiEdgeConn_mono hsub_er h1
        have h2' := multiEdgeConn_mono hsub_er h2
        have hcyc : MultiEdgeConn G (I.erase y) (G.tail y) (G.head y) :=
          multiEdgeConn_trans h2'
            (multiEdgeConn_trans (multiEdgeConn_symm hIy) h1')
        exact (isMultiForest_iff_acyclic G I).mp hI y (hKsub hyK) hcyc
    · intro y hyP
      have hyNc : ¬ MultiEdgeConn G (I.erase y) u v := (Finset.mem_filter.mp hyP).right
      by_contra hyK
      have hsub : K ⊆ I.erase y := fun x hx =>
        Finset.mem_erase.mpr ⟨fun hxy => hyK (hxy ▸ hx), hKsub hx⟩
      exact hyNc (multiEdgeConn_mono hsub hKconn)
  rw [← hKeq]
  refine ⟨hKconn, fun y hyK hc => ?_⟩
  have hmem : K.erase y ∈ cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.erase_subset y K |>.trans hKsub), hc⟩
  have hle := hKmin (K.erase y) hmem
  have hlt := Finset.card_erase_lt_of_mem hyK
  omega

private def swapList {m : ℕ} : Finset (Fin m) → List (Fin m × Fin m) → Finset (Fin m)
  | I, [] => I
  | I, (a, b) :: rest => swapList (insert a (I.erase b)) rest

private theorem chordless_swap_forest {n m : ℕ} (G : FinLoopMultigraph n m) :
    ∀ (pairs : List (Fin m × Fin m)) (I : Finset (Fin m)),
      IsMultiForest G I →
      (pairs.map Prod.fst).Nodup →
      (pairs.map Prod.snd).Nodup →
      (∀ p ∈ pairs, p.fst ∉ I ∧ p.snd ∈ I) →
      (∀ p ∈ pairs, ¬ IsMultiForest G (insert p.fst I) ∧
        IsMultiForest G (insert p.fst (I.erase p.snd))) →
      (∀ i j (hi : i < pairs.length) (hj : j < pairs.length), i < j →
        ¬ IsMultiForest G (insert pairs[i].fst (I.erase pairs[j].snd))) →
      IsMultiForest G (swapList I pairs) ∧
        (∀ x y, MultiEdgeConn G (swapList I pairs) x y ↔ MultiEdgeConn G I x y) ∧
        (∀ e, e ∈ swapList I pairs ↔
          (e ∈ I ∧ e ∉ pairs.map Prod.snd) ∨ e ∈ pairs.map Prod.fst)
  | [], I, hI, _, _, _, _, _ => by
    refine ⟨hI, fun _ _ => Iff.rfl, fun e => ?_⟩
    simp only [swapList, List.map_nil, List.not_mem_nil, not_false_eq_true, and_true, or_false]
  | (a, b) :: rest, I, hI, hnd1, hnd2, hmem, hsw, hnoch => by
    have ha_notI : a ∉ I := (hmem (a, b) List.mem_cons_self).left
    have hb_inI : b ∈ I := (hmem (a, b) List.mem_cons_self).right
    have ha_connI : MultiEdgeConn G I (G.tail a) (G.head a) := by
      have hnf := (hsw (a, b) List.mem_cons_self).left
      rw [isMultiForest_insert_iff G ha_notI] at hnf
      by_contra hnc
      exact hnf ⟨hI, hnc⟩
    set K := insert a (I.erase b)
    have hK_for : IsMultiForest G K := (hsw (a, b) List.mem_cons_self).right
    have ha_notEr : a ∉ I.erase b := fun h => ha_notI (Finset.mem_of_mem_erase h)
    have hK_card : K.card = I.card := by
      rw [Finset.card_insert_of_notMem ha_notEr, Finset.card_erase_of_mem hb_inI]
      have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨b, hb_inI⟩
      omega
    have hK_conn : ∀ x y, MultiEdgeConn G K x y ↔ MultiEdgeConn G I x y := by
      refine multiEdgeConn_eq_of_compCount_eq ?_ ?_
      · intro x y hxy
        refine multiEdgeConn_of_forall_edge (fun e he => ?_) hxy
        rcases Finset.mem_insert.mp he with rfl | heEr
        · exact ha_connI
        · exact multiEdgeConn_of_mem (Finset.mem_of_mem_erase heEr)
      · unfold IsMultiForest at hK_for hI
        omega
    have hnd1' : a ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := List.nodup_cons.mp hnd1
    have hnd2' : b ∉ rest.map Prod.snd ∧ (rest.map Prod.snd).Nodup := List.nodup_cons.mp hnd2
    have hmemK : ∀ p ∈ rest, p.fst ∉ K ∧ p.snd ∈ K := by
      intro p hp
      have hpI := hmem p (List.mem_cons_of_mem _ hp)
      have hp1 : p.fst ≠ a := fun h => hnd1'.left (h ▸ List.mem_map_of_mem hp)
      have hp2 : p.snd ≠ b := fun h => hnd2'.left (h ▸ List.mem_map_of_mem hp)
      refine ⟨?_, ?_⟩
      · intro h
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hp1 h1
        · exact hpI.left (Finset.mem_of_mem_erase h2)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hp2, hpI.right⟩)
    have hK_er_conn : ∀ (j : ℕ) (hj : j < rest.length),
        ∀ x y, MultiEdgeConn G (K.erase rest[j].snd) x y ↔
          MultiEdgeConn G (I.erase rest[j].snd) x y := by
      intro j hj
      set bj := rest[j].snd
      have hbj_mem : rest[j] ∈ rest := List.getElem_mem hj
      have hbj_inI : bj ∈ I := (hmem rest[j] (List.mem_cons_of_mem _ hbj_mem)).right
      have hbj_inK : bj ∈ K := (hmemK rest[j] hbj_mem).right
      have ha_notEr_bj : a ∉ I.erase bj := fun h => ha_notI (Finset.mem_of_mem_erase h)
      have hnoch_j : ¬ IsMultiForest G (insert a (I.erase bj)) := by
        have h := hnoch 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ j)
        exact h
      have ha_conn_er : MultiEdgeConn G (I.erase bj) (G.tail a) (G.head a) := by
        rw [isMultiForest_insert_iff G ha_notEr_bj] at hnoch_j
        by_contra hnc
        exact hnoch_j ⟨isMultiForest_subset hI (Finset.erase_subset bj I), hnc⟩
      have hKer_for : IsMultiForest G (K.erase bj) :=
        isMultiForest_subset hK_for (Finset.erase_subset bj K)
      have hIer_for : IsMultiForest G (I.erase bj) :=
        isMultiForest_subset hI (Finset.erase_subset bj I)
      refine multiEdgeConn_eq_of_compCount_eq ?_ ?_
      · intro x y hxy
        refine multiEdgeConn_of_forall_edge (fun e he => ?_) hxy
        have he_ne_bj : e ≠ bj := (Finset.mem_erase.mp he).left
        have heK : e ∈ K := (Finset.mem_erase.mp he).right
        rcases Finset.mem_insert.mp heK with rfl | heIer
        · exact ha_conn_er
        · exact multiEdgeConn_of_mem
            (Finset.mem_erase.mpr ⟨he_ne_bj, Finset.mem_of_mem_erase heIer⟩)
      · unfold IsMultiForest at hKer_for hIer_for
        rw [Finset.card_erase_of_mem hbj_inK, hK_card] at hKer_for
        rw [Finset.card_erase_of_mem hbj_inI] at hIer_for
        omega
    have hswK : ∀ p ∈ rest, ¬ IsMultiForest G (insert p.fst K) ∧
        IsMultiForest G (insert p.fst (K.erase p.snd)) := by
      intro p hp
      rcases List.getElem_of_mem hp with ⟨j, hj, rfl⟩
      have hpK := hmemK rest[j] hp
      have hpI := hmem rest[j] (List.mem_cons_of_mem _ hp)
      have hswI := hsw rest[j] (List.mem_cons_of_mem _ hp)
      refine ⟨?_, ?_⟩
      · rw [isMultiForest_insert_iff G hpK.left]
        intro ⟨_, hnc⟩
        have hnf := hswI.left
        rw [isMultiForest_insert_iff G hpI.left] at hnf
        exact hnf ⟨hI, fun hc => hnc ((hK_conn _ _).mpr hc)⟩
      · have hnotEr : rest[j].fst ∉ K.erase rest[j].snd :=
          fun h => hpK.left (Finset.mem_of_mem_erase h)
        have hnotErI : rest[j].fst ∉ I.erase rest[j].snd :=
          fun h => hpI.left (Finset.mem_of_mem_erase h)
        rw [isMultiForest_insert_iff G hnotEr]
        have hswI' := hswI.right
        rw [isMultiForest_insert_iff G hnotErI] at hswI'
        refine ⟨isMultiForest_subset hK_for (Finset.erase_subset _ _), fun hc => ?_⟩
        exact hswI'.right ((hK_er_conn j hj _ _).mp hc)
    have hnochK : ∀ i j (hi : i < rest.length) (hj : j < rest.length), i < j →
        ¬ IsMultiForest G (insert rest[i].fst (K.erase rest[j].snd)) := by
      intro i j hi hj hij
      have hpiK := hmemK rest[i] (List.getElem_mem hi)
      have hpiI := hmem rest[i] (List.mem_cons_of_mem _ (List.getElem_mem hi))
      have hnotErK : rest[i].fst ∉ K.erase rest[j].snd :=
        fun h => hpiK.left (Finset.mem_of_mem_erase h)
      have hnotErI : rest[i].fst ∉ I.erase rest[j].snd :=
        fun h => hpiI.left (Finset.mem_of_mem_erase h)
      rw [isMultiForest_insert_iff G hnotErK]
      intro ⟨_, hnc⟩
      have h := hnoch (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
        (Nat.succ_lt_succ hij)
      dsimp only [List.getElem_cons_succ] at h
      rw [isMultiForest_insert_iff G hnotErI] at h
      exact h ⟨isMultiForest_subset hI (Finset.erase_subset _ _),
        fun hc => hnc ((hK_er_conn j hj _ _).mpr hc)⟩
    rcases chordless_swap_forest G rest K hK_for hnd1'.right hnd2'.right hmemK hswK hnochK with
      ⟨hResFor, hResConn, hResMem⟩
    refine ⟨hResFor, fun x y => (hResConn x y).trans (hK_conn x y), fun e => ?_⟩
    rw [swapList, hResMem]
    simp only [K, Finset.mem_insert, Finset.mem_erase, List.map_cons, List.mem_cons, not_or]
    constructor
    · rintro (⟨rfl | ⟨heb, heI⟩, heNot⟩ | heIn)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨heI, heb, heNot⟩
      · exact Or.inr (Or.inr heIn)
    · rintro (⟨heI, heb, heNot⟩ | rfl | heIn)
      · exact Or.inl ⟨Or.inr ⟨heb, heI⟩, heNot⟩
      · refine Or.inl ⟨Or.inl rfl, fun haSnd => ?_⟩
        rw [List.mem_map] at haSnd
        rcases haSnd with ⟨p, hp, hpa⟩
        exact ha_notI (hpa ▸ (hmem p (List.mem_cons_of_mem _ hp)).right)
      · exact Or.inr heIn

private def ExchArc {n m k : ℕ} (G : FinLoopMultigraph n m)
    (I : Fin k → Finset (Fin m)) (x y : Fin m) : Prop :=
  ∃ j : Fin k, y ∈ I j ∧ x ∉ I j ∧ IsMultiForest G (insert x ((I j).erase y))

private def IsAugChain {n m k : ℕ} (G : FinLoopMultigraph n m)
    (I : Fin k → Finset (Fin m)) (L : ℕ) (f : Fin (L + 1) → Fin m) : Prop :=
  (∀ j : Fin k, f ⟨0, Nat.zero_lt_succ L⟩ ∉ I j) ∧
  (∀ (t : ℕ) (ht : t < L),
    ExchArc G I (f ⟨t, Nat.lt_succ_of_lt ht⟩) (f ⟨t + 1, Nat.succ_lt_succ ht⟩)) ∧
  (∃ j₀ : Fin k, f ⟨L, Nat.lt_succ_self L⟩ ∉ I j₀ ∧
    IsMultiForest G (insert (f ⟨L, Nat.lt_succ_self L⟩) (I j₀)))

private theorem no_augChain_of_max_sum {n m k : ℕ} (G : FinLoopMultigraph n m)
    (I : Fin k → Finset (Fin m))
    (hfor : ∀ j : Fin k, IsMultiForest G (I j))
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (I i) (I j))
    (hmax : ∀ J : Fin k → Finset (Fin m),
      (∀ j : Fin k, IsMultiForest G (J j)) →
      (∀ i j : Fin k, i ≠ j → Disjoint (J i) (J j)) →
      (∑ j : Fin k, (J j).card) ≤ ∑ j : Fin k, (I j).card) :
    ∀ (L : ℕ) (f : Fin (L + 1) → Fin m), ¬ IsAugChain G I L f := by
  intro L_init f_init h_init
  have hex : ∃ L : ℕ, ∃ f : Fin (L + 1) → Fin m, IsAugChain G I L f := ⟨L_init, f_init, h_init⟩
  classical
  let L := Nat.find hex
  rcases Nat.find_spec hex with ⟨f, hf0, hfarc, j₀, hj₀_not, hj₀_for⟩
  have hmin : ∀ L' < L, ∀ f' : Fin (L' + 1) → Fin m, ¬ IsAugChain G I L' f' :=
    fun L' hlt f' h => Nat.find_min hex hlt ⟨f', h⟩
  -- 1. `f` is injective
  have hfinj_lt : ∀ a b : Fin (L + 1), f a = f b → a.val < b.val → False := by
    intro a b hab hlt
    let d := b.val - a.val
    have hd_pos : 0 < d := by omega
    let L' := L - d
    have hL'lt : L' < L := by omega
    let f' : Fin (L' + 1) → Fin m := fun t =>
      if ht : t.val < a.val then f ⟨t.val, by omega⟩ else f ⟨t.val + d, by omega⟩
    refine hmin L' hL'lt f' ⟨?_, ?_, ?_⟩
    · intro j
      have h0 : f' ⟨0, Nat.zero_lt_succ L'⟩ = f ⟨0, Nat.zero_lt_succ L⟩ := by
        simp only [f']
        split_ifs with h
        · rfl
        · have ha0 : a.val = 0 := by omega
          have hbd : 0 + d = b.val := by omega
          have heq : (⟨0 + d, by omega⟩ : Fin (L + 1)) = b := Fin.ext hbd
          have haeq : a = ⟨0, Nat.zero_lt_succ L⟩ := Fin.ext ha0
          rw [heq, ← hab, haeq]
      rw [h0]
      exact hf0 j
    · intro t ht
      by_cases hta : t + 1 < a.val
      · have h1 : f' ⟨t, Nat.lt_succ_of_lt ht⟩ = f ⟨t, by omega⟩ := by
          simp only [f', show t < a.val by omega, dite_true]
        have h2 : f' ⟨t + 1, Nat.succ_lt_succ ht⟩ = f ⟨t + 1, by omega⟩ := by
          simp only [f', hta, dite_true]
        rw [h1, h2]
        exact hfarc t (by omega)
      · by_cases hta2 : t < a.val
        · have hta_eq : t + 1 = a.val := by omega
          have h1 : f' ⟨t, Nat.lt_succ_of_lt ht⟩ = f ⟨t, by omega⟩ := by
            simp only [f', hta2, dite_true]
          have h2 : f' ⟨t + 1, Nat.succ_lt_succ ht⟩ = f ⟨t + 1, by omega⟩ := by
            simp only [f', hta, dite_false]
            have hbd : t + 1 + d = b.val := by omega
            have heq1 : (⟨t + 1 + d, by omega⟩ : Fin (L + 1)) = b := Fin.ext hbd
            have heq2 : (⟨t + 1, by omega⟩ : Fin (L + 1)) = a := Fin.ext hta_eq
            rw [heq1, ← hab, heq2]
          rw [h1, h2]
          exact hfarc t (by omega)
        · have h1 : f' ⟨t, Nat.lt_succ_of_lt ht⟩ = f ⟨t + d, by omega⟩ := by
            simp only [f', hta2, dite_false]
          have h2 : f' ⟨t + 1, Nat.succ_lt_succ ht⟩ = f ⟨t + d + 1, by omega⟩ := by
            simp only [f', show ¬ (t + 1 < a.val) by omega, dite_false]
            congr 1; apply Fin.ext; dsimp; omega
          rw [h1, h2]
          exact hfarc (t + d) (by omega)
    · refine ⟨j₀, ?_⟩
      have hlast : f' ⟨L', Nat.lt_succ_self L'⟩ = f ⟨L, Nat.lt_succ_self L⟩ := by
        simp only [f', show ¬ (L' < a.val) by omega, dite_false]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hlast]
      exact ⟨hj₀_not, hj₀_for⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hfinj_lt a b hab hlt
    · exact hfinj_lt b a hab.symm hgt
  -- 2. No early augmentation for `t < L`
  have hno_early : ∀ (t : ℕ) (ht : t < L) (j : Fin k),
      f ⟨t, Nat.lt_succ_of_lt ht⟩ ∉ I j →
      ¬ IsMultiForest G (insert (f ⟨t, Nat.lt_succ_of_lt ht⟩) (I j)) := by
    intro t ht j hj_not hj_for
    let f' : Fin (t + 1) → Fin m := fun s => f ⟨s.val, by omega⟩
    exact hmin t ht f' ⟨hf0, fun s hs => hfarc s (by omega), ⟨j, hj_not, hj_for⟩⟩
  -- 3. No forward chords: `a + 1 < b ≤ L → ¬ ExchArc (f a) (f b)`
  have hno_chord : ∀ (a b : ℕ) (ha : a < L) (hb : b ≤ L), a + 1 < b →
      ¬ ExchArc G I (f ⟨a, Nat.lt_succ_of_lt ha⟩) (f ⟨b, Nat.lt_succ_of_le hb⟩) := by
    intro a b ha hb hlt harc
    let d := b - a - 1
    have hd_pos : 0 < d := by omega
    let L' := L - d
    have hL'lt : L' < L := by omega
    let f' : Fin (L' + 1) → Fin m := fun t =>
      if ht : t.val ≤ a then f ⟨t.val, by omega⟩ else f ⟨t.val + d, by omega⟩
    refine hmin L' hL'lt f' ⟨?_, ?_, ?_⟩
    · intro j
      have h0 : f' ⟨0, Nat.zero_lt_succ L'⟩ = f ⟨0, Nat.zero_lt_succ L⟩ := by
        simp only [f', Nat.zero_le a, dite_true]
      rw [h0]
      exact hf0 j
    · intro t ht
      by_cases hta : t + 1 ≤ a
      · have h1 : f' ⟨t, Nat.lt_succ_of_lt ht⟩ = f ⟨t, by omega⟩ := by
          simp only [f', show t ≤ a by omega, dite_true]
        have h2 : f' ⟨t + 1, Nat.succ_lt_succ ht⟩ = f ⟨t + 1, by omega⟩ := by
          simp only [f', hta, dite_true]
        rw [h1, h2]
        exact hfarc t (by omega)
      · by_cases hta2 : t ≤ a
        · have hteq : t = a := by omega
          have h1 : f' ⟨t, Nat.lt_succ_of_lt ht⟩ = f ⟨a, Nat.lt_succ_of_lt ha⟩ := by
            simp only [f', hta2, dite_true]
            congr 1; exact Fin.ext hteq
          have h2 : f' ⟨t + 1, Nat.succ_lt_succ ht⟩ = f ⟨b, Nat.lt_succ_of_le hb⟩ := by
            simp only [f', hta, dite_false]
            congr 1; apply Fin.ext; dsimp; omega
          rw [h1, h2]
          exact harc
        · have h1 : f' ⟨t, Nat.lt_succ_of_lt ht⟩ = f ⟨t + d, by omega⟩ := by
            simp only [f', hta2, dite_false]
          have h2 : f' ⟨t + 1, Nat.succ_lt_succ ht⟩ = f ⟨t + d + 1, by omega⟩ := by
            simp only [f', show ¬ (t + 1 ≤ a) by omega, dite_false]
            congr 1; apply Fin.ext; dsimp; omega
          rw [h1, h2]
          exact hfarc (t + d) (by omega)
    · refine ⟨j₀, ?_⟩
      have hlast : f' ⟨L', Nat.lt_succ_self L'⟩ = f ⟨L, Nat.lt_succ_self L⟩ := by
        simp only [f', show ¬ (L' ≤ a) by omega, dite_false]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hlast]
      exact ⟨hj₀_not, hj₀_for⟩
  -- 4. Build per-forest swap lists and apply `chordless_swap_forest`
  let idxOf (j : Fin k) : List (Fin L) :=
    (List.finRange L).filter fun t => decide (f t.succ ∈ I j)
  let pairsOf (j : Fin k) : List (Fin m × Fin m) :=
    (idxOf j).map fun t => (f t.castSucc, f t.succ)
  have huniq : ∀ {e : Fin m} {j₁ j₂ : Fin k}, e ∈ I j₁ → e ∈ I j₂ → j₁ = j₂ := by
    intro e j₁ j₂ h1 h2
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj j₁ j₂ hne) h1 h2
  have hstep_j : ∀ (t : Fin L) (j : Fin k), f t.succ ∈ I j →
      f t.castSucc ∉ I j ∧ IsMultiForest G (insert (f t.castSucc) ((I j).erase (f t.succ))) := by
    intro t j hmem
    rcases hfarc t.val t.isLt with ⟨j', hj'_in, hj'_not, hj'_for⟩
    have hjj : j = j' := huniq hmem hj'_in
    subst hjj
    exact ⟨hj'_not, hj'_for⟩
  have hidx_sorted : ∀ (j : Fin k) (i₁ i₂ : ℕ) (h1 : i₁ < (idxOf j).length)
      (h2 : i₂ < (idxOf j).length), i₁ < i₂ → (idxOf j)[i₁].val < (idxOf j)[i₂].val := by
    intro j
    have hpw : (idxOf j).Pairwise (fun a b : Fin L => a.val < b.val) := by
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.getElem_finRange]
      exact hab
    rw [List.pairwise_iff_getElem] at hpw
    exact hpw
  have hswap : ∀ j : Fin k,
      IsMultiForest G (swapList (I j) (pairsOf j)) ∧
      (∀ x y, MultiEdgeConn G (swapList (I j) (pairsOf j)) x y ↔ MultiEdgeConn G (I j) x y) ∧
      (∀ e, e ∈ swapList (I j) (pairsOf j) ↔
        (e ∈ I j ∧ e ∉ (pairsOf j).map Prod.snd) ∨ e ∈ (pairsOf j).map Prod.fst) := by
    intro j
    refine chordless_swap_forest G (pairsOf j) (I j) (hfor j) ?_ ?_ ?_ ?_ ?_
    · have hmap : (pairsOf j).map Prod.fst = (idxOf j).map fun t => f t.castSucc := by
        simp only [pairsOf, List.map_map]; rfl
      rw [hmap]
      refine ((List.nodup_finRange L).filter _).map ?_
      intro a b hab
      have := hfinj hab
      exact Fin.ext (by simpa only [Fin.val_castSucc] using congrArg Fin.val this)
    · have hmap : (pairsOf j).map Prod.snd = (idxOf j).map fun t => f t.succ := by
        simp only [pairsOf, List.map_map]; rfl
      rw [hmap]
      refine ((List.nodup_finRange L).filter _).map ?_
      intro a b hab
      have := hfinj hab
      exact Fin.ext (by
        have h := congrArg Fin.val this
        simp only [Fin.val_succ] at h
        omega)
    · intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨t, ht, rfl⟩
      have htin : f t.succ ∈ I j := by
        simpa only [idxOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using ht
      exact ⟨(hstep_j t j htin).left, htin⟩
    · intro p hp
      rw [List.mem_map] at hp
      rcases hp with ⟨t, ht, rfl⟩
      have htin : f t.succ ∈ I j := by
        simpa only [idxOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using ht
      have hs := hstep_j t j htin
      exact ⟨hno_early t.val t.isLt j hs.left, hs.right⟩
    · intro i₁ i₂ hi₁ hi₂ hlt
      have hi₁' : i₁ < (idxOf j).length := by simpa only [pairsOf, List.length_map] using hi₁
      have hi₂' : i₂ < (idxOf j).length := by simpa only [pairsOf, List.length_map] using hi₂
      set t₁ := (idxOf j)[i₁]'hi₁'
      set t₂ := (idxOf j)[i₂]'hi₂'
      have htlt : t₁.val < t₂.val := hidx_sorted j i₁ i₂ hi₁' hi₂' hlt
      have ht₁_in : f t₁.succ ∈ I j := by
        have hmem := List.getElem_mem hi₁'
        simpa only [idxOf, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] using hmem
      have ht₂_in : f t₂.succ ∈ I j := by
        have hmem := List.getElem_mem hi₂'
        simpa only [idxOf, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] using hmem
      have ht₁_not : f t₁.castSucc ∉ I j := (hstep_j t₁ j ht₁_in).left
      have ht₂_not : f t₂.castSucc ∉ I j := (hstep_j t₂ j ht₂_in).left
      have hne_adj : t₁.val + 1 ≠ t₂.val := by
        intro heq
        have hfeq : t₁.succ = t₂.castSucc := Fin.ext heq
        exact ht₂_not (hfeq ▸ ht₁_in)
      have hgap : t₁.val + 1 < t₂.val + 1 := by omega
      have hnc := hno_chord t₁.val (t₂.val + 1) t₁.isLt t₂.isLt hgap
      intro hfor_ch
      have hget1 : (pairsOf j)[i₁].fst = f t₁.castSucc := by
        simp only [pairsOf, List.getElem_map]; rfl
      have hget2 : (pairsOf j)[i₂].snd = f t₂.succ := by
        simp only [pairsOf, List.getElem_map]; rfl
      rw [hget1, hget2] at hfor_ch
      exact hnc ⟨j, ht₂_in, ht₁_not, hfor_ch⟩
  let J : Fin k → Finset (Fin m) := fun j =>
    if j = j₀ then insert (f ⟨L, Nat.lt_succ_self L⟩) (swapList (I j) (pairsOf j))
    else swapList (I j) (pairsOf j)
  have hmem_fst : ∀ (j : Fin k) (e : Fin m),
      e ∈ (pairsOf j).map Prod.fst ↔ ∃ t : Fin L, f t.succ ∈ I j ∧ f t.castSucc = e := by
    intro j e
    simp only [pairsOf, idxOf, List.map_map, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, Function.comp_apply]
  have hmem_snd : ∀ (j : Fin k) (e : Fin m),
      e ∈ (pairsOf j).map Prod.snd ↔ ∃ t : Fin L, f t.succ ∈ I j ∧ f t.succ = e := by
    intro j e
    simp only [pairsOf, idxOf, List.map_map, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, Function.comp_apply]
  have hxL_not : f ⟨L, Nat.lt_succ_self L⟩ ∉ swapList (I j₀) (pairsOf j₀) := by
    rw [(hswap j₀).right.right, hmem_fst]
    rintro (⟨h1, _⟩ | ⟨t, _, ht⟩)
    · exact hj₀_not h1
    · have := congrArg Fin.val (hfinj ht)
      simp only [Fin.val_castSucc] at this
      omega
  have hJ_for : ∀ j : Fin k, IsMultiForest G (J j) := by
    intro j
    dsimp only [J]
    split_ifs with hjj
    · subst hjj
      rw [isMultiForest_insert_iff G hxL_not]
      refine ⟨(hswap j).left, fun hc => ?_⟩
      have hc' := ((hswap j).right.left _ _).mp hc
      exact ((isMultiForest_insert_iff G hj₀_not).mp hj₀_for).right hc'
    · exact (hswap j).left
  have hJ_disj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (J j₁) (J j₂) := by
    intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    have classify : ∀ (j : Fin k), e ∈ J j →
        (e ∈ I j ∧ ∀ t : Fin L, f t.succ ≠ e) ∨
        (∃ t : Fin L, f t.succ ∈ I j ∧ f t.castSucc = e) ∨
        (j = j₀ ∧ f ⟨L, Nat.lt_succ_self L⟩ = e) := by
      intro j heJ
      dsimp only [J] at heJ
      split_ifs at heJ with hjj
      · rcases Finset.mem_insert.mp heJ with rfl | heS
        · exact Or.inr (Or.inr ⟨hjj, rfl⟩)
        · rw [(hswap j).right.right, hmem_snd, hmem_fst] at heS
          rcases heS with ⟨heI, hns⟩ | ⟨t, ht, hfe⟩
          · exact Or.inl ⟨heI, fun t hte => hns ⟨t, hte.symm ▸ heI, hte⟩⟩
          · exact Or.inr (Or.inl ⟨t, ht, hfe⟩)
      · rw [(hswap j).right.right, hmem_snd, hmem_fst] at heJ
        rcases heJ with ⟨heI, hns⟩ | ⟨t, ht, hfe⟩
        · exact Or.inl ⟨heI, fun t hte => hns ⟨t, hte.symm ▸ heI, hte⟩⟩
        · exact Or.inr (Or.inl ⟨t, ht, hfe⟩)
    have not_both_1_f : ∀ (j : Fin k) (s : Fin (L + 1)),
        (e ∈ I j ∧ ∀ t : Fin L, f t.succ ≠ e) → f s = e → False := by
      intro j s ⟨heI, hns⟩ hse
      by_cases hs0 : s.val = 0
      · have hs : s = ⟨0, Nat.zero_lt_succ L⟩ := Fin.ext hs0
        rw [hs] at hse
        exact hf0 j (hse ▸ heI)
      · let t : Fin L := ⟨s.val - 1, by omega⟩
        have hts : t.succ = s := Fin.ext (by dsimp [t]; omega)
        exact hns t (hts ▸ hse)
    rcases classify j₁ he1 with h1 | ⟨t₁, ht₁, hfe₁⟩ | ⟨rfl, hfe₁⟩
    · rcases classify j₂ he2 with h2 | ⟨t₂, _, hfe₂⟩ | ⟨_, hfe₂⟩
      · exact hne (huniq h1.left h2.left)
      · exact not_both_1_f j₁ t₂.castSucc h1 hfe₂
      · exact not_both_1_f j₁ ⟨L, Nat.lt_succ_self L⟩ h1 hfe₂
    · rcases classify j₂ he2 with h2 | ⟨t₂, ht₂, hfe₂⟩ | ⟨_, hfe₂⟩
      · exact not_both_1_f j₂ t₁.castSucc h2 hfe₁
      · have htEq : t₁ = t₂ := Fin.ext (by
          have := congrArg Fin.val (hfinj (hfe₁.trans hfe₂.symm))
          simpa only [Fin.val_castSucc] using this)
        exact hne (huniq ht₁ (htEq ▸ ht₂))
      · have := congrArg Fin.val (hfinj (hfe₁.trans hfe₂.symm))
        simp only [Fin.val_castSucc] at this
        omega
    · rcases classify j₂ he2 with h2 | ⟨t₂, _, hfe₂⟩ | ⟨rfl, _⟩
      · exact not_both_1_f j₂ ⟨L, Nat.lt_succ_self L⟩ h2 hfe₁
      · have := congrArg Fin.val (hfinj (hfe₁.trans hfe₂.symm))
        simp only [Fin.val_castSucc] at this
        omega
      · exact hne rfl
  have hswap_card : ∀ j : Fin k, (swapList (I j) (pairsOf j)).card = (I j).card := by
    intro j
    have hf1 := (hswap j).left
    have hf2 := hfor j
    have hc : multiCompCount G (swapList (I j) (pairsOf j)) = multiCompCount G (I j) := by
      simp only [multiCompCount, (hswap j).right.left]
    unfold IsMultiForest at hf1 hf2
    omega
  have hsum_gt : ∑ j : Fin k, (I j).card < ∑ j : Fin k, (J j).card := by
    have hcardJ : ∀ j : Fin k, (J j).card = (I j).card + if j = j₀ then 1 else 0 := by
      intro j
      dsimp only [J]
      split_ifs with hjj
      · subst hjj
        rw [Finset.card_insert_of_notMem hxL_not, hswap_card]
      · rw [hswap_card, add_zero]
    simp only [hcardJ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  have hle := hmax J hJ_for hJ_disj
  omega

private theorem edmonds_matroid_partition {n m k : ℕ} (G : FinLoopMultigraph n m) :
    ∃ (I : Fin k → Finset (Fin m)) (A : Finset (Fin m)),
      (∀ j : Fin k, IsMultiForest G (I j)) ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (I i) (I j)) ∧
      ∑ j : Fin k, (I j).card = k * (n - multiCompCount G A) + (Finset.univ \ A).card := by
  let valid : Finset (Fin k → Finset (Fin m)) :=
    Finset.univ.filter fun I =>
      (∀ j : Fin k, IsMultiForest G (I j)) ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (I i) (I j))
  have hne : valid.Nonempty := by
    refine ⟨fun _ => ∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ?_, fun _ _ _ => ?_⟩⟩
    · unfold IsMultiForest
      rw [Finset.card_empty, multiCompCount_empty, zero_add]
    · exact Finset.disjoint_empty_left ∅
  rcases Finset.exists_max_image valid (fun I => ∑ j : Fin k, (I j).card) hne with
    ⟨I, hIv, hImax⟩
  have hfor : ∀ j : Fin k, IsMultiForest G (I j) := (Finset.mem_filter.mp hIv).right.left
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (I i) (I j) := (Finset.mem_filter.mp hIv).right.right
  have hmax : ∀ J : Fin k → Finset (Fin m),
      (∀ j : Fin k, IsMultiForest G (J j)) →
      (∀ i j : Fin k, i ≠ j → Disjoint (J i) (J j)) →
      (∑ j : Fin k, (J j).card) ≤ ∑ j : Fin k, (I j).card := by
    intro J hJf hJd
    exact hImax J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJf, hJd⟩)
  classical
  let Reach : Fin m → Prop := fun x =>
    ∃ (L : ℕ) (f : Fin (L + 1) → Fin m),
      (∀ j : Fin k, f ⟨0, Nat.zero_lt_succ L⟩ ∉ I j) ∧
      (∀ (t : ℕ) (ht : t < L),
        ExchArc G I (f ⟨t, Nat.lt_succ_of_lt ht⟩) (f ⟨t + 1, Nat.succ_lt_succ ht⟩)) ∧
      f ⟨L, Nat.lt_succ_self L⟩ = x
  let A : Finset (Fin m) := Finset.univ.filter Reach
  have hReach_step : ∀ {x y : Fin m}, x ∈ A → ExchArc G I x y → y ∈ A := by
    intro x y hx harc
    rcases (Finset.mem_filter.mp hx).right with ⟨L, f, hf0, hfarc, hfx⟩
    let f' : Fin (L + 1 + 1) → Fin m := fun t =>
      if h : t.val ≤ L then f ⟨t.val, Nat.lt_succ_of_le h⟩ else y
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, L + 1, f', ?_, ?_, ?_⟩
    · intro j
      have h0 : f' ⟨0, Nat.zero_lt_succ (L + 1)⟩ = f ⟨0, Nat.zero_lt_succ L⟩ := by
        simp only [f', Nat.zero_le L, dite_true]
      rw [h0]
      exact hf0 j
    · intro t ht
      by_cases htl : t < L
      · have h1 : f' ⟨t, Nat.lt_succ_of_lt ht⟩ = f ⟨t, Nat.lt_succ_of_lt htl⟩ := by
          simp only [f', show t ≤ L by omega, dite_true]
        have h2 : f' ⟨t + 1, Nat.succ_lt_succ ht⟩ = f ⟨t + 1, Nat.succ_lt_succ htl⟩ := by
          simp only [f', show t + 1 ≤ L by omega, dite_true]
        rw [h1, h2]
        exact hfarc t htl
      · have hteq : t = L := by omega
        have h1 : f' ⟨t, Nat.lt_succ_of_lt ht⟩ = f ⟨L, Nat.lt_succ_self L⟩ := by
          simp only [f', show t ≤ L by omega, dite_true]
          congr 1; exact Fin.ext hteq
        have h2 : f' ⟨t + 1, Nat.succ_lt_succ ht⟩ = y := by
          simp only [f', show ¬ (t + 1 ≤ L) by omega, dite_false]
        rw [h1, h2, hfx]
        exact harc
    · simp only [f', show ¬ (L + 1 ≤ L) by omega, dite_false]
  have hno_aug : ∀ x ∈ A, ∀ j : Fin k, x ∉ I j → ¬ IsMultiForest G (insert x (I j)) := by
    intro x hx j hxj hforx
    rcases (Finset.mem_filter.mp hx).right with ⟨L, f, hf0, hfarc, hfx⟩
    exact no_augChain_of_max_sum G I hfor hdisj hmax L f
      ⟨hf0, hfarc, ⟨j, hfx.symm ▸ hxj, hfx.symm ▸ hforx⟩⟩
  have hA_conn : ∀ j : Fin k, ∀ x y, MultiEdgeConn G (I j ∩ A) x y ↔ MultiEdgeConn G A x y := by
    intro j x y
    constructor
    · exact multiEdgeConn_mono Finset.inter_subset_right
    · refine multiEdgeConn_of_forall_edge fun e heA => ?_
      by_cases heI : e ∈ I j
      · exact multiEdgeConn_of_mem (Finset.mem_inter.mpr ⟨heI, heA⟩)
      · have hnf := hno_aug e heA j heI
        rw [isMultiForest_insert_iff G heI] at hnf
        have hconnI : MultiEdgeConn G (I j) (G.tail e) (G.head e) := by
          by_contra hnc
          exact hnf ⟨hfor j, hnc⟩
        have hfp := (fundPath_spec (hfor j) hconnI).left
        have hsub : fundPath G (I j) (G.tail e) (G.head e) ⊆ I j ∩ A := by
          intro z hz
          have hzI : z ∈ I j := (Finset.mem_filter.mp hz).left
          have hzNc : ¬ MultiEdgeConn G ((I j).erase z) (G.tail e) (G.head e) :=
            (Finset.mem_filter.mp hz).right
          have heNotEr : e ∉ (I j).erase z := fun h => heI (Finset.mem_of_mem_erase h)
          have hsw : IsMultiForest G (insert e ((I j).erase z)) :=
            (isMultiForest_insert_iff G heNotEr).mpr
              ⟨isMultiForest_subset (hfor j) (Finset.erase_subset z (I j)), hzNc⟩
          exact Finset.mem_inter.mpr ⟨hzI, hReach_step heA ⟨j, hzI, heI, hsw⟩⟩
        exact multiEdgeConn_mono hsub hfp
  have hcard_inter : ∀ j : Fin k, (I j ∩ A).card = n - multiCompCount G A := by
    intro j
    have hcomp : multiCompCount G (I j ∩ A) = multiCompCount G A := by
      simp only [multiCompCount, hA_conn j]
    have hfor_inter : IsMultiForest G (I j ∩ A) :=
      isMultiForest_subset (hfor j) Finset.inter_subset_left
    unfold IsMultiForest at hfor_inter
    omega
  have hpart_compl : (Finset.univ : Finset (Fin k)).biUnion (fun j => I j \ A) =
      Finset.univ \ A := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨j, _, heA⟩
      exact heA
    · intro heA
      by_contra hnone
      push Not at hnone
      have heU : ∀ j : Fin k, e ∉ I j := fun j hj => heA (hnone j hj)
      have heInA : e ∈ A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, fun _ => e, ?_, ?_, rfl⟩
        · exact heU
        · intro t ht; exact absurd ht (Nat.not_lt_zero t)
      exact heA heInA
  have hsum_sdiff : (∑ j : Fin k, (I j \ A).card) = (Finset.univ \ A).card := by
    rw [← hpart_compl, Finset.card_biUnion]
    intro i _ j _ hij
    exact Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hdisj i j hij)
  refine ⟨I, A, hfor, hdisj, ?_⟩
  have hsplit : ∀ j : Fin k, (I j).card = (I j ∩ A).card + (I j \ A).card := by
    intro j
    exact (Finset.card_inter_add_card_sdiff (I j) A).symm
  simp_rw [hsplit, Finset.sum_add_distrib, hcard_inter, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, hsum_sdiff]

/-- Partition of `Fin n` into pairwise disjoint nonempty blocks covering `Fin n`. -/
@[expose] def IsFinVertPartition (n : ℕ) (P : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
    (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    (∀ v : Fin n, ∃ B ∈ P, v ∈ B)

instance instDecidableIsFinVertPartition (n : ℕ) (P : Finset (Finset (Fin n))) :
    Decidable (IsFinVertPartition n P) :=
  inferInstanceAs (Decidable ((∀ B ∈ P, B.Nonempty) ∧
    (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    (∀ v : Fin n, ∃ B ∈ P, v ∈ B)))

/-- Set of edges of `G` whose endpoints lie in different blocks of `P`. -/
@[expose] def crossMultiEdgeSet {n m : ℕ} (G : FinLoopMultigraph n m)
    (P : Finset (Finset (Fin n))) : Finset (Fin m) :=
  Finset.univ.filter fun e => ∀ B ∈ P, ¬ (G.tail e ∈ B ∧ G.head e ∈ B)

/-- Number of edges of `G` crossing between distinct blocks of `P`. -/
@[expose] def crossMultiEdgeCount {n m : ℕ} (G : FinLoopMultigraph n m)
    (P : Finset (Finset (Fin n))) : ℕ :=
  (crossMultiEdgeSet G P).card

/-- Existence of `k` pairwise edge-disjoint spanning trees of `G`. -/
@[expose] def HasDisjointSpanningTrees {n m : ℕ} (G : FinLoopMultigraph n m) (k : ℕ) : Prop :=
  ∃ T : Fin k → Finset (Fin m),
    (∀ i : Fin k, IsMultiSpanningTree G (T i)) ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (T i) (T j))

/-- Multigraph Nash-Williams–Tutte spanning-tree packing theorem (1961, `1 ≤ n`), powering the
doubled-multigraph `2G` construction in Jaeger's `8`-flow theorem. -/
theorem nash_williams_tutte_tree_packing_iff {n m : ℕ} (hn : 1 ≤ n)
    (G : FinLoopMultigraph n m) (k : ℕ) :
    HasDisjointSpanningTrees G k ↔
      ∀ P : Finset (Finset (Fin n)), IsFinVertPartition n P →
        k * (P.card - 1) ≤ crossMultiEdgeCount G P := by
  constructor
  · rintro ⟨T, hT, hdisj⟩ P ⟨hPne, hPdisj, hPcov⟩
    have htree_cross : ∀ i : Fin k, P.card - 1 ≤ (T i ∩ crossMultiEdgeSet G P).card := by
      intro i
      set F := T i \ crossMultiEdgeSet G P
      have hF_same : ∀ u v, MultiEdgeConn G F u v → ∀ B ∈ P, u ∈ B → v ∈ B := by
        intro u v huv B hBP huB
        have hwalk : ∀ d x y, MultiWalkIn G F d x y → x ∈ B → y ∈ B := by
          intro d
          induction d with
          | zero => intro x y hxy hx; exact hxy ▸ hx
          | succ d ih =>
            intro x y hxy hx
            rcases hxy with hxy | ⟨w, hw, e, heF, hend⟩
            · exact ih x y hxy hx
            · have hwB : w ∈ B := ih x w hw hx
              have heNotCr : e ∉ crossMultiEdgeSet G P := (Finset.mem_sdiff.mp heF).right
              simp only [crossMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and,
                not_forall, not_not] at heNotCr
              rcases heNotCr with ⟨B', hB'P, htB', hhB'⟩
              rcases hend with ⟨ht, hh⟩ | ⟨ht, hh⟩
              · have hBB' : B = B' := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hPdisj B hBP B' hB'P hne) hwB (ht ▸ htB')
                rw [hBB', ← hh]; exact hhB'
              · have hBB' : B = B' := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hPdisj B hBP B' hB'P hne) hwB (hh ▸ hhB')
                rw [hBB', ← ht]; exact htB'
        exact hwalk n u v huv huB
      have hcomp_ge : P.card ≤ multiCompCount G F := by
        rw [multiCompCount_eq_card_compReps]
        let f : {B : Finset (Fin n) // B ∈ P} → Fin n := fun B =>
          B.val.min' (hPne B.val B.property)
        have hfinj : Function.Injective f := by
          intro B₁ B₂ hEq
          apply Subtype.ext
          by_contra hne
          have hm1 : f B₁ ∈ B₁.val := Finset.min'_mem _ _
          have hm2 : f B₂ ∈ B₂.val := Finset.min'_mem _ _
          exact Finset.disjoint_left.mp (hPdisj B₁.val B₁.property B₂.val B₂.property hne)
            hm1 (hEq ▸ hm2)
        have hfmem : ∀ B : {B : Finset (Fin n) // B ∈ P}, f B ∈ compReps G F := by
          intro B
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
          have huB : u ∈ B.val := hF_same (f B) u hu B.val B.property (Finset.min'_mem _ _)
          exact Finset.min'_le B.val u huB
        calc
          P.card = Fintype.card {B : Finset (Fin n) // B ∈ P} := (Fintype.card_coe P).symm
          _ = ((Finset.univ : Finset {B : Finset (Fin n) // B ∈ P}).image f).card :=
            (Finset.card_image_of_injective _ hfinj).symm
          _ ≤ (compReps G F).card := Finset.card_le_card fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨B, _, rfl⟩
            exact hfmem B
      have hF_for : IsMultiForest G F := isMultiForest_subset (hT i).left Finset.sdiff_subset
      have hT_for : IsMultiForest G (T i) := (hT i).left
      have hT_comp : multiCompCount G (T i) = 1 := (hT i).right
      have hsplit : (T i ∩ crossMultiEdgeSet G P).card + F.card = (T i).card :=
        Finset.card_inter_add_card_sdiff (T i) (crossMultiEdgeSet G P)
      unfold IsMultiForest at hF_for hT_for
      omega
    have hsum_le : ∑ i : Fin k, (T i ∩ crossMultiEdgeSet G P).card ≤ crossMultiEdgeCount G P := by
      unfold crossMultiEdgeCount
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card fun e he => ?_
        rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩
        exact (Finset.mem_inter.mp hi).right
      · intro i _ j _ hij
        exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj i j hij)
    calc
      k * (P.card - 1) = ∑ _i : Fin k, (P.card - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin k, (T i ∩ crossMultiEdgeSet G P).card :=
        Finset.sum_le_sum fun i _ => htree_cross i
      _ ≤ crossMultiEdgeCount G P := hsum_le
  · intro hpart
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    · rcases edmonds_matroid_partition G with ⟨I, A, hfor, hdisj, hsum⟩
      let P : Finset (Finset (Fin n)) := (compReps G A).image (fun r => multiComp G A r)
      have hPcard : P.card = multiCompCount G A := by
        rw [multiCompCount_eq_card_compReps]
        refine Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ hEq => ?_
        have h1 : r₁ ∈ multiComp G A r₂ := hEq ▸ mem_multiComp_self G A r₁
        have hconn : MultiEdgeConn G A r₂ r₁ := (Finset.mem_filter.mp h1).right
        have := multiCompRep_eq_of_conn hconn
        rw [mem_compReps_iff.mp hr₁, mem_compReps_iff.mp hr₂] at this
        exact this.symm
      have hPpart : IsFinVertPartition n P := by
        refine ⟨?_, ?_, ?_⟩
        · intro B hB
          rcases Finset.mem_image.mp hB with ⟨r, _, rfl⟩
          exact ⟨r, mem_multiComp_self G A r⟩
        · intro B₁ hB₁ B₂ hB₂ hne
          rcases Finset.mem_image.mp hB₁ with ⟨r₁, _, rfl⟩
          rcases Finset.mem_image.mp hB₂ with ⟨r₂, _, rfl⟩
          refine Finset.disjoint_left.mpr fun v hv1 hv2 => hne ?_
          have hc1 : MultiEdgeConn G A r₁ v := (Finset.mem_filter.mp hv1).right
          have hc2 : MultiEdgeConn G A r₂ v := (Finset.mem_filter.mp hv2).right
          have h12 : MultiEdgeConn G A r₁ r₂ := multiEdgeConn_trans hc1 (multiEdgeConn_symm hc2)
          ext u
          simp only [multiComp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => multiEdgeConn_trans (multiEdgeConn_symm h12) h,
            fun h => multiEdgeConn_trans h12 h⟩
        · intro v
          refine ⟨multiComp G A (multiCompRep G A v),
            Finset.mem_image_of_mem _ (multiCompRep_mem_compReps G A v),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              multiEdgeConn_symm (multiCompRep_conn G A v)⟩⟩
      have hcross_sub : crossMultiEdgeSet G P ⊆ Finset.univ \ A := by
        intro e he
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun heA => ?_⟩
        have hnc := (Finset.mem_filter.mp he).right
        set r := multiCompRep G A (G.tail e)
        have hB : multiComp G A r ∈ P :=
          Finset.mem_image_of_mem _ (multiCompRep_mem_compReps G A (G.tail e))
        have ht : G.tail e ∈ multiComp G A r :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, multiEdgeConn_symm (multiCompRep_conn G A _)⟩
        have hh : G.head e ∈ multiComp G A r :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            multiEdgeConn_trans (multiEdgeConn_symm (multiCompRep_conn G A _))
              (multiEdgeConn_of_mem heA)⟩
        exact hnc (multiComp G A r) hB ⟨ht, hh⟩
      have hcross_le : k * (P.card - 1) ≤ (Finset.univ \ A).card :=
        le_trans (hpart P hPpart) (Finset.card_le_card hcross_sub)
      have hPpos : 1 ≤ P.card := by
        rw [hPcard]
        exact multiCompCount_pos hn G A
      have hPle : P.card ≤ n := by
        rw [hPcard, multiCompCount_eq_card_compReps]
        simpa only [Fintype.card_fin] using Finset.card_le_univ (compReps G A)
      have hsum_ge : k * (n - 1) ≤ ∑ j : Fin k, (I j).card := by
        rw [hsum, ← hPcard]
        have hmul : k * (n - P.card) + k * (P.card - 1) = k * (n - 1) := by
          rw [← Nat.mul_add]
          congr 1
          omega
        omega
      have hle_each : ∀ j : Fin k, (I j).card ≤ n - 1 := by
        intro j
        have hf := hfor j
        have hp := multiCompCount_pos hn G (I j)
        unfold IsMultiForest at hf
        omega
      have heq_each : ∀ j : Fin k, (I j).card = n - 1 := by
        intro j
        by_contra hne_j
        have hlt_j : (I j).card < n - 1 := lt_of_le_of_ne (hle_each j) hne_j
        have hsum_lt : ∑ i : Fin k, (I i).card < ∑ _i : Fin k, (n - 1) :=
          Finset.sum_lt_sum (fun i _ => hle_each i) ⟨j, Finset.mem_univ j, hlt_j⟩
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
        omega
      refine ⟨I, fun j => ⟨hfor j, ?_⟩, hdisj⟩
      have hf := hfor j
      have hc := heq_each j
      unfold IsMultiForest at hf
      omega

/-- Set of edges of `G` with exactly one endpoint in `S`. -/
@[expose] def cutMultiEdgeSet {n m : ℕ} (G : FinLoopMultigraph n m)
    (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun e =>
    (G.tail e ∈ S ∧ G.head e ∉ S) ∨ (G.tail e ∉ S ∧ G.head e ∈ S)

/-- Number of edges of `G` crossing the cut `(S, Sᶜ)`. -/
@[expose] def cutMultiEdgeCount {n m : ℕ} (G : FinLoopMultigraph n m) (S : Finset (Fin n)) : ℕ :=
  (cutMultiEdgeSet G S).card

/-- Predicate that every nonempty proper vertex cut of `G` has at least `c` crossing edges. -/
@[expose] def IsMultiKEdgeConn {n m : ℕ} (G : FinLoopMultigraph n m) (c : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → c ≤ cutMultiEdgeCount G S

instance instDecidableIsMultiKEdgeConn {n m : ℕ} (G : FinLoopMultigraph n m) (c : ℕ) :
    Decidable (IsMultiKEdgeConn G c) :=
  inferInstanceAs (Decidable (∀ S : Finset (Fin n),
    S.Nonempty → S ≠ Finset.univ → c ≤ cutMultiEdgeCount G S))

/-- Every `2 k`-edge-connected multigraph on `n ≥ 1` vertices has `k` pairwise edge-disjoint
spanning trees. -/
theorem spanning_trees_of_two_mul_edgeConn {n m : ℕ} (hn : 1 ≤ n)
    (G : FinLoopMultigraph n m) {k : ℕ} (hc : IsMultiKEdgeConn G (2 * k)) :
    HasDisjointSpanningTrees G k := by
  rw [nash_williams_tutte_tree_packing_iff hn G k]
  intro P ⟨hPne, hPdisj, hPcov⟩
  by_cases hP1 : P.card ≤ 1
  · have : P.card - 1 = 0 := by omega
    rw [this, Nat.mul_zero]
    exact Nat.zero_le _
  · have hP2 : 2 ≤ P.card := by omega
    have hsum_cut : P.card * (2 * k) ≤ ∑ B ∈ P, cutMultiEdgeCount G B := by
      have hge : ∀ B ∈ P, 2 * k ≤ cutMultiEdgeCount G B := by
        intro B hB
        refine hc B (hPne B hB) fun hBuniv => ?_
        have hlt : (P.erase B).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hB]
          omega
        rcases hlt with ⟨B', hB'⟩
        have hne : B ≠ B' := (Finset.mem_erase.mp hB').left.symm
        have hB'P : B' ∈ P := (Finset.mem_erase.mp hB').right
        rcases hPne B' hB'P with ⟨v, hvB'⟩
        have hvB : v ∈ B := hBuniv.symm ▸ Finset.mem_univ v
        exact Finset.disjoint_left.mp (hPdisj B hB B' hB'P hne) hvB hvB'
      calc
        P.card * (2 * k) = ∑ _B ∈ P, (2 * k) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ B ∈ P, cutMultiEdgeCount G B := Finset.sum_le_sum hge
    have hdouble : (∑ B ∈ P, cutMultiEdgeCount G B) = 2 * crossMultiEdgeCount G P := by
      unfold cutMultiEdgeCount crossMultiEdgeCount
      have h1 : ∀ B ∈ P, (cutMultiEdgeSet G B).card =
          ∑ e : Fin m, if e ∈ cutMultiEdgeSet G B then 1 else 0 := fun B _ => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ e : Fin m,
          (∑ B ∈ P, if e ∈ cutMultiEdgeSet G B then 1 else 0) =
            if e ∈ crossMultiEdgeSet G P then 2 else 0 := by
        intro e
        rcases hPcov (G.tail e) with ⟨Bt, hBtP, hte⟩
        rcases hPcov (G.head e) with ⟨Bh, hBhP, hhe⟩
        have huniq_t : ∀ B ∈ P, G.tail e ∈ B ↔ B = Bt := fun B hB =>
          ⟨fun h => by
            by_contra hne
            exact Finset.disjoint_left.mp (hPdisj B hB Bt hBtP hne) h hte,
           fun h => h ▸ hte⟩
        have huniq_h : ∀ B ∈ P, G.head e ∈ B ↔ B = Bh := fun B hB =>
          ⟨fun h => by
            by_contra hne
            exact Finset.disjoint_left.mp (hPdisj B hB Bh hBhP hne) h hhe,
           fun h => h ▸ hhe⟩
        by_cases hsame : Bt = Bh
        · have hnotCr : e ∉ crossMultiEdgeSet G P := by
            simp only [crossMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and,
              not_forall, not_not]
            exact ⟨Bt, hBtP, hte, hsame ▸ hhe⟩
          simp only [hnotCr, ↓reduceIte]
          refine Finset.sum_eq_zero fun B hB => ?_
          have hnotCut : e ∉ cutMultiEdgeSet G B := by
            intro hcut
            simp only [cutMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hcut
            rw [huniq_t B hB, huniq_h B hB, ← hsame] at hcut
            rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h2 h1
            · exact h1 h2
          simp only [hnotCut, ↓reduceIte]
        · have hCr : e ∈ crossMultiEdgeSet G P := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun B hB ⟨htB, hhB⟩ => ?_⟩
            have h1 := (huniq_t B hB).mp htB
            have h2 := (huniq_h B hB).mp hhB
            exact hsame (h1.symm.trans h2)
          simp only [hCr, ↓reduceIte]
          have hfilt : P.filter (fun B => e ∈ cutMultiEdgeSet G B) = {Bt, Bh} := by
            ext B
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hBP, hcut⟩
              simp only [cutMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hcut
              rw [huniq_t B hBP, huniq_h B hBP] at hcut
              rcases hcut with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Or.inl h1
              · exact Or.inr h2
            · intro hB
              rcases hB with rfl | rfl
              · refine ⟨hBtP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hte, ?_⟩⟩⟩
                intro h
                exact hsame ((huniq_h B hBtP).mp h)
              · refine ⟨hBhP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨?_, hhe⟩⟩⟩
                intro h
                exact hsame ((huniq_t B hBhP).mp h).symm
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_pair hsame]
      rw [Finset.sum_congr rfl fun e _ => h2 e, Finset.sum_ite, Finset.sum_const,
        Finset.sum_const_zero, add_zero, smul_eq_mul, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Nat.mul_comm]
    have hmul : 2 * (k * (P.card - 1)) ≤ 2 * crossMultiEdgeCount G P := by
      have h1 : 2 * (k * (P.card - 1)) ≤ P.card * (2 * k) := by
        calc
          2 * (k * (P.card - 1)) = (P.card - 1) * (2 * k) := by ring
          _ ≤ P.card * (2 * k) := Nat.mul_le_mul_right _ (Nat.sub_le P.card 1)
      omega
    omega

/-! ### 2. Veblen, Jaeger `4`- and `8`-flows, Tait, Petersen snark, and `2`-factorizations -/

/-- Undirected multigraph degree of vertex `v` (each self-loop contributes `2`). -/
@[expose] def multiVertDegree {n m : ℕ} (G : FinLoopMultigraph n m) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun e => G.tail e = v).card +
    (Finset.univ.filter fun e => G.head e = v).card

/-- Predicate that deleting edge `e` strictly increases the connected-component count of `G`. -/
@[expose] def IsBridgeMultiEdge {n m : ℕ} (G : FinLoopMultigraph n m) (e : Fin m) : Prop :=
  multiCompCount G Finset.univ < multiCompCount G (Finset.univ.erase e)

instance instDecidableIsBridgeMultiEdge {n m : ℕ} (G : FinLoopMultigraph n m) (e : Fin m) :
    Decidable (IsBridgeMultiEdge G e) :=
  inferInstanceAs (Decidable (multiCompCount G Finset.univ <
    multiCompCount G (Finset.univ.erase e)))

/-- Predicate that `G` has no bridge edge. -/
@[expose] def IsBridgelessMulti {n m : ℕ} (G : FinLoopMultigraph n m) : Prop :=
  ∀ e : Fin m, ¬ IsBridgeMultiEdge G e

instance instDecidableIsBridgelessMulti {n m : ℕ} (G : FinLoopMultigraph n m) :
    Decidable (IsBridgelessMulti G) :=
  inferInstanceAs (Decidable (∀ e : Fin m, ¬ IsBridgeMultiEdge G e))

/-- Kirchhoff flow conservation at every vertex `v : Fin n`. -/
@[expose] def IsKirchhoffFlow {n m : ℕ} (G : FinLoopMultigraph n m) {A : Type u}
    [AddCommGroup A] (φ : Fin m → A) : Prop :=
  ∀ v : Fin n,
    (∑ e ∈ Finset.univ.filter (fun e => G.tail e = v), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), φ e

/-- Nowhere-zero `A`-flow on `G`. -/
@[expose] def IsNowhereZeroGroupFlow {n m : ℕ} (G : FinLoopMultigraph n m) {A : Type u}
    [AddCommGroup A] (φ : Fin m → A) : Prop :=
  IsKirchhoffFlow G φ ∧ ∀ e : Fin m, φ e ≠ 0

/-- Existence of a nowhere-zero `A`-flow on `G`. -/
@[expose] def HasNowhereZeroGroupFlow {n m : ℕ} (G : FinLoopMultigraph n m) (A : Type u)
    [AddCommGroup A] : Prop :=
  ∃ φ : Fin m → A, IsNowhereZeroGroupFlow G φ

/-- Nowhere-zero integer `k`-flow (`1 ≤ |φ e| ≤ k - 1` on every edge). -/
@[expose] def IsNowhereZeroIntFlow {n m : ℕ} (G : FinLoopMultigraph n m) (k : ℕ)
    (φ : Fin m → ℤ) : Prop :=
  IsKirchhoffFlow G φ ∧ ∀ e : Fin m, 1 ≤ |φ e| ∧ |φ e| + 1 ≤ (k : ℤ)

/-- Existence of a nowhere-zero integer `k`-flow on `G`. -/
@[expose] def HasNowhereZeroIntFlow {n m : ℕ} (G : FinLoopMultigraph n m) (k : ℕ) : Prop :=
  ∃ φ : Fin m → ℤ, IsNowhereZeroIntFlow G k φ

/-- Re-orientation of `G` reversing the direction of all edges in `R`. -/
@[expose] def flipEdgeOrient {n m : ℕ} (G : FinLoopMultigraph n m)
    (R : Finset (Fin m)) : FinLoopMultigraph n m where
  tail e := if e ∈ R then G.head e else G.tail e
  head e := if e ∈ R then G.tail e else G.head e

/-! #### Private flow conservation, cut-sum, bridge, and Eulerian-orientation lemmas -/

private theorem isKirchhoffFlow_iff_sum_sub_eq_zero {n m : ℕ} (G : FinLoopMultigraph n m)
    {A : Type u} [AddCommGroup A] (φ : Fin m → A) :
    IsKirchhoffFlow G φ ↔
      ∀ v : Fin n,
        (∑ e : Fin m, ((if G.tail e = v then φ e else 0) -
          (if G.head e = v then φ e else 0))) = 0 := by
  unfold IsKirchhoffFlow
  refine forall_congr' fun v => ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, sub_eq_zero]

private theorem kirchhoff_cut_sum {n m : ℕ} {G : FinLoopMultigraph n m} {A : Type u}
    [AddCommGroup A] {φ : Fin m → A} (hφ : IsKirchhoffFlow G φ) (S : Finset (Fin n)) :
    (∑ e ∈ Finset.univ.filter (fun e => G.tail e ∈ S ∧ G.head e ∉ S), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => G.tail e ∉ S ∧ G.head e ∈ S), φ e := by
  have h0 : ∑ v ∈ S, ∑ e : Fin m,
      ((if G.tail e = v then φ e else 0) - (if G.head e = v then φ e else 0)) = 0 :=
    Finset.sum_eq_zero fun v _ => (isKirchhoffFlow_iff_sum_sub_eq_zero G φ).mp hφ v
  rw [Finset.sum_comm] at h0
  have hterm : ∀ e : Fin m,
      (∑ v ∈ S, ((if G.tail e = v then φ e else 0) - (if G.head e = v then φ e else 0))) =
        (if G.tail e ∈ S ∧ G.head e ∉ S then φ e else 0) -
          (if G.tail e ∉ S ∧ G.head e ∈ S then φ e else 0) := by
    intro e
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;>
      simp only [ht, hh, and_self, and_true, and_false, not_true_eq_false, not_false_eq_true,
        ↓reduceIte, sub_self, sub_zero, zero_sub]
  rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_sub_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, sub_eq_zero] at h0
  exact h0

private theorem isBridgeMultiEdge_iff_not_conn {n m : ℕ} (G : FinLoopMultigraph n m) (e : Fin m) :
    IsBridgeMultiEdge G e ↔ ¬ MultiEdgeConn G (Finset.univ.erase e) (G.tail e) (G.head e) := by
  unfold IsBridgeMultiEdge
  have hins : insert e (Finset.univ.erase e) = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ e)
  by_cases hc : MultiEdgeConn G (Finset.univ.erase e) (G.tail e) (G.head e)
  · have heq := multiCompCount_insert_of_conn G (Finset.univ.erase e) e hc
    rw [hins] at heq
    rw [heq]
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd hc h⟩
  · have hdec := multiCompCount_insert_of_not_conn G (Finset.univ.erase e) e hc
    rw [hins] at hdec
    exact ⟨fun _ => hc, fun _ => by omega⟩

private theorem isBridgelessMulti_iff_cut_ne_one {n m : ℕ} (G : FinLoopMultigraph n m) :
    IsBridgelessMulti G ↔ ∀ S : Finset (Fin n), cutMultiEdgeCount G S ≠ 1 := by
  constructor
  · intro hbr S hcard
    rcases Finset.card_eq_one.mp hcard with ⟨e, heS⟩
    have he_in : e ∈ cutMultiEdgeSet G S := heS ▸ Finset.mem_singleton_self e
    have hno_cross : ∀ x ∈ Finset.univ.erase e,
        G.tail x ∈ S ↔ G.head x ∈ S := by
      intro x hx
      have hne : x ≠ e := (Finset.mem_erase.mp hx).left
      have hnot : x ∉ cutMultiEdgeSet G S := by
        rw [heS, Finset.mem_singleton]; exact hne
      simp only [cutMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and,
        not_not] at hnot
      exact ⟨hnot.left, fun hh => by by_contra ht; exact hnot.right ht hh⟩
    have hpres : ∀ u v, MultiEdgeConn G (Finset.univ.erase e) u v → (u ∈ S ↔ v ∈ S) := by
      intro u v huv
      have hwalk : ∀ d x y, MultiWalkIn G (Finset.univ.erase e) d x y → (x ∈ S ↔ y ∈ S) := by
        intro d
        induction d with
        | zero => intro x y hxy; exact hxy ▸ Iff.rfl
        | succ d ih =>
          intro x y hxy
          rcases hxy with hxy | ⟨w, hw, x', hx', hend⟩
          · exact ih x y hxy
          · have hxw := ih x w hw
            have hxx := hno_cross x' hx'
            rcases hend with ⟨ht, hh⟩ | ⟨ht, hh⟩
            · rw [← ht] at hxw; rw [← hh]; exact hxw.trans hxx
            · rw [← hh] at hxw; rw [← ht]; exact hxw.trans hxx.symm
      exact hwalk n u v huv
    have hnc : ¬ MultiEdgeConn G (Finset.univ.erase e) (G.tail e) (G.head e) := by
      intro hc
      have hiff := hpres _ _ hc
      have hcut := (Finset.mem_filter.mp he_in).right
      rcases hcut with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact hh (hiff.mp ht)
      · exact ht (hiff.mpr hh)
    exact hbr e ((isBridgeMultiEdge_iff_not_conn G e).mpr hnc)
  · intro hne1 e hbr
    have hnc := (isBridgeMultiEdge_iff_not_conn G e).mp hbr
    set S := multiComp G (Finset.univ.erase e) (G.tail e)
    have htS : G.tail e ∈ S := mem_multiComp_self G _ _
    have hhS : G.head e ∉ S := fun h => hnc (Finset.mem_filter.mp h).right
    have hcut : cutMultiEdgeSet G S = {e} := by
      ext x
      simp only [cutMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hxe
        have hxEr : x ∈ Finset.univ.erase e := Finset.mem_erase.mpr ⟨hxe, Finset.mem_univ x⟩
        have hconn_x : MultiEdgeConn G (Finset.univ.erase e) (G.tail x) (G.head x) :=
          multiEdgeConn_of_mem hxEr
        rcases hx with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            multiEdgeConn_trans (Finset.mem_filter.mp ht).right hconn_x⟩)
        · exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            multiEdgeConn_trans (Finset.mem_filter.mp hh).right (multiEdgeConn_symm hconn_x)⟩)
      · rintro rfl
        exact Or.inl ⟨htS, hhS⟩
    exact hne1 S (by unfold cutMultiEdgeCount; rw [hcut, Finset.card_singleton])

private theorem flipEdgeOrient_involutive {n m : ℕ} (G : FinLoopMultigraph n m)
    (R : Finset (Fin m)) : flipEdgeOrient (flipEdgeOrient G R) R = G := by
  cases G with
  | mk tail head =>
    simp only [flipEdgeOrient]
    congr 1 <;> funext e <;> by_cases he : e ∈ R <;> simp only [he, ↓reduceIte]

private theorem isKirchhoffFlow_flipEdgeOrient {n m : ℕ} {G : FinLoopMultigraph n m}
    {R : Finset (Fin m)} {A : Type u} [AddCommGroup A] {φ : Fin m → A}
    (hφ : IsKirchhoffFlow G φ) :
    IsKirchhoffFlow (flipEdgeOrient G R) (fun e => if e ∈ R then -φ e else φ e) := by
  rw [isKirchhoffFlow_iff_sum_sub_eq_zero] at hφ ⊢
  intro v
  trans (∑ e : Fin m, ((if G.tail e = v then φ e else 0) - (if G.head e = v then φ e else 0)))
  · refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [flipEdgeOrient]
    by_cases he : e ∈ R
    · simp only [he, ↓reduceIte]
      by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v
      · simp only [ht, hh, ↓reduceIte, sub_self]
      · simp only [ht, hh, ↓reduceIte, zero_sub, neg_neg, sub_zero]
      · simp only [ht, hh, ↓reduceIte, sub_zero, zero_sub]
      · simp only [ht, hh, ↓reduceIte, sub_self]
    · simp only [he, ↓reduceIte]
  · exact hφ v

/-- Orientation independence of nowhere-zero `A`-flows and integer `k`-flows, plus the bridge
obstruction for every abelian group `A`. -/
theorem nowhereZeroFlow_flip_and_not_bridge {n m : ℕ} (G : FinLoopMultigraph n m)
    (R : Finset (Fin m)) (A : Type u) [AddCommGroup A] (k : ℕ) :
    (HasNowhereZeroGroupFlow (flipEdgeOrient G R) A ↔ HasNowhereZeroGroupFlow G A) ∧
      (HasNowhereZeroIntFlow (flipEdgeOrient G R) k ↔ HasNowhereZeroIntFlow G k) ∧
      (HasNowhereZeroGroupFlow G A → IsBridgelessMulti G) := by
  have hgrp : ∀ H : FinLoopMultigraph n m,
      HasNowhereZeroGroupFlow H A → HasNowhereZeroGroupFlow (flipEdgeOrient H R) A := by
    rintro H ⟨φ, hK, hnz⟩
    refine ⟨fun e => if e ∈ R then -φ e else φ e, isKirchhoffFlow_flipEdgeOrient hK, fun e => ?_⟩
    dsimp only
    split_ifs
    · exact neg_ne_zero.mpr (hnz e)
    · exact hnz e
  have hint : ∀ H : FinLoopMultigraph n m,
      HasNowhereZeroIntFlow H k → HasNowhereZeroIntFlow (flipEdgeOrient H R) k := by
    rintro H ⟨φ, hK, hbd⟩
    refine ⟨fun e => if e ∈ R then -φ e else φ e, isKirchhoffFlow_flipEdgeOrient hK, fun e => ?_⟩
    dsimp only
    split_ifs
    · simpa only [abs_neg] using hbd e
    · exact hbd e
  refine ⟨⟨fun h => flipEdgeOrient_involutive G R ▸ hgrp _ h, hgrp G⟩,
    ⟨fun h => flipEdgeOrient_involutive G R ▸ hint _ h, hint G⟩, ?_⟩
  rintro ⟨φ, hK, hnz⟩
  rw [isBridgelessMulti_iff_cut_ne_one]
  intro S hcard
  rcases Finset.card_eq_one.mp hcard with ⟨e₀, he₀⟩
  have hcut := kirchhoff_cut_sum hK S
  have he_in : e₀ ∈ cutMultiEdgeSet G S := he₀ ▸ Finset.mem_singleton_self e₀
  have hsub1 : Finset.univ.filter (fun e => G.tail e ∈ S ∧ G.head e ∉ S) ⊆ {e₀} := by
    intro e he
    rw [← he₀]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp he).right⟩
  have hsub2 : Finset.univ.filter (fun e => G.tail e ∉ S ∧ G.head e ∈ S) ⊆ {e₀} := by
    intro e he
    rw [← he₀]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp he).right⟩
  rcases (Finset.mem_filter.mp he_in).right with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have hL : Finset.univ.filter (fun e => G.tail e ∈ S ∧ G.head e ∉ S) = {e₀} := by
      refine Finset.Subset.antisymm hsub1 (Finset.singleton_subset_iff.mpr ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hh⟩
    have hR : Finset.univ.filter (fun e => G.tail e ∉ S ∧ G.head e ∈ S) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he => ?_
      have heq := Finset.mem_singleton.mp (hsub2 he)
      exact (Finset.mem_filter.mp he).right.left (heq ▸ ht)
    rw [hL, hR, Finset.sum_singleton, Finset.sum_empty] at hcut
    exact hnz e₀ hcut
  · have hL : Finset.univ.filter (fun e => G.tail e ∈ S ∧ G.head e ∉ S) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he => ?_
      have heq := Finset.mem_singleton.mp (hsub1 he)
      exact (Finset.mem_filter.mp he).right.right (heq ▸ hh)
    have hR : Finset.univ.filter (fun e => G.tail e ∉ S ∧ G.head e ∈ S) = {e₀} := by
      refine Finset.Subset.antisymm hsub2 (Finset.singleton_subset_iff.mpr ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hh⟩
    rw [hL, hR, Finset.sum_empty, Finset.sum_singleton] at hcut
    exact hnz e₀ hcut.symm

/-! #### Eulerian trail peeling and Veblen's `2`-flow theorem -/

private def subDeg {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) (v : Fin n) : ℕ :=
  (F.filter fun e => G.tail e = v).card + (F.filter fun e => G.head e = v).card

private theorem card_filter_add_card_filter_sdiff {α : Type u} [DecidableEq α]
    {C F : Finset α} (hsub : C ⊆ F) (P : α → Prop) [DecidablePred P] :
    (C.filter P).card + ((F \ C).filter P).card = (F.filter P).card := by
  rw [← Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.disjoint_sdiff),
    ← Finset.filter_union, Finset.union_sdiff_of_subset hsub]

private theorem subDeg_add_sdiff {n m : ℕ} (G : FinLoopMultigraph n m)
    {C F : Finset (Fin m)} (hsub : C ⊆ F) (v : Fin n) :
    subDeg G C v + subDeg G (F \ C) v = subDeg G F v := by
  unfold subDeg
  have h1 := card_filter_add_card_filter_sdiff hsub (fun e => G.tail e = v)
  have h2 := card_filter_add_card_filter_sdiff hsub (fun e => G.head e = v)
  omega

private theorem subDeg_flipEdgeOrient {n m : ℕ} (G : FinLoopMultigraph n m)
    (R F : Finset (Fin m)) (v : Fin n) :
    subDeg (flipEdgeOrient G R) F v = subDeg G F v := by
  unfold subDeg
  have hsum : ∀ H : FinLoopMultigraph n m,
      (F.filter fun e => H.tail e = v).card + (F.filter fun e => H.head e = v).card =
      ∑ e ∈ F, ((if H.tail e = v then 1 else 0) + (if H.head e = v then 1 else 0)) := by
    intro H
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
      smul_eq_mul, mul_one, smul_eq_mul, mul_one]
  rw [hsum (flipEdgeOrient G R), hsum G]
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only [flipEdgeOrient]
  by_cases he : e ∈ R
  · simp only [he, ↓reduceIte, Nat.add_comm]
  · simp only [he, ↓reduceIte]

private def stepSrc {n m : ℕ} (G : FinLoopMultigraph n m) (p : Fin m × Bool) : Fin n :=
  if p.snd then G.tail p.fst else G.head p.fst

private def stepDst {n m : ℕ} (G : FinLoopMultigraph n m) (p : Fin m × Bool) : Fin n :=
  if p.snd then G.head p.fst else G.tail p.fst

private def IsTrail {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) :
    Fin n → Fin n → List (Fin m × Bool) → Prop
  | s, t, [] => s = t
  | s, t, p :: L =>
      p.fst ∈ F ∧ p.fst ∉ L.map Prod.fst ∧ s = stepSrc G p ∧ IsTrail G F (stepDst G p) t L

private def trailFlow {m : ℕ} : List (Fin m × Bool) → Fin m → ℤ
  | [], _ => 0
  | p :: L, e => (if e = p.fst then (if p.snd then 1 else -1) else 0) + trailFlow L e

private theorem trailFlow_nodup {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)} :
    ∀ {s t : Fin n} {L : List (Fin m × Bool)}, IsTrail G F s t L →
      (∀ e : Fin m, e ∉ L.map Prod.fst → trailFlow L e = 0) ∧
      (∀ e : Fin m, e ∈ L.map Prod.fst → trailFlow L e = 1 ∨ trailFlow L e = -1)
  | _, _, [], _ => ⟨fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩
  | _, _, p :: L, ⟨_, hnot, _, htr⟩ => by
    rcases trailFlow_nodup htr with ⟨hzero, hpm⟩
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at he
      simp only [trailFlow, ite_eq_right_iff.mpr fun h => absurd h he.left, zero_add,
        hzero e he.right]
    · simp only [List.map_cons, List.mem_cons] at he
      rcases he with rfl | heL
      · simp only [trailFlow, ↓reduceIte, hzero p.fst hnot, add_zero]
        cases p.snd <;> simp only [↓reduceIte, Bool.false_eq_true, or_true, true_or]
      · have hne : e ≠ p.fst := fun h => hnot (h ▸ heL)
        simp only [trailFlow, ite_eq_right_iff.mpr fun h => absurd h hne, zero_add]
        exact hpm e heL

private theorem trailFlow_balance {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)} :
    ∀ {s t : Fin n} {L : List (Fin m × Bool)}, IsTrail G F s t L →
      ∀ v : Fin n,
        (∑ e : Fin m, ((if G.tail e = v then trailFlow L e else 0) -
          (if G.head e = v then trailFlow L e else 0))) =
          (if v = s then (1 : ℤ) else 0) - (if v = t then 1 else 0)
  | s, t, [], h => by
    intro v
    change s = t at h
    subst h
    simp only [trailFlow, ite_self, sub_self, Finset.sum_const_zero]
  | s, t, p :: L, ⟨_, _, hs, htr⟩ => by
    intro v
    have ih := trailFlow_balance htr v
    have hsplit : ∀ e : Fin m,
        ((if G.tail e = v then trailFlow (p :: L) e else 0) -
          (if G.head e = v then trailFlow (p :: L) e else 0)) =
        ((if G.tail e = v then (if e = p.fst then (if p.snd then (1 : ℤ) else -1) else 0) else 0) -
          (if G.head e = v then
            (if e = p.fst then (if p.snd then (1 : ℤ) else -1) else 0) else 0)) +
        ((if G.tail e = v then trailFlow L e else 0) -
          (if G.head e = v then trailFlow L e else 0)) := by
      intro e
      simp only [trailFlow]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun e _ => hsplit e, Finset.sum_add_distrib, ih]
    have hsingle : (∑ e : Fin m,
        ((if G.tail e = v then (if e = p.fst then (if p.snd then (1 : ℤ) else -1) else 0) else 0) -
          (if G.head e = v then
            (if e = p.fst then (if p.snd then (1 : ℤ) else -1) else 0) else 0))) =
        (if v = stepSrc G p then (1 : ℤ) else 0) - (if v = stepDst G p then 1 else 0) := by
      rw [Finset.sum_eq_single p.fst]
      · rcases p with ⟨pe, pd⟩
        simp only [↓reduceIte, stepSrc, stepDst]
        cases pd <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          by_cases ht : G.tail pe = v <;> by_cases hh : G.head pe = v <;>
          simp only [ht, hh, eq_comm, ↓reduceIte] <;> omega
      · intro e _ hne
        simp only [hne, ↓reduceIte, ite_self, sub_self]
      · intro h
        exact absurd (Finset.mem_univ p.fst) h
    rw [hsingle, hs]
    ring

private theorem trail_append_step {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {s t : Fin n} {L : List (Fin m × Bool)} (hL : IsTrail G F s t L)
    {p : Fin m × Bool} (hpF : p.fst ∈ F) (hpNot : p.fst ∉ L.map Prod.fst)
    (ht : t = stepSrc G p) :
    IsTrail G F s (stepDst G p) (L ++ [p]) := by
  induction L generalizing s with
  | nil =>
    change s = t at hL
    subst hL
    exact ⟨hpF, List.not_mem_nil, ht, rfl⟩
  | cons q rest ih =>
    rcases hL with ⟨hqF, hqNot, hsq, hrest⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hpNot
    refine ⟨hqF, ?_, hsq, ih hrest hpNot.right⟩
    intro hmem
    change q.fst ∈ (rest ++ [p]).map Prod.fst at hmem
    rw [List.map_append, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact hqNot h1
    · rw [List.map_cons, List.map_nil, List.mem_singleton] at h2
      exact hpNot.left h2.symm

private theorem trail_even_parity {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {s t : Fin n} {L : List (Fin m × Bool)} (hL : IsTrail G F s t L) (v : Fin n) :
    (((∑ e : Fin m, ((if G.tail e = v then trailFlow L e else 0) -
      (if G.head e = v then trailFlow L e else 0))) : ℤ) : ZMod 2) =
      (subDeg G (L.map Prod.fst).toFinset v : ZMod 2) := by
  rcases trailFlow_nodup hL with ⟨hzero, hpm⟩
  set C := (L.map Prod.fst).toFinset
  have h1 : ∀ e : Fin m, (((if G.tail e = v then trailFlow L e else 0) -
      (if G.head e = v then trailFlow L e else 0) : ℤ) : ZMod 2) =
      ((if e ∈ C ∧ G.tail e = v then (1 : ZMod 2) else 0) +
        (if e ∈ C ∧ G.head e = v then (1 : ZMod 2) else 0)) := by
    intro e
    by_cases he : e ∈ C
    · have heL : e ∈ L.map Prod.fst := List.mem_toFinset.mp he
      have hcast : ((trailFlow L e : ℤ) : ZMod 2) = 1 := by
        rcases hpm e heL with h | h <;> rw [h] <;> decide
      by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v
      · simp only [he, ht, hh, true_and, ↓reduceIte, sub_self, Int.cast_zero]
        decide
      · simp only [he, ht, hh, true_and, ↓reduceIte, sub_zero, hcast, add_zero]
      · simp only [he, ht, hh, true_and, ↓reduceIte, zero_sub, Int.cast_neg, hcast, zero_add]
        decide
      · simp only [he, ht, hh, true_and, ↓reduceIte, sub_self, Int.cast_zero, add_zero]
    · have heL : e ∉ L.map Prod.fst := fun h => he (List.mem_toFinset.mpr h)
      simp only [hzero e heL, he, false_and, ↓reduceIte, ite_self, sub_self, Int.cast_zero,
        add_zero]
  have hsum : ((∑ e : Fin m, ((if G.tail e = v then trailFlow L e else 0) -
      (if G.head e = v then trailFlow L e else 0)) : ℤ) : ZMod 2) =
      ∑ e : Fin m, (((if G.tail e = v then trailFlow L e else 0) -
        (if G.head e = v then trailFlow L e else 0) : ℤ) : ZMod 2) :=
    map_sum (Int.castRingHom (ZMod 2)) _ _
  rw [hsum, Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_add_distrib]
  unfold subDeg
  rw [Nat.cast_add]
  congr 1
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem exists_closed_trail_of_even {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (heven : ∀ v : Fin n, Even (subDeg G F v))
    (hne : F.Nonempty) :
    ∃ (s : Fin n) (L : List (Fin m × Bool)),
      L ≠ [] ∧ IsTrail G F s s L := by
  have hnodup_of_trail : ∀ {s t : Fin n} {L : List (Fin m × Bool)},
      IsTrail G F s t L → (L.map Prod.fst).Nodup ∧ (L.map Prod.fst).toFinset ⊆ F := by
    intro s t L hL
    induction L generalizing s with
    | nil => exact ⟨List.nodup_nil, Finset.empty_subset F⟩
    | cons p rest ih =>
      rcases hL with ⟨hpF, hpNot, _, hrest⟩
      rcases ih hrest with ⟨hnd, hsub⟩
      refine ⟨List.nodup_cons.mpr ⟨hpNot, hnd⟩, fun e he => ?_⟩
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at he
      rcases he with rfl | he'
      · exact hpF
      · exact hsub he'
  have hclose : ∀ (rem : ℕ) (s t : Fin n) (L : List (Fin m × Bool)),
      L ≠ [] → IsTrail G F s t L → F.card - L.length ≤ rem →
      ∃ (s' : Fin n) (L' : List (Fin m × Bool)), L' ≠ [] ∧ IsTrail G F s' s' L' := by
    intro rem
    induction rem with
    | zero =>
      intro s t L hLne hL hrem
      by_cases hst : s = t
      · exact ⟨s, L, hLne, hst ▸ hL⟩
      · exfalso
        rcases hnodup_of_trail hL with ⟨hnd, hsub⟩
        have hlen_eq : (L.map Prod.fst).toFinset.card = L.length := by
          rw [List.toFinset_card_of_nodup hnd, List.length_map]
        have hEq : (L.map Prod.fst).toFinset = F :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hpar := trail_even_parity hL t
        rw [trailFlow_balance hL t, hEq] at hpar
        simp only [Ne.symm hst, ↓reduceIte, zero_sub] at hpar
        rcases heven t with ⟨d, hd⟩
        rw [hd] at hpar
        have hzero : ((d + d : ℕ) : ZMod 2) = 0 := by
          rw [Nat.cast_add, CharTwo.add_self_eq_zero]
        rw [hzero] at hpar
        exact absurd hpar (by decide)
    | succ rem ih =>
      intro s t L hLne hL hrem
      by_cases hst : s = t
      · exact ⟨s, L, hLne, hst ▸ hL⟩
      · rcases hnodup_of_trail hL with ⟨hnd, hsub⟩
        set C := (L.map Prod.fst).toFinset
        have hC_lt : C.card = L.length := by
          rw [List.toFinset_card_of_nodup hnd, List.length_map]
        have hpar := trail_even_parity hL t
        rw [trailFlow_balance hL t] at hpar
        simp only [Ne.symm hst, ↓reduceIte, zero_sub] at hpar
        have hC_odd : (subDeg G C t : ZMod 2) = 1 := by
          rw [← hpar]; decide
        have hF_even : (subDeg G F t : ZMod 2) = 0 := by
          rcases heven t with ⟨d, hd⟩
          rw [hd, Nat.cast_add, CharTwo.add_self_eq_zero]
        have hdiff_ne : subDeg G (F \ C) t ≠ 0 := by
          intro hz
          have hadd := subDeg_add_sdiff G hsub t
          rw [hz, add_zero] at hadd
          rw [hadd, hF_even] at hC_odd
          exact absurd hC_odd (by decide)
        have hinc : ∃ e ∈ F \ C, G.tail e = t ∨ G.head e = t := by
          unfold subDeg at hdiff_ne
          by_cases h1 : 0 < ((F \ C).filter fun e => G.tail e = t).card
          · rcases Finset.card_pos.mp h1 with ⟨e, he⟩
            exact ⟨e, (Finset.mem_filter.mp he).left, Or.inl (Finset.mem_filter.mp he).right⟩
          · have h2 : 0 < ((F \ C).filter fun e => G.head e = t).card := by omega
            rcases Finset.card_pos.mp h2 with ⟨e, he⟩
            exact ⟨e, (Finset.mem_filter.mp he).left, Or.inr (Finset.mem_filter.mp he).right⟩
        rcases hinc with ⟨e, heFC, ht_or⟩
        have heF : e ∈ F := (Finset.mem_sdiff.mp heFC).left
        have heNotL : e ∉ L.map Prod.fst := fun h =>
          (Finset.mem_sdiff.mp heFC).right (List.mem_toFinset.mpr h)
        let dir : Bool := decide (G.tail e = t)
        have hsrc : t = stepSrc G (e, dir) := by
          dsimp only [stepSrc, dir]
          rcases ht_or with ht_eq | hh_eq
          · simp only [ht_eq, decide_true, ↓reduceIte]
          · by_cases ht_eq : G.tail e = t
            · simp only [ht_eq, decide_true, ↓reduceIte]
            · simp only [ht_eq, decide_false, Bool.false_eq_true, ↓reduceIte, hh_eq]
        have hL' := trail_append_step hL heF heNotL hsrc
        have hne' : L ++ [(e, dir)] ≠ [] :=
          List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _)
        have hlen' : (L ++ [(e, dir)]).length = L.length + 1 := by
          simp only [List.length_append, List.length_singleton]
        exact ih s (stepDst G (e, dir)) (L ++ [(e, dir)]) hne' hL' (by omega)
  rcases hne with ⟨e₀, he₀⟩
  have htr0 : IsTrail G F (G.tail e₀) (G.head e₀) [(e₀, true)] :=
    ⟨he₀, List.not_mem_nil, rfl, rfl⟩
  exact hclose F.card (G.tail e₀) (G.head e₀) [(e₀, true)] (List.cons_ne_nil _ _) htr0 (by omega)

private theorem exists_balanced_orient_of_even_degree {n m : ℕ} (G : FinLoopMultigraph n m) :
    ∀ (k : ℕ) (F : Finset (Fin m)), F.card ≤ k →
      (∀ v : Fin n, Even (subDeg G F v)) →
      ∃ φ : Fin m → ℤ, IsKirchhoffFlow G φ ∧
        (∀ e ∉ F, φ e = 0) ∧ (∀ e ∈ F, φ e = 1 ∨ φ e = -1)
  | 0, F, hcard, _ => by
    have hF : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨fun _ => 0, fun v => by simp only [Finset.sum_const_zero],
      fun _ _ => rfl, fun e he => absurd (hF ▸ he) (Finset.notMem_empty e)⟩
  | k + 1, F, hcard, heven => by
    by_cases hFe : F = ∅
    · refine ⟨fun _ => 0, fun v => by simp only [Finset.sum_const_zero],
        fun _ _ => rfl, fun e he => absurd (hFe ▸ he) (Finset.notMem_empty e)⟩
    · rcases exists_closed_trail_of_even G F heven (Finset.ne_empty_iff_nonempty.mp hFe) with
        ⟨s, L, hLne, hL⟩
      set C := (L.map Prod.fst).toFinset
      have hCsub : C ⊆ F := by
        have haux : ∀ {a b : Fin n} {M : List (Fin m × Bool)},
            IsTrail G F a b M → (M.map Prod.fst).toFinset ⊆ F := by
          intro a b M hM
          induction M generalizing a with
          | nil => exact Finset.empty_subset F
          | cons p rest ih =>
            rcases hM with ⟨hpF, _, _, hrest⟩
            intro e he
            simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at he
            rcases he with rfl | he'
            · exact hpF
            · exact ih hrest he'
        exact haux hL
      have hCne : C.Nonempty := by
        cases L with
        | nil => exact absurd rfl hLne
        | cons p rest =>
          exact ⟨p.fst, List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)⟩
      have hKirC : IsKirchhoffFlow G (trailFlow L) := by
        rw [isKirchhoffFlow_iff_sum_sub_eq_zero]
        intro v
        rw [trailFlow_balance hL v, sub_self]
      have hevenC : ∀ v : Fin n, Even (subDeg G C v) := by
        intro v
        have hpar := trail_even_parity hL v
        rw [trailFlow_balance hL v, sub_self, Int.cast_zero] at hpar
        have h0 : (subDeg G C v : ZMod 2) = 0 := hpar.symm
        rw [ZMod.natCast_eq_zero_iff] at h0
        rcases h0 with ⟨d, hd⟩
        exact ⟨d, by omega⟩
      have hevenRem : ∀ v : Fin n, Even (subDeg G (F \ C) v) := by
        intro v
        have hadd := subDeg_add_sdiff G hCsub v
        rcases heven v with ⟨dF, hdF⟩
        rcases hevenC v with ⟨dC, hdC⟩
        exact ⟨dF - dC, by omega⟩
      have hcardRem : (F \ C).card ≤ k := by
        rw [Finset.card_sdiff_of_subset hCsub]
        have hpos := Finset.card_pos.mpr hCne
        omega
      rcases exists_balanced_orient_of_even_degree G k (F \ C) hcardRem hevenRem with
        ⟨φ', hKir', hzero', hpm'⟩
      rcases trailFlow_nodup hL with ⟨hzeroC, hpmC⟩
      refine ⟨fun e => trailFlow L e + φ' e, ?_, ?_, ?_⟩
      · intro v
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hKirC v, hKir' v]
      · intro e heF
        dsimp only
        have heC : e ∉ L.map Prod.fst := fun h => heF (hCsub (List.mem_toFinset.mpr h))
        have heFC : e ∉ F \ C := fun h => heF (Finset.mem_sdiff.mp h).left
        rw [hzeroC e heC, hzero' e heFC, add_zero]
      · intro e heF
        dsimp only
        by_cases heC : e ∈ C
        · have heFC : e ∉ F \ C := fun h => (Finset.mem_sdiff.mp h).right heC
          rw [hzero' e heFC, add_zero]
          exact hpmC e (List.mem_toFinset.mp heC)
        · have heL : e ∉ L.map Prod.fst := fun h => heC (List.mem_toFinset.mpr h)
          rw [hzeroC e heL, zero_add]
          exact hpm' e (Finset.mem_sdiff.mpr ⟨heF, heC⟩)

/-- O. Veblen's two-flow theorem (1912): a multigraph has a nowhere-zero `2`-flow iff every vertex
has even degree. -/
theorem veblen_two_flow_iff_even_degree {n m : ℕ} (G : FinLoopMultigraph n m) :
    (HasNowhereZeroIntFlow G 2 ↔ ∀ v : Fin n, Even (multiVertDegree G v)) ∧
      (HasNowhereZeroIntFlow G 2 ↔ HasNowhereZeroGroupFlow G (ZMod 2)) := by
  have hint_to_z2 : HasNowhereZeroIntFlow G 2 → HasNowhereZeroGroupFlow G (ZMod 2) := by
    rintro ⟨φ, hK, hbd⟩
    refine ⟨fun e => (φ e : ZMod 2), fun v => ?_, fun e => ?_⟩
    · have h1 := map_sum (Int.castRingHom (ZMod 2)) φ (Finset.univ.filter fun e => G.tail e = v)
      have h2 := map_sum (Int.castRingHom (ZMod 2)) φ (Finset.univ.filter fun e => G.head e = v)
      simpa only [Int.coe_castRingHom] using h1.symm.trans ((congrArg _ (hK v)).trans h2)
    · dsimp only
      have h1 : |φ e| = 1 := by have := hbd e; omega
      rcases abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp h1 with h | h <;> rw [h] <;> decide
  have hz2_to_even : HasNowhereZeroGroupFlow G (ZMod 2) →
      ∀ v : Fin n, Even (multiVertDegree G v) := by
    rintro ⟨ψ, hK, hnz⟩ v
    have hψ1 : ∀ e : Fin m, ψ e = 1 := fun e => by
      have hne := hnz e
      generalize h : ψ e = z at hne ⊢
      fin_cases z
      · exact absurd rfl hne
      · rfl
    have hv := hK v
    simp only [hψ1, Finset.sum_const, nsmul_eq_mul, mul_one] at hv
    have h0 : (multiVertDegree G v : ZMod 2) = 0 := by
      unfold multiVertDegree
      rw [Nat.cast_add, hv, CharTwo.add_self_eq_zero]
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases h0 with ⟨d, hd⟩
    exact ⟨d, by omega⟩
  have heven_to_int : (∀ v : Fin n, Even (multiVertDegree G v)) → HasNowhereZeroIntFlow G 2 := by
    intro heven
    have hsub : ∀ v : Fin n, Even (subDeg G Finset.univ v) := heven
    rcases exists_balanced_orient_of_even_degree G m Finset.univ
        (by rw [Finset.card_univ, Fintype.card_fin]) hsub with ⟨φ, hK, _, hpm⟩
    refine ⟨φ, hK, fun e => ?_⟩
    rcases hpm e (Finset.mem_univ e) with h | h <;> rw [h] <;> decide
  exact ⟨⟨fun h => hz2_to_even (hint_to_z2 h), heven_to_int⟩,
    ⟨hint_to_z2, fun h => heven_to_int (hz2_to_even h)⟩⟩

/-! #### Binary lifting, co-tree fundamental cycles, and Jaeger's `4`-flow & `8`-flow theorems -/

private theorem exists_int_sign_flow_of_zmod2 {n m : ℕ} {G : FinLoopMultigraph n m}
    {ψ : Fin m → ZMod 2} (hK : IsKirchhoffFlow G ψ) :
    ∃ φ : Fin m → ℤ, IsKirchhoffFlow G φ ∧
      (∀ e : Fin m, ψ e = 0 → φ e = 0) ∧
      (∀ e : Fin m, ψ e ≠ 0 → φ e = 1 ∨ φ e = -1) := by
  let F : Finset (Fin m) := Finset.univ.filter fun e => ψ e ≠ 0
  have hψ_ite : ∀ e : Fin m, ψ e = if e ∈ F then 1 else 0 := by
    intro e
    by_cases h0 : ψ e = 0
    · have hnot : e ∉ F := fun h => (Finset.mem_filter.mp h).right h0
      simp only [h0, hnot, ↓reduceIte]
    · have hin : e ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      simp only [hin, ↓reduceIte]
      generalize hz : ψ e = z at h0 ⊢
      fin_cases z
      · exact absurd rfl h0
      · rfl
  have heven : ∀ v : Fin n, Even (subDeg G F v) := by
    intro v
    have hv := hK v
    have hsum_eq : ∀ (P : Fin m → Prop) [DecidablePred P],
        (∑ e ∈ Finset.univ.filter P, ψ e) = ((F.filter P).card : ZMod 2) := by
      intro P _
      rw [Finset.sum_congr rfl fun e _ => hψ_ite e, Finset.sum_ite, Finset.sum_const,
        Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
      congr 2
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [hsum_eq, hsum_eq] at hv
    have h0 : (subDeg G F v : ZMod 2) = 0 := by
      unfold subDeg
      rw [Nat.cast_add, hv, CharTwo.add_self_eq_zero]
    rw [ZMod.natCast_eq_zero_iff] at h0
    rcases h0 with ⟨d, hd⟩
    exact ⟨d, by omega⟩
  rcases exists_balanced_orient_of_even_degree G m F
      (by simpa only [Fintype.card_fin] using Finset.card_le_univ F) heven with
    ⟨φ, hKφ, hzero, hpm⟩
  refine ⟨φ, hKφ, fun e he0 => hzero e (fun h => (Finset.mem_filter.mp h).right he0),
    fun e hene => hpm e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hene⟩)⟩

private theorem exists_int_four_flow_of_zmod2_prod {n m : ℕ} {G : FinLoopMultigraph n m}
    (h : HasNowhereZeroGroupFlow G (ZMod 2 × ZMod 2)) : HasNowhereZeroIntFlow G 4 := by
  rcases h with ⟨ψ, hK, hnz⟩
  have hK1 : IsKirchhoffFlow G (fun e => (ψ e).fst) := fun v => by
    have h1 := map_sum (AddMonoidHom.fst (ZMod 2) (ZMod 2)) ψ
      (Finset.univ.filter fun e => G.tail e = v)
    have h2 := map_sum (AddMonoidHom.fst (ZMod 2) (ZMod 2)) ψ
      (Finset.univ.filter fun e => G.head e = v)
    exact h1.symm.trans ((congrArg Prod.fst (hK v)).trans h2)
  have hK2 : IsKirchhoffFlow G (fun e => (ψ e).snd) := fun v => by
    have h1 := map_sum (AddMonoidHom.snd (ZMod 2) (ZMod 2)) ψ
      (Finset.univ.filter fun e => G.tail e = v)
    have h2 := map_sum (AddMonoidHom.snd (ZMod 2) (ZMod 2)) ψ
      (Finset.univ.filter fun e => G.head e = v)
    exact h1.symm.trans ((congrArg Prod.snd (hK v)).trans h2)
  rcases exists_int_sign_flow_of_zmod2 hK1 with ⟨φ₁, hKφ₁, hz₁, hpm₁⟩
  rcases exists_int_sign_flow_of_zmod2 hK2 with ⟨φ₂, hKφ₂, hz₂, hpm₂⟩
  refine ⟨fun e => φ₁ e + 2 * φ₂ e, fun v => ?_, fun e => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hKφ₁ v, hKφ₂ v]
  · dsimp only
    by_cases h1 : (ψ e).fst = 0
    · have h2 : (ψ e).snd ≠ 0 := fun h2 => hnz e (Prod.ext h1 h2)
      rw [hz₁ e h1, zero_add]
      rcases hpm₂ e h2 with h | h <;> rw [h] <;> decide
    · by_cases h2 : (ψ e).snd = 0
      · rw [hz₂ e h2, mul_zero, add_zero]
        rcases hpm₁ e h1 with h | h <;> rw [h] <;> decide
      · rcases hpm₁ e h1 with h1' | h1' <;> rcases hpm₂ e h2 with h2' | h2' <;>
          rw [h1', h2'] <;> decide

private abbrev Z2Cube := ZMod 2 × ZMod 2 × ZMod 2

private theorem exists_int_eight_flow_of_z2Cube {n m : ℕ} {G : FinLoopMultigraph n m}
    (h : HasNowhereZeroGroupFlow G Z2Cube) : HasNowhereZeroIntFlow G 8 := by
  rcases h with ⟨ψ, hK, hnz⟩
  have hK1 : IsKirchhoffFlow G (fun e => (ψ e).fst) := fun v => by
    have h1 := map_sum (AddMonoidHom.fst (ZMod 2) (ZMod 2 × ZMod 2)) ψ
      (Finset.univ.filter fun e => G.tail e = v)
    have h2 := map_sum (AddMonoidHom.fst (ZMod 2) (ZMod 2 × ZMod 2)) ψ
      (Finset.univ.filter fun e => G.head e = v)
    exact h1.symm.trans ((congrArg Prod.fst (hK v)).trans h2)
  have hK2 : IsKirchhoffFlow G (fun e => (ψ e).snd.fst) := fun v => by
    let p2 : Z2Cube →+ ZMod 2 :=
      (AddMonoidHom.fst (ZMod 2) (ZMod 2)).comp (AddMonoidHom.snd (ZMod 2) (ZMod 2 × ZMod 2))
    have h1 := map_sum p2 ψ (Finset.univ.filter fun e => G.tail e = v)
    have h2 := map_sum p2 ψ (Finset.univ.filter fun e => G.head e = v)
    exact h1.symm.trans ((congrArg p2 (hK v)).trans h2)
  have hK3 : IsKirchhoffFlow G (fun e => (ψ e).snd.snd) := fun v => by
    let p3 : Z2Cube →+ ZMod 2 :=
      (AddMonoidHom.snd (ZMod 2) (ZMod 2)).comp (AddMonoidHom.snd (ZMod 2) (ZMod 2 × ZMod 2))
    have h1 := map_sum p3 ψ (Finset.univ.filter fun e => G.tail e = v)
    have h2 := map_sum p3 ψ (Finset.univ.filter fun e => G.head e = v)
    exact h1.symm.trans ((congrArg p3 (hK v)).trans h2)
  rcases exists_int_sign_flow_of_zmod2 hK1 with ⟨φ₁, hKφ₁, hz₁, hpm₁⟩
  rcases exists_int_sign_flow_of_zmod2 hK2 with ⟨φ₂, hKφ₂, hz₂, hpm₂⟩
  rcases exists_int_sign_flow_of_zmod2 hK3 with ⟨φ₃, hKφ₃, hz₃, hpm₃⟩
  refine ⟨fun e => φ₁ e + 2 * φ₂ e + 4 * φ₃ e, fun v => ?_, fun e => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hKφ₁ v, hKφ₂ v, hKφ₃ v]
  · dsimp only
    have htri : ∀ (a b c : ℤ), (a = 0 ∨ a = 1 ∨ a = -1) → (b = 0 ∨ b = 1 ∨ b = -1) →
        (c = 0 ∨ c = 1 ∨ c = -1) → ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
        1 ≤ |a + 2 * b + 4 * c| ∧ |a + 2 * b + 4 * c| + 1 ≤ (8 : ℤ) := by
      rintro a b c (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) hne <;>
        first | exact absurd ⟨rfl, rfl, rfl⟩ hne | decide
    have ha : φ₁ e = 0 ∨ φ₁ e = 1 ∨ φ₁ e = -1 := by
      by_cases h1 : (ψ e).fst = 0
      · exact Or.inl (hz₁ e h1)
      · exact Or.inr (hpm₁ e h1)
    have hb : φ₂ e = 0 ∨ φ₂ e = 1 ∨ φ₂ e = -1 := by
      by_cases h2 : (ψ e).snd.fst = 0
      · exact Or.inl (hz₂ e h2)
      · exact Or.inr (hpm₂ e h2)
    have hc : φ₃ e = 0 ∨ φ₃ e = 1 ∨ φ₃ e = -1 := by
      by_cases h3 : (ψ e).snd.snd = 0
      · exact Or.inl (hz₃ e h3)
      · exact Or.inr (hpm₃ e h3)
    refine htri (φ₁ e) (φ₂ e) (φ₃ e) ha hb hc fun ⟨h1, h2, h3⟩ => hnz e ?_
    have hz1 : (ψ e).fst = 0 := by
      by_contra hn; rcases hpm₁ e hn with hp | hp <;> omega
    have hz2 : (ψ e).snd.fst = 0 := by
      by_contra hn; rcases hpm₂ e hn with hp | hp <;> omega
    have hz3 : (ψ e).snd.snd = 0 := by
      by_contra hn; rcases hpm₃ e hn with hp | hp <;> omega
    exact Prod.ext hz1 (Prod.ext hz2 hz3)

private theorem exists_incident_of_conn_ne {n m : ℕ} {G : FinLoopMultigraph n m}
    {F : Finset (Fin m)} {u v : Fin n} (hconn : MultiEdgeConn G F u v) (hne : u ≠ v) :
    ∃ e ∈ F, G.tail e = u ∨ G.head e = u := by
  have hwalk : ∀ d x y, MultiWalkIn G F d x y → x ≠ y →
      ∃ e ∈ F, G.tail e = x ∨ G.head e = x := by
    intro d
    induction d with
    | zero => intro x y hxy hne'; exact absurd hxy hne'
    | succ d ih =>
      intro x y hxy hne'
      rcases hxy with hxy | ⟨w, hw, e, heF, hend⟩
      · exact ih x y hxy hne'
      · by_cases hxw : x = w
        · subst hxw
          rcases hend with ⟨ht, _⟩ | ⟨_, hh⟩
          · exact ⟨e, heF, Or.inl ht⟩
          · exact ⟨e, heF, Or.inr hh⟩
        · exact ih x w hw hxw
  exact hwalk n u v hconn hne

private theorem subDeg_insert_of_notMem {n m : ℕ} (G : FinLoopMultigraph n m)
    {F : Finset (Fin m)} {e : Fin m} (he : e ∉ F) (x : Fin n) :
    subDeg G (insert e F) x =
      subDeg G F x + (if G.tail e = x then 1 else 0) + (if G.head e = x then 1 else 0) := by
  unfold subDeg
  have hfilt : ∀ (P : Fin m → Prop) [DecidablePred P],
      ((insert e F).filter P).card = (F.filter P).card + if P e then 1 else 0 := by
    intro P _
    rw [Finset.filter_insert]
    split_ifs with hP
    · rw [Finset.card_insert_of_notMem (fun h => he (Finset.mem_filter.mp h).left)]
    · rw [add_zero]
  have h1 := hfilt (fun y => G.tail y = x)
  have h2 := hfilt (fun y => G.head y = x)
  omega

private theorem fundPath_deg_parity {n m : ℕ} (G : FinLoopMultigraph n m) :
    ∀ (k : ℕ) (P : Finset (Fin m)) (u v : Fin n), P.card ≤ k →
      IsMultiForest G P → MultiEdgeConn G P u v →
      (∀ y ∈ P, ¬ MultiEdgeConn G (P.erase y) u v) →
      ∀ x : Fin n, (subDeg G P x : ZMod 2) =
        (if x = u then (1 : ZMod 2) else 0) + (if x = v then 1 else 0)
  | 0, P, u, v, hcard, _, hconn, _, x => by
    have hP : P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hP
    have huv : u = v := by
      by_contra hne
      rcases exists_incident_of_conn_ne hconn hne with ⟨e, he, _⟩
      exact Finset.notMem_empty e he
    subst huv
    unfold subDeg
    simp only [Finset.filter_empty, Finset.card_empty, add_zero, Nat.cast_zero,
      CharTwo.add_self_eq_zero]
  | k + 1, P, u, v, hcard, hfor, hconn, hmin, x => by
    by_cases huv : u = v
    · subst huv
      have hP : P = ∅ := Finset.eq_empty_of_forall_notMem fun y hy =>
        hmin y hy (multiEdgeConn_refl G (P.erase y) u)
      subst hP
      unfold subDeg
      simp only [Finset.filter_empty, Finset.card_empty, add_zero, Nat.cast_zero,
        CharTwo.add_self_eq_zero]
    · rcases exists_incident_of_conn_ne hconn huv with ⟨e₁, he₁P, hinc⟩
      set w := if G.tail e₁ = u then G.head e₁ else G.tail e₁
      have hends : (G.tail e₁ = u ∧ G.head e₁ = w) ∨ (G.tail e₁ = w ∧ G.head e₁ = u) := by
        rcases hinc with ht | hh
        · exact Or.inl ⟨ht, by simp only [w, ht, ↓reduceIte]⟩
        · by_cases ht : G.tail e₁ = u
          · exact Or.inl ⟨ht, by simp only [w, ht, ↓reduceIte]⟩
          · exact Or.inr ⟨by simp only [w, ht, ↓reduceIte], hh⟩
      set P' := P.erase e₁
      have hP'_for : IsMultiForest G P' := isMultiForest_subset hfor (Finset.erase_subset e₁ P)
      have hP'_card : P'.card ≤ k := by
        have hlt : P'.card < P.card := Finset.card_erase_lt_of_mem he₁P
        omega
      have hnot_uw : ¬ MultiEdgeConn G P' u w := by
        have hacyc := (isMultiForest_iff_acyclic G P).mp hfor e₁ he₁P
        rcases hends with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · rwa [← ht, ← hh]
        · intro hc; exact hacyc (ht.symm ▸ hh.symm ▸ multiEdgeConn_symm hc)
      have hP'_wv : MultiEdgeConn G P' w v := by
        have hins : MultiEdgeConn G (insert e₁ P') u v := by rwa [Finset.insert_erase he₁P]
        rw [multiEdgeConn_insert_iff] at hins
        rcases hins with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd h0 (hmin e₁ he₁P)
        · rcases hends with ⟨_, hh⟩ | ⟨ht, _⟩
          · rwa [← hh]
          · exact absurd (ht ▸ h1) hnot_uw
        · rcases hends with ⟨_, hh⟩ | ⟨ht, _⟩
          · exact absurd (hh ▸ h1) hnot_uw
          · rwa [← ht]
      have hP'_min : ∀ y ∈ P', ¬ MultiEdgeConn G (P'.erase y) w v := by
        intro y hy hc
        have hyP : y ∈ P := Finset.mem_of_mem_erase hy
        have hne : y ≠ e₁ := (Finset.mem_erase.mp hy).left
        have hsub : insert e₁ (P'.erase y) ⊆ P.erase y := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_erase.mpr ⟨Ne.symm hne, he₁P⟩
          · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz').left,
              Finset.mem_of_mem_erase (Finset.mem_erase.mp hz').right⟩
        have huw : MultiEdgeConn G (insert e₁ (P'.erase y)) u w := by
          have hm := multiEdgeConn_of_mem (G := G) (Finset.mem_insert_self e₁ (P'.erase y))
          rcases hends with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · rwa [← ht, ← hh]
          · exact multiEdgeConn_symm (ht ▸ hh ▸ hm)
        have hwv := multiEdgeConn_mono (Finset.subset_insert e₁ (P'.erase y)) hc
        exact hmin y hyP (multiEdgeConn_mono hsub (multiEdgeConn_trans huw hwv))
      have ih := fundPath_deg_parity G k P' w v hP'_card hP'_for hP'_wv hP'_min x
      have hdeg := subDeg_insert_of_notMem G (Finset.notMem_erase e₁ P) x
      rw [Finset.insert_erase he₁P] at hdeg
      rw [hdeg, Nat.cast_add, Nat.cast_add, ih]
      have hpair : ((if G.tail e₁ = x then 1 else 0 : ℕ) : ZMod 2) +
          ((if G.head e₁ = x then 1 else 0 : ℕ) : ZMod 2) =
          (if x = u then (1 : ZMod 2) else 0) + (if x = w then 1 else 0) := by
        have hflip : ∀ y : Fin n, ((if y = x then 1 else 0 : ℕ) : ZMod 2) =
            if x = y then 1 else 0 := by
          intro y
          by_cases h : x = y
          · simp only [h, ↓reduceIte, Nat.cast_one]
          · simp only [h, Ne.symm h, ↓reduceIte, Nat.cast_zero]
        rcases hends with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · rw [ht, hh, hflip u, hflip w]
        · rw [ht, hh, hflip w, hflip u, add_comm]
      rw [add_assoc, hpair]
      have hw0 : (if x = w then (1 : ZMod 2) else 0) + (if x = w then 1 else 0) = 0 :=
        CharTwo.add_self_eq_zero _
      calc
        ((if x = w then (1 : ZMod 2) else 0) + (if x = v then 1 else 0)) +
            ((if x = u then 1 else 0) + (if x = w then 1 else 0))
          = ((if x = w then 1 else 0) + (if x = w then 1 else 0)) +
              ((if x = u then 1 else 0) + (if x = v then 1 else 0)) := by ring
        _ = (if x = u then 1 else 0) + (if x = v then 1 else 0) := by rw [hw0, zero_add]

private theorem multiEdgeConn_of_compCount_eq_one {n m : ℕ} {G : FinLoopMultigraph n m}
    {S : Finset (Fin m)} (h1 : multiCompCount G S = 1) (u v : Fin n) :
    MultiEdgeConn G S u v := by
  rcases Finset.card_eq_one.mp h1 with ⟨r, hr⟩
  have hu : multiCompRep G S u = r :=
    Finset.mem_singleton.mp (hr ▸ multiCompRep_mem_compReps G S u)
  have hv : multiCompRep G S v = r :=
    Finset.mem_singleton.mp (hr ▸ multiCompRep_mem_compReps G S v)
  exact multiCompRep_eq_iff.mp (hu.trans hv.symm)

private theorem isKirchhoffFlow_indicator_zmod2 {n m : ℕ} {G : FinLoopMultigraph n m}
    {C : Finset (Fin m)} (heven : ∀ v : Fin n, (subDeg G C v : ZMod 2) = 0) :
    IsKirchhoffFlow G (fun e => if e ∈ C then (1 : ZMod 2) else 0) := by
  intro v
  have hsum : ∀ (P : Fin m → Prop) [DecidablePred P],
      (∑ e ∈ Finset.univ.filter P, if e ∈ C then (1 : ZMod 2) else 0) =
        ((C.filter P).card : ZMod 2) := by
    intro P _
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    congr 2
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  rw [hsum, hsum]
  have hv := heven v
  unfold subDeg at hv
  rw [Nat.cast_add] at hv
  have hneg : ∀ a b : ZMod 2, a + b = 0 → a = b := by
    intro a b hab
    calc
      a = a + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (a + b) + b := by rw [add_assoc]
      _ = b := by rw [hab, zero_add]
  exact hneg _ _ hv

private theorem exists_cotree_zmod2_flow {n m : ℕ} {G : FinLoopMultigraph n m}
    {S : Finset (Fin m)} (hS : IsMultiSpanningTree G S) :
    ∃ φ : Fin m → ZMod 2, IsKirchhoffFlow G φ ∧ ∀ e : Fin m, e ∉ S → φ e = 1 := by
  let cyc (e : Fin m) : Finset (Fin m) := insert e (fundPath G S (G.tail e) (G.head e))
  have hcyc_kir : ∀ e ∈ Finset.univ \ S,
      IsKirchhoffFlow G (fun x => if x ∈ cyc e then (1 : ZMod 2) else 0) := by
    intro e he
    have heS : e ∉ S := (Finset.mem_sdiff.mp he).right
    have hconn : MultiEdgeConn G S (G.tail e) (G.head e) :=
      multiEdgeConn_of_compCount_eq_one hS.right _ _
    have hfp := fundPath_spec hS.left hconn
    have hfp_sub : fundPath G S (G.tail e) (G.head e) ⊆ S := Finset.filter_subset _ _
    have hfp_for : IsMultiForest G (fundPath G S (G.tail e) (G.head e)) :=
      isMultiForest_subset hS.left hfp_sub
    have he_not_fp : e ∉ fundPath G S (G.tail e) (G.head e) := fun h => heS (hfp_sub h)
    refine isKirchhoffFlow_indicator_zmod2 fun v => ?_
    have hpar := fundPath_deg_parity G m (fundPath G S (G.tail e) (G.head e))
      (G.tail e) (G.head e)
      (by simpa only [Fintype.card_fin] using
        Finset.card_le_univ (fundPath G S (G.tail e) (G.head e)))
      hfp_for hfp.left hfp.right v
    have hdeg := subDeg_insert_of_notMem G he_not_fp v
    change subDeg G (cyc e) v = _ at hdeg
    rw [hdeg, Nat.cast_add, Nat.cast_add, hpar]
    have h1 : ((if G.tail e = v then 1 else 0 : ℕ) : ZMod 2) =
        if v = G.tail e then 1 else 0 := by
      by_cases h : G.tail e = v
      · simp only [h, ↓reduceIte, Nat.cast_one]
      · simp only [h, Ne.symm h, ↓reduceIte, Nat.cast_zero]
    have h2 : ((if G.head e = v then 1 else 0 : ℕ) : ZMod 2) =
        if v = G.head e then 1 else 0 := by
      by_cases h : G.head e = v
      · simp only [h, ↓reduceIte, Nat.cast_one]
      · simp only [h, Ne.symm h, ↓reduceIte, Nat.cast_zero]
    rw [h1, h2]
    have ht0 := CharTwo.add_self_eq_zero (if v = G.tail e then (1 : ZMod 2) else 0)
    have hh0 := CharTwo.add_self_eq_zero (if v = G.head e then (1 : ZMod 2) else 0)
    calc
      ((if v = G.tail e then (1 : ZMod 2) else 0) + (if v = G.head e then 1 else 0)) +
          (if v = G.tail e then 1 else 0) + (if v = G.head e then 1 else 0)
        = ((if v = G.tail e then 1 else 0) + (if v = G.tail e then 1 else 0)) +
            ((if v = G.head e then 1 else 0) + (if v = G.head e then 1 else 0)) := by ring
      _ = 0 := by rw [ht0, hh0, add_zero]
  let φ : Fin m → ZMod 2 := fun x =>
    ∑ e ∈ Finset.univ \ S, if x ∈ cyc e then (1 : ZMod 2) else 0
  refine ⟨φ, fun v => ?_, fun x hxS => ?_⟩
  · dsimp only [φ]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter (fun e => G.head e = v))]
    exact Finset.sum_congr rfl fun e he => hcyc_kir e he v
  · dsimp only [φ]
    rw [Finset.sum_eq_single x]
    · simp only [cyc, Finset.mem_insert_self, ↓reduceIte]
    · intro e he hne
      have hnot : x ∉ cyc e := by
        simp only [cyc, Finset.mem_insert, not_or]
        exact ⟨Ne.symm hne, fun h => hxS (Finset.filter_subset _ _ h)⟩
      simp only [hnot, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩) h

private theorem isKirchhoffFlow_prod {n m : ℕ} {G : FinLoopMultigraph n m}
    {A B : Type u} [AddCommGroup A] [AddCommGroup B] {φ₁ : Fin m → A} {φ₂ : Fin m → B}
    (h1 : IsKirchhoffFlow G φ₁) (h2 : IsKirchhoffFlow G φ₂) :
    IsKirchhoffFlow G (fun e => (φ₁ e, φ₂ e)) := fun v =>
  Prod.ext
    ((map_sum (AddMonoidHom.fst A B) (fun e => (φ₁ e, φ₂ e)) _).trans
      ((h1 v).trans (map_sum (AddMonoidHom.fst A B) (fun e => (φ₁ e, φ₂ e)) _).symm))
    ((map_sum (AddMonoidHom.snd A B) (fun e => (φ₁ e, φ₂ e)) _).trans
      ((h2 v).trans (map_sum (AddMonoidHom.snd A B) (fun e => (φ₁ e, φ₂ e)) _).symm))

/-- F. Jaeger's `4`-flow theorem (1976): every `4`-edge-connected multigraph admits both a
nowhere-zero `ZMod 2 × ZMod 2` flow and a nowhere-zero integer `4`-flow. -/
theorem jaeger_four_flow_theorem {n m : ℕ} (G : FinLoopMultigraph n m)
    (hconn : IsMultiKEdgeConn G 4) :
    HasNowhereZeroGroupFlow G (ZMod 2 × ZMod 2) ∧ HasNowhereZeroIntFlow G 4 := by
  have hgrp : HasNowhereZeroGroupFlow G (ZMod 2 × ZMod 2) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨fun e => Fin.elim0 (G.tail e), fun v => Fin.elim0 v, fun e => Fin.elim0 (G.tail e)⟩
    · rcases spanning_trees_of_two_mul_edgeConn hn G (k := 2) hconn with ⟨T, hT, hdisj⟩
      rcases exists_cotree_zmod2_flow (hT 0) with ⟨φ₀, hK₀, hnz₀⟩
      rcases exists_cotree_zmod2_flow (hT 1) with ⟨φ₁, hK₁, hnz₁⟩
      refine ⟨fun e => (φ₀ e, φ₁ e), isKirchhoffFlow_prod hK₀ hK₁, fun e => ?_⟩
      · intro h0
        have h00 : φ₀ e = 0 := congrArg Prod.fst h0
        have h01 : φ₁ e = 0 := congrArg Prod.snd h0
        by_cases he0 : e ∈ T 0
        · have he1 : e ∉ T 1 := Finset.disjoint_left.mp (hdisj 0 1 (by decide)) he0
          exact absurd (h01.symm.trans (hnz₁ e he1)) (by decide)
        · exact absurd (h00.symm.trans (hnz₀ e he0)) (by decide)
  exact ⟨hgrp, exists_int_four_flow_of_zmod2_prod hgrp⟩

/-! #### Jaeger's universal `8`-flow theorem (`iff` bridgeless) -/

private theorem z2Cube_add_self (x : Z2Cube) : x + x = 0 := by
  rcases x with ⟨a, b, c⟩
  exact Prod.ext (CharTwo.add_self_eq_zero a)
    (Prod.ext (CharTwo.add_self_eq_zero b) (CharTwo.add_self_eq_zero c))

private theorem z2Cube_neg_eq (x : Z2Cube) : -x = x := by
  rcases x with ⟨a, b, c⟩
  exact Prod.ext (CharTwo.neg_eq a) (Prod.ext (CharTwo.neg_eq b) (CharTwo.neg_eq c))

private theorem isKirchhoffFlow_z2Cube_iff {n m : ℕ} (G : FinLoopMultigraph n m)
    (φ : Fin m → Z2Cube) :
    IsKirchhoffFlow G φ ↔
      ∀ v : Fin n, (∑ e : Fin m, ((if G.tail e = v then φ e else 0) +
        (if G.head e = v then φ e else 0))) = 0 := by
  rw [isKirchhoffFlow_iff_sum_sub_eq_zero]
  refine forall_congr' fun v => ?_
  have hcongr : ∀ e : Fin m,
      ((if G.tail e = v then φ e else 0) - (if G.head e = v then φ e else 0)) =
        (if G.tail e = v then φ e else 0) + (if G.head e = v then φ e else 0) := by
    intro e
    rw [sub_eq_add_neg, z2Cube_neg_eq]
  rw [Finset.sum_congr rfl fun e _ => hcongr e]

private def mulBit (b : ZMod 2) (c : Z2Cube) : Z2Cube :=
  (b * c.fst, b * c.snd.fst, b * c.snd.snd)

private def z2CubeLin (c0 c1 c2 : Z2Cube) : Z2Cube →+ Z2Cube where
  toFun v := mulBit v.fst c0 + mulBit v.snd.fst c1 + mulBit v.snd.snd c2
  map_zero' := by
    simp only [Prod.fst_zero, Prod.snd_zero, mulBit, zero_mul]; rfl
  map_add' x y := by
    rcases x with ⟨x1, x2, x3⟩
    rcases y with ⟨y1, y2, y3⟩
    rcases c0 with ⟨a1, a2, a3⟩
    rcases c1 with ⟨b1, b2, b3⟩
    rcases c2 with ⟨d1, d2, d3⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Prod.fst_add, Prod.snd_add, mulBit] <;> ring

private def z2CubeToStd : Z2Cube → (Z2Cube →+ Z2Cube)
  | (1, 0, 0) => z2CubeLin (1, 0, 0) (0, 1, 0) (0, 0, 1)
  | (0, 1, 0) => z2CubeLin (0, 1, 0) (1, 0, 0) (0, 0, 1)
  | (0, 0, 1) => z2CubeLin (0, 0, 1) (0, 1, 0) (1, 0, 0)
  | (1, 1, 0) => z2CubeLin (1, 1, 0) (0, 1, 0) (0, 0, 1)
  | (1, 0, 1) => z2CubeLin (1, 0, 1) (0, 1, 0) (0, 0, 1)
  | (1, 1, 1) => z2CubeLin (1, 1, 1) (0, 1, 0) (0, 0, 1)
  | (0, 1, 1) => z2CubeLin (0, 1, 1) (1, 0, 0) (0, 0, 1)
  | (0, 0, 0) => z2CubeLin (1, 0, 0) (0, 1, 0) (0, 0, 1)

private def z2CubeFromStd (x : Z2Cube) : Z2Cube →+ Z2Cube :=
  if x = (0, 1, 1) then z2CubeLin (0, 1, 0) (1, 0, 1) (0, 0, 1) else z2CubeToStd x

private theorem z2Cube_aut_trans (a b : Z2Cube) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ f : Z2Cube →+ Z2Cube, (∀ x : Z2Cube, x ≠ 0 → f x ≠ 0) ∧ f b = a := by
  have h1 : ∀ a' : Z2Cube, a' ≠ 0 →
      (∀ x : Z2Cube, x ≠ 0 → z2CubeToStd a' x ≠ 0) ∧ z2CubeToStd a' (1, 0, 0) = a' := by
    decide
  have h2 : ∀ b' : Z2Cube, b' ≠ 0 →
      (∀ x : Z2Cube, x ≠ 0 → z2CubeFromStd b' x ≠ 0) ∧ z2CubeFromStd b' b' = (1, 0, 0) := by
    decide
  refine ⟨(z2CubeToStd a).comp (z2CubeFromStd b), fun x hx => ?_, ?_⟩
  · exact (h1 a ha).left _ ((h2 b hb).left x hx)
  · simp only [AddMonoidHom.comp_apply, (h2 b hb).right, (h1 a ha).right]

private def doubleMulti {n m : ℕ} (G : FinLoopMultigraph n m) : FinLoopMultigraph n (2 * m) where
  tail k := G.tail ⟨k.val / 2, by omega⟩
  head k := G.head ⟨k.val / 2, by omega⟩

private theorem cutMultiEdgeCount_doubleMulti {n m : ℕ} (G : FinLoopMultigraph n m)
    (S : Finset (Fin n)) :
    cutMultiEdgeCount (doubleMulti G) S = 2 * cutMultiEdgeCount G S := by
  unfold cutMultiEdgeCount
  have hcard : (cutMultiEdgeSet (doubleMulti G) S).card =
      ((Finset.univ : Finset (Fin 2)) ×ˢ cutMultiEdgeSet G S).card := by
    refine Finset.card_bij
      (fun (k : Fin (2 * m)) _ => ((⟨k.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2),
        (⟨k.val / 2, by omega⟩ : Fin m))) ?_ ?_ ?_
    · intro k hk
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).right⟩
    · intro k₁ _ k₂ _ hEq
      have hm := congrArg (fun p => p.fst.val) hEq
      have hd := congrArg (fun p => p.snd.val) hEq
      dsimp only at hm hd
      exact Fin.ext (by omega)
    · rintro ⟨b, e⟩ hbe
      have he := (Finset.mem_product.mp hbe).right
      let k : Fin (2 * m) := ⟨2 * e.val + b.val, by omega⟩
      refine ⟨k, ?_, ?_⟩
      · have hkdiv : (⟨k.val / 2, by omega⟩ : Fin m) = e := Fin.ext (by dsimp [k]; omega)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa only [doubleMulti, hkdiv] using (Finset.mem_filter.mp he).right
      · exact Prod.ext (Fin.ext (by dsimp [k]; omega)) (Fin.ext (by dsimp [k]; omega))
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private theorem jaeger_eight_flow_of_three_edgeConn {n m : ℕ} (hn : 1 ≤ n)
    (G : FinLoopMultigraph n m) (hconn : IsMultiKEdgeConn G 3) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  have hconn2 : IsMultiKEdgeConn (doubleMulti G) (2 * 3) := by
    intro S hSne hSuniv
    rw [cutMultiEdgeCount_doubleMulti]
    have := hconn S hSne hSuniv
    omega
  rcases spanning_trees_of_two_mul_edgeConn hn (doubleMulti G) hconn2 with ⟨T, hT, hdisj⟩
  let proj : Fin (2 * m) → Fin m := fun k => ⟨k.val / 2, by omega⟩
  let S : Fin 3 → Finset (Fin m) := fun i => (T i).image proj
  have hS_tree : ∀ i : Fin 3, IsMultiSpanningTree G (S i) := by
    intro i
    have hinj : Set.InjOn proj (T i : Set (Fin (2 * m))) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      by_contra hne
      have hk₁' : k₁ ∈ T i := hk₁
      have hk₂' : k₂ ∈ T i := hk₂
      have hk₂_er : k₂ ∈ (T i).erase k₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hk₂'⟩
      have hconn_k : MultiEdgeConn (doubleMulti G) ((T i).erase k₁)
          ((doubleMulti G).tail k₁) ((doubleMulti G).head k₁) := by
        have ht : (doubleMulti G).tail k₁ = (doubleMulti G).tail k₂ := by
          dsimp only [doubleMulti]; congr 1
        have hh : (doubleMulti G).head k₁ = (doubleMulti G).head k₂ := by
          dsimp only [doubleMulti]; congr 1
        rw [ht, hh]
        exact multiEdgeConn_of_mem hk₂_er
      exact (isMultiForest_iff_acyclic (doubleMulti G) (T i)).mp (hT i).left k₁ hk₁' hconn_k
    have hcard : (S i).card = (T i).card := Finset.card_image_of_injOn hinj
    have hadj : ∀ u v, MultiEdgeAdj G (S i) u v ↔ MultiEdgeAdj (doubleMulti G) (T i) u v := by
      intro u v
      constructor
      · rintro ⟨e, he, hend⟩
        rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
        exact ⟨k, hk, hend⟩
      · rintro ⟨k, hk, hend⟩
        exact ⟨proj k, Finset.mem_image_of_mem proj hk, hend⟩
    have hwalk : ∀ d u v, MultiWalkIn G (S i) d u v ↔ MultiWalkIn (doubleMulti G) (T i) d u v := by
      intro d
      induction d with
      | zero => intro u v; exact Iff.rfl
      | succ d ih =>
        intro u v
        simp only [MultiWalkIn, ih, hadj]
    have hcomp : multiCompCount G (S i) = multiCompCount (doubleMulti G) (T i) := by
      unfold multiCompCount MultiEdgeConn
      congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hwalk]
    refine ⟨?_, ?_⟩
    · unfold IsMultiForest
      rw [hcard, hcomp]
      exact (hT i).left
    · rw [hcomp]
      exact (hT i).right
  rcases exists_cotree_zmod2_flow (hS_tree 0) with ⟨φ₀, hK₀, hnz₀⟩
  rcases exists_cotree_zmod2_flow (hS_tree 1) with ⟨φ₁, hK₁, hnz₁⟩
  rcases exists_cotree_zmod2_flow (hS_tree 2) with ⟨φ₂, hK₂, hnz₂⟩
  refine ⟨fun e => (φ₀ e, φ₁ e, φ₂ e),
    isKirchhoffFlow_prod hK₀ (isKirchhoffFlow_prod hK₁ hK₂), fun e => ?_⟩
  · intro h0
    have h00 : φ₀ e = 0 := congrArg Prod.fst h0
    have h01 : φ₁ e = 0 := congrArg (fun p => p.snd.fst) h0
    have h02 : φ₂ e = 0 := congrArg (fun p => p.snd.snd) h0
    have he0 : e ∈ S 0 := by
      by_contra h; exact absurd (h00.symm.trans (hnz₀ e h)) (by decide)
    have he1 : e ∈ S 1 := by
      by_contra h; exact absurd (h01.symm.trans (hnz₁ e h)) (by decide)
    have he2 : e ∈ S 2 := by
      by_contra h; exact absurd (h02.symm.trans (hnz₂ e h)) (by decide)
    rcases Finset.mem_image.mp he0 with ⟨k₀, hk₀, hpk₀⟩
    rcases Finset.mem_image.mp he1 with ⟨k₁, hk₁, hpk₁⟩
    rcases Finset.mem_image.mp he2 with ⟨k₂, hk₂, hpk₂⟩
    have hne01 : k₀ ≠ k₁ := fun h =>
      Finset.disjoint_left.mp (hdisj 0 1 (by decide)) hk₀ (h ▸ hk₁)
    have hne02 : k₀ ≠ k₂ := fun h =>
      Finset.disjoint_left.mp (hdisj 0 2 (by decide)) hk₀ (h ▸ hk₂)
    have hne12 : k₁ ≠ k₂ := fun h =>
      Finset.disjoint_left.mp (hdisj 1 2 (by decide)) hk₁ (h ▸ hk₂)
    have hv0 : k₀.val / 2 = e.val := congrArg Fin.val hpk₀
    have hv1 : k₁.val / 2 = e.val := congrArg Fin.val hpk₁
    have hv2 : k₂.val / 2 = e.val := congrArg Fin.val hpk₂
    have hv01 : k₀.val ≠ k₁.val := Fin.val_ne_of_ne hne01
    have hv02 : k₀.val ≠ k₂.val := Fin.val_ne_of_ne hne02
    have hv12 : k₁.val ≠ k₂.val := Fin.val_ne_of_ne hne12
    omega

private def subEdgeSetPriv {n m : ℕ} (G : FinLoopMultigraph n m)
    (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun e => G.tail e ∈ S ∧ G.head e ∈ S

private theorem sum_finset_equiv_fin {α β : Type u} [AddCommMonoid β]
    {E : Finset α} (eqE : {e : α // e ∈ E} ≃ Fin E.card) (f : α → β) (g : Fin E.card → β)
    (hfg : ∀ (e : α) (he : e ∈ E), f e = g (eqE ⟨e, he⟩)) :
    ∑ e ∈ E, f e = ∑ i : Fin E.card, g i :=
  Finset.sum_bij (fun e he => eqE ⟨e, he⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val (eqE.injective h))
    (fun i _ => ⟨(eqE.symm i).val, (eqE.symm i).property, eqE.apply_symm_apply i⟩) hfg

private theorem disjoint_union_cut_compl {n m : ℕ} (G : FinLoopMultigraph n m)
    (A : Finset (Fin n)) {e₁ e₂ : Fin m} (hcutA : cutMultiEdgeSet G A = {e₁, e₂}) :
    Disjoint (subEdgeSetPriv G A ∪ {e₁, e₂}) (subEdgeSetPriv G (Finset.univ \ A)) := by
  refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
  have htA := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).right.left).right
  have hhA := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).right.right).right
  rcases Finset.mem_union.mp h1 with hEA | h12
  · exact htA (Finset.mem_filter.mp hEA).right.left
  · rw [← hcutA] at h12
    rcases (Finset.mem_filter.mp h12).right with ⟨ht, _⟩ | ⟨_, hh⟩
    · exact htA ht
    · exact hhA hh

private theorem sum_subEdgeSet_compl_eq_zero {n m : ℕ} (G : FinLoopMultigraph n m)
    (A : Finset (Fin n)) (φ : Fin m → Z2Cube) {v : Fin n} (hvA : v ∈ A) :
    ∑ e ∈ subEdgeSetPriv G (Finset.univ \ A),
      ((if G.tail e = v then φ e else 0) + (if G.head e = v then φ e else 0)) = 0 := by
  refine Finset.sum_eq_zero fun e he => ?_
  have hnt : G.tail e ≠ v := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).right.left).right (h ▸ hvA)
  have hnh : G.head e ≠ v := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).right.right).right (h ▸ hvA)
  simp only [hnt, hnh, ↓reduceIte, add_zero]

private theorem jaeger_step_loop {n m' : ℕ} (G : FinLoopMultigraph n (m' + 1))
    (hbr : IsBridgelessMulti G) (e₀ : Fin (m' + 1)) (he₀ : G.tail e₀ = G.head e₀)
    (ih : ∀ (G' : FinLoopMultigraph n m'), IsBridgelessMulti G' →
      HasNowhereZeroGroupFlow G' Z2Cube) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  let G' : FinLoopMultigraph n m' := {
    tail := fun i => G.tail (e₀.succAbove i)
    head := fun i => G.head (e₀.succAbove i)
  }
  have hbr' : IsBridgelessMulti G' := by
    rw [isBridgelessMulti_iff_cut_ne_one] at hbr ⊢
    intro S hcut
    have hEq : cutMultiEdgeCount G' S = cutMultiEdgeCount G S := by
      unfold cutMultiEdgeCount
      refine Finset.card_bij (fun i _ => e₀.succAbove i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).right⟩
      · intro i₁ _ i₂ _ hEq'
        exact Fin.succAbove_right_injective hEq'
      · intro e he
        have hne : e ≠ e₀ := by
          rintro rfl
          have hc := (Finset.mem_filter.mp he).right
          rw [he₀] at hc
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 h1
          · exact h1 h2
        rcases Fin.exists_succAbove_eq hne with ⟨i, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).right⟩, rfl⟩
    exact hbr S (hEq ▸ hcut)
  rcases ih G' hbr' with ⟨φ', hK', hnz'⟩
  let ψ : Fin (m' + 1) → Z2Cube := Fin.insertNth e₀ ((1, 0, 0) : Z2Cube) φ'
  refine ⟨ψ, ?_, ?_⟩
  · rw [isKirchhoffFlow_z2Cube_iff] at hK' ⊢
    intro v
    rw [Fin.sum_univ_succAbove _ e₀]
    have hloop0 : ((if G.tail e₀ = v then ψ e₀ else 0) +
        (if G.head e₀ = v then ψ e₀ else 0)) = 0 := by
      rw [he₀]; exact z2Cube_add_self _
    rw [hloop0, zero_add]
    have hcongr : ∀ i : Fin m',
        ((if G.tail (e₀.succAbove i) = v then ψ (e₀.succAbove i) else 0) +
          (if G.head (e₀.succAbove i) = v then ψ (e₀.succAbove i) else 0)) =
        ((if G'.tail i = v then φ' i else 0) + (if G'.head i = v then φ' i else 0)) := by
      intro i
      simp only [ψ, G', Fin.insertNth_apply_succAbove]
    rw [Finset.sum_congr rfl fun i _ => hcongr i]
    exact hK' v
  · intro e
    by_cases he : e = e₀
    · subst he
      simp only [ψ, Fin.insertNth_apply_same]
      decide
    · rcases Fin.exists_succAbove_eq he with ⟨i, rfl⟩
      simp only [ψ, Fin.insertNth_apply_succAbove]
      exact hnz' i

private theorem jaeger_step_isolated {n' m : ℕ} (G : FinLoopMultigraph (n' + 1) m)
    (hbr : IsBridgelessMulti G) (v₀ : Fin (n' + 1))
    (hv₀ : ∀ e : Fin m, G.tail e ≠ v₀ ∧ G.head e ≠ v₀)
    (ih : ∀ (G' : FinLoopMultigraph n' m), IsBridgelessMulti G' →
      HasNowhereZeroGroupFlow G' Z2Cube) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  let invV : {v : Fin (n' + 1) // v ≠ v₀} → Fin n' := fun v =>
    if hlt : v.val < v₀ then ⟨v.val.val, by omega⟩
    else ⟨v.val.val - 1, by
      have hne : v.val.val ≠ v₀.val := Fin.val_ne_of_ne v.property
      have hgt : v₀.val < v.val.val := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
      omega⟩
  have hinvV_spec : ∀ v : {v : Fin (n' + 1) // v ≠ v₀}, v₀.succAbove (invV v) = v.val := by
    intro v
    apply Fin.ext
    dsimp only [invV]
    split_ifs with hlt
    · have h1 : (⟨v.val.val, by omega⟩ : Fin n').castSucc < v₀ := hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ h1]
      rfl
    · have hne : v.val.val ≠ v₀.val := Fin.val_ne_of_ne v.property
      have hgt : v₀.val < v.val.val := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
      have h2 : v₀ ≤ (⟨v.val.val - 1, by omega⟩ : Fin n').castSucc :=
        Fin.le_def.mpr (by dsimp only [Fin.val_castSucc]; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ h2]
      simp only [Fin.val_succ]
      omega
  let G' : FinLoopMultigraph n' m := {
    tail := fun e => invV ⟨G.tail e, (hv₀ e).left⟩
    head := fun e => invV ⟨G.head e, (hv₀ e).right⟩
  }
  have hG'_tail : ∀ e : Fin m, v₀.succAbove (G'.tail e) = G.tail e :=
    fun e => hinvV_spec ⟨G.tail e, (hv₀ e).left⟩
  have hG'_head : ∀ e : Fin m, v₀.succAbove (G'.head e) = G.head e :=
    fun e => hinvV_spec ⟨G.head e, (hv₀ e).right⟩
  have hbr' : IsBridgelessMulti G' := by
    rw [isBridgelessMulti_iff_cut_ne_one] at hbr ⊢
    intro S hcut
    let S' : Finset (Fin (n' + 1)) := S.image v₀.succAbove
    have hEq : cutMultiEdgeCount G' S = cutMultiEdgeCount G S' := by
      unfold cutMultiEdgeCount
      congr 1
      ext e
      simp only [cutMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and, S',
        Finset.mem_image]
      have ht_iff : (∃ a ∈ S, v₀.succAbove a = G.tail e) ↔ G'.tail e ∈ S := by
        constructor
        · rintro ⟨a, ha, heq⟩
          rw [← hG'_tail e] at heq
          exact Fin.succAbove_right_injective heq ▸ ha
        · intro h; exact ⟨G'.tail e, h, hG'_tail e⟩
      have hh_iff : (∃ a ∈ S, v₀.succAbove a = G.head e) ↔ G'.head e ∈ S := by
        constructor
        · rintro ⟨a, ha, heq⟩
          rw [← hG'_head e] at heq
          exact Fin.succAbove_right_injective heq ▸ ha
        · intro h; exact ⟨G'.head e, h, hG'_head e⟩
      rw [ht_iff, hh_iff]
    exact hbr S' (hEq ▸ hcut)
  rcases ih G' hbr' with ⟨φ, hK', hnz⟩
  refine ⟨φ, ?_, hnz⟩
  rw [isKirchhoffFlow_z2Cube_iff] at hK' ⊢
  intro v
  by_cases hv : v = v₀
  · subst hv
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [(hv₀ e).left, (hv₀ e).right, ↓reduceIte, add_zero]
  · rcases Fin.exists_succAbove_eq hv with ⟨w, rfl⟩
    have hcongr : ∀ e : Fin m,
        ((if G.tail e = v₀.succAbove w then φ e else 0) +
          (if G.head e = v₀.succAbove w then φ e else 0)) =
        ((if G'.tail e = w then φ e else 0) + (if G'.head e = w then φ e else 0)) := by
      intro e
      have ht : (G.tail e = v₀.succAbove w) ↔ (G'.tail e = w) := by
        rw [← hG'_tail e]; exact Fin.succAbove_right_injective.eq_iff
      have hh : (G.head e = v₀.succAbove w) ↔ (G'.head e = w) := by
        rw [← hG'_head e]; exact Fin.succAbove_right_injective.eq_iff
      simp only [ht, hh]
    rw [Finset.sum_congr rfl fun e _ => hcongr e]
    exact hK' w

private theorem jaeger_zero_cut_side {n m : ℕ} (G : FinLoopMultigraph n m)
    (hbr : IsBridgelessMulti G) (S : Finset (Fin n)) (hcut0 : cutMultiEdgeSet G S = ∅)
    (hlt : (subEdgeSetPriv G S).card < m)
    (ih : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
      IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube) :
    ∃ φ : Fin m → Z2Cube,
      (∀ e ∈ subEdgeSetPriv G S, φ e ≠ 0) ∧
      (∀ v : Fin n, (∑ e ∈ subEdgeSetPriv G S,
        ((if G.tail e = v then φ e else 0) + (if G.head e = v then φ e else 0))) = 0) := by
  set ES := subEdgeSetPriv G S
  let eq1 : {e : Fin m // e ∈ ES} ≃ Fin ES.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe ES)
  let G₁ : FinLoopMultigraph n ES.card := {
    tail := fun i => G.tail (eq1.symm i).val
    head := fun i => G.head (eq1.symm i).val
  }
  have hbr1 : IsBridgelessMulti G₁ := by
    rw [isBridgelessMulti_iff_cut_ne_one] at hbr ⊢
    intro A hcut
    have hEq : cutMultiEdgeCount G₁ A = cutMultiEdgeCount G (A ∩ S) := by
      unfold cutMultiEdgeCount
      refine Finset.card_bij (fun i _ => (eq1.symm i).val) ?_ ?_ ?_
      · intro i hi
        have hm := (eq1.symm i).property
        have htS : G.tail (eq1.symm i).val ∈ S := (Finset.mem_filter.mp hm).right.left
        have hhS : G.head (eq1.symm i).val ∈ S := (Finset.mem_filter.mp hm).right.right
        have hci := (Finset.mem_filter.mp hi).right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa only [Finset.mem_inter, htS, hhS, and_true] using hci
      · intro i₁ _ i₂ _ hEq'
        exact eq1.symm.injective (Subtype.ext hEq')
      · intro e he
        have hc := (Finset.mem_filter.mp he).right
        have hnc : e ∉ cutMultiEdgeSet G S := hcut0 ▸ Finset.notMem_empty e
        simp only [cutMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and,
          not_not] at hnc
        have heES : e ∈ ES := by
          rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩
          · have htS := (Finset.mem_inter.mp h1).right
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htS, hnc.left htS⟩
          · have hhS := (Finset.mem_inter.mp h2).right
            have htS : G.tail e ∈ S := by by_contra h; exact hnc.right h hhS
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htS, hhS⟩
        have htS : G.tail e ∈ S := (Finset.mem_filter.mp heES).right.left
        have hhS : G.head e ∈ S := (Finset.mem_filter.mp heES).right.right
        refine ⟨eq1 ⟨e, heES⟩, ?_, by simp only [Equiv.symm_apply_apply]⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [G₁, Equiv.symm_apply_apply]
        simpa only [Finset.mem_inter, htS, hhS, and_true] using hc
    exact hbr (A ∩ S) (hEq ▸ hcut)
  rcases ih G₁ hlt hbr1 with ⟨φ₁, hK₁, hnz₁⟩
  let φ : Fin m → Z2Cube := fun e => if h : e ∈ ES then φ₁ (eq1 ⟨e, h⟩) else 0
  refine ⟨φ, fun e he => by simp only [φ, he, dite_true]; exact hnz₁ _, fun v => ?_⟩
  trans (∑ i : Fin ES.card,
    ((if G₁.tail i = v then φ₁ i else 0) + (if G₁.head i = v then φ₁ i else 0)))
  · exact sum_finset_equiv_fin eq1 _ _ fun e he => by
      simp only [φ, he, dite_true, G₁, Equiv.symm_apply_apply]
  · exact (isKirchhoffFlow_z2Cube_iff G₁ φ₁).mp hK₁ v

private theorem jaeger_step_digon {n m : ℕ} (G : FinLoopMultigraph n m)
    (hbr : IsBridgelessMulti G) (hloop : IsLooplessMulti G)
    {e₁ e₂ : Fin m} (he₁₂ : e₁ ≠ e₂) (huniv2 : (Finset.univ : Finset (Fin m)) = {e₁, e₂}) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  refine ⟨fun _ => ((1, 0, 0) : Z2Cube), ?_, fun _ => (by decide : ((1, 0, 0) : Z2Cube) ≠ 0)⟩
  rw [isKirchhoffFlow_z2Cube_iff]
  intro v
  have hcut_v : cutMultiEdgeCount G {v} ≠ 1 :=
    (isBridgelessMulti_iff_cut_ne_one G).mp hbr {v}
  rw [huniv2, Finset.sum_pair he₁₂]
  have hmem_v : ∀ e : Fin m, e ∈ cutMultiEdgeSet G {v} ↔ G.tail e = v ∨ G.head e = v := by
    intro e
    simp only [cutMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => h.elim (fun h1 => Or.inl h1.left) (fun h2 => Or.inr h2.right),
      fun h => h.elim (fun ht => Or.inl ⟨ht, fun hh => hloop e (ht.trans hh.symm)⟩)
        (fun hh => Or.inr ⟨fun ht => hloop e (ht.trans hh.symm), hh⟩)⟩
  have hinc_iff : (G.tail e₁ = v ∨ G.head e₁ = v) ↔ (G.tail e₂ = v ∨ G.head e₂ = v) := by
    have hsub : cutMultiEdgeSet G {v} ⊆ {e₁, e₂} := by
      rw [← huniv2]; exact Finset.subset_univ _
    by_cases h1 : G.tail e₁ = v ∨ G.head e₁ = v <;>
      by_cases h2 : G.tail e₂ = v ∨ G.head e₂ = v
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · exfalso
      have hEq : cutMultiEdgeSet G {v} = {e₁} := by
        ext e
        simp only [Finset.mem_singleton]
        constructor
        · intro he
          have hm := hsub he
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with he1 | he2
          · exact he1
          · exact absurd ((hmem_v e₂).mp (he2 ▸ he)) h2
        · intro he; rw [he]; exact (hmem_v e₁).mpr h1
      exact hcut_v (by unfold cutMultiEdgeCount; rw [hEq, Finset.card_singleton])
    · exfalso
      have hEq : cutMultiEdgeSet G {v} = {e₂} := by
        ext e
        simp only [Finset.mem_singleton]
        constructor
        · intro he
          have hm := hsub he
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with he1 | he2
          · exact absurd ((hmem_v e₁).mp (he1 ▸ he)) h1
          · exact he2
        · intro he; rw [he]; exact (hmem_v e₂).mpr h2
      exact hcut_v (by unfold cutMultiEdgeCount; rw [hEq, Finset.card_singleton])
    · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  by_cases ht1 : G.tail e₁ = v <;> by_cases hh1 : G.head e₁ = v
  · exact absurd (ht1.trans hh1.symm) (hloop e₁)
  · rcases hinc_iff.mp (Or.inl ht1) with ht2 | hh2
    · have hnh2 : G.head e₂ ≠ v := fun h => hloop e₂ (ht2.trans h.symm)
      simp only [ht1, hh1, ht2, hnh2, ↓reduceIte, add_zero]; exact z2Cube_add_self _
    · have hnt2 : G.tail e₂ ≠ v := fun h => hloop e₂ (h.trans hh2.symm)
      simp only [ht1, hh1, hnt2, hh2, ↓reduceIte, add_zero, zero_add]; exact z2Cube_add_self _
  · rcases hinc_iff.mp (Or.inr hh1) with ht2 | hh2
    · have hnh2 : G.head e₂ ≠ v := fun h => hloop e₂ (ht2.trans h.symm)
      simp only [ht1, hh1, ht2, hnh2, ↓reduceIte, zero_add, add_zero]; exact z2Cube_add_self _
    · have hnt2 : G.tail e₂ ≠ v := fun h => hloop e₂ (h.trans hh2.symm)
      simp only [ht1, hh1, hnt2, hh2, ↓reduceIte, zero_add]; exact z2Cube_add_self _
  · have hn2 : ¬ (G.tail e₂ = v ∨ G.head e₂ = v) := fun h => (hinc_iff.mpr h).elim ht1 hh1
    push Not at hn2
    simp only [ht1, hh1, hn2.left, hn2.right, ↓reduceIte, add_zero]

private theorem jaeger_step_suppress_two_cut {n m : ℕ} (G : FinLoopMultigraph n m)
    (hbr : IsBridgelessMulti G) (hloop : IsLooplessMulti G)
    (A : Finset (Fin n)) {e₁ e₂ : Fin m} (he₁₂ : e₁ ≠ e₂)
    (hcutA : cutMultiEdgeSet G A = {e₁, e₂})
    (hEA_emp : subEdgeSetPriv G A = ∅)
    (ih : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
      IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube) :
    HasNowhereZeroGroupFlow G Z2Cube := by
  set Ac := Finset.univ \ A
  set EAc := subEdgeSetPriv G Ac
  have he1A : e₁ ∈ cutMultiEdgeSet G A := hcutA ▸ Finset.mem_insert_self e₁ {e₂}
  have he2A : e₂ ∈ cutMultiEdgeSet G A :=
    hcutA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
  let v₀ : Fin n := if G.tail e₁ ∈ A then G.tail e₁ else G.head e₁
  let u₁ : Fin n := if G.tail e₁ ∈ A then G.head e₁ else G.tail e₁
  have hv₀A : v₀ ∈ A := by
    rcases (Finset.mem_filter.mp he1A).right with ⟨ht, _⟩ | ⟨ht, hh⟩
    · simp only [v₀, ht, ↓reduceIte]
    · simp only [v₀, ht, ↓reduceIte, hh]
  have hu₁Ac : u₁ ∉ A := by
    rcases (Finset.mem_filter.mp he1A).right with ⟨ht, hh⟩ | ⟨ht, _⟩
    · simp only [u₁, ht, ↓reduceIte, hh, not_false_eq_true]
    · simp only [u₁, ht, ↓reduceIte, not_false_eq_true]
  have he1_ends : (G.tail e₁ = v₀ ∧ G.head e₁ = u₁) ∨ (G.tail e₁ = u₁ ∧ G.head e₁ = v₀) := by
    by_cases ht : G.tail e₁ ∈ A
    · exact Or.inl ⟨by simp only [v₀, ht, ↓reduceIte], by simp only [u₁, ht, ↓reduceIte]⟩
    · exact Or.inr ⟨by simp only [u₁, ht, ↓reduceIte], by simp only [v₀, ht, ↓reduceIte]⟩
  have hinc_v₀_sub : cutMultiEdgeSet G {v₀} ⊆ {e₁, e₂} := by
    intro e he
    rw [← hcutA]
    have hce := (Finset.mem_filter.mp he).right
    have he_not_EA : e ∉ subEdgeSetPriv G A := hEA_emp ▸ Finset.notMem_empty e
    simp only [subEdgeSetPriv, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at he_not_EA
    simp only [cutMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hce with ⟨ht, _⟩ | ⟨_, hh⟩
    · have ht_eq : G.tail e = v₀ := Finset.mem_singleton.mp ht
      exact Or.inl ⟨ht_eq ▸ hv₀A, he_not_EA (ht_eq ▸ hv₀A)⟩
    · have hh_eq : G.head e = v₀ := Finset.mem_singleton.mp hh
      exact Or.inr ⟨fun htA => he_not_EA htA (hh_eq ▸ hv₀A), hh_eq ▸ hv₀A⟩
  have he1_in_v₀ : e₁ ∈ cutMultiEdgeSet G {v₀} := by
    simp only [cutMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases he1_ends with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact Or.inl ⟨ht, fun h => hu₁Ac ((hh.symm.trans h) ▸ hv₀A)⟩
    · exact Or.inr ⟨fun h => hu₁Ac ((ht.symm.trans h) ▸ hv₀A), hh⟩
  have he2_in_v₀ : e₂ ∈ cutMultiEdgeSet G {v₀} := by
    by_contra hnot
    have hEq : cutMultiEdgeSet G {v₀} = {e₁} := by
      ext e
      simp only [Finset.mem_singleton]
      constructor
      · intro he
        have hm := hinc_v₀_sub he
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with he1 | he2
        · exact he1
        · exact absurd (he2 ▸ he) hnot
      · intro he; rw [he]; exact he1_in_v₀
    exact (isBridgelessMulti_iff_cut_ne_one G).mp hbr {v₀}
      (by unfold cutMultiEdgeCount; rw [hEq, Finset.card_singleton])
  let u₂ : Fin n := if G.tail e₂ = v₀ then G.head e₂ else G.tail e₂
  have he2_ends : (G.tail e₂ = v₀ ∧ G.head e₂ = u₂) ∨ (G.tail e₂ = u₂ ∧ G.head e₂ = v₀) := by
    rcases (Finset.mem_filter.mp he2_in_v₀).right with ⟨ht, _⟩ | ⟨_, hh⟩
    · have ht_eq : G.tail e₂ = v₀ := Finset.mem_singleton.mp ht
      exact Or.inl ⟨ht_eq, by simp only [u₂, ht_eq, ↓reduceIte]⟩
    · have hh_eq : G.head e₂ = v₀ := Finset.mem_singleton.mp hh
      have hnt : G.tail e₂ ≠ v₀ := fun ht => hloop e₂ (ht.trans hh_eq.symm)
      exact Or.inr ⟨by simp only [u₂, hnt, ↓reduceIte], hh_eq⟩
  have hu₂Ac : u₂ ∉ A := by
    rcases (Finset.mem_filter.mp he2A).right with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rcases he2_ends with ⟨_, hhu⟩ | ⟨_, hhv⟩
      · rwa [← hhu]
      · exact absurd (hhv ▸ hv₀A) hh
    · rcases he2_ends with ⟨htv, _⟩ | ⟨htu, _⟩
      · exact absurd (htv ▸ hv₀A) ht
      · rwa [← htu]
  have hdisj_EAc : Disjoint EAc {e₁, e₂} := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    rw [← hcutA] at h2
    have htAc := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).right.left).right
    have hhAc := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).right.right).right
    rcases (Finset.mem_filter.mp h2).right with ⟨ht, _⟩ | ⟨_, hh⟩
    · exact htAc ht
    · exact hhAc hh
  have hunion_Ac : EAc ∪ {e₁, e₂} = Finset.univ := by
    ext e
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, ← hcutA]
    by_cases ht : G.tail e ∈ A <;> by_cases hh : G.head e ∈ A
    · exfalso
      exact Finset.notMem_empty e (hEA_emp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hh⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht, hh⟩⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ht, hh⟩⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh⟩⟩)
  have hcard_Ac : EAc.card + 2 = m := by
    have := Finset.card_union_of_disjoint hdisj_EAc
    rw [hunion_Ac, Finset.card_univ, Fintype.card_fin, Finset.card_pair he₁₂] at this
    omega
  let eqAc : {e : Fin m // e ∈ EAc} ≃ Fin EAc.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe EAc)
  let G' : FinLoopMultigraph n (EAc.card + 1) := {
    tail := fun i =>
      if h : i.val < EAc.card then G.tail (eqAc.symm ⟨i.val, h⟩).val else u₁
    head := fun i =>
      if h : i.val < EAc.card then G.head (eqAc.symm ⟨i.val, h⟩).val else u₂
  }
  have hbr' : IsBridgelessMulti G' := by
    rw [isBridgelessMulti_iff_cut_ne_one] at hbr ⊢
    intro X hcutX
    let B : Finset (Fin n) := if u₁ ∈ X ∧ u₂ ∈ X then insert v₀ (X \ A) else X \ A
    have hB_Ac : ∀ w ∉ A, (w ∈ B ↔ w ∈ X) := by
      intro w hwA
      dsimp only [B]
      split_ifs
      · have hne : w ≠ v₀ := fun h => hwA (h ▸ hv₀A)
        simp only [Finset.mem_insert, hne, false_or, Finset.mem_sdiff, hwA, not_false_eq_true,
          and_true]
      · simp only [Finset.mem_sdiff, hwA, not_false_eq_true, and_true]
    have hv₀_B : v₀ ∈ B ↔ (u₁ ∈ X ∧ u₂ ∈ X) := by
      by_cases h : u₁ ∈ X ∧ u₂ ∈ X
      · have hB : B = insert v₀ (X \ A) := by
          dsimp only [B]; split_ifs; rfl
        rw [hB]
        exact ⟨fun _ => h, fun _ => Finset.mem_insert_self v₀ _⟩
      · have hB : B = X \ A := by
          dsimp only [B]; split_ifs; rfl
        rw [hB]
        simp only [h, Finset.mem_sdiff, hv₀A, not_true_eq_false, and_false]
    have he1_cross_B : e₁ ∈ cutMultiEdgeSet G B ↔ (u₁ ∈ X ∧ u₂ ∉ X) := by
      simp only [cutMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have h12 : (v₀ ∈ B ∧ u₁ ∉ B ∨ v₀ ∉ B ∧ u₁ ∈ B) ↔ (u₁ ∈ X ∧ u₂ ∉ X) := by
        rw [hv₀_B, hB_Ac u₁ hu₁Ac]
        by_cases h1 : u₁ ∈ X <;> by_cases h2 : u₂ ∈ X <;>
          simp only [h1, h2, and_self, and_true, and_false, not_true_eq_false,
            not_false_eq_true, or_self, false_or]
      rcases he1_ends with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · rwa [ht, hh]
      · rw [ht, hh, or_comm, and_comm (a := u₁ ∉ B), and_comm (a := u₁ ∈ B)]; exact h12
    have he2_cross_B : e₂ ∈ cutMultiEdgeSet G B ↔ (u₁ ∉ X ∧ u₂ ∈ X) := by
      simp only [cutMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have h12 : (v₀ ∈ B ∧ u₂ ∉ B ∨ v₀ ∉ B ∧ u₂ ∈ B) ↔ (u₁ ∉ X ∧ u₂ ∈ X) := by
        rw [hv₀_B, hB_Ac u₂ hu₂Ac]
        by_cases h1 : u₁ ∈ X <;> by_cases h2 : u₂ ∈ X <;>
          simp only [h1, h2, and_self, and_true, and_false, not_true_eq_false,
            not_false_eq_true, or_self, false_or]
      rcases he2_ends with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · rwa [ht, hh]
      · rw [ht, hh, or_comm, and_comm (a := u₂ ∉ B), and_comm (a := u₂ ∈ B)]; exact h12
    have hEq_cut : cutMultiEdgeCount G' X = cutMultiEdgeCount G B := by
      unfold cutMultiEdgeCount
      refine Finset.card_bij
        (fun (i : Fin (EAc.card + 1)) _ =>
          if h : i.val < EAc.card then (eqAc.symm ⟨i.val, h⟩).val
          else if u₁ ∈ X then e₁ else e₂) ?_ ?_ ?_
      · intro i hi
        by_cases hlt : i.val < EAc.card
        · simp only [hlt, dite_true]
          have hm := (eqAc.symm ⟨i.val, hlt⟩).property
          have htA : G.tail (eqAc.symm ⟨i.val, hlt⟩).val ∉ A :=
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).right.left).right
          have hhA : G.head (eqAc.symm ⟨i.val, hlt⟩).val ∉ A :=
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).right.right).right
          have hci := (Finset.mem_filter.mp hi).right
          simp only [G', hlt, dite_true] at hci
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rwa [hB_Ac _ htA, hB_Ac _ hhA]
        · simp only [hlt, dite_false]
          have hci := (Finset.mem_filter.mp hi).right
          simp only [G', hlt, dite_false] at hci
          rcases hci with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp only [h1, ↓reduceIte]; exact he1_cross_B.mpr ⟨h1, h2⟩
          · simp only [h1, ↓reduceIte]; exact he2_cross_B.mpr ⟨h1, h2⟩
      · intro i₁ _ i₂ _ hEq
        have he1_pair : e₁ ∈ ({e₁, e₂} : Finset (Fin m)) := Finset.mem_insert_self e₁ {e₂}
        have he2_pair : e₂ ∈ ({e₁, e₂} : Finset (Fin m)) :=
          Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
        by_cases h1 : i₁.val < EAc.card <;> by_cases h2 : i₂.val < EAc.card
        · simp only [h1, h2, dite_true] at hEq
          have hv : i₁.val = i₂.val :=
            congrArg (Fin.val : Fin EAc.card → ℕ) (eqAc.symm.injective (Subtype.ext hEq))
          exact Fin.ext hv
        · exfalso
          simp only [h1, h2, dite_true, dite_false] at hEq
          have hmem1 := (eqAc.symm ⟨i₁.val, h1⟩).property
          split_ifs at hEq
          · exact Finset.disjoint_left.mp hdisj_EAc hmem1 (hEq ▸ he1_pair)
          · exact Finset.disjoint_left.mp hdisj_EAc hmem1 (hEq ▸ he2_pair)
        · exfalso
          simp only [h1, h2, dite_true, dite_false] at hEq
          have hmem2 := (eqAc.symm ⟨i₂.val, h2⟩).property
          split_ifs at hEq
          · exact Finset.disjoint_left.mp hdisj_EAc hmem2 (hEq.symm ▸ he1_pair)
          · exact Finset.disjoint_left.mp hdisj_EAc hmem2 (hEq.symm ▸ he2_pair)
        · exact Fin.ext (by omega)
      · intro e he
        have hmem : e ∈ EAc ∪ {e₁, e₂} := hunion_Ac.symm ▸ Finset.mem_univ e
        rcases Finset.mem_union.mp hmem with heAc | he12
        · let j : Fin EAc.card := eqAc ⟨e, heAc⟩
          refine ⟨⟨j.val, by omega⟩, ?_, ?_⟩
          · have htA : G.tail e ∉ A :=
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp heAc).right.left).right
            have hhA : G.head e ∉ A :=
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp heAc).right.right).right
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hj_eq : (eqAc.symm ⟨j.val, j.isLt⟩).val = e := by
              simp only [j, Fin.eta, Equiv.symm_apply_apply]
            simp only [G', j.isLt, dite_true, hj_eq]
            have hce := (Finset.mem_filter.mp he).right
            rwa [hB_Ac _ htA, hB_Ac _ hhA] at hce
          · simp only [j, j.isLt, dite_true, Fin.eta, Equiv.symm_apply_apply]
        · simp only [Finset.mem_insert, Finset.mem_singleton] at he12
          refine ⟨⟨EAc.card, Nat.lt_succ_self _⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [G', lt_irrefl, dite_false]
            rcases he12 with rfl | rfl
            · exact Or.inl (he1_cross_B.mp he)
            · exact Or.inr (he2_cross_B.mp he)
          · simp only [lt_irrefl, dite_false]
            rcases he12 with rfl | rfl
            · simp only [(he1_cross_B.mp he).left, ↓reduceIte]
            · simp only [(he2_cross_B.mp he).left, ↓reduceIte]
    exact hbr B (hEq_cut ▸ hcutX)
  rcases ih G' (by omega) hbr' with ⟨φ', hK', hnz'⟩
  let φ : Fin m → Z2Cube := fun e =>
    if h : e ∈ EAc then φ' ⟨(eqAc ⟨e, h⟩).val, by omega⟩
    else φ' ⟨EAc.card, Nat.lt_succ_self _⟩
  refine ⟨φ, ?_, ?_⟩
  · rw [isKirchhoffFlow_z2Cube_iff] at hK' ⊢
    intro v
    have hsplit : ∑ e : Fin m, ((if G.tail e = v then φ e else 0) +
        (if G.head e = v then φ e else 0)) =
        (∑ e ∈ EAc, ((if G.tail e = v then φ e else 0) +
          (if G.head e = v then φ e else 0))) +
        ((if G.tail e₁ = v then φ e₁ else 0) + (if G.head e₁ = v then φ e₁ else 0)) +
        ((if G.tail e₂ = v then φ e₂ else 0) + (if G.head e₂ = v then φ e₂ else 0)) := by
      rw [← hunion_Ac, Finset.sum_union hdisj_EAc, Finset.sum_pair he₁₂, ← add_assoc]
    rw [hsplit]
    have h1_not : e₁ ∉ EAc := Finset.disjoint_right.mp hdisj_EAc (Finset.mem_insert_self e₁ {e₂})
    have h2_not : e₂ ∉ EAc :=
      Finset.disjoint_right.mp hdisj_EAc (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))
    have hφ1 : φ e₁ = φ' ⟨EAc.card, Nat.lt_succ_self _⟩ := by simp only [φ, h1_not, dite_false]
    have hφ2 : φ e₂ = φ' ⟨EAc.card, Nat.lt_succ_self _⟩ := by simp only [φ, h2_not, dite_false]
    have hterm_pair : ∀ (e : Fin m) (a b : Fin n) (z : Z2Cube),
        ((G.tail e = a ∧ G.head e = b) ∨ (G.tail e = b ∧ G.head e = a)) → b ≠ v →
        (if G.tail e = v then z else 0) + (if G.head e = v then z else 0) =
          if a = v then z else 0 := by
      intro e a b z hend hnb
      rcases hend with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · rw [ht, hh]; simp only [hnb, ↓reduceIte, add_zero]
      · rw [ht, hh]; simp only [hnb, ↓reduceIte, zero_add]
    by_cases hvA : v ∈ A
    · rw [sum_subEdgeSet_compl_eq_zero G A φ hvA, zero_add, hφ1, hφ2,
        hterm_pair e₁ v₀ u₁ _ he1_ends (fun h => hu₁Ac (h ▸ hvA)),
        hterm_pair e₂ v₀ u₂ _ he2_ends (fun h => hu₂Ac (h ▸ hvA))]
      exact z2Cube_add_self _
    · have hne_v0 : v₀ ≠ v := fun h => hvA (h ▸ hv₀A)
      rw [hφ1, hφ2, hterm_pair e₁ u₁ v₀ _ he1_ends.symm hne_v0,
        hterm_pair e₂ u₂ v₀ _ he2_ends.symm hne_v0, add_assoc]
      have hG'v := hK' v
      rw [Fin.sum_univ_castSucc] at hG'v
      have hlast : ((if G'.tail (Fin.last EAc.card) = v then φ' (Fin.last EAc.card) else 0) +
          (if G'.head (Fin.last EAc.card) = v then φ' (Fin.last EAc.card) else 0)) =
          (if u₁ = v then φ' ⟨EAc.card, Nat.lt_succ_self _⟩ else 0) +
            (if u₂ = v then φ' ⟨EAc.card, Nat.lt_succ_self _⟩ else 0) := by
        simp only [G', lt_irrefl, dite_false, Fin.last]
      have hinit : (∑ e ∈ EAc, ((if G.tail e = v then φ e else 0) +
          (if G.head e = v then φ e else 0))) =
          ∑ i : Fin EAc.card, ((if G'.tail i.castSucc = v then φ' i.castSucc else 0) +
            (if G'.head i.castSucc = v then φ' i.castSucc else 0)) :=
        sum_finset_equiv_fin eqAc _ _ fun e he => by
          simp only [φ, he, dite_true, G', Fin.val_castSucc, Fin.is_lt, Fin.eta,
            Equiv.symm_apply_apply]
          rfl
      rw [hinit, ← hlast]
      exact hG'v
  · intro e
    dsimp only [φ]
    split_ifs
    · exact hnz' _
    · exact hnz' _

private theorem jaeger_contract_two_cut_side {n m : ℕ} (G : FinLoopMultigraph n m)
    (hbr : IsBridgelessMulti G) (A : Finset (Fin n)) (w : Fin n) (hwA : w ∉ A)
    {e₁ e₂ : Fin m} (he₁₂ : e₁ ≠ e₂) (hcutA : cutMultiEdgeSet G A = {e₁, e₂})
    (hEAc_ne : (subEdgeSetPriv G (Finset.univ \ A)).Nonempty)
    (ih : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
      IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube) :
    ∃ φ : Fin m → Z2Cube,
      (∀ e ∈ subEdgeSetPriv G A ∪ {e₁, e₂}, φ e ≠ 0) ∧
      (φ e₁ = φ e₂) ∧
      (∀ v ∈ A, (∑ e ∈ subEdgeSetPriv G A ∪ {e₁, e₂},
        ((if G.tail e = v then φ e else 0) + (if G.head e = v then φ e else 0))) = 0) := by
  set EA := subEdgeSetPriv G A
  set EAc := subEdgeSetPriv G (Finset.univ \ A)
  set E1 := EA ∪ {e₁, e₂}
  have hdisj1 : Disjoint E1 EAc := disjoint_union_cut_compl G A hcutA
  have hE1_lt : E1.card < m := by
    have hle : (E1 ∪ EAc).card ≤ m := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (E1 ∪ EAc)
    rw [Finset.card_union_of_disjoint hdisj1] at hle
    have hpos := Finset.card_pos.mpr hEAc_ne
    omega
  let proj : Fin n → Fin n := fun v => if v ∈ A then v else w
  let eq1 : {e : Fin m // e ∈ E1} ≃ Fin E1.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe E1)
  let G₁ : FinLoopMultigraph n E1.card := {
    tail := fun i => proj (G.tail (eq1.symm i).val)
    head := fun i => proj (G.head (eq1.symm i).val)
  }
  have hbr1 : IsBridgelessMulti G₁ := by
    rw [isBridgelessMulti_iff_cut_ne_one] at hbr ⊢
    intro X hcutX
    let B : Finset (Fin n) := if w ∈ X then (X ∩ A) ∪ (Finset.univ \ A) else X ∩ A
    have hproj_B : ∀ v : Fin n, proj v ∈ X ↔ v ∈ B := by
      intro v
      dsimp only [proj, B]
      by_cases hv : v ∈ A <;> by_cases hwX : w ∈ X
      · simp only [hv, hwX, ↓reduceIte, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_univ, true_and, and_true, not_true_eq_false, or_false]
      · simp only [hv, hwX, ↓reduceIte, Finset.mem_inter, and_true]
      · simp only [hv, hwX, ↓reduceIte, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_univ, true_and, not_false_eq_true, or_true]
      · simp only [hv, hwX, ↓reduceIte, Finset.mem_inter, and_false]
    have hEq_cut : cutMultiEdgeCount G₁ X = cutMultiEdgeCount G B := by
      unfold cutMultiEdgeCount
      refine Finset.card_bij (fun i _ => (eq1.symm i).val) ?_ ?_ ?_
      · intro i hi
        have hci := (Finset.mem_filter.mp hi).right
        simp only [G₁, hproj_B] at hci
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
      · intro i₁ _ i₂ _ hEq
        exact eq1.symm.injective (Subtype.ext hEq)
      · intro e he
        have hc := (Finset.mem_filter.mp he).right
        have heE1 : e ∈ E1 := by
          by_cases ht : G.tail e ∈ A <;> by_cases hh : G.head e ∈ A
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hh⟩)
          · exact Finset.mem_union_right _
              (hcutA ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht, hh⟩⟩)
          · exact Finset.mem_union_right _
              (hcutA ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ht, hh⟩⟩)
          · exfalso
            have htB : G.tail e ∈ B ↔ w ∈ X := by
              rw [← hproj_B]; simp only [proj, ht, ↓reduceIte]
            have hhB : G.head e ∈ B ↔ w ∈ X := by
              rw [← hproj_B]; simp only [proj, hh, ↓reduceIte]
            rw [htB, hhB] at hc
            rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h2 h1
            · exact h1 h2
        refine ⟨eq1 ⟨e, heE1⟩, ?_, by simp only [Equiv.symm_apply_apply]⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [G₁, Equiv.symm_apply_apply, hproj_B]
        exact hc
    exact hbr B (hEq_cut ▸ hcutX)
  rcases ih G₁ hE1_lt hbr1 with ⟨φ₁, hK₁, hnz₁⟩
  let φ : Fin m → Z2Cube := fun e => if h : e ∈ E1 then φ₁ (eq1 ⟨e, h⟩) else 0
  have hK_w := (isKirchhoffFlow_z2Cube_iff G₁ φ₁).mp hK₁ w
  have hsum_w : (∑ i : Fin E1.card, ((if G₁.tail i = w then φ₁ i else 0) +
      (if G₁.head i = w then φ₁ i else 0))) = φ e₁ + φ e₂ := by
    have hbij : (∑ i : Fin E1.card, ((if G₁.tail i = w then φ₁ i else 0) +
        (if G₁.head i = w then φ₁ i else 0))) =
        ∑ e ∈ E1, ((if proj (G.tail e) = w then φ e else 0) +
          (if proj (G.head e) = w then φ e else 0)) :=
      (sum_finset_equiv_fin eq1 _ _ fun e he => by
        simp only [φ, he, dite_true, G₁, Equiv.symm_apply_apply]).symm
    rw [hbij]
    have hdisj_EA : Disjoint EA {e₁, e₂} := by
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      rw [← hcutA] at h2
      have ht := (Finset.mem_filter.mp h1).right.left
      have hh := (Finset.mem_filter.mp h1).right.right
      rcases (Finset.mem_filter.mp h2).right with ⟨_, h⟩ | ⟨h, _⟩
      · exact h hh
      · exact h ht
    rw [Finset.sum_union hdisj_EA, Finset.sum_pair he₁₂]
    have hEA0 : ∑ e ∈ EA, ((if proj (G.tail e) = w then φ e else 0) +
        (if proj (G.head e) = w then φ e else 0)) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have htA : G.tail e ∈ A := (Finset.mem_filter.mp he).right.left
      have hhA : G.head e ∈ A := (Finset.mem_filter.mp he).right.right
      have hnt : proj (G.tail e) ≠ w := by
        simp only [proj, htA, ↓reduceIte]; exact fun h => hwA (h ▸ htA)
      have hnh : proj (G.head e) ≠ w := by
        simp only [proj, hhA, ↓reduceIte]; exact fun h => hwA (h ▸ hhA)
      simp only [hnt, hnh, ↓reduceIte, add_zero]
    have hcut_term : ∀ e ∈ ({e₁, e₂} : Finset (Fin m)),
        ((if proj (G.tail e) = w then φ e else 0) +
          (if proj (G.head e) = w then φ e else 0)) = φ e := by
      intro e he
      rw [← hcutA] at he
      rcases (Finset.mem_filter.mp he).right with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have hnt : proj (G.tail e) ≠ w := by
          simp only [proj, ht, ↓reduceIte]; exact fun h => hwA (h ▸ ht)
        have hhh : proj (G.head e) = w := by simp only [proj, hh, ↓reduceIte]
        simp only [hnt, hhh, ↓reduceIte, zero_add]
      · have hht : proj (G.tail e) = w := by simp only [proj, ht, ↓reduceIte]
        have hnh : proj (G.head e) ≠ w := by
          simp only [proj, hh, ↓reduceIte]; exact fun h => hwA (h ▸ hh)
        simp only [hht, hnh, ↓reduceIte, add_zero]
    rw [hEA0, zero_add, hcut_term e₁ (Finset.mem_insert_self e₁ {e₂}),
      hcut_term e₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))]
  have hφ12 : φ e₁ = φ e₂ := by
    have hsum0 : φ e₁ + φ e₂ = 0 := hsum_w.symm.trans hK_w
    calc
      φ e₁ = φ e₁ + (φ e₂ + φ e₂) := by rw [z2Cube_add_self, add_zero]
      _ = (φ e₁ + φ e₂) + φ e₂ := by rw [add_assoc]
      _ = φ e₂ := by rw [hsum0, zero_add]
  refine ⟨φ, fun e he => by simp only [φ, he, dite_true]; exact hnz₁ _, hφ12, fun v hvA => ?_⟩
  trans (∑ i : Fin E1.card,
    ((if G₁.tail i = v then φ₁ i else 0) + (if G₁.head i = v then φ₁ i else 0)))
  · exact sum_finset_equiv_fin eq1 _ _ fun e he => by
      have hproj_eq : ∀ u : Fin n, proj u = v ↔ u = v := fun u => by
        dsimp only [proj]
        by_cases hu : u ∈ A
        · simp only [hu, ↓reduceIte]
        · simp only [hu, ↓reduceIte]
          exact ⟨fun h => absurd (h ▸ hvA) hwA, fun h => absurd (h ▸ hvA) hu⟩
      simp only [φ, he, dite_true, G₁, Equiv.symm_apply_apply, hproj_eq]
  · exact (isKirchhoffFlow_z2Cube_iff G₁ φ₁).mp hK₁ v

private theorem jaeger_eight_flow_strong_ind :
    ∀ (N : ℕ) {n m : ℕ} (G : FinLoopMultigraph n m),
      n + m ≤ N → IsBridgelessMulti G → HasNowhereZeroGroupFlow G Z2Cube := by
  intro N
  induction N with
  | zero =>
    intro n m G hnm _
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨fun e => Fin.elim0 e, fun v => by simp only [Finset.filter_eq_empty_iff.mpr
      (fun e _ => Fin.elim0 e), Finset.sum_empty], fun e => Fin.elim0 e⟩
  | succ N ih =>
    intro n m G hnm hbr
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨fun e => Fin.elim0 e, fun v => by simp only [Finset.filter_eq_empty_iff.mpr
        (fun e _ => Fin.elim0 e), Finset.sum_empty], fun e => Fin.elim0 e⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun e => Fin.elim0 (G.tail e), fun v => Fin.elim0 v, fun e => Fin.elim0 (G.tail e)⟩
    by_cases hloop : ∃ e₀ : Fin m, G.tail e₀ = G.head e₀
    · rcases hloop with ⟨e₀, he₀⟩
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm) with ⟨m', rfl⟩
      exact jaeger_step_loop G hbr e₀ he₀ fun G' hbr' => ih G' (by omega) hbr'
    push Not at hloop
    by_cases hiso : ∃ v₀ : Fin n, ∀ e : Fin m, G.tail e ≠ v₀ ∧ G.head e ≠ v₀
    · rcases hiso with ⟨v₀, hv₀⟩
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn) with ⟨n', rfl⟩
      exact jaeger_step_isolated G hbr v₀ hv₀ fun G' hbr' => ih G' (by omega) hbr'
    have hinc : ∀ v : Fin n, ∃ e : Fin m, G.tail e = v ∨ G.head e = v := by
      intro v
      by_contra hno
      push Not at hno
      exact hiso ⟨v, hno⟩
    by_cases h3 : IsMultiKEdgeConn G 3
    · exact jaeger_eight_flow_of_three_edgeConn hn G h3
    unfold IsMultiKEdgeConn at h3
    push Not at h3
    rcases h3 with ⟨S, hSne, hSuniv, hcut_lt⟩
    have hne1 : cutMultiEdgeCount G S ≠ 1 := (isBridgelessMulti_iff_cut_ne_one G).mp hbr S
    set Sc := Finset.univ \ S
    have hScne : Sc.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hSuniv (Finset.eq_univ_of_forall fun v => by
        by_contra hv
        exact Finset.notMem_empty v (h ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))
    set ES := subEdgeSetPriv G S
    set ESc := subEdgeSetPriv G Sc
    have hpart_all : ∀ e : Fin m, e ∈ ES ∨ e ∈ ESc ∨ e ∈ cutMultiEdgeSet G S := by
      intro e
      by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hh⟩)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht, hh⟩⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ht, hh⟩⟩))
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh⟩⟩))
    have hdisj_S_Sc : Disjoint ES ESc := Finset.disjoint_left.mpr fun e h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).right.left).right
        (Finset.mem_filter.mp h1).right.left
    have hih_m : ∀ {m' : ℕ} (G' : FinLoopMultigraph n m'), m' < m →
        IsBridgelessMulti G' → HasNowhereZeroGroupFlow G' Z2Cube :=
      fun G' hm' hbr' => ih G' (by omega) hbr'
    -- Subcase: `cutMultiEdgeCount G S = 0`
    by_cases hcut0 : cutMultiEdgeCount G S = 0
    · have hcut_emp : cutMultiEdgeSet G S = ∅ := Finset.card_eq_zero.mp hcut0
      have hcut_Sc_emp : cutMultiEdgeSet G Sc = ∅ := by
        rw [← hcut_emp]; ext e
        simp only [cutMultiEdgeSet, Sc, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, not_not, or_comm]
      have hES_ne : ES.Nonempty := by
        rcases hSne with ⟨v, hv⟩
        rcases hinc v with ⟨e, hev⟩
        have hnc : e ∉ cutMultiEdgeSet G S := hcut_emp ▸ Finset.notMem_empty e
        simp only [cutMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and,
          not_not] at hnc
        rcases hev with ht | hh
        · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht ▸ hv, hnc.left (ht ▸ hv)⟩⟩
        · have htS : G.tail e ∈ S := by by_contra h; exact hnc.right h (hh ▸ hv)
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htS, hh ▸ hv⟩⟩
      have hESc_ne : ESc.Nonempty := by
        rcases hScne with ⟨v, hv⟩
        have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).right
        rcases hinc v with ⟨e, hev⟩
        have hnc : e ∉ cutMultiEdgeSet G S := hcut_emp ▸ Finset.notMem_empty e
        simp only [cutMultiEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and,
          not_not] at hnc
        rcases hev with ht | hh
        · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht ▸ hvS⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnc.right (ht ▸ hvS)⟩⟩⟩
        · have htS : G.tail e ∉ S := fun ht => (hh ▸ hvS) (hnc.left ht)
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htS⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh ▸ hvS⟩⟩⟩
      have hunion : ES ∪ ESc = Finset.univ := by
        ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        rcases hpart_all e with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (hcut_emp ▸ h) (Finset.notMem_empty e)
      have hsum_m : ES.card + ESc.card = m := by
        rw [← Finset.card_union_of_disjoint hdisj_S_Sc, hunion, Finset.card_univ, Fintype.card_fin]
      have hES_lt : (subEdgeSetPriv G S).card < m := by
        have hpos : 0 < ESc.card := Finset.card_pos.mpr hESc_ne
        have hEq : (subEdgeSetPriv G S).card = ES.card := rfl
        omega
      have hESc_lt : (subEdgeSetPriv G Sc).card < m := by
        have hpos : 0 < ES.card := Finset.card_pos.mpr hES_ne
        have hEq : (subEdgeSetPriv G Sc).card = ESc.card := rfl
        omega
      rcases jaeger_zero_cut_side G hbr S hcut_emp hES_lt hih_m with ⟨φ₁, hnz₁, hK₁⟩
      rcases jaeger_zero_cut_side G hbr Sc hcut_Sc_emp hESc_lt hih_m with ⟨φ₂, hnz₂, hK₂⟩
      let φ : Fin m → Z2Cube := fun e => if e ∈ ES then φ₁ e else φ₂ e
      refine ⟨φ, ?_, fun e => ?_⟩
      · rw [isKirchhoffFlow_z2Cube_iff]
        intro v
        rw [← hunion, Finset.sum_union hdisj_S_Sc]
        have hs1 : (∑ e ∈ ES, ((if G.tail e = v then φ e else 0) +
            (if G.head e = v then φ e else 0))) = 0 := by
          trans (∑ e ∈ ES, ((if G.tail e = v then φ₁ e else 0) +
            (if G.head e = v then φ₁ e else 0)))
          · refine Finset.sum_congr rfl fun e he => ?_
            simp only [φ, he, ↓reduceIte]
          · exact hK₁ v
        have hs2 : (∑ e ∈ ESc, ((if G.tail e = v then φ e else 0) +
            (if G.head e = v then φ e else 0))) = 0 := by
          trans (∑ e ∈ ESc, ((if G.tail e = v then φ₂ e else 0) +
            (if G.head e = v then φ₂ e else 0)))
          · refine Finset.sum_congr rfl fun e he => ?_
            have hnot := Finset.disjoint_right.mp hdisj_S_Sc he
            simp only [φ, hnot, ↓reduceIte]
          · exact hK₂ v
        rw [hs1, hs2, add_zero]
      · dsimp only [φ]
        split_ifs with he
        · exact hnz₁ e he
        · have he2 : e ∈ ESc := by
            rcases hpart_all e with h | h | h
            · exact absurd h he
            · exact h
            · exact absurd (hcut_emp ▸ h) (Finset.notMem_empty e)
          exact hnz₂ e he2
    -- Subcase: `cutMultiEdgeCount G S = 2`
    have hcut2 : cutMultiEdgeCount G S = 2 := by omega
    rcases Finset.card_eq_two.mp hcut2 with ⟨e₁, e₂, he₁₂, hcut_eq⟩
    by_cases hboth_emp : ES = ∅ ∧ ESc = ∅
    · have huniv2 : (Finset.univ : Finset (Fin m)) = {e₁, e₂} := by
        ext e; simp only [Finset.mem_univ, true_iff, ← hcut_eq]
        rcases hpart_all e with h | h | h
        · exact absurd (hboth_emp.left ▸ h) (Finset.notMem_empty e)
        · exact absurd (hboth_emp.right ▸ h) (Finset.notMem_empty e)
        · exact h
      exact jaeger_step_digon G hbr hloop he₁₂ huniv2
    have hcut_Sc : cutMultiEdgeSet G Sc = {e₁, e₂} := by
      rw [← hcut_eq]; ext e
      simp only [cutMultiEdgeSet, Sc, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, not_not, or_comm]
    by_cases hES_emp : ES = ∅
    · exact jaeger_step_suppress_two_cut G hbr hloop S he₁₂ hcut_eq hES_emp hih_m
    by_cases hESc_emp : ESc = ∅
    · exact jaeger_step_suppress_two_cut G hbr hloop Sc he₁₂ hcut_Sc hESc_emp hih_m
    have hES_ne : ES.Nonempty := Finset.ne_empty_iff_nonempty.mp hES_emp
    have hESc_ne : ESc.Nonempty := Finset.ne_empty_iff_nonempty.mp hESc_emp
    rcases hScne with ⟨w₁, hw₁Sc⟩
    have hw₁S : w₁ ∉ S := (Finset.mem_sdiff.mp hw₁Sc).right
    rcases hSne with ⟨w₂, hw₂S⟩
    have hw₂Sc : w₂ ∉ Sc := fun h => (Finset.mem_sdiff.mp h).right hw₂S
    have hSc_compl : Finset.univ \ Sc = S := by
      ext v; simp only [Sc, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    rcases jaeger_contract_two_cut_side G hbr S w₁ hw₁S he₁₂ hcut_eq hESc_ne hih_m with
      ⟨φ₁, hnz₁, heq₁, hK₁⟩
    rcases jaeger_contract_two_cut_side G hbr Sc w₂ hw₂Sc he₁₂ hcut_Sc
      (hSc_compl.symm ▸ hES_ne) hih_m with ⟨φ₂, hnz₂, heq₂, hK₂⟩
    have ha_ne : φ₁ e₁ ≠ 0 :=
      hnz₁ e₁ (Finset.mem_union_right _ (Finset.mem_insert_self e₁ {e₂}))
    have hb_ne : φ₂ e₁ ≠ 0 :=
      hnz₂ e₁ (Finset.mem_union_right _ (Finset.mem_insert_self e₁ {e₂}))
    rcases z2Cube_aut_trans (φ₁ e₁) (φ₂ e₁) ha_ne hb_ne with ⟨aut, haut_nz, haut_eq⟩
    let φ : Fin m → Z2Cube := fun e => if e ∈ ES ∪ {e₁, e₂} then φ₁ e else aut (φ₂ e)
    refine ⟨φ, ?_, fun e => ?_⟩
    · rw [isKirchhoffFlow_z2Cube_iff]
      intro v
      have hdisj_all : Disjoint (ES ∪ {e₁, e₂}) ESc := disjoint_union_cut_compl G S hcut_eq
      have hunion_all : (ES ∪ {e₁, e₂}) ∪ ESc = Finset.univ := by
        ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true, ← hcut_eq]
        rcases hpart_all e with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      by_cases hvS : v ∈ S
      · rw [← hunion_all, Finset.sum_union hdisj_all,
          sum_subEdgeSet_compl_eq_zero G S φ hvS, add_zero]
        trans (∑ e ∈ ES ∪ {e₁, e₂}, ((if G.tail e = v then φ₁ e else 0) +
          (if G.head e = v then φ₁ e else 0)))
        · refine Finset.sum_congr rfl fun e he => ?_
          simp only [φ, he, ↓reduceIte]
        · exact hK₁ v hvS
      · have hvSc : v ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩
        have hdisj_all2 : Disjoint (ESc ∪ {e₁, e₂}) ES := by
          refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
          have htS := (Finset.mem_filter.mp h2).right.left
          have hhS := (Finset.mem_filter.mp h2).right.right
          rcases Finset.mem_union.mp h1 with hESc | h12
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hESc).right.left).right htS
          · rw [← hcut_eq] at h12
            rcases (Finset.mem_filter.mp h12).right with ⟨_, hh⟩ | ⟨ht, _⟩
            · exact hh hhS
            · exact ht htS
        have hunion_all2 : (ESc ∪ {e₁, e₂}) ∪ ES = Finset.univ := by
          ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true, ← hcut_eq]
          rcases hpart_all e with h | h | h
          · exact Or.inr h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
        rw [← hunion_all2, Finset.sum_union hdisj_all2]
        have hES0 : ∑ e ∈ ES, ((if G.tail e = v then φ e else 0) +
            (if G.head e = v then φ e else 0)) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          have hnt : G.tail e ≠ v := fun h => hvS (h ▸ (Finset.mem_filter.mp he).right.left)
          have hnh : G.head e ≠ v := fun h => hvS (h ▸ (Finset.mem_filter.mp he).right.right)
          simp only [hnt, hnh, ↓reduceIte, add_zero]
        rw [hES0, add_zero]
        have hmatch : ∀ e ∈ ESc ∪ {e₁, e₂}, φ e = aut (φ₂ e) := by
          intro e he
          rcases Finset.mem_union.mp he with hESc | h12
          · have hnot : e ∉ ES ∪ {e₁, e₂} := Finset.disjoint_right.mp hdisj_all hESc
            simp only [φ, hnot, ↓reduceIte]
          · have hin : e ∈ ES ∪ {e₁, e₂} := Finset.mem_union_right _ h12
            simp only [φ, hin, ↓reduceIte]
            simp only [Finset.mem_insert, Finset.mem_singleton] at h12
            rcases h12 with rfl | rfl
            · exact haut_eq.symm
            · rw [← heq₁, ← heq₂]; exact haut_eq.symm
        have hcongr : ∀ e ∈ ESc ∪ {e₁, e₂},
            ((if G.tail e = v then φ e else 0) + (if G.head e = v then φ e else 0)) =
            aut ((if G.tail e = v then φ₂ e else 0) + (if G.head e = v then φ₂ e else 0)) := by
          intro e he
          rw [hmatch e he, map_add]
          congr 1
          · by_cases h : G.tail e = v <;> simp only [h, ↓reduceIte, map_zero]
          · by_cases h : G.head e = v <;> simp only [h, ↓reduceIte, map_zero]
        rw [Finset.sum_congr rfl hcongr, ← map_sum aut, hK₂ v hvSc, map_zero]
    · dsimp only [φ]
      split_ifs with he
      · exact hnz₁ e he
      · have he2 : e ∈ ESc ∪ {e₁, e₂} := by
          rcases hpart_all e with h | h | h
          · exact absurd (Finset.mem_union_left _ h) he
          · exact Finset.mem_union_left _ h
          · exact absurd (Finset.mem_union_right _ (hcut_eq ▸ h)) he
        exact haut_nz (φ₂ e) (hnz₂ e he2)

/-- F. Jaeger's universal `8`-flow theorem (1979): a finite multigraph admits a nowhere-zero
`8`-flow (equivalently a `(ZMod 2)^3`-flow) if and only if it is bridgeless. -/
theorem jaeger_eight_flow_iff_bridgeless {n m : ℕ} (G : FinLoopMultigraph n m) :
    (IsBridgelessMulti G ↔ HasNowhereZeroGroupFlow G (ZMod 2 × ZMod 2 × ZMod 2)) ∧
      (IsBridgelessMulti G ↔ HasNowhereZeroIntFlow G 8) := by
  have h1 : IsBridgelessMulti G → HasNowhereZeroGroupFlow G Z2Cube :=
    fun hbr => jaeger_eight_flow_strong_ind (n + m) G le_rfl hbr
  have h2 : HasNowhereZeroGroupFlow G Z2Cube → IsBridgelessMulti G :=
    (nowhereZeroFlow_flip_and_not_bridge G ∅ Z2Cube 8).right.right
  have h3 : HasNowhereZeroIntFlow G 8 → IsBridgelessMulti G := by
    rintro ⟨φ, hK, hbd⟩
    have hgrp : HasNowhereZeroGroupFlow G ℤ :=
      ⟨φ, hK, fun e h0 => by have := (hbd e).left; rw [h0, abs_zero] at this; omega⟩
    exact (nowhereZeroFlow_flip_and_not_bridge G ∅ ℤ 8).right.right hgrp
  exact ⟨⟨h1, h2⟩, ⟨fun hbr => exists_int_eight_flow_of_z2Cube (h1 hbr), h3⟩⟩

/-! #### Regular bipartite Hall matching peeling, Tait's theorem, Petersen snark, and `2`-factors -/

private theorem hall_peel_matching {n m : ℕ} (G : FinLoopMultigraph n m)
    (E : Finset (Fin m)) (S T : Finset (Fin n)) (r : ℕ) (hr : 1 ≤ r)
    (hE_src : ∀ e ∈ E, G.tail e ∈ S) (hE_dst : ∀ e ∈ E, G.head e ∈ T)
    (hout : ∀ v ∈ S, (E.filter fun e => G.tail e = v).card = r)
    (hin : ∀ w ∈ T, (E.filter fun e => G.head e = w).card = r) :
    ∃ M ⊆ E,
      (∀ v ∈ S, (M.filter fun e => G.tail e = v).card = 1) ∧
      (∀ w ∈ T, (M.filter fun e => G.head e = w).card = 1) := by
  have hfiber : ∀ (g : Fin m → Fin n) (U : Finset (Fin n)),
      (∀ e ∈ E, g e ∈ U) → (∀ u ∈ U, (E.filter fun e => g e = u).card = r) →
      E.card = U.card * r := by
    intro g U hmem hdeg
    have hunion : U.biUnion (fun u => E.filter fun e => g e = u) = E := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, heE, _⟩ => heE, fun heE => ⟨g e, hmem e heE, heE, rfl⟩⟩
    rw [← hunion, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun u hu => hdeg u hu, Finset.sum_const, smul_eq_mul]
    · intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr fun e h1 h2 => hne ?_
      exact (Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right
  have hST_card : S.card = T.card := by
    have hmul : S.card * r = T.card * r :=
      (hfiber G.tail S hE_src hout).symm.trans (hfiber G.head T hE_dst hin)
    exact Nat.eq_of_mul_eq_mul_right hr hmul
  let nbr : {v : Fin n // v ∈ S} → Finset (Fin n) :=
    fun v => (E.filter fun e => G.tail e = v.val).image G.head
  have hhall : ∀ A : Finset {v : Fin n // v ∈ S}, A.card ≤ (A.biUnion nbr).card := by
    intro A
    let Av : Finset (Fin n) := A.image Subtype.val
    have hAv_card : Av.card = A.card := Finset.card_image_of_injective A Subtype.val_injective
    have hAv_sub : Av ⊆ S := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
      exact x.property
    let EA : Finset (Fin m) := Av.biUnion (fun v => E.filter fun e => G.tail e = v)
    have hEA_card : EA.card = A.card * r := by
      rw [Finset.card_biUnion]
      · rw [Finset.sum_congr rfl fun v hv => hout v (hAv_sub hv), Finset.sum_const, smul_eq_mul,
          hAv_card]
      · intro v₁ _ v₂ _ hne
        refine Finset.disjoint_left.mpr fun e h1 h2 => hne ?_
        exact (Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right
    have hN_sub : A.biUnion nbr ⊆ T := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨v, _, hwv⟩
      rcases Finset.mem_image.mp hwv with ⟨e, he, rfl⟩
      exact hE_dst e (Finset.mem_filter.mp he).left
    have hEA_sub : EA ⊆ (A.biUnion nbr).biUnion (fun w => E.filter fun e => G.head e = w) := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨v, hvAv, hev⟩
      rcases Finset.mem_image.mp hvAv with ⟨x, hxA, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨G.head e, ?_,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hev).left, rfl⟩⟩
      exact Finset.mem_biUnion.mpr ⟨x, hxA, Finset.mem_image_of_mem G.head hev⟩
    have hEA_le : EA.card ≤ (A.biUnion nbr).card * r := by
      calc
        EA.card ≤ ((A.biUnion nbr).biUnion (fun w => E.filter fun e => G.head e = w)).card :=
          Finset.card_le_card hEA_sub
        _ = ∑ w ∈ A.biUnion nbr, (E.filter fun e => G.head e = w).card := by
          rw [Finset.card_biUnion]
          intro w₁ _ w₂ _ hne
          refine Finset.disjoint_left.mpr fun e h1 h2 => hne ?_
          exact (Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right
        _ = (A.biUnion nbr).card * r := by
          rw [Finset.sum_congr rfl fun w hw => hin w (hN_sub hw), Finset.sum_const, smul_eq_mul]
    rw [hEA_card] at hEA_le
    exact Nat.le_of_mul_le_mul_right hEA_le hr
  rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hhall with ⟨f, hfinj, hfnbr⟩
  have hf_img : (Finset.univ : Finset {v : Fin n // v ∈ S}).image f = T := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩
      rcases Finset.mem_image.mp (hfnbr v) with ⟨e, he, hEq⟩
      exact hEq ▸ hE_dst e (Finset.mem_filter.mp he).left
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe, hST_card]
  have hcands_ne : ∀ v : {v : Fin n // v ∈ S},
      (E.filter fun e => G.tail e = v.val ∧ G.head e = f v).Nonempty := by
    intro v
    rcases Finset.mem_image.mp (hfnbr v) with ⟨e, he, hEq⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).left,
      (Finset.mem_filter.mp he).right, hEq⟩⟩
  let pick : {v : Fin n // v ∈ S} → Fin m :=
    fun v => (E.filter fun e => G.tail e = v.val ∧ G.head e = f v).min' (hcands_ne v)
  have hpick_spec : ∀ v : {v : Fin n // v ∈ S},
      pick v ∈ E ∧ G.tail (pick v) = v.val ∧ G.head (pick v) = f v := by
    intro v
    have hm := Finset.min'_mem _ (hcands_ne v)
    exact ⟨(Finset.mem_filter.mp hm).left, (Finset.mem_filter.mp hm).right.left,
      (Finset.mem_filter.mp hm).right.right⟩
  let M : Finset (Fin m) := (Finset.univ : Finset {v : Fin n // v ∈ S}).image pick
  refine ⟨M, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨v, _, rfl⟩
    exact (hpick_spec v).left
  · intro v hvS
    have hEq : M.filter (fun e => G.tail e = v) = {pick ⟨v, hvS⟩} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨heM, ht⟩
        rcases Finset.mem_image.mp heM with ⟨x, _, rfl⟩
        have hxv : x = ⟨v, hvS⟩ := Subtype.ext ((hpick_spec x).right.left.symm.trans ht)
        rw [hxv]
      · rintro rfl
        exact ⟨Finset.mem_image_of_mem pick (Finset.mem_univ _), (hpick_spec ⟨v, hvS⟩).right.left⟩
    rw [hEq, Finset.card_singleton]
  · intro w hwT
    have hwImg : w ∈ (Finset.univ : Finset {v : Fin n // v ∈ S}).image f := hf_img.symm ▸ hwT
    rcases Finset.mem_image.mp hwImg with ⟨v₀, _, hv₀⟩
    have hEq : M.filter (fun e => G.head e = w) = {pick v₀} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨heM, hh⟩
        rcases Finset.mem_image.mp heM with ⟨x, _, rfl⟩
        have hxv : x = v₀ := hfinj ((hpick_spec x).right.right.symm.trans (hh.trans hv₀.symm))
        rw [hxv]
      · rintro rfl
        exact ⟨Finset.mem_image_of_mem pick (Finset.mem_univ _),
          (hpick_spec v₀).right.right.trans hv₀⟩
    rw [hEq, Finset.card_singleton]

/-- Predicate that a multigraph admits a proper `c`-edge-coloring (incident edges have distinct
colors). -/
@[expose] def IsProperMultiEdgeColorable {n m : ℕ} (G : FinLoopMultigraph n m) (c : ℕ) : Prop :=
  ∃ col : Fin m → Fin c, ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ →
    (G.tail e₁ = G.tail e₂ ∨ G.tail e₁ = G.head e₂ ∨
      G.head e₁ = G.tail e₂ ∨ G.head e₁ = G.head e₂) →
    col e₁ ≠ col e₂

private def colorToV4 : Fin 3 → ZMod 2 × ZMod 2
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (1, 1)

private theorem multiEdge_share_vertex {n m : ℕ} {G : FinLoopMultigraph n m}
    {e₁ e₂ : Fin m} {v : Fin n}
    (h1 : G.tail e₁ = v ∨ G.head e₁ = v) (h2 : G.tail e₂ = v ∨ G.head e₂ = v) :
    G.tail e₁ = G.tail e₂ ∨ G.tail e₁ = G.head e₂ ∨
      G.head e₁ = G.tail e₂ ∨ G.head e₁ = G.head e₂ := by
  rcases h1 with ha | ha <;> rcases h2 with hb | hb
  · exact Or.inl (ha.trans hb.symm)
  · exact Or.inr (Or.inl (ha.trans hb.symm))
  · exact Or.inr (Or.inr (Or.inl (ha.trans hb.symm)))
  · exact Or.inr (Or.inr (Or.inr (ha.trans hb.symm)))

private theorem colorToV4_flow_of_cubic_coloring {n m : ℕ} {G : FinLoopMultigraph n m}
    (hloop : IsLooplessMulti G) (hreg : ∀ v : Fin n, multiVertDegree G v = 3)
    {col : Fin m → Fin 3}
    (hcol : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ →
      (G.tail e₁ = G.tail e₂ ∨ G.tail e₁ = G.head e₂ ∨
        G.head e₁ = G.tail e₂ ∨ G.head e₁ = G.head e₂) → col e₁ ≠ col e₂) :
    IsNowhereZeroGroupFlow G (fun e => colorToV4 (col e)) := by
  refine ⟨fun v => ?_, fun e => ?_⟩
  · let tSet := Finset.univ.filter fun e : Fin m => G.tail e = v
    let hSet := Finset.univ.filter fun e : Fin m => G.head e = v
    have hdisj : Disjoint tSet hSet := Finset.disjoint_left.mpr fun e h1 h2 =>
      hloop e ((Finset.mem_filter.mp h1).right.trans (Finset.mem_filter.mp h2).right.symm)
    have hcard : (tSet ∪ hSet).card = 3 := by
      rw [Finset.card_union_of_disjoint hdisj]
      exact hreg v
    have hinj : Set.InjOn col ((tSet ∪ hSet : Finset (Fin m)) : Set (Fin m)) := by
      intro e₁ h1 e₂ h2 hEq
      have h1' : e₁ ∈ tSet ∪ hSet := Finset.mem_coe.mp h1
      have h2' : e₂ ∈ tSet ∪ hSet := Finset.mem_coe.mp h2
      by_contra hne
      have he1 : G.tail e₁ = v ∨ G.head e₁ = v := by
        rcases Finset.mem_union.mp h1' with h | h
        · exact Or.inl (Finset.mem_filter.mp h).right
        · exact Or.inr (Finset.mem_filter.mp h).right
      have he2 : G.tail e₂ = v ∨ G.head e₂ = v := by
        rcases Finset.mem_union.mp h2' with h | h
        · exact Or.inl (Finset.mem_filter.mp h).right
        · exact Or.inr (Finset.mem_filter.mp h).right
      exact hcol e₁ e₂ hne (multiEdge_share_vertex he1 he2) hEq
    have himg : (tSet ∪ hSet).image col = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin]
    have hsum0 : (∑ e ∈ tSet ∪ hSet, colorToV4 (col e)) = (0, 0) := by
      have hbij : (∑ e ∈ tSet ∪ hSet, colorToV4 (col e)) =
          ∑ c : Fin 3, colorToV4 c := by
        rw [← himg, Finset.sum_image hinj]
      rw [hbij]
      decide
    rw [Finset.sum_union hdisj] at hsum0
    have hadd_self : ∀ x : ZMod 2 × ZMod 2, x + x = (0, 0) := fun x =>
      Prod.ext (CharTwo.add_self_eq_zero x.fst) (CharTwo.add_self_eq_zero x.snd)
    calc
      ∑ e ∈ tSet, colorToV4 (col e)
        = (∑ e ∈ tSet, colorToV4 (col e)) +
            ((∑ e ∈ hSet, colorToV4 (col e)) + (∑ e ∈ hSet, colorToV4 (col e))) := by
          rw [hadd_self, Prod.mk_zero_zero, add_zero]
      _ = ((∑ e ∈ tSet, colorToV4 (col e)) + (∑ e ∈ hSet, colorToV4 (col e))) +
            ∑ e ∈ hSet, colorToV4 (col e) := by rw [add_assoc]
      _ = ∑ e ∈ hSet, colorToV4 (col e) := by rw [hsum0, Prod.mk_zero_zero, zero_add]
  · have hnz : ∀ c : Fin 3, colorToV4 c ≠ 0 := by decide
    exact hnz (col e)

/-- P. G. Tait's theorem (1880): a loopless cubic multigraph has a nowhere-zero `4`-flow iff it is
properly `3`-edge-colorable. -/
theorem tait_cubic_four_flow_iff_three_edge_colorable {n m : ℕ} (G : FinLoopMultigraph n m)
    (hloop : IsLooplessMulti G) (hreg : ∀ v : Fin n, multiVertDegree G v = 3) :
    HasNowhereZeroIntFlow G 4 ↔ IsProperMultiEdgeColorable G 3 := by
  constructor
  · rintro ⟨φ, hK, hbd⟩
    let R : Finset (Fin m) := Finset.univ.filter fun e => (φ e : ZMod 4) = 3
    let G' : FinLoopMultigraph n m := flipEdgeOrient G R
    let φ' : Fin m → ℤ := fun e => if e ∈ R then -φ e else φ e
    have hK' : IsKirchhoffFlow G' φ' := isKirchhoffFlow_flipEdgeOrient hK
    have hmod4 : ∀ e : Fin m, (φ' e : ZMod 4) = 1 ∨ (φ' e : ZMod 4) = 2 := by
      intro e
      have hvals : φ e = 1 ∨ φ e = 2 ∨ φ e = 3 ∨ φ e = -1 ∨ φ e = -2 ∨ φ e = -3 := by
        have h1 := (hbd e).left
        have h2 := (hbd e).right
        have habs : |φ e| = 1 ∨ |φ e| = 2 ∨ |φ e| = 3 := by omega
        rcases habs with h | h | h
        · rcases abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp h with h' | h' <;>
            simp only [h', true_or, or_true]
        · rcases abs_eq (by omega : (0 : ℤ) ≤ 2) |>.mp h with h' | h' <;>
            simp only [h', true_or, or_true]
        · rcases abs_eq (by omega : (0 : ℤ) ≤ 3) |>.mp h with h' | h' <;>
            simp only [h', true_or, or_true]
      dsimp only [φ']
      rcases hvals with h | h | h | h | h | h
      · have hnot : e ∉ R := fun hr => by
          have h3 := (Finset.mem_filter.mp hr).right; rw [h] at h3; exact absurd h3 (by decide)
        simp only [hnot, ↓reduceIte, h]; exact Or.inl (by decide)
      · have hnot : e ∉ R := fun hr => by
          have h3 := (Finset.mem_filter.mp hr).right; rw [h] at h3; exact absurd h3 (by decide)
        simp only [hnot, ↓reduceIte, h]; exact Or.inr (by decide)
      · have hin : e ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; decide⟩
        simp only [hin, ↓reduceIte, h]; exact Or.inl (by decide)
      · have hin : e ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; decide⟩
        simp only [hin, ↓reduceIte, h]; exact Or.inl (by decide)
      · have hnot : e ∉ R := fun hr => by
          have h3 := (Finset.mem_filter.mp hr).right; rw [h] at h3; exact absurd h3 (by decide)
        simp only [hnot, ↓reduceIte, h]; exact Or.inr (by decide)
      · have hnot : e ∉ R := fun hr => by
          have h3 := (Finset.mem_filter.mp hr).right; rw [h] at h3; exact absurd h3 (by decide)
        simp only [hnot, ↓reduceIte, h]; exact Or.inl (by decide)
    have hloop' : IsLooplessMulti G' := by
      intro e
      dsimp only [G', flipEdgeOrient]
      split_ifs
      · exact (hloop e).symm
      · exact hloop e
    have hdeg' : ∀ v : Fin n, multiVertDegree G' v = 3 := by
      intro v
      have hfl := subDeg_flipEdgeOrient G R Finset.univ v
      change multiVertDegree G' v = multiVertDegree G v at hfl
      rw [hfl, hreg v]
    let M₀ : Finset (Fin m) := Finset.univ.filter fun e => (φ' e : ZMod 4) = 2
    let H : Finset (Fin m) := Finset.univ.filter fun e => (φ' e : ZMod 4) = 1
    have hdisj_M0_H : Disjoint M₀ H := Finset.disjoint_left.mpr fun e h1 h2 =>
      absurd ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right)
        (by decide)
    have hunion_M0_H : M₀ ∪ H = Finset.univ := by
      ext e
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, M₀, H, Finset.mem_filter, true_and]
      exact (hmod4 e).symm
    have hdeg_split : ∀ v : Fin n,
        ((H.filter fun e => G'.tail e = v).card + (H.filter fun e => G'.head e = v).card) +
        ((M₀.filter fun e => G'.tail e = v).card +
          (M₀.filter fun e => G'.head e = v).card) = 3 := by
      intro v
      have hsub := subDeg_add_sdiff G' (Finset.subset_univ M₀) v
      have hsdiff : Finset.univ \ M₀ = H := by
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, M₀, H, Finset.mem_filter]
        rcases hmod4 e with h1 | h2
        · exact ⟨fun _ => h1, fun _ => by rw [h1]; decide⟩
        · exact ⟨fun h => absurd h2 h, fun h => absurd (h2.symm.trans h) (by decide)⟩
      rw [hsdiff] at hsub
      unfold subDeg at hsub
      have hv3 := hdeg' v
      unfold multiVertDegree at hv3
      omega
    have hZ4_bal : ∀ v : Fin n,
        (((H.filter fun e => G'.tail e = v).card : ZMod 4) +
          2 * ((M₀.filter fun e => G'.tail e = v).card : ZMod 4)) =
        (((H.filter fun e => G'.head e = v).card : ZMod 4) +
          2 * ((M₀.filter fun e => G'.head e = v).card : ZMod 4)) := by
      intro v
      have hsum_cast : ∀ (P : Fin m → Prop) [DecidablePred P],
          ((∑ e ∈ Finset.univ.filter P, φ' e : ℤ) : ZMod 4) =
          (((H.filter P).card : ZMod 4) + 2 * ((M₀.filter P).card : ZMod 4)) := by
        intro P _
        have hms : ((∑ e ∈ Finset.univ.filter P, φ' e : ℤ) : ZMod 4) =
            ∑ e ∈ Finset.univ.filter P, (φ' e : ZMod 4) :=
          map_sum (Int.castRingHom (ZMod 4)) φ' (Finset.univ.filter P)
        rw [hms]
        have hpart : Finset.univ.filter P = H.filter P ∪ M₀.filter P := by
          ext e
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hP
            have hm : e ∈ M₀ ∪ H := hunion_M0_H.symm ▸ Finset.mem_univ e
            rcases Finset.mem_union.mp hm with hM | hH
            · exact Or.inr ⟨hM, hP⟩
            · exact Or.inl ⟨hH, hP⟩
          · rintro (⟨_, hP⟩ | ⟨_, hP⟩) <;> exact hP
        rw [hpart, Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _) hdisj_M0_H.symm)]
        congr 1
        · rw [Finset.sum_congr rfl fun e he =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp he).left).right,
            Finset.sum_const, nsmul_eq_mul, mul_one]
        · rw [Finset.sum_congr rfl fun e he =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp he).left).right,
            Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hKv := congrArg (Int.castRingHom (ZMod 4)) (hK' v)
      simpa only [Int.coe_castRingHom, hsum_cast] using hKv
    have hcheck4 : ∀ o i t0 h0 : Fin 4,
        o.val + i.val + t0.val + h0.val = 3 →
        (o.val : ZMod 4) + 2 * (t0.val : ZMod 4) = (i.val : ZMod 4) + 2 * (h0.val : ZMod 4) →
        t0.val + h0.val = 1 ∧ ((o.val = 2 ∧ i.val = 0) ∨ (o.val = 0 ∧ i.val = 2)) := by
      decide
    have hlocal : ∀ v : Fin n,
        subDeg G' M₀ v = 1 ∧
        (((H.filter fun e => G'.tail e = v).card = 2 ∧
          (H.filter fun e => G'.head e = v).card = 0) ∨
         ((H.filter fun e => G'.tail e = v).card = 0 ∧
          (H.filter fun e => G'.head e = v).card = 2)) := by
      intro v
      have hds := hdeg_split v
      have hzb := hZ4_bal v
      set o := (H.filter fun e => G'.tail e = v).card
      set i := (H.filter fun e => G'.head e = v).card
      set t0 := (M₀.filter fun e => G'.tail e = v).card
      set h0 := (M₀.filter fun e => G'.head e = v).card
      exact hcheck4 ⟨o, by omega⟩ ⟨i, by omega⟩ ⟨t0, by omega⟩ ⟨h0, by omega⟩
        (by dsimp only; omega) hzb
    let S : Finset (Fin n) := Finset.univ.filter fun v => (H.filter fun e => G'.tail e = v).card = 2
    let T : Finset (Fin n) := Finset.univ.filter fun v => (H.filter fun e => G'.head e = v).card = 2
    have hH_end : ∀ (g : Fin m → Fin n),
        (∀ v : Fin n, (H.filter fun x => g x = v).card = 2 ∨
          (H.filter fun x => g x = v).card = 0) →
        ∀ e ∈ H, g e ∈ Finset.univ.filter fun v => (H.filter fun x => g x = v).card = 2 := by
      intro g h02 e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hpos : 0 < (H.filter fun x => g x = g e).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      rcases h02 (g e) with h2 | h0
      · exact h2
      · omega
    have hH_src : ∀ e ∈ H, G'.tail e ∈ S :=
      hH_end G'.tail fun v => (hlocal v).right.imp And.left And.left
    have hH_dst : ∀ e ∈ H, G'.head e ∈ T :=
      hH_end G'.head fun v => ((hlocal v).right.imp And.right And.right).symm
    rcases hall_peel_matching G' H S T 2 (by omega) hH_src hH_dst
      (fun v hv => (Finset.mem_filter.mp hv).right)
      (fun w hw => (Finset.mem_filter.mp hw).right) with ⟨M₁, hM₁sub, hM₁out, hM₁in⟩
    let M₂ : Finset (Fin m) := H \ M₁
    have hM₁_deg : ∀ v : Fin n, subDeg G' M₁ v = 1 := by
      intro v
      unfold subDeg
      rcases (hlocal v).right with ⟨ho2, hi0⟩ | ⟨ho0, hi2⟩
      · have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho2⟩
        have h1 := hM₁out v hvS
        have h2 : (M₁.filter fun e => G'.head e = v).card = 0 := by
          have hle := Finset.card_le_card
            (Finset.filter_subset_filter (fun e => G'.head e = v) hM₁sub)
          omega
        omega
      · have hvT : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩
        have h2 := hM₁in v hvT
        have h1 : (M₁.filter fun e => G'.tail e = v).card = 0 := by
          have hle := Finset.card_le_card
            (Finset.filter_subset_filter (fun e => G'.tail e = v) hM₁sub)
          omega
        omega
    have hM₂_deg : ∀ v : Fin n, subDeg G' M₂ v = 1 := by
      intro v
      have hadd := subDeg_add_sdiff G' hM₁sub v
      have h1 := hM₁_deg v
      have hH2 : subDeg G' H v = 2 := by
        unfold subDeg
        rcases (hlocal v).right with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
      change subDeg G' (H \ M₁) v = 1
      omega
    let col : Fin m → Fin 3 := fun e => if e ∈ M₀ then 0 else if e ∈ M₁ then 1 else 2
    refine ⟨col, fun e₁ e₂ hne hinc hcol_eq => ?_⟩
    have hshared : ∃ v : Fin n, (G'.tail e₁ = v ∨ G'.head e₁ = v) ∧
        (G'.tail e₂ = v ∨ G'.head e₂ = v) := by
      have hend_eq : ∀ (e : Fin m) (v : Fin n),
          (G'.tail e = v ∨ G'.head e = v) ↔ (G.tail e = v ∨ G.head e = v) := by
        intro e v
        dsimp only [G', flipEdgeOrient]
        split_ifs
        · exact or_comm
        · exact Iff.rfl
      rcases hinc with h | h | h | h
      · exact ⟨G.tail e₁, (hend_eq e₁ _).mpr (Or.inl rfl), (hend_eq e₂ _).mpr (Or.inl h.symm)⟩
      · exact ⟨G.tail e₁, (hend_eq e₁ _).mpr (Or.inl rfl), (hend_eq e₂ _).mpr (Or.inr h.symm)⟩
      · exact ⟨G.head e₁, (hend_eq e₁ _).mpr (Or.inr rfl), (hend_eq e₂ _).mpr (Or.inl h.symm)⟩
      · exact ⟨G.head e₁, (hend_eq e₁ _).mpr (Or.inr rfl), (hend_eq e₂ _).mpr (Or.inr h.symm)⟩
    rcases hshared with ⟨v, hv1, hv2⟩
    have htwo_ge : ∀ (M : Finset (Fin m)), e₁ ∈ M → e₂ ∈ M → 2 ≤ subDeg G' M v := by
      intro M hm1 hm2
      unfold subDeg
      have hdisj_th : Disjoint (M.filter fun e => G'.tail e = v)
          (M.filter fun e => G'.head e = v) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          hloop' e ((Finset.mem_filter.mp h1).right.trans (Finset.mem_filter.mp h2).right.symm)
      rw [← Finset.card_union_of_disjoint hdisj_th]
      have hsub2 : ({e₁, e₂} : Finset (Fin m)) ⊆
          (M.filter fun e => G'.tail e = v) ∪ (M.filter fun e => G'.head e = v) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · rcases hv1 with ht | hh
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm1, ht⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm1, hh⟩)
        · rcases hv2 with ht | hh
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm2, ht⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm2, hh⟩)
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_pair hne] at hc
      exact hc
    by_cases h1M0 : e₁ ∈ M₀ <;> by_cases h2M0 : e₂ ∈ M₀
    · have h2 := htwo_ge M₀ h1M0 h2M0
      have h1 := (hlocal v).left
      omega
    · simp only [col, h1M0, h2M0, ↓reduceIte] at hcol_eq
      split_ifs at hcol_eq <;> exact absurd hcol_eq (by decide)
    · simp only [col, h1M0, h2M0, ↓reduceIte] at hcol_eq
      split_ifs at hcol_eq <;> exact absurd hcol_eq (by decide)
    · have h1H : e₁ ∈ H := by
        have hm : e₁ ∈ M₀ ∪ H := hunion_M0_H.symm ▸ Finset.mem_univ e₁
        exact (Finset.mem_union.mp hm).resolve_left h1M0
      have h2H : e₂ ∈ H := by
        have hm : e₂ ∈ M₀ ∪ H := hunion_M0_H.symm ▸ Finset.mem_univ e₂
        exact (Finset.mem_union.mp hm).resolve_left h2M0
      by_cases h1M1 : e₁ ∈ M₁ <;> by_cases h2M1 : e₂ ∈ M₁
      · have h2 := htwo_ge M₁ h1M1 h2M1
        have h1 := hM₁_deg v
        omega
      · simp only [col, h1M0, h2M0, h1M1, h2M1, ↓reduceIte] at hcol_eq
        exact absurd hcol_eq (by decide)
      · simp only [col, h1M0, h2M0, h1M1, h2M1, ↓reduceIte] at hcol_eq
        exact absurd hcol_eq (by decide)
      · have h2 := htwo_ge M₂ (Finset.mem_sdiff.mpr ⟨h1H, h1M1⟩)
          (Finset.mem_sdiff.mpr ⟨h2H, h2M1⟩)
        have h1 := hM₂_deg v
        omega
  · rintro ⟨col, hcol⟩
    exact exists_int_four_flow_of_zmod2_prod
      ⟨fun e => colorToV4 (col e), colorToV4_flow_of_cubic_coloring hloop hreg hcol⟩

/-- The Petersen snark on `10` vertices and `15` edges (outer `5`-cycle `0..4`, spokes `5..9`,
inner pentagram `10..14`). -/
@[expose] def petersenSnarkMulti : FinLoopMultigraph 10 15 where
  tail
    | ⟨0, _⟩ | ⟨5, _⟩ => 0
    | ⟨1, _⟩ | ⟨6, _⟩ => 1
    | ⟨2, _⟩ | ⟨7, _⟩ => 2
    | ⟨3, _⟩ | ⟨8, _⟩ => 3
    | ⟨4, _⟩ | ⟨9, _⟩ => 4
    | ⟨10, _⟩ => 5
    | ⟨11, _⟩ => 6
    | ⟨12, _⟩ => 7
    | ⟨13, _⟩ => 8
    | ⟨14, _⟩ => 9
  head
    | ⟨4, _⟩ => 0
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
    | ⟨3, _⟩ => 4
    | ⟨5, _⟩ | ⟨13, _⟩ => 5
    | ⟨6, _⟩ | ⟨14, _⟩ => 6
    | ⟨7, _⟩ | ⟨10, _⟩ => 7
    | ⟨8, _⟩ | ⟨11, _⟩ => 8
    | ⟨9, _⟩ | ⟨12, _⟩ => 9

/-- Explicit nowhere-zero integer `5`-flow on `petersenSnarkMulti`. -/
@[expose] def petersenFiveFlow : Fin 15 → ℤ
  | ⟨0, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => 2
  | ⟨1, _⟩ | ⟨6, _⟩ | ⟨8, _⟩ | ⟨10, _⟩ => 1
  | ⟨2, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨7, _⟩ | ⟨9, _⟩ | ⟨11, _⟩ => -2
  | ⟨12, _⟩ | ⟨13, _⟩ => -1
  | ⟨14, _⟩ => -3

private theorem petersen_isMultiKEdgeConn_three : IsMultiKEdgeConn petersenSnarkMulti 3 := by
  have hloop : IsLooplessMulti petersenSnarkMulti := by decide
  have hreg : ∀ v : Fin 10, multiVertDegree petersenSnarkMulti v = 3 := by decide
  have hsimple : ∀ u v : Fin 10,
      (Finset.univ.filter fun e : Fin 15 =>
        (petersenSnarkMulti.tail e = u ∧ petersenSnarkMulti.head e = v) ∨
        (petersenSnarkMulti.tail e = v ∧ petersenSnarkMulti.head e = u)).card ≤ 1 := by
    decide
  let nbr : Fin 10 → Finset (Fin 10) := fun u =>
    Finset.univ.filter fun v => MultiEdgeAdj petersenSnarkMulti Finset.univ u v
  have hno_tri : ∀ u v : Fin 10, v ∈ nbr u → Disjoint (nbr u) (nbr v) := by decide
  have hcommon : ∀ u v : Fin 10, u ≠ v → (nbr u ∩ nbr v).card ≤ 1 := by decide
  have hdeg_nbr : ∀ u : Fin 10, (nbr u).card = 3 := by decide
  have hsub_cut_eq : ∀ S : Finset (Fin 10),
      cutMultiEdgeCount petersenSnarkMulti S + 2 * (subEdgeSetPriv petersenSnarkMulti S).card =
        3 * S.card := by
    intro S
    have hsum_deg : ∑ v ∈ S, multiVertDegree petersenSnarkMulti v = 3 * S.card := by
      rw [Finset.sum_congr rfl fun v _ => hreg v, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rw [← hsum_deg]
    have hterm : ∀ v : Fin 10, multiVertDegree petersenSnarkMulti v =
        ∑ e : Fin 15, ((if petersenSnarkMulti.tail e = v then 1 else 0) +
          (if petersenSnarkMulti.head e = v then 1 else 0)) := by
      intro v
      unfold multiVertDegree
      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
        add_zero, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
        smul_eq_mul, mul_one, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_comm]
    have hedge : ∀ e : Fin 15,
        (∑ v ∈ S, ((if petersenSnarkMulti.tail e = v then 1 else 0) +
          (if petersenSnarkMulti.head e = v then 1 else 0))) =
        (if e ∈ cutMultiEdgeSet petersenSnarkMulti S then 1 else 0) +
          2 * (if e ∈ subEdgeSetPriv petersenSnarkMulti S then 1 else 0) := by
      intro e
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      by_cases ht : petersenSnarkMulti.tail e ∈ S <;>
        by_cases hh : petersenSnarkMulti.head e ∈ S <;>
        simp only [cutMultiEdgeSet, subEdgeSetPriv, Finset.mem_filter, Finset.mem_univ, true_and,
          ht, hh, and_self, and_true, and_false, not_true_eq_false, not_false_eq_true, or_self,
          or_true, ↓reduceIte] <;> decide
    rw [Finset.sum_congr rfl fun e _ => hedge e, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold cutMultiEdgeCount
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hsmall : ∀ S : Finset (Fin 10), 1 ≤ S.card → S.card ≤ 5 →
      3 ≤ cutMultiEdgeCount petersenSnarkMulti S := by
    intro S hS1 hS5
    have hhand := hsub_cut_eq S
    set ES := subEdgeSetPriv petersenSnarkMulti S
    have hdeg_in_le : ∀ v ∈ S, subDeg petersenSnarkMulti ES v = (nbr v ∩ S).card := by
      intro v hvS
      unfold subDeg
      have hdisj : Disjoint (ES.filter fun e => petersenSnarkMulti.tail e = v)
          (ES.filter fun e => petersenSnarkMulti.head e = v) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          hloop e ((Finset.mem_filter.mp h1).right.trans (Finset.mem_filter.mp h2).right.symm)
      rw [← Finset.card_union_of_disjoint hdisj]
      refine Finset.card_bij
        (fun e _ => if petersenSnarkMulti.tail e = v then petersenSnarkMulti.head e
          else petersenSnarkMulti.tail e) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_union.mp he with ht | hh
        · have heES := (Finset.mem_filter.mp ht).left
          have hte := (Finset.mem_filter.mp ht).right
          simp only [hte, ↓reduceIte]
          refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨e, Finset.mem_univ e, Or.inl ⟨hte, rfl⟩⟩⟩, (Finset.mem_filter.mp heES).right.right⟩
        · have heES := (Finset.mem_filter.mp hh).left
          have hhe := (Finset.mem_filter.mp hh).right
          have hnt : petersenSnarkMulti.tail e ≠ v := fun ht => hloop e (ht.trans hhe.symm)
          simp only [hnt, ↓reduceIte]
          refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨e, Finset.mem_univ e, Or.inr ⟨rfl, hhe⟩⟩⟩, (Finset.mem_filter.mp heES).right.left⟩
      · intro e₁ h1 e₂ h2 hEq
        set u := if petersenSnarkMulti.tail e₁ = v then petersenSnarkMulti.head e₁
          else petersenSnarkMulti.tail e₁
        have he_pair : ∀ e, e ∈ (ES.filter fun e => petersenSnarkMulti.tail e = v) ∪
            (ES.filter fun e => petersenSnarkMulti.head e = v) →
            (if petersenSnarkMulti.tail e = v then petersenSnarkMulti.head e
              else petersenSnarkMulti.tail e) = u →
            (petersenSnarkMulti.tail e = v ∧ petersenSnarkMulti.head e = u) ∨
            (petersenSnarkMulti.tail e = u ∧ petersenSnarkMulti.head e = v) := by
          intro e he hu
          rcases Finset.mem_union.mp he with ht | hh
          · have hte := (Finset.mem_filter.mp ht).right
            simp only [hte, ↓reduceIte] at hu
            exact Or.inl ⟨hte, hu⟩
          · have hhe := (Finset.mem_filter.mp hh).right
            have hnt : petersenSnarkMulti.tail e ≠ v := fun ht => hloop e (ht.trans hhe.symm)
            simp only [hnt, ↓reduceIte] at hu
            exact Or.inr ⟨hu, hhe⟩
        have hmem1 : e₁ ∈ Finset.univ.filter (fun e =>
            (petersenSnarkMulti.tail e = v ∧ petersenSnarkMulti.head e = u) ∨
            (petersenSnarkMulti.tail e = u ∧ petersenSnarkMulti.head e = v)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, he_pair e₁ h1 rfl⟩
        have hmem2 : e₂ ∈ Finset.univ.filter (fun e =>
            (petersenSnarkMulti.tail e = v ∧ petersenSnarkMulti.head e = u) ∨
            (petersenSnarkMulti.tail e = u ∧ petersenSnarkMulti.head e = v)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e₂, he_pair e₂ h2 hEq.symm⟩
        by_contra hne
        have hsub2 : ({e₁, e₂} : Finset (Fin 15)) ⊆ Finset.univ.filter fun e =>
            (petersenSnarkMulti.tail e = v ∧ petersenSnarkMulti.head e = u) ∨
            (petersenSnarkMulti.tail e = u ∧ petersenSnarkMulti.head e = v) := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact hmem1
          · exact hmem2
        have hle := Finset.card_le_card hsub2
        rw [Finset.card_pair hne] at hle
        have hs1 := hsimple v u
        omega
      · intro u hu
        have huNbr := (Finset.mem_inter.mp hu).left
        have huS := (Finset.mem_inter.mp hu).right
        rcases (Finset.mem_filter.mp huNbr).right with ⟨e, _, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
        · have heES : e ∈ ES :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.symm ▸ hvS, hh.symm ▸ huS⟩
          refine ⟨e, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heES, ht⟩), ?_⟩
          simp only [ht, ↓reduceIte, hh]
        · have heES : e ∈ ES :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.symm ▸ huS, hh.symm ▸ hvS⟩
          have hnt : petersenSnarkMulti.tail e ≠ v := fun h => hloop e (h.trans hh.symm)
          refine ⟨e, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heES, hh⟩), ?_⟩
          simp only [hnt, ↓reduceIte]
          exact ht
    have hsum_ES : ∑ v ∈ S, (nbr v ∩ S).card = 2 * ES.card := by
      have h1 : ∑ v ∈ S, (nbr v ∩ S).card = ∑ v ∈ S, subDeg petersenSnarkMulti ES v :=
        Finset.sum_congr rfl fun v hv => (hdeg_in_le v hv).symm
      rw [h1]
      have hterm : ∀ v : Fin 10, subDeg petersenSnarkMulti ES v =
          ∑ e ∈ ES, ((if petersenSnarkMulti.tail e = v then 1 else 0) +
            (if petersenSnarkMulti.head e = v then 1 else 0)) := by
        intro v
        unfold subDeg
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
          add_zero, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
          smul_eq_mul, mul_one, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_comm]
      have h2 : ∀ e ∈ ES, (∑ v ∈ S, ((if petersenSnarkMulti.tail e = v then 1 else 0) +
          (if petersenSnarkMulti.head e = v then 1 else 0))) = 2 := by
        intro e he
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
        have ht : petersenSnarkMulti.tail e ∈ S := (Finset.mem_filter.mp he).right.left
        have hh : petersenSnarkMulti.head e ∈ S := (Finset.mem_filter.mp he).right.right
        simp only [ht, hh, ↓reduceIte]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    -- Case 1: `S.card ≤ 2`
    by_cases hS2 : S.card ≤ 2
    · have hle_each : ∀ v ∈ S, (nbr v ∩ S).card ≤ S.card - 1 := by
        intro v hv
        have hnotv : v ∉ nbr v ∩ S := fun h => by
          rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h).left).right with
            ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> exact hloop e (h1.trans h2.symm)
        have hsub : nbr v ∩ S ⊆ S.erase v := fun u hu =>
          Finset.mem_erase.mpr ⟨fun huv => hnotv (huv ▸ hu), (Finset.mem_inter.mp hu).right⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv] at hle
        exact hle
      have hle_sum : 2 * ES.card ≤ S.card * (S.card - 1) := by
        rw [← hsum_ES]
        calc
          ∑ v ∈ S, (nbr v ∩ S).card ≤ ∑ _v ∈ S, (S.card - 1) := Finset.sum_le_sum hle_each
          _ = S.card * (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
      have hquad : S.card * (S.card - 1) + 3 ≤ 3 * S.card := by
        have hcases : S.card = 1 ∨ S.card = 2 := by omega
        rcases hcases with h | h
        · rw [h]
        · rw [h]; decide
      omega
    -- Case 2: `3 ≤ S.card ≤ 5`
    by_cases hall2 : ∀ v ∈ S, (nbr v ∩ S).card ≤ 2
    · have hle_sum : 2 * ES.card ≤ 2 * S.card := by
        rw [← hsum_ES]
        calc
          ∑ v ∈ S, (nbr v ∩ S).card ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum hall2
          _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      omega
    · push Not at hall2
      rcases hall2 with ⟨v, hvS, hv3⟩
      have hsub_nbr : nbr v ⊆ S := by
        have hle_c : (nbr v).card ≤ (nbr v ∩ S).card := by rw [hdeg_nbr v]; omega
        have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle_c
        exact heq ▸ Finset.inter_subset_right
      have hv_not_nbr : v ∉ nbr v := fun h => by
        rcases (Finset.mem_filter.mp h).right with ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
          exact hloop e (h1.trans h2.symm)
      set T := insert v (nbr v)
      have hTsub : T ⊆ S := Finset.insert_subset hvS hsub_nbr
      have hTcard : T.card = 4 := by
        rw [Finset.card_insert_of_notMem hv_not_nbr, hdeg_nbr v]
      have hRem_card : (S \ T).card ≤ 1 := by
        rw [Finset.card_sdiff_of_subset hTsub]; omega
      -- Every `u ∈ nbr v` has `nbr u ∩ nbr v = ∅` (triangle-free) and `v ∈ nbr u`, so
      -- `nbr u ∩ S ⊆ {v} ∪ (S \ T)`, hence `(nbr u ∩ S).card ≤ 2`.
      have hsum_le : ∑ x ∈ S, (nbr x ∩ S).card ≤ 6 + 4 * (S \ T).card := by
        have hsplit : ∑ x ∈ S, (nbr x ∩ S).card =
            (nbr v ∩ S).card + (∑ u ∈ nbr v, (nbr u ∩ S).card) +
            (∑ w ∈ S \ T, (nbr w ∩ S).card) := by
          have h1 : ∑ x ∈ T ∪ (S \ T), (nbr x ∩ S).card =
              (∑ x ∈ T, (nbr x ∩ S).card) + ∑ w ∈ S \ T, (nbr w ∩ S).card :=
            Finset.sum_union Finset.disjoint_sdiff
          rw [Finset.union_sdiff_of_subset hTsub] at h1
          rw [h1, Finset.sum_insert hv_not_nbr]
        rw [hsplit]
        have hv_c : (nbr v ∩ S).card = 3 := by
          rw [Finset.inter_eq_left.mpr hsub_nbr, hdeg_nbr v]
        have hu_le : ∀ u ∈ nbr v, (nbr u ∩ S).card ≤ 1 + (S \ T).card := by
          intro u hu
          have hsub : nbr u ∩ S ⊆ insert v (S \ T) := by
            intro z hz
            have hzu := (Finset.mem_inter.mp hz).left
            have hzS := (Finset.mem_inter.mp hz).right
            by_cases hzv : z = v
            · rw [hzv]; exact Finset.mem_insert_self v _
            · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hzS, fun hzT => ?_⟩)
              rcases Finset.mem_insert.mp hzT with rfl | hznv
              · exact hzv rfl
              · exact Finset.disjoint_left.mp (hno_tri v u hu) hznv hzu
          calc
            (nbr u ∩ S).card ≤ (insert v (S \ T)).card := Finset.card_le_card hsub
            _ ≤ 1 + (S \ T).card := by have := Finset.card_insert_le v (S \ T); omega
        have hsum_u : ∑ u ∈ nbr v, (nbr u ∩ S).card ≤ 3 * (1 + (S \ T).card) := by
          calc
            ∑ u ∈ nbr v, (nbr u ∩ S).card ≤ ∑ _u ∈ nbr v, (1 + (S \ T).card) :=
              Finset.sum_le_sum hu_le
            _ = 3 * (1 + (S \ T).card) := by rw [Finset.sum_const, hdeg_nbr v, smul_eq_mul]
        have hw_le : ∀ w ∈ S \ T, (nbr w ∩ S).card ≤ 1 := by
          intro w hw
          have hwT : w ∉ T := (Finset.mem_sdiff.mp hw).right
          have hwv : w ≠ v := fun h => hwT (h ▸ Finset.mem_insert_self v _)
          have hsub : nbr w ∩ S ⊆ nbr v ∩ nbr w := by
            intro z hz
            have hzw := (Finset.mem_inter.mp hz).left
            have hzS := (Finset.mem_inter.mp hz).right
            have hzw_ne : z ≠ w := fun h => by
              rw [h] at hzw
              rcases (Finset.mem_filter.mp hzw).right with ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
                exact hloop e (h1.trans h2.symm)
            have hzv_ne : z ≠ v := fun h => by
              rw [h] at hzw
              rcases (Finset.mem_filter.mp hzw).right with ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact hwT (Finset.mem_insert_of_mem
                  (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, ⟨e, Finset.mem_univ e, Or.inr ⟨h1, h2⟩⟩⟩))
              · exact hwT (Finset.mem_insert_of_mem
                  (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, ⟨e, Finset.mem_univ e, Or.inl ⟨h1, h2⟩⟩⟩))
            have hzT : z ∈ T := by
              by_contra hznotT
              have hsub2 : ({w, z} : Finset (Fin 10)) ⊆ S \ T := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact hw
                · exact Finset.mem_sdiff.mpr ⟨hzS, hznotT⟩
              have hle2 := Finset.card_le_card hsub2
              rw [Finset.card_pair (Ne.symm hzw_ne)] at hle2
              omega
            have hznv : z ∈ nbr v := (Finset.mem_insert.mp hzT).resolve_left hzv_ne
            exact Finset.mem_inter.mpr ⟨hznv, hzw⟩
          exact le_trans (Finset.card_le_card hsub) (hcommon v w (Ne.symm hwv))
        have hsum_w : ∑ w ∈ S \ T, (nbr w ∩ S).card ≤ (S \ T).card := by
          calc
            ∑ w ∈ S \ T, (nbr w ∩ S).card ≤ ∑ _w ∈ S \ T, 1 := Finset.sum_le_sum hw_le
            _ = (S \ T).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        omega
      have hS4 : 4 ≤ S.card := by
        have := Finset.card_le_card hTsub
        omega
      have hScard_sdiff : (S \ T).card = S.card - 4 := by
        rw [Finset.card_sdiff_of_subset hTsub, hTcard]
      have hhand' : cutMultiEdgeCount petersenSnarkMulti S + 2 * ES.card = 3 * S.card := hhand
      omega
  intro S hSne hSuniv
  by_cases hle5 : S.card ≤ 5
  · exact hsmall S (Finset.card_pos.mpr hSne) hle5
  · set Sc := Finset.univ \ S
    have hSc_cut : cutMultiEdgeCount petersenSnarkMulti Sc =
        cutMultiEdgeCount petersenSnarkMulti S := by
      unfold cutMultiEdgeCount
      congr 1; ext e
      simp only [cutMultiEdgeSet, Sc, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, not_not, or_comm]
    have hSc_card : Sc.card = 10 - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hSlt10 : S.card < 10 := by
      have hle : S.card ≤ 10 := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
      refine lt_of_le_of_ne hle fun h10 => hSuniv (Finset.eq_univ_of_card S ?_)
      simpa only [Fintype.card_fin] using h10
    rw [← hSc_cut]
    exact hsmall Sc (by omega) (by omega)

private theorem petersen_spoke_ends : ∀ k : Fin 5,
    petersenSnarkMulti.tail ⟨k.val + 5, by omega⟩ = ⟨k.val, by omega⟩ ∧
    petersenSnarkMulti.head ⟨k.val + 5, by omega⟩ = ⟨k.val + 5, by omega⟩ := by decide

private theorem petersen_outer_adj_check : ∀ (a : Fin 5) (e' : Fin 15),
    e' ≠ ⟨a.val + 5, by omega⟩ →
    (petersenSnarkMulti.tail e' = ⟨a.val, by omega⟩ ∨
      petersenSnarkMulti.head e' = ⟨a.val, by omega⟩) →
    ∃ k : Fin 5, k ≠ a ∧
      ((a.val + 1) % 5 = k.val ∨ (k.val + 1) % 5 = a.val) ∧
      (petersenSnarkMulti.tail e' = ⟨k.val, by omega⟩ ∨
        petersenSnarkMulti.head e' = ⟨k.val, by omega⟩) := by decide

private theorem petersen_inner_adj_check : ∀ (a : Fin 5) (e' : Fin 15),
    e' ≠ ⟨a.val + 5, by omega⟩ →
    (petersenSnarkMulti.tail e' = ⟨a.val + 5, by omega⟩ ∨
      petersenSnarkMulti.head e' = ⟨a.val + 5, by omega⟩) →
    ∃ k : Fin 5, k ≠ a ∧
      ((a.val + 2) % 5 = k.val ∨ (k.val + 2) % 5 = a.val) ∧
      (petersenSnarkMulti.tail e' = ⟨k.val + 5, by omega⟩ ∨
        petersenSnarkMulti.head e' = ⟨k.val + 5, by omega⟩) := by decide

private theorem petersen_deg_three : ∀ v : Fin 10, multiVertDegree petersenSnarkMulti v = 3 := by
  decide

private theorem petersen_not_three_flow : ¬ HasNowhereZeroIntFlow petersenSnarkMulti 3 := by
  rintro ⟨φ, hK, hbd⟩
  let R : Finset (Fin 15) := Finset.univ.filter fun e => (φ e : ZMod 3) = 2
  let G' : FinLoopMultigraph 10 15 := flipEdgeOrient petersenSnarkMulti R
  let φ' : Fin 15 → ℤ := fun e => if e ∈ R then -φ e else φ e
  have hK' : IsKirchhoffFlow G' φ' := isKirchhoffFlow_flipEdgeOrient hK
  have hmod3 : ∀ e : Fin 15, (φ' e : ZMod 3) = 1 := by
    intro e
    have h1 := (hbd e).left
    have h2 := (hbd e).right
    have habs : |φ e| = 1 ∨ |φ e| = 2 := by omega
    have hvals : φ e = 1 ∨ φ e = 2 ∨ φ e = -1 ∨ φ e = -2 := by
      rcases habs with h | h
      · rcases abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases abs_eq (by omega : (0 : ℤ) ≤ 2) |>.mp h with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inr h'))
    dsimp only [φ']
    have hne12 : ((1 : ℤ) : ZMod 3) ≠ 2 := by decide
    have hne_m2_2 : ((-2 : ℤ) : ZMod 3) ≠ 2 := by decide
    have heq2 : ((2 : ℤ) : ZMod 3) = 2 := rfl
    have heq_m1 : ((-1 : ℤ) : ZMod 3) = 2 := by decide
    rcases hvals with h | h | h | h
    · have hn : e ∉ R := fun hr => hne12 (h ▸ (Finset.mem_filter.mp hr).right)
      simp only [hn, ↓reduceIte, h]; decide
    · have hi : e ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm ▸ heq2⟩
      simp only [hi, ↓reduceIte, h]; decide
    · have hi : e ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm ▸ heq_m1⟩
      simp only [hi, ↓reduceIte, h]; decide
    · have hn : e ∉ R := fun hr => hne_m2_2 (h ▸ (Finset.mem_filter.mp hr).right)
      simp only [hn, ↓reduceIte, h]; decide
  have hreg' : ∀ v : Fin 10, multiVertDegree G' v = 3 := by
    intro v
    have hfl := subDeg_flipEdgeOrient petersenSnarkMulti R Finset.univ v
    change multiVertDegree G' v = multiVertDegree petersenSnarkMulti v at hfl
    rw [hfl, petersen_deg_three v]
  have hsrc_or_sink : ∀ v : Fin 10,
      ((Finset.univ.filter fun e => G'.tail e = v).card = 3 ∧
        (Finset.univ.filter fun e => G'.head e = v).card = 0) ∨
      ((Finset.univ.filter fun e => G'.tail e = v).card = 0 ∧
        (Finset.univ.filter fun e => G'.head e = v).card = 3) := by
    intro v
    have hKv := congrArg (Int.castRingHom (ZMod 3)) (hK' v)
    simp only [map_sum, Int.coe_castRingHom, hmod3, Finset.sum_const, nsmul_eq_mul, mul_one] at hKv
    have hd := hreg' v
    unfold multiVertDegree at hd
    set a := (Finset.univ.filter fun e => G'.tail e = v).card
    set b := (Finset.univ.filter fun e => G'.head e = v).card
    have hEq_mod : a % 3 = b % 3 := by
      rw [← ZMod.val_natCast (n := 3) a, ← ZMod.val_natCast (n := 3) b, hKv]
    omega
  have hodd_cycle : ∀ (P : Fin 10 → Prop),
      (∀ e : Fin 15, P (petersenSnarkMulti.tail e) ↔ ¬ P (petersenSnarkMulti.head e)) →
      False := by
    intro P hP
    have h01 := hP 0
    have h12 := hP 1
    have h23 := hP 2
    have h34 := hP 3
    have h40 := hP 4
    have he0 : petersenSnarkMulti.tail 0 = 0 ∧ petersenSnarkMulti.head 0 = 1 := ⟨rfl, rfl⟩
    have he1 : petersenSnarkMulti.tail 1 = 1 ∧ petersenSnarkMulti.head 1 = 2 := ⟨rfl, rfl⟩
    have he2 : petersenSnarkMulti.tail 2 = 2 ∧ petersenSnarkMulti.head 2 = 3 := ⟨rfl, rfl⟩
    have he3 : petersenSnarkMulti.tail 3 = 3 ∧ petersenSnarkMulti.head 3 = 4 := ⟨rfl, rfl⟩
    have he4 : petersenSnarkMulti.tail 4 = 4 ∧ petersenSnarkMulti.head 4 = 0 := ⟨rfl, rfl⟩
    rw [he0.left, he0.right] at h01
    rw [he1.left, he1.right] at h12
    rw [he2.left, he2.right] at h23
    rw [he3.left, he3.right] at h34
    rw [he4.left, he4.right] at h40
    by_cases h0 : P 0
    · have h1 : ¬ P 1 := h01.mp h0
      have h2 : P 2 := by by_contra hn; exact h1 (h12.mpr hn)
      have h3 : ¬ P 3 := h23.mp h2
      have h4 : P 4 := by by_contra hn; exact h3 (h34.mpr hn)
      exact h40.mp h4 h0
    · have h1 : P 1 := by by_contra hn; exact h0 (h01.mpr hn)
      have h2 : ¬ P 2 := h12.mp h1
      have h3 : P 3 := by by_contra hn; exact h2 (h23.mpr hn)
      have h4 : ¬ P 4 := h34.mp h3
      exact h4 (h40.mpr h0)
  refine hodd_cycle (fun v => (Finset.univ.filter fun e => G'.tail e = v).card = 3) fun e => ?_
  have hflip_ends : (G'.tail e = petersenSnarkMulti.tail e ∧
        G'.head e = petersenSnarkMulti.head e) ∨
      (G'.tail e = petersenSnarkMulti.head e ∧
        G'.head e = petersenSnarkMulti.tail e) := by
    dsimp only [G', flipEdgeOrient]; split_ifs
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  have hgt : (Finset.univ.filter fun x => G'.tail x = G'.tail e).card = 3 := by
    have hpos : 0 < (Finset.univ.filter fun x => G'.tail x = G'.tail e).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rcases hsrc_or_sink (G'.tail e) with ⟨h3, _⟩ | ⟨h0, _⟩
    · exact h3
    · omega
  have hnh : (Finset.univ.filter fun x => G'.tail x = G'.head e).card ≠ 3 := by
    have hpos : 0 < (Finset.univ.filter fun x => G'.head x = G'.head e).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rcases hsrc_or_sink (G'.head e) with ⟨_, h0⟩ | ⟨h0, _⟩
    · omega
    · omega
  rcases hflip_ends with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · rw [← ht, ← hh]; exact ⟨fun _ => hnh, fun _ => hgt⟩
  · rw [← ht, ← hh]; exact ⟨fun h => absurd h hnh, fun h => absurd hgt h⟩

private theorem petersen_not_three_edge_colorable :
    ¬ IsProperMultiEdgeColorable petersenSnarkMulti 3 := by
  rintro ⟨col, hcol⟩
  have hloop : IsLooplessMulti petersenSnarkMulti := by decide
  have hreg : ∀ v : Fin 10, multiVertDegree petersenSnarkMulti v = 3 := by decide
  have hflow := colorToV4_flow_of_cubic_coloring hloop hreg hcol
  -- Sum over the outer 5-cycle cut `{0, 1, 2, 3, 4}`: all 5 spokes cross outward!
  let S : Finset (Fin 10) := {0, 1, 2, 3, 4}
  have hcut := kirchhoff_cut_sum hflow.left S
  have hL : (Finset.univ.filter fun e : Fin 15 =>
      petersenSnarkMulti.tail e ∈ S ∧ petersenSnarkMulti.head e ∉ S) = {5, 6, 7, 8, 9} := by
    decide
  have hR : (Finset.univ.filter fun e : Fin 15 =>
      petersenSnarkMulti.tail e ∉ S ∧ petersenSnarkMulti.head e ∈ S) = ∅ := by
    decide
  rw [hL, hR, Finset.sum_empty] at hcut
  -- Spoke colors `s i := col (i + 5)` satisfy `∑ i : Fin 5, colorToV4 (s i) = (0, 0)`.
  let s : Fin 5 → Fin 3 := fun i => col ⟨i.val + 5, by omega⟩
  have hsum5 : (∑ i : Fin 5, colorToV4 (s i)) = (0, 0) := by
    rw [Prod.mk_zero_zero, ← hcut]
    refine Finset.sum_bij (fun (i : Fin 5) _ => (⟨i.val + 5, by omega⟩ : Fin 15))
      (fun i _ => by fin_cases i <;> decide)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun e he => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, Finset.mem_univ _, rfl⟩
        · exact ⟨1, Finset.mem_univ _, rfl⟩
        · exact ⟨2, Finset.mem_univ _, rfl⟩
        · exact ⟨3, Finset.mem_univ _, rfl⟩
        · exact ⟨4, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  -- Count spoke occurrences of each color `0, 1, 2`
  let cnt (c : Fin 3) : ℕ := (Finset.univ.filter fun k : Fin 5 => s k = c).card
  have hcnt_sum : cnt 0 + cnt 1 + cnt 2 = 5 := by
    have hdisj01 : Disjoint (Finset.univ.filter fun k : Fin 5 => s k = 0)
        (Finset.univ.filter fun k : Fin 5 => s k = 1) :=
      Finset.disjoint_left.mpr fun k h1 h2 =>
        absurd ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right)
          (by decide)
    have hdisj012 : Disjoint ((Finset.univ.filter fun k : Fin 5 => s k = 0) ∪
        (Finset.univ.filter fun k : Fin 5 => s k = 1))
        (Finset.univ.filter fun k : Fin 5 => s k = 2) :=
      Finset.disjoint_left.mpr fun k h1 h2 => by
        rcases Finset.mem_union.mp h1 with h | h <;>
          exact absurd ((Finset.mem_filter.mp h).right.symm.trans (Finset.mem_filter.mp h2).right)
            (by decide)
    have hunion : ((Finset.univ.filter fun k : Fin 5 => s k = 0) ∪
        (Finset.univ.filter fun k : Fin 5 => s k = 1)) ∪
        (Finset.univ.filter fun k : Fin 5 => s k = 2) = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      generalize hsk : s k = z
      fin_cases z
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
      Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hfst0 : ((cnt 0 + cnt 2 : ℕ) : ZMod 2) = 0 := by
    have hf1 := congrArg Prod.fst hsum5
    have hms := map_sum (AddMonoidHom.fst (ZMod 2) (ZMod 2)) (fun i => colorToV4 (s i)) Finset.univ
    have h0 : (∑ i : Fin 5, (colorToV4 (s i)).fst) = 0 := hms.symm.trans hf1
    have hterm : ∀ i : Fin 5, (colorToV4 (s i)).fst =
        (if s i = 0 then (1 : ZMod 2) else 0) + (if s i = 2 then 1 else 0) := by
      intro i
      generalize hsk : s i = z
      fin_cases z <;> decide
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one,
      ← Nat.cast_add] at h0
    exact h0
  have hsnd0 : ((cnt 1 + cnt 2 : ℕ) : ZMod 2) = 0 := by
    have hs1 := congrArg Prod.snd hsum5
    have hms := map_sum (AddMonoidHom.snd (ZMod 2) (ZMod 2)) (fun i => colorToV4 (s i)) Finset.univ
    have h0 : (∑ i : Fin 5, (colorToV4 (s i)).snd) = 0 := hms.symm.trans hs1
    have hterm : ∀ i : Fin 5, (colorToV4 (s i)).snd =
        (if s i = 1 then (1 : ZMod 2) else 0) + (if s i = 2 then 1 else 0) := by
      intro i
      generalize hsk : s i = z
      fin_cases z <;> decide
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one,
      ← Nat.cast_add] at h0
    exact h0
  have hev02 : 2 ∣ cnt 0 + cnt 2 := (ZMod.natCast_eq_zero_iff (cnt 0 + cnt 2) 2).mp hfst0
  have hev12 : 2 ∣ cnt 1 + cnt 2 := (ZMod.natCast_eq_zero_iff (cnt 1 + cnt 2) 2).mp hsnd0
  have hex3 : ∃ c : Fin 3, cnt c = 3 := by
    rcases hev02 with ⟨a, ha⟩
    rcases hev12 with ⟨b, hb⟩
    by_cases h0 : cnt 0 = 3
    · exact ⟨0, h0⟩
    · by_cases h1 : cnt 1 = 3
      · exact ⟨1, h1⟩
      · exact ⟨2, by omega⟩
  rcases hex3 with ⟨c, hcnt_c⟩
  have hrem_card : (Finset.univ.filter fun k : Fin 5 => s k ≠ c).card = 2 := by
    have hdisj : Disjoint (Finset.univ.filter fun k : Fin 5 => s k = c)
        (Finset.univ.filter fun k : Fin 5 => s k ≠ c) :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_filter.mp h2).right (Finset.mem_filter.mp h1).right
    have hunion : (Finset.univ.filter fun k : Fin 5 => s k = c) ∪
        (Finset.univ.filter fun k : Fin 5 => s k ≠ c) = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (s k = c)
    have hadd := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hadd
    change cnt c + (Finset.univ.filter fun k : Fin 5 => s k ≠ c).card = 5 at hadd
    omega
  rcases Finset.card_eq_two.mp hrem_card with ⟨i, j, hij, hrem_eq⟩
  have hspoke_iff : ∀ k : Fin 5, s k ≠ c ↔ k = i ∨ k = j := by
    intro k
    have hmem : k ∈ (Finset.univ.filter fun k : Fin 5 => s k ≠ c) ↔ k ∈ ({i, j} : Finset (Fin 5)) :=
      by rw [hrem_eq]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using hmem
  -- At any vertex `v`, the 3 incident edges use all 3 colors, so some incident edge has color `c`.
  have hex_color : ∀ v : Fin 10, ∃ e : Fin 15,
      (petersenSnarkMulti.tail e = v ∨ petersenSnarkMulti.head e = v) ∧ col e = c := by
    intro v
    let inc := Finset.univ.filter fun e : Fin 15 =>
      petersenSnarkMulti.tail e = v ∨ petersenSnarkMulti.head e = v
    have hcard : inc.card = 3 := by
      have hdisj : Disjoint (Finset.univ.filter fun e => petersenSnarkMulti.tail e = v)
          (Finset.univ.filter fun e => petersenSnarkMulti.head e = v) :=
        Finset.disjoint_left.mpr fun e h1 h2 =>
          hloop e ((Finset.mem_filter.mp h1).right.trans (Finset.mem_filter.mp h2).right.symm)
      have hunion : inc = (Finset.univ.filter fun e => petersenSnarkMulti.tail e = v) ∪
          (Finset.univ.filter fun e => petersenSnarkMulti.head e = v) := by
        ext e; simp only [inc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      exact hreg v
    have hinj : Set.InjOn col (inc : Set (Fin 15)) := by
      intro e₁ h1 e₂ h2 hEq
      by_contra hne
      have he1 := (Finset.mem_filter.mp h1).right
      have he2 := (Finset.mem_filter.mp h2).right
      exact hcol e₁ e₂ hne (multiEdge_share_vertex he1 he2) hEq
    have himg : inc.image col = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin])
    have hc_mem : c ∈ inc.image col := himg.symm ▸ Finset.mem_univ c
    rcases Finset.mem_image.mp hc_mem with ⟨e, he, hce⟩
    exact ⟨e, (Finset.mem_filter.mp he).right, hce⟩
  have hring_adj : ∀ (vert : Fin 5 → Fin 10) (step : ℕ),
      (∀ k : Fin 5, petersenSnarkMulti.tail ⟨k.val + 5, by omega⟩ = vert k ∨
        petersenSnarkMulti.head ⟨k.val + 5, by omega⟩ = vert k) →
      (∀ k : Fin 5, ∀ a : Fin 5,
        (petersenSnarkMulti.tail ⟨k.val + 5, by omega⟩ = vert a ∨
          petersenSnarkMulti.head ⟨k.val + 5, by omega⟩ = vert a) → k = a) →
      (∀ (a : Fin 5) (e' : Fin 15), e' ≠ ⟨a.val + 5, by omega⟩ →
        (petersenSnarkMulti.tail e' = vert a ∨ petersenSnarkMulti.head e' = vert a) →
        ∃ k : Fin 5, k ≠ a ∧
          ((a.val + step) % 5 = k.val ∨ (k.val + step) % 5 = a.val) ∧
          (petersenSnarkMulti.tail e' = vert k ∨ petersenSnarkMulti.head e' = vert k)) →
      (i.val + step) % 5 = j.val ∨ (j.val + step) % 5 = i.val := by
    intro vert step hsp_inc hsp_uniq hchk
    rcases hex_color (vert i) with ⟨e, he_inc, he_col⟩
    have he_ne_spoke : e ≠ ⟨i.val + 5, by omega⟩ := by
      intro h
      apply (hspoke_iff i).mpr (Or.inl rfl)
      dsimp only [s]; rw [← h]; exact he_col
    rcases hchk i e he_ne_spoke he_inc with ⟨k, hki, hadj, hk_inc⟩
    have hsk_ne : s k ≠ c := by
      intro hsk
      have hne_ek : e ≠ ⟨k.val + 5, by omega⟩ := fun h => hki (hsp_uniq k i (h ▸ he_inc))
      exact hcol e ⟨k.val + 5, by omega⟩ hne_ek
        (multiEdge_share_vertex hk_inc (hsp_inc k)) (he_col.trans hsk.symm)
    have hkj : k = j := ((hspoke_iff k).mp hsk_ne).resolve_left hki
    rwa [← hkj]
  have houter_adj : (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val :=
    hring_adj (fun k => ⟨k.val, by omega⟩) 1
      (fun k => Or.inl (petersen_spoke_ends k).left)
      (fun k a h => by
        rw [(petersen_spoke_ends k).left, (petersen_spoke_ends k).right] at h
        rcases h with h1 | h2
        · exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; exact this)
        · have := congrArg Fin.val h2; dsimp only at this; omega)
      petersen_outer_adj_check
  have hinner_adj : (i.val + 2) % 5 = j.val ∨ (j.val + 2) % 5 = i.val :=
    hring_adj (fun k => ⟨k.val + 5, by omega⟩) 2
      (fun k => Or.inr (petersen_spoke_ends k).right)
      (fun k a h => by
        rw [(petersen_spoke_ends k).left, (petersen_spoke_ends k).right] at h
        rcases h with h1 | h2
        · have := congrArg Fin.val h1; dsimp only at this; omega
        · exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega))
      petersen_inner_adj_check
  fin_cases i <;> fin_cases j <;> omega

/-- J. Petersen's snark (1898): loopless, cubic, `3`-edge-connected, bridgeless, admits no
nowhere-zero `2`-, `3`-, or `4`-flow (and no `3`-edge-coloring), and admits an explicit `5`-flow. -/
theorem petersenSnarkMulti_flow_sharpness :
    IsLooplessMulti petersenSnarkMulti ∧
      (∀ v : Fin 10, multiVertDegree petersenSnarkMulti v = 3) ∧
      IsMultiKEdgeConn petersenSnarkMulti 3 ∧
      IsBridgelessMulti petersenSnarkMulti ∧
      ¬ HasNowhereZeroIntFlow petersenSnarkMulti 2 ∧
      ¬ HasNowhereZeroIntFlow petersenSnarkMulti 3 ∧
      ¬ HasNowhereZeroIntFlow petersenSnarkMulti 4 ∧
      ¬ IsProperMultiEdgeColorable petersenSnarkMulti 3 ∧
      IsNowhereZeroIntFlow petersenSnarkMulti 5 petersenFiveFlow := by
  have hloop : IsLooplessMulti petersenSnarkMulti := by decide
  have hreg : ∀ v : Fin 10, multiVertDegree petersenSnarkMulti v = 3 := by decide
  have h3conn : IsMultiKEdgeConn petersenSnarkMulti 3 := petersen_isMultiKEdgeConn_three
  have hbr : IsBridgelessMulti petersenSnarkMulti := by
    rw [isBridgelessMulti_iff_cut_ne_one]
    intro S h1
    by_cases hSe : S = ∅
    · subst hSe
      have h0 : cutMultiEdgeCount petersenSnarkMulti ∅ = 0 := by decide
      omega
    · by_cases hSu : S = Finset.univ
      · subst hSu
        have h0 : cutMultiEdgeCount petersenSnarkMulti Finset.univ = 0 := by decide
        omega
      · have hge := h3conn S (Finset.ne_empty_iff_nonempty.mp hSe) hSu
        omega
  have hno2 : ¬ HasNowhereZeroIntFlow petersenSnarkMulti 2 := by
    intro h2
    have heven := (veblen_two_flow_iff_even_degree petersenSnarkMulti).left.mp h2 0
    rw [hreg 0] at heven
    rcases heven with ⟨d, hd⟩
    omega
  have hno3 : ¬ HasNowhereZeroIntFlow petersenSnarkMulti 3 := petersen_not_three_flow
  have hno3col : ¬ IsProperMultiEdgeColorable petersenSnarkMulti 3 :=
    petersen_not_three_edge_colorable
  have hno4 : ¬ HasNowhereZeroIntFlow petersenSnarkMulti 4 := fun h4 =>
    hno3col ((tait_cubic_four_flow_iff_three_edge_colorable petersenSnarkMulti hloop hreg).mp h4)
  have h5 : IsNowhereZeroIntFlow petersenSnarkMulti 5 petersenFiveFlow := by
    refine ⟨fun v => ?_, fun e => ?_⟩
    · fin_cases v <;> decide
    · fin_cases e <;> decide
  exact ⟨hloop, hreg, h3conn, hbr, hno2, hno3, hno4, hno3col, h5⟩

/-- Spanning `r`-regular edge subset (`r`-factor) of a multigraph. -/
@[expose] def IsMultiKFactor {n m : ℕ} (G : FinLoopMultigraph n m) (r : ℕ)
    (F : Finset (Fin m)) : Prop :=
  ∀ v : Fin n,
    (F.filter fun e => G.tail e = v).card + (F.filter fun e => G.head e = v).card = r

instance instDecidableIsMultiKFactor {n m : ℕ} (G : FinLoopMultigraph n m) (r : ℕ)
    (F : Finset (Fin m)) : Decidable (IsMultiKFactor G r F) :=
  inferInstanceAs (Decidable (∀ v : Fin n,
    (F.filter fun e => G.tail e = v).card + (F.filter fun e => G.head e = v).card = r))

private theorem balanced_two_factor_peel {n m : ℕ} (G : FinLoopMultigraph n m) :
    ∀ (r : ℕ) (E : Finset (Fin m)),
      (∀ v : Fin n, (E.filter fun e => G.tail e = v).card = r ∧
        (E.filter fun e => G.head e = v).card = r) →
      ∃ F : Fin r → Finset (Fin m),
        (∀ i : Fin r, IsMultiKFactor G 2 (F i)) ∧
        (∀ i j : Fin r, i ≠ j → Disjoint (F i) (F j)) ∧
        Finset.univ.biUnion F = E
  | 0, E, hbal => by
    have hE : E = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he => ?_
      have h0 := (hbal (G.tail e)).left
      have hpos : 0 < (E.filter fun x => G.tail x = G.tail e).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
      omega
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    rw [hE, Finset.univ_eq_empty, Finset.biUnion_empty]
  | r + 1, E, hbal => by
    rcases hall_peel_matching G E Finset.univ Finset.univ (r + 1) (Nat.succ_pos r)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun v _ => (hbal v).left) (fun v _ => (hbal v).right) with ⟨M, hMsub, hMout, hMin⟩
    have hbal' : ∀ v : Fin n, ((E \ M).filter fun e => G.tail e = v).card = r ∧
        ((E \ M).filter fun e => G.head e = v).card = r := by
      intro v
      have ht := card_filter_add_card_filter_sdiff hMsub (fun e => G.tail e = v)
      have hh := card_filter_add_card_filter_sdiff hMsub (fun e => G.head e = v)
      have h1 := hMout v (Finset.mem_univ v)
      have h2 := hMin v (Finset.mem_univ v)
      have hb := hbal v
      exact ⟨by omega, by omega⟩
    rcases balanced_two_factor_peel G r (E \ M) hbal' with ⟨F', hF'k, hF'disj, hF'union⟩
    refine ⟨Fin.cons M F', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro v
        have h1 := hMout v (Finset.mem_univ v)
        have h2 := hMin v (Finset.mem_univ v)
        simp only [Fin.cons_zero]
        omega
      · intro j
        simp only [Fin.cons_succ]
        exact hF'k j
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
      · exact absurd rfl hij
      · simp only [Fin.cons_zero, Fin.cons_succ]
        refine Finset.disjoint_left.mpr fun e heM heFj => ?_
        have heEM : e ∈ E \ M :=
          hF'union ▸ Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', heFj⟩
        exact (Finset.mem_sdiff.mp heEM).right heM
      · simp only [Fin.cons_zero, Fin.cons_succ]
        refine Finset.disjoint_left.mpr fun e heFi heM => ?_
        have heEM : e ∈ E \ M :=
          hF'union ▸ Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ i', heFi⟩
        exact (Finset.mem_sdiff.mp heEM).right heM
      · simp only [Fin.cons_succ]
        exact hF'disj i' j' (fun h => hij (congrArg Fin.succ h))
    · ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.cases (fun hM => hMsub hM) (fun j hj => ?_) i hi
        have heEM : e ∈ E \ M := hF'union ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
        exact (Finset.mem_sdiff.mp heEM).left
      · intro heE
        by_cases heM : e ∈ M
        · exact ⟨0, by simpa only [Fin.cons_zero] using heM⟩
        · have heEM : e ∈ E \ M := Finset.mem_sdiff.mpr ⟨heE, heM⟩
          rw [← hF'union] at heEM
          rcases Finset.mem_biUnion.mp heEM with ⟨j, _, hj⟩
          exact ⟨j.succ, by simpa only [Fin.cons_succ] using hj⟩

/-- J. Petersen's `2`-factorization theorem (1891): every finite `2 r`-regular multigraph
decomposes into `r` pairwise edge-disjoint spanning `2`-factors. -/
theorem petersen_even_regular_two_factorization {n m : ℕ} (G : FinLoopMultigraph n m)
    (r : ℕ) (hreg : ∀ v : Fin n, multiVertDegree G v = 2 * r) :
    ∃ F : Fin r → Finset (Fin m),
      (∀ i : Fin r, IsMultiKFactor G 2 (F i)) ∧
        (∀ i j : Fin r, i ≠ j → Disjoint (F i) (F j)) ∧
        Finset.univ.biUnion F = Finset.univ := by
  have heven : ∀ v : Fin n, Even (subDeg G Finset.univ v) := fun v =>
    ⟨r, by change multiVertDegree G v = r + r; rw [hreg v]; omega⟩
  rcases exists_balanced_orient_of_even_degree G m Finset.univ
      (by rw [Finset.card_univ, Fintype.card_fin]) heven with ⟨φ, hK, _, hpm⟩
  let R : Finset (Fin m) := Finset.univ.filter fun e => φ e = -1
  let G' : FinLoopMultigraph n m := flipEdgeOrient G R
  let φ' : Fin m → ℤ := fun e => if e ∈ R then -φ e else φ e
  have hK' : IsKirchhoffFlow G' φ' := isKirchhoffFlow_flipEdgeOrient hK
  have hφ'1 : ∀ e : Fin m, φ' e = 1 := by
    intro e
    dsimp only [φ']
    rcases hpm e (Finset.mem_univ e) with h1 | hm1
    · have hn : e ∉ R := fun hr => by
        have := (Finset.mem_filter.mp hr).right; omega
      simp only [hn, ↓reduceIte, h1]
    · have hi : e ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩
      simp only [hi, ↓reduceIte, hm1]; decide
  have hbal : ∀ v : Fin n,
      (Finset.univ.filter fun e => G'.tail e = v).card = r ∧
      (Finset.univ.filter fun e => G'.head e = v).card = r := by
    intro v
    have hKv := hK' v
    simp only [hφ'1, Finset.sum_const, nsmul_eq_mul, mul_one] at hKv
    have hEq : (Finset.univ.filter fun e => G'.tail e = v).card =
        (Finset.univ.filter fun e => G'.head e = v).card := Int.ofNat.inj hKv
    have hdeg : (Finset.univ.filter fun e => G'.tail e = v).card +
        (Finset.univ.filter fun e => G'.head e = v).card = 2 * r := by
      have hfl := subDeg_flipEdgeOrient G R Finset.univ v
      unfold subDeg at hfl
      rw [hfl]
      exact hreg v
    exact ⟨by omega, by omega⟩
  rcases balanced_two_factor_peel G' r Finset.univ hbal with ⟨F, hFk, hFdisj, hFunion⟩
  refine ⟨F, fun i v => ?_, hFdisj, hFunion⟩
  have h := hFk i v
  have hfl := subDeg_flipEdgeOrient G R (F i) v
  unfold subDeg at hfl
  rw [← hfl]
  exact h

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors
