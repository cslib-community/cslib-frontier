/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Infinitary
public import CslibFrontier.Logics.FirstOrder.Ordered.Problems.Reachability
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder
import CslibFrontier.Computability.Complexity.Classes.P.Closure
import CslibFrontier.Computability.Complexity.Problems.XORSAT
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CFI.AdjMatrix
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.Separator
import CslibFrontier.Logics.SecondOrder.Coloring
import CslibFrontier.Tactic.PolyTime

/-!
# A polynomial-time query that infinitary counting logic does not define

For a finite simple graph `G` with adjacency matrix `A` over `𝔽₂ = ZMod 2`, ask whether the system
`A x = 1`, with every right-hand side equal to one, has a solution. In terms of the set `S` of
vertices where `x` is one, every vertex must have an odd number of neighbors in `S`. Such a set is
called an *odd total dominating set* [Belmonte and Sau, Appendix A][BelmonteSau2020].

Gaussian elimination decides this query in polynomial time. For no `k` does a sentence of the
infinitary counting logic `C^k_{∞ω}` define it, even on simple graphs alone. So some polynomial-time
query is not definable in `C^ω_{∞ω}`, the union of all `C^k_{∞ω}`.

* **Undefinability.** Over the complete bipartite graph `K_{n,n}` the Cai–Fürer–Immerman graph with
  twist `0`, in the variant `SimpleGraph.cfiGraphOn` with a triangle for each base edge, has a
  solution, and the graph with a twist of sum one has none
  (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.CFI.AdjMatrix`). The haven of order `n` on
  `K_{n,n}` gives Duplicator the bijective `k`-pebble game on this pair for `n = 2 * k + 1`.
* **Membership in `P`.** Simple graphs are first-order definable, and the system of an encoded
  graph is an instance of `Cslib.Complexity.XORSAT` with one equation for each vertex.

The existence of a polynomial-time query outside counting logic is due to Cai, Fürer and Immerman
[CaiFurerImmerman1992]: Corollary 7.1 excludes every sequence of counting sentences with `o(n)`
variables, and Remark 7.2 draws the conclusion for inductive logic with counting. Atserias, Bulatov
and Dawar [AtseriasBulatovDawar2007], Theorem 4, show that the solvability of linear systems over a
non-trivial finite Abelian group is not definable in `C^ω_{∞ω}`. The query here is in neither
source. It is the special case of linear systems over `𝔽₂` whose matrix is the adjacency matrix of a
graph and whose right-hand sides are all one.

## Conventions

A formula of `C^k_{∞ω}` has `k` variables in total and disjunctions over an arbitrary index type. A
sentence is a formula without free variables, evaluated at an assignment `Fin k → V`. So for
`1 ≤ k` the empty graph puts no condition on a sentence. The empty graph belongs to the query, and
the graph with one vertex does not.

Two nearby choices fail. With closed neighborhoods the system is `(A + 1) x = 1`, which has a
solution for every graph, by a theorem of Sutner. Over a complete base graph on at least three
vertices, as in `SimpleGraph.cfiEven` and `SimpleGraph.cfiOdd`, the system `A x = 1` has no solution
for any twist.

## Main definitions

* `Cslib.Logic.FO.AdjMatrixSolvableGraphs`: the finite simple graphs for which `A x = 1` has a
  solution over `𝔽₂`, as `Language.graph`-structures.

## Main results

* `Cslib.Logic.FO.adjMatrixSolvableGraphs_mem_P_not_infinitaryCountingDefinable`: this class is
  closed under isomorphism, its query language is in `P`, and no sentence of `C^k_{∞ω}` defines it
  on simple graphs, for any `k`.

## References

* [A. Atserias, A. Bulatov, A. Dawar, *Affine systems of equations and counting infinitary
  logic*][AtseriasBulatovDawar2007], Theorem 4.
* [R. Belmonte, I. Sau, *On the complexity of finding large odd induced subgraphs and odd
  colorings*][BelmonteSau2020], Appendix A.
* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Corollary 7.1 and Remark 7.2.
-/

public section

open FirstOrder Language Structure CategoryTheory SimpleGraph Matrix
open Cslib.ForMathlib.SimpleGraph Cslib.Logic.FO.Ordered Cslib.Complexity Turing.MultiTapeTM

universe w

namespace Cslib.Logic.FO

/-- The finite simple graphs `G` for which the system `A x = 1` has a solution over `𝔽₂`, where `A`
is the adjacency matrix of `G` and every right-hand side is one. Equivalently, some set of vertices
contains an odd number of neighbors of every vertex. -/
@[expose] def AdjMatrixSolvableGraphs : Set (Bundled.{0} Language.graph.Structure) :=
  {M | ∃ (_ : Fintype M) (G : SimpleGraph M) (_ : DecidableRel G.Adj),
    M.str = G.structure ∧ ∃ x : M → ZMod 2, G.adjMatrix (ZMod 2) *ᵥ x = 1}

private theorem mem_adjMatrixSolvableGraphs_iff {V : Type} [Fintype V]
    {S : Language.graph.Structure V} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hS : S = G.structure) :
    (⟨V, S⟩ : Bundled.{0} Language.graph.Structure) ∈ AdjMatrixSolvableGraphs ↔
      ∃ x : V → ZMod 2, G.adjMatrix (ZMod 2) *ᵥ x = 1 := by
  refine ⟨?_, fun h => ⟨_, G, _, hS, h⟩⟩
  rintro ⟨_, G', _, hG', h⟩
  obtain rfl : G = G' := by
    ext u v
    exact iff_of_eq (congrArg (fun S : Language.graph.Structure V => S.RelMap adj ![u, v])
      (hS.symm.trans hG'))
  convert h

/-- The empty graph belongs to the class. -/
private example : (⟨Fin 0, (⊥ : SimpleGraph (Fin 0)).structure⟩ :
    Bundled.{0} Language.graph.Structure) ∈ AdjMatrixSolvableGraphs :=
  (mem_adjMatrixSolvableGraphs_iff rfl).2 ⟨0, Subsingleton.elim _ _⟩

/-- The graph with one vertex does not belong to the class. -/
private example : (⟨Fin 1, (⊥ : SimpleGraph (Fin 1)).structure⟩ :
    Bundled.{0} Language.graph.Structure) ∉ AdjMatrixSolvableGraphs := by
  rw [mem_adjMatrixSolvableGraphs_iff rfl]
  rintro ⟨x, hx⟩
  simpa using congrFun hx 0

/-! ### Undefinability -/

private theorem not_infinitaryCountingDefinable (k : ℕ) :
    ¬ ∃ φ : FiniteVariable.InfinitaryCountingFormula.{w, 0, 0} Language.graph k,
      φ.freeVars = ∅ ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V) (a : Fin k → V),
        (letI := G.structure; φ.Realize a) ↔
          (⟨V, G.structure⟩ : Bundled.{0} Language.graph.Structure) ∈ AdjMatrixSolvableGraphs := by
  classical
  rintro ⟨φ, hφ, h⟩
  let B (n : ℕ) := completeBipartiteGraph (Fin n) (Fin n)
  suffices hwin : ∃ (n : ℕ) (u : Fin n ⊕ Fin n) (a : Fin k → CFIVertexOn (B n) 0)
      (b : Fin k → CFIVertexOn (B n) (Pi.single u 1)),
      (letI := (cfiGraphOn (B n) 0).structure
       letI := (cfiGraphOn (B n) (Pi.single u 1)).structure
       BijPebbleWinsForever Language.graph ∅ a b) by
    obtain ⟨n, u, a, b, hwin⟩ := hwin
    let := (cfiGraphOn (B n) 0).structure
    let := (cfiGraphOn (B n) (Pi.single u 1)).structure
    -- the sides color `K_{n,n}`, and the edges `{i, i}` between them form a perfect matching
    have heven := (mem_adjMatrixSolvableGraphs_iff rfl).2 <|
      exists_adjMatrix_cfiGraphOn_zero_mulVec_eq_one (B := B n)
        (Coloring.mk (Sum.elim (fun _ => 1) fun _ => 0) <| by
          rintro (u | u) (w | w) h <;> simp [B] at h ⊢)
        (y := fun e => if ∃ i, e = s(Sum.inl i, Sum.inr i) then 1 else 0) <| by
          rintro (i | i) <;> simp [B]
    obtain ⟨x, hx⟩ := (mem_adjMatrixSolvableGraphs_iff rfl).1 <| (h _ _ b).1 <|
      (hwin.realize_infinitaryGenFormula_iff hφ.subset).1 <| (h _ _ a).2 heven
    have hsum := sum_eq_card_of_adjMatrix_cfiGraphOn_mulVec_eq_one hx
    rw [Fintype.sum_pi_single', Fintype.card_sum, Nat.cast_add, CharTwo.add_self_eq_zero] at hsum
    exact one_ne_zero hsum
  rcases k with _ | d
  · refine ⟨1, .inl 0, Fin.elim0, Fin.elim0, ?_⟩
    let := (cfiGraphOn (B 1) 0).structure
    let := (cfiGraphOn (B 1) (Pi.single (.inl 0) 1)).structure
    exact IsGenPebbleBackAndForth.genPebbleWinsForever (I := fun _ _ _ => True)
      ⟨fun {S a b} _ => by rw [Set.eq_empty_of_isEmpty S]; exact partialIsoOn_empty a b,
        fun _ i => i.elim0⟩ trivial
  · have he : s(.inl 0, .inr 0) ∈ (B (2 * d + 3)).edgeSet := by simp [B]
    exact ⟨2 * d + 3, .inl 0, fun _ => .apex _ he, fun _ => .apex _ he,
      bijPebbleWinsForever_cfiGraphOn_zero_single
        (Haven.completeBipartite (2 * d + 3) (by simp) (by simp)) le_rfl
        ((Haven.mem_completeBipartite_β ..).2 (by simp)) _ _⟩

/-! ### Membership in `P` -/

/-- The vertices with an edge into `v`, read from the truth table of an input. -/
private def inNeighbors (a : EncodedStructure) (v : ℕ) : List ℕ :=
  (List.range a.card).filter fun u => (a.tables.headD []).getD (v * a.card + u) false

/-- The parity system of an input: for each vertex, the sum over its in-neighbors is one. -/
private def toSystem (a : EncodedStructure) : XORSAT.System :=
  (List.range a.card).map fun v => ⟨inNeighbors a v, true⟩

private theorem computableInPolyTime_toSystem :
    ComputableInPolyTime toSystem encStructure XORSAT.encoding := by
  have hunary : ComputableInPolyTime (fun x : EncodedStructure × ℕ => inNeighbors x.1 x.2)
      (encProd encStructure encUnary) (encList encUnary) := by
    polytime [inNeighbors]
  have hbinary : ComputableInPolyTime (fun x : EncodedStructure × ℕ => inNeighbors x.1 x.2)
      (encProd encStructure encUnary) (encList encNat) := by
    simpa [Function.comp_def] using (ComputableInPolyTime.map .unary_to_binary).comp hunary
  polytime [toSystem, XORSAT.encoding]

private theorem toSystem_mem_XORSAT_iff {a : EncodedStructure} {G : SimpleGraph (Fin a.card)}
    [DecidableRel G.Adj] (hG : graphVocabulary.decode a = G.structure) :
    toSystem a ∈ XORSAT ↔ ∃ x : Fin a.card → ZMod 2, G.adjMatrix (ZMod 2) *ᵥ x = 1 := by
  have hadj (u v : Fin a.card) :
      (a.tables.headD []).getD (v * a.card + u) false = true ↔ G.Adj v u := by
    rw [← relMap_decode_graphVocabulary, hG, G.adj_comm]
    rfl
  have hrow (b : ℕ → Bool) (v : Fin a.card) : ((inNeighbors a v).map b).sum = true ↔
      (G.adjMatrix (ZMod 2) *ᵥ fun u => BitString.bitEquiv.symm (b u)) v = 1 := by
    have hsum : ((inNeighbors a v).map b).sum = ∑ u ∈ G.neighborFinset v, b u := by
      change ∑ u ∈ (Finset.range a.card).filter fun u : ℕ =>
        (a.tables.headD []).getD (v * a.card + u) false = true, b u = _
      rw [Finset.sum_filter, Finset.sum_range, neighborFinset_eq_filter, Finset.sum_filter]
      exact Fintype.sum_congr _ _ fun u => if_congr (hadj u v) rfl rfl
    rw [hsum, adjMatrix_mulVec_apply, ← map_sum, ← map_one BitString.bitEquiv.symm,
      EmbeddingLike.apply_eq_iff_eq]
    rfl
  have hsat (b : ℕ → Bool) : (toSystem a).Holds b ↔
      G.adjMatrix (ZMod 2) *ᵥ (fun u => BitString.bitEquiv.symm (b u)) = 1 := by
    refine ⟨fun h => funext fun v => (hrow b v).1 <| h _ <| List.mem_map_of_mem <|
      List.mem_range.2 v.isLt, fun h e he => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
    exact (hrow b ⟨v, List.mem_range.1 hv⟩).2 (congrFun h _)
  refine ⟨fun ⟨b, hb⟩ => ⟨_, (hsat b).1 hb⟩, fun ⟨x, hx⟩ =>
    ⟨fun u => if hu : u < a.card then BitString.bitEquiv (x ⟨u, hu⟩) else false, (hsat _).2 ?_⟩⟩
  simpa using hx

private theorem queryLanguage_mem_P :
    graphVocabulary.queryLanguage AdjMatrixSolvableGraphs ∈ P encStructure := by
  classical
  have hred : PolyTimeReducible encStructure XORSAT.encoding {a | toSystem a ∈ XORSAT} XORSAT :=
    ⟨toSystem, computableInPolyTime_toSystem, fun _ => Iff.rfl⟩
  convert inter_mem_P (L_subset_P (FO.Definable.simpleGraph.queryLanguage_mem_L graphVocabulary))
    (hred.mem_P XORSAT.mem_P) using 1
  ext a
  rw [Vocabulary.mem_queryLanguage, Set.mem_inter_iff, Vocabulary.mem_queryLanguage, and_assoc]
  refine and_congr_right fun _ => ⟨fun ha => ?_, fun ⟨hs, h⟩ => ?_⟩
  · obtain ⟨_, G, _, (hG : graphVocabulary.decode a = G.structure), -⟩ := id ha
    refine ⟨?_, (toSystem_mem_XORSAT_iff hG).2 ((mem_adjMatrixSolvableGraphs_iff hG).1 ha)⟩
    change @Theory.Model Language.graph (Fin a.card) (graphVocabulary.decode a) Theory.simpleGraph
    rw [hG]
    exact simpleGraph_model G
  · let := graphVocabulary.decode a
    have : Fin a.card ⊨ Theory.simpleGraph := hs
    have hG : graphVocabulary.decode a = (simpleGraphOfStructure (Fin a.card)).structure :=
      structure_simpleGraphOfStructure.symm
    exact (mem_adjMatrixSolvableGraphs_iff hG).2 ((toSystem_mem_XORSAT_iff hG).1 h)

private theorem isoClosed_adjMatrixSolvableGraphs : IsoClosed AdjMatrixSolvableGraphs := by
  classical
  refine IsoClosed.of_forall_imp ?_
  rintro ⟨V, S⟩ ⟨W, T⟩ _ e hV
  obtain ⟨(_ : Fintype V), (G : SimpleGraph V), _, (hG : S = G.structure), -⟩ := id hV
  obtain ⟨x, hx⟩ := (mem_adjMatrixSolvableGraphs_iff hG).1 hV
  subst hG
  let := G.structure
  have : W ⊨ Theory.simpleGraph := StrongHomClass.theory_model (M := V) e
  obtain ⟨H, rfl⟩ : ∃ H : SimpleGraph W, H.structure = T :=
    ⟨simpleGraphOfStructure W, structure_simpleGraphOfStructure⟩
  let f : G ≃g H := Iso.ofLanguageEquiv e
  let := Fintype.ofEquiv V f.toEquiv
  refine (mem_adjMatrixSolvableGraphs_iff rfl).2 ⟨x ∘ f.symm, funext fun w => ?_⟩
  have h : (H.adjMatrix (ZMod 2) *ᵥ (x ∘ f.symm)) ∘ f = 1 := by
    rw [← hx, ← f.toEmbedding.submatrix_adjMatrix (ZMod 2)]
    exact (submatrix_mulVec_equiv _ x f f.toEquiv).symm
  simpa using congrFun h (f.symm w)

/-- **Infinitary counting logic does not define every polynomial-time query.** The class of finite
simple graphs for which `A x = 1` has a solution over `𝔽₂`, with `A` the adjacency matrix, is closed
under isomorphism, and its query language is in `P`. For no `k` is there a sentence of `C^k_{∞ω}`,
with disjunctions over any index universe, that holds in exactly those finite simple graphs.

The existence of such a class is due to Cai, Fürer and Immerman [CaiFurerImmerman1992], Corollary
7.1 and Remark 7.2. Atserias, Bulatov and Dawar [AtseriasBulatovDawar2007], Theorem 4, show that the
solvability of linear systems over a non-trivial finite Abelian group is not definable in
`C^ω_{∞ω}`. The class here is a special case of linear systems over `𝔽₂`, and neither source states
the result for it. -/
theorem adjMatrixSolvableGraphs_mem_P_not_infinitaryCountingDefinable :
    IsoClosed AdjMatrixSolvableGraphs ∧
      graphVocabulary.queryLanguage AdjMatrixSolvableGraphs ∈ P encStructure ∧
      ∀ k, ¬ ∃ φ : FiniteVariable.InfinitaryCountingFormula.{w, 0, 0} Language.graph k,
        φ.freeVars = ∅ ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V) (a : Fin k → V),
          (letI := G.structure; φ.Realize a) ↔
            (⟨V, G.structure⟩ : Bundled.{0} Language.graph.Structure) ∈ AdjMatrixSolvableGraphs :=
  ⟨isoClosed_adjMatrixSolvableGraphs, queryLanguage_mem_P, not_infinitaryCountingDefinable⟩

end Cslib.Logic.FO
