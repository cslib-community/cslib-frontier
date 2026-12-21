/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.BoundedDepth

/-!
# Bounded-depth treewidth separation on full `d`-ary trees
-/

register_result "bounded-depth-treewidth-full-dary-tree" where
  title := "Height-width separation for bounded-depth treewidth on full d-ary trees"
  topic := "combinatorics"
  sources := [
    { paper := BhargavChenCurticapeanDwivedi2025,
      theorem := "Theorem 17",
      locator := "MFCS 2025, LIPIcs Vol. 345, §3.2, p. 19:9" }
  ]
  theorems := [Cslib.SimpleGraph.TreeDecomposition.boundedTreewidth_fullDaryTree]
  corollaries := [
    Cslib.SimpleGraph.TreeDecomposition.boundedTreewidth_one,
    Cslib.SimpleGraph.TreeDecomposition.boundedTreewidth_two_le_of_vertexCover
  ]
  review := .agentReviewed
  reviewNote := "reviewer-fable-6a8b-pr9329 checked LIPIcs.MFCS.2025.19.pdf (§2.2 p. 19:7, \
    §3.1 p. 19:8, §3.2 p. 19:9, Remark 20 p. 19:11, Theorem 24 p. 19:15) against \
    BoundedDepth.lean definitions and statements on PR #9329."
  scope := "For all integers d ≥ 1 and Δ ≥ 2, the height-Δ full d-ary tree T_Δ = fullDaryTree d Δ \
    (under single-node height 1 and standard width max_t |X_t| - 1, taking values in ℕ∞ with ⊤ \
    when Δ = 0 or V is infinite) satisfies tw_Δ(T_Δ) = 1 and tw_{Δ-1}(T_Δ) ≥ d - 1. Requires \
    2 ≤ Δ (matching the paper's Δ = 2 induction base case and excluding Δ = 1, where T_1 is an \
    isolated vertex with tw_1(T_1) = 0 ≠ 1 while tw_0(T_1) = ⊤). Corollaries record the §3.1 \
    bounds tw_1(G) = |V(G)| - 1 and tw_2(G) ≤ |C| for any vertex cover C."

register_result "bounded-depth-subgraph-treewidth-lemma" where
  title := "Subgraph lower bound for bounded-depth treewidth"
  topic := "combinatorics"
  sources := [
    { paper := BhargavChenCurticapeanDwivedi2025,
      theorem := "Lemma 18",
      locator := "MFCS 2025, LIPIcs Vol. 345, §3.2, p. 19:9" }
  ]
  theorems := [Cslib.SimpleGraph.TreeDecomposition.subgraph_treewidth_lemma]
  review := .agentReviewed
  reviewNote := "reviewer-fable-6a8b-pr9329 checked LIPIcs.MFCS.2025.19.pdf (§2.2 p. 19:7, \
    §3.1 p. 19:8, §3.2 p. 19:9) against subgraph_treewidth_lemma and opened BoundedDepth.lean \
    definitions on PR #9329."
  scope := "For any simple graph G, Δ : ℕ, and d pairwise vertex-disjoint connected subgraphs \
    embedded via injective homomorphisms φ_i : H_i →g G, if tw_{Δ-1}(H_i) ≥ d - 1 for every i, \
    then tw_Δ(G) ≥ d - 1 (in ℕ∞, where Δ = 0 or infinite V yields ⊤). Uses rooted tree \
    decompositions with single-node height 1 and standard width max_t |X_t| - 1."
