/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.MaxFlow.EDCS

/-!
# Collected results: Edge-Degree Constrained Subgraphs (EDCS), truncated HK, and lazy epochs
-/

register_result "edcs-bipartite-matching-approximation" where
  title := "Bipartite EDCS (3/2 + ε)-matching approximation, König sparsity, and 3/2 tightness"
  topic := "graph algorithms"
  sources := [
    { paper := BernsteinStein2015,
      theorem := "Section 3, Definition 1; Section 3.1, Theorem 3",
      locator := "arXiv:1506.07076v2, pp. 6–7, 11–12" },
    { paper := AssadiBernstein2019,
      theorem := "Definition 1, Proposition 7, and Section 3, Lemma 8",
      locator := "OASIcs Vol. 69 (SOSA 2019), pp. 11:3, 11:6–11:8" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.MaxFlow.EDCS.edcs_matching_approx,
    Cslib.Algorithms.Lean.MaxFlow.EDCS.card_edgeSet_le_beta_mul_maxMatching,
    Cslib.Algorithms.Lean.MaxFlow.EDCS.edcs_card_le,
    Cslib.Algorithms.Lean.MaxFlow.EDCS.edcs_extremal_three_half_tight
  ]
  review := .recorded
  scope := "Pure combinatorial bipartite-graph theory over arbitrary finite [Fintype L] \
    [Fintype R] for unweighted (beta, betaLo)-EDCS subgraphs with betaLo ≤ beta. Proves the exact \
    natural-number bound 2 * betaLo * |M_G| ≤ (2 * beta + betaLo) * |M_H| via König duality and \
    Cauchy–Schwarz (edcs_matching_approx), König sparsity |E(H)| ≤ beta * |M_H| ≤ beta * |M_G| \
    (card_edgeSet_le_beta_mul_maxMatching, edcs_card_le), and the explicit 3k × 3k 3-block \
    tightness family achieving μ(G) = 3k, μ(H) = 2k for every k : ℕ \
    (edcs_extremal_three_half_tight). Does not formalize non-bipartite graphs (Assadi–Bernstein \
    Lemma 9), weighted small-arboricity EDCS (Bernstein–Stein Theorem 5), or dynamic EDCS \
    maintenance algorithms."

register_result "truncated-hopcroft-karp-and-lazy-epoch-matching" where
  title := "Truncated Hopcroft–Karp (K + 1)/K approximation and lazy epoch stability under updates"
  topic := "graph algorithms"
  sources := [
    { paper := HopcroftKarp1973,
      theorem := unverified,
      locator := unverified },
    { paper := GuptaPeng2013,
      theorem := "Section 3.2, Lemma 3.1",
      locator := "arXiv:1304.0378v2, p. 5" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.MaxFlow.EDCS.truncated_hk_approx,
    Cslib.Algorithms.Lean.MaxFlow.EDCS.epoch_approx_preserved
  ]
  review := .recorded
  scope := "Pure combinatorial matching-approximation bounds. truncated_hk_approx shows on \
    arbitrary Fin m × Fin r bipartite graphs that K iterations of Hopcroft–Karp maximal shortest-\
    augmenting-path augmentation produce a matching M₀ satisfying K * |M'| ≤ (K + 1) * |M₀| for \
    every matching M'. epoch_approx_preserved proves over arbitrary finite bipartite graphs that \
    deleting edges from an initial (a / b)-approximate matching M₀ across d ≤ |M₀| / R insertions \
    and deletions (R ≥ 2) preserves a (R * a + b) / ((R - 1) * b) approximation ratio. Does not \
    formalize core-subgraph trimming or a dynamic maintenance data structure; HopcroftKarp1973 \
    PDF locators are unverified."
