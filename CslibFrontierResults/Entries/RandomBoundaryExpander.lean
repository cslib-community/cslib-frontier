/-
Copyright (c) 2026 Josh Liebow-Feeser, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Combinatorics.RandomBipartite

/-! # Collected results: random sparse boundary expanders -/

register_result "random-pigeonhole-boundary-expander" where
  title := "Alekseev et al.: random sparse boundary expanders for the pigeonhole principle"
  topic := "combinatorics"
  sources := [
    { paper := AlekseevGryaznovItsyksonPitassiRobereTzameret2026,
      theorem := "Lemma 7.4",
      locator := "ECCC TR26-316, Lemma 7.4 (p. 52) and Appendix D (p. 73)" }
  ]
  theorems := [
    Cslib.Bipartite.toOuterMeasure_not_isPigeonholeExpander_le,
    Cslib.Bipartite.exists_isPigeonholeExpander
  ]
  corollaries := [
    Cslib.Bipartite.toOuterMeasure_bad_le,
    Cslib.Bipartite.toOuterMeasure_card_uniqueNeighbors_lt_le,
    Cslib.Bipartite.toOuterMeasure_two_mul_le_card_bipartiteAbove_le,
    Cslib.Bipartite.toOuterMeasure_two_mul_le_card_bipartiteBelow_le,
    Cslib.Bipartite.pigeonholeDegree_le
  ]
  review := .recorded
  reviewNote := "Statement compared with the 10 November 2026 release of ECCC TR26-316 by its \
    author only; independent statement-to-source check pending. TR26-316 is a preprint that is \
    not peer reviewed."
  scope := "The random bipartite graph with 2n pigeons and n holes in which every pigeon-hole \
    pair is an edge independently with probability Δ / n, where Δ = ⌈24 ln (2n)⌉ \
    (Bipartite.randomBipartite, Bipartite.pigeonholeDegree). Conclusion: for every n ≥ 10000, \
    with probability at least 1 - 1 / n^3 the graph is an (⌊n / (4Δ)⌋, Δ / 4)-boundary expander \
    (every set S of at most ⌊n / (4Δ)⌋ pigeons has at least Δ |S| / 4 holes adjacent to exactly \
    one pigeon of S), every pigeon has degree at most 2Δ and every hole has degree at most 4Δ; \
    so such a graph exists for every n ≥ 10000. The report states 'asymptotically almost \
    surely'; the explicit failure bound 1 / n^3 for every n ≥ 10000 implies it. Proved along the \
    way, for any finite left and right vertex sets (m and n vertices) and edge probability q with \
    s q ≤ 1/4: the graph fails to be an (s, n q / 4)-boundary expander with left degrees at most \
    2 n q and right degrees at most 2 m q with probability at most \
    ∑_{j=1}^{s} (m exp (-n q / 6))^j + m exp (-n q / 3) + n exp (-m q / 3) \
    (Bipartite.toOuterMeasure_bad_le). The union bound counts at most m^j sets of j left \
    vertices where the report uses (2en / j)^j."
