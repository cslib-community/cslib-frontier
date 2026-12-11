/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava

/-!
# Marcus–Spielman–Srivastava bipartite Ramanujan graphs of all degrees
-/

register_result "marcus-spielman-srivastava-bipartite-ramanujan" where
  title := "Infinite families of d-regular bipartite Ramanujan graphs of all degrees d ≥ 3"
  topic := "combinatorics"
  sources := [
    { paper := MarcusSpielmanSrivastava2015,
      theorem := "Theorems 3.2 (upper-bound positivity half), 3.6, 5.1, \
        5.3 (d-regular / maximum-degree ≤ d bound), and 5.5",
      locator := "arXiv:1304.4132v2, §3 pp. 5–6 and §5 pp. 8–9 (SHA-256 4da468fe; published \
        Annals of Mathematics 182(1):307–325, 2015)" }
  ]
  theorems := [
    Cslib.Ramanujan.exists_bipartite_ramanujan_family,
    Cslib.Ramanujan.exists_signing_charpoly_roots_le,
    Cslib.Ramanujan.isRamanujanBipartite_twoLift
  ]
  corollaries := [
    Cslib.Ramanujan.expected_charpoly_signedAdj_eq_matchingPoly,
    Cslib.Ramanujan.matchingPoly_pos_of_two_mul_sqrt_le,
    Cslib.Ramanujan.weighted_signedAdj_charpoly_roots_card,
    Cslib.Ramanujan.connected_of_isRamanujanBipartite
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against MarcusSpielmanSrivastava2015 (https://arxiv.org/pdf/1304.4132v2, \
    SHA-256 4da468fe: §3 Thm 3.2 p. 5 & Thm 3.6 p. 6; §5 Thm 5.1 p. 8, Thm 5.3 pp. 8–9, \
    Thm 5.5 p. 9; internal ingredients Thm 3.1, Thm 5.2, Lem. 5.4 also checked). Opened \
    matchingPoly, signedAdjMatrix, twoLift, IsRamanujanBipartite, and all primary + corollary \
    theorems."
  scope := "For every d ≥ 3 and k : ℕ, proves existence of a connected d-regular bipartite \
    Ramanujan simple graph on Fin (2 ^ (k + 1) * d) via iterated 2-lifts from K_{d, d}, using \
    the Rayleigh-quotient spectral bound |f ⬝ᵥ (A *ᵥ f)| ≤ 2 √(d - 1) (f ⬝ᵥ f) on the \
    orthogonal complement of the two trivial bipartition eigenvectors. Generalizes the edge \
    signing bound exists_signing_charpoly_roots_le (all roots of charpoly(A_s) at most \
    2 √(d - 1)) to arbitrary finite simple graphs of maximum degree at most d (2 ≤ d). Includes \
    the Godsil–Gutman expected characteristic polynomial identity (Theorem 3.6), positivity of \
    `matchingPoly` above 2 √(d - 1) (upper-bound half of Theorem 3.2), and real-rootedness of \
    weighted signed-adjacency characteristic polynomials (Theorem 5.1); Theorems 3.1, 5.2, and \
    Lemma 5.4 enter as internal proof ingredients (paywalled originals GodsilGutman1981 and \
    HeilmannLieb1972 are credited historically here). The general universal-cover spectral radius \
    `ρ(T)` clause of Theorem 5.3, non-bipartite Ramanujan graphs, biregular graphs, and \
    polynomial-time signing algorithms are outside scope."
