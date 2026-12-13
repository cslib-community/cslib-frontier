/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Kolmogorov.BipartiteMatcher
import CslibFrontier.Computability.Kolmogorov.CanonicalMatcher

/-!
# Collected results: unique-neighbor / halving bipartite expanders and computable online layered
matchers for Muchnik's theorem
-/

register_result "musatov-romashchenko-shen-online-layered-matcher" where
  title := "Existence of logarithmic-seed unique-neighbor and halving bipartite expanders and \
    online layered bipartite matchers (OM)"
  topic := "Kolmogorov complexity"
  sources := [
    { paper := MusatovRomashchenkoShen2011,
      theorem := "Combinatorial statement about on-line matchings (OM) and layered halving \
        construction",
      locator := "arXiv:0904.3116v4 (2011), §2.1 p. 3 and §2.3 pp. 4–6 (SHA-256 a612ed17)" }
  ]
  theorems := [
    Cslib.Kolmogorov.exists_isUniqueNeighborExpander,
    Cslib.Kolmogorov.exists_isCollisionAvoiding,
    Cslib.Kolmogorov.exists_isHalvingExpander_fin,
    Cslib.Kolmogorov.exists_layeredMatcher,
    Cslib.Kolmogorov.onlineLayeredMatch_mem_of_prefix,
    Cslib.Kolmogorov.onlineLayeredMatch_spec
  ]
  corollaries := [
    Cslib.Kolmogorov.IsUniqueNeighborExpander.isCollisionAvoiding,
    Cslib.Kolmogorov.IsTwoUniversal.exists_isolatedIn,
    Cslib.Kolmogorov.greedyLayerMatch_overflow_length_le,
    Cslib.Kolmogorov.encodeMatchedLabel_lt,
    Cslib.Kolmogorov.encodeMatchedLabel_injective
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against MusatovRomashchenkoShen2011 (https://arxiv.org/pdf/0904.3116v4, \
    SHA-256 a612ed17: §2.1 (OM) p. 3 and §2.3 pp. 4–6). Opened IsUniqueNeighborExpander, \
    IsCollisionAvoiding, IsHalvingExpander, LayeredMatcher, onlineLayeredMatch, \
    encodeMatchedLabel, and all primary + corollary theorems."
  scope := "Establishes the combinatorial online-matching statement (OM) on left set Fin (2 ^ n) \
    for any duplicate-free online stream of length at most 2 ^ k, sharpening the polynomial-\
    degree layers of MusatovRomashchenkoShen2011 §2.3 to left degree n + 5, right size \
    4 * 2 ^ (j + 1) per layer (0-indexed j : Fin k), and injective (k + 3)-bit labels \
    (encodeMatchedLabel) with online prefix \
    monotonicity (onlineLayeredMatch_mem_of_prefix). Also proves companion probabilistic existence \
    theorems for logarithmic-seed unique-neighbor bipartite expanders (2 * (n + 4) seeds, \
    8 * 2 ^ k outputs) and collision-avoidance hash families (not stated separately in §2.3 and \
    not statistical-distance (K, ε)-extractors). Historical credit: Muchnik2002 (TCS journal \
    text unverified). Scope note: proves the combinatorial (OM) ingredient only; Muchnik's \
    conditional Kolmogorov complexity theorem itself (Theorem 1, p. 1 of arXiv:0904.3116v4) is \
    not proved here and remains open downstream."

register_result "musatov-romashchenko-shen-canonical-online-matcher" where
  title := "Computable canonical halving expander table and online layered bipartite matcher"
  topic := "Kolmogorov complexity"
  sources := [
    { paper := MusatovRomashchenkoShen2011,
      theorem := "Section 2.2 (computable exhaustive-search selection of the canonical \
        online-matching graph and procedure)",
      locator := "arXiv:0904.3116v4 (2011), §2.2 p. 4 and §2.3 pp. 4–6 (SHA-256 a612ed17)" }
  ]
  theorems := [
    Cslib.Kolmogorov.computable₂_canonicalLayerTable,
    Cslib.Kolmogorov.onlineLayeredMatchCanonical_eq,
    Cslib.Kolmogorov.computable_onlineLayeredMatchCanonical
  ]
  corollaries := [
    Cslib.Kolmogorov.canonicalLayerTable_length,
    Cslib.Kolmogorov.canonicalLayerTable_getD_lt,
    Cslib.Kolmogorov.canonicalLayeredMatcher_layer_val
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against MusatovRomashchenkoShen2011 (https://arxiv.org/pdf/0904.3116v4, \
    SHA-256 a612ed17: §2.2 p. 4 and §2.3 pp. 4–6). Opened canonicalLayerTable, \
    canonicalLayeredMatcher, onlineLayeredMatchCanonical, and all primary + corollary theorems."
  scope := "Formalizes the computable exhaustive-search selection (via Nat.rfind over flat \
    List ℕ tables of length 2 ^ n * (n + 5)) of a valid (2 ^ (j + 1), 2 ^ j)-halving expander \
    table canonicalLayerTable and the computable online layered matching procedure \
    onlineLayeredMatchCanonical agreeing pointwise with onlineLayeredMatch \
    (canonicalLayeredMatcher n k) under encodeMatchedLabel, matching MusatovRomashchenkoShen2011 \
    §2.2 p. 4. Marked noncomputable in Lean via Nat.rfind with Mathlib Computable / Computable₂ \
    certificates (no polynomial-time bound claimed). Historical credit: Muchnik2002 (unverified). \
    Scope note: Muchnik's conditional Kolmogorov complexity theorem itself (Theorem 1, p. 1) \
    remains open downstream."
