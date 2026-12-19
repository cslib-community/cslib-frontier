/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.ThreeSum.RealToInt.Reduction

/-!
# Collected results: Fischer–Polak–Schmidt Real-to-Integer 3SUM reduction and Real Exact Triangle
-/

register_result "fischer-polak-schmidt-real-to-int-3sum" where
  title := "Real-to-Integer 3SUM reduction (Theorem 1.1: 2 - ε ↦ 2 - Ω(ε⁴) exponent transfer and \
    reduction chain)"
  topic := "fine-grained complexity"
  sources := [
    { paper := FischerPolakSchmidt2026,
      theorem := "Theorem 1.1",
      locator := "arXiv:2610.10153v1 (7 Oct 2026, SHA-256 e66840fc), §1 p. 1, §4 pp. 20–23, \
        §5 pp. 24–35" }
  ]
  theorems := [
    Cslib.Algorithms.ThreeSum.RealToInt.realToInt_3sum_exponent_transfer,
    Cslib.Algorithms.ThreeSum.RealToInt.hasDistinctThreeSum_to_cases,
    Cslib.Algorithms.ThreeSum.RealToInt.hasThreeSetSolution_iff_hasSolution,
    Cslib.Algorithms.ThreeSum.RealToInt.listing_to_decision_via_hasSolution
  ]
  corollaries := [
    Cslib.Algorithms.ThreeSum.RealToInt.exists_modeled_decomp,
    Cslib.Algorithms.ThreeSum.RealToInt.exists_modeled_conv_reduction,
    Cslib.Algorithms.ThreeSum.RealToInt.goodBuckets_to_realConv,
    Cslib.Algorithms.ThreeSum.RealToInt.realToConv_exponent_transfer,
    Cslib.Algorithms.ThreeSum.RealToInt.exists_conv_PQU_decomp,
    Cslib.Algorithms.ThreeSum.RealToInt.type1_to_int_listing,
    Cslib.Algorithms.ThreeSum.RealToInt.type2_to_int_listing,
    Cslib.Algorithms.ThreeSum.RealToInt.type3_fredman_completeness,
    Cslib.Algorithms.ThreeSum.RealToInt.type3_fredman_expected_work,
    Cslib.Algorithms.ThreeSum.RealToInt.convToInt_exponent_transfer,
    Cslib.Algorithms.ThreeSum.RealToInt.hasDistinctThreeSum_iff_hasSolution_frankTardos
  ]
  review := .recorded
  reviewNote := "Recorded from arXiv:2610.10153v1 (7 Oct 2026, 38 pp., SHA-256 \
    e66840fcf1f1da21ef19d83f81adafc3b2c6551f41fa34dbf0d9b0d240af7209, Theorem 1.1 p. 1 and \
    §§4–5 pp. 20–35). Awaits separate outside-authoring-fleet source and statement verification; \
    not human review."
  scope := "Composes Stage 1 (RealToConv.lean, Theorem 4.1: scale-separated real modeling \
    exists_modeled_decomp, composed popular+linear hashing exists_modeled_conv_reduction, and \
    bucket-sampling goodBuckets_to_realConv into canonical \
    Cslib.Query.ThreeSum.HasRealConvolution) \
    with Stage 2 (ConvToInt.lean, Theorem 5.1: (P, Q, U) decomposition exists_conv_PQU_decomp, \
    Type-1/Type-2 integer-listing reductions type1_to_int_listing and type2_to_int_listing via \
    canonical Cslib.Algorithms.ThreeSum.HasSolution oracle listing \
    listing_to_decision_via_hasSolution, and Type-3 5-tuple Fredman peeling \
    type3_fredman_completeness and type3_fredman_expected_work), together with the canonical 3SUM \
    bridges (hasDistinctThreeSum_to_cases, hasThreeSetSolution_iff_hasSolution, \
    hasDistinctThreeSum_iff_hasSolution_frankTardos) and the explicit quartic exponent transfer \
    realToInt_3sum_exponent_transfer (2 - ε ↦ 2 - ε' = 2 - ε² / (80 * D) ↦ \
    2 - η = 2 - ε⁴ / (32000000 * D²) for all ε ∈ (0, 1], D ≥ 1, n ≥ 1). Model boundaries and \
    deviations: (1) formalizes the combinatorial decompositions, completeness/soundness \
    equivalences, integer-oracle query counts, expected work bounds, and real-exponent transfer \
    inequalities rather than executable Real-RAM or Word-RAM machine step counts; (2) Stage 1 \
    (goodBuckets_to_realConv, Lemma 4.4) uses three independent uniform bucket pickers so \
    same-bucket collisions are never lost; (3) Stage 2 (convToInt_exponent_transfer, Lemma 5.10 / \
    Theorem 5.1) sets M = L² * K⁴ to account explicitly for Lemma 5.6's factor-K lower bound \
    |P|² ≥ (n + 1)² / (2 * K) (popular_card_lower_bound), preserving the exact 2 - Ω(ε²) and \
    2 - Ω(ε⁴) asymptotic exponent transfers."

register_result "fischer-polak-schmidt-real-exact-triangle-to-3sum" where
  title := "Real Exact Triangle to Real 3SUM reduction (Corollary 1.2: 3 - ε ↦ 2 - Ω(ε²) exponent \
    transfer)"
  topic := "fine-grained complexity"
  sources := [
    { paper := FischerPolakSchmidt2026,
      theorem := "Corollary 1.2",
      locator := "arXiv:2610.10153v1 (7 Oct 2026, SHA-256 e66840fc), §1 p. 2 and §4 pp. 20–23" }
  ]
  theorems := [
    Cslib.Algorithms.ThreeSum.RealToInt.hasRealConvolution_iff_exists_hasRealZeroTriangle,
    Cslib.Algorithms.ThreeSum.RealToInt.hasRealConvolution_iff_sqrt,
    Cslib.Algorithms.ThreeSum.RealToInt.realExactTriangle_to_conv_exponent,
    Cslib.Algorithms.ThreeSum.RealToInt.realExactTriangle_to_real3Sum_exponent_transfer
  ]
  corollaries := [
    Cslib.Algorithms.ThreeSum.RealToInt.hasZeroTriangle_iff_hasRealZeroTriangle,
    Cslib.Algorithms.ThreeSum.RealToInt.realToConv_exponent_transfer,
    Cslib.Algorithms.ThreeSum.RealToInt.exists_modeled_conv_reduction,
    Cslib.Algorithms.ThreeSum.RealToInt.goodBuckets_to_realConv
  ]
  review := .recorded
  reviewNote := "Recorded from arXiv:2610.10153v1 (7 Oct 2026, 38 pp., SHA-256 \
    e66840fcf1f1da21ef19d83f81adafc3b2c6551f41fa34dbf0d9b0d240af7209, Corollary 1.2 p. 2 and \
    Theorem 4.1 pp. 20–23). Awaits separate outside-authoring-fleet source and statement \
    verification; not human review."
  scope := "Reduces length-N canonical Cslib.Query.ThreeSum.HasRealConvolution to \
    2 * (⌊√N⌋ + 1) instances of tripartite real zero-weight triangle HasRealZeroTriangle \
    (bridged to canonical Cslib.Algorithms.ExactTriangle.HasZeroTriangle via \
    hasZeroTriangle_iff_hasRealZeroTriangle) with t = ⌊√N⌋ + 1 vertices per part \
    (hasRealConvolution_iff_exists_hasRealZeroTriangle, hasRealConvolution_iff_sqrt; historical \
    background: Vassilevska Williams & Williams 2013 Theorem 4.3), and composes the exact \
    exponent identity √n * (√n)^(3 - ε) = n^(2 - ε / 2) (realExactTriangle_to_conv_exponent) with \
    Theorem 4.1 (realToConv_exponent_transfer) to establish \
    realExactTriangle_to_real3Sum_exponent_transfer (3 - ε ↦ 2 - ε² / 20000 for all ε ∈ (0, 2] \
    and n ≥ 1). Model boundaries and source note: (1) formalizes the exact instance reduction and \
    real-exponent transfer inequalities rather than executable Real-RAM machine step counts; \
    (2) arXiv:2610.10153v1 p. 2 prints O(n^(2-ε)) for Real Exact Triangle, whereas on n-vertex \
    graphs Exact Triangle is cubic and the truly subcubic O(n^(3-ε)) hypothesis is what yields \
    O(N^(2-ε/2)) Real Convolution 3SUM and hence O(N^(2-Ω(ε²))) Real 3SUM via Theorem 4.1."
