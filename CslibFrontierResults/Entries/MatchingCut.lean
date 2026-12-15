/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Additive.MatchingCut
import CslibFrontier.Computability.LocallyDecodable.LinearTwoQueryGKST

/-!
# Collected results: GKST matching-cut bound and 2-query linear LDC exponential lower bound
-/

register_result "gkst-matching-cut-bound" where
  title := "GKST matching-cut inequality and 𝔽₂-span bipartite representation dimension bound"
  topic := "combinatorics"
  sources := [
    { paper := GoldreichKarloffSchulmanTrevisan2006,
      theorem := "Lemma 3.5 (hypercube internal-edge bound) and Lemma 3.3 (Combinatorial Lemma)",
      locator := "ECCC TR01-080 Revision 3 (2002-03-17), §3.2 Lemma 3.3 (p. 11), §3.3 \
        Lemma 3.5 (p. 12), §3.4 (p. 14), and Appendix (p. 28)" }
  ]
  theorems := [
    Cslib.Combinatorics.Additive.gkst_matching_cut_finset,
    Cslib.Combinatorics.Additive.gkst_matching_cut,
    Cslib.Combinatorics.Additive.finrank_span_le_of_bipartite_representations
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against ECCC \
    TR01-080 Revision 3 PDF (2002-03-17, SHA-256 c5f31844; cross-checked with original \
    TR01-080 2001-11-14 PDF, SHA-256 1eb987f3, §§3.2–3.4 pp. 9–11). Lean proves the \
    generalized ZMod 2 cut-separated matching inequality directly (implying Lemma 3.5 and the \
    2^(2γn) bound of Lemma 3.3) plus an original bipartite 𝔽₂-span corollary; published \
    Computational Complexity 15(3):263–296 (2006) paywalled/unverified; not human review."
  scope := "For any finite vertex set S (or finite type V), matchings M i supported on S, and \
    cut functions φ j : V → ZMod 2 satisfying φ j u + φ j v = δ_{i, j} on every {u, v} ∈ M i, \
    proves ∑ i, |M i| ≤ (1 / 2) * |S| * log₂ |S| (tight on the hypercube), together with the \
    original additive 𝔽₂-span dimension corollary for bipartite representations. Tightness and \
    span witnesses checked in CslibFrontierTests/GkstMatchingCut.lean."

register_result "gkst-linear-two-query-ldc-lower-bound" where
  title := "Goldreich–Karloff–Schulman–Trevisan exponential lower bound for 2-query linear LDCs"
  topic := "codes"
  sources := [
    { paper := GoldreichKarloffSchulmanTrevisan2006,
      theorem := "Theorem 1.3, Lemma 1.2, Theorem 2.2, Lemma 2.4, Lemma 3.2, Lemma 3.3, and \
        Corollary 3.4",
      locator := "ECCC TR01-080 Revision 3 (2002-03-17), §1.1 Def. 1.1 & Lemma 1.2 (p. 3), \
        Thm. 1.3 (p. 4), §2.1–2.2 Def. 2.1, Thm. 2.2, Def. 2.3 & Lemma 2.4 (pp. 8–9), \
        §3.2 Lemma 3.2, Lemma 3.3 & Cor. 3.4 (p. 11)" }
  ]
  theorems := [
    Cslib.Code.DecodingMatching.two_rpow_le_card_of_isXorLinear,
    Cslib.Code.IsSmoothCode.two_rpow_le_card_of_isXorLinear,
    Cslib.Code.IsLocalDecoder.two_rpow_le_card_of_nonadaptivePlan_isXorLinear,
    Cslib.Code.IsLocallyDecodable.two_rpow_le_card_of_isXorLinear
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against ECCC \
    TR01-080 Revision 3 PDF (2002-03-17, SHA-256 c5f31844; cross-checked with original \
    TR01-080 2001-11-14 PDF, SHA-256 1eb987f3, pp. 2–9). Lean replaces Lemma 3.1's \
    projection-elimination (n > 4c/ε) with direct singleton-edge counting and achieves 4x \
    sharper exponent slopes (ε/c, δε/2, δε/4 vs ε/(4c), δε/8, δε/16) with additive -2; \
    published Computational Complexity 15(3):263–296 (2006) paywalled/unverified; not human \
    review."
  scope := "End-to-end exponential blocklength lower bound for binary 𝔽₂-linear (IsXorLinear) \
    2-query locally decodable codes over Cslib.Code.IsLocallyDecodable (completing the reduction \
    beyond the combinatorial IsLinearWeakLDC bound in LinearTwoQuery.lean): proves \
    2 ^ (2 * (α * |ι| - 1)) ≤ |P| for decoding matchings, 2 ^ (ε / c * |ι| - 2) ≤ |P| for \
    smooth codes, 2 ^ (δ * ε / 2 * |ι| - 2) ≤ |P| for non-adaptive decoders, and \
    2 ^ (δ * ε / 4 * |ι| - 2) ≤ |P| for arbitrary adaptive decoders (0 < δ, 0 < ε, Nonempty P). \
    Hadamard code witness checked in CslibFrontierTests/GkstMatchingCut.lean."
