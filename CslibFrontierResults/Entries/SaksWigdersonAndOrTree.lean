/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.AndOrTree.SaksWigderson

/-! # Saks–Wigderson and Santha lower bounds for the complete binary NAND and AND–OR trees -/

register_result "saks-wigderson-santha-and-or-tree" where
  title := "Saks–Wigderson tight zero-error and Santha bounded-error randomized query lower \
    bounds for NAND and AND–OR trees"
  topic := "query complexity"
  sources := [
    { paper := SaksWigderson1986,
      theorem := "Example 1.1, Theorem 1.5, Theorem 3.2, and Theorem 4.3",
      locator := "§I pp. 30–31, §III pp. 33–34, §IV p. 34 (FOCS 1986, author scan SW86.pdf)" },
    { paper := Santha1995,
      theorem := "Theorem 2, Shrinking Lemma, Theorem 3, and Corollary 2",
      locator := "§3, pp. 7–9 (author PostScript s95.ps.gz; published RSA pagination unverified)" }
  ]
  theorems := [
    Cslib.QueryComplexity.NandTree.directionalRate_pow_le_swCost,
    Cslib.QueryComplexity.NandTree.one_sub_two_mul_swCost_le_of_computes,
    Cslib.QueryComplexity.swCost₀_le_zeroErrorComplexity_nandTree,
    Cslib.QueryComplexity.directionalRate_pow_le_zeroErrorComplexity_nandTree,
    Cslib.QueryComplexity.rpow_logb_directionalRate_le_zeroErrorComplexity_nandTree,
    Cslib.QueryComplexity.directionalRate_pow_le_zeroErrorComplexity_orAndTree,
    Cslib.QueryComplexity.directionalRate_pow_le_zeroErrorComplexity_andOrTree,
    Cslib.QueryComplexity.rpow_logb_directionalRate_le_zeroErrorComplexity_andOrTree,
    Cslib.QueryComplexity.one_sub_two_mul_swCost₀_le_randomizedComplexity_nandTree,
    Cslib.QueryComplexity.one_sub_two_mul_directionalRate_pow_le_randomizedComplexity_nandTree,
    Cslib.QueryComplexity.one_sub_two_mul_rpow_le_randomizedComplexity_nandTree,
    Cslib.QueryComplexity.one_sub_two_mul_rpow_le_randomizedComplexity_andOrTree
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author PR review against Saks–Wigderson 1986 \
    (SW86.pdf) and Santha 1995 (s95.ps.gz; published RSA pagination unverified); not human \
    review."
  scope := "Proves the tight Saks–Wigderson zero-error randomized query lower bound \
    n^(log₂((1 + √33) / 4)) ≤ R₀(f) and Santha's bounded-error two-sided Monte Carlo lower \
    bound (1 - 2 ε) * n^(log₂((1 + √33) / 4)) ≤ R_ε(f) for the complete binary NAND tree \
    nandTree d (n = 2^d leaves) and alternating OR–AND / AND–OR trees orAndTree k and \
    andOrTree k (n = 4^k leaves), matching the directional upper bound within a constant factor. \
    Covers uniform binary NAND and AND–OR trees rather than arbitrary unbalanced read-once \
    formulas (Saks–Wigderson Theorem 4.3 / Santha Theorem 3 in full generality) or one-sided \
    error (1 - ε) bounds."
