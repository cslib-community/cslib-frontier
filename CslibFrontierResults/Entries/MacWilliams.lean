/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.MacWilliams

/-! # Collected results: the MacWilliams identity for binary linear codes -/

register_result "macwilliams-binary-weight-sum" where
  title := "The MacWilliams identity for binary linear codes (real-evaluation form)"
  topic := "codes"
  sources := [
    { paper := MacWilliams1963,
      theorem := "Theorem 1 and Remark i (q = 2)",
      locator := "§I, p. 81" },
    { paper := MacWilliamsSloane1977,
      theorem := "Theorem 1 (eq. (6)) and Problem 2",
      locator := "§5.2, pp. 127–129" }
  ]
  theorems := [Cslib.Code.sum_pow_hammingNorm_eq_card_mul_sum_orthogonal]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by reviewer-codex-edemaine-11901 \
    against F. J. MacWilliams, Bell System Technical Journal 42(1), 1963, Section I, Theorem 1 \
    and Remark i (q = 2), p. 81, and MacWilliams–Sloane 1977, Section 5.2, Theorem 1, eq. (6) \
    and Problem 2, pp. 127–129, opening hammingNorm, orthogonal and mem_orthogonal, in \
    https://github.com/cslib-community/cslib-frontier/pull/11901#pullrequestreview-6214101423."
  scope := "For any finite coordinate type ι, any binary linear code C ≤ 𝔽₂ ^ ι (a \
    Submodule (ZMod 2) (ι → ZMod 2)) with dual orthogonal C, and every real λ: \
    ∑_{x ∈ C} λ ^ |x| = |C| · ∑_{z ∈ C⊥} ((1 + λ) / 2) ^ (n - |z|) · ((1 - λ) / 2) ^ |z|, with |x| \
    the Hamming norm (the number of nonzero coordinates). In the sources' notation this is \
    W_C(1, λ) = |C| · W_{C⊥}((1 + λ) / 2, (1 − λ) / 2) for the binary weight enumerators \
    W_C(x, y) = ∑_{c ∈ C} x ^ (n − |c|) y ^ |c|, that is, the sources' \
    W_C(x, y) = |C| / 2 ^ n · W_{C⊥}(x + y, x − y) (the sources' orientation with the code and \
    its dual swapped, and 1 / |C⊥| = |C| / 2 ^ n) at x = 1, y = λ. The homogeneous \
    two-variable form, the case x = 0 (polynomial identity or continuity), and larger alphabets \
    are not formalized."
