/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.DualComposition

/-! # Dual-polynomial block composition and `Ω(√(m · n))` approximate degree lower bounds -/

register_result "sherstov-bun-thaler-dual-composition-and-or" where
  title := "Dual-polynomial block composition and tight Ω(√(m · n)) approximate degree lower \
    bounds for AND_m ∘ OR_n and Tribes"
  topic := "query complexity"
  sources := [
    { paper := Sherstov2013AndOr,
      theorem := "Fact 2.1, Theorem 1.1, and Theorem 3.1",
      locator := "Theory of Computing 9(20), printed pp. 654, 656–657 (PDF pp. 2, 4–5)" },
    { paper := BunThaler2015,
      theorem := "Theorem 1, Theorem 2 (lower bound), Section 3.2 (eqs. 12–17), and \
        Proposition 14",
      locator := "arXiv:1302.6191v3 (2014-03-22), §2.1 p. 3, §3 p. 4, §3.2 pp. 6–7, \
        §4.6 pp. 15–16" },
    { paper := Spalek2008,
      theorem := "Theorem 1",
      locator := "arXiv:0803.4516v1 (2008-03-31), §2.2 pp. 2–3" }
  ]
  theorems := [
    Cslib.QueryComplexity.approxDegree_le_iff_isApproxByDegree,
    Cslib.QueryComplexity.lt_approxDegree_of_isDualPoly,
    Cslib.QueryComplexity.exists_isDualPoly_of_lt_approxDegree,
    Cslib.QueryComplexity.isDualPoly_dualComp_andOfOr_explicit,
    Cslib.QueryComplexity.isDualPoly_dualComp_tribes_explicit,
    Cslib.QueryComplexity.mul_le_two_hundred_mul_approxDegree_andOfOr_sq,
    Cslib.QueryComplexity.mul_le_two_hundred_mul_approxDegree_tribes_sq
  ]
  corollaries := [
    Cslib.QueryComplexity.sum_abs_dualComp,
    Cslib.QueryComplexity.fourierCoeff_dualComp_eq_zero,
    Cslib.QueryComplexity.isDualPoly_dualComp_and,
    Cslib.QueryComplexity.isDualPoly_dualComp_or,
    Cslib.QueryComplexity.isDualPoly_orDualPoly,
    Cslib.QueryComplexity.isDualPoly_andDualPoly
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    opened definitions (approxDegree, IsDualPoly, dualComp, orDualPoly, andDualPoly, tribes) and \
    all 13 registered theorems in DualComposition.lean against open-access Theory of Computing \
    9(20) (https://theoryofcomputing.org/articles/v009a020/v009a020.pdf, SHA-256 \
    a52d3698487be51b, pp. 654, 656–657), arXiv:1302.6191v3 \
    (https://arxiv.org/pdf/1302.6191v3.pdf, SHA-256 aa88ba13b148a849, pp. 3–4, 6–7 & 15–16), \
    and arXiv:0803.4516v1 (https://arxiv.org/pdf/0803.4516v1.pdf, SHA-256 2a7b0bc4a1015f5b, \
    §2.2 pp. 2–3); agent review is not human review."
  scope := "Canonical LP-duality bridge between Cslib.QueryComplexity.approxDegree and \
    Cslib.Communication.IsDualPoly, the Bun–Thaler dual block-composition operator dualComp Ψ ψ \
    (exact ℓ¹ norm, pure high degree > (D + 1) * (d + 1) - 1, and sharp m-independent one-sided \
    correlation preservation for AND_m ∘ g and OR_m ∘ g), explicit closed-form symmetrized \
    barycentric dual polynomials orDualPoly / andDualPoly on Bun–Thaler §4.6 Proposition 14's \
    exact quadratic grid {0, 1} ∪ {M * k^2 : 1 ≤ k ≤ d} (achieving correlation 1 - 4 / (M + 3) \
    for 2 ≤ M and max 1 (M * d^2) ≤ n without Hahn–Banach, extending the explicit quadratic-grid \
    OR dual method of Špalek 2008 §3 Theorems 6–7), explicit composed dual witnesses for \
    AND_m ∘ OR_n and BitString.tribes w s, and unconditional lower bounds \
    m * n ≤ 200 * approxDegree (1 / 3) (AND_m ∘ OR_n) ^ 2 and \
    s * w ≤ 200 * approxDegree (1 / 3) (BitString.tribes w s) ^ 2 for all m, n, w, s : ℕ \
    (where {0,1}-error 1/3 equals {±1}-error 2/3, achieved via correlation 17/25 > 2/3, matching \
    Sherstov's {0,1} convention and strengthening Bun–Thaler's {±1} 1/3 convention). \
    Follows Bun–Thaler §3.2's purely dual block composition rather than Sherstov §3's primal-dual \
    operator L; matching O(√(m · n)) upper bounds are not included."
