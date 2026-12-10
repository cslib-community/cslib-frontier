/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.DualComposition

/-! # Dual-polynomial block composition and `Ω(√(m · n))` approximate degree of `AND_m ∘ OR_n` -/

register_result "sherstov-bun-thaler-dual-composition-and-or" where
  title := "Dual-polynomial block composition and tight Ω(√(m · n)) approximate degree of \
    AND_m ∘ OR_n and Tribes"
  topic := "query complexity"
  sources := [
    { paper := Sherstov2013AndOr,
      theorem := "Theorems 1.1, 2.3, and 3.1; Fact 2.1",
      locator := "Theory of Computing 9(20), pp. 654, 656–657" },
    { paper := BunThaler2015,
      theorem := "Theorems 1–2, Lemma 4, Section 3.2 (eqs. 12–17, Remark 6), Proposition 14",
      locator := "arXiv:1302.6191v3, §2.1 p. 3, §3 pp. 4–7, §4.6 p. 15" },
    { paper := Spalek2008,
      theorem := "Theorem 1, Corollary 2, Theorems 6–7",
      locator := "arXiv:0803.4516v1, §2.2 pp. 2–3, §3 pp. 3–4" }
  ]
  theorems := [
    Cslib.QueryComplexity.approxDegree_le_iff_isApproxByDegree,
    Cslib.QueryComplexity.lt_approxDegree_of_isDualPoly,
    Cslib.QueryComplexity.exists_isDualPoly_of_lt_approxDegree,
    Cslib.QueryComplexity.sum_abs_dualComp,
    Cslib.QueryComplexity.fourierCoeff_dualComp_eq_zero,
    Cslib.QueryComplexity.isDualPoly_dualComp_of_sum_err_le,
    Cslib.QueryComplexity.isDualPoly_dualComp_and,
    Cslib.QueryComplexity.isDualPoly_dualComp_or,
    Cslib.QueryComplexity.isDualPoly_orDualPoly,
    Cslib.QueryComplexity.isDualPoly_andDualPoly,
    Cslib.QueryComplexity.isDualPoly_dualComp_andOfOr_explicit,
    Cslib.QueryComplexity.isDualPoly_dualComp_tribes_explicit,
    Cslib.QueryComplexity.mul_le_two_hundred_mul_approxDegree_andOfOr_sq,
    Cslib.QueryComplexity.mul_le_two_hundred_mul_approxDegree_tribes_sq
  ]
  review := .recorded
  reviewNote := "Awaiting independent non-author source verification against Theory of Computing \
    9(20), arXiv:1302.6191v3, and arXiv:0803.4516v1; not human review."
  scope := "Canonical LP-duality bridge between Cslib.QueryComplexity.approxDegree and \
    Cslib.Communication.IsDualPoly, the Bun–Thaler dual block-composition operator dualComp Ψ ψ \
    (exact ℓ¹ norm, pure high degree > (D + 1) * (d + 1) - 1, union-bound correlation, and sharp \
    m-independent one-sided correlation preservation for AND_m ∘ g and OR_m ∘ g), explicit \
    closed-form symmetrized barycentric dual polynomials orDualPoly / andDualPoly on the shifted \
    quadratic grid s_0 = 0, s_{k+1} = 1 + M * k^2 (achieving correlation 1 - 4 / (M + 2) for \
    M ≥ 3 and 1 + M * d^2 ≤ n without Hahn–Banach), explicit composed dual witnesses for \
    AND_m ∘ OR_n and BitString.tribes w s, and unconditional lower bounds \
    m * n ≤ 200 * approxDegree (1 / 3) (AND_m ∘ OR_n) ^ 2 and \
    s * w ≤ 200 * approxDegree (1 / 3) (BitString.tribes w s) ^ 2 for all m, n, w, s : ℕ. \
    Follows Bun–Thaler §3.2's purely dual block composition rather than Sherstov §3's primal-dual \
    operator L, and uses the shifted quadratic grid {0} ∪ {1 + M * k^2} rather than Špalek's \
    {k^2} ∪ {2} or Bun–Thaler §4.6's {1} ∪ {c * k^2}; matching O(√(m · n)) upper bounds are not \
    included."
