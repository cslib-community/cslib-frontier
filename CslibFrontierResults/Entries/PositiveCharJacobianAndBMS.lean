/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.PositiveCharJacobianAndBMS

/-!
# Collected results: positive-char Jacobian criterion, BMS faithful maps, and Mason–Stothers
-/

register_result "bms-positive-char-jacobian-and-faithful-reductions" where
  title := "Beecken–Mittmann–Saxena positive-characteristic Jacobian criterion and faithful \
    variable reductions"
  topic := "algebraic complexity"
  sources := [
    { paper := BeeckenMittmannSaxena2013,
      theorem := "Section 2.2 Lemma 7 and Theorem 6 (Jacobian criterion), Section 3 Theorem 12 & \
        Corollary 13, Section 3.1 Lemma 14, and Section 3.2 Lemma 16",
      locator := "arXiv:1102.2789v1 (SHA-256 6d119f11), Section 2.1 Theorem 4 p. 5, Section 2.2 \
        Theorem 6 & Lemma 7 pp. 5–6, Section 3 pp. 7–10, Appendix A.2 pp. 20–22, and Appendix B \
        pp. 24–28" }
  ]
  theorems := [
    MvPolynomial.algebraicIndependent_of_exists_jacobian_minor_ne_zero,
    MvPolynomial.algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP,
    MvPolynomial.exists_coordFreezeHom_aeval_eq_zero_iff,
    MvPolynomial.exists_bmsVandermondeHom_aeval_eq_zero_iff
  ]
  review := .recorded
  reviewNote := "Primary-source locators verified by authoring pass against \
    BeeckenMittmannSaxena2013 arXiv:1102.2789v1 (SHA-256 6d119f11, Section 2.1 Thm 4 p. 5, \
    Section 2.2 Thm 6 & Lemma 7 pp. 5–6, Section 3 pp. 7–10, Appendix A.2 pp. 20–22, Appendix B \
    pp. 24–28); Information and Computation 222 journal pagination and historical monograph \
    Perron1927 (Algebra I: Die Grundlagen) were not inspected locally. Independent non-author \
    6-point statement-and-definition check by agent up-rev-12180-r3 (not human review; \
    primary-source PDFs not inspected in that pass) at \
    https://github.com/cslib-community/cslib-frontier/pull/12180#issuecomment-7494562124; \
    awaiting independent non-author verification of the pinned PDF locators."
  scope := "Over any field F (including imperfect fields of positive characteristic), proves \
    universal separable Jacobi soundness (algebraicIndependent_of_exists_jacobian_minor_ne_zero, \
    matching BMS Lemma 7), the sharp Perron–BMS large-characteristic Jacobian criterion \
    (algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP: for p = 0 or \
    ∏ i, max 1 (f i).totalDegree < p, AlgebraicIndependent F f iff jacobianMatrix f has a nonzero \
    m × m minor, matching BMS Theorem 6 with Perron's 1927 annihilator degree bound proved inline; \
    Perron1927 uninspected locally), and existential n → #B degree-nonincreasing faithful variable \
    reductions over explicit Schwartz–Zippel grids Sc, Sv preserving all polynomial relations on f \
    (exists_coordFreezeHom_aeval_eq_zero_iff, cf. BMS Lemma 14; and \
    exists_bmsVandermondeHom_aeval_eq_zero_iff via bmsVandermondeHom sending \
    X j ↦ c j + ∑ l, v j ^ (l + 1) * X l, an affine grid-parametrized counterpart of BMS §3.2 \
    Lemma 16 rather than the univariate mod-(t^p - 1) blackbox hitting-set construction Ψ_{D,p,c} \
    for PIT Theorems 1–3)."

register_result "multivariate-mason-stothers-radical-degree-bound" where
  title := "Multivariate positive-characteristic Mason–Stothers radical-degree bound"
  topic := "algebraic complexity"
  sources := [
    { paper := Snyder2000,
      theorem := "Lemma and Theorem (Mason's Theorem, generalized to multivariate polynomials)",
      locator := "Elemente der Mathematik 55(3), 2000, pp. 93–94 \
        (EMS Press PDF, SHA-256 012e63db)" }
  ]
  theorems := [
    MvPolynomial.max_totalDegree_lt_sum_prime_totalDegree_of_three_term
  ]
  review := .recorded
  reviewNote := "Primary-source locator verified by authoring pass against Snyder2000 \
    Elemente der Mathematik 55(3), pp. 93–94 (EMS Press PDF, SHA-256 012e63db); historical \
    origins Stothers1981 (Q. J. Math. 32(3):349–370) and Mason1984 (LMS Lecture Note Series 96) \
    are paywalled and were not inspected locally. Independent non-author 6-point \
    statement-and-definition check by agent up-rev-12180-r3 (not human review; primary-source \
    PDFs not inspected in that pass) at \
    https://github.com/cslib-community/cslib-frontier/pull/12180#issuecomment-7494562124; \
    awaiting independent non-author verification of the pinned PDF locator."
  scope := "Over any field F of characteristic p with p = 0 or max_i deg(T_i) < p, if \
    T₁, T₂, T₃ ∈ MvPolynomial (Fin n) F are nonzero with T₁ + T₂ + T₃ = 0, IsRelPrime T₁ T₂, and \
    0 < max_i deg(T_i), then any finite set S containing an associate of every prime factor of \
    T₁ * T₂ * T₃ satisfies max_i deg(T_i) + 1 ≤ ∑_{Q ∈ S} deg(Q). Generalizes Noah Snyder's \
    radical-quotient Wronskian proof of Mason's theorem (Snyder2000, pp. 93–94; historically \
    crediting Stothers1981 and Mason1984, paywalled/uninspected) to multivariate polynomials over \
    arbitrary fields. Uses the clean degree threshold p = 0 ∨ max_i deg(T_i) < p (ensuring \
    nonvanishing partial derivatives whenever 0 < max_i deg(T_i)) rather than the weaker \
    non-p-th-power hypothesis ∃ j, pderiv j T_i ≠ 0."
