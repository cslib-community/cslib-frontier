/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Polynomial.DescartesWronskianSPS

/-!
# Collected results: Wronskian–Rolle real-root bounds for sparse polynomial combinations
-/

register_result "kpt-wronskian-real-root-bound" where
  title := "Wronskian–Rolle bound on positive real roots of polynomial linear combinations"
  topic := "algebraic complexity"
  sources := [
    { paper := KoiranPortierTavenas2015,
      theorem := "Theorem 8 (eq. (2))",
      locator := "arXiv:1205.1015v3, Section 2, pp. 5-6" }
  ]
  theorems := [
    Polynomial.SPS.posRootsCard_linearComb_le_of_wronskian,
    Polynomial.SPS.posRootsCard_linearComb_le_of_linearIndependent
  ]
  corollaries := [
    Polynomial.SPS.polyWronskian_ne_zero,
    Polynomial.SPS.prefixWronskian_ne_zero
  ]
  review := .recorded
  scope := "For real polynomials f : Fin k → ℝ[X] with nonvanishing prefix Wronskians (or \
    ℝ-linear independence) and any nonzero coefficient vector c : Fin k → ℝ, the number of \
    distinct positive real roots of ∑ i, c i • f i is at most \
    (k - 1) + k * ∑ j, posRootsCard (prefixWronskian f j), matching Theorem 8 eq. (2) of \
    Koiran–Portier–Tavenas (arXiv:1205.1015v3, pp. 5-6) specialized to real polynomials on \
    (0, ∞). The sharper Theorem 9 bound and analytic-function generality are not formalized here."

register_result "kpt-bounded-distinct-sparse-factors" where
  title := "Coarser distinct-root step toward bounded distinct sparse factor bounds"
  topic := "algebraic complexity"
  sources := [
    { paper := KoiranPortierTavenas2015,
      theorem := "Theorem 8 route (coarser distinct-root analogue of Theorem 12)",
      locator := "arXiv:1205.1015v3, Section 3.2, p. 8" }
  ]
  theorems := [
    Polynomial.SPS.posRootsCard_le_of_boundedDistinctSparseFactors,
    Polynomial.SPS.realRoots_le_of_boundedDistinctSparseFactors
  ]
  review := .recorded
  scope := "For any nonzero real polynomial ∑ i : Fin k, c i • ∏ j : Fin m, g j ^ e i j where \
    each distinct base factor g j has at most t nonzero terms (with Koiran 2011 motivation), \
    bounds distinct positive roots by boundedFactorPosBound k m t and all distinct real roots \
    (roots.toFinset.card, rather than roots counted with multiplicity) by \
    boundedFactorRealBound k m t (polynomial in t for fixed k, m, independent of the exponents \
    e i j). Proved via the Theorem 8 Wronskian bound rather than Theorem 9, so the explicit \
    exponent in t is coarser than Theorem 12."
