/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.DirectSum
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Perimeter

/-! # The spectrum of matrix multiplication -/

register_result "matrix-multiplication-rank-exponent" where
  title := "The exponent of matrix multiplication equals its rank exponent"
  topic := "algebraic complexity"
  sources := [
    { paper := BurgisserClausenShokrollahi1997, theorem := "Proposition (15.1)",
      locator := "Chapter 15, §15.1, p. 376, DOI 10.1007/978-3-662-03338-8_15" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_eq_rankExponent]
  review := .agentReviewed
  reviewNote := "Independent reviewer reviewer-codex-edemaine verified the source and model \
    in #9136 at e0ec5226d9 on 2026-11-28. The statement and both definitions are unchanged."
  scope := "The source uses division-free formal operations over fields and the asymptotic \
    rank bound. Lean counts all circuit gates, including constants, over any nontrivial \
    commutative ring. It takes the rank infimum over one square format of size at least two. \
    The proof uses block recursion in one direction and extracts rank from formal circuits \
    in arbitrarily large formats in the other."

register_result "matrix-multiplication-maximum-perimeter" where
  title := "The maximum perimeter of an additive spectral point is the square exponent"
  topic := "algebraic complexity"
  sources := [
    { paper := AlmanLi2026, theorem := "Proposition 9 (maximum clause)",
      locator := "CCC 2026, LIPIcs 383, p. 36:10, Definition 8 and Proposition 9" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.isGreatest_perimeter]
  review := .agentReviewed
  reviewNote := "Independent Codex agents coverage and proofaudit checked the statement against \
    the published CCC 2026 text (doi 10.4230/LIPIcs.CCC.2026.36) on 2026-12-14."
  scope := "Over every field. The three coordinates are the binary wire exponents of an \
    additive point of the restriction semiring. Frontier uses formal division-free circuits, \
    whose exponent agrees with the rank exponent. Only the maximum clause is registered."

register_result "matrix-multiplication-asymptotic-sum" where
  title := "Schönhage’s asymptotic sum inequality for matrix products"
  topic := "algebraic complexity"
  sources := [
    { paper := AlmanLi2026, theorem := "Theorems 2 and 43",
      locator := "CCC 2026, LIPIcs 383, introduction and Appendix A, pp. 36:33–36:34" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_le_three_mul_of_borderCoveredBy]
  corollaries := [
    Cslib.Circuits.Arithmetic.MatrixMultiplication.sum_volume_rpow_pow_le_of_borderCoveredBy,
    Cslib.Circuits.Arithmetic.MatrixMultiplication.sum_volume_rpow_pow_le_of_restriction
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent proofaudit checked the definitions, exponent direction \
    and degeneration convention against the published CCC 2026 text (doi \
    10.4230/LIPIcs.CCC.2026.36), §3.1 and Appendix A, on 2026-12-14."
  scope := "Over any field, for positive dimensions with some volume greater than one, as in \
    Theorem 2. Any trial exponent whose volume sum reaches the rank bound suffices. Equality \
    gives the source conclusion. Lean uses polynomial local maps of arbitrary order followed \
    by restriction. The comparison with the rational maps of §3.1 by clearing poles and \
    truncation is explained in manual/sources.md. The exponent counts division-free gates."
