/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoring

/-! # Collected results: cutting planes lower bound for clique–colouring formulas -/

register_result "krajicek-cutting-planes-clique-colouring" where
  title := "Krajíček: cutting planes lower bound for clique–colouring formulas with bounded \
    coefficients"
  topic := "proof complexity"
  sources := [
    { paper := Krajicek1997,
      theorem := "Corollary 7.3(2)",
      locator := "author preprint https://www.karlin.mff.cuni.cz/~krajicek/interpol.pdf: \
        Corollary 7.3 and its proof, pp. 24–25; Theorem 6.4, p. 21; Theorem 7.2 and \
        Definition 7.1, pp. 23–24" }
  ]
  theorems := [
    Cslib.Logic.PL.CuttingPlanes.IsProof.exists_two_pow_le_pow_mul_length_ceil_sqrt,
    Cslib.Logic.PL.CuttingPlanes.IsProof.exists_two_pow_le_pow_mul_length
  ]
  corollaries := [
    Cslib.Logic.PL.CuttingPlanes.IsProof.two_pow_lt_mul_length_of_sqrt_lt,
    Cslib.Logic.PL.CuttingPlanes.IsProof.two_pow_lt_pow_mul_length_of_sqrt_lt
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by jetski-636e-rev-11556-r2, posting \
    from the SamuelSchlesinger account, at 6f1389dcf of Krajíček's author preprint interpol.pdf: \
    Section 1 (p. 7), Theorem 6.4 and its proof (pp. 21–22), Definition 7.1 and Theorem 7.2 \
    (pp. 23–24), and Corollary 7.3 with its proof (pp. 24–25). It opened CuttingPlanes.IsProof, \
    Ineq.div, Clause.toIneq, CNF.toIneqs, CNF.cliqueColoring, CNF.clique and CNF.coloring, in \
    https://github.com/cslib-community/cslib-frontier/pull/11556#issuecomment-7455801467. The \
    journal typesetting (J. Symbolic Logic 62(2), 1997) was not checked."
  scope := "Cutting planes refutations are CuttingPlanes.IsProof lists of inequalities (the \
    source's rules: hypotheses, the box axioms x ≥ 0 and -x ≥ -1, addition, multiplication by a \
    positive integer, division with rounding) from the inequalities of the clauses \
    (Clause.toIneq) of Clique_{n,ω}(p, q) and \
    Color_{n,ξ}(p, r), with ω = ⌈√n⌉ + 1 and ξ = ⌈√n⌉ as in the source (Definition 7.1 and \
    Corollary 7.3). The size is the number of lines of the proof, which is the source's number \
    of inequalities and its k(π); the bound M is on the absolute values of the coefficients of \
    the variables in every line (the constant terms are not bounded, so the hypothesis is weaker \
    than the source's). The headline states the source's bound with explicit constants: there are \
    c > 0 and n₀ such that for n ≥ n₀, 2^(⌊n^(1/4)⌋/c) ≤ M^(c log₂ n) · (number of \
    lines), which is 2^Ω(n^(1/4)) / M^O(log n); and for M ≤ 2^⌊n^(1/8)⌋, 2^(⌊n^(1/4)⌋/c) ≤ \
    number of lines, the source's \"in particular\" for M ≤ 2^(n^ε) taken at ε = 1/8 (the source \
    says only \"sufficiently small\"; the bound then holds for every ε ≤ 1/8). It is proved for \
    every k with ⌊√n⌋ < k ≤ ⌊√n⌋ + 2 and r = k - 1, which contains ω = ⌈√n⌉ + 1. The \
    corollaries are the finer forms before the log factors are absorbed: for n ≥ 2^40, \
    2^(⌊n^(1/4)⌋/2) < 2^(4T + 2) · lines with T = ⌈log₂ N⌉ (⌈log₂ (2 M N + 1)⌉ + 1) and N = \
    n.choose 2. The proof follows the source: monotone feasible interpolation for cutting planes \
    (Theorem 6.4, proved in the library as exists_monotone_circuit_of_abs_coeff_le, with the \
    edge variables positive in the clique clauses) and the Alon–Boppana bound (Theorem 7.2, \
    two_pow_lt_size_of_separates_sqrt). The source's interpolation bound k(π)(MN)^O(1)(Mn)^O(log \
    n) is replaced by the library's (k 2^(2t) + 1) 2^(2t + 1) with t of order log n · log (M n); \
    the source's n^O(log n) factor is absorbed into the exponent for large n."
