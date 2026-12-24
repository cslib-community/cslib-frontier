/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Decomposition

/-!
# Collected results: hitting refutations and Nullstellensatz refutations over twin variables
-/

register_result "hitting-dual-decomposition" where
  title := "Braulov–Filmus–Smal: a succinct polynomial vanishing at the valid assignments is a \
    sparse combination of the complementarity axioms"
  topic := "proof complexity"
  sources := [
    { paper := BraulovFilmusSmal2026,
      theorem := "Lemma 3.1",
      locator := "arXiv:2612.37676v1, Section 3" }
  ]
  theorems := [
    Cslib.Logic.PL.Hitting.exists_dual_decomposition
  ]
  review := .recorded
  scope := "A multilinear polynomial in the twin variables x_v = X (v, true), x̄_v = X (v, false) \
    with no monomial containing both x_v and x̄_v (a table of coefficients over cubes, with \
    polynomial Cslib.Logic.PL.Hitting.toPoly) that vanishes at every valid assignment \
    x̄_v = 1 - x_v is the sum over the variables v of multipliers times x_v + x̄_v - 1, with the \
    multipliers free of the variable v. The bounds are: total sparsity of the multipliers at \
    most σ^2 - σ for the sparsity σ of the polynomial (the statement of the source says \
    polynomial in σ and its proof reaches σ^(log_{3/2} 2) - σ, so this exponent is weaker than \
    the proof but is a polynomial), degree at most 3/2 times that of the polynomial, and every \
    coefficient of every multiplier at most the l1 norm of the coefficients of the polynomial, \
    in any additive seminorm (so one statement covers the absolute value over ℤ and ℚ). The \
    ring is any commutative ring; the construction is the source's induction on the number of \
    variables, with the pivot chosen as the sparsest of the three parts. The remark that the \
    proof is algorithmic is not formalized, and the source has no published version, so the \
    statement is checked against the arXiv v1 text of Section 3 only."
