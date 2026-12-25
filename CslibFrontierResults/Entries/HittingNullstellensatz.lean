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
  review := .agentReviewed
  reviewNote := "Independent agent source and statement audit by a fresh-context Claude Code \
    agent on 2026-12-24 at commit cd6591b061 (not human review). Checked \
    Cslib.Logic.PL.Hitting.exists_dual_decomposition and the definitions it uses (toPoly, \
    cubePoly, val, Vanishes, sparsity, l1, Free, Supp, PartialAssignment.support and Agrees, \
    Literal.toPolyAssignment) against Braulov–Filmus–Smal, Hitting is Nullstellensatz in \
    Disguise, arXiv:2612.37676v1 (22 Dec 2026, https://arxiv.org/abs/2612.37676v1): Section 3, \
    the definitions of succinct polynomials, valid assignments and sparsity, and Lemma 3.1 with \
    its proof (read in the HTML rendering https://arxiv.org/html/2612.37676v1, which has no page \
    numbers, through an automated fetch tool that returns paraphrases); the PDF, page numbers and \
    the Lean proofs were not inspected, and the remark that the construction is algorithmic is \
    not formalized."
  scope := "A table of coefficients P on partial assignments of the variables (a multilinear \
    polynomial in the twin variables x_v = X (v, true), x̄_v = X (v, false) with no monomial \
    containing both, Cslib.Logic.PL.Hitting.toPoly) supported on a finite set S of variables, \
    vanishing at every valid assignment x̄_v = 1 - x_v, x_v ∈ {0, 1}, and with every monomial of \
    degree at most d (any upper bound on the degree of P), satisfies \
    toPoly P = ∑_{k ∈ S} toPoly (Q k) * (x_k + x̄_k - 1) in MvPolynomial (Literal V) R for tables \
    Q k free of x_k and x̄_k and supported on S, with: total sparsity ∑ sparsity (Q k) ≤ σ^2 - σ \
    for the sparsity σ of P (the statement of the source says polynomial in σ and its proof \
    reaches σ^(log_{3/2} 2) - σ, so this exponent is weaker than the proof but is a polynomial); \
    every monomial of every Q k of degree at most 3 d / 2 (the statement of the source says O(d) \
    and its proof gives 3 d / 2); and every coefficient of every Q k at most ∑_c ν (P c) for \
    every real-valued additive group seminorm ν (AddGroupSeminorm R) at once (the multipliers do \
    not depend on ν), which covers the absolute value over ℤ and ℚ. The ring is any commutative \
    ring. The remark that the proof is algorithmic is not formalized."
