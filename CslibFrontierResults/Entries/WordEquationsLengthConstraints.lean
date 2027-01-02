/-
Copyright (c) 2027 Anthropic, PBC, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.WordEquations.Undecidable

/-! # Collected results: word equations with linear length constraints define polynomial zeros -/

register_result "word-equations-length-constraints-polynomial-zeros" where
  title := "From a polynomial one can compute a strictly regular word equation with length \
    constraints whose lengths range over exactly its zeros"
  topic := "computability"
  sources := [
    { paper := AnthropicCryptoNotes2026WordEquations,
      theorem := "Theorem 1.2",
      locator := "note 000192 at crypto-notes commit a9d52cd52, tex/intro.tex (§1, Theorem 1.2, \
        label thm:lengths); proved in tex/equations.tex (§6, proof of Theorem 1.2)" }
  ]
  theorems := [Cslib.WordEquations.exists_reduction]
  corollaries := [Cslib.WordEquations.hasNatZero_manyOneReducible_satisfiable]
  review := .recorded
  scope := "SOURCE: for an alphabet with at least two letters, from a polynomial f in d unknowns \
    with integer coefficients one can compute a regular word equation, finitely many length \
    constraints and variables X_1, …, X_d of the equation whose length vectors over all \
    solutions satisfying the constraints are exactly the zeros of f in ℕ^d. LEAN: \
    exists_reduction gives, for every alphabet α with Nontrivial α and Primcodable α, a \
    Computable map from polynomials (IntPolynomial, a list of terms c · ∏ x_i) to single \
    constrained equations that are strictly regular (every variable of the equation or the \
    constraints occurs exactly once on each side), with the unknown x_i the length of X_{2i} \
    rather than X_i, and (∃ σ, σ solves it ∧ ∀ i, |σ (2i)| = x i) ↔ p.eval x = 0 for every \
    x : ℕ → ℕ. COROLLARIES: Hilbert's tenth problem many-one reduces to satisfiability of \
    strictly regular constrained equations. NOT COVERED: Theorem 1.1, which needs the theorem of \
    Davis, Putnam, Robinson and Matiyasevich (not formalized); it is proved only as the step \
    not_decidableOnRegular_of_not_computablePred_hasNatZero, assuming \
    ¬ComputablePred IntPolynomial.HasNatZero. Also not covered: the consequences \
    for recursively enumerable sets, one fixed equation, equal-length systems and one letter, and \
    the paper's remarks on the number and order of variables."
