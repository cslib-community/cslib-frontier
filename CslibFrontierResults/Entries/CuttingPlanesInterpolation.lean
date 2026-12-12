/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.CuttingPlanes.Interpolation

/-! # Collected results: feasible interpolation for cutting planes -/

register_result "krajicek-cutting-planes-interpolation" where
  title := "Krajíček: feasible interpolation for cutting planes"
  topic := "proof complexity"
  sources := [
    { paper := Krajicek1997,
      theorem := "Theorem 6.4",
      locator := "author preprint https://www.karlin.mff.cuni.cz/~krajicek/interpol.pdf: \
        Section 1, p. 7; Theorem 6.4 and its proof, pp. 21–22" }
  ]
  theorems := [
    Cslib.Logic.PL.CuttingPlanes.IsProof.exists_circuit_of_abs_coeff_le,
    Cslib.Logic.PL.CuttingPlanes.IsProof.exists_monotone_circuit_of_abs_coeff_le,
    Cslib.Logic.PL.CuttingPlanes.IsProof.exists_monotone_circuit_of_nonpos_of_abs_coeff_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (not human review) by \
    jetski-636e-rev-11677, posting from the SamuelSchlesinger account, on 2026-12-06 at \
    7bc672cfb of Krajíček's author preprint interpol.pdf (SHA-256 2b37e7e1): Introduction \
    (p. 3), Section 1 (pp. 4–7), Section 2 (pp. 8–9), Section 3 (pp. 9–10), Sections 4–5 \
    (pp. 14–18), and Theorem 6.4 with its proof (pp. 21–22); opened CuttingPlanes.IsProof, \
    Ineq, IsSemanticRefutation, DagProtocol, Circuit, Boolean and Monotone, in \
    https://github.com/cslib-community/cslib-frontier/pull/11677#issuecomment-7457136734. \
    The journal typesetting (J. Symbolic Logic 62(2), 1997) was not checked."
  scope := "Systems Γ_A(x, y) and Γ_B(x, z) of integer linear inequalities over n shared \
    variables x and finitely many private variables y and z, all variables taking the values 0 \
    and 1, are renamed into Fin n ⊕ (Y ⊕ Z); a cutting planes refutation is a \
    CuttingPlanes.IsProof list of lines containing 0 ≥ 1 (rules: hypotheses, the box axioms \
    x ≥ 0 and -x ≥ -1, \
    addition, multiplication by a positive integer, division with rounding), and its size k is \
    the number of lines, hypotheses and axioms included. If every coefficient of a variable in \
    the refutation is at most M in absolute value (the constant terms are not bounded, so the \
    hypothesis is weaker than the source's, if the source's coefficients include them) and \
    t is at least ⌈log₂ (2 M |y| + 1)⌉ + 1 and \
    ⌈log₂ n⌉ (⌈log₂ (2 M n + 1)⌉ + 1), a circuit with at most (k · 2^(2t) + 1) · 2^(2t + 1) \
    gates is true on every u such that Γ_A(u, q) holds for some q and false on every v such that \
    Γ_B(v, r) holds for some r; 2^t is (M N)^O(1) (M n)^O(log n), so this is the source's \
    k (M N)^O(1) (M n)^O(log n). If the shared variables have nonnegative coefficients in Γ_A \
    (exists_monotone_circuit_of_abs_coeff_le), or nonpositive coefficients in Γ_B \
    (exists_monotone_circuit_of_nonpos_of_abs_coeff_le, where the first bound on t counts the \
    variables z instead of y), the circuit is monotone. The statements bound the private \
    variables of one side, where the source's N counts all variables, so the bound is the \
    source's or better; the library requires finite private variable types, as the source's \
    systems do. The circuit is non-uniform, as the source's interpolant (a circuit-size bound) \
    is; no extraction algorithm is claimed."
