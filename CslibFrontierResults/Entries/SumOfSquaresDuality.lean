/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Duality

/-!
# Collected results: Sum-of-squares and Positivstellensatz pseudo-expectation duality
-/

register_result "sos-psatz-duality" where
  title := "Converse pseudo-expectation duality for sum-of-squares and Positivstellensatz"
  topic := "proof complexity"
  sources := [
    { paper := BarakSteurer2016,
      theorem := "Theorem 8 (Archimedean +ε duality and f = -1 refutation duality)",
      locator := "sumofsquares.org lecture 'The sos algorithm over general domains' \
        (lec-definitions-general.pdf), Theorem 8, pp. 4–5" },
    { paper := AtseriasHakoniemi2019,
      theorem := "Theorem 19 and Lemmas 20–22 (order-unit / squared-variable-bound duality)",
      locator := "LIPIcs vol. 137, CCC 2019, Section 5, pp. 24:15–24:17" }
  ]
  theorems := [
    Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_of_orderUnit,
    Cslib.Logic.PL.SOS.Psatz.forall_pseudoExpectation_apply_nonneg_of_orderUnit,
    Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_of_sq_bounded,
    Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_of_ball,
    Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_of_box,
    Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_cnfIneqs_iff,
    Cslib.Logic.PL.SOS.exists_pseudoExpectation_iff_of_boolAxioms,
    Cslib.Logic.PL.SOS.exists_pseudoExpectation_iff_of_pmOne
  ]
  corollaries := [
    Cslib.Logic.PL.SOS.Psatz.exists_pseudoExpectation_iff_not_approx_refutable,
    Cslib.Logic.PL.SOS.Psatz.forall_pseudoExpectation_apply_nonneg_iff,
    Cslib.Logic.PL.SOS.exists_pseudoExpectation_iff_not_approx_refutable,
    Cslib.Logic.PL.SOS.forall_pseudoExpectation_apply_nonneg_iff,
    Cslib.Logic.PL.SOS.exists_pseudoExpectation_iff_of_sq_bounded,
    Cslib.Logic.PL.ParitySystem.exists_pseudoExpectation_toPolys_iff
  ]
  review := .recorded
  reviewNote := "Pending independent non-author source check on the split duality PR."
  scope := "Over ℝ in finitely many variables [Finite σ] (or [Fintype σ] for the explicit ball \
    constraint). General-domain closure duality \
    (exists_pseudoExpectation_iff_not_approx_refutable, \
    forall_pseudoExpectation_apply_nonneg_iff) generalizes the hyperplane-separation step of \
    Barak and Steurer Theorem 8 without assuming an Archimedean bound, characterizing feasibility \
    and nonnegativity via the coefficient-wise closure of SOS.Psatz.cone I E d. Under a degree-≤ d \
    order unit for SOS.Psatz.cone I E d in a subspace W ≤ restrictTotalDegree σ ℝ d, closure \
    drops completely: exists_pseudoExpectation_iff_of_orderUnit gives exact refutation duality \
    (case f = -1) and forall_pseudoExpectation_apply_nonneg_of_orderUnit gives unconditional +ε \
    certifiability (without requiring a feasibility hypothesis). Concrete instantiations cover \
    box/CNF constraints in every degree, Archimedean squared-variable and ball bounds (assuming \
    Even d or even-degree inequality constraints), and equations-only SOS systems in every degree \
    including {0, 1}^n Boolean axioms, {±1}^n hypercube axioms, and ParitySystem.toPolys ℝ. For \
    the {0, 1}^n and {±1}^n hypercubes, the exact SOS theorems cover the refutation case (f = -1) \
    rather than exact ε = 0 nonnegativity duality for arbitrary polynomials f (Barak–Steurer \
    lecture 'Mathematical definitions', Theorem 19, p. 7)."
