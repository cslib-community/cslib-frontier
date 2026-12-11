/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SizeDegree

/-!
# Collected results: Single-variable affine Positivstellensatz size–degree tradeoff
-/

register_result "sos-psatz-single-var-size-degree" where
  title := "Single-variable affine Positivstellensatz size–degree tradeoff and exponential \
    monomial-size lower bounds on 3-XOR and expander Tseitin CNFs"
  topic := "proof complexity"
  sources := [
    { paper := AtseriasHakoniemi2019,
      theorem := "Theorem 1, Corollary 2, Corollary 11, and Corollary 14 (specialized to single \
        0/1 variables, affine inequalities, and unrestricted output product-width)",
      locator := "LIPIcs vol. 137, CCC 2019, Theorem 1 (p. 24:6), Corollary 2 (p. 24:7), \
        Corollary 11 (p. 24:12), and Corollary 14 (p. 24:13)" },
    { paper := Schoenebeck2008,
      theorem := "Linear Lasserre/SoS degree lower bound for 3-XOR",
      locator := "FOCS 2008, pp. 593–602 (composed through SumOfSquares.ThreeXORSeparation)" },
    { paper := Grigoriev2001,
      theorem := "Linear Positivstellensatz degree lower bound for expander Tseitin formulas",
      locator := "Theoretical Computer Science 259(1–2), 2001, pp. 613–622 (composed through \
        SumOfSquares.Tseitin)" }
  ]
  theorems := [
    Cslib.Logic.PL.SOS.Psatz.exists_refutableInDegree_le_of_refutableInMonomialSize,
    Cslib.Logic.PL.SOS.Psatz.exp_le_of_refutableInMonomialSize,
    Cslib.Logic.PL.exists_threeXOR_psatz_exp_size_and_pc_separation,
    Cslib.Logic.PL.Tseitin.exp_edgeExpansion_le_of_psatz_refutableInMonomialSize,
    Cslib.Logic.PL.CNF.exists_forall_psatz_refutableInMonomialSize_exp_le
  ]
  corollaries := [
    Cslib.Logic.PL.SOS.Psatz.exists_cnf_refutableInDegree_le_of_refutableInMonomialSize,
    Cslib.Logic.PL.SOS.Psatz.exp_le_of_cnf_refutableInMonomialSize
  ]
  review := .recorded
  reviewNote := "Pending independent non-author source check on the split size-degree PR."
  scope := "Primal, Hahn–Banach-free size–degree tradeoff over every strictly ordered field R \
    (including ℚ and ℝ), with three material scope differences relative to Atserias and Hakoniemi \
    (CCC 2019, Theorem 1 and Corollaries 2, 11, 14): (1) uses single 0/1 variables V modulo \
    X v ^ 2 - X v and boxIneqs V R rather than twin variables {x_i, xbar_i} modulo \
    {x_i^2 - x_i, xbar_i^2 - xbar_i, x_i + xbar_i - 1}, so the monomial-size lower bounds are \
    strictly weaker than twin-variable bounds; (2) assumes affine inequalities \
    (∀ f ∈ I₀, f.totalDegree ≤ 1) and booleanAxioms V R only (no degree->1 inequalities or \
    non-Boolean equations); (3) outputs an unrestricted-width SOS.Psatz.RefutableInDegree without \
    preserving the k-factor / product-width bound, so exp_le_of_refutableInMonomialSize requires \
    a degree lower bound against all Positivstellensatz refutations. The full twin-variable, \
    general-degree, product-width-preserving form of Theorem 1 remains open. For 3-XOR and \
    expander Tseitin CNFs, the explicit exponents n / 2^102 and n / (1920 * 10^14) exceed 2 once \
    n ≥ 2^102 * ln 2 and n ≥ 1920 * 10^14 * ln 2, respectively."
