/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PropertyTesting.BoundedDegree.BogdanovObataTrevisan

/-!
# Collected results: Bogdanov–Obata–Trevisan bounded-degree property-testing lower bounds
-/

register_result "bot-bounded-degree-3lin-3cnf-testing-lower-bound" where
  title := "Linear adaptive query lower bounds for bounded-degree 3-LIN₂ and 3-CNF testing"
  topic := "property testing"
  sources := [
    { paper := BogdanovObataTrevisan2002, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.PropertyTesting.BoundedDegree.bot_threeLin_adaptive_lower,
    Cslib.PropertyTesting.BoundedDegree.bot_threeCNF_adaptive_lower
  ]
  corollaries := [
    Cslib.PropertyTesting.BoundedDegree.linearIndependent_and_solutions_of_leftExpander,
    Cslib.PropertyTesting.BoundedDegree.incidence_gauge_indistinguishable,
    Cslib.PropertyTesting.BoundedDegree.exists_boundedDegree_expander_unsat
  ]
  review := .recorded
  scope := "Adaptive two-sided testers modeled as finite weighted families over any strictly \
    ordered commutative ring K (strictly free of Real/Complex imports) for all n ≥ 2 ^ 41: \
    bot_threeLin_adaptive_lower queries an equation-RHS oracle DecisionTree (Fin m) Bool on \
    bounded-degree 3-LIN₂ instances (variable occurrence ≤ 12), bot_threeCNF_adaptive_lower \
    queries a clause-index oracle QueryDecisionTree (Fin φ_far.length) \
    (Fin 3 → Logic.PL.Literal (Fin n)) Bool on exact 3-CNF instances (variable occurrence ≤ 48), \
    and variable-port incidence-list indistinguishability is proved separately in \
    incidence_gauge_indistinguishable. Establishes an Ω(n) (explicitly n / 2 ^ 40) adaptive \
    query lower bound distinguishing satisfiable instances from instances with ≥ 1/10 (3-LIN₂) \
    or ≥ 1/40 (3-CNF) unsatisfiable fraction. Covers the 3-LIN₂ and 3-CNF stages; the final \
    gadget reduction to bounded-degree 3-colorability remains open. Paper-level citation only; \
    awaits independent statement-to-source check."
