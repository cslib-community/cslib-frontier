/-
Copyright (c) 2026 Michael Amir, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Alexey Cherepanov
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal

/-! # Order-polymorphic monotone real circuit lower bounds on Clique vs. Coloring -/

register_result "monotone-real-clique-coloring-lower-bound" where
  title := "Pudlák's exponential lower bound for order-polymorphic monotone real circuits"
  topic := "proof complexity"
  sources := [
    { paper := Pudlak1997,
      theorem := "Section 4 Definition 1 and Section 5 Theorem 6",
      locator := "Author manuscript interpol.ps (11.6.96, SHA-256 0e2217b2 / PDF 77af69c2), \
        Sec. 4 Def. 1 (p. 9) and Sec. 5 Thm. 6 (pp. 11–16)" }
  ]
  theorems := [
    Cslib.Logic.PL.CuttingPlanes.monRealDAG_clique_coloring_exp_lb,
    Cslib.Logic.PL.CuttingPlanes.monRealDAG_clique_coloring_log_lb,
    Cslib.Logic.PL.CuttingPlanes.not_exists_polynomiallyBounded_monRealDAG_cliqueColoring
  ]
  corollaries := [
    Cslib.Logic.PL.CuttingPlanes.monRealDAG_stepApprox_dichotomy,
    Cslib.Logic.PL.CuttingPlanes.MonRealDAG.binCount_le_size
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-c against \
    Pudlák's official author manuscript interpol.ps (11.6.96, SHA-256 0e2217b2 / PDF \
    77af69c2, Sec. 4 Def. 1 p. 9 and Sec. 5 Thm. 6 pp. 11–16); paywalled JSL 62(3):981–998 \
    and historical background references Razborov1985 and ErdosRado1960 unverified; \
    not human review."
  scope := "Order-polymorphic monotone DAGs (MonRealDAG (edgeCount n) V) over any \
    [LinearOrder V] with arbitrary monotone unary and coordinatewise-monotone binary gates, \
    counting only binary gates in D.binCount (≤ D.size); formalizes Pudlák's Def. 1 and \
    Sec. 5 remark that ℝ serves purely as a totally ordered domain. Separation is stated \
    relative to a threshold τ : V (τ ≤ D.eval x on cliques vs. ¬ τ ≤ D.eval x on \
    (k - 1)-colorable graphs; the proof evaluates the negative side only on complete \
    (k - 1)-partite graphs ofColoring col). Whereas Pudlák's Theorem 6 uses Alon–Boppana \
    closure to achieve 2^{Ω((n / log n)^{1/3})} for all large n at m = ⌊(1/8)(n / log n)^{2/3}⌋, \
    monRealDAG_clique_coloring_exp_lb uses Erdős–Rado sunflower bounds along the explicit \
    schedule rpR t = 2^t, rpK t = 4 * (rpR t)^2 + 1, rpN t = Θ((rpR t)^8 (log rpR t)^2) \
    (t ≥ 1) to prove 2 ^ (2 * rpR t) ≤ D.binCount (2^{Ω((n / log^2 n)^{1/8})} along rpN t), \
    yielding superpolynomial separation \
    (not_exists_polynomiallyBounded_monRealDAG_cliqueColoring). \
    monRealDAG_clique_coloring_log_lb proves 2 ^ (m ^ 3) ≤ D.binCount at k = 4 * m ^ 2 + 1, \
    n = 2 ^ k (m ≥ 11). Cutting planes feasible interpolation (Thm. 4) and cutting planes \
    proof lower bounds (Cor. 7) are not formalized in this module."
