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
  title := "Sunflower-based 2^{Ω((n / log² n)^{1/8})} lower bound for order-polymorphic \
    monotone real circuits"
  topic := "proof complexity"
  sources := [
    { paper := Pudlak1997,
      theorem := "Section 4 Definition 1 (model; weaker sunflower bound in place of Section 5 \
        Theorem 6)",
      locator := "Author manuscript interpol.ps (11.6.96, SHA-256 0e2217b2 / PDF 77af69c2), \
        Sec. 4 Def. 1 (p. 9)" }
  ]
  theorems := [
    Cslib.Logic.PL.CuttingPlanes.monRealDAG_clique_coloring_exp_lb,
    Cslib.Logic.PL.CuttingPlanes.monRealDAG_clique_coloring_exp_lb_of_le,
    Cslib.Logic.PL.CuttingPlanes.monRealDAG_clique_coloring_log_lb,
    Cslib.Logic.PL.CuttingPlanes.eventually_lt_binCount_monRealDAG_cliqueColoring,
    Cslib.Logic.PL.CuttingPlanes.not_exists_polynomiallyBounded_monRealDAG_cliqueColoring
  ]
  corollaries := [
    Cslib.Logic.PL.CuttingPlanes.monRealDAG_stepApprox_dichotomy,
    Cslib.Logic.PL.CuttingPlanes.MonRealDAG.binCount_le_size
  ]
  review := .recorded
  reviewNote := "Demoted from .agentReviewed to .recorded: the formalized lower bound uses \
    Erdős–Rado sunflower step-function approximation to prove 2^{Ω((n / log² n)^{1/8})} for all \
    n ≥ rpN 1 (and 2^{m^3} at k = 4 m^2 + 1, n = 2^k), rather than Pudlák's Section 5 Theorem 6 \
    Alon–Boppana closure bound 2^{Ω((n / log n)^{1/3})}. Only Pudlák's Section 4 Definition 1 \
    model (interpol.ps, 11.6.96, SHA-256 0e2217b2 / PDF 77af69c2, p. 9) matches the cited source \
    verbatim; paywalled JSL 62(3):981–998 and background references Razborov1985 and \
    ErdosRado1960 are unverified."
  scope := "Order-polymorphic monotone DAGs (MonRealDAG (edgeCount n) V) over any \
    [LinearOrder V] with arbitrary monotone unary and coordinatewise-monotone binary gates, \
    counting only binary gates in D.binCount (≤ D.size); formalizes Pudlák's Section 4 \
    Definition 1 and Section 5 remark that ℝ serves purely as a totally ordered domain. \
    Separation is stated relative to a threshold τ : V (τ ≤ D.eval x on cliques vs. \
    ¬ τ ≤ D.eval x on (k - 1)-colorable graphs; the proof evaluates the negative side only on \
    complete (k - 1)-partite graphs ofColoring col). Using Erdős–Rado sunflower step-function \
    approximation (rather than Alon–Boppana closure), monRealDAG_clique_coloring_exp_lb proves \
    2 ^ (2 * rpR t) ≤ D.binCount along rpR t = 2^t, rpK t = 4 * (rpR t)^2 + 1, \
    rpN t = Θ((rpR t)^8 (log rpR t)^2) (t ≥ 1), and monRealDAG_clique_coloring_exp_lb_of_le \
    extends this to every vertex count n ≥ rpN 1 at rpK (rpT n) with \
    n < 737280 * (Nat.log 2 n + 2) ^ 2 * rpR (rpT n) ^ 8, giving 2^{Ω((n / log² n)^{1/8})} for \
    all sufficiently large n (weaker in exponent than Pudlák's Section 5 Theorem 6 bound \
    2^{Ω((n / log n)^{1/3})}, which is not formalized). \
    eventually_lt_binCount_monRealDAG_cliqueColoring rules out every PolynomiallyBounded upper \
    bound for all sufficiently large n (specializing to \
    not_exists_polynomiallyBounded_monRealDAG_cliqueColoring along rpN t), and \
    monRealDAG_clique_coloring_log_lb proves 2 ^ (m ^ 3) ≤ D.binCount at k = 4 * m ^ 2 + 1, \
    n = 2 ^ k (m ≥ 11). Cutting planes feasible interpolation (Thm. 4) and cutting planes \
    proof lower bounds (Cor. 7) are not formalized in this module."
