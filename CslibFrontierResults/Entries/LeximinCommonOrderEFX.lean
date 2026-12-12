/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.FairDivision.Indivisible.LeximinAndCommonOrderEFX

/-!
# Collected results: Plaut–Roughgarden `Leximin++`, `EFX + PO`, and common-order `EFX`
-/

open Cslib.GameTheory.FairDivision.Indivisible in
register_result "plaut-roughgarden-leximinpp-identical-efx" where
  title := "Leximin++ yields a complete EFX allocation for identical monotone valuations"
  topic := "algorithmic game theory"
  sources := [
    { paper := PlautRoughgarden2020,
      theorem := "Theorem 4.2",
      locator := "§4.2, Algorithm 1 & Theorem 4.2, pp. 16–17 (arXiv:1707.04769v3)" }
  ]
  theorems := [
    isLeximinPPMax_leximinPPAllocate,
    IsLeximinPPMax.isEFX
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against arXiv:1707.04769v3 PDF (SHA-256 f67cd876, §4.2 Algorithm 1 & \
    Theorem 4.2 pp. 16–17; paywalled SIDMA 2020 PDF not inspected) and Lean declarations \
    isLeximinPPMax_leximinPPAllocate and IsLeximinPPMax.isEFX."
  scope := "Arbitrary linear order [LinearOrder R] (generalizing normalized ℝ≥0 valuations \
    without requiring v ∅ = 0) and any monotone valuation v : Finset (Fin m) → R allowing zero \
    marginals. Strong EFX (EFX₀, Definition 2.3, p. 7) is proved for every IsLeximinPPMax \
    allocation, with computable existence via leximinPPAllocate under [NeZero n]. Rather than \
    breaking value ties by agent index as in Algorithm 1, leximinPPSort sorts \
    (v (A.bundle i), (A.bundle i).card) ascending in R ×ₗ ℕ, giving an agent-order-invariant \
    comparison with the same EFX guarantee."

open Cslib.GameTheory.FairDivision.Indivisible in
register_result "plaut-roughgarden-leximin-strict-efx-po" where
  title := "Plain leximin yields EFX and PO for identical strictly monotone valuations"
  topic := "algorithmic game theory"
  sources := [
    { paper := PlautRoughgarden2020,
      theorem := "Theorem 5.4",
      locator := "§5.1.1, Theorem 5.4, p. 20 (arXiv:1707.04769v3; §5.1, p. 19)" }
  ]
  theorems := [
    exists_isLeximinValMax,
    IsLeximinValMax.isEFX_and_isParetoOptimal
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against arXiv:1707.04769v3 PDF (SHA-256 f67cd876, §5.1.1 Theorem 5.4 p. 20; \
    paywalled SIDMA 2020 PDF not inspected) and Lean declarations exists_isLeximinValMax and \
    IsLeximinValMax.isEFX_and_isParetoOptimal."
  scope := "Arbitrary linear order [LinearOrder R] and identical strictly monotone bundle \
    valuation v : Finset (Fin m) → R (StrictMono v, matching nonzero marginal utility in §5.1, \
    p. 19). exists_isLeximinValMax supplies a nonvacuous complete leximin maximizer whenever \
    [NeZero n] (for n = 0, m > 0 no complete allocation exists), and \
    IsLeximinValMax.isEFX_and_isParetoOptimal proves every such maximizer satisfies strong EFX \
    (EFX₀, Definition 2.3, p. 7) and complete-allocation Pareto optimality (Definition 2.4, p. 7)."

open Cslib.GameTheory.FairDivision.Indivisible in
register_result "plaut-roughgarden-zero-marginal-efx-po-impossibility" where
  title := "Zero-marginal additive valuation admitting no allocation that is both EFX and PO"
  topic := "algorithmic game theory"
  sources := [
    { paper := PlautRoughgarden2020,
      theorem := "Theorem 5.1",
      locator := "§5, Theorem 5.1, pp. 18–19 (arXiv:1707.04769v3)" }
  ]
  theorems := [
    exists_additive_forall_not_isEFX_and_isParetoOptimal
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against arXiv:1707.04769v3 PDF (SHA-256 f67cd876, §5 Theorem 5.1 \
    pp. 18–19; paywalled SIDMA 2020 PDF not inspected) and Lean declaration \
    exists_additive_forall_not_isEFX_and_isParetoOptimal."
  scope := "Concrete 2-agent, 3-good nonnegative additive instance ![![2, 1, 0], ![2, 0, 1]] over \
    ℕ under strong EFX (EFX₀, Definition 2.3, p. 7, quantifying over zero-marginal goods) and \
    complete-allocation Pareto optimality (Definition 2.4, p. 7)."

open Cslib.GameTheory.FairDivision.Indivisible in
register_result "plaut-roughgarden-two-agent-cut-and-choose-efx" where
  title := "Cut-and-choose EFX allocation for two agents with distinct general monotone valuations"
  topic := "algorithmic game theory"
  sources := [
    { paper := PlautRoughgarden2020,
      theorem := "Theorem 4.3",
      locator := "§4.2, Algorithm 2 & Theorem 4.3, pp. 17–18 (arXiv:1707.04769v3)" }
  ]
  theorems := [
    MonotoneValuation.isComplete_and_isEFX_twoAgentEFX
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against arXiv:1707.04769v3 PDF (SHA-256 f67cd876, §4.2 Algorithm 2 & \
    Theorem 4.3 pp. 17–18; paywalled SIDMA 2020 PDF not inspected) and Lean declaration \
    MonotoneValuation.isComplete_and_isEFX_twoAgentEFX."
  scope := "Two agents with distinct general monotone valuations over any [LinearOrder R] (without \
    requiring normalization v ∅ = 0 or real codomain). Computable MonotoneValuation.twoAgentEFX \
    partitions via leximinPPAllocate 2 (V.val 0) and gives agent 1 her preferred bundle, yielding \
    completeness, strong EFX (EFX₀), and exact envy-freeness for agent 1."

open Cslib.GameTheory.FairDivision.Indivisible in
register_result "plaut-roughgarden-common-order-additive-efx" where
  title := "Sorted envy-cycle elimination yields EFX for identical-ranking additive valuations"
  topic := "algorithmic game theory"
  sources := [
    { paper := PlautRoughgarden2020,
      theorem := "Theorem B.1",
      locator := "Appendix B, Algorithm 4 & Theorem B.1, p. 30 (arXiv:1707.04769v3)" }
  ]
  theorems := [
    AdditiveValuation.isComplete_and_isEFX_sortedEnvyCycleAllocate
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against arXiv:1707.04769v3 PDF (SHA-256 f67cd876, Appendix B Algorithm 4 & \
    Theorem B.1 p. 30; paywalled SIDMA 2020 PDF not inspected) and Lean declaration \
    AdditiveValuation.isComplete_and_isEFX_sortedEnvyCycleAllocate."
  scope := "Any n > 0 agents and m goods with nonnegative additive valuations over \
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R] sharing a common descending good \
    ranking σ : Equiv.Perm (Fin m) (HasCommonGoodOrder). Proves completeness and strong EFX \
    (EFX₀) for executable sortedEnvyCycleAllocate; the O(mn³) running-time bound of Theorem B.1 \
    is not formalized."
