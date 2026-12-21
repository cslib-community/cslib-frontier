/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.FairDivision.EFX.PositiveCounterexample
import CslibFrontier.GameTheory.FairDivision.EFXApproximation

/-! # Collected results on the incompatibility of EFX and Pareto efficiency -/

open Cslib.GameTheory.FairDivision.Indivisible

register_result "mahabadi-ramakrishnan-tarnawski-positive-efx" where
  title := "Pareto inefficiency of EFX with strictly positive item values"
  topic := "game theory"
  sources := [
    { paper := MahabadiRamakrishnanTarnawski2026, theorem := "Theorem 1",
      locator := "STOC 2027 submission 296, PDF p. 3, with Figure 2 on p. 7" }
  ]
  theorems := [
    PositiveCounterexample.values_pos,
    PositiveCounterexample.not_isEFX_and_isParetoOptimal
  ]
  scope := "The exact four-agent, eight-good integer valuation table. The exclusion uses \
    complete bundle allocations and the all-goods removal condition, which coincides with \
    positive-good removal on this table."
  review := .agentReviewed
  reviewNote := "The independent Codex agent codex-296-independent checked the original \
    STOC 2027 submission 296 PDF, formal model and certificate coverage at commit 13e0a6c9e8. \
    https://github.com/cslib-community/cslib-frontier/pull/14846#issuecomment-7626955761"

register_result "mahabadi-ramakrishnan-tarnawski-approximate-efx" where
  title := "Pareto inefficiency of approximate EFX above two thirds"
  topic := "game theory"
  sources := [
    { paper := MahabadiRamakrishnanTarnawski2026, theorem := "Theorem 2",
      locator := "STOC 2027 submission 296, PDF p. 3 and Section 4, pp. 9–11" }
  ]
  theorems := [
    ApproximateCounterexample.not_isApproximateEFX_and_isParetoOptimal,
    ApproximateCounterexample.exists_counterexample
  ]
  scope := "Positive natural item values with four agents and nine goods. The parameterized \
    theorem covers every integer K at least six and every real factor above 2/3 + 1/K. The \
    existential statement includes all factors in the source range (2/3, 1] and extends the \
    same inequality to larger real factors."
  review := .agentReviewed
  reviewNote := "The independent Codex agent codex-296-independent checked the original \
    STOC 2027 submission 296 PDF, formal model and certificate coverage at commit 13e0a6c9e8. \
    https://github.com/cslib-community/cslib-frontier/pull/14846#issuecomment-7626955761"
