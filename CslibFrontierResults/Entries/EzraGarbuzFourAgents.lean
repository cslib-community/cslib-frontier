/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.FairDivision.Indivisible.MMSFourAgents

/-! # Four-agent maximin-share impossibility bounds from Ezra and Garbuz -/

open Cslib.GameTheory.FairDivision.Indivisible in
register_result "ezra-garbuz-goods-maximin-share-constant-bound" where
  title := "A four-agent additive goods instance bounds maximin-share approximation by 20/21"
  topic := "algorithmic game theory"
  sources := [
    { paper := EzraGarbuz2027, theorem := "Theorem 2",
      locator := "§1.2, PDF p. 6; §3 proof and Appendix B.1, PDF pp. 13, 17–18 (papers-1, \
        STOC submission 115)" }
  ]
  theorems := [MMSImpossibility.guarantees_iff, MMSImpossibility.unavoidable_loss]
  review := .agentReviewed
  reviewNote := "Source correspondence checked by codex-mms-fresh-review at 3803e0ec \
    in PR #14842."
  scope := "Witness formulation using the manuscript's two positive additive valuations on eleven \
    goods and two agents of each type. Both valuation types have exact MMS 21. Every complete \
    allocation gives some agent utility at most 20. The finite certificate checks subset splits."

open Cslib.GameTheory.FairDivision.Indivisible in
register_result "ezra-garbuz-chores-maximin-share-constant-bound" where
  title := "A four-agent additive chores instance requires a maximin-share factor of 31/30"
  topic := "algorithmic game theory"
  sources := [
    { paper := EzraGarbuz2027, theorem := "Theorem 4",
      locator := "§1.2, PDF p. 6; §5 proof and Appendix B.2, PDF pp. 14, 18 (papers-1, \
        STOC submission 115)" }
  ]
  theorems := [MMSChores.caps_iff, MMSChores.allocation_cap_iff]
  review := .agentReviewed
  reviewNote := "Source correspondence checked by codex-mms-fresh-review at 3803e0ec \
    in PR #14842."
  scope := "Witness formulation using the manuscript's two positive additive cost functions on \
    eleven chores and two agents of each type. Both valuation types have exact MMS cost 90. \
    The minimum over complete allocations of the maximum incurred cost is exactly 93."
