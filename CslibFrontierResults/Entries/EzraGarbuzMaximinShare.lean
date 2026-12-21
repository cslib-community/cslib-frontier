/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.FairDivision.Indivisible.MMSExistence
import CslibFrontier.GameTheory.FairDivision.Indivisible.MMSPopulation

/-! # Collected results from Ezra and Garbuz on population maximin-share bounds -/

open Cslib.GameTheory.FairDivision.Indivisible in
register_result "ezra-garbuz-maximin-share-population-bounds" where
  title := "Additive goods and chores have inverse-log-squared maximin-share losses"
  topic := "algorithmic game theory"
  sources := [
    { paper := EzraGarbuz2027, theorem := "Theorems 1 and 3",
      locator := "§1.2, PDF pp. 5–6; Theorem 1 proof in §2.3, PDF p. 12; \
        Theorem 3 proof in §4, PDF pp. 13–14 (papers-1, \
        STOC submission 115)" }
  ]
  theorems := [MMSAsymptotic.population_hardness, MMSAsymptotic.card_population,
    MMSAsymptotic.population_item_count]
  corollaries := [MMSAsymptotic.no_inverse_polynomial_guarantee,
    not_goodsExistenceBudget, not_choresExistenceBudget]
  review := .agentReviewed
  reviewNote := "Independent Codex agent codex-mms-population-whole checked the papers-1 \
    release of STOC submission 115 at commit a7dfe2ad14. \
    https://github.com/cslib-community/cslib-frontier/pull/14842#pullrequestreview-6304070838"
  scope := "For every n ≥ 65536, constructive positive integer additive profiles with exactly n \
    agents and at most n + 640 floor(log₂ n) items. Allocations and competing partitions are \
    complete assignments, with empty bundles allowed. Each agent has exact MMS equal to the \
    proportional share. The code has relative distance at least 1/32 and gives a relative loss \
    or excess of at least 1/(4·10⁹ floor(log₂ n)²). The budget corollaries are the negative \
    directions over nonnegative real additive profiles. The inverse-polynomial exclusion applies \
    to every positive real exponent and every real coefficient."
