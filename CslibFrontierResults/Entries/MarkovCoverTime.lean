/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.MarkovChain.CoverTime

/-!
# Collected results: random walk commute time and cover time
-/

register_result "akllr-random-walk-commute-and-cover-time" where
  title := "Aleliunas–Karp–Lipton–Lovász–Rackoff commute-time and cover-time upper bounds"
  topic := "probability"
  sources := [
    { paper := AleliunasEtAl1979,
      theorem := "Theorem 4 (cover time ≤ 2e(n - 1))",
      locator := "UC Berkeley Memo UCB/ERL M79/54 (Aug 1979), §2 p. 2" },
    { paper := LevinPeres2017,
      theorem := unverified,
      locator := "2nd ed., Chapter 10" }
  ]
  theorems := [
    Cslib.Probability.MarkovChain.commuteTime_randomWalk_le_of_adj,
    Cslib.Probability.MarkovChain.coverTime_randomWalk_le,
    Cslib.Probability.MarkovChain.mul_coverSurvival_le_coverTime,
    Cslib.Probability.MarkovChain.visitTime_insert_le
  ]
  review := .recorded
  scope := "Simple random walk G.randomWalk on finite connected SimpleGraph V with exact \
    ℝ≥0∞-valued tail-sum visit, commute, and cover times (visitTime, commuteTime, coverTime). \
    Proves subadditivity visitTime_insert_le, Markov's inequality mul_coverSurvival_le_coverTime, \
    the sharp adjacent commute-time bound ≤ 2 |E|, and the spanning-tree cover-time bound \
    ≤ 2 |E| (|V| - 1) from any start vertex s. Exact theorem numbers in LevinPeres2017 Chapter 10 \
    await primary-source verification."
