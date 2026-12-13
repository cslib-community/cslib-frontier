/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.AFANegationFree

/-! # Collected results: AFA without negations -/

register_result "afa-without-negations" where
  title := "Every AFA has an equivalent AFA without negations with twice as many states"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 2.10",
      locator := "Vol. 1, Ch. 2, §2.3.3, p. 60" }
  ]
  theorems := [
    AFA.exists_isMonotone_accepts_eq
  ]
  corollaries := [
    AFA.accepts_dualRail,
    AFA.dualRail_isMonotone
  ]
  review := .recorded
  scope := "AFA are Frontier's AFA (arbitrary Boolean transition functions g q a on vectors \
    Set σ). 'Without negations' is formalized as AFA.IsMonotone: every g q a is monotone, which \
    for Boolean functions is the same as being expressible with ∧ and ∨ only (and the constants). \
    For every AFA on σ the AFA dualRail on σ × Bool, with exactly 2|σ| states, is monotone and \
    accepts the same language; its state (q, b) computes whether q computes b. The chapter cites \
    the result to [45] without proof; this construction is ours."
