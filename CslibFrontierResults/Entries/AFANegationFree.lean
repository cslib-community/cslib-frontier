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
  title := "AFA normal forms: removing negations (2|Q| states) and one final state (k + 1 states)"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorems 2.10 and 2.11",
      locator := "Vol. 1, Ch. 2, §2.3.3, p. 60" }
  ]
  theorems := [
    AFA.exists_isMonotone_accepts_eq,
    AFA.exists_isMonotone_accepts_eq_option
  ]
  corollaries := [
    AFA.accepts_dualRail,
    AFA.dualRail_isMonotone,
    AFA.accepts_withFinal,
    AFA.withFinal_isMonotone
  ]
  review := .recorded
  scope := "AFA are Frontier's AFA (arbitrary Boolean transition functions g q a on vectors \
    Set σ). 'Without negations' is formalized as AFA.IsMonotone: every g q a is monotone, which \
    for Boolean functions is the same as being expressible with ∧ and ∨ only (and the constants). \
    For every AFA on σ the AFA dualRail on σ × Bool, with exactly 2|σ| states, is monotone and \
    accepts the same language; its state (q, b) computes whether q computes b (Theorem 2.10). \
    Theorem 2.11: a monotone AFA on σ has an equivalent monotone AFA withFinal on Option σ (one \
    more state) whose final states are the new state none, which is true exactly on the empty \
    suffix, and the start state only if the empty word is accepted; so one final state if \
    λ ∉ L(A) and at most two otherwise. The chapter cites both results to [45] without proof; \
    the constructions are ours."
