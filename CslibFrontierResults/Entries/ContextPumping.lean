/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextPumping

/-! # Collected results: pumping in context for regular languages -/

register_result "regular-pumping-in-context" where
  title := "Pumping in context: long factors of any word contain a pumpable nonempty piece"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Lemma 4.2",
      locator := "Vol. 1, Ch. 2, §4.1, p. 85" }
  ]
  theorems := [
    Language.IsRegular.exists_pumping_in_context
  ]
  review := .recorded
  scope := "For a regular language L (Mathlib's Language.IsRegular, over any alphabet type) \
    there is k such that for all words u, v, w with |w| ≥ k there are x, y, z with w = xyz and \
    y ≠ [] such that u x yᵗ z v ∈ L iff u w v ∈ L for all t ≥ 0, where yᵗ is the t-fold \
    catenation (List.replicate t y).flatten. The constant is the number of states of a DFA for L, \
    as in the chapter's proof. The chapter's example showing that Lemma 4.2 is strictly stronger \
    than Lemma 4.1 is not formalized here."
