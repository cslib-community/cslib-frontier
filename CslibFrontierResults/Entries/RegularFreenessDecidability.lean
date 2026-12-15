/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularFreeness

/-!
# Collected results: deciding prefix, suffix and infix codes for regular languages
-/

register_result "regular-prefix-suffix-infix-decidability" where
  title := "Decidability of prefix, suffix and infix codes for regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (rows for prefix, suffix and infix codes, L regular)",
      locator := "Vol. 1, Ch. 8, §9, p. 576" }
  ]
  theorems := [
    Cslib.Language.isPrefixFree_accepts_iff,
    Cslib.Language.isSuffixFree_accepts_iff,
    Cslib.Language.isInfixFree_accepts_iff
  ]
  corollaries := [
    DFA.evalFrom_inter_self
  ]
  review := .recorded
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, the properties IsPrefixFree, IsSuffixFree and \
    IsInfixFree of M.accepts are characterized by reachability conditions on M and on the \
    product M.inter M, and the computable instances \
    Cslib.Language.instDecidableIsPrefixFreeAccepts, instDecidableIsSuffixFreeAccepts and \
    instDecidableIsInfixFreeAccepts decide them using the reachable-state computation of \
    DFA.reachSet. The table's prefix-code row states the condition as emptiness of L ∩ LX⁺; the \
    formalization uses an equivalent state-reachability condition and does not construct an \
    automaton for L ∩ LX⁺. The undecidability entries of the table for linear languages are not \
    formalized. The language may contain the empty word, which the table excludes by assuming \
    L ⊆ X⁺."
