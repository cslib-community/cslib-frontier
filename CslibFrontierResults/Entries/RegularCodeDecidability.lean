/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularDecision

/-!
# Collected results: deciding whether a regular language is a code
-/

register_result "regular-code-decidability" where
  title := "Decidability of the code property for languages accepted by finite automata"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 3.2 (case η = *)",
      locator := "Vol. 1, Ch. 8, §3, p. 527" }
  ]
  theorems := [
    Cslib.Language.isUniquelyDecodable_accepts_iff,
    DFA.exists_mem_accepts_iff_reachSet
  ]
  corollaries := [
    Cslib.Language.mem_accepts_cutDFA,
    Cslib.Language.encodeCuts_injective,
    DFA.exists_mem_accepts_length_lt,
    DFA.mem_reachSet
  ]
  review := .recorded
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, InformationTheory.IsUniquelyDecodable M.accepts \
    holds iff M.start is not accepting and the product automaton pairDFA M, which reads two \
    cut-marked factorizations of one word and records whether they differ, accepts nothing; \
    nonemptiness is decided by the reachable-state computation DFA.reachSet, giving the \
    computable instance Cslib.Language.instDecidableIsUniquelyDecodableAccepts. Covers \
    unrestricted concatenation (*-codes) only; the ω- and bi-infinite cases of the theorem are \
    not formalized. The language may contain the empty word, which the theorem excludes by \
    assuming K ⊆ X⁺."
