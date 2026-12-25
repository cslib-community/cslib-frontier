/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.P.CFGEmptiness
import CslibFrontier.Computability.Languages.Emptiness

/-! # Collected results: emptiness of context-free grammars -/

register_result "context-free-emptiness-in-p" where
  title := "Emptiness of context-free grammars is in P"
  topic := "structural complexity"
  sources := [
    { paper := Sipser2013, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.cfgEmptiness_mem_P
  ]
  corollaries := [
    Cslib.Complexity.cfgNonemptiness_mem_P
  ]
  review := .recorded
  scope := "The grammar is the input: an initial nonterminal and a finite list of rules, with \
    nonterminals in Nat written in binary and terminals of any type under any injective binary \
    encoding. Emptiness refers to the language of the corresponding Mathlib ContextFreeGrammar. A \
    deterministic multi-tape Turing machine marks the generating nonterminals in as many rounds \
    as there are rules. The time bound is polynomial, without an explicit exponent. The source is \
    cited for the marking procedure and decidability; the polynomial bound is not attributed to \
    it. Source theorem numbers and locators await an independent primary-source check."

register_result "context-free-emptiness-decidable" where
  title := "Emptiness of context-free grammars is decidable"
  topic := "formal languages"
  sources := [
    { paper := Sipser2013, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.ForMathlib.ContextFreeGrammar.mem_generatingNTs_iff,
    Cslib.Language.ListGrammar.computablePred_language_eq_zero
  ]
  corollaries := [
    Cslib.Language.ListGrammar.computablePred_language_nonempty
  ]
  review := .recorded
  scope := "The marking procedure is correct for every Mathlib ContextFreeGrammar with decidable \
    equality of nonterminals and a list of its rules: after as many rounds as there are rules, a \
    nonterminal is marked iff it derives a word of terminals. Decidability is stated as Mathlib's \
    ComputablePred, with the grammar as input: nonterminals are in Nat, and terminals are from any \
    Primcodable type. Source theorem numbers and locators await an independent primary-source \
    check."
