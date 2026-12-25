/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PostCorrespondence.ContextFree.Basic
import CslibFrontier.Computability.PostCorrespondence.ContextFree.Ambiguity
import CslibFrontier.Computability.PostCorrespondence.ContextFree.Universality

/-! # Collected results: undecidable problems for context-free grammars -/

register_result "context-free-intersection-emptiness-undecidability" where
  title := "Emptiness of the intersection of two context-free languages is undecidable"
  topic := "formal languages"
  sources := [
    { paper := Sipser2013, theorem := unverified, locator := unverified },
    { paper := Hopcroft2006, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.PostCorrespondence.ContextFree.not_computablePred_inf_eq_bot,
    Cslib.PostCorrespondence.ContextFree.not_computablePred_inf_ne_bot
  ]
  corollaries := [
    Cslib.PostCorrespondence.ContextFree.halting_manyOneReducible_inf_ne_bot
  ]
  review := .recorded
  scope := "Neither emptiness nor nonemptiness of the intersection of the languages of two \
    context-free grammars is a computable predicate (Mathlib ComputablePred). Grammars are \
    inputs as Cslib.Language.ListGrammar (Option Bool), an initial nonterminal and a list of \
    rules with nonterminals in ℕ, over a fixed three-letter alphabet; smaller alphabets are \
    not treated. The proof is a many-one reduction from Post's correspondence problem over \
    Bool, with index codes in unary. Source theorem numbers and locators await an independent \
    primary-source check."

register_result "context-free-ambiguity-undecidability" where
  title := "Ambiguity of context-free grammars is undecidable"
  topic := "formal languages"
  sources := [
    { paper := Hopcroft2006, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.PostCorrespondence.ContextFree.not_computablePred_isAmbiguous
  ]
  corollaries := [
    Cslib.PostCorrespondence.ContextFree.isAmbiguous_ambiguityGrammar_iff
  ]
  review := .recorded
  scope := "A context-free grammar is ambiguous when some word has two distinct parse trees \
    (ContextFreeGrammar.ParseTree) rooted at the initial nonterminal; this is not a computable \
    predicate (Mathlib ComputablePred). Grammars are inputs as Cslib.Language.ListGrammar \
    (Option Bool), an initial nonterminal and a list of rules with nonterminals in ℕ, over a \
    fixed three-letter alphabet; smaller alphabets are not treated. The proof is a many-one \
    reduction from Post's correspondence problem over Bool. Inherent ambiguity of languages is \
    not treated. Source theorem numbers and locators await an independent primary-source \
    check."

register_result "context-free-universality-undecidability" where
  title := "Universality, equivalence and inclusion of context-free languages are undecidable"
  topic := "formal languages"
  sources := [
    { paper := Sipser2013, theorem := unverified, locator := unverified },
    { paper := Hopcroft2006, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.PostCorrespondence.ContextFree.not_computablePred_language_eq_top
  ]
  corollaries := [
    Cslib.PostCorrespondence.ContextFree.not_computablePred_language_eq,
    Cslib.PostCorrespondence.ContextFree.not_computablePred_language_le,
    Cslib.PostCorrespondence.ContextFree.language_universalityGrammar
  ]
  review := .recorded
  scope := "It is not a computable predicate (Mathlib ComputablePred) whether a context-free \
    grammar generates all words over its alphabet, nor whether the languages of two \
    context-free grammars are equal or included in one another. Grammars are inputs as \
    Cslib.Language.ListGrammar (Option Bool), an initial nonterminal and a list of rules with \
    nonterminals in ℕ, over a fixed three-letter alphabet; smaller alphabets are not treated. \
    The proof is a many-one reduction from unsolvability of Post's correspondence problem over \
    Bool to an explicit grammar for the complement of the set of encoded solutions. Source \
    theorem numbers and locators await an independent primary-source check."
