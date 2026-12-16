/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.Slender

/-!
# Collected results: internal contextual languages without choice are not slender
-/

register_result "internal-contextual-languages-without-choice-not-slender" where
  title := "Infinite internal contextual languages without choice over two letters are not \
    slender"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.7",
      locator := "Section 2.4, pp. 245–246" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.not_isSlender_internal_withoutChoice
  ]
  review := .recorded
  scope := "A language is slender if, for some k, it has at most k words of each length. For \
    an infinite IC language in which two distinct letters occur, and over an arbitrary \
    alphabet, the proof differs from the printed four-case analysis: one nonempty context, \
    inserted as uv around the empty factor, is placed either right after the leading block of \
    its own first letter c (which lengthens the block) or at the end of the word (which does \
    not), starting from a word with a letter other than c. This gives n + 1 words of equal \
    length with leading blocks of distinct lengths, for every n."

register_result "deterministic-external-contextual-languages-are-slender" where
  title := "Deterministic external contextual languages are slender"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 4.1",
      locator := "Section 4.1, p. 275" }
  ]
  theorems := [
    Cslib.ContextualGrammar.IsDeterministic.isSlender_external
  ]
  review := .recorded
  scope := "A grammar is deterministic if every word lies in the selectors of rules with only \
    one context (card φ(x) ≤ 1). Its external language has at most as many words of each length \
    as there are axioms: the derivations from one axiom form a single chain whose word lengths \
    increase until a step adjoins the empty context, after which the word no longer changes. \
    The Handbook states the theorem without proof."

register_result "deterministic-internal-contextual-language-not-slender" where
  title := "Deterministic internal contextual languages need not be slender"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Remark after Theorem 4.1 (a⁺b⁺ ∈ DICC)",
      locator := "Section 4.1, p. 275" }
  ]
  theorems := [
    Cslib.ContextualGrammar.not_isSlender_language_plusPlus
  ]
  corollaries := [
    Cslib.ContextualGrammar.language_plusPlus,
    Cslib.ContextualGrammar.isDeterministic_plusPlus
  ]
  review := .recorded
  scope := "For distinct letters a, b, the Handbook's grammar ({a, b}, {ab}, {({a}, $a), \
    ({b}, $b)}) is deterministic, generates a⁺b⁺ in internal mode, and a⁺b⁺ has n + 1 words of \
    length n + 2, so it is not slender."
