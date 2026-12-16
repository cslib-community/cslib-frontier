/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.Mix

/-!
# Collected results: the mix property of contextual languages without choice
-/

register_result "contextual-languages-without-choice-mix-property" where
  title := "Contextual languages without choice have the mix property"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.3",
      locator := "Section 2.4, p. 244" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.hasMixProperty
  ]
  corollaries := [
    Cslib.ContextualGrammar.count_le_or_exists_context,
    Cslib.Language.not_hasMixProperty_plusUnion
  ]
  review := .recorded
  scope := "For both derivation modes with all selectors ⊤ (EC ∪ IC). The constant is the \
    total axiom length: a word with more occurrences of a letter than that was derived with a \
    context containing the letter, and without choice the contexts for a and for b can be \
    adjoined alternately n times. The language a⁺ ∪ b⁺ fails the mix property for a ≠ b."

register_result "internal-contextual-languages-without-choice-not-closed-under-concatenation" where
  title := "Internal contextual languages without choice are not closed under concatenation"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, concatenation, column IC)",
      locator := "Section 2.6, p. 250" }
  ]
  theorems := [
    Cslib.Language.not_isContextualLanguage_internal_withoutChoice_mul
  ]
  review := .recorded
  scope := "For letters a ≠ b: a⁺ and b⁺ are in IC, but a⁺b⁺ is not. The words aᴺb need a \
    context containing a, and inserting that context at the end of aᴺb puts an a after a b. \
    The Handbook gives no explicit witness; the EC and ICC columns are not covered here, and the \
    TC column (closure) is a separate group."
