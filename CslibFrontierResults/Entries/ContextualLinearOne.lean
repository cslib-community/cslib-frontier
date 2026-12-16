/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.RegularChoiceLinear
import CslibFrontier.Computability.Languages.ContextualGrammar.LinearOne
import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Collected results: simple linear grammars and external contextual languages
-/

register_result "simple-linear-languages-are-external-contextual" where
  title := "External contextual languages without choice are exactly the simple linear languages"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.9, EC = LIN₁",
      locator := "Section 2.5, p. 247" }
  ]
  theorems := [Cslib.isContextualLanguage_external_withoutChoice_iff_exists_isLinOneGrammar]
  corollaries := [
    Cslib.IsContextualLanguage.exists_isLinOneGrammar,
    Cslib.IsLinOneGrammar.isContextualLanguage
  ]
  review := .recorded
  scope := "A simple linear grammar is a context-free grammar (Mathlib's `ContextFreeGrammar`) \
    with at most one nonterminal whose rules all produce a terminal word `x` or a word `uSv` \
    with terminal `u, v`. The two simulations identify terminal right-hand sides with axioms \
    and rules of the form `S → uSv` with unrestricted contexts `(u, v)`."

register_result "external-contextual-regular-choice-languages-are-linear" where
  title := "External contextual languages with regular choice are linear"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 3.6 and Theorem 4.3, item 4 (rlECC(REG) ⊂ LIN)",
      locator := "Section 3.1, pp. 258–259, and Section 4.2, p. 277" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.exists_isLinear_of_isRegular,
    Cslib.Language.abPlusA_isLinear_not_mem_eccReg
  ]
  corollaries := [
    Cslib.Language.finite_twoSidedQuotients_of_isRegular,
    Cslib.isLinear_of_isRightLinear
  ]
  review := .recorded
  scope := "Over any alphabet. As in the Handbook, the linear grammar produces the contexts \
    from the outside in, and its nonterminals are finite sets of pending obligations on the \
    middle part. The Handbook records obligations as pairs of automaton states; here they are \
    the two-sided quotients {z | xzy ∈ D} of the selectors D, of which a regular language has \
    finitely many. The strictness ECC(REG) ⊂ LIN of Figure 4 is shown over a finite alphabet \
    with the regular language ab⁺a, which is in no external contextual class (Corollary 2.2)."
