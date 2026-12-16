/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.FiniteSubstitution

/-!
# Collected results: contextual languages under finite substitution
-/

register_result "external-contextual-languages-with-choice-closed-under-finite-substitution" where
  title := "External contextual languages with choice are closed under finite substitution"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.13 (finite substitution, ECC)",
      locator := "Section 2.6, pp. 250–252" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.external_substImage
  ]
  corollaries := [
    Cslib.HasExternalBoundedStep.substImage
  ]
  review := .recorded
  scope := "Over a finite alphabet, with arbitrary selectors and substitutions that map every \
    letter to a finite language (possibly containing the empty word) over the same alphabet. \
    Proved through the EBS characterization (Lemma 2.1) rather than the Handbook's grammar \
    construction: if substituted words have length at most M, the EBS constant p becomes M·p, \
    and reduction steps whose removed letters were all replaced by the empty word are repeated \
    on the shorter preimage. The EC case is a separate group; the IC case fails (see the \
    morphism erratum)."

register_result "external-contextual-without-choice-closed-under-finite-substitution" where
  title := "External contextual languages without choice are closed under finite substitution"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.13 (finite substitution, EC)",
      locator := "Section 2.6, pp. 250–252" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.external_withoutChoice_substImage
  ]
  corollaries := [
    Cslib.ContextualGrammar.language_external_substGrammar,
    Cslib.mem_substWords
  ]
  review := .recorded
  scope := "Substitutions map every letter to a finite language (possibly containing the empty \
    word) over the same alphabet; the alphabet itself may be infinite. Uses the construction of \
    Lemma 2.13: substitute, in all possible ways, in every axiom and on both sides of every \
    context of a grammar without choice."
