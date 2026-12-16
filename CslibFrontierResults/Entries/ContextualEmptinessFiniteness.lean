/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.Decidability
import CslibFrontier.Computability.Languages.ContextualGrammar.Membership

/-!
# Collected results: emptiness and finiteness of contextual languages
-/

register_result "contextual-grammar-emptiness-and-finiteness-criteria" where
  title := "A contextual language is nonempty iff there is an axiom; without choice it is \
    infinite iff there is also a nonempty context"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemmas 2.14 and 2.15",
      locator := "Section 2.7, p. 253" }
  ]
  theorems := [
    Cslib.ContextualGrammar.language_nonempty_iff,
    Cslib.ContextualGrammar.language_withoutChoice_infinite_iff,
    Cslib.ContextualGrammar.language_internal_infinite_iff
  ]
  review := .recorded
  scope := "Emptiness holds for every grammar, mode and selector family. Finiteness covers the \
    without-choice case (IC, EC) of Lemma 2.15 in both modes, and internal grammars with \
    arbitrary choice: the language is infinite iff some rule with a nonempty context selects \
    a factor of an axiom (the Handbook's condition for ICC with computable selectors). Empty \
    contexts are allowed and simply do not count. The criteria are stated as \
    characterizations rather than as decision procedures."

register_result "contextual-grammar-membership-decidable" where
  title := "Membership is decidable for contextual grammars with computable choice"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.16 (families IC, ICCc, EC, ECCc)",
      locator := "Section 2.7, p. 253" }
  ]
  theorems := [
    Cslib.ContextualGrammar.memDecide_eq_true_iff,
    Cslib.ContextualGrammar.mem_language_iff_mem_reach
  ]
  corollaries := [
    Cslib.ContextualGrammar.mem_successors
  ]
  review := .recorded
  scope := "In both derivation modes, for letters with decidable equality and selectors given \
    by a Boolean function that is correct on the rules of the grammar (constant true for \
    grammars without choice). As in the Handbook, a word x is generated iff it is derivable in \
    at most |x| steps, and the words derivable in at most i steps form a computable finite list \
    Hᵢ(G); the decision procedure runs under `decide`. Total contextual grammars (TCc) are not \
    covered."
