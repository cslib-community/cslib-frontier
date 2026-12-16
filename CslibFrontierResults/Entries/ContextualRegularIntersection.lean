/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.RegularIntersection

/-!
# Collected results: contextual languages under intersection with regular languages
-/

register_result "contextual-languages-not-closed-under-regular-intersection" where
  title := "External and without-choice contextual languages are not closed under \
    intersection with regular languages"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, intersection with regular sets)",
      locator := "Section 2.6, p. 250" }
  ]
  theorems := [
    Cslib.Language.not_isContextualLanguage_withoutChoice_inf_isRegular,
    Cslib.Language.not_isContextualLanguage_external_inf_isRegular
  ]
  corollaries := [
    Cslib.ContextualGrammar.isContextualLanguage_withoutChoice_top,
    Cslib.Language.isRegular_abPlusA
  ]
  review := .recorded
  scope := "Over a finite alphabet with two distinct letters a, b. V* is in IC and EC; \
    intersecting it with the regular a⁺ ∪ b⁺ leaves IC and EC (Corollary 2.3), and \
    intersecting it with the regular ab⁺a leaves ECC (Corollary 2.2). The ICC column \
    of the table is not covered."
