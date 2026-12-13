/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.RegularFactors

/-! # Collected results: prefixes, suffixes and infixes of regular languages -/

register_result "regular-closure-prefix-suffix-infix" where
  title := "Regular languages are closed under prefixes, suffixes and infixes"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 4.3 (1), (2) and (3)",
      locator := "Vol. 1, Ch. 2, §4.2, pp. 89–90" }
  ]
  theorems := [
    Language.IsRegular.prefixes,
    Language.IsRegular.suffixes,
    Language.IsRegular.infixes
  ]
  corollaries := [
    Language.infixes_eq_suffixes_prefixes
  ]
  review := .recorded
  scope := "prefix(L), suffix(L) and infix(L) as in the chapter (all prefixes, suffixes and \
    factors of words of L, the empty word included when L is nonempty) are Language.prefixes, \
    Language.suffixes and Language.infixes, over an arbitrary alphabet type. Yu realizes each \
    operation by a finite transducer (Fig. 13); the Lean proofs instead use the right and left \
    quotient by all words (Frontier's Cslib.Language.IsRegular.rightQuotient and leftQuotient), \
    and infix(L) = suffix(prefix(L))."
