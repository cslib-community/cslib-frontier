/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.Unary

/-!
# Collected results: one-letter internal contextual languages
-/

register_result "one-letter-internal-contextual-languages-are-regular" where
  title := "A one-letter language is regular iff it is an internal contextual language with \
    choice"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.2",
      locator := "Section 2.5, p. 249" }
  ]
  theorems := [
    Cslib.isRegular_iff_isContextualLanguage_internal_of_unary
  ]
  corollaries := [
    Cslib.IsContextualLanguage.isRegular_of_unary
  ]
  review := .recorded
  scope := "A one-letter language is one whose words use only a fixed letter a; the alphabet \
    must be finite for the direction REG ⊆ ICC (Lemma 2.10), while every one-letter internal \
    contextual language with arbitrary selectors is regular over any alphabet. The Handbook \
    leaves the proof to the reader. Here, a rule applies to aⁿ iff its selector contains some \
    aʲ with j ≤ n, and then adds the length of its context; so above a bound M every length is \
    a length in [M, M + K) plus a sum of context lengths, and the language is a finite \
    language plus a finite language times the Kleene closure of a finite language."
