/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.Palindrome

/-!
# Collected results: even palindromes and internal contextual languages
-/

register_result "even-palindromes-not-internal-contextual" where
  title := "Even palindromes are external but not internal contextual languages"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.8 and Theorem 2.1 (EC ⊄ ICC)",
      locator := "Section 2.4, p. 246, and Section 2.5, p. 248" }
  ]
  theorems := [
    Cslib.Language.not_isContextualLanguage_internal_evenPalindromes,
    Cslib.Language.evenPalindromes_mem_ec_not_mem_icc
  ]
  corollaries := [
    Cslib.Language.isContextualLanguage_external_withoutChoice_evenPalindromes,
    Cslib.ContextualGrammar.exists_useful_internal_context
  ]
  review := .recorded
  scope := "For distinct letters a, b of an arbitrary alphabet, {x mi(x) | x ∈ {a, b}*} is not \
    generated in internal mode by any contextual grammar, whatever its selectors, and it is \
    generated externally by the grammar without choice with axiom λ and contexts a$a, b$b. The \
    proof differs from the printed one: a rule with a nonempty context u$v selecting x is \
    applied at the start of both x a^(2d) mi(x) and x b^(2d) mi(x), d = |uv|, and comparing the \
    first |x| + d letters of each result with its mirror image gives uxv = x aᵈ = x bᵈ."
