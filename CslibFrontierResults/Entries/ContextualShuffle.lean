/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.Shuffle

/-!
# Collected results: external contextual languages under shuffle, concatenation and star
-/

register_result "external-contextual-languages-not-closed-under-shuffle" where
  title := "External contextual languages are not closed under shuffle"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, shuffle, columns EC and ECC)",
      locator := "Section 2.6, p. 250" }
  ]
  theorems := [
    Cslib.Language.not_isContextualLanguage_external_shuffle
  ]
  review := .recorded
  scope := "For letters a ≠ b: {aa} and b⁺ are in EC, but their shuffle is in no external \
    contextual class. Every word of the shuffle has exactly two a's, and the words abᴺa begin \
    and end with a, so the EBS property fails (Lemma 2.1). The Handbook gives no explicit \
    witness; the IC, ICC and TC columns are not covered."

register_result "external-contextual-languages-without-choice-not-closed-under-concatenation" where
  title := "External contextual languages without choice are not closed under concatenation"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, concatenation, column EC)",
      locator := "Section 2.6, p. 250" }
  ]
  theorems := [
    Cslib.Language.not_isContextualLanguage_external_balancedPower_mul
  ]
  review := .recorded
  scope := "For distinct letters a, b, c: {aⁿbⁿ | n ≥ 1} and {c} are in EC, but their \
    concatenation is in no external contextual class. In aᵖ⁺¹bᵖ⁺¹c a reduction step cannot \
    remove a suffix (it would remove the only c) and can only remove a's from the front, which \
    unbalances the word, so the EBS property fails (Lemma 2.1). The Handbook gives no explicit \
    witness."

register_result "external-contextual-languages-not-closed-under-kleene-closure" where
  title := "External contextual languages and internal ones without choice are not closed \
    under Kleene closure"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, Kleene closure, columns IC, EC and ECC)",
      locator := "Section 2.6, p. 250" }
  ]
  theorems := [
    Cslib.Language.not_isContextualLanguage_external_kstar_balancedPower,
    Cslib.Language.not_isContextualLanguage_internal_withoutChoice_kstar
  ]
  review := .recorded
  scope := "For a ≠ b: {aⁿbⁿ | n ≥ 1} is in EC, but its Kleene closure is in no external \
    contextual class. Words of the closure have equally many a's and b's, and every prefix has \
    at least as many a's as b's. Removing a bounded prefix and suffix from aᵖ⁺¹bᵖ⁺¹aᵖ⁺¹bᵖ⁺¹ \
    removes k ≥ 1 a's and k b's, leaving a prefix aᵖ⁺¹⁻ᵏbᵖ⁺¹, so the EBS property fails \
    (Lemma 2.1). For IC: {ab} is in IC but (ab)* is not, since a nonempty context inserted \
    before ab and between a and b would have to start with both a and b. The Handbook gives \
    no explicit witnesses."

register_result "external-contextual-languages-not-closed-under-substitution" where
  title := "External contextual languages and internal ones without choice are not closed under \
    substitution"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, substitution, columns IC, EC and ECC)",
      locator := "Section 2.6, p. 250" }
  ]
  theorems := [
    Cslib.Language.not_isContextualLanguage_external_substImage,
    Cslib.Language.not_isContextualLanguage_internal_withoutChoice_substImage
  ]
  review := .recorded
  scope := "For distinct letters a, b, c: substituting b⁺ (in EC) for c and {a} for a in the \
    finite language {aca} gives ab⁺a, which is in no external contextual class (Corollary \
    2.2). For IC: substituting a⁺ and b⁺ in {ab} gives a⁺b⁺, which is not in IC. The \
    Handbook gives no explicit witnesses."
