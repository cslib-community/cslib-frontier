/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedStep

/-!
# Collected results: the external bounded step property of contextual languages
-/

register_result "external-contextual-languages-bounded-step-characterization" where
  title := "A language is an external contextual language with choice iff it has the external \
    bounded step property; ab⁺a and a*ba*ba* are not"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 2.1, Corollary 2.2 (L₂ = ab⁺a) and Corollary 2.5",
      locator := "Section 2.4, pp. 243–245" }
  ]
  theorems := [
    Cslib.isContextualLanguage_external_iff_hasExternalBoundedStep,
    Cslib.Language.not_isContextualLanguage_external_abPlusA,
    Cslib.Language.not_isContextualLanguage_external_twoB
  ]
  corollaries := [
    Cslib.IsContextualLanguage.hasExternalBoundedStep,
    Cslib.Language.not_hasExternalBoundedStep_of_count
  ]
  review := .recorded
  scope := "EBS: some p such that every x ∈ L with |x| > p is uyv with y ∈ L and 0 < |uv| ≤ p. \
    Over a finite alphabet, ECC (external mode, arbitrary selectors) is exactly the class of \
    languages with EBS; the only-if half holds over any alphabet and allows empty contexts \
    (Convention 2.1 is not needed). For a ≠ b, ab⁺a and a*ba*ba* violate EBS, so neither is \
    in ECC. The proof uses the EBS characterization. The Handbook uses the finiteness of \
    the Min sets, covered by the separate minimal-words entry."

register_result "internal-contextual-pumping-and-anbncn" where
  title := "Pumping for internal contextual languages with choice and external ones without \
    choice; {aⁿbⁿcⁿ} is not an internal contextual language with choice"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemmas 2.4–2.5 and Corollary 2.4",
      locator := "Section 2.4, pp. 244–245" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.internal_pumping,
    Cslib.IsContextualLanguage.external_pumping,
    Cslib.Language.not_isContextualLanguage_internal_anbncn
  ]
  review := .recorded
  scope := "For any selector family: there is p such that every z ∈ L with |z| > p is uvwxy \
    with 0 < |vx| ≤ p and uvⁱwxⁱy ∈ L for all i ≥ 0 (the Handbook's two constants p, q are \
    taken equal). For distinct a, b, c, pumping aᵖ⁺¹bᵖ⁺¹cᵖ⁺¹ with i = 0 and i = 2 shows that \
    v and x each use one letter but together contain a, b and c, so {aⁿbⁿcⁿ | n ≥ 1} ∉ ICC. \
    External languages without choice (EC) pump as uⁱyvⁱ, again with 0 < |uv| ≤ p."

register_result "regular-languages-are-internal-contextual" where
  title := "Every regular language is an internal contextual language with choice"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Construction underlying Lemma 2.10",
      locator := "Section 2.5, p. 247" }
  ]
  theorems := [
    Cslib.isContextualLanguage_internal_of_isRegular
  ]
  review := .recorded
  scope := "Over a finite alphabet, for a Mathlib-regular language (accepted by a DFA). As in \
    the Handbook: axioms are the words of L of length at most n₀ (the number of maps from \
    states to states), contexts are $v with 1 ≤ |v| ≤ n₀, and $v may be adjoined to w when w \
    and wv induce the same transition map; the converse inclusion uses the pigeonhole \
    principle on the prefixes of length at most n₀. The selectors here are not length-bounded \
    and the theorem has no choice-computability conclusion. Issue #14868 tracks REG ⊆ ICCc."

register_result "one-letter-regular-language-not-contextual-without-choice" where
  title := "The regular one-letter language {a²} ∪ {a³ⁿ | n ≥ 1} is not a contextual language \
    without choice"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Remark on one-letter languages before Theorem 2.2",
      locator := "Section 2.5, p. 249" }
  ]
  theorems := [
    Cslib.Language.not_isContextualLanguage_withoutChoice_twoOrMultipleOfThree
  ]
  review := .recorded
  scope := "In both derivation modes with all selectors ⊤: a context used to produce long words \
    a³ⁿ adds a multiple of three letters, and adjoining it to a² leaves the language. Theorem \
    2.2 itself (a one-letter language is regular iff it is in ICC) is a separate group."
