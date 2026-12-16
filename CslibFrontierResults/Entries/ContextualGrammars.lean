/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.Hierarchy
import CslibFrontier.Computability.Languages.ContextualGrammar.Uncountability
import CslibFrontier.Computability.Languages.ContextualGrammar.FiniteChoice

/-!
# Collected results: Marcus contextual grammars
-/

register_result "contextual-language-families-separations" where
  title := "Separations among contextual language families and REG"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.1 (strictness and incomparability witnesses), Corollaries 2.2–2.3, \
        Example 2.3, and FIN = ECC(FIN) of Theorem 3.1",
      locator := "Sections 2.3–2.5 and 3.1, pp. 241–249, 259–260" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.external_finite_iff,
    Cslib.Language.not_isContextualLanguage_withoutChoice_positivePower_add,
    Cslib.Language.not_isContextualLanguage_powTwoPower,
    Cslib.Language.not_isContextualLanguage_internal_positivePower_add_balancedPower,
    Cslib.Language.not_isContextualLanguage_external_bracketedPower
  ]
  corollaries := [
    Cslib.ContextualGrammar.finite_language_external_of_finite_selectors,
    Cslib.Language.isContextualLanguage_external_withoutChoice_balancedPower,
    Cslib.Language.not_isRegular_balancedPower,
    Cslib.Language.not_isContextualLanguage_internal_withoutChoice_balancedPower,
    Cslib.Language.isContextualLanguage_internal_finite_balancedPower,
    Cslib.Language.isContextualLanguage_internal_withoutChoice_binaryDyck,
    Cslib.Language.not_isRegular_binaryDyck,
    Cslib.Language.not_isContextualLanguage_external_withoutChoice_binaryDyck,
    Cslib.Language.isContextualLanguage_external_regular_positivePower_add_balancedPower,
    Cslib.Language.isRegular_bracketedPower,
    Cslib.Language.not_isContextualLanguage_internal_withoutChoice_bracketedPower,
    Cslib.Language.isContextualLanguage_internal_finite_bracketedPower
  ]
  review := .recorded
  scope := "Proves `ECC(FIN) = FIN`; `a⁺ ∪ b⁺ ∉ EC ∪ IC` (Corollary 2.3); \
    `{a^(2ⁿ)} ∉ ECC ∪ ICC` (Corollary 2.2, by bounded length increase); \
    `a⁺ ∪ {aⁿbⁿ} ∉ ICC` but `∈ ECC(REG)` (proof of Theorem 2.1); `{aⁿbⁿ}` is in `EC` and \
    `ICC(FIN)` but not in `IC` or `REG`, and the Dyck language of Example 2.3 is in `IC` but \
    not in `EC` or `REG`; and the regular language `{b aⁿ b}` is in `ICC(FIN)` but not in \
    `ECC` or `IC` (the source's witness for `REG ⊄ ECC` is `ab⁺a` of Corollary 2.2). These \
    are witnesses for strict inclusions and incomparabilities of Figures 1 and 4. The EBS \
    and IBS characterizations, the pumping lemmas and `REG ⊆ ICC` have separate entries."

register_result "contextual-languages-with-arbitrary-choice-not-context-free" where
  title := "Contextual grammars with arbitrary choice generate uncountably many languages"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.1: ECC ⊄ CF and ICC ⊄ CF (via ECC − RE ≠ ∅, ICC − RE ≠ ∅)",
      locator := "Section 2.5, pp. 248–249" }
  ]
  theorems := [
    Cslib.exists_isContextualLanguage_external_not_isContextFree,
    Cslib.exists_isContextualLanguage_internal_not_isContextFree
  ]
  corollaries := [
    Cslib.not_countable_isContextualLanguage_external,
    Cslib.not_countable_isContextualLanguage_internal,
    Cslib.not_countable_isContextualLanguage_external_subset,
    Cslib.not_countable_isContextualLanguage_internal_subset
  ]
  review := .recorded
  scope := "Proves that external contextual grammars with arbitrary selectors generate \
    uncountably many languages over `{a}`, and internal ones uncountably many over `{a, b}` \
    with `a ≠ b`, so both families contain languages that are not context-free. The source \
    derives the stronger `ECC − RE ≠ ∅` and `ICC − RE ≠ ∅` from Example 2.6 and a similar \
    internal construction; the formal proof encodes an arbitrary set of naturals instead."

register_result "internal-contextual-grammar-cross-serial-dependencies" where
  title := "Internal contextual grammars with regular selectors generate cross-serial \
    dependencies"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Grammar G₁ in the proof of Lemma 3.4, Lin(G₁) = {aⁿbᵐaⁿbᵐ | n, m ≥ 1}",
      locator := "Section 3.1, p. 257" }
  ]
  theorems := [
    Cslib.ContextualGrammar.language_crossSerial_internal,
    Cslib.ContextualGrammar.isContextualLanguage_crossSerial,
    Cslib.Language.isRegular_crossSerial_iff
  ]
  corollaries := [
    Cslib.ContextualGrammar.hasSelectorFamily_crossSerial_isRegular,
    Cslib.ContextualGrammar.language_crossSerial_external_eq_singleton_iff,
    Cslib.ContextualGrammar.language_crossSerial_external_lt_internal_iff,
    Cslib.ContextualGrammar.language_crossSerial_reverse,
    Cslib.Language.reverse_crossSerial
  ]
  review := .recorded
  scope := "For arbitrary letters `a, b, c, d`, the two-rule grammar with axiom `abcd`, \
    selectors `ab⁺c` and `bc⁺d`, and contexts `a$c` and `b$d` generates exactly \
    `{aⁿbᵐcⁿdᵐ | n, m ≥ 1}` in internal mode, with no distinctness assumption; the source's \
    `G₁` is the instance `c = a`, `d = b`. Also proves that this language is regular iff all \
    four letters coincide, and that the external language of the same grammar is strictly \
    smaller unless they do. The separation of `ICC(REG)` from `ICC(FIN)` via Lemma 3.1 is a \
    separate group."

register_result "internal-contextual-finite-choice-pumping-and-separation" where
  title := "Pumping for internal contextual languages with finite choice; ICC(FIN) ⊊ ICC(REG)"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Lemma 3.1 and Lemma 3.4 (ICC(FIN) ⊂ ICC(REG))",
      locator := "Section 3.1, p. 257" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.internal_pumping_finite,
    Cslib.Language.crossSerial_mem_iccReg_not_mem_iccFin
  ]
  corollaries := [
    Cslib.Language.not_isContextualLanguage_internal_finite_crossSerial
  ]
  review := .recorded
  scope := "Lemma 3.1 with p = q (the bound of Lemma 2.4) and r the longest selector word. For \
    distinct letters a, b, the word (aᴺbᴺ)² with N > p + r cannot be pumped down within \
    {aⁿbᵐaⁿbᵐ}: if the window vwx lies in one half, the other half aᴺbᴺ of the result would \
    contain the factor ba; otherwise u and y are longer than N, fix n = m = N, and the result \
    would be as long as the original. Together with the regular-selector grammar G₁ this gives \
    the first strict inclusion of Lemma 3.4; the other inclusions are not covered."
