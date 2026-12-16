/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.ExternalChoice

/-!
# Collected results: union and concatenation of external contextual languages with choice, and
closure of contextual language families under mirror image
-/

register_result "external-contextual-languages-union-and-concatenation" where
  title := "External contextual languages with choice are closed under union but not under \
    concatenation"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, union and concatenation, column ECC)",
      locator := "Section 2.6, p. 250" }
  ]
  theorems := [
    Cslib.IsContextualLanguage.external_add,
    Cslib.Language.not_isContextualLanguage_external_mul
  ]
  corollaries := [
    Cslib.HasExternalBoundedStep.add,
    Cslib.Language.hasExternalBoundedStep_abPlus,
    Cslib.Language.abPlus_mul_singleton
  ]
  review := .recorded
  scope := "Over a finite alphabet, with arbitrary selectors, both via the EBS characterization \
    (Lemma 2.1). The union of two EBS languages has the EBS property with the larger constant. \
    For a ≠ b, ab⁺ and {a} have the EBS property but their concatenation ab⁺a does not \
    (Corollary 2.2)."

register_result "external-contextual-languages-with-choice-not-closed-under-complement" where
  title := "External contextual languages with choice are not closed under complement"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, complement, column ECC)",
      locator := "Section 2.6, p. 250" }
  ]
  theorems := [
    Cslib.Language.not_isContextualLanguage_external_compl
  ]
  corollaries := [
    Cslib.Language.hasExternalBoundedStep_compl_abPlusA
  ]
  review := .recorded
  scope := "Over a finite alphabet with letters a ≠ b: the complement of ab⁺a has the EBS \
    property with constant 1 (drop the last letter, or else the first), so it lies in ECC \
    by Lemma 2.1, while ab⁺a does not (Corollary 2.2). The IC, EC and ICC columns are not \
    covered; the TC column is a separate group."

register_result "external-contextual-languages-with-choice-not-closed-under-intersection" where
  title := "External contextual languages with choice are not closed under intersection"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, intersection, column ECC)",
      locator := "Section 2.6, p. 250" }
  ]
  theorems := [
    Cslib.Language.not_isContextualLanguage_external_inf
  ]
  corollaries := [
    Cslib.Language.hasExternalBoundedStep_abPlus_add_abPlusA,
    Cslib.Language.abPlus_add_abPlusA_inf_reverse
  ]
  review := .recorded
  scope := "Over a finite alphabet with letters a ≠ b. ab⁺ ∪ ab⁺a has the EBS property \
    (Lemma 2.1), and its mirror image is in ECC by closure under mirror image. Their \
    intersection is ab⁺a, which is not in ECC (Corollary 2.2)."

register_result "contextual-languages-closed-under-mirror-image" where
  title := "Contextual language families are closed under mirror image"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Theorem 2.3 (Figure 2, mirror image, columns IC, EC, ICC and ECC)",
      locator := "Section 2.6, p. 250" }
  ]
  theorems := [Cslib.IsContextualLanguage.reverse]
  corollaries := [Cslib.ContextualGrammar.language_reverse]
  review := .recorded
  scope := "Reversing the axioms, selectors and contexts reverses the generated language in \
    either mode. A reversal-closed selector family therefore defines a reversal-closed class \
    of languages. This applies to the all-words selector and to arbitrary selectors, giving \
    the IC, EC, ICC and ECC cells of Figure 2. The TC column has its own entry."
