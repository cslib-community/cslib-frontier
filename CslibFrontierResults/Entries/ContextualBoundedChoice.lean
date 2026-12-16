/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ContextualGrammar.BoundedChoice

/-!
# Collected results: external contextual grammars with bounded choice
-/

register_result "external-contextual-bounded-choice-hierarchy" where
  title := "External contextual grammars with bounded choice: EC = ECC(0) ⊊ ECC(1) and \
    ECC(k) ⊆ ECC(REG)"
  topic := "formal languages"
  sources := [
    { paper := EhrenfeuchtPaunRozenberg1997,
      theorem := "Definition 3.2 and Theorem 3.2 (EC = ECC(0), ECC(0) ⊂ ECC(1), \
        ECC(∞) ⊆ ECC(REG))",
      locator := "Section 3.1, pp. 260–261" }
  ]
  theorems := [
    Cslib.isContextualLanguage_external_withoutChoice_iff_boundedChoice_zero,
    Cslib.Language.plusUnion_mem_boundedChoice_one_not_mem_zero,
    Cslib.IsContextualLanguage.boundedChoice_mono,
    Cslib.IsContextualLanguage.isRegular_of_boundedChoice
  ]
  corollaries := [
    Cslib.Language.language_plusUnionGrammar,
    Cslib.Language.isRegular_boundedChoiceSelector,
    Cslib.IsBoundedChoiceSelector.eq_top_of_mem
  ]
  review := .recorded
  scope := "A bounded choice of depth k is expressed as the selector ⋃ x₁V*x₃ over a finite set \
    of pairs (x₁, x₃) with |x₁|, |x₃| ≤ k, so ECC(k) is the external contextual class with these \
    selectors. Covers EC = ECC(0), the monotonicity of ECC(k), the inclusion of every ECC(k) in \
    ECC(REG) (in either derivation mode), and the strictness of ECC(0) ⊂ ECC(1) with the \
    Handbook's witness a⁺ ∪ b⁺ and its depth-1 grammar. The strictness of ECC(k − 1) ⊂ ECC(k) \
    for k ≥ 2 and of ECC(∞) ⊂ ECC(REG) is not covered."
