/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.PCPCode

/-!
# Collected results: being a prefix or suffix code is undecidable for linear languages
-/

register_result "linear-language-prefix-suffix-code-undecidability" where
  title := "Undecidability of prefix, suffix, bifix, 4-ps and infix codes via PCP"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 9.5 (prefix, suffix, bifix, 4-ps and infix codes) and its proof sketch",
      locator := "Section 9, pp. 581–582" }
  ]
  theorems := [
    Cslib.Language.PCPCode.isPrefixFree_pcpPrefixLanguage_iff,
    Cslib.Language.PCPCode.not_computablePred_isPrefixFree_pcpPrefixLanguage,
    Cslib.Language.PCPCode.not_computablePred_isSuffixFree_reverse_pcpPrefixLanguage,
    Cslib.Language.PCPCode.not_computablePred_isInfixFree_pcpInfixLanguage,
    Cslib.Language.PCPCode.not_computablePred_isBiprefix_pcpInfixLanguage,
    Cslib.Language.PCPCode.not_computablePred_isPrefixFree_or_isSuffixFree_pcpInfixLanguage
  ]
  corollaries := [
    Cslib.Language.PCPCode.isSuffixFree_reverse_pcpPrefixLanguage_iff,
    Cslib.Language.PCPCode.isSuffixFree_image_reverse_iff,
    Cslib.Language.PCPCode.isInfixFree_pcpInfixLanguage_iff,
    Cslib.Language.PCPCode.isBiprefix_pcpInfixLanguage_iff,
    Cslib.Language.PCPCode.isPrefixFree_or_isSuffixFree_pcpInfixLanguage_iff
  ]
  review := .recorded
  scope := "For a PCP instance `P : List (Domino α)`, the language `pcpPrefixLanguage P = K_U ∪ \
    K_V` of the Theorem 3.3 construction (codewords ending in `$` and in `$#`, with unary index \
    encoding) is prefix-free iff `P` has no solution, and the set of its reversals is \
    suffix-free iff `P` has no solution; with `not_computablePred_solvable`, neither property \
    is a computable predicate of instances over an alphabet with two distinct letters. The \
    source's proof sketch omits the exact words used for prefix codes, so the language here is \
    the Theorem 3.3 language without `#`, and suffix codes are handled by reversal (the \
    duality the source invokes). For bifix codes, `4`-ps-codes (`𝓛_p ∪ 𝓛_s`) and infix \
    codes the language `pcpInfixLanguage P = ⊢(K_U ∪ K_V) ∪ (K_U ∪ K_V)ᴿ⊣` with fresh end \
    markers is used instead of the source's construction: without a solution it is \
    infix-free (hence bifix and a prefix code), with a solution it is neither prefix-free nor \
    suffix-free. The linear grammars are not formalized, and the solid-code part of \
    Theorem 9.5 is not covered."
