/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.UniformMaximal

/-!
# Collected results: infix and p-infix codes that are maximal prefix or suffix codes
-/

register_result "maximal-infix-uniform-codes" where
  title := "Infix codes that are maximal prefix or suffix codes are full uniform codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 10.3 (l), (n) for infix codes, (o)",
      locator := "Vol. 1, Ch. 8, §10, p. 584" }
  ]
  theorems := [
    Cslib.Language.IsInfixFree.isMaximalUniformCode_of_isMaximalPrefixCode,
    Cslib.Language.IsInfixFree.isMaximalUniformCode_of_isMaximalSuffixCode,
    Cslib.Language.IsInfixFree.tfae_maximal,
    Cslib.Language.IsPInfix.isMaximalSuffixCode_iff,
    Cslib.Language.IsSInfix.isMaximalPrefixCode_iff
  ]
  corollaries := [
    Cslib.Language.isMaximalUniformCode_iff,
    Cslib.Language.IsMaximalUniformCode.isMaximalPrefixCode,
    Cslib.Language.IsMaximalUniformCode.isMaximalSuffixCode,
    Cslib.Language.IsMaximalUniformCode.isMaximalCode
  ]
  review := .recorded
  scope := "IsUniformCode L means all words of L have one common length n ≥ 1 (the source's \
    K ⊆ Xⁿ, p. 554), and IsMaximalUniformCode L means no nonempty word can be added keeping \
    this; isMaximalUniformCode_iff shows these are exactly the languages Xⁿ with n ≥ 1. Proves \
    (l): an infix code that is a maximal prefix code or a maximal suffix code is a maximal \
    uniform code; (n) for infix codes: being a maximal code, a maximal prefix code and a maximal \
    uniform code are equivalent; and (o): a p-infix (s-infix) code is a maximal suffix (prefix) \
    code iff it is a maximal uniform code. The source assumes an alphabet with at least two \
    letters; the Lean statements hold over any alphabet. Parts (m) and (n) for outfix codes are \
    proved only for languages of bounded word length \
    (IsOutfixFree.isMaximalUniformCode_of_isMaximalPrefixCode_of_bddAbove, \
    IsOutfixFree.isMaximalUniformCode_of_isMaximalSuffixCode_of_bddAbove, \
    IsOutfixFree.tfae_maximal_of_bddAbove) and are not registered here; the source states them \
    without that bound."
