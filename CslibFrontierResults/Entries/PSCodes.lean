/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.PSCodes

/-!
# Collected results: `n`-ps-codes
-/

register_result "n-ps-codes-collapse" where
  title := "The hierarchy of n-ps-codes collapses at n = 4"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Condition (C_{n-ps}), condition (C_d), and the remarks on n-ps-codes",
      locator := "Section 6, pp. 550–551" }
  ]
  theorems := [
    Cslib.Language.isNPSCode_iff_of_four_le,
    Cslib.Language.IsNPSCode.exists_prefix_suffix_decomposition,
    Cslib.Language.isNPSCode_two_iff,
    Cslib.Language.not_isNPSCode_three_zeroPlusOnePlus,
    Cslib.Language.isNPSCode_three_psExample_and_not_four
  ]
  corollaries := [
    Cslib.Language.IsNPSCode.anti,
    Cslib.Language.IsNPSCode.mono,
    Cslib.Language.isNPSCode_of_isPrefixFree,
    Cslib.Language.isNPSCode_of_isSuffixFree,
    Cslib.Language.IsNPSCode.two_anticommutative,
    Cslib.Language.zero_zeroOneZero_anticommutative_not_isNPSCode,
    Cslib.Language.prefix_union_suffix_not_isNPSCode,
    Cslib.Language.isNPSCode_two_zeroPlusOnePlus,
    Cslib.Language.not_exists_prefix_suffix_decomposition_zeroPlusOnePlus
  ]
  review := .recorded
  scope := "Defines `n`-ps-codes (`IsNPSCode n L`: every finite subset with at most `n` \
    elements is prefix-free or suffix-free) over an arbitrary alphabet; like `IsPrefixFree`, \
    the predicate does not exclude the empty word. Proves the collapse \
    `𝓛_{n-ps} = 𝓛_p ∪ 𝓛_s` for `n ≥ 4`, that every `3`-ps-code is the disjoint union of a \
    prefix code and a suffix code, the characterization `(C_d)` of `2`-ps-codes, and that \
    `2`-ps-codes are anti-commutative (`2`-codes, via `(C_ac)`). Over `Bool` it checks the \
    source's examples: `{0, 010}` is anti-commutative but not a `2`-ps-code, the union of the \
    prefix code `{10, 010}` and the suffix code `{0, 1}` is not a `2`-ps-code, and `0⁺1⁺` is a \
    `2`-ps-code that is not a union of a prefix code and a suffix code, hence not a \
    `3`-ps-code; and `{00, 001, 11, 011}` is a `3`-ps-code but not a `4`-ps-code. The \
    g-3-ps-codes are not formalized."
