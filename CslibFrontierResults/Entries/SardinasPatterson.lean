/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.SardinasPatterson

/-!
# Collected results: Sardinas–Patterson decision procedure for finite word codes
-/

register_result "sardinas-patterson-finite-word-codes" where
  title := "Sardinas–Patterson decision procedure for unique decodability of finite word codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 3.2 (finite-language, unrestricted-concatenation specialization)",
      locator := "Vol. 1, Ch. 8, §3, p. 527; the specialization is named in §4, p. 533" },
    { paper := SardinasPatterson1953,
      theorem := unverified,
      locator := "pp. 104–108" }
  ]
  theorems := [
    Cslib.Language.isUniquelyDecodable_iff_not_isResidual_nil,
    Cslib.Language.sardinasPatterson_eq_true_iff
  ]
  corollaries := [
    Cslib.Language.isResidual_nil_iff_exists_mem,
    Cslib.Language.reachResiduals_fixpoint,
    Cslib.Language.mem_reachResiduals,
    Cslib.Language.initialResiduals_eq_empty_iff,
    Cslib.Language.reachResiduals_eq_empty_iff
  ]
  review := .recorded
  scope := "Proves the Sardinas–Patterson characterization for arbitrary languages \
    `S : Set (List α)` over an arbitrary alphabet `α` against Mathlib's \
    `InformationTheory.IsUniquelyDecodable S` (injectivity of `List.flatten` on lists of \
    codewords, excluding `[] ∈ S` and accepting `∅`), together with a terminating executable \
    finite residual search (`sardinasPatterson` and computable `Decidable` instance \
    `instDecidableIsUniquelyDecodableFinset`) for any finite code `C : Finset (List α)` with \
    `[DecidableEq α]`, and its prefix-code specialization (`initialResiduals_eq_empty_iff`, \
    `reachResiduals_eq_empty_iff`). Formalizes the finite-language, unrestricted-concatenation \
    specialization of Theorem 3.2 noted in Jürgensen and Konstantinidis (1997, Section 4, \
    p. 533). Their Theorem 3.2 (p. 527) decides, given a DFA for K ⊆ X⁺, whether K is an \
    η-code; the *-codes are the uniquely decodable languages. SardinasPatterson1953 was not \
    locally inspected."
