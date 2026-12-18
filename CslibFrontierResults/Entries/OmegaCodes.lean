/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.OmegaCodes
import CslibFrontier.Computability.Languages.Code.Synchronization

/-!
# Collected results: ω-codes
-/

register_result "omega-codes-are-codes" where
  title := "Every ω-code is a code, and prefix codes are ω-codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions 3.4–3.5, Proposition 3.1 (𝒦_ω ⊊ 𝒦_*, 𝒦_−ω ⊊ 𝒦_*), \
        Example 3.1(2)–(4)",
      locator := "Section 3, pp. 525–527, Section 6, p. 550, and Section 7, p. 559" }
  ]
  theorems := [
    Cslib.Language.IsOmegaCode.isUniquelyDecodable,
    Cslib.Language.IsPrefixFree.isOmegaCode,
    Cslib.Language.IsNegOmegaCode.isUniquelyDecodable,
    Cslib.Language.isOmegaCode_and_isNegOmegaCode_incomparable
  ]
  corollaries := [
    Cslib.Language.isOmegaCode_of_forall_length_eq,
    Cslib.Language.isUniquelyDecodable_omegaCodeExample,
    Cslib.Language.not_isOmegaCode_omegaCodeExample,
    Cslib.Language.isOmegaCode_oneZeroOne_zeroOne,
    Cslib.Language.isNegOmegaCode_oneZeroOne_zeroOne,
    Cslib.Language.IsSuffixFree.isNegOmegaCode,
    Cslib.Language.isNegOmegaCode_omegaCodeExample
  ]
  review := .recorded
  scope := "Defines ω-codes (`IsOmegaCode K`: `[] ∉ K` and `ωSequence.flatten` is injective on \
    ω-sequences of codewords) over an inhabited alphabet, using Cslib's ω-sequences. Proves the \
    inclusion 𝒦_ω ⊆ 𝒦_* of Proposition 3.1, that prefix codes of nonempty words and block \
    codes of positive length are ω-codes, and Example 3.1(4): `{0, 01, 11}` over `Bool` is a \
    code but not an ω-code, so the inclusion is proper; Example 3.1(3) that `{101, 01}` is an \
    ω-code and a (−ω)-code. (−ω)-codes are defined by reversal (`IsNegOmegaCode K` iff the \
    reversals of the words of `K` form an ω-code, i.e. left-infinite words are read from the \
    right); every \
    (−ω)-code is a code, suffix codes are (−ω)-codes, and `{0, 01, 11}` and its reversal show \
    that ω-codes and (−ω)-codes are incomparable (§7, p. 559). Equivalence of factorizations is \
    plain equality of ω-sequences here, which agrees with the source's notion for right-infinite \
    words. The ζ-codes, the inclusions 𝒦_ζ ⊆ 𝒦_ω, 𝒦_−ω of Proposition 3.1, and the claim \
    of Example 3.1(3) that `{101, 01}` is also a ζ-code are not formalized."

register_result "codes-via-periodic-infinite-words" where
  title := "A language is a code iff periodic infinite words have few factorizations"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 3.1",
      locator := "Section 3, p. 527" }
  ]
  theorems := [
    Cslib.Language.isUniquelyDecodable_iff_forall_subsingleton_factorizations,
    Cslib.Language.isUniquelyDecodable_iff_forall_finite_factorizations,
    Cslib.Language.isUniquelyDecodable_iff_forall_finite_factorizations_append
  ]
  corollaries := [
    Cslib.Language.finite_factorizations_of_isUniquelyDecodable
  ]
  review := .recorded
  scope := "For a language `K` of nonempty words over an inhabited alphabet, with \
    `factorizations K s` the set of ω-sequences of words of `K` concatenating to `s`, proves \
    that `K` is uniquely decodable iff (b) `u^ω` has at most one factorization for every \
    `u = U.flatten` with `U` a nonempty list of codewords, iff (c) `u^ω` has finitely many \
    factorizations for every nonempty `u`, iff (d) `x v^ω` has finitely many factorizations for \
    all `x` and nonempty `v`. The source's side conditions `u^ω ∈ K^ω` and `u v^ω ∈ K^ω` in \
    (c), (d) are dropped, since otherwise the set of factorizations is empty."

register_result "unique-omega-decodability-of-encodings" where
  title := "An encoding is uniquely ω-decodable iff it is injective with an ω-code as image"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 5.1, η = ω",
      locator := "Section 5, p. 544" }
  ]
  theorems := [
    Cslib.Language.injective_flatten_map_iff
  ]
  review := .recorded
  scope := "For a map `f : β → List α` with nonempty values, proves that encoding ω-sequences \
    over `β` letter by letter (`s ↦ (s.map f).flatten`) is injective if and only if `f` is \
    injective and `Set.range f` is an ω-code. The case η = * is \
    `Cslib.Language.injective_languageHom_lift_iff`; the cases η = −ω, ζ and the bounded \
    variants are not formalized."

register_result "finite-deciphering-delay-omega-codes" where
  title := "A finite language has finite deciphering delay iff it is an ω-code"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definition 4.4 (noiseless channel, η = *), Theorem 4.5",
      locator := "Section 4, pp. 538–539" }
  ]
  theorems := [
    Cslib.Language.exists_hasDecipheringDelay_iff_isOmegaCode
  ]
  corollaries := [
    Cslib.Language.HasDecipheringDelay.isOmegaCode,
    Cslib.Language.IsOmegaCode.exists_hasDecipheringDelay,
    Cslib.Language.hasDecipheringDelay_zero_iff
  ]
  review := .recorded
  scope := "Defines deciphering delay `d` for the noiseless channel (`HasDecipheringDelay K d`: \
    if a codeword followed by `d` codewords is a prefix of a codeword followed by codewords, \
    the two first codewords agree) and proves that a finite language of nonempty words has \
    finite deciphering delay iff it is an ω-code. The direction from finite delay to ω-code is \
    proved for arbitrary languages; the converse uses Kőnig's lemma \
    (`exists_seq_forall_proj_of_forall_finite`). Also proves that delay `0` characterizes \
    prefix codes. The source's class `𝓛_rdecodable` is the class of codes with some finite \
    delay, i.e. `∃ d, HasDecipheringDelay K d`."

register_result "uniformly-synchronous-codes" where
  title := "Uniformly synchronous codes: synchronizing pairs and deciphering delay"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions 4.2–4.3, Theorems 4.3–4.4, and Example 4.2 (noiseless channel, \
        η = *)",
      locator := "Section 4, pp. 535–539" }
  ]
  theorems := [
    Cslib.Language.exists_isUniformlySynchronous_iff,
    Cslib.Language.IsUniformlySynchronous.hasDecipheringDelay
  ]
  corollaries := [
    Cslib.Language.IsUniformlySynchronous.isOmegaCode,
    Cslib.Language.IsUniformlySynchronous.reverse,
    Cslib.Language.IsUniformlySynchronous.isNegOmegaCode,
    Cslib.Language.isUniformlySynchronous_example42
  ]
  review := .recorded
  scope := "For the noiseless channel and finite messages, defines uniform synchronization with \
    delay `n` (`IsUniformlySynchronous K n`) and synchronizing pairs (`IsSynchronizingPair`), \
    proves that `K` is uniformly synchronous for some delay iff for some `n` every pair of \
    products of `n` codewords is synchronizing (Theorem 4.3; the converse direction uses delay \
    `2n`, as in the source's proof), and that a uniformly \
    synchronous uniquely decodable `K` with delay `n` has deciphering delay `n` (Theorem 4.4). \
    Consequently such codes of nonempty words are ω-codes and, by reversal symmetry, \
    (−ω)-codes. For Example 4.2, proves that `{0001, 01011}` is uniformly synchronous with \
    delay `1` for the noiseless channel; its noisy-channel part, P-channels with noise in \
    general, and the cases η ≠ * are not formalized."

register_result "circular-codes-uniformly-synchronous" where
  title := "A finite code is circular iff it is uniformly synchronous"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Condition (C_circular) and Corollary 6.1",
      locator := "Section 6, pp. 556–557" }
  ]
  theorems := [
    Cslib.Language.isCircularCode_iff_exists_isUniformlySynchronous
  ]
  corollaries := [
    Cslib.Language.IsCircularCode.exists_isUniformlySynchronous,
    Cslib.Language.IsUniformlySynchronous.isCircularCode,
    Cslib.Language.IsCircularCode.isUniquelyDecodable,
    Cslib.Language.IsUniformlySynchronous.mono
  ]
  review := .recorded
  scope := "Defines circular codes by the source's condition (C_circular) (`IsCircularCode`: no \
    nonempty word `w` shorter than a codeword `v₀` with `w u₀ ⋯ u_{n-1} = v₀ ⋯ v_{m-1} w`) and \
    proves, for the noiseless channel and finite messages, that a finite code of nonempty \
    words is circular iff it is uniformly synchronous for some delay. The direction from \
    uniform synchronization to circularity is proved for arbitrary codes; the converse uses \
    finiteness through a pigeonhole argument on (codeword, offset) pairs. Also proves that \
    circular languages of nonempty words are codes. `IsCircularCode` constrains only nonempty \
    codewords, so it is invariant under adding `[]` (`IsCircularCode (insert [] K) ↔ \
    IsCircularCode K`); the results that need a code assume `[] ∉ K` or unique decodability \
    separately. The source cites [107] for the corollary and [4] for a proof; Theorem 6.3 \
    (self-correcting decoding automata) is not formalized."
