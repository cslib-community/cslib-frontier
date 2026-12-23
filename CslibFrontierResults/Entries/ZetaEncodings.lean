/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ZetaEncodings

/-!
# Collected results: unique decodability of encodings of left- and bi-infinite words
-/

register_result "unique-neg-omega-and-zeta-decodability-of-encodings" where
  title := "An encoding is uniquely (−ω)- or ζ-decodable iff it is injective with a (−ω)- or \
    ζ-code as image"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions 5.1, 5.3 and Theorem 5.1, η = −ω and η = ζ, with the note after \
        Theorem 5.1",
      locator := "Section 5, pp. 541–544, with the word schemata of Section 2, pp. 517–519" }
  ]
  theorems := [
    Cslib.Language.injective_flatten_map_reverse_iff,
    Cslib.Language.isUniquelyZetaDecodable_iff
  ]
  corollaries := [
    Cslib.Language.IsUniquelyZetaDecodable.injective_flatten_map,
    Cslib.Language.IsUniquelyZetaDecodable.injective_flatten_map_reverse
  ]
  review := .recorded
  scope := "For a map `f : β → List α` with nonempty values over an inhabited alphabet `α`. \
    η = −ω: a left-infinite word `⋯ x(-1) x(0)` is the ω-sequence `s` with `s k = x(-k)`, and \
    its encoding read from the right is `(s.map fun b => (f b).reverse).flatten`; the index \
    set −ω admits no nontrivial shift, so unique decodability is injectivity of this map, \
    which holds iff `f` is injective and `Set.range f` is a (−ω)-code (`IsNegOmegaCode`, \
    defined by reversal). η = ζ: bi-infinite words are maps `ℤ → α` up to shift; \
    `IsUniquelyZetaDecodable f` says that whenever `f ∘ x` and `f ∘ x'` are ζ-factorizations \
    of the same bi-infinite word over `Set.range f` (the f-encodings of Definition 5.1), `x` \
    and `x'` differ by a shift; this holds iff `f` is injective and `Set.range f` is a ζ-code. \
    The corollaries are the note after Theorem 5.1 for ζ over ω and −ω. Only mappings `f` are \
    covered (as in Theorem 5.1), not relations; the bounded variants ≤ω, ≤−ω, ≤ζ are not \
    formalized."

register_result "block-codes-are-neg-omega-codes" where
  title := "Block codes are (−ω)-codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Example 3.1(2), (−ω) half",
      locator := "Section 3, p. 525" }
  ]
  theorems := [
    Cslib.Language.isNegOmegaCode_of_forall_length_eq
  ]
  review := .recorded
  scope := "A language whose words all have the same positive length is a (−ω)-code \
    (`IsNegOmegaCode`, defined by reversal), over an inhabited alphabet. The ω half is \
    `Cslib.Language.isOmegaCode_of_forall_length_eq` in entry `omega-codes-are-codes`."
