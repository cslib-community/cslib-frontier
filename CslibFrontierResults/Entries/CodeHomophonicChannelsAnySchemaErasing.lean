/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.HomophonicChannelsAnySchemaErasing

/-!
# Collected results: encodings of bi-infinite word schemata over erasing relations
-/

register_result "homophonic-encoding-erasing-all-schemata" where
  title := "f-encodings and the channel γ_{g,f} on word schemata of all index sets for erasing \
    relations, agreeing with the non-erasing definitions"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions 5.1 and 5.2 on all word schemata, including erasing f and g",
      locator := "Section 5, pp. 541–542" }
  ]
  theorems := [
    Cslib.Language.AnySchema.isPlacementEncoding_iff_isEncoding,
    Cslib.Language.FullChannel.placementGenerated_eq_generated,
    Cslib.Language.FullChannel.placementGenerated_ne_generated
  ]
  corollaries := [
    Cslib.Language.AnySchema.exists_isPlacement_iff_zetaFlatten,
    Cslib.Language.AnySchema.isPlacementEncoding_bi_nil,
    Cslib.Language.AnySchema.not_isEncoding_bi_nil,
    Cslib.Language.FullChannel.bi_mem_outputs_placementGenerated_nil,
    Cslib.Language.FullChannel.not_preservesFiniteness_placementGenerated,
    Cslib.Language.FullChannel.bi_not_mem_outputs_generated_nil
  ]
  review := .recorded
  scope := "In the channel model FullChannel (word schemata of every index set; Y is \
    inhabited). Defines f-encodings for every relation f ⊆ X × Y* (Definition 5.1, f given as \
    a map into languages) as AnySchema.IsPlacementEncoding: on finite, right-infinite and \
    left-infinite schemata it is AnySchema.IsEncoding of homophonic-channel-neg-omega-zeta; a \
    bi-infinite x is encoded by y when words φ(i) ∈ f(x(i)), i ∈ ℤ, are placed one after the \
    other in y at some time (AnySchema.IsPlacement), so [φ] may be finite or one-sided when \
    factors are empty. Defines γ_{g,f} (Definition 5.2) from it as \
    FullChannel.placementGenerated, for any map g : X → Y* (so λ ∈ K is allowed) and any f. \
    Both definitions agree with AnySchema.IsEncoding and FullChannel.generated when f and g are \
    non-erasing, which covers Proposition 5.1 and Theorem 5.2 of the source (K a ζ-code or an \
    η-code, f ⊆ X × Y⁺). Non-vacuity: if g(a) = λ and f relates a to a nonempty word w, the \
    empty input (the g-encoding of ⋯aaa⋯) has the bi-infinite output ⋯www⋯, so the channel \
    violates P0 and differs from FullChannel.generated. The existing definitions are kept and \
    not restated, because the Proposition 5.1 and Theorem 5.2 entries are stated for them. The \
    proofs are original; the chapter does not discuss erasing factors of bi-infinite schemata."
