/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.HomophonicChannelsAnySchemaPChannel

/-!
# Collected results: P1 and P2 for homophonic channels on word schemata of all index sets
-/

register_result "homophonic-channel-p1-p2-all-schemata" where
  title := "The channel γ_{g,f} satisfies the guarded conditions P1 and P2 on word schemata of \
    all index sets"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Conditions P1 and P2 (p. 523) on all word schemata; Proposition 5.1 (P1 and \
        P2) on all word schemata",
      locator := "Section 3, p. 523; Section 5, p. 543" }
  ]
  theorems := [
    Cslib.Language.FullChannel.hasAdmissibleFactorizationsOnInputs_generated,
    Cslib.Language.FullChannel.isContextIndependentOnInputs_generated
  ]
  corollaries := [
    Cslib.Language.FullChannel.not_hasAdmissibleFactorizations_generated,
    Cslib.Language.FullChannel.HasAdmissibleFactorizations.onInputs,
    Cslib.Language.FullChannel.IsContextIndependent.onInputs,
    Cslib.Language.AnySchema.IsEncoding.append_eq,
    Cslib.Language.IsZetaCode.equiv_of_flatten_equiv,
    Cslib.Language.AnySchema.isEncoding_iff_exists_isPlacement
  ]
  review := .recorded
  scope := "In the channel model FullChannel of the entry channel-all-schemata-proposition-4-1 \
    (word schemata of every index set; Y is inhabited), defines the inputs S(π₂(γ)) of a \
    channel and the conditions P1 and P2 with the guards of p. 523: P1 for factorizations over \
    a set Y of nonempty words whose finite word schemata are inputs, P2 for contexts u, w that \
    are inputs and a word schema uvw with an output. The unguarded forms of module \
    ChannelsAnySchemaPChannel imply the guarded ones; γ_{g,f} can fail the unguarded P1 (a \
    factorization of an input into words that are no inputs): for X = Unit, g(()) = 00 and \
    f(()) = {00} it does (not_hasAdmissibleFactorizations_generated). The guarded forms of the \
    model on finite and right-infinite word schemata (entry homophonic-channel-correcting) are \
    separate definitions and are not bridged to these. Proposition 5.1 for P1 and P2 on all word \
    schemata: γ_{g,f} satisfies the guarded P1 if g(X) is a ζ-code and f is non-erasing (f ⊆ \
    X × Y⁺), and the guarded P2 if g ⊆ f and f is non-erasing. The source assumes a ζ-code K \
    with a bijection g; injectivity of g is not used. The proofs are original: P1 regroups the \
    encoding of a source message along the factorization and aligns sources by the uniqueness \
    of ζ-code factorizations, P2 splits encodings of concatenations."
