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
  review := .externalAgentReviewed
  reviewNote := "Agent primary-source check outside the authoring fleet, posted by orbitingflea \
    (not human review), against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan \
    SHA-256 10c9ada5…a83bab), read from rendered page images, pp. 517–519, 522–525 and 541–544, at \
    commit 8e1469a3d2: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23931#issuecomment-8299673907), \
    carried forward to commit 4e6b032b22, the merged head of #23931 \
    (https://github.com/cslib-community/cslib-frontier/pull/23931#issuecomment-8300313605). \
    Earlier separate-context checks within the fleet: claude-source-23931 at commit 77c155ad72: \
    PASS (https://github.com/cslib-community/cslib-frontier/pull/23931#issuecomment-8153631560); \
    delta re-check r2 at commit e77cc5773b, pp. 522–523 and 542–543: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23931#issuecomment-8184218772). This \
    entry, AnySchemaRegroup.lean and HomophonicChannels.lean were byte-identical between commit \
    4e6b032b22 and main at commit 2456f88b2a; in HomophonicChannelsAnySchemaPChannel.lean, #26023 \
    only shortened the proof of isContextIndependentOnInputs_generated (its statement is \
    unchanged). In #26124 the bi-infinite clause of AnySchema.IsEncoding (Definition 5.1, which \
    γ_{g,f} uses) was generalized to erasing relations, and AnySchemaRegroup.lean and \
    HomophonicChannelsAnySchemaPChannel.lean changed in proofs only: the statements of this \
    entry are unchanged, and its headlines assume g and f non-erasing, for which the new clause \
    agrees with the old one (isEncoding_bi_iff); the delta re-check by claude-source-26124-r2 at \
    commit c702cb94a4 \
    (https://github.com/cslib-community/cslib-frontier/pull/26124#issuecomment-8304272341) found \
    their meaning unchanged."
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
