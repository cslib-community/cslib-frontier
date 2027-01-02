/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.HomophonicChannelsAnySchemaBounded

/-!
# Collected results: homophonic channels for the bounded index sets
-/

register_result "homophonic-channel-bounded-index-sets" where
  title := "The channel γ_{g,f}: f is uniquely η-decodable iff some g(X) is \
    (γ_{g,f}, η)-correcting, for η ∈ {≤ω, ≤−ω, ≤ζ}"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definition 5.3 and Theorem 5.2 for η ∈ {≤ω, ≤−ω, ≤ζ}",
      locator := "Section 5, pp. 543–544" }
  ]
  theorems := [
    Cslib.Language.Homophonic.isLeOmegaUniquelyDecodable_iff_exists_isLeOmegaCorrecting,
    Cslib.Language.Homophonic.IsLeOmegaUniquelyDecodable.isLeOmegaCorrecting_generated,
    Cslib.Language.Homophonic.isLeNegOmegaUniquelyDecodable_iff_exists_isLeNegOmegaCorrecting,
    Cslib.Language.Homophonic.IsLeNegOmegaUniquelyDecodable.isLeNegOmegaCorrecting_generated,
    Cslib.Language.Homophonic.isLeZetaUniquelyDecodable_iff_exists_isLeZetaCorrecting,
    Cslib.Language.Homophonic.IsLeZetaUniquelyDecodable.isLeZetaCorrecting_generated
  ]
  corollaries := [
    Cslib.Language.Homophonic.isLeOmegaUniquelyDecodable_iff,
    Cslib.Language.Homophonic.isLeNegOmegaUniquelyDecodable_iff,
    Cslib.Language.Homophonic.isLeZetaUniquelyDecodable_iff,
    Cslib.Language.Homophonic.isLeOmegaUniquelyDecodable_of_isLeOmegaCorrecting,
    Cslib.Language.Homophonic.isLeNegOmegaUniquelyDecodable_of_isLeNegOmegaCorrecting,
    Cslib.Language.Homophonic.isLeZetaUniquelyDecodable_of_isLeZetaCorrecting,
    Cslib.Language.FullChannel.IsCorrecting.toChannel
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source checks (Claude Code, within the authoring \
    fleet; not human review) against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; \
    scan SHA-256 10c9ada5…a83bab), read from rendered page images. Full six-point check by \
    claude-source-26124 at commit 13ad29b5c9300ceb4f46afa85740b968b26457b0, pp. 518–520, 525–526, \
    531 and 541–544: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/26124#issuecomment-8303522284); delta \
    re-check by claude-source-26124-r2 at commit c702cb94a4ca07153a2216430c6681ea691f5b9f, after \
    Definition 5.1 (AnySchema.IsEncoding) was generalized to erasing relations, pp. 519 and \
    541–544: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/26124#issuecomment-8304272341). The \
    statements of this entry and the definitions they use are unchanged since commit c702cb94a4. \
    Delta re-check by claude-source-26124-r3 (separate context, within the fleet) at commit \
    77bb5233044c0b9b929b38f7aefc0db1b40651d8, the merged head of #26124 (merge commit e573efe157), \
    of the changes since commit c702cb94a4, pp. 519 and 541–544: PASS for this entry \
    (https://github.com/cslib-community/cslib-frontier/pull/26124#issuecomment-8305062079). It \
    confirms that the statements of this entry are textually unchanged since commit c702cb94a4 \
    (only private helpers dropped a non-erasing hypothesis). This entry file and the modules it \
    imports are byte-identical between commit 77bb523304 and main at commit e1f62b7762, except for \
    new lemmas added later to Channels.lean, ChannelSynchronization.lean and \
    OmegaSequence/Flatten.lean (one new private import, a rewrapped docstring), with no existing \
    statement changed."
  scope := "In the channel model FullChannel (word schemata of every index set; Y is \
    inhabited), with the f-encodings AnySchema.IsEncoding and the channel γ_{g,f} \
    FullChannel.generated of the entry homophonic-channel-neg-omega-zeta, and the \
    (γ, η)-correcting codes for the bounded index sets of ChannelsAnySchemaBoundedCorrecting \
    (a ≤θ-code is a θ-code there). Definition 5.3 for η ∈ {≤ω, ≤−ω, ≤ζ}: every word schema \
    of Y^η is an f-encoding of at most one word schema of X^η, up to equivalence (X^{≤ω}: finite \
    or right-infinite; X^{≤−ω}: finite or left-infinite; X^{≤ζ}: all); as in the entries for \
    the unbounded η, only uniqueness is required, existence being automatic for f ⊆ X × Y⁺. \
    Unique ≤θ-decodability is shown equivalent to unique θ'-decodability for every unbounded \
    θ' ≤ θ (unique *-decodability forces f non-erasing, so encodings keep the type of the index \
    set). Theorem 5.2 for η ∈ {≤ω, ≤−ω, ≤ζ}: for f with nonempty images, f is uniquely \
    η-decodable iff g(X) is (γ_{g,f}, η)-correcting for some injective g, and every g ⊆ f \
    works when f is uniquely η-decodable. As in the unbounded entries, the source's bijection \
    onto an η-code is an injective g, with the η-code property part of η-correcting. No \
    non-erasing hypothesis on f is needed (the source has f ⊆ X × Y⁺): the component η = * \
    provides it. The proofs reduce to the unbounded cases of homophonic-channel-correcting and \
    homophonic-channel-neg-omega-zeta through P0 for γ_{g,f} and the splitting lemmas \
    FullChannel.isLeOmegaCorrecting_iff and its ≤−ω, ≤ζ versions; they are original, the source \
    proving all η at once."
