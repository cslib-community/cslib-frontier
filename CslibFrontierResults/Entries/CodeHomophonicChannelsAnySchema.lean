/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.HomophonicChannelsAnySchema

/-!
# Collected results: homophonic channels on word schemata of all index sets
-/

register_result "homophonic-channel-neg-omega-zeta" where
  title := "The channel γ_{g,f} on word schemata of all index sets: f is uniquely η-decodable \
    iff some g(X) is (γ_{g,f}, η)-correcting, for η ∈ {−ω, ζ}"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions 5.1 and 5.2 on all word schemata; Proposition 5.1 (P0, P3 and \
        stationarity) on all word schemata; Definition 5.3 and Theorem 5.2 for η ∈ {−ω, ζ}",
      locator := "Section 5, pp. 541–544" }
  ]
  theorems := [
    Cslib.Language.Homophonic.isNegOmegaUniquelyDecodable_iff_exists_isNegOmegaCorrecting,
    Cslib.Language.Homophonic.IsNegOmegaUniquelyDecodable.isNegOmegaCorrecting_generated,
    Cslib.Language.Homophonic.isZetaUniquelyDecodable_iff_exists_isZetaCorrecting,
    Cslib.Language.Homophonic.IsZetaUniquelyDecodable.isZetaCorrecting_generated,
    Cslib.Language.FullChannel.isStationary_generated,
    Cslib.Language.FullChannel.preservesFiniteness_generated,
    Cslib.Language.FullChannel.emptyToEmpty_generated
  ]
  corollaries := [
    Cslib.Language.Homophonic.isZetaUniquelyDecodable_of_isZetaCorrecting,
    Cslib.Language.Homophonic.isNegOmegaUniquelyDecodable_iff,
    Cslib.Language.Homophonic.isZetaUniquelyDecodable_singleton_iff,
    Cslib.Language.FullChannel.isNegOmegaCorrecting_generated_iff,
    Cslib.Language.FullChannel.outputs_toChannel_generated,
    Cslib.Language.FullChannel.mem_outputs_generated,
    Cslib.Language.AnySchema.isEncoding_neg_iff,
    Cslib.Language.AnySchema.IsEncoding.bi_of_equiv,
    Cslib.Language.AnySchema.isEncoding_bi_iff,
    Cslib.Language.AnySchema.isEncoding_bi_nil,
    Cslib.Language.FullChannel.bi_mem_outputs_generated_nil,
    Cslib.Language.FullChannel.not_preservesFiniteness_generated
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source checks (Claude Code, within the authoring \
    fleet; not human review) against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; \
    scan SHA-256 10c9ada5…a83bab), read from rendered page images. Full check by \
    claude-source-23886 at commit f5f4200484, pp. 517–520, 523–524, 531 and 541–545: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23886#issuecomment-8151156282); \
    re-check r2 at commit 48af0d58a6: FAIL on scope text \
    (https://github.com/cslib-community/cslib-frontier/pull/23886#issuecomment-8184238972); delta \
    re-check r3 at commit 39fd25b32f, pp. 531 and 541–544: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23886#issuecomment-8184311663). \
    Changes after commit 39fd25b32f, up to commit 4e6b032b22 (the merged head of #23931): the \
    scope says the Theorem 5.2 headlines (not all headlines) assume f non-erasing, the wording r3 \
    itself proposed as optional point O3, and it points to homophonic-channel-p1-p2-all-schemata \
    for 𝒫₁ and 𝒫₂ on all schemata, a cross-reference checked outside the fleet by orbitingflea at \
    commit 8e1469a3d2 \
    (https://github.com/cslib-community/cslib-frontier/pull/23931#issuecomment-8299673907) and \
    carried forward to commit 4e6b032b22 \
    (https://github.com/cslib-community/cslib-frontier/pull/23931#issuecomment-8300313605). In \
    #26124, Definition 5.1 changed: the bi-infinite clause of AnySchema.IsEncoding was generalized \
    to erasing relations (the concatenations [φ] up to equivalence), the cited corollary \
    isZetaUniquelyDecodable_singleton_iff gained the hypothesis that g is non-erasing, four \
    corollaries were added and the scope was rewritten; the Proposition 5.1 and Theorem 5.2 \
    headline statements are textually unchanged. Delta re-check by claude-source-26124-r2 \
    (separate context, within the fleet) at commit c702cb94a4ca07153a2216430c6681ea691f5b9f, pp. \
    519 and 541–544: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/26124#issuecomment-8304272341). At \
    that commit outputs_toChannel_generated also assumed g non-erasing; a later commit of #26124 \
    removed that hypothesis again (its statement is the one on main, proved for erasing g too) and \
    the scope sentence calling it required. The definitions and all other statements of this entry \
    are unchanged since commit c702cb94a4. Delta re-check by claude-source-26124-r3 (separate \
    context, within the fleet) at commit 77bb5233044c0b9b929b38f7aefc0db1b40651d8, the merged head \
    of #26124 (merge commit e573efe157), of the changes since commit c702cb94a4, pp. 519 and \
    541–544: PASS for this entry \
    (https://github.com/cslib-community/cslib-frontier/pull/26124#issuecomment-8305062079). This \
    entry file and the modules it imports are byte-identical between commit 77bb523304 and main at \
    commit e1f62b7762, except for new lemmas added later to Channels.lean and \
    OmegaSequence/Flatten.lean (one new private import, a rewrapped docstring), with no existing \
    statement changed."
  scope := "In the channel model FullChannel of the entry channel-all-schemata-proposition-4-1 \
    (word schemata of every index set; Y is inhabited), defines f-encodings of all word schemata \
    (Definition 5.1, the relation f ⊆ X × Y* given as a map into languages, possibly erasing): a \
    left-infinite schema is encoded by left-infinite concatenations ending at position 0, a \
    bi-infinite schema by the concatenations [φ] (AnySchema.flatten), up to shift, which are \
    finite or one-sided when all factors, or all factors on one side, are empty \
    (isEncoding_bi_nil); for non-erasing f they are the bi-infinite concatenations zetaFlatten φ \
    (isEncoding_bi_iff). The Theorem 5.2 headlines assume f non-erasing and get g non-erasing \
    from g ⊆ f or the η-code property; the bridge corollary \
    isZetaUniquelyDecodable_singleton_iff assumes g non-erasing, while \
    outputs_toChannel_generated holds for all g and f. Defines the channel γ_{g,f} on \
    all word schemata (Definition 5.2, g any map X → Y*, so λ ∈ K is allowed, inputs and outputs \
    taken at any time); if g(a) = λ and f relates a to a nonempty word w, the empty input has the \
    bi-infinite output ⋯www⋯ (bi_mem_outputs_generated_nil), so P0 fails without g non-erasing \
    (not_preservesFiniteness_generated). Defines unique η-decodability for η = −ω and η = ζ \
    (Definition 5.3; for η = ζ the decoded schema is unique up to shift, and for a non-erasing map \
    f it is IsUniquelyZetaDecodable). \
    Proposition 5.1 on all word schemata: γ_{g,f} is stationary and satisfies P3 (no hypotheses) \
    and P0 (g and f non-erasing). P1 and P2 are not in this entry: on finite and right-infinite \
    word schemata they are in the entry homophonic-channel-correcting, which is the restriction \
    of γ_{g,f} described by outputs_toChannel_generated, and on all word schemata, in the guarded \
    form of p. 523, in the entry homophonic-channel-p1-p2-all-schemata. Theorem 5.2 for η = −ω \
    and η = ζ: for f non-erasing with nonempty images, f is uniquely \
    η-decodable iff g(X) is (γ_{g,f}, η)-correcting for some injective g; the second statement \
    (every g ⊆ f works) is proved too. The source asks for a bijection g onto an η-code; here \
    injectivity is proved and the η-code property is part of η-correcting. The case −ω is reduced \
    to the case ω of homophonic-channel-correcting by reversal; the case ζ is proved directly. \
    Both proofs are original adaptations of the source's proof. Definition 4.1 (p. 531) is stated \
    for P-channels; (γ_{g,f}, ζ)-correcting follows Theorem 5.2 as printed, for a channel that \
    need not be a P-channel (p. 542). The bounded index sets of Definition 5.3 and Theorem 5.2 \
    are in the entry homophonic-channel-bounded-index-sets."
