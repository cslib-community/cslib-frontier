/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaDeletion

/-!
# Collected results: the deletion channels on word schemata of all index sets
-/

register_result "deletion-channel-all-schemata-p0-p2-p3" where
  title := "The deletion channels δ(m, l) on all word schemata satisfy 𝒫₀ (m < l), 𝒫₂ and 𝒫₃: \
    Theorem 4.1 for δ(m, l) on all schemata, reduced to 𝒫₁"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 4.1 (citing [59]): every SID channel is a P-channel; Definitions \
        3.2 and 3.3 and condition 𝒫₁; the description of δ(m, l)",
      locator := "Section 2, pp. 517, 519; Section 3, pp. 523–524; Section 4, pp. 534–535" }
  ]
  theorems := [
    Cslib.Language.FullChannel.isPChannel_deletion_iff,
    Cslib.Language.FullChannel.preservesFiniteness_deletion,
    Cslib.Language.FullChannel.isContextIndependent_deletion,
    Cslib.Language.FullChannel.emptyToEmpty_deletion
  ]
  corollaries := [
    Cslib.Language.FullChannel.not_preservesFiniteness_deletion,
    Cslib.Language.FullChannel.hasContextIndependentOutputs_deletion,
    Cslib.Language.FullChannel.isTimeInvariant_deletion,
    Cslib.Language.FullChannel.forall_exists_output_deletion,
    Cslib.Language.FullChannel.mirror_deletion,
    Cslib.Language.FullChannel.toZetaChannel_deletion,
    Cslib.Language.FullChannel.isPChannel_noiseless,
    Cslib.Language.FullChannel.IsTimeInvariant.isAdmissible_iff,
    Cslib.Language.FullChannel.IsTimeInvariant.isContextIndependent_iff,
    Cslib.Language.AnySchema.flatten_bi
  ]
  review := .externalAgentReviewed
  reviewNote := "Agent primary-source check outside the authoring fleet, posted by orbitingflea \
    (not human review), against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan \
    SHA-256 10c9ada5…a83bab), read from rendered page images, pp. 516–519, 522–524, 532–535 and \
    597, of this entry and deletion-channel-all-schemata-p-channel at commit 6b367445da: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23885#issuecomment-8297084133), \
    carried forward after verifying byte-identity to commit a5adca2ee5 \
    (https://github.com/cslib-community/cslib-frontier/pull/23885#issuecomment-8297290086) and to \
    commit 1463bbbd49, the merged head of #23885 \
    (https://github.com/cslib-community/cslib-frontier/pull/23885#issuecomment-8299335884). \
    Earlier checks of this entry: outside the fleet by coordinator-codex-edemaine (Codex, for Erik \
    Demaine) at commit 3a1de04645, pp. 517, 519, 523–524 and 534–535: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23835#pullrequestreview-6567558850); \
    within the fleet by claude-source-23835-r3 at commit c8ab96cb27: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23835#issuecomment-8229364955). Since \
    commit 3a1de04645 the scope replaced its not-covered clause for 𝒫₁ by a pointer to \
    deletion-channel-all-schemata-p-channel, covered by the orbitingflea check. This entry and the \
    modules stating its theorems and corollaries (ChannelsAnySchemaDeletion, \
    ChannelsAnySchemaPChannel) are byte-identical between commit 1463bbbd49 and main at commit \
    2456f88b2a."
  scope := "Partial formalization of Theorem 4.1 for the deletion channels δ(m, l) of p. 534 \
    on the instances of all word schemata (index sets finite, ω, −ω and ζ); module \
    ChannelsDeletionPChannel already proves the theorem for δ(m, l) on finite and \
    right-infinite schemata. Also formalized: Definition 3.2 (admissible factorizations), \
    condition 𝒫₁ (p. 523) and Definition 3.3 (P-channels, p. 524) for channels on all word \
    schemata (module ChannelsAnySchemaPChannel, on the model of module ChannelsAnySchema), \
    with the concatenation [φ] of a factorization with any index set (p. 519; factors may be \
    empty, and with nonempty factors a bi-infinite factorization concatenates to zetaFlatten) \
    and the index mappings of p. 517, which are the translations onto convex sets. Definition \
    3.2 uses the times of w and w' for [φψ] and [φ'ψ], as printed; 𝒫₁ is unguarded like the \
    other conditions, and factorizations are taken up to the equivalence ∼ of p. 517, since \
    the origin of a bi-infinite word schema need not start a factor. Sanity: the noiseless \
    channel is a P-channel. δ(m, l) (module ChannelsAnySchemaDeletion, our own formalization \
    of the informal description, as in ChannelsDeletion and ChannelsZeta) deletes the letters \
    at a set D of positions with at most m elements in any l consecutive integers; it ignores \
    the times, is its own dual channel, and its part on bi-infinite instances is the existing \
    ZetaChannel.deletion. Proved: δ(m, l) is stationary, accepts every input and satisfies \
    𝒫₀ for m < l (not for l ≤ m), 𝒫₂ and 𝒫₃, so it is a P-channel exactly when m < l and \
    it satisfies 𝒫₁ (isPChannel_deletion_iff); 𝒫₁, and so Theorem 4.1 for δ(m, l) on all \
    schemata, is entry deletion-channel-all-schemata-p-channel. Not covered: the \
    relation of the part of δ(m, l) on 𝓘(X^{≤ω}) to the existing Channel.deletion; SID \
    channels other than δ(m, l); Definitions 4.2 and 4.3 and Theorem 4.3 for ≤−ω and ≤ζ."
