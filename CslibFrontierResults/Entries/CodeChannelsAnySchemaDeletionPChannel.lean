/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaDeletionPChannel

/-!
# Collected results: the deletion channels on word schemata of all index sets are P-channels
-/

register_result "deletion-channel-all-schemata-p-channel" where
  title := "The deletion channels δ(m, l) on all word schemata satisfy 𝒫₁ and, for m < l, are \
    P-channels: Theorem 4.1 for δ(m, l) on all schemata"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 4.1 (citing [59]): every SID channel is a P-channel; condition 𝒫₁ and \
        Definition 3.3",
      locator := "Section 2, pp. 517, 519; Section 3, pp. 523–524; Section 4, pp. 534–535" }
  ]
  theorems := [
    Cslib.Language.FullChannel.isPChannel_deletion,
    Cslib.Language.FullChannel.hasAdmissibleFactorizations_deletion
  ]
  corollaries := [
    Cslib.Language.AnySchema.exists_isPlacement_flatten,
    Cslib.Language.AnySchema.IsPlacement.segment,
    Cslib.Language.AnySchema.IsPlacement.of_isDeletionOf,
    Cslib.Language.FullChannel.IsDeletionOf.restrict
  ]
  review := .externalAgentReviewed
  reviewNote := "Agent primary-source check outside the authoring fleet, posted by orbitingflea \
    (not human review), against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8; scan \
    SHA-256 10c9ada5…a83bab), read from rendered page images, pp. 516–519, 522–524, 532–535 and \
    597, of this entry and deletion-channel-all-schemata-p0-p2-p3 at commit 6b367445da: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23885#issuecomment-8297084133), \
    carried forward after verifying byte-identity to commit a5adca2ee5 \
    (https://github.com/cslib-community/cslib-frontier/pull/23885#issuecomment-8297290086) and to \
    commit 1463bbbd49, the merged head of #23885 \
    (https://github.com/cslib-community/cslib-frontier/pull/23885#issuecomment-8299335884). \
    Earlier separate-context check within the fleet by claude-source-23885 at commit f48ceee70c, \
    pp. 516–519, 523–524 and 534–535: PASS \
    (https://github.com/cslib-community/cslib-frontier/pull/23885#issuecomment-8151062832). This \
    entry and the modules stating its theorems and corollaries (ChannelsAnySchemaDeletionPChannel, \
    AnySchemaPlacement, ChannelsAnySchemaPChannel) are byte-identical between commit 1463bbbd49 \
    and main at commit 2456f88b2a."
  scope := "Theorem 4.1 for the deletion channels δ(m, l) of p. 534 on the instances of all \
    word schemata (index sets finite, ω, −ω and ζ), in the model of entry \
    deletion-channel-all-schemata-p0-p2-p3, which proves the other conditions of Definition \
    3.3 and reduces the theorem to 𝒫₁ (isPChannel_deletion_iff). Proved: δ(m, l) satisfies the \
    unguarded 𝒫₁ of p. 523 for all m and l, factorizations of bi-infinite word schemata taken \
    up to ∼; so for m < l, δ(m, l) is a P-channel. The output factorization has the index set \
    of the input factorization, and its factor at k lists the output letters that come from \
    the input factor at k, so it may be empty; it is a factorization over ⟨Y⟩_γ, whose \
    members may be empty. Tools: the factors of a factorization of any \
    index set are placed one after the other in its concatenation (module \
    AnySchemaPlacement), and a deletion cuts such a placement of the input into a placement \
    of the output. Not covered: SID channels other than δ(m, l); the relation of the part of \
    δ(m, l) on 𝓘(X^{≤ω}) to the existing Channel.deletion; Definitions 4.2 and 4.3 and \
    Theorem 4.3 for ≤−ω and ≤ζ."
