/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelSynchronizingPairs

/-!
# Collected results: uniform synchronization and synchronizing pairs over a channel
-/

register_result "channel-synchronizing-pairs" where
  title := "Uniform (γ, *)-synchronization via (γ, *)-synchronizing pairs over a channel \
    (Theorem 4.3, η = *, time-independent channels)"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 4.3 (η = *), for channels that ignore the times of instances",
      locator := "Section 4, pp. 536–537" }
  ]
  theorems := [
    Cslib.Language.Channel.exists_isUniformlySynchronous_iff,
    Cslib.Language.Channel.IsUniformlySynchronous.hasSynchronizingPairs,
    Cslib.Language.Channel.HasSynchronizingPairs.isUniformlySynchronous
  ]
  corollaries := [
    Cslib.Language.Channel.hasSynchronizingPairs_noiseless_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21373 at commit \
    dc68d17539 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. \
    522–523 and 531–537 from rendered page images; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/21373#issuecomment-7996904960; agent \
    review, not human review."
  scope := "On the channel model of p-channels-error-correcting-codes with Definitions 4.2 and \
    4.3 (η = *) from channel-synchronization-decodability: K is uniformly (γ, *)-synchronous for \
    some delay iff, for some n, every pair (x, y) with (x)(y) γ-admissible for (w₁)(w₂), \
    w₁, w₂ ∈ S(Kⁿ), is (γ, *)-synchronizing (statement (b), Channel.HasSynchronizingPairs). \
    As in the source's proof, (a) with delay n gives (b) with the same n, and (b) with n gives \
    (a) with delay 2n. Hypotheses: the source assumes a P-channel and a (γ, *)-correcting code. \
    (a) ⇒ (b) is proved when different messages over K have disjoint sets of outputs and γ \
    ignores the times of instances (Channel.IgnoresTime, as for Remark 4.1 in \
    channel-synchronization-decodability): the source's proof shows that each block of \
    (u)(xy)(v) is an output on the corresponding block of (z₁)(w₁w₂)(z₂), and for \
    time-dependent channels the admissibility of Definition 3.2 also refers to the times of the \
    block xy, which the argument does not control; whether (a) ⇒ (b) holds for time-dependent \
    P-channels is not settled here. (b) ⇒ (a) is proved over any channel with property 𝒫₁ \
    (and 𝒫₃, used only for n = 0) for K not containing the empty word. For the noiseless \
    channel, statement (b) is the noiseless statement of uniformly-synchronous-codes \
    (Cslib.Language.exists_isUniformlySynchronous_iff), and Definition 4.2 is noiseless uniform \
    synchronization (Channel.isUniformlySynchronous_noiseless_iff). Not formalized: \
    η ∈ {≤ω, ≤-ω, ≤ζ}."
