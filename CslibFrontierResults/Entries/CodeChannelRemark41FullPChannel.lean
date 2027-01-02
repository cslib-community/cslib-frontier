/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelSynchronizationFullPChannel
import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaOnesInsertionPChannel

/-!
# Collected results: Remark 4.1 fails for P-channels in the sense of Definition 3.3
-/

register_result "channel-remark-4-1-full-p-channel-counterexample" where
  title := "Remark 4.1 fails for P-channels in the sense of Definition 3.3 (all word \
    schemata), η = *"
  topic := "formal languages"
  original := true
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Remark 4.1 (η = *), over P-channels (Definition 3.3)",
      locator := "Section 2, pp. 516–519; Section 3, pp. 522–524 (Definitions 3.1–3.3); \
        Section 4, p. 531 (Definition 4.1), p. 538 (Definition 4.4, Remark 4.1)" }
  ]
  theorems := [
    Cslib.Language.FullChannel.exists_isPChannel_not_isAdmissibleFor_of_isRightDecodable
  ]
  corollaries := [
    Cslib.Language.FullChannel.isPChannel_insertOnesEvenTail,
    Cslib.Language.FullChannel.hasAdmissibleFactorizations_insertOnesEvenTail,
    Cslib.Language.FullChannel.isContextIndependent_insertOnesEvenTail,
    Cslib.Language.FullChannel.insertOnesEvenTail_atTime_iff,
    Cslib.Language.FullChannel.isCorrecting_insertOnesEvenTail,
    Cslib.Language.FullChannel.isRightDecodable_insertOnesEvenTail
  ]
  review := .recorded
  scope := "Original counterexample (source corrected), on the model of Definitions 3.1–3.3 on the \
    instances of all word schemata (FullChannel, index sets finite, ω, −ω and ζ; entries on that \
    model: deletion-channel-all-schemata-p0-p2-p3 and deletion-channel-all-schemata-p-channel) and \
    the definitions of channel-synchronization-decodability (η = *). Remark 4.1 of the source (p. \
    538, no proof given) says that, with K, η, γ, x, u, w and w' as in Definition 4.4, if K is \
    right (γ, η)-decodable then (x)(w') is γ-admissible for (u)(w); the source assumes P-channels \
    throughout §4. The original channel insertOnesEvenTail over Bool inserts finitely many 1s into \
    a nonempty input; if the input ends with 0 and the output thus with 0 1^k, the output is \
    received at the time of sending, at any time if k = 0, and one time unit late if k is even; \
    otherwise at any time. Time differences are those of the instance origins (p. 517). It is a \
    P-channel in the sense of Definition 3.3 on all word schemata: stationary, accepts every \
    input, and satisfies P0–P3 in the unguarded form of the model (P1 with factorizations taken up \
    to ∼, as in Definition 2.1, p. 519): the output factorization cuts just after the images of \
    the last letters of the input factors. Definitions 4.1, 4.4 and 3.2 for finite messages are \
    applied to the part γ.toChannel of the channel on finite and right-infinite schemata. The code \
    {0} is (γ, *)-correcting and right (γ, *)-decodable with every positive delay; for every d ≥ \
    1, u = u' = 0, x = 01, v = 0^d (d codewords), y = 0^d 1, w = 0^d and w' = 0^d 11 satisfy all \
    hypotheses of Definition 4.4, but x w' = 0 1 0^d 11 is received one time unit late while 01 is \
    never received one time unit late for 0, so (x)(w') is not γ-admissible for (u)(w). The \
    erratum is relative to the time convention of Definition 3.2 as printed (p. 523), in which \
    every block is checked at the times of the whole words; the source warns that time is not \
    physical time (p. 524), and if block times were shifted by position, the hypothesis that \
    (x)(y) is admissible for (u)(v) would already fail. This removes the limitation of \
    channel-remark-4-1-p-channel-counterexample, whose channel acts on 𝓘(X^{≤ω}) only and has no \
    extension to a Definition 3.3 P-channel; the corrected statement (the remark up to times, over \
    every channel) is recorded there. Definition 4.4 takes d ∈ ℕ, the positive integers (p. 516); \
    d = 0 is not covered. Not covered: the η = ≤ω reading for this channel."
