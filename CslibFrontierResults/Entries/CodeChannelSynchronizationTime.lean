/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelSynchronizationTime

/-!
# Collected results: Remark 4.1 over channels that depend on time
-/

register_result "channel-remark-4-1-time-limitation" where
  title := "Remark 4.1 needs more than stationarity, P0 and P3"
  topic := "formal languages"
  original := true
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Remark 4.1 (η = *), limitation",
      locator := "Section 4, p. 538" }
  ]
  theorems := [
    Cslib.Language.Channel.exists_not_isAdmissibleFor_of_isRightDecodable
  ]
  corollaries := [
    Cslib.Language.Channel.not_hasAdmissibleFactorizations_delayedOn,
    Cslib.Language.Channel.not_isContextIndependent_delayedOn,
    Cslib.Language.Channel.isRightDecodable_delayedOn
  ]
  review := .recorded
  scope := "Original counterexample on the channel model of p-channels-error-correcting-codes \
    and the definitions of channel-synchronization-decodability (finite messages, η = *). \
    Remark 4.1 of the source (p. 538, no proof given) says that if K is right \
    (γ, η)-decodable, then under the hypotheses of Definition 4.4 the factorization (x)(w') is \
    γ-admissible for (u)(w); channel-synchronization-decodability proves this for channels \
    whose relation ignores the times of instances. Here the time hypothesis is shown not to be \
    removable without replacement: over Bool, the channel delayedOn [0, 0] outputs every input \
    unchanged at its own time and the input 00 also one time unit late. It is stationary, \
    accepts every input and satisfies P0 and P3; the code {0} is (γ, *)-correcting and right \
    (γ, *)-decodable with every delay d; for d = 0, v = y = λ and u = u' = x = w = w' = 0 the \
    hypotheses of Remark 4.1 hold but (0)(0) is not γ-admissible for (0)(0), because 00 is \
    received at times (0, 1) while a single 0 is never delayed. The channel violates P1 and \
    P2, so it is not a P-channel: this does not refute Remark 4.1 for P-channels, the standing \
    assumption of §4; whether Remark 4.1 holds for every P-channel whose relation \
    depends on time is open here. Not covered: η = ω and η = ≤ω."
