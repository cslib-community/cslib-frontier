/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.KPlayerGame.NoSignalingRepetition
import CslibFrontier.Computability.PCP.KPlayerGame.NoSignalingCounterexample
import CslibFrontier.Computability.PCP.ParallelRepetition.Recursion
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling

/-!
# Collected results: no-signaling parallel repetition and multiplayer counterexamples

## References

* Uses `CslibFrontierResults.Registry` authored by Christian Reitwiessner.
-/

register_result "holenstein-2player-nosignaling-parallel-repetition" where
  title := "Holenstein two-player no-signaling parallel repetition theorem"
  topic := "nonlocal games"
  sources := [{ paper := Holenstein2009,
    theorem := "Lemma 2.1 eq. (2.4), Lemma 8.6, Theorem 9.3, and Lemmas 9.4-9.6",
    locator := "Theory of Computing 5(8), pp. 141-172 (2009), Section 2.1 p. 145, Section 8 \
      p. 161, and Section 9 pp. 164-166" }]
  theorems := [Cslib.PCP.KPlayerGame.noSignalingValue_pow_le,
    Cslib.PCP.KPlayerGame.noSignalingWinProb_pow_le]
  corollaries := [Cslib.Probability.PMF.exists_marginal_adjust_fst,
    Cslib.PCP.KPlayerGame.exists_noSignaling_round,
    Cslib.PCP.KPlayerGame.exists_powWinProbOn_insert_le_noSignaling,
    Cslib.PCP.ParallelRepetition.noSignaling_le_pow_of_step,
    Cslib.PCP.KPlayerGame.noSignalingValue_pow_le_of_le]
  review := .recorded
  scope := "Answer-size-independent bound (G.pow n).noSignalingValue <= \
    (1 - (1 - G.noSignalingValue)^2 / 1000)^n for every finite 2-player game G and n : Nat \
    (applying directly to ofTwoProverGame via KPlayerXORGame.twoPlayerAlph_finite)."

register_result "holmgren-yang-anticorrelation-separation" where
  title := "Holmgren-Yang k-player anti-correlation no-signaling vs honest-referee separation"
  topic := "nonlocal games"
  sources := [{ paper := HolmgrenYang2019,
    theorem := "Section 1.2.1 (3-player extension) and Section 4 Proposition 4.1 / Definition 4.2",
    locator := "ECCC Technical Report TR18-121 (2018, 25 pp.), Section 1.2.1 pp. 4-5 and \
      Section 4 pp. 10-11" }]
  theorems := [Cslib.PCP.KPlayerGame.honestRefereeNSValue_antiCorrelationGame,
    Cslib.PCP.KPlayerGame.subNoSignalingValue_antiCorrelationGame,
    Cslib.PCP.KPlayerGame.noSignalingValue_antiCorrelationGame,
    Cslib.PCP.KPlayerGame.one_third_mul_honestRefereeNSValue_le_noSignalingValue]
  corollaries := [Cslib.PCP.KPlayerGame.noSignalingValue_antiCorrelationGame_lt_one,
    Cslib.PCP.KPlayerGame.one_third_le_noSignalingValue_pow_antiCorrelationGame_three]
  review := .recorded
  scope := "For all k >= 2, antiCorrelationGame k has honestRefereeNSValue = subNoSignalingValue \
    = 1 and noSignalingValue = 2 / k (< 1 for k >= 3); for every 3-player game, \
    (1 / 3) * G.honestRefereeNSValue <= G.noSignalingValue."

register_result "holmgren-yang-3player-nosignaling-counterexample" where
  title := "Holmgren-Yang three-player non-decaying no-signaling parallel repetition counterexample"
  topic := "nonlocal games"
  sources := [{ paper := HolmgrenYang2019,
    theorem := "Proposition 6.1 and Construction 6.2",
    locator := "ECCC Technical Report TR18-121 (2018, 25 pp.), Section 6.1, pp. 20-21" }]
  theorems := [Cslib.PCP.KPlayerGame.noSignalingValue_pow_antiCorrelationGame_three,
    Cslib.PCP.KPlayerGame.two_thirds_le_noSignalingWinProb_antiCorrelationGame_three_pow]
  corollaries := [Cslib.PCP.KPlayerGame.noSignalingValue_antiCorrelationGame_three]
  review := .recorded
  scope := "Explicit Construction 6.2 no-signaling strategy showing \
    ((antiCorrelationGame 3).pow n).noSignalingValue = 2 / 3 for every n >= 1."

register_result "holmgren-yang-kplayer-nosignaling-counterexample" where
  title := "Holmgren-Yang non-decaying k-player no-signaling games for all k >= 3"
  topic := "nonlocal games"
  sources := [{ paper := HolmgrenYang2019,
    theorem := "Definition 6.3 and Theorem 4",
    locator := "ECCC Technical Report TR18-121 (2018, 25 pp.), Section 6.2, pp. 20-22" }]
  theorems := [Cslib.PCP.KPlayerGame.noSignalingValue_pow_nonDecayingNoSignalingGame,
    Cslib.PCP.KPlayerGame.exists_nonDecaying_noSignaling_game]
  corollaries := [Cslib.PCP.KPlayerGame.noSignalingValue_tensor,
    Cslib.PCP.KPlayerGame.noSignalingValue_distributedPow,
    Cslib.PCP.KPlayerGame.noSignalingValue_pow_nonDecayingNoSignalingGame_lt_one]
  review := .recorded
  scope := "Distributed repetition of antiCorrelationGame 3 with dummy-player padding yields \
    ((nonDecayingNoSignalingGame k).pow n).noSignalingValue = (2 / 3)^(k / 3) < 1 for k >= 3 \
    and all n >= 1."
