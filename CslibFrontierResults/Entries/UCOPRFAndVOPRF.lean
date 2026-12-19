/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.DiffieHellman.OneMoreGapDH
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.HonestServerReduction

/-!
# Collected results: Concrete Gap-CDH / One-More Gap-DH and UC `2HashDH` OPRF
-/

register_result "one-more-gap-dh-concrete-reduction" where
  title := "Concrete strict oracle-PPT reduction from word-level Gap-CDH to One-More Gap \
    Diffie–Hellman"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_gapCDHWordGame_le_oneMoreGapDH,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPTOn_gapCDHToOneMoreGapDH
  ]
  corollaries := [
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage_guessZero,
    Cslib.Crypto.DecodablePrimeOrderGroupFamily.oneMoreGapDHAdvantage_guessZero_const
  ]
  review := .recorded
  reviewNote := "Recorded from CslibFrontier/Crypto/Computational/DiffieHellman/OneMoreGapDH.lean \
    (#18016). Original formalization (background: KatzLindell2020, 3rd ed., §12.4.4, p. 434, for \
    Gap-CDH and the fixed-base DDH oracle O_y; background: JareckiKiayiasKrawczyk2014). Registers \
    only the unconditional concrete reduction and strict oracle-PPT witness (asymptotic \
    corollaries resting on the library-novel assumption OneMoreGapDH are omitted from the results \
    inventory per assumptions policy); kept at .recorded pending independent review."
  scope := "Over any DecodablePrimeOrderGroupFamily F and arbitrary setup law \
    setup : ℕ → PMF F.Desc (background: KatzLindell2020 §12.4.4, p. 434, for Gap-CDH / O_y), \
    succProbability_gapCDHWordGame_le_oneMoreGapDH bounds Gap-CDH success by the One-More Gap-DH \
    advantage of the certified uniform strict oracle-PPT reduction gapCDHToOneMoreGapDH \
    (isOraclePPTOn_gapCDHToOneMoreGapDH) plus the exact expected inverse group order from the \
    zero-key guesser oneMoreGapDHGuessZero (oneMoreGapDHAdvantage_guessZero). Asymptotic \
    implications assuming the library-novel assumption F.OneMoreGapDH are omitted."

register_result "uc-2hashdh-oprf-all-corruptions" where
  title := "All-corruption concrete UC security bounds for 2HashDH OPRF in the pull-based \
    programmable-RO UC model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.OPRF.advantage_oprf_all_corruptions,
    Cslib.Crypto.Protocols.UC.OPRF.advantage_oprf_dummy_all_corruptions
  ]
  review := .recorded
  reviewNote := "Recorded from \
    CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/HonestServerReduction.lean (#18016). \
    Original formalization in this library's local pull-based programmable-RO UC model \
    (background: JareckiKiayiasKrawczyk2014, uninspected locally, and Canetti2020); registers the \
    concrete bounds only (omitting the asymptotic corollary over the library-novel assumption \
    OneMoreGapDH); kept at .recorded pending independent review."
  scope := "Original local-model concrete UC security bounds for 2HashDH OPRF (oprfReal vs ideal \
    foprf with black-box simulator compSim (oprfSim F outBits) A, or oprfSim F outBits against the \
    dummy adversary) across all four static corruption sets C ∈ {∅, {0}, {1}, {0, 1}} over any \
    DecodablePrimeOrderGroupFamily F. Quantifies over arbitrary q-query-bounded absorbed \
    executions with computationally unbounded local participants (no PPT hypothesis or WordPort \
    restriction; separate from the omitted asymptotic theorems and the strict oracle-PPT reduction \
    certificates in GapCDHPPT.lean and OneMoreGapDHPPT.lean): bounds real-vs-ideal UC advantage by \
    0 for corrupted server (0 ∈ C), Gap-CDH success of oprfGapCDHRed + 2 * q / 2 ^ κ for C = ∅, \
    and One-More Gap-DH advantage of oprfOMGapDHRed + q / 2 ^ κ for C = {1}. Stated in this \
    library's pull-based programmable-RO UC model (no equivalence to ITM UC Canetti2020 or \
    JareckiKiayiasKrawczyk2014 is claimed)."
