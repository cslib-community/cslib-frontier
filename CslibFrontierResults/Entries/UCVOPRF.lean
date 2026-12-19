/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Security

/-!
# Collected results: statistical corrupted-server UC security for verifiable 2HashDH VOPRF
-/

register_result "uc-voprf-corrupt-server-security" where
  title := "Verifiable 2HashDH VOPRF achieves statistical corrupted-server UC security (≤ q / M)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_corruptServer_le,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_corruptServer_ucWithinCalls_dummy_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_corruptServer_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_corruptServer_dummy_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_bothCorrupt_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_bothCorrupt_dummy_indistinguishableWithin
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.VOPRF.prob_isForgingChal_le,
    Cslib.Crypto.Protocols.UC.VOPRF.prob_zkCollision_le,
    Cslib.Crypto.Protocols.UC.VOPRF.voprfBadGame_corruptServer_succWithin,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_indistinguishableWithin_of_bad_succWithin,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_dummy_indistinguishableWithin_of_badDummy
  ]
  review := .recorded
  reviewNote := "Consolidated from \
    CslibFrontier/Crypto/Protocols/UC/Constructions/UCVOPRF/Security.lean (#18005, #18111, \
    #18207). Original local-model concrete security bounds (internal game-hop uses \
    Identical-Until-Bad as in BonehShoup2023 Theorem 4.7, printed p. 136 / PDF p. 152; \
    background references JareckiKiayiasKrawczyk2014, ChaumPedersen1992, FiatShamir1986, and IETF \
    RFC 9497 mode 0x01 are not inspected locally here); kept at .recorded pending independent \
    review."
  scope := "Library-original unconditional (zero computational hardness assumptions) \
    corrupted-server UC security for verifiable 2HashDH + Fiat–Shamir Chaum–Pedersen DLEQ VOPRF \
    (voprfReal vs key-committed ideal fvoprf with voprfSim, computationally unbounded local \
    participants) across static corruption sets C containing the server (0 ∈ C, covering C = {0} \
    and C = {0, 1}) in this library's call-bounded pull-based programmable-RO UC model over any \
    DecodablePrimeOrderGroupFamily F whose setup supports groups of order at least M κ > 0: any \
    adversary/environment making at most q challenge-bearing queries (deliverToClient or hashChal) \
    distinguishes real from ideal with advantage at most q / M κ (and exact 0 when C = {0, 1}), \
    backed by exact 1 / q single-query Fiat–Shamir DLEQ soundness (prob_isForgingChal_le), the \
    ≤ |S| / q DLEQ commitment-collision bound (prob_zkCollision_le), and the until-bad \
    Game.IndistinguishableWithin reductions. Honest-server UC realizations (C = ∅, C = {1}) remain \
    separate."
