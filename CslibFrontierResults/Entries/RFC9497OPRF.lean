/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec
import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.BatchedDLEQ
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.HonestServerReduction
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Security

/-!
# Collected results: RFC 9497 OPRF/VOPRF/POPRF specification, batched DLEQ, and UC security
-/

register_result "rfc9497-oprf-voprf-poprf-correctness" where
  title := "RFC 9497 OPRF, VOPRF, and POPRF honest blinding, evaluation, and finalization agree \
    with direct evaluation"
  topic := "cryptography"
  sources := [
    { paper := DavidsonFazHernandezSullivanWood2023,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.OPRF.RFC9497.finalize_blindEvaluate_eq_evaluate,
    Cslib.Crypto.Protocols.OPRF.RFC9497.voprfFinalize_voprfBlindEvaluate_eq_evaluate,
    Cslib.Crypto.Protocols.OPRF.RFC9497.poprfFinalize_poprfBlindEvaluate_eq_poprfEvaluate
  ]
  scope := "Exact honest-run algebraic correctness for all three RFC 9497 protocol modes over an \
    additive prime-order ZMod q-module G with nonzero generator g ≠ 0: OPRF (mode 0x00, 2HashDH), \
    VOPRF (mode 0x01, verifiable 2HashDH with BatchedDLEQ verification), and POPRF (mode 0x02, \
    3HashTDH with swapped-role DLEQ verification and tweaked key sk + H3 info), including exact \
    identity-element and zero-tweak rejection guards. Parameterized by abstract hash functions \
    (H1, H2, H3, DLEQHashes); concrete ciphersuite instantiations (P-256, ristretto255, etc.) \
    and RFC 9497 Appendix A KAT vectors remain separate."

register_result "rfc9497-batched-dleq-soundness-hvzk" where
  title := "RFC 9497 batched Chaum–Pedersen DLEQ satisfies completeness, 2-special soundness, \
    1/q batch soundness, and exact HVZK"
  topic := "cryptography"
  sources := [
    { paper := DavidsonFazHernandezSullivanWood2023,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.Protocols.OPRF.RFC9497.verifyProof_generateProof,
    Cslib.Crypto.Protocols.OPRF.RFC9497.batchedDLEQ_specialSoundness,
    Cslib.Crypto.Protocols.OPRF.RFC9497.computeComposites_falseBatch_prob_le,
    Cslib.Crypto.Protocols.OPRF.RFC9497.batchedDLEQ_honestVerifierZK
  ]
  scope := "Complete algebraic and probabilistic soundness properties of RFC 9497's batched \
    Chaum–Pedersen DLEQ proof system (ComputeComposites + GenerateProof / VerifyProof with \
    subtraction sign convention s = r - c * sk) over a prime-order ZMod q-module G: completeness \
    (verifyProof_generateProof), 2-special soundness extracting sk from any two distinct \
    challenges on a shared commitment (batchedDLEQ_specialSoundness), exact 1/q false-batch \
    composite soundness over uniform weights d (computeComposites_falseBatch_prob_le), and exact \
    honest-verifier zero-knowledge (batchedDLEQ_honestVerifierZK). Assumes an abstract challenge \
    map H_chal rather than concrete SHA-2/SHAKE random-oracle instantiation."

register_result "uc-2hashdh-oprf-concrete-all-corruptions" where
  title := "2HashDH OPRF satisfies concrete all-corruption UC security bounds reducing to Gap-CDH \
    and One-More Gap-DH"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.OPRF.advantage_oprf_all_corruptions
  ]
  scope := "Library-original concrete distinguishing-advantage bound between oprfReal and \
    (foprf, compSim (oprfSim F outBits) A) across every static corruption set C : Finset (Fin 2) \
    in this library's call-bounded pull-based programmable-RO UC word model over a \
    DecodablePrimeOrderGroupFamily F: exact 0 when the server is corrupted (0 ∈ C), tight \
    GapCDH advantage of oprfGapCDHRed plus (2 * q) / 2 ^ κ when C = ∅, and tight OneMoreGapDH \
    advantage of oprfOMGapDHRed plus q / 2 ^ κ when C = {1}. Covers static corruptions in the \
    single-session pull-based UC framework; asymptotic lifting for C = {1} rests on the library's \
    novel OneMoreGapDH assumption and is tracked in HonestServerReduction.lean."

register_result "uc-voprf-corrupt-server-security" where
  title := "Verifiable 2HashDH VOPRF achieves statistical corrupted-server UC security (≤ q / M)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_corruptServer_le,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_corruptServer_ucWithinCalls_dummy_indistinguishableWithin
  ]
  scope := "Library-original unconditional (zero computational hardness assumptions) \
    corrupted-server UC security for verifiable 2HashDH VOPRF (voprfReal vs fvoprf with voprfSim) \
    across static corruption sets C containing the server (0 ∈ C, covering C = {0} and \
    C = {0, 1}) in this library's call-bounded programmable-RO UC model over any \
    DecodablePrimeOrderGroupFamily F whose setup supports groups of order at least M κ > 0: any \
    environment making at most q challenge-bearing queries distinguishes real from ideal with \
    advantage at most q / M κ. Honest-server UC realizations (C = ∅, C = {1}) remain separate."
