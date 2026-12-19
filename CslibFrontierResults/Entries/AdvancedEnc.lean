/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.AdvancedEnc.FunctionalEncryption
import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE
import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE
import CslibFrontier.Crypto.Computational.AdvancedEnc.BroadcastAndWitness

/-!
# Functional Encryption (IPFE), Attribute-Based Encryption, Broadcast & Witness Encryption
-/

register_result "ddh-ipfe-selective-ind-cpa" where
  title := "DDH-based Inner-Product Functional Encryption: correctness and selective IND-CPA"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AdvancedEnc.ipfeDecryptWord_ipfeEncryptWith,
    Cslib.Crypto.AdvancedEnc.ipfeFE_correct,
    Cslib.Crypto.AdvancedEnc.isPPT_ipfeToDDHDistinguisher,
    Cslib.Crypto.AdvancedEnc.ddhRandomGame_ipfeToDDHDistinguisher_false_eq_true,
    Cslib.Crypto.AdvancedEnc.advantage_ipfeSelectiveGame_le,
    Cslib.Crypto.AdvancedEnc.DDH.ipfe_selectiveINDCPA
  ]
  scope := "Library-original formalization of 1-slot DDH-based Inner-Product Functional Encryption \
    over an arbitrary PrimeOrderGroupFamily and arbitrary setup law setup : ℕ → PMF F.Desc with \
    any unary polytime dimension schedule ℓ : ℕ → ℕ. Strict-PPT algorithms ipfeSetup, ipfeKeyGen, \
    ipfeEncrypt, and ipfeDecryptWord recover F.encode d (⟨y, x⟩ • g) exactly (ipfeFE_correct). \
    The uniform strict-PPT DDH reduction ipfeToDDHDistinguisher satisfies exact vanishing in \
    DDH-Random and yields concrete selective IND-CPA advantage bound Adv_DDH(B_false) + \
    Adv_DDH(B_true) + 6 / 2 ^ n (strictly < 1 for n ≥ 3), implying IPFESelectiveINDCPA under \
    PrimeOrderGroupFamily.DDH. Background design inspired by Abdalla–Bourse–De Caro–Pointcheval \
    (PKC 2015); paper locators were not verified against a PDF."

register_result "fe-selective-sim-to-ind-cpa-concrete" where
  title := "Concrete SIM-to-IND-CPA advantage reduction for selective functional encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AdvancedEnc.advantage_feSelectiveExperiment_le_sim,
    Cslib.Crypto.AdvancedEnc.isPPT_selectiveToSimAdversary
  ]
  scope := "Library-original concrete two-query reduction showing that for any word-level \
    functional encryption scheme E, functionality F, challenge validity predicate valid, and \
    selective IND-CPA adversary A, the selective IND-CPA advantage is bounded by the sum of the \
    real-vs-ideal simulation advantages of A.toSimAdversary false and A.toSimAdversary true \
    against any simulator Sim, with uniform strict (oracle) PPT certificate \
    isPPT_selectiveToSimAdversary."

register_result "abe-collusion-attack-and-fe-embeddings" where
  title := "KP-ABE and CP-ABE functional-encryption embeddings and 2-key collusion attack"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AdvancedEnc.KPABE.toFE_correct_iff,
    Cslib.Crypto.AdvancedEnc.CPABE.toFE_correct_iff,
    Cslib.Crypto.AdvancedEnc.KPABE.admissible_iff_fe_admissible,
    Cslib.Crypto.AdvancedEnc.CPABE.admissible_iff_fe_admissible,
    Cslib.Crypto.AdvancedEnc.naiveSplitCPABE_correct,
    Cslib.Crypto.AdvancedEnc.naiveSplitCPABE_collusionAdversary_admissible,
    Cslib.Crypto.AdvancedEnc.naiveSplitCPABE_collusionAttack_advantage
  ]
  scope := "Library-original formalization of canonical KP-ABE and CP-ABE with monotone access \
    policies, exact embeddings into Cslib.Crypto.FE, collusion-resistant adaptive IND-CPA games, \
    and a concrete honest-correct public-key additive-splitting CP-ABE scheme (naiveSplitCPABE) \
    broken with exact Experiment.advantage = 1 by an individually admissible 2-key collusion \
    attacker querying [false] and [true] against challenge policy a₀ ∧ a₁."

register_result "broadcast-and-witness-encryption" where
  title := "Broadcast encryption BGW bridge and witness encryption soundness guard"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AdvancedEnc.bgwBroadcastEnc_correct,
    Cslib.Crypto.AdvancedEnc.bgwBroadcastEnc_decrypt_notMem,
    Cslib.Crypto.AdvancedEnc.bgwBroadcastEnc_body_uniform,
    Cslib.Crypto.AdvancedEnc.witnessHolder_advantage_eq_one,
    Cslib.Crypto.AdvancedEnc.classicalIdealWE_correct,
    Cslib.Crypto.AdvancedEnc.classicalIdealWE_sound
  ]
  scope := "Library-original formalization of canonical BroadcastEnc with a syntactically \
    punctured public-key bridge to Cslib.Crypto.BGWBroadcastEnc (exact recipient correctness, \
    excluded-user collapse, and uniform target-group payload distribution), together with \
    canonical WitnessEnc showing that the NO-instance soundness guard x ∉ LanguageOf R is \
    universally necessary (any correct scheme gives a witness-holder exact advantage 1 on YES \
    instances) and inhabited non-vacuously by classicalIdealWE."
