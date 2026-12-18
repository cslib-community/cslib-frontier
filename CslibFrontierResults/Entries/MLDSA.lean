/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.MLDSA.FIPS204.Verification
import CslibFrontier.Crypto.Computational.MLDSA.ResponseBinding

/-!
# Collected results: ML-DSA (FIPS 204) verification extraction and Hermite-MSIS response binding
-/

register_result "mldsa-fips204-verification-extraction" where
  title := "FIPS 204 byte-level verification extracts a compressed self-target solution and \
    forks on distinct challenges"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.MLDSA.FIPS204.solves_extract_of_verify,
    Cslib.Crypto.MLDSA.FIPS204.succProbability_verify_le_seededSelfTarget,
    Cslib.Crypto.MLDSA.FIPS204.selfTarget_digest_fork
  ]
  scope := "Concrete byte-level verification soundness for the FIPS 204 ML-DSA verifier \
    (ML-DSA-44/65/87, Algorithm 3 / Algorithm 6 seed law) using SHAKE256/SHAKE128. \
    solves_extract_of_verify proves that any byte forgery accepted by FIPS204.verify yields a \
    compressed SelfTargetMSIS solution on the expanded matrix from the published 32-byte seed; \
    succProbability_verify_le_seededSelfTarget bounds the finite key-only forgery success \
    probability by the extracted seeded self-target game; selfTarget_digest_fork bounds the \
    classical self-target success probability over the three FIPS parameter sets via a forking \
    inequality in terms of the Module-SIS reduction success plus collisionMass (expandDigest s) \
    (for which the library currently gives only the trivial bound of 1). Replacing the seeded \
    matrix law by uniform-matrix hardness and full EUF-CMA with signing queries remain separate \
    steps."

register_result "mldsa-response-binding-hermite-msis" where
  title := "ML-DSA response-collision resistance reduces to Hermite Module-SIS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.MLDSA.negligible_responseCollisionGame_of_hermiteModuleSIS,
    Cslib.Crypto.MLDSA.succProbability_responseCollisionGame_le_hermite
  ]
  scope := "Concrete and uniform strict-PPT asymptotic response-binding theorem for ML-DSA \
    parameters P with Valid parameters and 4 * P.γ₂ < P.q: two distinct valid responses for the \
    same challenge yield a short Hermite Module-SIS solution of bound \
    max (2 * (P.γ₁ - P.β)) (4 * P.γ₂ + 2) (succProbability_responseCollisionGame_le_hermite), \
    giving negligible response-collision advantage under standard HermiteModuleSIS \
    (negligible_responseCollisionGame_of_hermiteModuleSIS)."
