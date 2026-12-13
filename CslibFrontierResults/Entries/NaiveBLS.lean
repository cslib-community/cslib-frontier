/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.WordAggregateSignature.BLS

/-! # Naive BLS aggregate signatures and the rogue-key attack -/

register_result "naive-bls-rogue-key" where
  title := "Naive BLS aggregate signatures fail ASIG under rogue-key attack"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023,
      theorem := "Attack Game 15.2 / Definition 15.5",
      locator := "Version 0.6, Section 15.5.2 (eqs. (15.10), (15.12), pp. 630–632)" }
  ]
  theorems := [
    Cslib.Crypto.WordAggregateSignatureScheme.not_asig_naiveBLS
  ]
  corollaries := [
    Cslib.Crypto.WordAggregateSignatureScheme.aggregateVerify_aggregate_naiveBLS,
    Cslib.Crypto.WordAggregateSignatureScheme.isOraclePPT_rogueKeyForger,
    Cslib.Crypto.WordAggregateSignatureScheme.succProbability_asigGame_rogueKeyForger
  ]
  review := .agentReviewed
  reviewNote := "Non-author agent review (agent review, not human review; rev-7876-10158 and \
    delta review jetski-636e-rev-10158) checked BonehShoup2023 Version 0.6 PDF Section 15.5.2 \
    (eq. (15.10), p. 630), Section 15.5.2.1 (eq. (15.12), p. 631), and Section 15.5.2.2 \
    (Attack Game 15.2 / Definition 15.5, p. 632) against Decodable, naiveBLS, rogueKeyForger, \
    and not_asig_naiveBLS."
  scope := "Formalizes naive BLS aggregate signatures (naiveBLS, without message augmentation or \
    proofs of possession) as a WordAggregateSignatureScheme over any BiDecodablePairingGroupFamily \
    P, deterministic polynomial-time group schedule d : ℕ → P.G₀.Desc, and deterministic \
    polynomial-time hash H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'. Honest aggregation \
    completeness (aggregateVerify_aggregate_naiveBLS) holds for equal-length valid signature \
    vectors whose public keys carry matching parameter tag n. The uniform strict oracle-PPT \
    adversary rogueKeyForger (defined over any PairingGroupFamily) publishes pk₂ = skAdv • g₁ + \
    (q - 1) • pk and wins Attack Game 15.2 with exact success probability 1 at every security \
    parameter n (succProbability_asigGame_rogueKeyForger), refuting \
    WordAggregateSignatureScheme.ASIG (not_asig_naiveBLS). Single-user BLS EUF-CMA is in \
    CslibFrontier.Crypto.Computational.Pairing.BLSSecurity; rogue-key defenses (message \
    augmentation and proofs of possession, BonehShoup2023 Section 15.5.3) are out of scope."
