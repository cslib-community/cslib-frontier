/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.Encoded.Decode
import CslibFrontier.Privacy.DifferentialPrivacy.SyntheticDataHardness

/-!
# Collected results: computational hardness of differentially private synthetic data
-/

register_result "vadhan2016-synthetic-data-hardness" where
  title := "Computational hardness of differentially private synthetic data for 3-way conjunctions \
    and 2-way marginals from one-way functions"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 6.2 Theorem 6.12 (with Section 1.3 conjunctions and Section 6.2 \
        single-query warm-up)",
      locator := "August 9, 2016 tutorial manuscript, §1.3 printed p. 5 (PDF p. 6) and §6.2 \
        printed pp. 56–58 (PDF pp. 57–59)" }
  ]
  theorems := [
    Cslib.Privacy.not_syntheticMechanism_twoWayMarginals_vadhan612,
    Cslib.Privacy.not_syntheticMechanism_twoWayMarginals_of_oneWay,
    Cslib.Privacy.not_syntheticMechanism_threeWayConjunctions_of_oneWay,
    Cslib.Privacy.not_syntheticMechanism_singleQuery_of_oneWay
  ]
  corollaries := [
    Cslib.Privacy.not_syntheticMechanism_twoWayMarginals_of_eufCMA,
    Cslib.Privacy.not_syntheticMechanism_threeWayConjunctions_of_eufCMA,
    Cslib.Privacy.not_syntheticMechanism_singleQuery_of_eufCMA,
    Cslib.Privacy.prob_extract_mem_dataset_le,
    Cslib.Privacy.syntheticQueryAvg_datasetRows,
    Cslib.PCP.Encoded.exists_levinGapMaxTwoSAT,
    Cslib.PCP.Encoded.exists_levinGapThreeSAT
  ]
  review := .recorded
  scope := "Models uniform strict PPT synthetic-data mechanisms M : (ℕ × List (List Bool)) → \
    ProbComp (List (List Bool)) satisfying IsPPTOn encDatasetInput \
    (encList encBits) M (taking dimension d in unary and the encoded n(d)-row dataset of d-bit \
    strings, so runtime is polynomial in d and n(d)) for any unary poly-time positive dataset size \
    n : ℕ → ℕ with ∀ d, 1 ≤ n d (avoiding degenerate n = 0 empirical averages) and nonempty \
    synthetic outputs zHat ≠ [] (IsAccurateFor). Exact t-way conjunctions tWayConjunctions d t \
    match Vadhan2016 §1.3 (printed p. 5) via Cslib.BitString.PartialAssignment (Fin d) with \
    ρ.support.card = t. Proves the DP anti-copying bound prob_extract_mem_dataset_le \
    (Pr[∃ i, extract (M x) = some m_i] ≤ n * (exp ε / 2 ^ κ + δ)), the single-query warm-up \
    (Vadhan2016 §6.2, p. 57, any additive error α < 1), 3-way conjunction hardness (Vadhan2016 \
    §6.2, pp. 57–58, additive error α = 1 / 2 ^ 81 via Cslib.PCP.Encoded.exists_levinGapThreeSAT), \
    and full Theorem 6.12 for 2-way marginals (Vadhan2016 §6.2, p. 56, additive error \
    α = 1 / 2 ^ 83 via Cslib.PCP.Encoded.exists_levinGapMaxTwoSAT using the 10-clause \
    Garey–Johnson–Stockmeyer gadget), instantiated from any uniform Cslib.Crypto.OneWay function \
    via Cslib.Crypto.OneWay.exists_eufCMA (Rompel). General theorems cover any ε : ℝ, \
    δ : ℕ → ℝ≥0∞, and 0 < p_acc with n d * δ d ≤ c_δ < p_acc; \
    not_syntheticMechanism_twoWayMarginals_vadhan612 specializes to ε = 1, δ d = 1 / (10 * n d), \
    p_acc = 1 / 2. Discloses the printed arithmetic typo in Vadhan2016 §6.2 (printed p. 57 / PDF \
    p. 58) writing n · (e^ε / 2^d + δ) < 1/20 for ε = 1 and δ = 1/(10 n), whereas \
    n · (1/(10 n)) = 1/10 > 1/20; the actual bound 1/10 + n · e / 2^κ approaches 1/10 < 1/2 and \
    still contradicts accuracy probability 1/2 (indeed any p_acc > 1/10)."
