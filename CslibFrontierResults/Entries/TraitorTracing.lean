/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.TraitorTracing

/-!
# Collected results: Traitor tracing and computational lower bounds for differential privacy
-/

register_result "vadhan2016-traitor-tracing" where
  title := "Traitor tracing (Chor–Fiat–Naor + Boneh–Shaw from one-way functions) and \
    computational lower bounds for answering counting queries under differential privacy"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 6.1 Definitions 6.1–6.3, Theorem 6.4, Theorem 6.5, and Corollary 6.6",
      locator := "August 9, 2016 tutorial manuscript, §6.1, printed pp. 51–54 (PDF pp. 52–55)" }
  ]
  theorems := [
    Cslib.Privacy.TraitorTracingScheme.statelessTraceFailure_le_statefulTraceFailure,
    Cslib.Privacy.traitorTracing_dp_tradeoff_sum,
    Cslib.Privacy.traitorTracing_dp_tradeoff_strong_sum,
    Cslib.Privacy.not_isPPT_dp_countingQueries_of_uniformStatefulSecure,
    Cslib.Privacy.not_isPPT_dp_countingQueries_of_uniformStronglyStatefulSecure,
    Cslib.Privacy.cfn_isUniformStronglyStatefulSecure,
    Cslib.Privacy.exists_uniformStatefulTraitorTracing_of_oneWay,
    Cslib.Privacy.not_isPPT_dp_countingQueries_of_oneWay,
    Cslib.Privacy.not_isPPT_dp_countingQueries_rat_of_oneWay
  ]
  corollaries := [
    Cslib.Privacy.isUsefulDecryptor_iff_prob_eq_one,
    Cslib.Privacy.TraitorTracingScheme.statefulTraceFailure_le_add,
    Cslib.Privacy.traitorTracing_dp_sum_step,
    Cslib.Privacy.UniformStatefulTraitorTracing.IsStronglyStatefulSecure.isStatefulSecure,
    Cslib.Privacy.cfnScheme_isCorrect,
    Cslib.Privacy.cfn_statefulCompletenessFailure_eq_zero,
    Cslib.Privacy.computableInPolyTime_cfnDec,
    Cslib.Privacy.computableInPolyTime_roundRatAnswer,
    Cslib.Privacy.roundRatAnswer_of_abs_lt_half,
    Cslib.Privacy.roundRatAnswer_of_abs_sub_one_lt_half
  ]
  review := .recorded
  scope := "Discrete PMF and uniform strict-PPT multi-tape Turing machine formalization of \
    Vadhan (2016) §6.1 (Definitions 6.1–6.3, Theorem 6.4, Theorem 6.5, Corollary 6.6). Abstract \
    traitor-tracing schemes (TraitorTracingScheme) model setup, encryption, decryption, and both \
    stateless-pirate (Definition 6.2) and stateful-pirate (Definition 6.3, StatefulTracer) \
    tracing, proving statelessTraceFailure_le_statefulTraceFailure. Quantitative Theorem 6.5 \
    (traitorTracing_dp_tradeoff_sum and traitorTracing_dp_tradeoff_strong_sum) connects any \
    (ε, δ)-DP counting-query mechanism under HammingAdjacent on n users to stateful tracing \
    failure on coalitions of size n inside an (n + 1)-user scheme; the uniform strict-PPT \
    counterparts (not_isPPT_dp_countingQueries_of_uniformStatefulSecure and \
    not_isPPT_dp_countingQueries_of_uniformStronglyStatefulSecure) rule out uniform strict-PPT \
    mechanisms (¬ IsPPTOn) with polynomially roundable answers (including binary-rational \
    ℤ × ℕ) at ε = 1, δ = 1 / (10 n(d)), and error < 1 / 2 (at failure probability β = 0 under \
    Definition 6.3 IsStatefulSecure, or any constant β < 9 / 10 under IsStronglyStatefulSecure). \
    Theorem 6.4 (cfn_isUniformStronglyStatefulSecure and \
    exists_uniformStatefulTraitorTracing_of_oneWay) constructs a uniform strongly stateful-pirate \
    secure traitor-tracing scheme directly from Cslib.Crypto.OneWay via \
    OneWay.exists_pseudorandomFunction, multi-key PRF security \
    (PseudorandomFunctionOver.multiKey), and Chor–Fiat–Naor per-user encryption over Boneh–Shaw \
    fingerprinting codes (bonehShawCode_isStronglySecure), proving deterministic zero \
    completeness failure and negligible false-accusation soundness via a 3-hop hybrid \
    (multi-key PRF → ideal random tables → one-time pads up to nonce collision → ideal column \
    permutation + Boneh–Shaw soundness). Corollary 6.6 (not_isPPT_dp_countingQueries_of_oneWay \
    and not_isPPT_dp_countingQueries_rat_of_oneWay) composes Theorems 6.4 and 6.5. Explicit \
    model shifts relative to the manuscript: (1) concrete Theorem 6.4 and Corollary 6.6 \
    instantiate the fingerprinting code with the formalized Boneh–Shaw code (bonehShawCode), \
    giving query count cfnQueryCount n d = (n d + 1) * 2 * (n d)² * (⌊log₂(d + 2)⌋ + 1)² = \
    Õ(n(d)³ · (log d)²) rather than Vadhan's cited Tardos Õ(n²) code (Theorem 5.18 is not \
    formalized); (2) each user's secret key encodeUserKey n i sk prefixes the d-bit PRF key with \
    its (⌊log₂(n(d) + 1)⌋ + 1)-bit user index so cfnDec takes only (key, ct), giving key length \
    d + ⌊log₂(n(d) + 1)⌋ + 1 rather than literally d bits; (3) Theorem 6.5 is polymorphic in any \
    (Q, evalQ, compile), while concrete Theorem 6.4 and Corollary 6.6 pass ciphertexts directly \
    as uniformly polynomial-time evaluable query descriptions List (List Bool) evaluated via \
    cfnDec rather than compiled De Morgan Boolean circuits; (4) intractability is formalized as \
    non-existence of a uniform strict-PPT multi-tape probabilistic Turing machine (¬ IsPPTOn) \
    with polynomially roundable answers, and security quantifies over uniform strict-PPT \
    coalition samplers (covering deterministic polynomial-time coalitions and Vadhan's \
    random-erasure coalition on p. 53). Section 6.2 (differential privacy vs. cryptographic \
    assumptions / one-way functions) is outside this entry."
