/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.PrivateSQ

/-!
# Collected results: private statistical query learning
-/

register_result "vadhan2016-private-sq" where
  title := "Private statistical query learning via quantized discrete-Laplace block simulation"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 8.2 Theorem 8.4",
      locator := "August 9, 2016 tutorial manuscript, §8.2, printed p. 68 (PDF p. 69)" }
  ]
  theorems := [
    Cslib.Privacy.isRPACLearnerFor_of_privateSimulate,
    Cslib.Privacy.privateSimulate_of_sampleSize
  ]
  corollaries := [
    Cslib.Privacy.sensitivity_quantizedQuerySum,
    Cslib.Privacy.abs_noisyEmpirical_sub_empirical_le,
    Cslib.Privacy.differentiallyPrivate_privateEmpirical,
    Cslib.Privacy.toOuterMeasure_privateEmpirical_notMem_valid_le,
    Cslib.Privacy.differentiallyPrivate_privateSimulateLearner,
    Cslib.Privacy.differentiallyPrivateWithValidBudget_privateSimulateLearner,
    Cslib.Privacy.toOuterMeasure_privateSimulate_notMem_le,
    Cslib.Privacy.toOuterMeasure_lt_disagreement_privateSimulate_le,
    Cslib.Privacy.privateSimulateLearner_error_bound
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author 6-point primary-source audit against Vadhan2016 §8.2 \
    Theorem 8.4 (August 9, 2016 tutorial manuscript, printed p. 68 / PDF p. 69; Definitions \
    8.1–8.2 printed p. 67 / PDF p. 68): verified exact locator, statement fidelity, hypotheses, \
    worst-case HammingAdjacent pure-(ε, 0)-DP and IsRPACLearnerFor definitions, non-vacuity \
    witnesses (signLearner via privateSimulate_of_sampleSize and lowDegree (Fin 3) 1 via \
    isRPACLearnerFor_of_privateSimulate), and honest scope disclosure."
  scope := "Information-theoretic pure-(ε, 0)-DP simulation of any adaptive statistical query \
    algorithm A : StatisticalQuery.Algorithm X making at most q queries of range [-1, 1] and \
    tolerance τ ≥ 0 on a finite measurable domain X with measurable singletons, parameterized by \
    a distribution D : PMF X (Learns A D C τ ε_err). Answers each query on a fresh disjoint \
    block of m labelled examples via quantized sum ⌊(∑ φ) / 2⌋ (Hamming sensitivity ≤ 1) \
    perturbed by discreteLaplace (1 / ε), avoiding query-count composition loss in ε while \
    witnessing both DifferentiallyPrivateWithValidBudget at (ε, 0) over all worst-case neighboring \
    samples and randomized (ε_err, δ_conf)-PAC learning (IsRPACLearnerFor) over realizable D C \
    from q * m examples. Computational runtime and exact sampling cost are not modelled."
