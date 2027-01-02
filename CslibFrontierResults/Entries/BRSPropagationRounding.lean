/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Optimization.SDP.Cardinality.LocalToGlobalSpectral
import CslibFrontier.Algorithms.Optimization.SDP.Cardinality.PropagationRounding

/-!
# Collected results: Barak–Raghavendra–Steurer spectral correlation and propagation rounding

Registers the claimed [BarakRaghavendraSteurer2011] (`arXiv:1104.4680v1`) endpoints formalized in
`CslibFrontier.Algorithms.Optimization.SDP.Cardinality.LocalToGlobalSpectral` and
`CslibFrontier.Algorithms.Optimization.SDP.Cardinality.PropagationRounding`.

## Attribution

The registered modules (`LocalToGlobalSpectral.lean` and `PropagationRounding.lean`) were authored
by Samuel Schlesinger, built atop `CslibFrontier` foundations by Samuel Schlesinger, Abdulrahman
Diaa, Brandon Weeks, Christian Reitwiessner, Matthew Doty, Richard Dodson, Karn Seth, Phillipp
Schoppmann, Renfei Zhou, and Vincent Liew, together with upstream `Cslib.Probability` and
`CslibFrontierResults.Registry` (Christian Reitwiessner, Samuel Schlesinger).
-/

open Cslib.Algorithms.Optimization.SDP in
register_result "brs11-local-to-global-spectral" where
  title := "Barak–Raghavendra–Steurer: local-to-global spectral correlation and column-subset \
    low-rank vector approximation"
  topic := "matrix analysis"
  sources := [
    { paper := BarakRaghavendraSteurer2011,
      theorem := "Lemma 4.1, Lemmas 6.1–6.2, Remark 6.3, Lemma 7.2, and Theorems 7.1 and 7.3",
      locator := "arXiv:1104.4680v1 (SHA-256 \
        2df4add665399d497b21d60b4b36a4afef2f9f1fcb3369e3941cc0dd7ea912d6), \
        Sections 4, 6, and 7, printed pp. 10, 16–19" }
  ]
  theorems := [
    Cardinality.abs_eigenvalues_le_of_rowAbsSum_le,
    Cardinality.sq_max_zero_trace_mul_sub_le,
    Cardinality.sq_max_zero_edgeCorr_sub_le,
    Cardinality.thresholdRank_ge_of_local_global_corr,
    Cardinality.globalSqCorr_ge_of_edgeCorr,
    Cardinality.globalAbsCorr_ge_of_edgeCorr,
    Cardinality.exists_vectors_of_le_thresholdRank,
    Cardinality.exists_vectors_iff_exists_posSemidef,
    Cardinality.exists_unitDir_proj_avgNormSq_le,
    Cardinality.exists_subset_proj_weightedSqDirCorr_le,
    Cardinality.exists_subset_orthSpan_weightedSqDirCorr_le
  ]
  review := .recorded
  reviewNote := "Recorded from manual/sources/raghavendra-tan-sdp.md against \
    BarakRaghavendraSteurer2011 (arXiv:1104.4680v1, SHA-256 \
    2df4add665399d497b21d60b4b36a4afef2f9f1fcb3369e3941cc0dd7ea912d6). \
    Not yet separately human-reviewed."
  scope := "Real symmetric matrices A : Matrix V V ℝ (A.IsHermitian) over finite V with \
    eigenvalues ≤ 1 (certified from row L¹ norms ≤ 1 via abs_eigenvalues_le_of_rowAbsSum_le) and \
    vectors in arbitrary real inner-product spaces E. Corrects two issues in arXiv:1104.4680v1: \
    (1) Lemma 6.1 (p. 16) omits the square on q = ∑_{r ≤ m'} p_r in Cauchy–Schwarz (refuted on \
    the 5-vertex clique with self-loops at C = 2, ε = 2 / 5, m = 5 / 2, witnessed inline), so \
    thresholdRank_ge_of_local_global_corr proves the sharp lower bound (1 - 1 / C)² * m with \
    strengthened hypothesis 1 ≤ C (rather than C > 1), and Lemma 4.1 (globalSqCorr_ge_of_edgeCorr \
    and globalAbsCorr_ge_of_edgeCorr) holds with the sharp quadratic rate \
    ρ² / (4 * thresholdRank hA (ρ / 2)) (inducing the corrected quadratic round count \
    4 * |D|⁴ * thresholdRank / ε⁴ downstream in PropagationRounding.lean); (2) Theorem 7.1 \
    (p. 18) claims weightedSqDirCorr is monotone under orthogonal projection (refuted by \
    v₁ = (√3 / 2, 1 / 2), v₂ = (√3 / 2, -1 / 2) projected onto the first axis) and Theorem 7.3 \
    (p. 19) requires antitone subspaces W U, avoided by stopping at the minimum over ⌊1 / ε⌋ + 1 \
    telescoping steps of Lemma 7.2 to obtain |U| ≤ 1 / ε. Purely existential / noncomputable \
    spectral and Hilbert-space results using standard Lean axioms only."

open Cslib.Algorithms.Optimization.SDP in
register_result "brs11-propagation-rounding-regular-2csp" where
  title := "Barak–Raghavendra–Steurer: propagation rounding and Lasserre integrality-gap bound \
    for low threshold-rank regular 2-CSPs"
  topic := "approximation algorithms"
  sources := [
    { paper := BarakRaghavendraSteurer2011,
      theorem := "Theorem 1.1, Lemmas 5.3–5.4, Algorithm 5.5, Theorems 5.6–5.7, and Lemma 8.1 \
        (distributional and integrality-gap core on regular 2-CSPs)",
      locator := "arXiv:1104.4680v1 (SHA-256 \
        2df4add665399d497b21d60b4b36a4afef2f9f1fcb3369e3941cc0dd7ea912d6), \
        Theorem 1.1 (p. 2), Section 5 (pp. 11–15), and Section 8.1 Lemma 8.1 (p. 20)" }
  ]
  theorems := [
    Cardinality.LasserreSolution.exists_covTensorVectors,
    Cardinality.LasserreSolution.sq_max_zero_edgeL1Dist_sq_div_sub_le,
    Cardinality.LasserreSolution.avgExpectedCondCatVar_le_avgVarCatVar_sub,
    Cardinality.LasserreSolution.edge_dist_propagationSamplingPMF_le,
    Cardinality.LasserreSolution.abs_expected_eval_sub_obj_le,
    Cardinality.LasserreSolution.expected_eval_propagationSamplingPMF_ge,
    Cardinality.LasserreSolution.exists_eval_ge_obj_sub,
    WeightedGCSP.lasserreOpt_le_integralOpt_add,
    Cardinality.LasserreSolution.dist_localDist_indepMarginalPMF_le,
    Cardinality.LasserreSolution.dist_localDist_seedPropagationPMF_le
  ]
  corollaries := [
    Cardinality.LasserreSolution.edge_dist_propagationSamplingPMF_le_iterConditionExpect,
    Cardinality.LasserreSolution.sum_iterConditionExpect_avgVarCatVar_drop_le_one,
    Cardinality.LasserreSolution.exists_epsBalanced_eval_ge_of_indepMarginalPMF
  ]
  review := .recorded
  reviewNote := "Recorded from manual/sources/raghavendra-tan-sdp.md against \
    BarakRaghavendraSteurer2011 (arXiv:1104.4680v1, SHA-256 \
    2df4add665399d497b21d60b4b36a4afef2f9f1fcb3369e3941cc0dd7ea912d6). \
    Not yet separately human-reviewed."
  scope := "Finite-vertex, finite-alphabet nonnegative-weight [0, 1]-payoff 2-CSPs \
    (WeightedGCSP V D 2 with NonnegWeights and PayoffBounded 0 1). Key scope boundaries and \
    deviations relative to arXiv:1104.4680v1: (1) Lemma 5.4 proves the sharp variance drop \
    ε⁴ / (4 * |D|⁴ * thresholdRank) and Theorems 5.6, 5.7, and 1.1 require t + 2 ≤ r rounds \
    with t ≥ 4 * |D|⁴ * thresholdRank / ε⁴ (reflecting the corrected quadratic Lemma 4.1 factor \
    from LocalToGlobalSpectral.lean rather than the paper's dropped-square rate), giving \
    additive error ε / 2; (2) Theorems 5.7 and 1.1 restrict to regular 2-CSPs \
    (WeightedGCSP.IsRegular2CSP, row-stochastic symmetrized constraintGraphMatrix; general \
    non-regular 2-CSPs remain open); (3) WeightedGCSP.lasserreOpt maximizes over local-moment \
    LasserreSolution (relaxing the full moment hierarchy and thereby strengthening the upper \
    bound in lasserreOpt_le_integralOpt_add); (4) propagationSamplingPMF, iterSeedPropagationPMF, \
    seedPropagationPMF, and indepMarginalPMF are noncomputable PMFs from a caller-supplied \
    Lasserre solution, establishing the distributional and integrality-gap core only while \
    polynomial-time SDP solving and algorithmic propagation sampling/rounding remain open under \
    #3230. Also registers Lemma 8.1 seed-set coupling and an alphabet-size-independent Chebyshev \
    corollary (exists_epsBalanced_eval_ge_of_indepMarginalPMF) for q-ary CardinalityGCSP \
    rounding. Standard Lean axioms only."
