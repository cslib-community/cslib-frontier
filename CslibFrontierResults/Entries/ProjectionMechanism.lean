/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.ProjectionMechanism

/-!
# Collected results: Gaussian-noise convex and SDP projection mechanism
-/

register_result "gaussian-projection-mechanism" where
  title := "Measure-theoretic Gaussian-noise convex and SDP projection mechanism with Grothendieck \
    mean-width bounds"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.measureDifferentiallyPrivate_gaussianProjectionMechanism,
    Cslib.Privacy.integral_norm_sq_gaussianProjectionMechanism_le,
    Cslib.Privacy.integral_avg_l1_gaussianProjectionMechanism_le,
    Cslib.Privacy.measureDifferentiallyPrivate_countingQueryProjectionMechanism,
    Cslib.Privacy.integral_avg_l1_countingQueryProjectionMechanism_le_of_le_log,
    Cslib.Privacy.gaussianMeanWidth_sdpRelaxation_le,
    Cslib.Privacy.measureDifferentiallyPrivate_twoWayParityMechanism,
    Cslib.Privacy.integral_avg_l1_twoWayParityMechanism_le_of_le_log,
    Cslib.Privacy.measureDifferentiallyPrivate_evenMonotoneConjMechanism,
    Cslib.Privacy.integral_avg_l1_evenMonotoneConjMechanism_le_of_le_log,
    Cslib.Privacy.measureDifferentiallyPrivate_evenSignedConjMechanism,
    Cslib.Privacy.integral_avg_l1_evenSignedConjMechanism_le_of_le_log
  ]
  corollaries := [
    Cslib.Privacy.norm_metricProjection_sub_sq_le_inner,
    Cslib.Privacy.norm_metricProjection_sub_sq_le_two_mul_symmSupport,
    Cslib.Privacy.gaussianMeanWidth_convexHull_range_le,
    Cslib.Privacy.measureZeroConcentratedDP_gaussianProjectionMechanism,
    Cslib.Privacy.integral_avg_l1_countingQueryProjectionMechanism_le,
    Cslib.Privacy.mem_sdpRelaxation_iff_exists_unit_vectors,
    Cslib.Privacy.symmSupport_sdpRelaxation_le,
    Cslib.Privacy.gaussianMeanWidth_sdpRelaxation_le_sqrt_six,
    Cslib.Privacy.measureDifferentiallyPrivate_sdpProjectionMechanism,
    Cslib.Privacy.integral_avg_l1_sdpProjectionMechanism_le,
    Cslib.Privacy.integral_avg_l1_sdpProjectionMechanism_le_of_le_log,
    Cslib.Privacy.exists_union_eq_of_card_eq_two_mul,
    Cslib.Privacy.exists_split_partialAssignment_of_card_eq_two_mul
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point primary-source check (not \
    human review) by tholop-source-projection-mechanism on 2026-12-30 at commit \
    80d6d0b5f635e842545764f523be314ac88b52e8 (delta over initial 6-point check at \
    5773398120a2f8bc165c78ba7c4325c35f5238bc) against Vadhan2016 (August 9, 2016 tutorial \
    manuscript PDF, SHA-256 f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692; \
    §7.3 Conjunctions (Marginals) printed pp. 60–65 / PDF pp. 61–66, projection mechanism, SDP \
    relaxation, and Theorem 7.7 on printed pp. 62–65 / PDF pp. 63–66, and bibliography printed \
    pp. 86–90 / PDF pp. 87–91). Library-original entry (original := true, sources := []); \
    verified disclaimers leaving Theorem 7.7's polynomial-time SDP computation, sampling cost, \
    and DP boosting open, all opened definitions, all 12 primary theorems and 13 corollaries \
    (including Round-2 strengthening of gaussianMeanWidth_sdpRelaxation_le_sqrt_six and \
    norm_productFeatureQueryVec_sub_le and reuse of PartialAssignment.card_withFree), explicit \
    Krivine constant and pair-indexing multiplicity disclosures, 4 inline non-vacuity and \
    Tsirelson CHSH separation witnesses, standard axioms only, and manual/sources.md \
    (#vadhan2016) (6-point check PASS; \
    https://github.com/cslib-community/cslib-frontier/pull/24727)."
  scope := "Independent measure-theoretic formalization (original := true, sources := []) inspired \
    by Vadhan (2016) §7.3 (August 9, 2016 tutorial manuscript PDF, SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692, printed pp. 62–65 / PDF \
    pp. 63–66). Does NOT formalize Vadhan Theorem 7.7: the mechanism uses exact noncomputable \
    Hilbert-space projection (Cslib.metricProjection) and continuous Gaussian measures \
    (gaussianReal) without modeling polynomial-time SDP solvers or Gaussian sampling cost, and \
    proves expected average per-query L1 error rather than worst-case (L-infinity) error via DP \
    boosting; both computational efficiency and boosting remain open. For any nonempty complete \
    convex bounded K ⊆ EuclideanSpace ℝ Q and query map f with L2 sensitivity Δ, \
    gaussianProjectionMechanism K f (gaussianProjectionScale Δ ε δ) satisfies (ε, δ)-measure-DP \
    via exact zCDP post-processing (for all ε > 0, 0 < δ ≤ 1) and expected squared L2 error \
    ≤ 2 σ gaussianMeanWidth K (yielding average L1 error ≤ √(2 σ gaussianMeanWidth K / |Q|)). \
    Instantiating K = countingQueryPolytope q gives expected average error \
    ≤ √(4 √2 · √(log (2 |X|) · log (1 / δ)) / (ε |ι|)) for 0 < ε ≤ log (1 / δ). For the SDP \
    elliptope relaxation sdpRelaxation κ (equivalently off-diagonal Gram matrices of unit \
    vectors), Grothendieck's inequality with explicit Krivine constant krivineConstant = \
    π / (2 log (1 + √2)) yields gaussianMeanWidth (sdpRelaxation κ) ≤ krivineConstant · |κ| · \
    √(2 (2 |κ| + 1) log 2), instantiating to 2-way ±1 parities on {±1}^d (encoded as Fin d → Bool, \
    error O((√d · √(log (1 / δ)) / (ε n))^(1/2))) and pair-indexed even (2 k)-way monotone and \
    signed conjunctions on {0, 1}^d (error O((d^(k/2) · √(log (1 / δ)) / (ε n))^(1/2)) and \
    O(((2 d)^(k/2) · √(log (1 / δ)) / (ε n))^(1/2)), respectively, averaged over all ordered \
    half-feature pairs κ × κ; every exact (2 k)-way conjunction occurs via \
    exists_union_eq_of_card_eq_two_mul / exists_split_partialAssignment_of_card_eq_two_mul, \
    while overlapping half-features also produce lower-arity or contradictory pairs with \
    multiplicity). Secondary papers cited by Vadhan §7.3 (Nikolov–Talwar–Zhang, Dwork–Nikolov–\
    Talwar, Dwork–Rothblum–Vadhan, Khot–Naor) were not inspected directly."
