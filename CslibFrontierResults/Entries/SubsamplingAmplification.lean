/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.HockeyStickMixture
import CslibFrontier.Privacy.DifferentialPrivacy.Subsampling

/-!
# Collected results: privacy amplification by subsampling and hockey-stick mixture contraction
-/

register_result "hockey-stick-mixture-contraction" where
  title := "Hockey-stick divergence joint convexity and advanced mixture contraction"
  topic := "probability"
  original := true
  sources := []
  theorems := [
    Cslib.Probability.PMF.hockeyStick_bind_mixture_le,
    Cslib.Probability.PMF.hockeyStick_mix_le_add,
    Cslib.Probability.PMF.hockeyStick_mix_le,
    Cslib.Probability.PMF.hockeyStick_mix_right,
    Cslib.Probability.PMF.hockeyStick_right_mix_le
  ]
  corollaries := [
    Cslib.Probability.PMF.hockeyStick_bind_mixture_le_of_le
  ]
  review := .recorded
  scope := "Library-original discrete-PMF formulation of joint convexity and advanced mixture \
    contraction for hockey-stick divergence over arbitrary output types (without finiteness or \
    measurability assumptions). For any scale factor α ≥ 1 (including α = ⊤ for the max and \
    one-sided forms) and mixing weight γ ∈ [0, 1], setting α' = 1 + γ * (α - 1) gives the \
    convex-combination upper bound (hockeyStick_mix_le_add for finite α), the two-sided max upper \
    bound (hockeyStick_mix_le), exact equality for the add direction (hockeyStick_mix_right), and \
    the companion remove-direction upper bound (hockeyStick_right_mix_le). Captures the standard \
    discrete hockey-stick contraction inequalities underlying privacy amplification by subsampling \
    without claiming numbered correspondence to an uninspected PDF."

register_result "dp-subsampling-amplification" where
  title := "Privacy amplification by Poisson and uniform without-replacement subsampling"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.DifferentiallyPrivate.of_mix,
    Cslib.Privacy.differentiallyPrivate_poissonSubsample_addRemove,
    Cslib.Privacy.differentiallyPrivate_poissonSubsample_hamming,
    Cslib.Privacy.differentiallyPrivate_poissonSubsampleHistogram,
    Cslib.Privacy.worSwapCoupling,
    Cslib.Privacy.differentiallyPrivate_worSubsample,
    Cslib.Privacy.hockeyStick_worSubsample_option_le,
    Cslib.Privacy.hockeyStick_option_worSubsample_le,
    Cslib.Privacy.differentiallyPrivate_worSubsampleSubset_histogram
  ]
  corollaries := [
    Cslib.Privacy.amplifiedEpsilon_nonneg,
    Cslib.Privacy.amplifiedEpsilon_le,
    Cslib.Privacy.amplifiedEpsilon_lt,
    Cslib.Privacy.amplifiedEpsilon_le_mul_exp_sub_one,
    Cslib.Privacy.DifferentiallyPrivateWithValidBudget.of_amplified,
    Cslib.Privacy.differentiallyPrivate_poissonSubsample_addRemove_of_pure,
    Cslib.Privacy.differentiallyPrivate_poissonSubsample_hamming_of_pure,
    Cslib.Privacy.differentiallyPrivate_poissonSubsample_full,
    Cslib.Privacy.differentiallyPrivate_poissonSubsampleHistogram_of_pure,
    Cslib.Privacy.differentiallyPrivate_worSubsample_of_pure,
    Cslib.Privacy.map_image_uniformOfFintype_emb
  ]
  review := .recorded
  scope := "Library-original discrete-PMF formalization of (ε, δ)-differential privacy \
    amplification upper bounds by subsampling (amplifiedEpsilon γ ε = log (1 + γ * (exp ε - 1)), \
    amplified slack γ * δ) for all 0 ≤ ε and γ ∈ [0, 1], with no floating-point or continuous \
    Measure modeling; optimality / matching lower bounds are not proved. Covers (1) Poisson \
    optional-row datasets (ι → Option X, arbitrary X) under both OptionAddRemoveAdjacent and \
    HammingAdjacent (plus full datasets ι → X via some ∘ x), (2) Poisson subsampling on \
    Histogram X via independent binomial thinning (poissonBinomial) under HistogramAdjacent, \
    (3) ordered uniform without-replacement (WOR) subsampling of m out of n records via uniform \
    injections Fin m ↪ ι using the explicit Hamming-1 swap coupling (worSwapCoupling) — requiring \
    no permutation-invariance hypothesis on the base mechanism M — yielding amplification upper \
    bounds at rate m / n (natRatioI) under HammingAdjacent replacement and at rate m / (n + 1) \
    under Option-extension add/remove, and (4) unordered m-subset WOR subsampling \
    (worSubsampleSubset) for fixed-weight replacement-DP histogram mechanisms. Standard \
    subsampling amplification background is described in prose without citing an uninspected PDF \
    in sources."
