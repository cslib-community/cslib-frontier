/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.StabilityHistogram

/-!
# Collected results: stability-based histograms
-/

register_result "vadhan2016-stability-histograms" where
  title := "Stability-based (thresholded) discrete-Laplace histograms with universe-independent \
    point-query accuracy"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Theorem 3.5 (stability-based histograms)",
      locator := "August 9, 2016 tutorial manuscript, §3.3, pp. 24–25 (PDF pp. 25–26)" }
  ]
  theorems := [
    Cslib.Privacy.differentiallyPrivate_stabilityHistogram,
    Cslib.Privacy.differentiallyPrivate_stabilityHistogram_rowCount,
    Cslib.Privacy.differentiallyPrivate_stabilityPointQueries,
    Cslib.Privacy.stabilityHistogram_accuracy,
    Cslib.Privacy.stabilityPointQueries_accuracy,
    Cslib.Privacy.stabilityPointQueries_accuracy_vadhan
  ]
  corollaries := [
    Cslib.Privacy.hockeyStick_thresholdedDiscreteLaplace_le
  ]
  review := .recorded
  scope := "Discrete-Laplace (PMF) version of [Vadhan2016, §3.3, Theorem 3.5] over arbitrary \
    finite universes [Fintype X] (corresponding to OpenDP's noise_threshold primitive). Releases \
    exact 0 on empty bins and perturbs populated bins with discreteLaplace noise truncated below \
    τ. Proves (ε, δ)-DP for all ε > 0 and δ ∈ (0, 2] under HammingAdjacent (and δ ∈ (0, 1] under \
    HistogramAdjacent) via independent two-coordinate hockey-stick composition, plus \
    universe-independent ℓ∞ accuracy depending only on the number of populated bins (≤ |ι|), \
    specializing to 7 * log (2 / δ) / (ε * |ι|) with failure probability ≤ δ whenever \
    0 < δ ≤ 1 / |ι| and 0 < ε ≤ log (2 / δ)."
