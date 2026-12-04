/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.Histogram

/-!
# Collected results: Histogram adjacency, packing, and De's small-universe lower bound
-/

register_result "dwork-roth-small-universe-histogram" where
  title := "Histogram adjacency, packing/marginals bounds, and small-universe lower bound"
  topic := "differential privacy"
  sources := [
    { paper := DworkRoth2014,
      theorem := "Theorem 2.2, Lemma 8.4, Theorem 8.7, and Theorem 8.8 (with Claim 8.9)",
      locator := "Section 2.3 (Definition 2.4, Theorem 2.2) and Section 8.2 (Lemma 8.4, p. 165; \
        Theorem 8.7, p. 166; Theorem 8.8 and Claim 8.9, pp. 167–169)" }
  ]
  theorems := [
    Cslib.Privacy.exists_histogram_query_forall_exists_half_lt,
    Cslib.Privacy.DifferentiallyPrivate.log_two_mul_le_of_oneWayMarginals_histogram,
    Cslib.Privacy.DifferentiallyPrivate.log_two_mul_le_of_histogramL1Dist_le,
    Cslib.Privacy.DifferentiallyPrivate.histogramL1Dist_le
  ]
  corollaries := [
    Cslib.Privacy.DifferentiallyPrivate.comp_rowCount,
    Cslib.Privacy.exists_histogram_lipschitz_extension
  ]
  scope := "Over a finite data universe X, datasets are represented as histograms \
    Histogram X := X → ℕ with ℓ₁ distance histogramL1Dist h₁ h₂ = ∑ a, Nat.dist (h₁ a) (h₂ a) and \
    add/remove adjacency HistogramAdjacent h₁ h₂ := histogramL1Dist h₁ h₂ ≤ 1. Mechanisms return \
    discrete distributions PMF R. DifferentiallyPrivate.histogramL1Dist_le gives (k ε, ∑ i < k, \
    exp (i ε) δ)-group privacy at ℓ₁ distance ≤ k (and .histogramL1Dist_le' gives k exp ((k - 1) \
    ε) δ for 0 ≤ ε); .comp_rowCount transfers HistogramAdjacent (ε, δ)-privacy through rowCount \
    to HammingAdjacent (2 ε, (1 + exp ε) δ)-privacy. Under pure (ε, 0)-privacy on histograms of \
    weight n, log_two_mul_le_of_histogramL1Dist_le (Lemma 8.4) and \
    log_two_mul_le_of_oneWayMarginals_histogram (Theorem 8.7) hold on discrete mechanisms. \
    exists_histogram_query_forall_exists_half_lt proves Dwork–Roth Theorem 8.8 in add/remove \
    histogram adjacency for k ≥ 2, |X| ≥ 33 (Dwork–Roth assume min (k, |X|) ≥ 400), 0 < ε ≤ 1 / 36 \
    (covering Dwork–Roth's ε ≤ 1 / 40), and min (k, |X|) / (2 ε) ≤ n, via McShane ℓ₁-Lipschitz \
    extension (exists_histogram_lipschitz_extension) from the symmetric Hamming-Lipschitz query, \
    giving sensitivity ≤ 1 (in fact 1 / 2) and noise bound min (k, |X|) / (2048 ε) with failure \
    probability > 1 / 2 on a histogram of weight n."
  review := .recorded
