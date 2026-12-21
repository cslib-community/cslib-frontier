/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplaceHistogram

/-!
# Collected results: discrete-Laplace histograms and counting-query release
-/

register_result "vadhan2016-discrete-laplace-histograms" where
  title := "Discrete-Laplace histogram privacy, point-query accuracy, and counting-query release"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 2.3 Proposition 2.8 and Theorem 2.9",
      locator := "August 9, 2016 tutorial manuscript, §2.3, printed pp. 19–20 (PDF pp. 20–21)" }
  ]
  theorems := [
    Cslib.Privacy.differentiallyPrivate_discreteLaplacePointQueries,
    Cslib.Privacy.discreteLaplacePointQueries_accuracy,
    Cslib.Privacy.differentiallyPrivate_discreteLaplaceCountingQueries,
    Cslib.Privacy.discreteLaplaceCountingQueries_accuracy,
    Cslib.Privacy.discreteLaplaceCountingQueries_accuracy_sqrt,
    Cslib.Privacy.discreteLaplaceCountingQueries_accuracy_bool
  ]
  corollaries := [
    Cslib.Privacy.tsum_twoSidedGeometric_mul_exp,
    Cslib.Privacy.discreteLaplace_mgf_le_inv,
    Cslib.Privacy.discreteLaplace_mgf_le_exp,
    Cslib.Privacy.piFintype_discreteLaplace_abs_sum_gt_le,
    Cslib.Privacy.differentiallyPrivate_discreteLaplaceHistogram,
    Cslib.Privacy.differentiallyPrivate_discreteLaplaceHistogram_rowCount,
    Cslib.Privacy.discreteLaplaceHistogram_accuracy,
    Cslib.Privacy.discreteLaplaceHistogramQueries_accuracy
  ]
  review := .recorded
  scope := "Discrete mechanisms on PMF using discreteLaplace (instead of continuous Lap(2/(ε n)) \
    in Vadhan2016 §2.3). Under add/remove HistogramAdjacent, adding independent discreteLaplace \
    (1 / ε) per bin is (ε, 0)-DP; under row-replacement HammingAdjacent via rowCount, adding \
    independent discreteLaplace (2 / ε) per bin and dividing by n = |ι| is (ε, 0)-DP with \
    simultaneous point-query error at most 2 log (2 |X| / β) / (ε n) (Proposition 2.8). For \
    arbitrary finite families q : Q → X → ℝ with |q j y| ≤ 1, post-processing the noisy histogram \
    is (ε, 0)-DP and achieves the unconditional Bernstein error (2 / (ε n)) · (√(8 |X| L) + 4 L) \
    via the discrete Laplace MGF upper bound (1 - (t λ)²)⁻¹ (equality at λ = 0), simplifying to \
    14 √(|X| · log (2 |Q| / β)) / (ε n) in the regime log (2 |Q| / β) ≤ |X| and to \
    20 √(|X| · log (2 |Q| / β)) / (ε n) for any injective family of Boolean counting queries \
    q : Q → X → Bool with 2 exp (-2 |X|) ≤ β (Theorem 2.9 discrete analogue)."
