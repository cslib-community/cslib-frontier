/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.BucketTime

/-!
# Collected results: estimating a Fourier bucket by queries
-/

register_result "odonnell-bucket-time" where
  title := "Confidence-sensitive query estimation of a Fourier bucket weight"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 3.40",
      locator := "arXiv:2105.10386v1, §3.5, printed p. 84" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.BucketCounter.estimate_time_le,
    Cslib.MachineLearning.UniformLearning.BucketCounter.estimate_failure_le
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.BucketCounter.time_estimate,
    Cslib.MachineLearning.UniformLearning.BucketCounter.width_le,
    Cslib.MachineLearning.UniformLearning.BucketCounter.failure_le
  ]
  scope := "From two masks, unary ⌈1/ε⌉ and binary ⌈log(2/δ)⌉, the oracle machine computes \
    its own budget. It switches to exhaustive enumeration at the size of the triple space. \
    The returned negative tally and round count encode an estimate with error below ε except \
    with probability at most δ for all positive ε and δ. The clock, including preparation, \
    is poly(n,1/ε) log(1/δ) for δ ≤ 1/2."
