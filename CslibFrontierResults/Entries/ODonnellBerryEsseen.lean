/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.BerryEsseenBounds

/-!
# Collected results: Berry–Esseen for intervals and arbitrary means
-/

register_result "odonnell-berry-esseen-intervals" where
  title := "Berry–Esseen for strict inequalities and arbitrary intervals"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.16(a,b)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 136, with §5.2, p. 119" }
  ]
  theorems := [
    Cslib.ForMathlib.Probability.berryEsseen_sum_lt,
    Cslib.ForMathlib.Probability.berryEsseen_sum_mem
  ]
  scope := "For independent centered real summands of total variance one, compare their sum \
    with a standard Gaussian. With γ the sum of the third absolute moments, the error is at \
    most 30γ on open lower half-lines and 60γ on every interval, including unbounded intervals \
    and singletons. The universal constant 30 comes from the library cdf estimate."

register_result "odonnell-berry-esseen-arbitrary-means" where
  title := "Berry–Esseen for independent summands with arbitrary means"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.17",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 136, with §5.2, p. 119" }
  ]
  theorems := [Cslib.ForMathlib.Probability.berryEsseen_sum_variance]
  scope := "For independent square-integrable real summands with total variance V > 0, compare \
    the sum with the Gaussian of mean equal to the sum of the means and variance V. The cdf \
    error is at most 30 times the sum of the centered third absolute moments divided by V^(3/2). \
    The bound allows infinite third moments in the extended nonnegative reals."
