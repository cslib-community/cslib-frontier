/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.ProductBerryEsseen

/-!
# Collected results: Gaussian comparison for independent coordinate sums
-/

register_result "product-berry-esseen-convex" where
  title := "Multidimensional Berry–Esseen comparison with independent coordinate sums"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.33, Theorem 5.38 (background)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138" }
  ]
  theorems := [
    Cslib.ForMathlib.Probability.abs_measureReal_pi_sub_le_of_cdf,
    Cslib.ForMathlib.Probability.berryEsseen_sum_of_iIndepFun_coordinates,
    Cslib.ForMathlib.Probability.berryEsseen_sum_inner_of_iIndepFun
  ]
  scope := "For two product laws and any measurable convex set, the probability gap is at most \
    twice the sum of uniform marginal cdf errors. For independent coordinate sums, each a \
    sum of independent centered variables with finite third moments and total variance one, \
    the standard Gaussian comparison costs at most 60 times the sum of scalar third absolute \
    moments. For independent random vectors with finite third moments and orthonormal \
    directions, if projected summands are centered with total variance one per direction and \
    the projected sums are independent, \
    the analogous bound holds with the third moments of the vector norms. This includes slabs \
    in one direction. General dependent projected sums in Theorem 5.38 remain open."
