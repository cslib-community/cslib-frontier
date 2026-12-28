/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.BitString.RandomThreshold

/-!
# Collected results: uniform approximation and threshold degree of random Boolean functions
-/

register_result "odonnell-random-threshold-degree" where
  title := "Uniform approximation and threshold degree of random Boolean functions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.15(a–d)",
      locator := "arXiv:2105.10386v1, §5.6, printed pp. 135–136, with Exercise 1.7, p. 35" }
  ]
  theorems := [Cslib.BitString.parityKernel_self, Cslib.BitString.parityKernel_comm,
    Cslib.BitString.fourierCoeff_parityKernel, Cslib.BitString.expect_sq_parityKernel,
    Cslib.BitString.sum_erase_sq_parityKernel,
    Cslib.BitString.dens_abs_sum_erase_parityKernel_ge_le,
    Cslib.BitString.dens_not_exists_approx_of_card_ge, Cslib.BitString.dens_not_isPTF_le]
  scope := "For a nonempty character family F, the symmetric normalized projection kernel \
    has diagonal one, mean square 1/|F| and off-diagonal squared sum 2ⁿ/|F| − 1. For n ≥ 1, \
    0 < ε < 1 and |F| ≥ (1 − ε²/(6n))2ⁿ, the random truth table interpolation error is \
    below ε except with probability at most 4⁻ⁿ per input. Uniform approximation on F fails \
    for at most a 2⁻ⁿ fraction of tables. At most that fraction lack a strict PTF of \
    degree at most n/2 + √(n log(24n)/2), with natural logarithm."
