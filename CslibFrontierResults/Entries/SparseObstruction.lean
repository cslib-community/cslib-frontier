/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.MarkovChain.SparseObstruction

register_result "sparse-port-obstruction" where
  title := "Symmetric kernels with sparse rows on families without ports"
  topic := "metric geometry"
  sources := [
    { paper := OpenAI2026HamiltonianPermanent,
      theorem := "Corollary 4.3",
      locator := "openai/math 3344da5, build/entropy.tex#L164-L177" }
  ]
  theorems := [Cslib.RotationMap.card_lt_pow_of_sparse]
  review := .recorded
  scope := "For a symmetric stochastic matrix on n ≥ 2 states with at most d ≥ 1 positive \
    entries per row, a uniform squared-distance Poincaré bound β ≥ 0 on a family of \
    complete CAT(0) spaces without ports forces n < (16d)^(2⌈7000(1 + 2β)⌉). \
    The conclusion gives explicit constants for the paper's logarithmic bound."
