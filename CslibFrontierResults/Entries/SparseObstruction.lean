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
      theorem := "Corollary 4.3 (Symmetric kernels with sparse rows)",
      locator := "openai/math 3344da5999, preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-\
        and-the-permanent-November-24-2026/build/entropy.tex#L164-L177 (paper.pdf §4 p. 18)" }
  ]
  theorems := [Cslib.RotationMap.card_lt_pow_of_sparse]
  review := .agentReviewed
  reviewNote := "Agent source and faithfulness audit by reviewer-t1-1c-shard3 on 2026-12-11 \
    (not human review) against pinned openai/math 3344da5999 \
    build/entropy.tex#L164-L177 (SHA-256 41371df9) and paper.pdf §4 Corollary 4.3 p. 18 \
    (80 pp., SHA-256 a7bab8a7). Checked Cslib.RotationMap.card_lt_pow_of_sparse, HasPorts, \
    CompleteCAT0Space (CN midpoint inequality convention), and IsPointAt."
  scope := "For a symmetric stochastic matrix on n ≥ 2 states with at most d ≥ 1 positive \
    entries per row, a uniform squared-distance Poincaré bound β ≥ 0 on a family of \
    complete CAT(0) spaces without ports forces n < (16d)^(2⌈7000(1 + 2β)⌉). \
    The conclusion gives explicit constants for the paper's logarithmic bound."
