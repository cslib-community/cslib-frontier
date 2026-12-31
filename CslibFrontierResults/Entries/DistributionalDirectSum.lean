/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.DirectSumInfo

/-!
# Collected result: Per-coordinate distributional embedding of a binary-tree optimum
-/

open Cslib.Communication in
register_result "binary-tree-reached-cost-distributional-embedding" where
  title := "Single-copy distributional embedding from a reached-cost-minimal binary tree"
  topic := "communication complexity"
  original := true
  sources := []
  theorems := [
    Protocol.SolvesCoordinates.exists_mixedProtocol_le_average_of_reachedCost_minimal
  ]
  scope := "Independent formulation in the native binary-tree model. For a positive number of \
    independent copies of one input law and relation on finite inputs, a deterministic protocol \
    minimizing worst-case reached communication over all inputs subject to the same \
    distributional error bound in each coordinate yields a mixed single-copy protocol \
    with that error bound, the same worst-case reached communication over all inputs and \
    supported coins, and at most the original internal information per copy, itself bounded by \
    the deterministic optimum's communication per copy. The sampling \
    argument is based on Braverman–Rao, arXiv:1106.3595v1, proof of Theorem 3.17, pp. 9–10. \
    Prefix-code model transport and full amortization remain open. No source coverage claimed."
