/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SparseDepthTwoSharpSAT

/-! # Sparse depth-two threshold circuit `#SAT` -/

register_result "sparse-depth-two-threshold-sharpsat" where
  title := "Sparse depth-two threshold circuit #SAT"
  topic := "circuit complexity"
  sources := [
    { paper := ImpagliazzoPaturiSchneider2013, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.exists_sparseDepthTwo_sharpSAT_native
  ]
  corollaries := [
    Cslib.Circuits.Boolean.WeightedThreshold.decidableInExpTime_sparseDepthTwoThresholdSAT,
    Cslib.Circuits.Boolean.WeightedThreshold.decidableInTimeO_sparseDepthTwoThresholdSAT
  ]
  review := .recorded
  scope := "Deterministic multi-tape Turing machine #SAT counter and SAT decider for depth-<= 2 \
    integer-weight threshold circuits on n inputs with total gate arity at most c * n. On large \
    instances, a two-sort variable partition reduces counting to a BentleyDominance dominance \
    counting pass, giving runtime O(ceil(2 ^ ((1 - eps(c)) * n)) * poly(L)) for \
    eps(c) = 1 / (2 * scaleQ c (scaleCount c - 1)) > 0, with an exhaustive polynomial-time \
    fallback for bounded arities below sparseThresholdN0 c and output 0 outside the sparsity and \
    depth guard."
