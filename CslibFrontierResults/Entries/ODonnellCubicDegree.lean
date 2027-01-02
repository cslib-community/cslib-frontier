/-
Copyright (c) 2027 Vincent Liew, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.CubicDegree

/-!
# Collected result: cubic degree bound for deterministic decision trees
-/

register_result "odonnell-decision-tree-cubic-degree" where
  title := "Cubic degree bound for deterministic decision tree complexity"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "§3.6 Notes (cubic degree bound)",
      locator := "arXiv:2105.10386v1, printed/PDF p. 92" }
  ]
  theorems := [Cslib.DecisionTree.complexity_le_degree_pow_three]
  scope := "For every total Boolean function on the finite Boolean cube, minimum worst-case \
    deterministic decision tree depth is at most the cube of the exact real multilinear degree. \
    The influence argument in Remark 8.68 and Exercise 8.44 is not covered by this entry."
