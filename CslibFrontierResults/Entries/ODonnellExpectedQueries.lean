/-
Copyright (c) 2027 Vincent Liew, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.DecisionTree.ExpectedQueries

/-!
# Collected results: expected queries versus decision-tree size
-/

register_result "odonnell-decision-tree-expected-queries" where
  title := "A size-s decision tree queries at most log₂ s distinct coordinates in expectation"
  topic := "decision trees"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 8.43",
      locator := "arXiv:2105.10386v1, §8.7, printed and PDF p. 243" }
  ]
  theorems := [Cslib.DecisionTree.expect_card_queries_le_logb_leafCount]
  review := .agentReviewed
  reviewNote := "Independent AI primary-source check by expected-queries-caller-source \
    against arXiv:2105.10386v1, Exercise 8.43, at commit bfe3b56aa16f03871c73f108c9624f1de4877fbc. \
    The checked statement landed in commit 747dda80d1b9. \
    Receipt: https://github.com/cslib-community/cslib-frontier/pull/25926#issuecomment-8304496169."
  scope := "For every deterministic decision tree on a finite Boolean cube, the mean number of \
    distinct coordinates queried on a uniform input (Definition 8.62, p. 230) is at most the \
    base-two logarithm of the total leaf count (Definition 3.14, p. 74). Definition 3.13 (p. 73) \
    forbids querying a coordinate twice on a root-to-leaf path and uses real leaf labels. Here \
    repeated queries and arbitrary leaf labels are allowed, and unreachable leaves count toward \
    size. The proof cancels each reachable path's probability against the exponential of its \
    distinct query count and applies Jensen's inequality."
