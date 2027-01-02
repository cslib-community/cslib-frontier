/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Pebbling.BranchingProgram
import CslibFrontier.Computability.TreeEval.BranchingProgram

/-! # Black pebbling and deterministic branching programs for Tree Evaluation -/

register_result "black-pebbling-binary-tree-evaluation-branching-programs" where
  title := "Black pebbling bounds the size of branching programs for binary Tree Evaluation"
  topic := "space complexity"
  sources := [
    { paper := CMWBS2012,
      theorem := "Theorem 10(i) and Theorem 24, equation (14)",
      locator := "arXiv:1005.2642v1 (15 May 2010), pp. 14–15 and 30–31; Definitions 1, 2, 4 and 6" }
  ]
  theorems := [Cslib.Pebbling.exists_multiOutputBranchingProgram_of_mTr]
  corollaries := [Cslib.TreeEval.exists_multiOutputBranchingProgram_eval]
  original := true
  scope := "Independent non-sliding formulation of the black-pebbling construction. From a legal \
    trace of m moves on a dependency graph, starting empty and ending with the target occupied, \
    budget p+1 suffices for at most m*k^p+k states and at most m queries over a nonempty finite \
    alphabet of size k. For every input and assignment satisfying the local table equations \
    at vertices placed in the trace, the acyclic deterministic program reaches the target's \
    labelled sink, querying only entries indexed by actual predecessor values. The corollary \
    specializes the function upper bound in equation (14) to binary trees and k=2^ell, using \
    word queries to the existing tree body. At fixed edge-height h (source level count h+1), \
    a constant independent of ell bounds the size by c*k^(h+1). The zero-width and height-zero \
    boundary cases are included; arbitrary fan-in, non-power-of-two alphabets, Boolean and \
    nondeterministic bounds, and lower bounds are not claimed."
  review := .agentReviewed
  reviewNote := "Independent non-author AI source check by pebbling-exact-head-source against \
    arXiv:1005.2642v1 (15 May 2010) at commit 4632b660b26f1360a0940032941ba8e4ef93595e; \
    not a human review. https://github.com/cslib-community/cslib-frontier/pull/26554#issuecomment-8315256303"
