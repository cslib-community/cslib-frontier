/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.SteinerTree.NPComplete

/-! # NP-completeness of Steiner tree (Karp's list) -/

register_result "karp-steiner-tree" where
  title := "Steiner Tree is NP-complete"
  topic := "NP-completeness"
  sources := [
    { paper := Karp1972, theorem := "Main Theorem, problem 16 (STEINER TREE)",
      locator := "pp. 95 (problem 16 in the list of the Main Theorem), 99 (EXACT COVER ∝ \
        STEINER TREE); definitions of ∝, NP and complete on pp. 88, 91 and 93; notation \
        (Z the positive integers) on p. 103" }
  ]
  theorems := [Cslib.Complexity.SteinerTree_npComplete]
  corollaries := [
    Cslib.Complexity.SteinerTree.mem_NP,
    Cslib.Complexity.polyTimeReducible_SetCover_SteinerTree,
    Cslib.Complexity.SteinerTree_npHard,
    Cslib.Complexity.SteinerTree.isTreeOn_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check (not human review). A six-point check by a \
    separate-context Claude Code agent, not the author, on 2027-01-02 read the scanned copy of \
    Karp1972 (https://cgi.di.uoa.gr/~sgk/teaching/grad/handouts/karp.pdf, SHA-256 \
    778c8b3507620a68, printed pp. 85-103) against SteinerTree_npComplete, its corollaries and \
    the definitions they use at commit 6e829b0155 \
    (https://github.com/cslib-community/cslib-frontier/pull/26060#issuecomment-8301902765). \
    It passed points 1-5 and failed point 6 on three sentences that called Karp's weights \
    integers, where his Z is the positive integers (p. 103). Commit d18b9e1233 corrects them \
    and takes its optional suggestions, and a delta check by the same agent passed there \
    (https://github.com/cslib-community/cslib-frontier/pull/26060#issuecomment-8301925892). \
    The checks did not inspect the Lean proofs or Garey and Johnson."
  scope := "An instance is a WeightedGraph (declared vertices and integer-weighted edges, whose \
    parallel entries add up to the weight WeightedGraph.symWeight of their edge), a list of \
    terminals and an integer bound, under encSteinerTree with the weights and the bound in \
    binary. A yes-instance has a set U of declared vertices and a set E of edges of the graph \
    (Graph.toSimpleGraph of WeightedGraph.toGraph) that form a tree on U \
    (SteinerTree.IsTreeOn: the graph with vertex set U and edge set E is a tree), with every \
    terminal in U and total weight at most the bound: Karp's subtree containing R. Weights \
    are arbitrary integers (Karp's w : A → Z takes positive integer values, Appendix I, \
    p. 103, although his p. 99 reduction uses weight 0); any integer bound is allowed (Karp \
    takes a positive integer); a terminal that is not declared is in no subtree; and a \
    subtree has at least one vertex. NP membership selects the edges of the tree among the \
    listed ones and checks connectivity by forward chaining and the count |E| + 1 = |U| \
    (SteinerTree.isTreeOn_iff). Hardness is a native polynomial-time Karp reduction from \
    SetCover with unit weights, on the graph of Karp's reduction (a root, one vertex per set, \
    one per ground position); every instance it produces has unit weights, declared \
    terminals and endpoints, and at most one listed entry per edge. Karp's reduction from \
    EXACT COVER, with weights |S_j| and 0, is not formalized. Garey and Johnson (Problem \
    ND12) is cited in the module but was not checked. Concrete witnesses, including a \
    negative-weight instance whose cheap edge set is not a tree, are checked in \
    CslibFrontierTests/Computability/Complexity/Problems/GraphAndCSP.lean."
