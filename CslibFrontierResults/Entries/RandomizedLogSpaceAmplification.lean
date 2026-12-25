/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.BPLAmplification
import CslibFrontier.Computability.Complexity.Problems.USTCON.RandomWalk

/-!
# Collected results: two-sided `BPL` amplification and `USTCON ∈ RL` by a random walk
-/

register_result "bpl-two-sided-amplification" where
  title := "Two-sided error amplification for BPL"
  topic := "space complexity"
  original := true
  sources := [
    { paper := AroraBarak09,
      theorem := "Lemma 7.9 and Theorem 7.10 (BPP majority amplification, background); \
        constant-error BPL robustness (background)",
      locator := "§7.4.1, pp. 132–133; §7.7, p. 139" }
  ]
  theorems := [
    Cslib.Complexity.BPLWithError_eq_BPL,
    Cslib.Complexity.BPLWithError.amplify,
    Cslib.Complexity.BPLWithError_const_eq_BPL,
    Cslib.Complexity.mem_BPL_iff_error_le_two_pow,
    Cslib.Complexity.mem_BPL_iff_error_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent outside-authoring-fleet primary-source check at commit \
    acc2c87366a2b5c3bbcadfa225aca77d0f15e638 on PR #22237 \
    (https://github.com/cslib-community/cslib-frontier/pull/22237; agent review, not human \
    review, 0 human reviews): checked AroraBarak09 (2009, Ch. 7, \
    https://doi.org/10.1017/CBO9780511804090.010, §7.4.1 Lemma 7.9 and Theorem 7.10 pp. 132–133 \
    for BPP majority amplification and §7.7 p. 139 for constant-error BPL robustness), and \
    reclassified the quantified native read-once logspace amplification as an independent \
    adaptation (original := true). All Lean definitions, statements, and proofs in \
    CslibFrontier/ are unchanged since acc2c87366a2b5c3bbcadfa225aca77d0f15e638."
  scope := "Independent adaptation (original := true) to native read-once fair-coin multi-tape \
    Turing machines that halt on every branch and visit O(log n) work-tape cells on every \
    branch. Adapts the majority-amplification argument proved for BPP in AroraBarak09 (§7.4.1, \
    Lemma 7.9 and Theorem 7.10, pp. 132–133), alongside the constant-error BPL robustness \
    remark (§7.7, p. 139), to quantified instance-length bounds: every two-sided error between \
    2^(-p(n)) and 1/2 - 1/q(n), for polynomially bounded p and q > 0, defines the same class BPL \
    (plus constant 0 < ε < 1/2 and coin-count forms for 2^(-p(n)) with p ≥ 2 and 2^(-r) with \
    r ≥ 2); members and non-members are the encoded instances of the given encoding enc. One \
    machine runs polynomially many trials sequentially on fresh read-once coins using compact \
    configuration IDs and counts the accepting trials in O(log n) bits."

register_result "akllr-ustcon-in-rl-random-walk" where
  title := "Undirected s–t connectivity in RL by a random walk"
  topic := "space complexity"
  sources := [
    { paper := AroraBarak09,
      theorem := "Theorem 7.19",
      locator := "§7.7, p. 139" },
    { paper := AleliunasEtAl1979,
      theorem := "Theorem 4 (cover time) and randomized logspace undirected reachability",
      locator := "UC Berkeley Memo UCB/ERL M79/54 (Aug 1979), printed pp. 2 and 6" }
  ]
  theorems := [
    Cslib.Complexity.USTCON_mem_RL_via_randomWalk
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent outside-authoring-fleet primary-source check at commit \
    acc2c87366a2b5c3bbcadfa225aca77d0f15e638 on PR #22237 \
    (https://github.com/cslib-community/cslib-frontier/pull/22237; agent review, not human \
    review, 0 human reviews): verified AroraBarak09 (2009, §7.7, Theorem 7.19, p. 139, \
    https://doi.org/10.1017/CBO9780511804090.010) and AleliunasEtAl1979 in UC Berkeley \
    Technical Report UCB/ERL M79/54 (Aug 1979, \
    https://www2.eecs.berkeley.edu/Pubs/TechRpts/1979/29132.html, printed pp. 2 and 6). \
    IEEE FOCS 1979 proceedings pagination (pp. 218–223) was not separately checked and is \
    retained as historical credit only. All Lean definitions, statements, and proofs in \
    CslibFrontier/ are unchanged since acc2c87366a2b5c3bbcadfa225aca77d0f15e638."
  scope := "Simple graphs given by the unary-header adjacency-matrix encoding encUSTCON. \
    Matches AroraBarak09 (§7.7, Theorem 7.19, p. 139) and AleliunasEtAl1979 (UCB/ERL M79/54, \
    printed pp. 2 and 6; IEEE FOCS 1979 proceedings pp. 218–223 retained as historical credit, \
    not separately checked). Implementation difference: instead of walking on a raw graph's \
    variable-degree neighbors or using the textbook step-count and error constants, the Lean \
    machine samples self-loop-padded ports of uniform degree D = 2^⌈log₂ n⌉ (drawing ⌈log₂ n⌉ \
    fair coins per step on USTCONInstance.toRotationMap) and walks its own fixed 4 n^3 steps \
    from s, accepting connected instances with probability at least 1/2 and disconnected ones \
    never while halting on every branch. The step count uses the hitting-time bound (n - 1) D n \
    ≤ 2 n^3 for D-regular multigraphs on n vertices and Markov's inequality. Reingold's \
    USTCON ∈ L is not used."
