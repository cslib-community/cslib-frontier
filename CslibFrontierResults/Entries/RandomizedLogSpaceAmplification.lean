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
  sources := [
    { paper := AroraBarak09, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.BPLWithError_eq_BPL,
    Cslib.Complexity.BPLWithError.amplify,
    Cslib.Complexity.BPLWithError_const_eq_BPL,
    Cslib.Complexity.mem_BPL_iff_error_le_two_pow,
    Cslib.Complexity.mem_BPL_iff_error_le
  ]
  review := .recorded
  reviewNote := "Citation metadata recorded from BPLAmplification.lean; the AroraBarak09 error \
    reduction is stated there for polynomial time, and theorem numbers and page locators have not \
    been checked against the source."
  scope := "Native read-once fair-coin multi-tape Turing machines that halt on every branch and \
    visit O(log n) work-tape cells on every branch. Every two-sided error between 2^(-p(n)) and \
    1/2 - 1/q(n), for polynomially bounded p and q > 0, defines the same class BPL; members and \
    non-members are the encoded instances of the given encoding. One machine runs polynomially \
    many trials on fresh coins and counts the accepting ones in O(log n) bits."

register_result "akllr-ustcon-in-rl-random-walk" where
  title := "Undirected s–t connectivity in RL by a random walk"
  topic := "space complexity"
  sources := [
    { paper := AleliunasEtAl1979, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.USTCON_mem_RL_via_randomWalk
  ]
  review := .recorded
  reviewNote := "Citation metadata recorded from RandomWalk.lean; theorem numbers and page \
    locators have not been checked against the source."
  scope := "Simple graphs given by the unary-header adjacency-matrix encoding encUSTCON. A native \
    logspace fair-coin machine walks 4 n^3 steps on the self-loop-padded multigraph of degree \
    2^⌈log₂ n⌉ from s, accepts connected instances with probability at least 1/2 and disconnected \
    ones never, and halts on every branch. The walk length uses the hitting-time bound \
    (n - 1) D n for D-regular multigraphs on n vertices. Reingold's USTCON ∈ L is not used."
