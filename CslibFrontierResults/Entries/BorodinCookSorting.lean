/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting

/-!
# Borodin–Cook time–space lower bounds for ordered write-only sorting
-/

open Cslib.BranchingPrograms in
register_result "borodin-cook-ordered-sorting-time-space" where
  title := "Quadratic time-space lower bound for ordered write-only sorting on branching \
    programs and MultiTapeTM"
  topic := "space complexity"
  sources := [
    { paper := BorodinCook1982,
      theorem := "Main Theorem (Section 2, p. 289) and Theorem (Section 4, p. 295); \
        sequential-machine extension (Section 5, pp. 295–296)",
      locator := "SIAM J. Comput. 11(2):287–297 (1982), Section 2, pp. 288–289; \
        Section 4, p. 295; Section 5, pp. 295–296" }
  ]
  theorems := [
    borodinCook_sorting_timeSpace_lower_bound,
    borodinCook_bitStream_sorting_timeSpace_lower_bound,
    Turing.MultiTapeTM.borodinCook_sorting_timeSpace_lower_bound,
    Turing.MultiTapeTM.borodinCook_sorting_linearSpace_lower_bound
  ]
  corollaries := [
    borodinCook_sorting_sq_range_timeSpace_lower_bound,
    Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-b against \
    BorodinCook1982 UToronto PDF (SHA-256 a2a9eba4) and Savage 1998 Ch. 10.11 \
    (SHA-256 e63f9879); not human review."
  scope := "Proves unconditional quadratic time-space lower bounds T * S = Omega(n^2) for sorting \
    n integers in Fin R (4 * n <= R, including R = n^2) on both multi-output R-way deterministic \
    branching programs (n^2 <= 64 * T * Nat.clog 2 P.size for word output and \
    n^2 <= 128 * T * (Nat.clog 2 P.size + Nat.clog 2 b + 2) for b-bit binary output with \
    R <= 2^b) and canonical multi-tape Turing machines (Turing.MultiTapeTM) reading \
    encodeWordVec b x and writing encodeSortedList b x onto a one-way write-only output tape. \
    Model comparison with [BorodinCook1982]: Borodin and Cook prove T * S = Omega(n^2 / log n) \
    for R-way branching programs emitting (index, rank) pairs in arbitrary order; the \
    branching-program theorems here restrict to strictly ordered write-only output \
    (P.eval x = sortedList x or encodeSortedList b x), yielding Omega(n^2) directly without a \
    log n factor. The arbitrary-order (index, rank) R-way branching-program bound is not \
    formalized here. On Turing.MultiTapeTM, the one-way write-only output tape inherently \
    enforces sequential ordered emission, so the MultiTapeTM bounds hold without an extra \
    output-order assumption."
