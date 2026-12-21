/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting

/-!
# Time–space lower bounds for strictly ordered write-only sorting
-/

register_result "borodin-cook-ordered-sorting-time-space" where
  title := "Quadratic time-space lower bound for strictly ordered write-only sorting on branching \
    programs and MultiTapeTM"
  topic := "space complexity"
  original := true
  sources := []
  theorems := [
    Cslib.BranchingPrograms.orderedSorting_timeSpace_lower_bound,
    Cslib.BranchingPrograms.bitStream_orderedSorting_timeSpace_lower_bound,
    Turing.MultiTapeTM.orderedSorting_timeSpace_lower_bound,
    Turing.MultiTapeTM.orderedSorting_linearSpace_lower_bound
  ]
  corollaries := [
    Cslib.BranchingPrograms.orderedSorting_sq_range_timeSpace_lower_bound,
    Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; independent non-author statement and opened-definition \
    audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked MultiOutputBranchingProgram, eval, \
    evalTime, RunsInTime, sortedList, encodeWordVec, encodeSortedList, all 4 primary theorems, \
    and both corollaries in BorodinCookSorting.lean; unchecked paywalled page locators to \
    BorodinCook1982 removed from scope; agent review is not human review."
  scope := "Library-original strictly ordered write-only sorting time-space lower bounds \
    T * S = Omega(n^2) adapted from the phase-slicing method of [BorodinCook1982]. Does not \
    formalize [BorodinCook1982]'s arbitrary-order (index, rank)-pair sorting bounds \
    (T * S = Omega(n^2 / log n)). Proves unconditional bounds for sorting n integers in Fin R \
    (4 * n <= R, including R = n^2) on both multi-output R-way deterministic branching programs \
    restricted to strictly ordered write-only output (P.eval x = sortedList x giving \
    n^2 <= 64 * T * Nat.clog 2 P.size, and P.eval x = encodeSortedList b x for R <= 2^b giving \
    n^2 <= 128 * T * (Nat.clog 2 P.size + Nat.clog 2 b + 2), avoiding a log n factor because \
    each phase slice determines consecutive sorted offsets from a single starting offset) and \
    canonical multi-tape Turing machines (Turing.MultiTapeTM) reading encodeWordVec b x and \
    writing encodeSortedList b x onto a one-way write-only output tape."
