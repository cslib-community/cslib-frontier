/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Words.CriticalFactorization
import CslibFrontier.Algorithms.Lean.TwoWayMatching

/-!
# Combinatorics on words: Critical Factorization Theorem and Two-Way string matching
-/

register_result "critical-factorization-theorem" where
  title := "Critical Factorization Theorem for finite words"
  topic := "combinatorics on words"
  sources := [
    { paper := ChoffrutKarhumaki1997, theorem := "Theorem 6.2",
      locator := "Vol. 1, Chapter 6, §6.3, p. 382" },
    { paper := CrochemorePerrin1991, theorem := "Theorem 3.1",
      locator := "Section 3" }
  ]
  theorems := [
    Cslib.Combinatorics.Words.exists_criticalFactorization,
    Cslib.Combinatorics.Words.localPeriod_criticalSplitPos,
    Cslib.Combinatorics.Words.isLocalPeriod_criticalSplitPos_iff,
    Cslib.Combinatorics.Words.criticalSplitPos_lt_minPeriod
  ]
  corollaries := [
    Cslib.Algorithms.Lean.TwoWayMatching.no_match_of_right_mismatch,
    Cslib.Algorithms.Lean.TwoWayMatching.no_match_of_right_match,
    Cslib.Algorithms.Lean.TwoWayMatching.mem_twoWayMatches_iff,
    Cslib.Algorithms.Lean.TwoWayMatching.twoWayMatches_eq_kmpMatchesList
  ]
  scope := "Establishes that every finite word `w : List α` (`[DecidableEq α]`) of length at \
    least `2` admits a nontrivial factorization `w = u ++ v` (`u ≠ []`, `v ≠ []`) equating \
    `localPeriod u v` and `w.minPeriod` (building on Mathlib's `List.HasPeriod` and the shared \
    `List.minPeriod`), with `u.length < w.minPeriod` whenever `1 < w.minPeriod`. The \
    strict-prefix clause makes the unary-word boundary hypothesis `1 < w.minPeriod` explicit \
    (words of period `1` still admit nontrivial critical factorizations, while no nonempty prefix \
    is shorter than `1`). Over `[LinearOrder α]`, the maximal-suffix construction \
    `criticalSplitPos` achieves equality of all local and global periods with \
    `criticalSplitPos w < w.minPeriod`, and drives the Crochemore–Perrin Two-Way exact \
    string-matching client (`twoWayMatches`, proved sound, complete, strictly increasing, and \
    equal to `KMP.kmpMatchesList`; machine-level time/space bounds are out of scope)."
