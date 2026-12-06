/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.TimeLittleO

/-!
# Collected results: the deterministic time hierarchy theorem
-/

register_result "time-hierarchy" where
  title := "Arora–Barak: the deterministic time hierarchy theorem"
  topic := "time complexity"
  sources := [
    { paper := AroraBarak09, theorem := "Theorem 3.1", locator := "Section 3.1" }
  ]
  theorems := [
    Cslib.Complexity.DTIME_ssubset_DTIME_of_isLittleO
  ]
  scope := "DTIME f ⊂ DTIME g on binary words for time-constructible f and g with n ≤ f n and \
    f n * ln (f n) = o(g n), the textbook gap, with native multi-tape DTIME (any fixed number \
    of work tapes, constant factors absorbed). The source's definition of time-constructible \
    also asks for n ≤ g n; the Lean statement drops it for g and keeps it for f, where it is \
    needed. The proof diagonalizes over descriptions of a cutoff length that grows more slowly \
    than the input, so that the universal machine's overhead stays below the logarithmic gap; \
    it is not W. J. Paul's fixed-tape hierarchy."
