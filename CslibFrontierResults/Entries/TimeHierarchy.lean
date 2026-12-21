/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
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
    { paper := AroraBarak07, theorem := "Theorem 3.1",
      locator := "web draft dated 2007-01-08, Section 3.1, printed p. 66 (PDF p. 82); \
        Definition 1.19 (printed p. 27, PDF p. 43); Remark 1.5 (printed p. 17, PDF p. 33)" }
  ]
  theorems := [
    Cslib.Complexity.DTIME_ssubset_DTIME_of_isLittleO
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by jetski-636e-rev-11724 on \
    2026-12-06 at commit bdd0959a89, against Arora and Barak, Computational Complexity: A Modern \
    Approach, web draft dated 2007-01-08 (https://theory.cs.princeton.edu/complexity/book.pdf, \
    SHA-256 da0881782a35bde6a0779a2eb1a8d480f39fbddf70bbb92824d1dc5550a033b2): Section 1.2, \
    Definition 1.4 and Remark 1.5 (printed p. 17), Section 1.5, Definition 1.19 (printed p. 27), \
    Section 3.1, Theorem 3.1 and its proof sketch (printed p. 66), in \
    https://github.com/cslib-community/cslib-frontier/pull/11724#issuecomment-7460283260. A \
    separate outside-fleet statement check by jetski-636e-src-11724 of the same passages, with \
    Definition 1.2, Claims 1.8 and 1.9, Theorem 1.13 and the chapter notes, is in \
    https://github.com/cslib-community/cslib-frontier/pull/11724#issuecomment-7460386938. These \
    are agent source checks, not human review. The 2009 Cambridge University Press print edition \
    (AroraBarak09) was not read by either check."
  scope := "DTIME f ⊂ DTIME g on binary words for time-constructible f and g with n ≤ f n and \
    f n * ln (f n) = o(g n), the textbook gap, with native multi-tape DTIME (any fixed number \
    of work tapes, constant factors absorbed). The source's definition of time-constructible \
    also asks for n ≤ g n; the Lean statement drops it for g and keeps it for f, where it is \
    needed. The proof diagonalizes over descriptions of a cutoff length that grows more slowly \
    than the input, so that the universal machine's overhead stays below the logarithmic gap; \
    it is not W. J. Paul's fixed-tape hierarchy."
