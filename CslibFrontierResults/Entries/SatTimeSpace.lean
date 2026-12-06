/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Satisfiability

/-! # Time–space lower bounds for satisfiability -/

register_result "sat-time-space-lower-bound" where
  title := "Time–space lower bound for SAT: SAT is outside TISP(n^1.1, n^0.1)"
  topic := "time complexity"
  sources := [
    { paper := AroraBarak09, theorem := "Theorem 5.13",
      locator := "public draft of 2007-01-08, Section 5.4, printed p. 96" }
  ]
  theorems := [
    Cslib.Complexity.not_SAT_mem_TISP,
    Cslib.Complexity.not_ThreeSAT_mem_TISP
  ]
  corollaries := [
    Cslib.Complexity.exists_not_SAT_mem_TISP_rpow,
    Cslib.Complexity.exists_not_ThreeSAT_mem_TISP_rpow
  ]
  scope := "Deterministic multitape machines with a read-only input tape, space counted as visited \
    work cells, on formulas in the binary encoding encCNF, with n the length of the code. For \
    0 < q ≤ p with p² + 2 p r < 2 q², neither SAT nor ThreeSAT is decided by one machine in time \
    O(n^(p/q)) and space O(n^(r/q)); this includes TISP(n^1.1, n^0.1), the source's Theorem 5.13. \
    The corollaries: for every real c < √2 there is d > 0 such that neither is decided in time \
    O(n^c) and space O(n^d); this is a step towards the bound of Lipton and Viglas, which is for \
    random-access machines and is not proved here. Not proved here either: the lower bound for \
    space read as ever-nonblank cells; the golden-ratio and 2 cos(π/7) exponents; \
    co-nondeterministic or nondeterministic variants."
