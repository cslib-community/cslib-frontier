/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.Hemachandra

/-!
# Collected result: Hemachandra's theorem `P^{NP[O(log n)]} = P^{NP}_{tt}`
-/

register_result "hemachandra-pnplog-eq-pnptt" where
  title := "Hemachandra's theorem: P^{NP[O(log n)]} = P^{NP}_{tt}"
  topic := "complexity classes"
  sources := [
    { paper := Hemachandra1989, theorem := unverified,
      locator := "Journal of Computer and System Sciences 39(3), pp. 299–322 (1989)" },
    { paper := BussHay1991, theorem := unverified,
      locator := "Information and Computation 91(1), pp. 86–102 (1991)" },
    { paper := Wagner1990, theorem := unverified,
      locator := "SIAM Journal on Computing 19(5), pp. 833–846 (1990)" },
    { paper := HemaspaandraOgihara2002, theorem := unverified,
      locator := "Section 1.2" }
  ]
  theorems := [Cslib.Complexity.PNPLog_eq_PNPtt]
  corollaries := [
    Cslib.Complexity.PWithParallelQueries_eq_setOf_polyTimeTruthTableReducible,
    Cslib.Complexity.PNPLog_eq_setOf_polyTimeTruthTableReducible_of_npComplete,
    Cslib.Complexity.PNPLog_eq_setOf_polyTimeTruthTableReducible_SAT,
    Cslib.Complexity.PNPLog_eq_iUnion_PWithOracleQueries_of_npComplete,
    Cslib.Complexity.PolyTimeTruthTableReducible.mem_PNPLog
  ]
  scope := "Unconditional over every instance encoding enc : α ↪ List Bool. Matches polynomial \
    time making at most c * Nat.log 2 |enc a| + c adaptive queries to an NP encBits oracle \
    (Cslib.Complexity.PNPLog) with polynomial-time truth-table reducibility to NP encBits \
    (Cslib.Complexity.PNPtt, defined directly via Cslib.Complexity.PolyTimeTruthTableReducible), \
    and via Cook–Levin with truth-table reducibility to SAT or any NP-complete language."
  reviewNote := "Pending independent non-author source check of exact theorem numbers in \
    Hemachandra1989, BussHay1991, Wagner1990, and HemaspaandraOgihara2002."
