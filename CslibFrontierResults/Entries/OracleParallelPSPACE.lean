/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.ParallelNP
import CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACE

/-!
# Collected results: parallel NP queries (`Θ₂P`) and oracle PSPACE
-/

register_result "buss-hay-pnplog-eq-pnpparallel" where
  title := "Buss–Hay collapse: P^{NP[O(log n)]} = P^{NP||}"
  topic := "complexity classes"
  sources := [
    { paper := BussHay1991, theorem := unverified,
      locator := "Information and Computation 91(1), pp. 86–102 (1991)" },
    { paper := HemaspaandraOgihara2002, theorem := unverified,
      locator := "Section 1.2" }
  ]
  theorems := [Cslib.Complexity.PNPLog_eq_PNPParallel]
  scope := "Unconditional over every instance encoding enc : α ↪ List Bool. Matches polynomial \
    time making at most c * Nat.log 2 |enc a| + c adaptive queries to an NP encBits oracle \
    (Cslib.Complexity.PNPLog) with polynomial time making a single non-adaptive round of parallel \
    queries to an NP encBits oracle (Cslib.Complexity.PNPParallel)."
  reviewNote := "Pending independent non-author source check of exact theorem numbers in \
    BussHay1991 and HemaspaandraOgihara2002."

register_result "wagner-oddmaxsat-pnplog-complete" where
  title := "Wagner completeness: clause-count parity OddMaxSAT is P^{NP[O(log n)]}-complete"
  topic := "complexity classes"
  sources := [
    { paper := Wagner1990, theorem := unverified,
      locator := "SIAM Journal on Computing 19(5), pp. 833–846 (1990)" },
    { paper := Wagner1987, theorem := unverified,
      locator := "Theoretical Computer Science 51(1–2), pp. 53–80 (1987)" },
    { paper := HemaspaandraOgihara2002, theorem := unverified,
      locator := "Section 1.2" }
  ]
  theorems := [Cslib.Complexity.OddMaxSAT_PNPLogComplete]
  corollaries := [Cslib.Complexity.OddMaxSAT_mem_PNPLog]
  scope := "Unconditional under polynomial-time many-one reductions (PolyTimeComplete). \
    Cslib.Complexity.OddMaxSAT is the clause-count parity MaxSAT language: CNF formulas φ over ℕ \
    (encoded by encCNF) whose maximum number of simultaneously satisfiable clauses \
    (MaxSAT.maxClauseScore φ) is odd (complete for Θ₂P = P^{NP[O(log n)]}, distinct from \
    lexicographically maximum satisfying assignment parity)."
  reviewNote := "Pending independent non-author source check of exact theorem numbers in \
    Wagner1990 and Wagner1987."

register_result "pspace-with-pspace-oracle-eq-pspace" where
  title := "An oracle in PSPACE adds nothing to PSPACE (PSPACE^A = PSPACE)"
  topic := "space complexity"
  sources := [
    { paper := AroraBarak09, theorem := "Theorem 3.7",
      locator := "Section 3.4 (oracle Turing machines) and Theorem 3.7" },
    { paper := LadnerLynch1976, theorem := unverified,
      locator := "Section 2 (contrast with uncharged write-only query-tape model)" }
  ]
  theorems := [Cslib.Complexity.PSPACEWithOracle_eq_PSPACE]
  corollaries := [
    Cslib.Complexity.PSPACE_subset_PSPACEWithOracle,
    Cslib.Complexity.PSPACEWithOracle_subset_PSPACE,
    Cslib.Complexity.PSPACEWithOracle_empty,
    Cslib.Complexity.PWithOracle_subset_PSPACEWithOracle
  ]
  scope := "Unconditional over every instance encoding enc : α ↪ List Bool and every oracle \
    language A ∈ PSPACE encBits. Cslib.Complexity.PSPACEWithOracle charges output length, every \
    work tape, the pending oracle query buffer, and the answer tape against a polynomial bound in \
    |enc a| on the deterministic multi-tape oracle machine (Turing.MultiTapePTM.answerStep), \
    contrasting with Ladner–Lynch's uncharged write-only query-tape model for sublinear space."
  reviewNote := "Pending independent non-author source check."
