/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.GenerationTime
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.TimeBound

/-! # Quasi-linear Cook–Levin -/

register_result "quasilinear-cook-levin" where
  title := "Quasi-linear Cook–Levin: NTIME(n) reduces to 3SAT in quasi-linear time"
  topic := "NP-completeness"
  sources := [
    { paper := VanMelkebeek2007, theorem := "Lemma 2.2, first sentence, k = 1",
      locator := "Section 2.3, printed pp. 219–222" }
  ]
  theorems := [
    Cslib.Complexity.CookLevin.Quasilinear.exists_cnf_quasilinear_of_mem_NTIME_id,
    Cslib.Complexity.CookLevin.Quasilinear.exists_cnf_quasilinear_of_mem_NTIME
  ]
  corollaries := [
    Cslib.Complexity.CookLevin.Quasilinear.exists_cnf_of_mem_NTIME,
    Cslib.Complexity.CookLevin.Quasilinear.exists_local_cnf_of_mem_NTIME
  ]
  scope := "Nondeterministic time on the library's multi-tape machines, over any instance encoding \
    of length n; the source's machines have random access. \
    exists_cnf_quasilinear_of_mem_NTIME_id, the source's case: a problem in nondeterministic time \
    O(n) reduces to ThreeSAT by a map computable within time and space O(n log^d n) for some d, \
    whose formulas have at most c n log³ n clauses and variables below c n log³ n, with n + 2 for \
    n in these bounds. exists_cnf_quasilinear_of_mem_NTIME, for a time bound t and \
    T = t n + n + 2: if t n is computable in unary from the instance within time and space \
    O(T log^e T), the same holds with T in these bounds. Not proved here: the lemma's second \
    sentence, that bit i of the formula is computable in time polylog n and space O(log n); levels \
    of the quasi-linear-time hierarchy above the first, and the cases PT(n) and MajSAT. The \
    corollaries are steps on the same formula: exists_cnf_of_mem_NTIME gives a polynomial-time map \
    when t n is computable in unary from the instance in polynomial time, and \
    exists_local_cnf_of_mem_NTIME, with no computability assumption, computes each clause in time \
    polynomial in the number of bits of a time and the binary length of the clause index, from \
    those two numbers and one symbol of the instance encoding, with no space bound."
