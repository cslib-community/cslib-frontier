/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.SAT.F2PolySystemSAT

/-!
# Collected results: sub-`2 ^ n` `GF(2)` polynomial-system SAT
-/

open Cslib.Algorithms.SAT

register_result "lptwy-f2-polysystem-sat" where
  title := "Sub-2^n randomized word-RAM satisfiability for degree-d GF(2) polynomial systems"
  topic := "SAT and exponential algorithms"
  sources := [
    { paper := LokshtanovPaturiTamakiWilliamsYu2017,
      theorem := "Theorem 1.1 and Lemma 3.3 (q = 2 randomized algorithm for degree-k polynomial \
        systems)",
      locator := "Author copy polyEq.pdf (Princeton, 13 pp., SHA-256 5a048bca), §1.1 Thm. 1.1 \
        pp. 1–2 and §3 Lemmas 3.1–3.3 pp. 5–6" }
  ]
  theorems := [
    lptwyPMF_false_of_not_satisfiable,
    lptwyPMF_true_ge_of_satisfiable,
    lptwyProgram_spec,
    lptwyProgram_reject_of_not_satisfiable,
    lptwyProgram_accept_ge_of_satisfiable,
    exists_lptwyWordRAMTime_lt_two_pow
  ]
  corollaries := [
    lptwyProgram_accept_two_mul_ge_of_satisfiable,
    lptwyWordRAMTime_lt_two_pow,
    not_readsWidth_lptwyProgram
  ]
  review := .agentReviewed
  reviewNote := "Checked by reviewer-t1-1c-shard1 on 2026-12-11 at commit 6234d7e3c21 (not human \
    review) against LokshtanovPaturiTamakiWilliamsYu2017 \
    https://www.cs.princeton.edu/~hy2/files/polyEq.pdf (13 pp., SHA-256 5a048bca, §1.1 Thm. 1.1 \
    pp. 1–2, §3 Lemmas 3.1–3.3 pp. 5–6; SODA 2017 proceedings pagination not inspected). Verified \
    lptwyProgram, lptwyWordRAMTime, all 6 primary theorems, and all 3 corollaries."
  scope := "Certified width-blind randomized Cslib.WordRAM (Basis.standard) realization of the \
    LPTWY algorithm over GF(2) for syntactic multilinear systems sys : F2PolySystem n m of \
    degree ≤ d. For any word width w with Fits w (lptwyWordBound d reps sys) and fuel \
    T ≥ lptwyWordRAMTime d reps sys, lptwyProgram halts within T instructions making at most \
    lptwyRandCalls d reps coin flips, has zero false positives \
    (lptwyProgram_reject_of_not_satisfiable), accepts every satisfiable degree-≤ d system with \
    probability ≥ 1 - (5/8)^reps (≥ 1 - 2^(-k) for reps = 2 * k), and achieves worst-case time \
    strictly below 2^(n - n / (12 * max d 1)) whenever m + sys.syntaxSize ≤ A * (n + 1)^c for \
    large enough n (exists_lptwyWordRAMTime_lt_two_pow, with block size \
    n₂ = lptwyBlock n d ≥ n / (6 * d) for d ≥ 1 and large n; achieves the same 2^((1 - 1/O(d))n) \
    exponential savings as Theorem 1.1 / Lemma 3.3, which gives 1/(5k) for k > 2 and 0.8765 for \
    k = 2). Formalizes the GF(2) case (not general GF(q))."
