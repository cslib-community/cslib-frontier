/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.MissingString
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime

/-!
# Collected results: `Missing-String` local algorithms and `i.o.` advice time hierarchy
-/

register_result "vyas-williams-missing-string-local-algorithms" where
  title := "Vyas–Williams: 2M-probe greedy and O(K log K)-probe local decision-tree algorithms \
    for Missing-String"
  topic := "query complexity"
  sources := [
    { paper := VyasWilliams2023,
      theorem := "Theorem 17, Theorem 18, and Remark 19",
      locator := "LIPIcs ITCS 2023 Vol. 251, §2.2 pp. 99:10–99:11, §3 pp. 99:11–99:12" }
  ]
  theorems := [
    Cslib.Complexity.MissingString.greedyMissingTree_avoids,
    Cslib.Complexity.MissingString.greedyMissingTree_depth_le,
    Cslib.Complexity.MissingString.greedyMissingTree_depth_le_pred,
    Cslib.Complexity.MissingString.localMissingString_avoids,
    Cslib.Complexity.MissingString.localMissingBitTree_depth_le,
    Cslib.Complexity.MissingString.localMissingBitTree_depth_le_log
  ]
  corollaries := [
    Cslib.Complexity.MissingString.exists_hard_function_of_localMissing
  ]
  review := .recorded
  reviewNote := "Primary LIPIcs ITCS 2023 PDF (SHA-256 a7ff88d86b5b729d) read by authoring agent \
    on 2026-12-07 UTC; independent 6-point Lean statement audit (without primary PDF inspection) \
    by up-rev-12185-r2 in \
    https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7494780260. Not yet \
    checked against the primary source by a non-author or human reviewer."
  scope := "Unconditional deterministic query-complexity formalization over canonical \
    Cslib.DecisionTree querying table bits (Fin M × Fin N) of T : Fin M → BitString N for all \
    M < 2 ^ N (and 1 ≤ K with M ≤ K * N for the block-partitioned local algorithm). Proves exact \
    avoidance (AvoidsTable) with greedy depth ≤ 2 * M (≤ 2 * M - 1 for M ≥ 1, matching Theorem 17 \
    and Remark 19's bit-probe count) and per-bit local depth ≤ 2 * K * blockLen K + 1 = \
    O(K log K) (Theorem 18's probe bound), plus non-uniform lower-bound transfer \
    (exists_hard_function_of_localMissing). Random-access RAM time and space bounds from \
    Theorems 17–18 are not claimed in MissingString.lean."

register_result "vyas-williams-io-advice-time-hierarchy" where
  title := "Vyas–Williams: unrelativized infinitely-often deterministic time hierarchy with \
    n + α(n) advice"
  topic := "time complexity"
  sources := [
    { paper := VyasWilliams2023,
      theorem := "Theorem 1 (unrelativized A = ∅ case)",
      locator := "LIPIcs ITCS 2023 Vol. 251, §1.1 p. 99:3 and §3.1 p. 99:13" }
  ]
  theorems := [
    Cslib.Complexity.exists_DTIME_not_subset_infinitelyOften_DTIMEWithAdvice
  ]
  corollaries := [
    Cslib.Complexity.exists_adviceTimeDiagonal_mem_DTIME,
    Cslib.Complexity.adviceTimeDiagonal_notMem_infinitelyOften_DTIMEWithAdvice
  ]
  review := .recorded
  reviewNote := "Primary LIPIcs ITCS 2023 PDF (SHA-256 a7ff88d86b5b729d) read by authoring agent \
    on 2026-12-07 UTC; independent 6-point Lean statement audit (without primary PDF inspection) \
    by up-rev-12185-r2 in \
    https://github.com/cslib-community/cslib-frontier/pull/12185#issuecomment-7494780260. Not yet \
    checked against the primary source by a non-author or human reviewer."
  scope := "Unrelativized (A = ∅) case of Vyas–Williams Theorem 1 on native Turing.MultiTapeTM \
    (DTIME and DTIMEWithAdvice using input-first encWithAdvice = encProd encBits encBits) against \
    slice-inhabited InfinitelyOften encBits. Assumes n ≤ t₁ n, ComputableInO time-constructibility \
    of t₁ and α, and the explicit dominance hypothesis for t₂ over the dyadic-block Missing-String \
    diagonalizer's polynomial-plus-exponential simulation overhead. Oracle-relativized TIME^A \
    separations of Theorem 1 are not formalized here."
