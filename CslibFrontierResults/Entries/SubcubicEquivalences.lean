/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.SubcubicEquivalences

/-! # `FreeM Q` subcubic equivalence web and log-free Kleene APSP reduction -/

register_result "subcubic-equivalences-freem-query-web" where
  title := "Query-model subcubic equivalence web and log-free Kleene block-APSP reduction"
  topic := "fine-grained complexity"
  sources := [
    { paper := VassilevskaWilliamsWilliams2018,
      theorem := "Theorem 1.1 (items 1, 3, 5–7), Theorem 4.1, Theorem 4.2, Theorem 5.2",
      locator := "JACM full-version author preprint (tria-mmult-jv.pdf): §1, Theorem 1.1 \
        (p. 3); §4.1, Theorem 4.1 (p. 14); §4.2, Theorem 4.2 (pp. 15, 18–19); §5, \
        Theorem 5.2 (pp. 23–25)" }
  ]
  theorems := [
    Cslib.Query.eval_negTriViaMinPlusVerify,
    Cslib.Query.cost_negTriViaMinPlusVerify_le,
    Cslib.Query.eval_metricityViaMinPlusVerify,
    Cslib.Query.cost_metricityViaMinPlusVerify,
    Cslib.Query.eval_negTriViaMetricity,
    Cslib.Query.cost_negTriViaMetricity_le,
    Cslib.Query.isShortestDistances_apspViaMinPlus,
    Cslib.Query.cost_apspViaMinPlus_le,
    Cslib.Query.isShortestDistances_apspBySquaring_of_bounded,
    Cslib.Query.eval_minPlusViaVerify,
    Cslib.Query.cost_minPlusViaVerify_le_rpow,
    Cslib.Query.eval_minPlusViaMetricity,
    Cslib.Query.cost_minPlusViaMetricity_le_rpow,
    Cslib.Query.isShortestDistances_apspViaVerify,
    Cslib.Query.cost_apspViaVerify_le_rpow,
    Cslib.Query.isShortestDistances_apspViaMetricity,
    Cslib.Query.cost_apspViaMetricity_le_rpow
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against \
    VassilevskaWilliamsWilliams2018 JACM preprint tria-mmult-jv.pdf (SHA-256 086cb051) and \
    FOCS 2010 tria-mmult-conf.pdf (SHA-256 a78491e5); CLRS2009 paywalled/unverified; \
    not human review."
  scope := "FreeM Q query-model subroutine call-count reductions over MinTropical (WithTop ℤ) \
    (without -∞). Establishes one-call reductions from Negative Triangle to 2n × 2n (min, +) \
    verification and to 3n × 3n symmetric metricity (IsMetricMatrix), a one-call reduction from \
    symmetric metricity to (min, +) verification, Kleene's log-free recursive block-APSP \
    reduction apspViaMinPlus (cost ≤ 3 τ(2n) + σ(2n) under 4× doubling), bounded-entry \
    correctness of apspBySquaring (cf. CLRS2009) under NoNegCycle ∧ FiniteEntriesBounded G M, \
    and FreeM.cost exponent transfers from O(n^{3 - δ}) MinPlusVerify or SymMetricity \
    subroutines (0 ≤ δ ≤ 2) to O(n^{3 - δ / 3} log W) (min, +) product and \
    O(n^{3 - δ / 3} log n log (n M)) APSP. Pure reduction overhead (weight shifts, threshold \
    scans, block indexing) is uncharged in FreeM Q; this is not a Word-RAM running-time \
    theorem."
