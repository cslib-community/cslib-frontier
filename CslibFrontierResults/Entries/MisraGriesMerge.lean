/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Streaming.MisraGries.Merge

/-!
# Collected results: mergeable Misra–Gries error guarantees
-/

register_result "misra-gries-merge-error" where
  title := "Misra–Gries error and counter-cap guarantees survive arbitrary merge trees"
  topic := "streaming algorithms"
  sources := [
    { paper := AgarwalCormodeHuangPhillipsWeiYi2013,
      theorem := "Theorem 2.2 (MergeableMinError branch)",
      locator := "Full version, pp. A:7–A:8; discarded-mass invariant in Lemma 2.1" }
  ]
  theorems := [
    Cslib.Streaming.MisraGries.IsSummary.merge,
    Cslib.Streaming.MisraGries.isSummary_mergeTree
  ]
  review := .agentReviewed
  reviewNote := "Independent agent ds50-review-mg-733c5386 checked the Utah-hosted full version, \
    pp. A:2–A:3 and A:7–A:8, against the definitions and statements at 62c4cd6. \
    The source check accepts the integer-weighted and mixed-capacity extensions and the \
    precise error/counter-cap scope; it is not a machine-time or native-storage certification. \
    See https://github.com/cslib-community/cslib-frontier/pull/11485#issuecomment-7454357266."
  scope := "For every decidable-equality item type, natural counter budget k and binary tree of \
    nonnegative integer-weighted batches, repeated counter cancellation and merging preserve \
    at most k distinct counters, counterwise underestimation, and a common error D satisfying \
    (k+1)*D + storedMass ≤ inputMass. This gives the pointwise error and heavy-hitter guarantees \
    without dependence on merge-tree depth. Inputs to an individual merge may have larger \
    counter budgets than k. This is the deterministic error and counter-cap result for \
    MergeableMinError; real weights, machine time, native storage and the SpaceSaving branch \
    are not included."
