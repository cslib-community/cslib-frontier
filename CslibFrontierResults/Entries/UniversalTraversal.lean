/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.USTCON.UniversalTraversal

/-!
# Polynomial-length Universal Traversal Sequences (AKLLR 1979)
-/

open Cslib.Complexity in
register_result "akllr-universal-traversal-sequences" where
  title := "Existence of polynomial-length universal traversal sequences"
  topic := "space complexity"
  sources := [
    { paper := AleliunasEtAl1979,
      theorem := "Theorem 8 (and §1, Theorem 4: cover time ≤ 2e(n - 1) and O(n³ log n) UTS)",
      locator := "UC Berkeley Memo UCB/ERL M79/54 (Aug 1979), §1 p. 1, §2 p. 2, §4 pp. 3–4" },
    { paper := Vadhan2012,
      theorem := "Example 3.8 (Universal Traversal Sequences for d-regular multigraphs)",
      locator := "Author published PDF (Pseudorandomness, 2012), §3.1 p. 54" }
  ]
  theorems := [
    exists_universalTraversalSequence,
    exists_componentUniversalTraversalSequence
  ]
  corollaries := [
    USTCONInstance.mem_USTCON_iff_exists_walkAt_of_componentUTS
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a (not human \
    review). Verified open-access sources: UC Berkeley Technical Report UCB/ERL M79/54 \
    (22 Aug 1979) for AleliunasEtAl1979 (SHA-256 f29765eb, §1 p. 1, §2 Thm. 4 p. 2, \
    §4 Thm. 8 pp. 3–4) and Salil Vadhan's published PDF for Vadhan2012 (SHA-256 bf2ce542, \
    Example 3.8 p. 54). Paywalled IEEE FOCS 1979 proceedings pagination (pp. 218–223) is \
    unverified. Non-vacuity witnesses verified in \
    CslibFrontierTests/Computability/Complexity/Problems/USTCON/UniversalTraversal.lean."
  scope := "Proves the probabilistic existence of polynomial-length universal and \
    component-universal traversal sequences over canonical d-regular rotation-labeled multigraphs \
    (Cslib.RotationMap (Fin n) (Fin d)). For all n and d, yields a port-label sequence \
    σ : List (Fin d) of length at most 8 * d ^ 2 * n ^ 3 * (Nat.clog 2 (n * d + 2) + 1) \
    visiting every vertex t from every starting vertex s in every connected d-regular rotation \
    map on Fin k for all k <= n. Also constructs the self-loop-padded d-regular rotation map \
    USTCONInstance.toRotationMap and characterizes I ∈ USTCON via walking a component-universal \
    traversal sequence. The log-space-with-advice complexity corollary (USTCON ∈ L/poly) is \
    outside this module."
