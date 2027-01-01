/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PropertyTesting.LinearPCPP

/-!
# Collected results: linear-length 3-query PCPPs for IP_n and CQ_n (O'Donnell Exercise 7.17)
-/

register_result "odonnell-linear-pcpp-ip-cq" where
  title := "3-query linear-length PCPPs for inner product mod 2 and complete quadratic"
  topic := "property testing"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 7.17 (3-query length-O(n) PCPPs for IP_n and CQ_n)",
      locator := "arXiv:2105.10386v1, §7.5, printed p. 197" }
  ]
  theorems := [
    Cslib.PCP.LocalTest.IsPCPP.of_exact_of_radius,
    Cslib.BitString.exists_mem_dotProductOneSet_hammingDist_le,
    Cslib.BitString.isPCPP_ipPcppTest,
    Cslib.BitString.completeQuadratic_eq_true_iff,
    Cslib.BitString.exists_mem_completeQuadraticOneSet_hammingDist_le,
    Cslib.BitString.isPCPP_cqPcppTest
  ]
  scope := "All even positive lengths n = 2m (m ≥ 1) for IP_n = dotProductOneSet m and all \
    lengths n ≥ 2 for CQ_n = completeQuadraticOneSet n (the exact nonempty ranges of both \
    properties). Uses 3-query LocalTest PCPP systems ipPcppTest m (proof length 2m + 1, 2m + 2 \
    checks, universal rejection rate 1/4) and cqPcppTest n (proof length 3n + 2, 3n + 3 checks, \
    universal rejection rate 1/9), both derived via the shared bounded-radius exactness criterion \
    IsPCPP.of_exact_of_radius and Hamming covering radius 2."
