/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.DataStructure.KServer.LowerBound

/-!
# Collected results: Manasse–McGeoch–Sleator `(k, h)` server lower bound

Registers the general `(k, h)` deterministic `k`-server lower bound `k / (k - h + 1)`
([ManasseMcGeochSleator1990], Section 5, Theorem 6 and Corollary 7) from
`CslibFrontier.DataStructure.KServer.LowerBound`.
-/

section
open Cslib.DataStructure.KServer

register_result "kserver-general-kh-lower-bound" where
  title := "Manasse–McGeoch–Sleator k/(k - h + 1) lower bound against h offline servers"
  topic := "algorithms"
  sources := [
    { paper := ManasseMcGeochSleator1990,
      theorem := "Section 5, Theorem 6 (k / (k - h + 1) lower bound and following \
        competitive-ratio remark)",
      locator := "J. Algorithms 11(2):208–230 (1990), author PDF \
        (cs.cmu.edu/~sleator/papers/server-problems.pdf), §5 Theorem 6 pp. 220–222 \
        (PDF pp. 13–15)" }
  ]
  theorems := [
    exists_ratio_violation_kh,
    not_competitive_kh_of_lt,
    not_isCompetitiveAnyInit_kh_of_lt
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) against ManasseMcGeochSleator1990 primary PDF \
    (https://www.cs.cmu.edu/~sleator/papers/server-problems.pdf, SHA-256 2aa757ee, §5 Theorem 6 \
    printed pp. 220–222 / PDF pp. 13–15; h = k specialization Corollary 7 p. 222 omitted from \
    sources) and Lean declarations exists_ratio_violation_kh, not_competitive_kh_of_lt, and \
    not_isCompetitiveAnyInit_kh_of_lt. Confirmed faithful."
  scope := "Unconditional deterministic online lower bound on any metric M : NatMetric α with \
    k + 1 distinct points (via injective s₀ : Fin k → α and z avoiding s₀, or injective \
    s : Fin (k + 1) → α) comparing any deterministic online k-server strategy \
    A : DetStrategy (problem M k) against valid h-server offline schedules \
    (Problem.ValidSchedule on problem M h) for 1 ≤ h ≤ k and any offline initial configuration \
    t₀ : Fin h → α. For every rational ratio p / q < k / (k - h + 1) (stated as \
    p * (k - h + 1) < k * q) and every additive constant b : Nat, exhibits a finite request \
    sequence reqs and valid h-server schedule satisfying p * OPT_h + b < q * cost_A \
    (exists_ratio_violation_kh), with integer-ratio corollaries not_competitive_kh_of_lt and \
    not_isCompetitiveAnyInit_kh_of_lt. Unlike the h = k specialization exists_ratio_violation, \
    does not require t₀ to share positions with s₀: the first request z moves t₀ to the selected \
    h-subset of S at fixed initial cost independent of the sequence length. Randomized online \
    algorithms against oblivious adversaries (where O(log k) / H_k bounds hold on uniform metrics) \
    and positive work-function upper bounds (2k - 1) remain out of scope here."

end
