/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.EditDistance.TraceEquivalence

/-! # Collected results on general-cost Wagner–Fischer trace equivalence -/

register_result "wagner-fischer-trace-equivalence" where
  title := "General-cost Wagner–Fischer edit distance equals minimum sequential edit cost"
  topic := "string algorithms"
  sources := [
    { paper := WagnerFischer1974,
      theorem := "Section 3, Theorem 1 (equivalence of minimum edit-sequence cost and edit \
        distance for ℕ-valued costs under the Section 2 metric criterion on α ∪ {Λ})",
      locator := "J. ACM 21(1):168–173 (January 1974), open PDF \
        (computingbiology.github.io/docs/wagner1974.pdf), §2 p. 169 (PDF p. 2) & §3 Theorem 1 \
        p. 171 (PDF p. 4)" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.EditDistance.isLeast_editDist_editSeq,
    Cslib.Algorithms.Lean.EditDistance.editDist_triangle
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) against WagnerFischer1974 J. ACM 21(1):168–173 PDF \
    (https://computingbiology.github.io/docs/wagner1974.pdf, SHA-256 0df02c50, §2 p. 169 / PDF \
    p. 2 metric criterion & §3 Thm. 1 p. 171 / PDF p. 4; DP recurrence §4 Thms. 2–3 p. 171 is \
    baked into Basic.lean's editDist and omitted from sources) and Lean declarations \
    Costs.IsMetric, editDist, isLeast_editDist_editSeq, and editDist_triangle (specialized from \
    nonnegative real costs to ℕ-valued costs). Confirmed faithful."
  scope := "General natural-valued letter costs satisfying the zero-diagonal and directed \
    triangle inequalities on α ∪ {Λ} (Costs.IsMetric, without requiring symmetry or strict \
    positivity). Unit.lean specializes these results and the companion metric laws \
    (editDist_self_eq_zero, editDist_comm, editDist_eq_zero_iff) to Costs.unit."
