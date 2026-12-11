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
    { paper := WagnerFischer1974, theorem := "Theorem 1",
      locator := "§3, p. 171, under the §2, p. 169 metric criterion" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.EditDistance.isLeast_editDist_editSeq,
    Cslib.Algorithms.Lean.EditDistance.editDist_triangle
  ]
  review := .recorded
  scope := "General natural-valued letter costs satisfying the zero-diagonal and directed \
    triangle inequalities on α ∪ {Λ} (Costs.IsMetric, without requiring symmetry or strict \
    positivity). Unit.lean specializes these results and the companion metric laws \
    (editDist_self_eq_zero, editDist_comm, editDist_eq_zero_iff) to Costs.unit."
