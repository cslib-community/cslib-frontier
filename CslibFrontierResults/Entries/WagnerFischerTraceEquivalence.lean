/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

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
    Cslib.Algorithms.Lean.EditDistance.editDist_triangle,
    Cslib.Algorithms.Lean.EditDistance.editDist_self_eq_zero,
    Cslib.Algorithms.Lean.EditDistance.editDist_comm,
    Cslib.Algorithms.Lean.EditDistance.editDist_eq_zero_iff
  ]
  review := .recorded
  scope := "General natural-valued letter costs satisfying the zero-diagonal and directed \
    triangle inequalities on α ∪ {Λ} (Costs.IsMetric, without requiring symmetry or strict \
    positivity for Theorem 1 and the triangle inequality; symmetry editDist_comm under \
    Costs.IsSymmetric, and zero characterization editDist_eq_zero_iff under strictly positive \
    off-diagonal costs)."
