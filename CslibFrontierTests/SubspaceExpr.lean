/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Basic

/-! Tests for unrestricted and labelled inputs, and a witness for the dimension-calculus axioms. -/

set_option linter.privateModule false

open Cslib.SubspaceExpr Matrix

private def oneInput (label : Option Unit) : PPExpr ℚ Unit Unit where
  σ := Unit
  γ := Unit
  lab := fun _ => label
  P := 1
  Q := 0

private theorem mem_oneInput (label : Option Unit) (S : Unit → Submodule ℚ ℚ) (w : Unit → ℚ) :
    w ∈ (oneInput label).eval S ↔ w () ∈ PPExpr.labSub S label := by
  rw [PPExpr.mem_eval]
  change (∃ v : Unit → ℚ, (∀ _ : Unit, v () ∈ PPExpr.labSub S label) ∧
    matMap (0 : Matrix Unit Unit ℚ) v = 0 ∧ matMap (1 : Matrix Unit Unit ℚ) v = w) ↔ _
  simp [matMap_one, matMap_zero]

example :
    let S : Unit → Submodule ℚ ℚ := fun _ => ⊥
    let v : Unit → ℚ := fun _ => 1
    v ∈ (oneInput none).eval S ∧ v ∉ (oneInput (some ())).eval S := by
  simp [mem_oneInput, PPExpr.labSub]

example : DimCalculus ℚ Unit where
  dim _ := 0
  dim_nonneg _ := le_rfl
  dim_mono _ := le_rfl
  dim_dsum _ := by simp
  dim_kernel _ _ := by simp
