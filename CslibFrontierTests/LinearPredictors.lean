/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.MachineLearning.PACLearning.Halfspaces

/-!
# Halfspace shattering boundary checks

Checks both sides of shattering by homogeneous halfspaces in `ℝ²`: the standard basis is
shattered, while two points on one open ray (`(1, 0)` and `(2, 0)`) are not.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LinearPredictors

open Cslib.MachineLearning.PACLearning

/-- Homogeneous halfspaces shatter the standard basis of `ℝ²`. -/
example :
    SetShatters (homogeneousHalfspaces 2) (Set.range fun k : Fin 2 => Pi.single k (1 : ℝ)) :=
  homogeneousHalfspaces_eq_positivityClass ▸
    setShatters_positivityClass_range (homogeneousForm 2) _ fun t =>
      ⟨t, fun i => by simp [dotProduct_single]⟩

/-- Two points on one open ray are not shattered by homogeneous halfspaces: any halfspace
containing `(2, 0)` also contains `(1, 0)`. -/
example :
    ¬ SetShatters (homogeneousHalfspaces 2) {![1, 0], ![2, 0]} := by
  intro h
  obtain ⟨c, hc, hcW⟩ := h {![2, 0]} (by simp)
  obtain ⟨w, rfl⟩ := mem_homogeneousHalfspaces.1 hc
  have h2 := congrArg (fun s => (![2, 0] : Fin 2 → ℝ) ∈ s) hcW
  have h1 := congrArg (fun s => (![1, 0] : Fin 2 → ℝ) ∈ s) hcW
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Set.mem_inter_iff, Set.mem_preimage,
    Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
    Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_insert_iff, Matrix.vecCons_inj,
    OfNat.one_ne_ofNat, and_true, or_false, eq_iff_iff, iff_false, not_lt, Nat.ofNat_pos,
    mul_pos_iff_of_pos_right, OfNat.ofNat_ne_one, or_true, iff_true] at h1 h2
  linarith

end CslibFrontierTests.LinearPredictors
