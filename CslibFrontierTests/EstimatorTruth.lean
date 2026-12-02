/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Estimates
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.NarrowTruth

/-! # Boundary examples for the exact estimator tables -/

namespace CslibFrontierTests.EstimatorTruth

open Finset Matrix Matrix.HierarchyParams.H4RankEnvironment Cslib.Probability

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (HP : FourthRootHierarchyParams 16 1 16 32 8)

-- A positive budget reads the base reward even when the precision guard is closed.
example (σ : Environment 3 3) (x : ZMod 3) :
    let v : VecTask 3 := ⟨0, 0, [], 0, .reward⟩
    ¬ Open 1 1 (v.rank HP.k) v.stage v.u ∧
      vecEst ⟨1, 0, 0, 1, 0, 0⟩ (fun _ => 1)
        (fun _ => (⟨0, 0⟩ : Estimates 3 HP)) 1 v σ x = 1 := by
  constructor
  · change ¬ Open 1 1 1 0 0
    decide
  · rfl

/-- The only transition is from vertex zero to the last represented vertex. -/
private noncomputable def base : HierarchyBase HP where
  n := 2
  matrix i j := if i.val = 0 ∧ j.val = 1 then 1 else 0
  upper := by
    intro i j h
    change (if i.val = 0 ∧ j.val = 1 then (1 : ℝ) else 0) = 0
    split_ifs with hij
    · exact (h (show i.val < j.val by omega)).elim
    · rfl
  nonneg i j := by split_ifs <;> norm_num
  row := by
    intro i
    let j : Fin (2 * (HP.m + 1) ^ 0) := ⟨1, by simp⟩
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
    rw [Fintype.sum_eq_single j]
    · split_ifs <;> norm_num
    · intro k hk
      have hval : k.val ≠ 1 := fun hv => hk (Fin.ext hv)
      simp [hval]

private def horizon : Horizon 3 := ⟨0, 1, by decide, by decide⟩

private theorem fits : (base HP).Fits horizon 0 := ⟨by simp [base, HierarchyBase.size], le_rfl⟩

example : (base HP).stage 3 0 0 1 = 1 ∧ (base HP).stage 3 0 0 2 = 0 := by
  have h := (fits HP).size_le
  constructor
  · have he := congrFun (congrFun (HierarchyBase.stage_eq h)
        ((base HP).embed 3 0 h ⟨0, by simp [base, HierarchyBase.size]⟩))
        ((base HP).embed 3 0 h ⟨1, by simp [base, HierarchyBase.size]⟩)
    rw [extendBlock_apply_apply ((base HP).embed 3 0 h).injective
      ((base HP).embed 3 0 h).injective] at he
    rw [HierarchyBase.exact, Matrix.hierarchy_zero] at he
    change (base HP).stage 3 0 ((0 : ℕ) : ZMod 3) ((1 : ℕ) : ZMod 3) =
      (if (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 then 1 else 0) at he
    simpa using he
  · apply HierarchyBase.stage_zero_right
    change 2 * (HP.m + 1) ^ 0 ≤ (2 : ZMod 3).val
    rw [pow_zero, mul_one]
    decide

private def frame : RowFrame 3 2 where
  source := 0
  terminal := 1
  ne := by decide
  u := 0
  a := 0
  t := 0
  usage_le := le_rfl
  ss := []
  st := []

example :
    NarrowLaw frame 4 4 (fun _ _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 0) 0 0 where
  φh _ _ := rfl
  ρ0 _ := zero_le_one
  ρ1 _ := le_rfl
  τ0 _ := zero_le_one
  τ1 _ := le_rfl
  gate := ⟨1, zero_lt_one, fun _ _ => rfl, by norm_num⟩
  column := ⟨0, 0, 0, le_rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ h => (h rfl).elim, by norm_num⟩
  nonneg _ _ := le_rfl
  mass _ := by simp

end CslibFrontierTests.EstimatorTruth
