/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for `Finset.Rank`, `MultiscaleSchedule`, `UniformGrid`, and `CoarseProfile`

Checked concrete witnesses for `Finset.orderedRank`, `gapIndex`, `SameEmptyGap`,
`Multiscale.width`, `Multiscale.activeBands`, `uniformKeyBand`, `uniformOccupied`, a non-vacuous
instance of `Multiscale.exists_linear_constant_of_grid_step`, `strictlyVisible_reflectHistory`,
and `rightwardProfile` / `twoDirectionProfile` vanishing on `initialGrid`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry.Tests

open Cslib.DataStructure.SplayTree.Geometry

/-- Sample 3-key access sequence `[0, 2, 1]` used in concrete grid and profile checks. -/
@[expose] def sampleAccesses : List (Fin 3) := [0, 2, 1]

/-- Concrete predecessor-count rank witness on `{1, 3, 5, 7, 9}`. -/
example : Finset.orderedRank ({1, 3, 5, 7, 9} : Finset ℕ) 5 = 2 := by decide

/-- Concrete gap-index and empty-gap witnesses on row `0`. -/
example : gapIndex ({(0, 0), (3, 0)} : Finset (ℕ × ℕ)) 0 2 = 1 := by decide

example : SameEmptyGap ({(0, 0), (3, 0)} : Finset (ℕ × ℕ)) 0 1 2 :=
  ⟨by decide, by decide, by decide⟩

example : ¬ SameEmptyGap ({(0, 0), (2, 0)} : Finset (ℕ × ℕ)) 0 1 3 :=
  fun h => absurd h.2.2 (by decide)

/-- Concrete schedule width, active-band, key-band, and `uniformOccupied` evaluations. -/
example : Multiscale.width 2 1 = 16 := by decide

example : Multiscale.activeBands 5 2 = 3 := by decide

example : uniformKeyBand 2 (2 : Fin 3) = 1 := by decide

example : uniformOccupied sampleAccesses 2 = {(0, 0), (1, 0), (0, 1)} := by decide

/-- Non-vacuous instance of `Multiscale.exists_linear_constant_of_grid_step` at `m = 2`. -/
example : ∃ A : ℝ, (2 : ℝ) ≤ A * (2 : ℝ) := by
  obtain ⟨A, hA⟩ := Multiscale.exists_linear_constant_of_grid_step 0 0 1 (by decide)
  let F : ℕ → ℝ := fun D => if D < 2 then 1 else 0
  refine ⟨A, hA 2 2 1 F (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [F]; norm_num) ?_ ?_ ?_⟩
  · intro D
    dsimp only [F]
    split_ifs <;> norm_num
  · intro D _
    dsimp only [F]
    rw [ite_eq_right (by omega)]
  · intro D d k hD hd hband hk
    by_cases hD1 : D = 1
    · subst hD1
      have hbc : (2 ⌈/⌉ 1 : ℕ) = 2 := by decide
      rw [hbc]
      have hF1 : F 1 = 1 := by simp only [F, Nat.one_lt_two, ite_true]
      have hFnext : 0 ≤ F (1 * d) := by dsimp only [F]; split_ifs <;> norm_num
      have hlog : Multiscale.logFactor 0 d = 1 := by simp [Multiscale.logFactor]
      rw [hF1, hlog]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkf : 0 ≤ (k : ℝ) * F (1 * d) := mul_nonneg (Nat.cast_nonneg k) hFnext
      have hnonneg : 0 ≤ (2 : ℝ) / k := by positivity
      have hnonneg2 : 0 ≤ (2 : ℝ) * d / k := by positivity
      have hsq : (1 : ℝ) ≤ 2 * (k : ℝ) ^ 2 * 1 := by nlinarith
      nlinarith
    · have hnot : ¬ (2 ≤ 2 ⌈/⌉ D) := by
        rw [Nat.ceilDiv_eq_add_pred_div]
        have hlt : 2 + D - 1 < 2 * D := by omega
        exact not_le_of_gt
          ((Nat.div_lt_iff_lt_mul hD).mpr (by simpa only [Nat.mul_comm] using hlt))
      exact (hnot (hd.trans hband)).elim

/-- Concrete reflection witness: `(0, 2)` strictly visible in `[0, 2]` reflects to `(2, 2)`. -/
example :
    (2, 2) ∈ strictlyVisible (([0, 2] : List (Fin 3)).map Fin.rev)
      (reflectHistory ({(0, 1), (0, 2), (2, 2)} : History 3)) := by
  have h02 : IsStrictlyVisible ([0, 2] : List (Fin 3))
      ({(0, 1), (0, 2), (2, 2)} : History 3) (0, 2) := by
    refine ⟨1, by decide, rfl, by decide, by decide, ?_⟩
    intro y _ hne
    have hy : y = 1 ∨ y = 2 := by
      have : y.val ≠ 0 := fun h => hne (Fin.ext h)
      match y with
      | 0 => exact (this rfl).elim
      | 1 => exact .inl rfl
      | 2 => exact .inr rfl
    rcases hy with rfl | rfl <;> decide
  rw [strictlyVisible_reflectHistory]
  exact mem_reflectHistory (p := (0, 2)) |>.mpr (mem_strictlyVisible.mpr ⟨by decide, h02⟩)

/-- Concrete `rightwardProfile` and `twoDirectionProfile` vanishing on `initialGrid`. -/
example :
    rightwardProfile sampleAccesses 1 (initialGrid sampleAccesses) = 0 ∧
      twoDirectionProfile sampleAccesses 1 (initialGrid sampleAccesses) = 0 := by
  have hzero : ∀ {Y : List (Fin 3)}, rightwardProfile Y 1 (initialGrid Y) = 0 := by
    intro Y
    rw [rightwardProfile]
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun E hE => ?_
    have hsub := (mem_rightwardFamilies.mp hE).subset_strictlyVisible
    rw [strictlyVisible_initialGrid] at hsub
    simp [Finset.subset_empty.mp hsub]
  exact ⟨hzero, by rw [twoDirectionProfile, hzero, ← initialGrid_reflect, hzero]⟩

end Cslib.DataStructure.SplayTree.Geometry.Tests
