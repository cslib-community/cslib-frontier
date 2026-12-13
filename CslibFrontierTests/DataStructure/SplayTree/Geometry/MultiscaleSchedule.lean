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

Checked concrete witnesses for `Finset.orderedRank`, `gapIndex`, `uniformKeyBand`,
`uniformOccupied`, a non-vacuous instance of `Multiscale.exists_linear_constant_of_grid_step`,
`strictlyVisible_reflectHistory`, and `rightwardProfile` / `twoDirectionProfile` vanishing on
`initialGrid`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry.Tests

open Cslib.DataStructure.SplayTree.Geometry

/-- Sample 3-key access sequence `[0, 2, 1]` used in concrete grid and profile checks. -/
@[expose] def sampleAccesses : List (Fin 3) := [0, 2, 1]

/-- Concrete predecessor-count rank witness on `{1, 3, 5, 7, 9}`. -/
example : Finset.orderedRank ({1, 3, 5, 7, 9} : Finset ℕ) 5 = 2 := by decide

/-- Concrete gap-index, key-band, and `uniformOccupied` evaluations. -/
example : gapIndex ({(0, 0), (3, 0)} : Finset (ℕ × ℕ)) 0 2 = 1 := by decide

example : uniformKeyBand 2 (2 : Fin 3) = 1 := by decide

example : uniformOccupied sampleAccesses 2 = {(0, 0), (1, 0), (0, 1)} := by decide

/-- Universal-in-`m` (`4 ≤ m`, `logExp = 1`) instance of
`Multiscale.exists_linear_constant_of_grid_step 1 1 1`, paired with a concrete `m = 4` grid
family `F4 D := if D < 4 then (4 / D : ℕ) else 0` where `D ≥ 2`, `F4 (1 * 2) = 2 > 0`, and
`Multiscale.logFactor 1 d ≥ 3` all execute non-vacuously. -/
example :
    (∃ A : ℝ, ∀ (m : ℕ) (N : ℝ) (F : ℕ → ℝ),
      4 ≤ m → N ≤ (m : ℝ) + ((m : ℝ) + F 1) →
      (∀ D, m ≤ D → F D = 0) →
      (∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ m ⌈/⌉ D → 2 ≤ k →
        F D ≤ 2 * ((k : ℝ) * F (D * d) + N / k +
          ((m ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * Multiscale.logFactor 1 d +
          ((m ⌈/⌉ D : ℕ) : ℝ) * d / k)) →
      N ≤ A * (m : ℝ)) ∧
    (let F4 : ℕ → ℝ := fun D => if D < 4 then ((4 / D : ℕ) : ℝ) else 0
     0 < F4 (1 * 2) ∧ 3 ≤ Multiscale.logFactor 1 2 ∧
     ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ 4 ⌈/⌉ D → 2 ≤ k →
       F4 D ≤ 2 * ((k : ℝ) * F4 (D * d) + (12 : ℝ) / k +
         ((4 ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * Multiscale.logFactor 1 d +
         ((4 ⌈/⌉ D : ℕ) : ℝ) * d / k)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hA⟩ := Multiscale.exists_linear_constant_of_grid_step 1 1 1
    refine ⟨A, fun m N F _ hN hterm hstep => ?_⟩
    exact hA m N ((m : ℝ) + F 1) F (by simpa only [Nat.cast_one, one_mul] using hN)
      le_rfl hterm fun D d k hD hd hband hk => by
        simpa only [pow_one] using hstep D d k hD hd hband hk
  · let F4 : ℕ → ℝ := fun D => if D < 4 then ((4 / D : ℕ) : ℝ) else 0
    refine ⟨by dsimp only [F4]; norm_num, by decide, fun D d k _ hd hband hk => ?_⟩
    have hF_nonneg : ∀ t : ℕ, 0 ≤ F4 t := fun t => by
      dsimp only [F4]
      split_ifs <;> positivity
    by_cases hD4 : D < 4
    · have hF_le : F4 D ≤ 4 := by
        dsimp only [F4]
        rw [ite_eq_left hD4]
        exact_mod_cast Nat.div_le_self 4 D
      have hceil : (1 : ℝ) ≤ ((4 ⌈/⌉ D : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 ⌈/⌉ D)
      have hlog : (3 : ℝ) ≤ (Multiscale.logFactor 1 d : ℝ) := by
        have h24 : Nat.log 2 4 ≤ Nat.log 2 (2 * d) := Nat.log_mono_right (by omega)
        have h4eq : Nat.log 2 4 = 2 := by decide
        exact_mod_cast show 3 ≤ (1 + Nat.log 2 (2 * d)) ^ 1 by simp only [pow_one]; omega
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hterm1 : 0 ≤ (k : ℝ) * F4 (D * d) := mul_nonneg (Nat.cast_nonneg k) (hF_nonneg _)
      have hterm2 : 0 ≤ (12 : ℝ) / (k : ℝ) := by positivity
      have hterm4 : 0 ≤ ((4 ⌈/⌉ D : ℕ) : ℝ) * (d : ℝ) / (k : ℝ) := by positivity
      have hk2log : (12 : ℝ) ≤ (k : ℝ) ^ 2 * (Multiscale.logFactor 1 d : ℝ) := by nlinarith
      have hterm3 : (12 : ℝ) ≤
          ((4 ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * (Multiscale.logFactor 1 d : ℝ) := by
        rw [mul_assoc]
        nlinarith
      nlinarith
    · change (if D < 4 then ((4 / D : ℕ) : ℝ) else 0) ≤ _
      rw [ite_eq_right hD4]
      have hterm1 : 0 ≤ (k : ℝ) * F4 (D * d) := mul_nonneg (Nat.cast_nonneg k) (hF_nonneg _)
      positivity

/-- Concrete reflection witness: `(0, 2)` strictly visible in `[0, 2]` reflects to `(2, 2)`. -/
example :
    (2, 2) ∈ strictlyVisible (([0, 2] : List (Fin 3)).map Fin.rev)
      (reflectHistory ({(0, 1), (0, 2), (2, 2)} : History 3)) := by
  have h02 : IsStrictlyVisible ([0, 2] : List (Fin 3))
      ({(0, 1), (0, 2), (2, 2)} : History 3) (0, 2) := ⟨1, by decide, rfl, by decide⟩
  rw [strictlyVisible_reflectHistory]
  exact (mem_reflectHistory (p := (0, 2))).mpr (mem_strictlyVisible.mpr ⟨by decide, h02⟩)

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
