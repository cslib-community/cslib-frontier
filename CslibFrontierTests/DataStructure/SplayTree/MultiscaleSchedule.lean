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
# Tests for `OrderedChunks`, `MultiscaleSchedule`, `UniformGrid`, `RepresentativeSnapshot`,
and `CoarseProfile`

Checked concrete witnesses for `orderedRank`, `orderedChunk`, `gapIndex`, `SameEmptyGap`,
`Multiscale.width`, `Multiscale.activeBands`, `uniformKeyBand`, `uniformOccupied`, a non-vacuous
instance of `Multiscale.exists_linear_constant_of_grid_step`, `RepresentativeSnapshot` reflection,
and `rightwardProfile` / `twoDirectionProfile` vanishing on `initialGrid`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry.Tests

open Cslib.PermutationPattern
open Cslib.DataStructure.SplayTree.Geometry

/-- Sample 3-key access sequence `[0, 2, 1]` used in concrete grid and snapshot checks. -/
@[expose] def sampleAccesses : List (Fin 3) := [0, 2, 1]

/-- Concrete rank and chunk witnesses on `{1, 3, 5, 7, 9}`. -/
example : orderedRank ({1, 3, 5, 7, 9} : Finset ℕ) 5 = 2 := by decide

example : orderedChunk ({1, 3, 5, 7, 9} : Finset ℕ) 2 1 = {5, 7} := by decide

/-- Concrete gap-index and empty-gap witnesses on row `0`. -/
example : gapIndex ({(0, 0), (3, 0)} : Finset (ℕ × ℕ)) 0 2 = 1 := by decide

example : SameEmptyGap ({(0, 0), (3, 0)} : Finset (ℕ × ℕ)) 0 1 2 := by
  rw [sameEmptyGap_iff_no_occupied_between]
  intro z _ hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  omega

example : ¬ SameEmptyGap ({(0, 0), (2, 0)} : Finset (ℕ × ℕ)) 0 1 3 := by
  intro h
  have hno := (sameEmptyGap_iff_no_occupied_between ({(0, 0), (2, 0)} : Finset (ℕ × ℕ)) 0 1 3).mp h
  exact hno 2 (by decide) (by decide)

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
      have hbc : Multiscale.bandCount 2 1 = 2 := by decide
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
    · have hnot : ¬ (2 ≤ Multiscale.bandCount 2 D) := by
        unfold Multiscale.bandCount
        have hlt : 2 + D - 1 < 2 * D := by omega
        exact not_le_of_gt
          ((Nat.div_lt_iff_lt_mul hD).mpr (by simpa only [Nat.mul_comm] using hlt))
      exact (hnot (hd.trans hband)).elim

/-- Raw `initialGrid` as a `RepresentativeSnapshot` has no strict representatives, reflects
cleanly, and has zero `rightwardProfile` and `twoDirectionProfile`. -/
example :
    let S : RepresentativeSnapshot sampleAccesses :=
      { grid := initialGrid sampleAccesses
        row_bounds := fun _ hp => row_bounds_of_mem_initialGrid hp
        weak_visibility := fun _ hp hne =>
          (hne (accessColAt_eq_fst_of_mem_initialGrid hp).symm).elim }
    S.representatives = ∅ ∧ S.reflect.grid = initialGrid (sampleAccesses.map Fin.rev) ∧
      S.rightwardProfile 1 = 0 ∧ S.twoDirectionProfile 1 = 0 := by
  intro S
  have hrep : S.representatives = ∅ := by
    ext p
    simp only [RepresentativeSnapshot.mem_representatives, RepresentativeSnapshot.IsRepresentative,
      Finset.notMem_empty, iff_false]
    rintro ⟨hp, hnot, _⟩
    exact hnot hp
  have hreflect : S.reflect.grid = initialGrid (sampleAccesses.map Fin.rev) := by
    simpa only [RepresentativeSnapshot.reflect] using (initialGrid_reflect sampleAccesses).symm
  have hzero : ∀ {Y : List (Fin 3)} (T : RepresentativeSnapshot Y),
      T.representatives = ∅ → T.rightwardProfile 1 = 0 := by
    intro Y T hT
    apply le_antisymm _ (T.rightwardProfile_nonneg 1)
    apply RepresentativeSnapshot.rightwardProfile_le_of_bound le_rfl
    intro E hE
    have hE0 : E = ∅ := Finset.subset_empty.mp (hE.subset_representatives.trans hT.le)
    simp [hE0]
  have hr : S.rightwardProfile 1 = 0 := hzero S hrep
  have htwo : S.twoDirectionProfile 1 = 0 := by
    unfold RepresentativeSnapshot.twoDirectionProfile
    rw [hr, hzero S.reflect (by simp [hrep, reflectHistory]), add_zero]
  exact ⟨hrep, hreflect, hr, htwo⟩

end Cslib.DataStructure.SplayTree.Geometry.Tests
