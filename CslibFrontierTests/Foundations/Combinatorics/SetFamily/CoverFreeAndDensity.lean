/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SetFamily.CoverFree
import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaDensity
import CslibFrontier.Foundations.Combinatorics.SetFamily.SliceDensity
import Mathlib.Tactic.NormNum

/-!
Ordinary-import `module` usability and boundary tests for `CoverFree`, `KruskalKatonaDensity`,
and `SliceDensity`.
-/

set_option linter.privateModule false

open Finset Cslib Cslib.Combinatorics.SetFamily

/-! ### `CoverFree` witnesses -/

private def singletons4 : Finset (Finset (Fin 4)) :=
  {{(0 : Fin 4)}, {1}, {2}, {3}}

private theorem singletons4_coverFree : IsRCoverFree 2 singletons4 := by
  refine ⟨by decide, fun A hA G hG _ hsub ↦ ?_⟩
  have hsingle : ∀ B ∈ singletons4, ∃ i : Fin 4, B = {i} := by
    intro B hB
    simp only [singletons4, mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨i, rfl⟩ := hsingle A hA
  obtain ⟨B, hBG, hiB⟩ := mem_biUnion.mp (hsub (mem_singleton_self i))
  obtain ⟨hBne, hBF⟩ := mem_erase.mp (hG hBG)
  obtain ⟨j, rfl⟩ := hsingle B hBF
  exact hBne (by rw [mem_singleton.mp hiB])

-- Positive witness applying `coverFree_groundSet_lower` and `not_subset_biUnion_of_card_le`.
example :
    (1 / 64 : ℝ) * (2 : ℝ) ^ 2 * Real.logb 2 (singletons4.card : ℝ) / Real.logb 2 (2 : ℝ) ≤
      (Fintype.card (Fin 4) : ℝ) :=
  coverFree_groundSet_lower (by decide) (by decide) singletons4_coverFree

example : ¬ ({(0 : Fin 4)} ⊆ ({{(1 : Fin 4)}} : Finset (Finset (Fin 4))).biUnion id) :=
  singletons4_coverFree.not_subset_biUnion_of_card_le (by decide) (by decide) (by decide)

-- Negative witness: `{0, 1}` is covered by the union of `{0}` and `{1}`.
private def coveredFamily : Finset (Finset (Fin 2)) :=
  {{(0 : Fin 2)}, {1}, {0, 1}}

example : ¬ IsRCoverFree 2 coveredFamily := by
  intro hcf
  exact hcf.2 {0, 1} (by decide) {{0}, {1}} (by decide) (by decide) (by decide)

-- Size-boundary negative witness: two singletons fail `2 + 1 ≤ F.card`.
example : ¬ IsRCoverFree 2 ({{(0 : Fin 2)}, {1}} : Finset (Finset (Fin 2))) := by
  intro hcf
  have hcard : ({{(0 : Fin 2)}, {1}} : Finset (Finset (Fin 2))).card = 2 := by decide
  have := hcf.1
  omega

/-! ### `KruskalKatonaDensity` computable shadows and density witnesses -/

private def bit110 : BitString 3 := ![true, true, false]
private def bit100 : BitString 3 := ![true, false, false]
private def bit010 : BitString 3 := ![false, true, false]
private def bit111 : BitString 3 := ![true, true, true]

-- Computable one-step and iterated shadow checks on `BitString 3`.
example : lowerShadow 3 2 {bit110} = {bit100, bit010} := by decide
example : upperShadow 3 2 {bit110} = {bit111} := by decide
example : iterUpperShadow 3 0 2 {fun _ ↦ false} = BitString.weightLayer 3 2 := by decide
example : iterLowerShadow 3 3 2 {bit111} = BitString.weightLayer 3 1 := by decide

-- Model boundary: elements outside `BitString.weightLayer n k` are ignored by shadows.
example : upperShadow 3 1 {fun _ ↦ false} = ∅ := by decide
example : lowerShadow 3 1 {bit111} = ∅ := by decide

-- Concrete `sliceMeasure` evaluation and density bounds via ordinary-import equations.
private def pairInSlice2 : Finset (BitString 4) :=
  {![true, true, false, false], ![true, false, true, false]}

example : sliceMeasure 4 2 pairInSlice2 = 1 / 3 := by
  rw [sliceMeasure_eq]
  have hcard : (pairInSlice2 ∩ BitString.weightLayer 4 2).card = 2 := by decide
  have hch : Nat.choose 4 2 = 6 := by decide
  rw [hcard, hch]
  norm_num

example :
    sliceMeasure 4 2 pairInSlice2 ^ (1 - (2 : ℝ)⁻¹) ≤
      sliceMeasure 4 1 (lowerShadow 4 2 pairInSlice2) :=
  kruskalKatona_lower_sharp (by decide) (by decide) pairInSlice2

example :
    sliceMeasure 4 2 pairInSlice2 ^ (1 - ((4 - 2 : ℕ) : ℝ)⁻¹) ≤
      sliceMeasure 4 3 (upperShadow 4 2 pairInSlice2) :=
  kruskalKatona_upper_sharp (by decide) pairInSlice2

example :
    sliceMeasure 4 2 pairInSlice2 ^ (1 - (4 : ℝ)⁻¹) ≤
      sliceMeasure 4 1 (lowerShadow 4 2 pairInSlice2) :=
  kruskalKatona_lower (by decide) (by decide) (by decide) pairInSlice2

example :
    sliceMeasure 4 2 pairInSlice2 ^ (1 - (4 : ℝ)⁻¹) ≤
      sliceMeasure 4 3 (upperShadow 4 2 pairInSlice2) :=
  kruskalKatona_upper (by decide) (by decide) pairInSlice2

example :
    sliceMeasure 4 1 (lowerShadow 4 2 pairInSlice2) ^ ((1 - (4 : ℝ)⁻¹) ^ 2) ≤
      sliceMeasure 4 3 (iterUpperShadow 4 1 2 (lowerShadow 4 2 pairInSlice2)) :=
  kruskalKatona_iterUpper (by decide) (by decide) (lowerShadow 4 2 pairInSlice2)

example :
    sliceMeasure 4 3 (upperShadow 4 2 pairInSlice2) ^ ((1 - (4 : ℝ)⁻¹) ^ 2) ≤
      sliceMeasure 4 1 (iterLowerShadow 4 3 2 (upperShadow 4 2 pairInSlice2)) :=
  kruskalKatona_iterLower (by decide) (by decide) (by decide) (upperShadow 4 2 pairInSlice2)

/-! ### `SliceDensity` witnesses -/

private def lowerFamily3 : Finset (Finset (Fin 3)) :=
  ({(0 : Fin 3), 1} : Finset (Fin 3)).powerset

private theorem lowerFamily3_isLowerSet : IsLowerSet (lowerFamily3 : Set (Finset (Fin 3))) := by
  intro A B hBA hA
  exact mem_coe.mpr (mem_powerset.mpr (hBA.trans (mem_powerset.mp (mem_coe.mp hA))))

-- Boundary cases `k = 0` and `k = 4 > #univ` work without extra hypotheses.
example :
    #((Finset.univ : Finset (Fin 3)).powersetCard 0 |>.filter (· ∈ lowerFamily3)) * 0 ≤
      (#(Finset.univ : Finset (Fin 3)) - 0 + 1) *
        #((Finset.univ : Finset (Fin 3)).powersetCard (0 - 1) |>.filter (· ∈ lowerFamily3)) :=
  downward_closed_slice_step lowerFamily3_isLowerSet 0

example :
    #((Finset.univ : Finset (Fin 3)).powersetCard 4 |>.filter (· ∈ lowerFamily3)) * 4 ≤
      (#(Finset.univ : Finset (Fin 3)) - 4 + 1) *
        #((Finset.univ : Finset (Fin 3)).powersetCard (4 - 1) |>.filter (· ∈ lowerFamily3)) :=
  downward_closed_slice_step lowerFamily3_isLowerSet 4

-- Antitone slice densities and general tail-plus-density bound on `Fin 3`.
example :
    (#(((Finset.univ : Finset (Fin 3)).powersetCard 2).filter (· ∈ lowerFamily3)) : ℝ) /
        ((#(Finset.univ : Finset (Fin 3))).choose 2 : ℝ) ≤
      (#(((Finset.univ : Finset (Fin 3)).powersetCard 1).filter (· ∈ lowerFamily3)) : ℝ) /
        ((#(Finset.univ : Finset (Fin 3))).choose 1 : ℝ) :=
  downward_closed_slice_density_anti lowerFamily3_isLowerSet (by decide) (by decide)

example :
    (#((Finset.univ : Finset (Fin 3)).powerset.filter (· ∈ lowerFamily3)) : ℝ) ≤
      (∑ i ∈ range 2, ((#(Finset.univ : Finset (Fin 3))).choose i : ℝ)) +
        ((#(((Finset.univ : Finset (Fin 3)).powersetCard 2).filter (· ∈ lowerFamily3)) : ℝ) /
          ((#(Finset.univ : Finset (Fin 3))).choose 2 : ℝ)) *
          (2 : ℝ) ^ #(Finset.univ : Finset (Fin 3)) :=
  downward_closed_card_le_sum_choose_add_slice_density lowerFamily3_isLowerSet (by decide)
