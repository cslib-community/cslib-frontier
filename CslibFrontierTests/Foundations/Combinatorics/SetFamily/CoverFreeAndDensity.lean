/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SetFamily.CoverFree
import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaDensity
import Mathlib.Tactic.NormNum

/-!
Ordinary-import `module` usability and boundary tests for `CoverFree` and `KruskalKatonaDensity`.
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

-- Nonvacuity witness for `coverFree_groundSet_lower`.
example :
    (1 / 64 : ℝ) * (2 : ℝ) ^ 2 * Real.logb 2 (singletons4.card : ℝ) / Real.logb 2 (2 : ℝ) ≤
      (Fintype.card (Fin 4) : ℝ) :=
  coverFree_groundSet_lower (by decide) (by decide) singletons4_coverFree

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

-- Model boundary: elements outside `BitString.weightLayer n k` (and layers `k > n`) yield `∅`.
example : upperShadow 3 1 {fun _ ↦ false} = ∅ := by decide
example : lowerShadow 3 1 {bit111} = ∅ := by decide
example : iterLowerShadow 3 4 1 {bit111} = ∅ := by decide

-- Concrete `sliceMeasure` evaluation via ordinary-import equation `sliceMeasure_eq`.
private def pairInSlice2 : Finset (BitString 4) :=
  {![true, true, false, false], ![true, false, true, false]}

example : sliceMeasure 4 2 pairInSlice2 = 1 / 3 := by
  rw [sliceMeasure_eq]
  have hcard : (pairInSlice2 ∩ BitString.weightLayer 4 2).card = 2 := by decide
  have hch : Nat.choose 4 2 = 6 := by decide
  rw [hcard, hch]
  norm_num
