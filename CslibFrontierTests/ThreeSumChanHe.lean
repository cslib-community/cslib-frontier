/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.ThreeSum.ArrayPacking
import CslibFrontier.Algorithms.ThreeSum.ChanHe.FromNumbers
import CslibFrontier.Algorithms.ThreeSum.ThreeSets

/-!
# Chan–He 3SUM reduction, distinct-position frontend, and array-packing tests

Concrete witnesses for distinct-position multiplicities, frontend instance enumeration, three-array
packing tags, simultaneous-prime collision bounds, light-element arrays, and signed padding.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ThreeSumChanHe

open Cslib.Algorithms.ThreeSum Cslib.Algorithms.ThreeSum.ChanHe Finset

/-! ### Distinct-position preprocessing and three-array packing -/

private def repeated (i : Fin 3) : ℤ := if i = 0 then -2 else 1

example :
    HasSolution repeated ∧
    ¬HasSolution (fun _ : Fin 2 => (0 : ℤ)) ∧
    HasSolution (fun _ : Fin 3 => (0 : ℤ)) ∧
    ¬HasSolution (fun i : Fin 2 => if i = 0 then (-2 : ℤ) else 1) ∧
    twiceSet repeated = {2} ∧ zeroSet repeated = ∅ ∧
    zeroSet (fun _ : Fin 2 => (0 : ℤ)) = ∅ ∧
    zeroSet (fun _ : Fin 3 => (0 : ℤ)) = {0} ∧
    (inputs 2 repeated).length = 34 ∧
    ⟨{2}, {0}, {-2, 1}⟩ ∈ inputs 2 repeated ∧
    oneArray 3 (fun _ => -2) (fun _ => 3) (fun _ => 1) 1 = 8 ∧
    oneArray 3 (fun _ => -2) (fun _ => 3) (fun _ => 1) 2 = 33 ∧
    oneArray 3 (fun _ => -2) (fun _ => 3) (fun _ => 1) 3 = 41 := by
  simp only [HasSolution]
  decide

example :
    (∃ T ∈ inputs 2 repeated, HasThreeSetSolution T.first T.second T.third ∧
      #T.first ≤ 3 ∧ #T.second ≤ 3 ∧ #T.third ≤ 3 ∧
      Bdd 4 T.first ∧ Bdd 4 T.second ∧ Bdd 4 T.third) ∧
    (∃ T₁ T₂ T₃, IsInput 1 (fun i : Fin 3 => (i.val : ℤ) - 1) T₁ T₂ T₃ ∧
      HasThreeSetSolution T₁ T₂ T₃) ∧
    Convolution 4 (oneArray 3 (fun _ => -2) (fun _ => 3) (fun _ => 1)) ∧
    ¬Convolution 4 (oneArray 1 (fun _ => 1) (fun _ => 1) (fun _ => 1)) ∧
    ¬Convolution 0 (oneArray 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)) := by
  refine ⟨?_, ?_,
    oneArray_correct (N := 1) (by intros; decide) (by intros; decide) (by intros; decide)
      |>.mp ⟨0, 0, by decide, by decide⟩,
    fun h => by
      obtain ⟨_, _, _, he⟩ := (oneArray_correct (N := 1) (by intros; decide) (by intros; decide)
        (by intros; decide)).mpr h
      exact (by decide : (1 : ℤ) + 1 ≠ 1) he,
    fun ⟨_, _, h, _⟩ => by omega⟩
  · have hx : ∀ i, |repeated i| ≤ (2 : ℤ) := fun i => by unfold repeated; split_ifs <;> decide
    obtain ⟨T, hT, hs⟩ := (threeSum_iff_exists_mem_inputs hx).mp (by unfold HasSolution; decide)
    exact ⟨T, hT, hs, (mem_inputs_iff.mp hT).bounds (by decide) hx⟩
  · apply (threeSum_iff_exists_input (U := 1) ?_).mp (by unfold HasSolution; decide)
    intro i; have hi := i.isLt; rw [abs_le]; constructor <;> omega

/-! ### Core Chan–He collisions, candidate primes, light arrays, and instances -/

private def candidates : Finset ℕ := {2, 3, 5, 7, 11, 13, 17}
private def yes : Fin 3 → ℤ := ![-2, 1, 1]
private def no : Fin 3 → ℤ := ![1, 1, 1]

example :
    coll {-3, 1, 2} 4 = 2 ∧ heavy {-3, 1, 2} 4 = {-3, 1} ∧ light {-3, 1, 2} 4 = {2} ∧
    coll {-3, 1, 2} 0 = 0 ∧ heavy {-3, 1, 2} 0 = ∅ ∧
    firstP candidates 1 {0, 2} {0, 2} {0, 2} = 3 ∧
    secondP candidates 1 {0, 2} {0, 2} {0, 2} 3 = 2 ∧
    modulus candidates 1 {0, 2} {0, 2} {0, 2} = 6 ∧
    firstP ∅ 1 {0} {0} {0} = 1 ∧
    arrXY {-1} 5 2 4 = -1 ∧ arrXY {2} 5 2 2 = 2 ∧
    arrZ {-1} 5 2 1 = 1 ∧ arrZ {-1} 5 2 6 = 1 ∧ arrZ {-1} 5 2 10 = -5 ∧
    arrXY {-3, 1} 4 3 1 = 7 ∧ arrZ {-3, 1} 4 3 3 = -7 ∧
    (nodes candidates 1 0 {0} {0} {0}).length = 0 ∧
    nodes candidates 1 2 ∅ {0} {0} = [] ∧
    allNodes 0 0 (Fin.elim0 : Fin 0 → ℤ) = [] := by decide

example : 1 ≤ modulus ∅ 0 {0, 2} {0, 2} {0, 2} ∧ modulus ∅ 0 {0, 2} {0, 2} {0, 2} ≤ 1 ^ 2 :=
  modulus_bounds_of_candidates le_rfl (by simp) (by simp) 0 {0, 2} {0, 2} {0, 2}

example : 1 ≤ modulus candidates 1 {0, 2} {0, 2} {0, 2} ∧
    modulus candidates 1 {0, 2} {0, 2} {0, 2} ≤ 17 ^ 2 :=
  modulus_bounds (by decide : candidates.Nonempty) (by decide) (by decide) 1 {0, 2} {0, 2} {0, 2}

example :
    (∀ S ∈ ([{-3, 1, 2}, {0}, {-2}] : List (Finset ℤ)),
      coll S (modulus candidates (labelBits 3) {-3, 1, 2} {0} {-2}) * candidates.card ^ 2 ≤
        9 * labelBits 3 ^ 2 * S.card ^ 2) ∧
    HasConvolutionSolution 10 (arrXY {-1} 5 2) (arrXY {2} 5 2) (arrZ {-1} 5 2) ∧
    ¬HasConvolutionSolution 8 (arrXY {-3, 1} 4 3) (arrXY {0} 4 3) (arrZ {-1} 4 3) ∧
    (∃ y ∈ instances 3 2 yes, Convolution (8 * mPar 3 4 ^ 2) y) ∧
    (¬∃ y ∈ instances 3 1 no, Convolution (8 * mPar 3 2 ^ 2) y) ∧
    (∃ y ∈ instances 3 0 (fun _ => 0), Convolution (8 * mPar 3 0 ^ 2) y) ∧
    (¬∃ y ∈ instances 2 0 (fun _ => 0), Convolution (8 * mPar 2 0 ^ 2) y) := by
  refine ⟨(modulus_spec (by decide : candidates.Nonempty) (by decide)
      (by unfold Bdd; decide : Bdd 3 {-3, 1, 2}) (by unfold Bdd; decide : Bdd 3 {0})
      (by unfold Bdd; decide : Bdd 3 {-2})).2.2,
    ⟨4, 2, by decide, by decide⟩, ?_,
    (instances_correct 3 2 (by decide) yes (by decide)).mp (by unfold HasSolution yes; decide), ?_,
    (instances_correct 3 0 (by decide) (fun _ => 0) (by decide)).mp (by unfold HasSolution; decide),
    ?_⟩
  · rw [node_correct (by decide : 1 ≤ 4) (by decide : 2 * 4 ≤ 8)
      (by unfold Bdd; decide : Bdd 3 {-3, 1}) (by unfold Bdd; decide : Bdd 3 {0})
      (by unfold Bdd; decide : Bdd 3 {-1})]
    unfold HasThreeSetSolution; decide
  · rw [← instances_correct 3 1 (by decide) no (by decide)]
    unfold HasSolution no; decide
  · rw [← instances_correct 2 0 (by decide) (fun _ => 0) (by decide)]
    unfold HasSolution; decide

end CslibFrontierTests.ThreeSumChanHe
