/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.BranchingProgram.Regular

/-!
# Tests for regular and permutation read-once branching programs

Strict-`module` client checks covering `ReadOnceProgram.ofPerm`, `ReadOnceProgram.IsPermutation`,
`ReadOnceProgram.IsRegular`, `ReadOnceProgram.exists_isPermutation_of_readOnceMonoidProgram`,
`Regular.abs_detRun_sub_avgRun_le`, `Regular.totalWeight_le_two_mul_card`, and
`Regular.totalWeight_le_half_sq`.
-/

public section

namespace CslibFrontierTests.Computability.BranchingProgram.Regular

open Cslib Cslib.BranchingPrograms Finset

/-- A width-2, length-2 parity permutation ROBP built with `ReadOnceProgram.ofPerm`. -/
def parityPerm : ReadOnceProgram 2 (Fin 2) Bool :=
  ReadOnceProgram.ofPerm 0 (fun _ b => if b then Equiv.swap 0 1 else Equiv.refl _) (· == 1)

theorem parityPerm_isPermutation_and_isRegular :
    parityPerm.IsPermutation ∧ parityPerm.IsRegular := by
  have hperm : parityPerm.IsPermutation := ReadOnceProgram.isPermutation_ofPerm _ _ _
  exact ⟨hperm, hperm.isRegular⟩

theorem parityPerm_weight_bounds :
    let A := univ.filter fun v : Fin 2 => parityPerm.accept v = true
    Regular.totalWeight parityPerm ≤ 2 * (#A : ℝ) * ((2 : ℝ) - #A) ∧
      Regular.totalWeight parityPerm ≤ (2 : ℝ) ^ 2 / 2 :=
  ⟨Regular.totalWeight_le_two_mul_card parityPerm_isPermutation_and_isRegular.2,
    Regular.totalWeight_le_half_sq parityPerm_isPermutation_and_isRegular.2⟩

/-- A width-2, length-1 regular ROBP that is not a permutation ROBP. -/
def constBitReg : ReadOnceProgram 1 (Fin 2) Bool where
  start := 0
  step _ _ b := if b then 1 else 0
  accept v := v == 1

theorem constBitReg_regular_not_perm :
    constBitReg.IsRegular ∧ ¬ constBitReg.IsPermutation := by
  refine ⟨fun t v => ?_, fun hperm => ?_⟩
  · fin_cases t; fin_cases v <;> decide
  · have h := (hperm 0 false).1 (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2)) rfl
    cases h

theorem constBitReg_totalWeight_bounds (y : BitString 1) :
    Regular.totalWeight constBitReg ≤ (2 : ℝ) ^ 2 / 2 ∧
      |(if constBitReg.accept (Regular.detRun constBitReg.stepAt 0 y 0) then (1 : ℝ) else 0) -
        Regular.valAt constBitReg 0 0| ≤ Regular.totalWeight constBitReg / 2 := by
  refine ⟨Regular.totalWeight_le_half_sq constBitReg_regular_not_perm.1, ?_⟩
  exact Regular.abs_detRun_sub_avgRun_le constBitReg.stepAt 1 0 y
    (fun s => if constBitReg.accept s then 1 else 0) 0

/-- Witnessing `ReadOnceProgram.exists_isPermutation_of_readOnceMonoidProgram` on a 1-step
permutation monoid program. -/
theorem monoidProgram_perm_bridge :
    let M : MonoidProgram (Fin 1) Bool (Equiv.Perm (Fin 2)) :=
      FreeMonoid.of (Instruction.cond 0 (Equiv.swap 0 1) (Equiv.refl _))
    ∃ P : ReadOnceProgram 1 (Fin 2) Bool,
      P.IsPermutation ∧ P.accept = (· == 1) ∧
        ∀ x : BitString 1, P.finalState x = M.eval x 0 :=
  ReadOnceProgram.exists_isPermutation_of_readOnceMonoidProgram _ rfl (fun i => by
    fin_cases i; rfl) 0 (· == 1)

end CslibFrontierTests.Computability.BranchingProgram.Regular
