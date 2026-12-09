/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.BranchingProgram.FourierGrowth
public import CslibFrontier.Probability.PRG.PolarizingWalk
import Mathlib.Tactic.NormNum

/-!
# Tests for unknown-order regular and permutation ROBP Fourier growth

Strict-`module` client checks covering `ReadOnceProgram.takePrefix`,
`ReadOnceProgram.IsRegular.takePrefix`, `detRun_eq_takePrefix_finalState`,
`fourierLevelL1_regular_payoff_le`, `fourierL1_regularROBP_bitVal_le_quarter`,
`fourierL1_regularROBP_signVal_le`, `ReadOnceProgram.mask`,
`ReadOnceProgram.IsPermutation.mask_restrict`, `fourierL1_restrict_permROBP_le_quarter`,
`fourierL1_restrict_widthTwoROBP_le`, `exists_regular_not_isRegular_mask`, and direct
compatibility with `Cslib.Probability.PolarizingWalk`.
-/

public section

namespace CslibFrontierTests.Computability.BranchingProgram.FourierGrowth

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Probability
open scoped BigOperators

/-- A width-3, length-3 permutation ROBP alternating transpositions `(0 1)` and `(1 2)`. -/
def cyclePerm : ReadOnceProgram 3 (Fin 3) Bool :=
  ReadOnceProgram.ofPerm 0
    (fun _ b => if b then Equiv.swap 0 1 else Equiv.swap 1 2) (· == 0)

/-- Concrete prefix run check and regularity preservation for `cyclePerm.takePrefix`. -/
theorem cyclePerm_prefix_check :
    (cyclePerm.takePrefix 2 (by decide)).IsRegular ∧
      Regular.detRun cyclePerm.stepAt 0 (fun _ : Fin 2 => true) cyclePerm.start =
        (cyclePerm.takePrefix 2 (by decide)).finalState (fun _ => true) ∧
      (cyclePerm.takePrefix 2 (by decide)).finalState (fun _ => true) = 0 :=
  ⟨(ReadOnceProgram.isPermutation_ofPerm _ _ _).isRegular.takePrefix 2 (by decide),
    detRun_eq_takePrefix_finalState cyclePerm 2 (by decide) cyclePerm.accept (fun _ => true),
    by decide⟩

/-- Level-2 Fourier `ℓ₁` bounds (`0/1`, `±1`, and `[0, 1]`-payoff) and restriction closure for
`cyclePerm`. -/
theorem cyclePerm_fourier_and_restrict_check :
    let π := Equiv.swap (0 : Fin 3) 2
    let ρ : PartialAssignment (Fin 3) := fun i => if i = 1 then some true else none
    (cyclePerm.mask (fun i b => (ρ (π i)).getD b)).IsPermutation ∧
      fourierLevelL1 (fun x => if cyclePerm.finalState x = 0 then (1 / 2 : ℝ) else 0) 2 ≤
        ((3 : ℝ) ^ 2 / 4) ^ 2 ∧
      fourierLevelL1 (fun x => bitVal ℝ (cyclePerm.evalPerm π x)) 2 ≤ ((3 : ℝ) ^ 2 / 4) ^ 2 ∧
      fourierLevelL1 (fun x => signVal (cyclePerm.evalPerm π x)) 2 ≤
        2 * ((3 : ℝ) ^ 2 / 4) ^ 2 ∧
      fourierLevelL1 ((fun x => bitVal ℝ (cyclePerm.evalPerm π x)) ∘ ρ.fill) 2 ≤
        ((3 : ℝ) ^ 2 / 4) ^ 2 := by
  intro π ρ
  have hperm : cyclePerm.IsPermutation := ReadOnceProgram.isPermutation_ofPerm _ _ _
  refine ⟨hperm.mask_restrict π ρ,
    fourierLevelL1_regular_payoff_le 2 hperm.isRegular
      (q := fun s => if s = 0 then (1 / 2 : ℝ) else 0)
      (fun s => by split_ifs <;> norm_num) (fun s => by split_ifs <;> norm_num),
    fourierL1_regularROBP_bitVal_le_quarter hperm.isRegular π 2,
    fourierL1_regularROBP_signVal_le hperm.isRegular π (by decide),
    fourierL1_restrict_permROBP_le_quarter hperm π ρ 2⟩

/-- Direct compatibility of `fourierL1_restrict_permROBP_le_quarter` with
`Cslib.Probability.PolarizingWalk.polarizingWalk_abs_expect_sub_le_add_pow`. -/
theorem cyclePerm_polarizingWalk_compat :
    let π := Equiv.swap (0 : Fin 3) 2
    let f : BitString 3 → ℝ := fun x => bitVal ℝ (cyclePerm.evalPerm π x)
    let U := PMF.uniformOfFintype (BitString 3)
    |∑ steps : Fin 1 → BitString 3,
        ((PMF.pi (fun _ : Fin 1 => U)) steps).toReal *
          f (PolarizingWalk.polarizingWalkOfSteps (2 / 9) steps) - 𝔼 x, f x| ≤
      ((1 : ℕ) : ℝ) * (0 * 1) + ((3 : ℕ) : ℝ) * (1 - (2 / 9 : ℝ) ^ 2 / 16) ^ 1 := by
  intro π f U
  have hperm : cyclePerm.IsPermutation := ReadOnceProgram.isPermutation_ofPerm _ _ _
  have hf : ∀ x, |f x| ≤ 1 := fun x => by
    dsimp only [f]
    cases cyclePerm.evalPerm π x <;> norm_num
  have hL1 : ∀ (ρ : PartialAssignment (Fin 3)) (k : ℕ), 1 ≤ k →
      fourierLevelL1 (f ∘ ρ.fill) k ≤ 1 * ((3 : ℝ) ^ 2 / 4) ^ k := by
    intro ρ k _
    rw [one_mul]
    exact fourierL1_restrict_permROBP_le_quarter hperm π ρ k
  exact PolarizingWalk.polarizingWalk_abs_expect_sub_le_add_pow (m := 1)
    (B := 1) (t := (3 : ℝ) ^ 2 / 4) (α := 2 / 9) (γ := 0) hf zero_le_one
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (fun _ => U) (fun _ => isSmallBias_uniformOfFintype) hL1

/-- A width-2, length-2 non-regular ROBP computing the AND of both bits, used to check
`fourierL1_restrict_widthTwoROBP_le` and `exists_regular_not_isRegular_mask`. -/
def andWidthTwo : ReadOnceProgram 2 (Fin 2) Bool where
  start := 1
  step _ s b := if s = 1 && b then 1 else 0
  accept s := s == 1

/-- Restriction-closed Fourier `ℓ₁` bound for `andWidthTwo` and regular non-closure boundary. -/
theorem widthTwo_and_boundary_check :
    let π := Equiv.swap (0 : Fin 2) 1
    let ρ : PartialAssignment (Fin 2) := fun i => if i = 0 then some true else none
    fourierLevelL1 ((fun x => bitVal ℝ (andWidthTwo.evalPerm π x)) ∘ ρ.fill) 1 ≤ 1 ∧
      ∃ (P : ReadOnceProgram 1 (Fin 2) Bool) (σ : PartialAssignment (Fin 1)),
        P.IsRegular ∧ ¬(P.mask (fun i b => (σ i).getD b)).IsRegular :=
  ⟨fourierL1_restrict_widthTwoROBP_le (by simp) andWidthTwo _ _ le_rfl,
    exists_regular_not_isRegular_mask⟩

end CslibFrontierTests.Computability.BranchingProgram.FourierGrowth
