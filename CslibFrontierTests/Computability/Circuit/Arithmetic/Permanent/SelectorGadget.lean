/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.SelectorGadget
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Tests for the Permanent Selector-Merging Gadget and Repeated-Selector Elimination

Concrete witnesses for `permanent_mergeMatrix` over `ℚ` and `ZMod 3` (covering disjoint positions,
shared row `i₁ = i₂`, and shared column `j₁ = j₂`), a counterexample showing idempotence
`y * y = y` is necessary, and concrete instantiations of `booleanSum_succ` and
`isProjection_booleanSum_permanent` with repeated selectors.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Permanent.SelectorGadget

open Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Concrete `permanent_mergeMatrix` checks (disjoint, shared-row, shared-col) -/

/-- Disjoint positions `(0, 0)` and `(1, 1)` over `ℚ` (`y = 1` and `y = 0`). -/
example :
    (mergeMatrix !![(1 : ℚ), 3; 5, 1] 0 0 1 1 (1 / 2) 1).permanent =
      (!![(1 : ℚ), 3; 5, 1]).permanent ∧
    (mergeMatrix !![(0 : ℚ), 3; 5, 0] 0 0 1 1 (1 / 2) 0).permanent =
      (!![(0 : ℚ), 3; 5, 0]).permanent :=
  ⟨permanent_mergeMatrix _ 0 0 1 1 (by decide) (by norm_num) (by norm_num) rfl rfl,
   permanent_mergeMatrix _ 0 0 1 1 (by decide) (by norm_num) (by norm_num) rfl rfl⟩

/-- Shared-row boundary case (`i₁ = i₂ = 0`) over `ZMod 3` (`half = 2`, `2 * 2 = 1`). -/
example :
    (mergeMatrix !![(1 : ZMod 3), 1; 2, 1] 0 0 0 1 2 1).permanent =
      (!![(1 : ZMod 3), 1; 2, 1]).permanent :=
  permanent_mergeMatrix _ 0 0 0 1 (by decide) (by decide) (by decide) rfl rfl

/-- Shared-column boundary case (`j₁ = j₂ = 0`) over `ZMod 3`. -/
example :
    (mergeMatrix !![(1 : ZMod 3), 2; 1, 2] 0 0 1 0 2 1).permanent =
      (!![(1 : ZMod 3), 2; 1, 2]).permanent :=
  permanent_mergeMatrix _ 0 0 1 0 (by decide) (by decide) (by decide) rfl rfl

/-- Boundary witness: `permanent_mergeMatrix` fails without idempotence (`y = 2` gives `2 ≠ 4`). -/
example :
    (mergeMatrix !![(2 : ℚ), 0; 0, 2] 0 0 1 1 (1 / 2) 2).permanent ≠
      (!![(2 : ℚ), 0; 0, 2]).permanent := by
  have hA : (!![(2 : ℚ), 0; 0, 2]).permanent = 4 := by
    rw [Matrix.permanent_succ_row_zero, Fin.sum_univ_two]
    simp
    norm_num
  have hM : (mergeMatrix !![(2 : ℚ), 0; 0, 2] 0 0 1 1 (1 / 2) 2).permanent = 2 := by
    let e4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
      { toFun := Sum.elim ![0, 1] ![2, 3]
        invFun := ![.inl 0, .inl 1, .inr 0, .inr 1]
        left_inv := by decide
        right_inv := by decide }
    let eRow : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 2 ⊕ Fin 4 := Equiv.sumCongr (.refl _) e4
    let eCol : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 2 ⊕ Fin 4 :=
      (Equiv.sumAssoc _ _ _).symm.trans
        ((Equiv.sumCongr (Equiv.sumComm _ _) (.refl _)).trans
          ((Equiv.sumAssoc _ _ _).trans eRow))
    let M := mergeMatrix !![(2 : ℚ), 0; 0, 2] 0 0 1 1 (1 / 2) 2
    change M.permanent = 2
    rw [← Matrix.permanent_submatrix_equiv_equiv eRow eCol M]
    have hmat : M.submatrix eRow eCol =
        Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ) 0
          (Matrix.of fun r c => M (eRow (.inr r)) (eCol (.inl c)))
          (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℚ)
            !![1, -1; 1, -1] 0 !![1, 1; 0, 2]) := by
      ext (r | (r | r)) (c | (c | c)) <;> fin_cases r <;> fin_cases c <;>
        simp [M, eRow, eCol, e4, mergeMatrix, eraseTwo, gadgetMatrix]
    rw [hmat, Matrix.permanent_fromBlocks_zero₁₂, Matrix.permanent_fromBlocks_zero₂₁,
      Matrix.permanent_one, one_mul, one_mul, Matrix.permanent_succ_row_zero, Fin.sum_univ_two]
    simp
  rw [hM, hA]
  norm_num

/-! ### Concrete `booleanSum_succ` and `isProjection_booleanSum_permanent` witnesses -/

example :
    booleanSum 2 (X 0 * X 1 * X 2 : MvPolynomial (Fin (1 + 2)) ℚ) =
      booleanSum 1 (booleanSum 1 (X 0 * X 1 * X 2 : MvPolynomial (Fin (1 + 2)) ℚ)) :=
  booleanSum_succ _

/-- Concrete repeated-selector elimination over `ℚ`: a `2 × 2` permanent with selector `y₁`
occurring twice and selector `y₂` occurring once sums out to a projection of the `20 × 20` generic
permanent (`4 * 2 ^ 2 + 2 + 2 = 20`). -/
example :
    let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (1 + 2)) ℚ) :=
      !![X 1, X 0; X 2, X 1]
    IsProjection (booleanSum 2 M.permanent) (genericMatrix ℚ 20).permanent := by
  intro M
  have hM : IsSubstMatrix M := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨.inl 1, rfl⟩
    · exact ⟨.inl 0, rfl⟩
    · exact ⟨.inl 2, rfl⟩
    · exact ⟨.inl 1, rfl⟩
  have hproj : IsProjection M.permanent (genericMatrix ℚ 2).permanent :=
    isProjection_permanent_iff_exists_isSubstMatrix.2 ⟨M, hM, rfl⟩
  exact isProjection_booleanSum_permanent (half := (1 / 2 : ℚ)) (by norm_num) hproj

/-- Concrete repeated-selector elimination over `ZMod 3` (`half = 2`). -/
example :
    let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (1 + 2)) (ZMod 3)) :=
      !![X 1, X 1; X 1, X 2]
    IsProjection (booleanSum 2 M.permanent) (genericMatrix (ZMod 3) 20).permanent := by
  intro M
  have hM : IsSubstMatrix M := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨.inl 1, rfl⟩
    · exact ⟨.inl 1, rfl⟩
    · exact ⟨.inl 1, rfl⟩
    · exact ⟨.inl 2, rfl⟩
  have hproj : IsProjection M.permanent (genericMatrix (ZMod 3) 2).permanent :=
    isProjection_permanent_iff_exists_isSubstMatrix.2 ⟨M, hM, rfl⟩
  exact isProjection_booleanSum_permanent (half := (2 : ZMod 3)) (by decide) hproj

end CslibFrontierTests.Computability.Circuit.Arithmetic.Permanent.SelectorGadget
