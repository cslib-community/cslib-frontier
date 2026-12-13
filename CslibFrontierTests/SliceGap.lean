/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

import CslibFrontier.Foundations.Analysis.Fourier.ZModProd
import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
import CslibFrontier.Probability.PairwiseIndependentHash.SliceGap
import CslibFrontier.Probability.PairwiseIndependentHash.ValidatedWords

/-!
# Tests for affine slice walks, validated wraps, and the shear-translation expander

Concrete `decide` checks on `SpecialLinearGroup.transvection`, `affineMove`, `wrap`/`IsValidWrap`,
`shearTranslation` rotations, `shearSnd.symm`, `ZMod.dftProd`, and the sum-zero dipole
Poincaré check.
-/

namespace CslibFrontierTests.SliceGap

section AffineSliceAndWraps

open Cslib Cslib.Probability Finset Matrix

private instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private def F : Frame 5 3 1 := Frame.equivNeZero.symm ⟨![1, 0, 4], by decide⟩

-- Transvection, `affineMove` wrap-around in frame & box coordinates, unit translation, and `wrap`.
example : ((SpecialLinearGroup.transvection (show (0 : Fin 3) ≠ 2 by decide) (2 : ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ) *ᵥ ![1, 5, -3]) = ![-5, 5, -3] := by
  rw [SpecialLinearGroup.transvection_mulVec]; decide

example :
    (affineMove 5 3 4 1 (.inl ⟨(0, 2), by decide⟩) (F, ![3, 1, 2])).1.val 0 = ![0, 0, 4] ∧
    (affineMove 5 3 4 1 (.inl ⟨(0, 2), by decide⟩) (F, ![3, 1, 2])).2 = ![1, 1, 2] ∧
    affineMove 5 3 4 1 (.inr 0) (F, ![3, 1, 2]) = (F, ![0, 1, 2]) := by
  simp only [affineMove_inl, affineMove_inr, Frame.mapSL_transvection_apply_zero]
  decide

example :
    wrap 3 (signedMove (affineGenerator 2 (.inr 0)) true).1
      (signedMove (affineGenerator 2 (.inr 0)) true).2 (![0, 2] : Fin 2 → ZMod 5) = ![1, 0] ∧
    IsValidWrap 3 (signedMove (affineGenerator 2 (.inr 0)) true).1
      (signedMove (affineGenerator 2 (.inr 0)) true).2 ![1, 0] (![0, 2] : Fin 2 → ZMod 5) := by
  decide

end AffineSliceAndWraps

section ShearTranslation

open Cslib Cslib.RotationMap Finset

-- Forward/backward moves of `shearTranslation 5` and inverse `shearSnd`.
example :
    (shearTranslation 5).rot ((1, 2), (0, false)) = ((3, 2), (0, true)) ∧
    (shearTranslation 5).rot ((1, 2), (1, false)) = ((1, 3), (1, true)) ∧
    (shearTranslation 5).rot ((1, 2), (2, false)) = ((2, 2), (2, true)) ∧
    (shearTranslation 5).rot ((1, 2), (3, false)) = ((1, 3), (3, true)) ∧
    (shearTranslation 5).rot ((1, 2), (0, true)) = ((4, 2), (0, false)) ∧
    (shearSnd (2 : ZMod 7)).symm (3, 4) = (3, 5) := by
  decide

example : ZMod.dftProd (fun _ : ZMod 5 × ZMod 5 ↦ (1 : ℂ)) 0 = 25 := by
  simp only [ZMod.dftProd_zero, sum_const, card_univ, Fintype.card_prod, ZMod.card]
  norm_num

private noncomputable def dipole (v : ZMod 3 × ZMod 3) : ℂ :=
  (if v = (0, 0) then 1 else 0) - (if v = (1, 0) then 1 else 0)

example : ∑ v, ‖dipole v‖ ^ 2 ≤
    512 * ∑ k, ∑ v, ‖dipole (shearTranslationMove 3 k v) - dipole v‖ ^ 2 :=
  sum_norm_sq_le_shearTranslation dipole (by simp [dipole, sum_sub_distrib])

end ShearTranslation

end CslibFrontierTests.SliceGap
