/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Fooling.CohenPolyPRG.ExpanderWalk
import CslibFrontier.Probability.Fooling.CohenPolyPRG.FourierCancellation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Tests for `CslibFrontier.Probability.Fooling.CohenPolyPRG.ExpanderWalk`

Concrete checks on `expanderWalkBits`, `expanderWalkDist`, `expanderWalk_fools_lowDegree_polySign`,
`expanderWalk_fools_lowDegree_bitVal`, `shearTranslationBalancedLabel`, and
`shearTranslationWalk_fools_lowDegree`.
-/

namespace CslibFrontierTests.Probability.Fooling.CohenPolyPRG.ExpanderWalk

open Finset Cslib Cslib.BitString Cslib.RotationMap Cslib.Probability.CohenPolyPRG
open scoped BigOperators

example :
    expanderWalkBits (ofInvolutive Bool.not Bool.not_not) id 3 (false, fun _ => ()) =
      ![false, true, false] := by
  funext i
  fin_cases i <;> rfl

example : shearTranslationBalancedLabel (0, 1) = false := rfl

example : shearTranslationBalancedLabel (1, 0) = true := rfl

example :
    let G := (ofInvolutive Bool.not (show Function.Involutive Bool.not from Bool.not_not)).lazy
    Fools (expanderWalkDist G id 3) 0 (polySign fun x : BitString 3 => bitVal (ZMod 2) (x 0)) ∧
    Fools (expanderWalkDist G id 3) 0
      (polySign fun x : BitString 3 => bitVal (ZMod 2) (x 0) * bitVal (ZMod 2) (x 1)) ∧
    Fools (expanderWalkDist G id 3) 0
      (fun x : BitString 3 => bitVal ℝ (decide (bitVal (ZMod 2) (x 0) = 1))) := by
  intro G
  have hG : G.spectralExpansion ≤ 0 := by
    rw [spectralExpansion_le_iff le_rfl]
    intro f hf
    have hsum : f false + f true = 0 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool] at hf
      linarith
    have hwalk (v : Bool) : G.walk f v = 0 := by
      rw [walk_lazy_apply, walk_apply, Fintype.expect_eq_sum_div_card, Fintype.sum_unique,
        Fintype.card_unique, neighbor_ofInvolutive]
      cases v <;> simp only [Nat.cast_one, div_one, Bool.not_false, Bool.not_true] <;> linarith
    simp [hwalk]
  have hbal : 𝔼 v : Bool, signVal v = 0 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
    norm_num [signVal]
  have hp2 : (fun x : BitString 3 => bitVal (ZMod 2) (x 0) * bitVal (ZMod 2) (x 1)) ∈
      lowDegree (ZMod 2) (Fin 3) 2 := by
    have h := monomial_mem_lowDegree (R := ZMod 2) (S := ({0, 1} : Finset (Fin 3))) (D := 2)
      (by decide)
    convert h using 1
    funext x
    simp [monomial]
  refine ⟨?_, ?_, ?_⟩
  · simpa using expanderWalk_fools_lowDegree_polySign G hG id hbal (bitVal_mem_lowDegree 0)
  · simpa using expanderWalk_fools_lowDegree_polySign G hG id hbal hp2
  · simpa using expanderWalk_fools_lowDegree_bitVal G hG id hbal (bitVal_mem_lowDegree 0)

example :
    Fools (expanderWalkDist ((shearTranslation 2).lazy.pow
      (Nat.ceil (8192 * Real.log (256 * ((2 : ℕ) : ℝ) / (1 / 10 : ℝ) + 1))))
      shearTranslationBalancedLabel 4) (1 / 10 : ℝ)
      (polySign fun x : BitString 4 => bitVal (ZMod 2) (x 0) * bitVal (ZMod 2) (x 1)) := by
  have hp : (fun x : BitString 4 => bitVal (ZMod 2) (x 0) * bitVal (ZMod 2) (x 1)) ∈
      lowDegree (ZMod 2) (Fin 4) 2 := by
    have h := monomial_mem_lowDegree (R := ZMod 2) (S := ({0, 1} : Finset (Fin 4))) (D := 2)
      (by decide)
    convert h using 1
    funext x
    simp [monomial]
  exact shearTranslationWalk_fools_lowDegree 2 (by norm_num : (0 : ℝ) < 1 / 10) 4 _ hp

end CslibFrontierTests.Probability.Fooling.CohenPolyPRG.ExpanderWalk

/-!
# Tests for `CslibFrontier.Probability.Fooling.CohenPolyPRG.FourierCancellation`

Concrete checks on `polySign`, `abs_polySign`, `comp_affine_mem_lowDegree`,
`abs_sum_disjoint_fourierCoeff_polySign_le`, and `abs_sum_level_fourierCoeff_polySign_le`
(including the `k = 0` boundary and arbitrary characteristic-`2` rings).
-/

namespace CslibFrontierTests.Probability.Fooling.CohenPolyPRG.FourierCancellation

open Finset Cslib Cslib.BitString Cslib.Probability.CohenPolyPRG

example : polySign (fun x : BitString 2 => bitVal (ZMod 2) (x 0)) ![false, true] = 1 := by
  simp [polySign]

example : polySign (fun x : BitString 2 => bitVal (ZMod 2) (x 0)) ![true, false] = -1 := by
  norm_num [polySign, ZMod.val_one]


example {R : Type*} [CommRing R] [CharP R 2] :
    (fun w : BitString 2 => bitVal R (xor true (parityOn {0, 1} w))) ∈
      lowDegree R (Fin 2) 1 := by
  have hp : (fun x : BitString 1 => bitVal R (x 0)) ∈ lowDegree R (Fin 1) 1 :=
    bitVal_mem_lowDegree 0
  have h := comp_affine_mem_lowDegree (fun _ : Fin 1 => ({0, 1} : Finset (Fin 2)))
    (fun _ => true) hp
  simpa using h

example :
    |∑ f ∈ Fintype.piFinset (fun _ : Fin 1 => ({0, 1} : Finset (Fin 2))),
        fourierCoeff (polySign (fun x : BitString 2 => bitVal (ZMod 2) (x 0))) (univ.image f) *
          ∏ _a : Fin 1, (1 / 2 : ℝ)| ≤
      (2 * Real.sqrt 2 * ((1 : ℕ) : ℝ)) ^ 1 :=
  abs_sum_disjoint_fourierCoeff_polySign_le (bitVal_mem_lowDegree 0)
    (fun _ => {0, 1}) (fun a b h => absurd (Subsingleton.elim a b) h) (fun _ _ => 1 / 2)
    (fun _ _ => by norm_num)

example :
    |∑ f ∈ Fintype.piFinset (Fin.elim0 : Fin 0 → Finset (Fin 2)),
        fourierCoeff (polySign (fun x : BitString 2 => bitVal (ZMod 2) (x 0))) (univ.image f) *
          ∏ _a : Fin 0, (1 : ℝ)| ≤
      (2 * Real.sqrt 2 * ((1 : ℕ) : ℝ)) ^ 0 :=
  abs_sum_disjoint_fourierCoeff_polySign_le (bitVal_mem_lowDegree 0)
    Fin.elim0 (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0)

example :
    |∑ S : Finset (Fin 2) with #S = 1,
        fourierCoeff (polySign (fun x : BitString 2 => bitVal (ZMod 2) (x 0))) S *
          ∏ _i ∈ S, (1 : ℝ)| ≤
      (8 * ((1 : ℕ) : ℝ)) ^ 1 :=
  abs_sum_level_fourierCoeff_polySign_le (bitVal_mem_lowDegree 0)
    (fun _ => 1) (fun _ => by norm_num)

example :
    |∑ S : Finset (Fin 2) with #S = 0,
        fourierCoeff (polySign (fun x : BitString 2 => bitVal (ZMod 2) (x 0))) S *
          ∏ _i ∈ S, (1 : ℝ)| ≤
      (8 * ((1 : ℕ) : ℝ)) ^ 0 :=
  abs_sum_level_fourierCoeff_polySign_le (bitVal_mem_lowDegree 0)
    (fun _ => 1) (fun _ => by norm_num)

end CslibFrontierTests.Probability.Fooling.CohenPolyPRG.FourierCancellation
