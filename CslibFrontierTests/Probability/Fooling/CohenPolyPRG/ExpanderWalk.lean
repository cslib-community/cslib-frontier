/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Fooling.CohenPolyPRG.ExpanderWalk
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Probability.Fooling.CohenPolyPRG.ExpanderWalk`

Concrete checks on `expanderWalkBits`, `expanderWalkDist`, `expanderWalk_fools_lowDegree_polySign`,
`expanderWalk_fools_lowDegree_polySign_sq`, `expanderWalk_fools_lowDegree_bitVal`,
`shearTranslationBalancedLabel`, and `shearTranslationWalk_fools_lowDegree`.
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
  · simpa using expanderWalk_fools_lowDegree_polySign_sq G hG id hbal (by norm_num : 1 ≤ 2) hp2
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
