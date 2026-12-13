/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.BitString.BinarySymmetricChannel.Achievability
import CslibFrontier.Probability.BitString.BinarySymmetricChannel.Capacity
import CslibFrontier.Probability.BitString.BinarySymmetricChannel.Converse
import Mathlib.Tactic.NormNum

/-!
# Binary symmetric channel boundary, converse, and capacity tests

Concrete evaluation of `BSC_{1/4}`, negative witness that a constant decoder is not a nearest
codeword decoder of the length-3 repetition code, exact error probability `3 p² (1 - p) + p³`,
Fano tightness on `Fin 3`, and capacity / achievability separation (`BSC_0` vs `BSC_{1/2}`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.BinarySymmetricChannel

open Cslib Cslib.BitString Cslib.Probability.PMF Finset Real
open scoped ENNReal unitInterval

example : (bsc (⟨1 / 4, by norm_num, by norm_num⟩ : I) ![false, false, false]
    ![true, false, false]).toReal = 9 / 64 := by
  rw [bsc_apply_toReal]
  have h : hammingDist ![false, false, false] ![true, false, false] = 1 := by decide
  rw [h, Fintype.card_fin]
  norm_num

private def rep3 (b : Bool) : BitString 3 := fun _ => b

example : ¬ IsNearestDecoder rep3 (fun _ => true) := fun h => by
  have := h (rep3 false) false
  revert this
  decide

private theorem hammingDist_rep3 (b : Bool) (e : BitString 3) :
    hammingDist (rep3 b) (rep3 b + e) = weight e ∧
      hammingDist (rep3 (!b)) (rep3 b + e) = 3 - weight e := by
  revert b e
  decide

private theorem decode_rep3_ne_iff {D : BitString 3 → Bool} (hD : IsNearestDecoder rep3 D)
    (b : Bool) (e : BitString 3) : D (rep3 b + e) ≠ b ↔ 1 < weight e := by
  obtain ⟨h₁, h₂⟩ := hammingDist_rep3 b e
  have hw : weight e ≤ 3 := (weight_le e).trans_eq (Fintype.card_fin 3)
  have hb := hD (rep3 b + e) b
  have hnb := hD (rep3 b + e) (!b)
  rw [h₁] at hb
  rw [h₂] at hnb
  constructor
  · intro hne
    have hD' : D (rep3 b + e) = !b := by cases b <;> simpa using hne
    rw [hD', h₂] at hb
    omega
  · intro hlt heq
    rw [heq, h₁] at hnb
    omega

example {D : BitString 3 → Bool} (hD : IsNearestDecoder rep3 D) (p : I) (b : Bool) :
    decodingError p rep3 D b = 3 * p ^ 2 * (1 - p) + p ^ 3 := by
  rw [decodingError_eq_bernoulliAverage]
  have h : (fun e : BitString 3 => if D (rep3 b + e) ≠ b then (1 : ℝ) else 0) =
      fun e => if 1 < weight e then 1 else 0 :=
    funext fun e => if_congr (decode_rep3_ne_iff hD b e) rfl rfl
  rw [h, bernoulliAverage_lt_weight, Fintype.card_fin]
  simp only [sum_filter, sum_range_succ, range_zero, sum_empty]
  norm_num

private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem binEntropy_half : binEntropy (half : ℝ) / log 2 = 1 := by
  rw [show (half : ℝ) = 2⁻¹ by norm_num [half], binEntropy_two_inv,
    div_self (log_pos one_lt_two).ne']

private theorem binEntropy_zero_div : binEntropy ((0 : I) : ℝ) / log 2 = 0 := by
  rw [Set.Icc.coe_zero, binEntropy_zero, zero_div]

-- Fano's inequality is tight for the uniform law on three symbols, guessing `0`.
example :
    entropy (Probability.PMF.uniformOfFintype (Fin 3)) =
      binEntropy (1 - (Probability.PMF.uniformOfFintype (Fin 3) 0).toReal) / log 2 +
        (1 - (Probability.PMF.uniformOfFintype (Fin 3) 0).toReal) *
          logb 2 (Fintype.card (Fin 3) - 1) := by
  rw [entropy_uniform, Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  have h3 : ((3 : ℝ≥0∞)⁻¹).toReal = 1 / 3 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  push_cast
  rw [h3, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def, logb, logb]
  dsimp only
  have hl : log (1 - 1 / 3 : ℝ) = log 2 - log 3 := by
    rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, log_div (by norm_num) (by norm_num)]
  have hl' : log (1 - (1 - 1 / 3) : ℝ) = -log 3 := by
    rw [show (1 - (1 - 1 / 3) : ℝ) = 3⁻¹ by norm_num, log_inv]
  rw [hl, hl', show (3 : ℝ) - 1 = 2 by norm_num]
  have h2 : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  field_simp
  ring

-- Capacity and achievability separation: `BSC_0` has capacity `1` (`1/2` achievable),
-- while `BSC_{1/2}` has capacity `0` (`1/2` not achievable).
example : sSup {R | IsAchievableRate half R} = 0 ∧ sSup {R | IsAchievableRate 0 R} = 1 ∧
    IsAchievableRate 0 (1 / 2) ∧ ¬ IsAchievableRate half (1 / 2) :=
  ⟨by rw [sSup_isAchievableRate, binEntropy_half, sub_self],
   by rw [sSup_isAchievableRate, binEntropy_zero_div, sub_zero],
   isAchievableRate_of_lt 0 (by rw [binEntropy_zero_div]; norm_num),
   not_isAchievableRate_of_lt half (by rw [binEntropy_half]; norm_num)⟩

end CslibFrontierTests.BinarySymmetricChannel
