/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Vincent Liew
-/

-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Tribes
import CslibFrontier.Foundations.BooleanAnalysis.Tribes
import CslibFrontier.Foundations.BooleanAnalysis.TribesJunta
import CslibFrontier.Foundations.Data.BitString.AgreeExpect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontierTests.BravermanFooling

/-! Concrete values, Fourier coefficients, influences, junta distance, and k-wise resilience
witnesses for `Tribes`. -/

namespace CslibFrontierTests.Tribes

open Finset Function Cslib Cslib.BitString Cslib.Circuits.Boolean.Braverman
  CslibFrontierTests.BravermanFooling
open scoped BigOperators

/-! ### Exact values, resilience, and Fourier coefficients on `Tribes_{2,2}` and `Tribes_{2,1}` -/

example : 𝔼 x, bitVal ℝ (tribes 2 2 x) = 7 / 16 := by
  rw [expect_bitVal_tribes]; norm_num

private theorem tribes_two_one (x : BitString (1 * 2)) : tribes 2 1 x = (x 0 && x 1) := by
  have h0 : finProdFinEquiv ((0 : Fin 1), (0 : Fin 2)) = 0 := rfl
  have h1 : finProdFinEquiv ((0 : Fin 1), (1 : Fin 2)) = 1 := rfl
  simp [tribes, Fin.exists_fin_one, Fin.forall_fin_two, h0, h1]

private theorem coalitionInfluence_tribes_two_one :
    coalitionInfluence (Probability.PMF.uniformOfFintype _) {0} (tribes 2 1) = 1 / 2 := by
  have hiff (x : BitString (1 * 2)) :
      IsUndetermined {0} (tribes 2 1) x ↔ ∀ i ∈ ({1} : Finset (Fin (1 * 2))), x i = true := by
    rw [isUndetermined_singleton_iff, tribes_two_one, tribes_two_one, update_self,
      update_of_ne (by decide : (1 : Fin (1 * 2)) ≠ 0)]
    simp only [mem_singleton, forall_eq]
    have key : ∀ a b : Bool, (!a && b) ≠ (a && b) ↔ b = true := by decide
    exact key _ _
  rw [coalitionInfluence_uniformOfFintype]
  simp only [hiff]
  rw [expect_ite_forall_mem_eq, card_singleton]
  norm_num

example {ε : ℝ} (hε : ε < 1 / 2) :
    IsResilient 1 (1 / 2) (tribes 2 1) ∧ ¬IsResilient 1 ε (tribes 2 1) := by
  refine ⟨by convert isResilient_tribes 2 1 1 using 1; norm_num, fun h => ?_⟩
  have h0 := h {0} (card_singleton 0)
  rw [coalitionInfluence_tribes_two_one] at h0
  linarith

private abbrev c₀ : Fin (2 * 2) := finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))
private abbrev c₁ : Fin (2 * 2) := finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))
private abbrev firstTribe : Finset (Fin (2 * 2)) := {c₀, c₁}

example : fourierCoeff (fun x => signVal (tribes 2 2 x)) ∅ = 1 / 8 ∧
    fourierCoeff (fun x => signVal (tribes 2 2 x)) {c₀} = 3 / 8 ∧
    fourierCoeff (fun x => signVal (tribes 2 2 x)) firstTribe = -3 / 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fourierCoeff_signVal, show hammingDist (tribes 2 2) (parityOn ∅) = 7 by decide]; norm_num
  · rw [fourierCoeff_signVal, show hammingDist (tribes 2 2) (parityOn {c₀}) = 5 by decide]; norm_num
  · rw [fourierCoeff_signVal, show hammingDist (tribes 2 2) (parityOn firstTribe) = 11 by decide]
    norm_num

example : fourierCoeff (fun x => signVal (tribes 2 2 x)) ∅ = 1 / 8 := by
  rw [fourierCoeff_signVal_tribes_empty]
  norm_num

example : fourierCoeff (fun x => signVal (tribes 2 2 x)) {c₀} = 3 / 8 := by
  have hpart (j : Fin 2) : tribePart {c₀} j = if j = 0 then {0} else ∅ := by
    ext i
    fin_cases j <;> fin_cases i <;> simp
  have hcard : #{j | tribePart {c₀} j ≠ ∅} = 1 := by
    simp only [hpart]
    decide
  rw [fourierCoeff_signVal_tribes_of_ne_empty (singleton_nonempty c₀).ne_empty, hcard,
    card_singleton]
  norm_num

example : fourierCoeff (fun x => signVal (tribes 2 2 x)) firstTribe = -3 / 8 := by
  have hpart (j : Fin 2) : tribePart firstTribe j = if j = 0 then univ else ∅ := by
    ext i
    fin_cases j <;> fin_cases i <;> simp
  have hcard : #{j | tribePart firstTribe j ≠ ∅} = 1 := by
    simp only [hpart]
    decide
  rw [fourierCoeff_signVal_tribes_of_ne_empty (by decide), hcard,
    show #firstTribe = 2 by decide]
  norm_num

/-! ### Exact influences, variance, and junta distance -/

private theorem tribesSize_two : tribesSize 2 = 2 := by
  have h1 := two_pow_sub_one_le_tribesSize (w := 2) (by norm_num)
  have h2 := tribesSize_lt_two_pow 2
  have h3 := one_div_two_le_pow_tribesSize 2
  norm_num at h1 h2
  interval_cases h : tribesSize 2
  · rfl
  · norm_num at h3

example (k : Fin (2 * 2)) :
    influence k (fun x => signVal (tribes 2 2 x)) = 3 / 8 ∧
    totalInfluence (fun x => signVal (tribes 2 2 x)) = 3 / 2 ∧
    𝔼 x, (signVal (tribes 2 2 x) - 𝔼 y, signVal (tribes 2 2 y)) ^ 2 = 63 / 64 := by
  refine ⟨by rw [influence_tribes]; norm_num, by rw [totalInfluence_tribes]; norm_num, ?_⟩
  rw [expect_sub_expect_sq_signVal]
  simp only [signVal_eq_one_sub_two_mul_bitVal]
  rw [expect_sub_distrib, Fintype.expect_const, ← mul_expect, expect_bitVal_tribes]
  norm_num

example {J : Finset (Fin (tribesSize 2 * 2))} {g : BitString (tribesSize 2 * 2) → Bool}
    (hJ : #J ≤ 3) (hg : DependsOn g (J : Set (Fin (tribesSize 2 * 2)))) :
    1 / 256 ≤ (hammingDist (tribes 2 (tribesSize 2)) g : ℝ) / 2 ^ (tribesSize 2 * 2) :=
  one_div_256_le_hammingDist_tribes_div (by norm_num) (by have := tribesSize_two; omega) hg

example : DependsOn (tribes 2 2) ((univ : Finset (Fin (2 * 2))) : Set (Fin (2 * 2))) ∧
    ¬1 / 256 ≤ (hammingDist (tribes 2 2) (tribes 2 2) : ℝ) / 2 ^ (2 * 2) :=
  ⟨fun _ _ h => congrArg (tribes 2 2) (funext fun i => h i (mem_univ i)), by simp⟩

/-! ### Chattopadhyay–Zuckerman Theorem 4.1 non-vacuity witnesses -/

-- `norm_num` evaluates `2 ^ 1016`, beyond the default `exponentiation.threshold` of `256`.
set_option exponentiation.threshold 1024 in
example : |∑ x, (evenParity (tribesSize 1015 * 1015) x).toReal *
      bitVal ℝ (tribes 1015 (tribesSize 1015) x) - 1 / 2| ≤ 2⁻¹ ^ 1015 + 1 / 2 ^ 1016 := by
  have hs : 2 ^ (1015 - 1) ≤ tribesSize 1015 := two_pow_sub_one_le_tribesSize (by norm_num)
  obtain ⟨K, hK⟩ : ∃ K, tribesSize 1015 * 1015 = K + 1 :=
    Nat.exists_eq_add_one.2 (Nat.mul_pos ((Nat.two_pow_pos _).trans_le hs) (by norm_num))
  have ht : (64 * 1016) ^ 64 ≤ K :=
    Nat.le_of_succ_le_succ (((show (64 * 1016) ^ 64 + 1 ≤ 2 ^ (1015 - 1) * 1015 by norm_num).trans
      (Nat.mul_le_mul_right 1015 hs)).trans hK.le)
  have h_bias (w : ℕ) {p t : ℕ} {D : PMF (BitString (tribesSize w * w))}
      (hp : 1 ≤ p) (hs : tribesSize w < 2 ^ p) (hw : w < 2 ^ p)
      (ht : (64 * p) ^ 64 ≤ t) (hD : IsKWiseIndependent t D) :
      |∑ x, (D x).toReal * bitVal ℝ (tribes w (tribesSize w) x) - 1 / 2| ≤
        2⁻¹ ^ w + 1 / 2 ^ p :=
    abs_sum_bitVal_tribes_sub_half_le hp hs hw (one_div_two_le_pow_tribesSize w)
      (pow_tribesSize_add_one_lt_one_div_two w) ht hD
  exact h_bias 1015 (by norm_num)
    ((tribesSize_lt_two_pow 1015).trans (Nat.pow_lt_pow_right one_lt_two (by norm_num)))
    (by norm_num) ht (hK ▸ isKWiseIndependent_evenParity K)

-- `norm_num` evaluates `2 ^ 2727`, beyond the default `exponentiation.threshold` of `256`.
set_option exponentiation.threshold 2727 in
example (Q : Finset (Fin (2 ^ 2723 * 2723))) :
    coalitionInfluence (evenParity (2 ^ 2723 * 2723)) Q (tribes 2723 (2 ^ 2723)) ≤
      2 ^ #Q / 2 ^ 2723 + 1 / 2 ^ 2727 := by
  obtain ⟨K, hK⟩ : ∃ K, 2 ^ 2723 * 2723 = K + 1 := Nat.exists_eq_add_one.2 (by positivity)
  have ht : (64 * 2727) ^ 157 ≤ K :=
    Nat.le_of_succ_le_succ ((show (64 * 2727) ^ 157 + 1 ≤ 2 ^ 2723 * 2723 by norm_num).trans hK.le)
  exact isKWiseResilient_tribes (by norm_num) (by norm_num) (by norm_num) ht Q rfl _
    (hK ▸ isKWiseIndependent_evenParity K)

end CslibFrontierTests.Tribes
