/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.BooleanAnalysis.KahnKalaiLinial
import CslibFrontier.Foundations.BooleanAnalysis.Tribes
import CslibFrontier.Foundations.BooleanAnalysis.TribesInfluence

/-! # KKL edge-isoperimetric and Tribes boundary witnesses

Dictator sharpness (`Var = I = 1` attains max influence `1`) and the Tribes KKL lower bound. -/

set_option linter.privateModule false

namespace CslibFrontierTests.KahnKalaiLinial

open Cslib BitString Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem signVal_dictator_eq_chi (i : ι) :
    (fun x : ι → Bool => signVal (x i)) = chi ℝ {i} :=
  funext fun x => (chi_singleton i x).symm

private theorem variance_dictator (i : ι) :
    𝔼 x : ι → Bool, (signVal (x i) - 𝔼 y : ι → Bool, signVal (y i)) ^ 2 = 1 := by
  rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, signVal_dictator_eq_chi, sum_filter,
    sum_eq_single {i} (fun S _ hS => by simp [fourierCoeff_chi, Ne.symm hS]) (by simp)]
  simp [fourierCoeff_chi]

private theorem totalInfluence_dictator (i : ι) :
    totalInfluence (fun x : ι → Bool => signVal (x i)) = 1 := by
  rw [signVal_dictator_eq_chi, totalInfluence_chi, card_singleton, Nat.cast_one]

/-- KKL edge-isoperimetric sharpness on a dictator (`Var = I = 1` attains influence `1`). -/
example (i : ι) : ∃ j, 1 ≤ influence j fun x : ι → Bool => signVal (x i) := by
  obtain ⟨j, hj⟩ := exists_nine_div_sq_mul_one_ninth_rpow_le_influence (fun x : ι → Bool => x i)
    (by rw [variance_dictator]; norm_num)
  rw [variance_dictator, totalInfluence_dictator] at hj
  exact ⟨j, by norm_num at hj; exact hj⟩

/-- KKL on nearly balanced Tribes (`w ≥ 2`): some coordinate has influence `≥ 3 log n / (16 n)`. -/
example {w : ℕ} (hw : 2 ≤ w) :
    ∃ k, 3 * Real.log (tribesSize w * w : ℕ) / (16 * (tribesSize w * w : ℕ)) ≤
      influence k (fun x => signVal (tribes w (tribesSize w) x)) := by
  have hs : 1 ≤ tribesSize w :=
    le_trans Nat.one_le_two_pow (two_pow_sub_one_le_tribesSize (by omega))
  have : Nonempty (Fin (tribesSize w * w)) := ⟨⟨0, Nat.mul_pos hs (by omega)⟩⟩
  obtain ⟨k, hk⟩ :=
    exists_expect_sub_expect_sq_mul_log_card_div_le_influence (tribes w (tribesSize w))
  refine ⟨k, le_trans ?_ hk⟩
  rw [Fintype.card_fin]
  have hV := three_div_four_le_expect_sub_expect_sq_tribes hw
  have hL : 0 ≤ Real.log (tribesSize w * w : ℕ) / (4 * (tribesSize w * w : ℕ)) :=
    div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  calc 3 * Real.log (tribesSize w * w : ℕ) / (16 * (tribesSize w * w : ℕ))
      = 3 / 4 * (Real.log (tribesSize w * w : ℕ) / (4 * (tribesSize w * w : ℕ))) := by ring
    _ ≤ _ * (Real.log (tribesSize w * w : ℕ) / (4 * (tribesSize w * w : ℕ))) :=
        mul_le_mul_of_nonneg_right hV hL
    _ = _ := by ring

end CslibFrontierTests.KahnKalaiLinial
