/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.MachineLearning.UniformLearning.CryptoHardness.Inversion

/-! Concrete non-vacuous inverter witness for `labelInversion` on the two constant 1-bit
functions. -/

set_option linter.privateModule false

namespace CslibFrontierTests.LearningInversion

open Cslib.MachineLearning.UniformLearning Cslib.MachineLearning.PACLearning Cslib.Probability
open scoped ENNReal

private def constFamily : Bool → (Fin 1 → Bool) → Bool := fun b _ => b

private noncomputable def firstLabel {m : ℕ} (S : LabeledSample (Fin 1 → Bool) Bool (m + 1)) :
    PMF Bool :=
  PMF.pure (S 0).2

private theorem firstLabel_never_fails (m : ℕ) (K : Bool) :
    (labelInversion constFamily firstLabel K).toOuterMeasure
      {p : LabeledSample (Fin 1 → Bool) Bool (m + 1) × Bool |
        ∃ i, constFamily p.2 (p.1 i).1 ≠ (p.1 i).2} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  rintro ⟨S, K'⟩ hp ⟨i, hi⟩
  simp only [labelInversion, firstLabel, uniformExamples, PMF.mem_support_bind_iff,
    PMF.support_map, PMF.support_pure, Set.mem_image, Set.mem_singleton_iff] at hp
  obtain ⟨_, ⟨x, -, rfl⟩, _, rfl, hS⟩ := hp
  cases hS
  exact hi rfl

private theorem card_bool_mul_pow_four :
    (Fintype.card Bool : ℝ≥0∞) * (1 - ENNReal.ofReal (1 / 2)) ^ 4 ≤ 1 / 8 := by
  rw [Fintype.card_bool, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
    ENNReal.one_sub_inv_two, Nat.cast_ofNat, pow_succ, mul_left_comm,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one, ← ENNReal.inv_pow]
  norm_num

example :
    ((PMF.uniformOfFintype Bool).bind fun K =>
        (labelInversion constFamily (firstLabel (m := 3)) K).map fun p => (K, p)).toOuterMeasure
      {(K, _, K') : Bool × LabeledSample (Fin 1 → Bool) Bool 4 × Bool |
        (1 / 2 : ℝ) < uniformError (constFamily K) (constFamily K')} ≤ 1 / 8 := by
  refine (bind_labelInversion_lt_uniformError_le constFamily firstLabel _ (by norm_num)).trans ?_
  have h0 (K : Bool) : (labelInversion constFamily (firstLabel (m := 3)) K).toOuterMeasure
      ((fun p => (K, p)) ⁻¹' {(_, S, K') : Bool × LabeledSample (Fin 1 → Bool) Bool 4 × Bool |
        ∃ i, constFamily K' (S i).1 ≠ (S i).2}) = 0 :=
    firstLabel_never_fails 3 K
  simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply, h0, mul_zero, tsum_zero,
    zero_add]
  exact card_bool_mul_pow_four

end CslibFrontierTests.LearningInversion
