/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.PropertyTesting.Distribution.UniformityCollision
import CslibFrontier.Computability.PropertyTesting.Distribution.UniformityLowerBound
import CslibFrontier.Computability.PropertyTesting.Distribution.ClosenessCollision
import CslibFrontier.Computability.PropertyTesting.Distribution.ClosenessFlattening
import CslibFrontier.Computability.PropertyTesting.Distribution.IdentityReduction

/-! Concrete executable and boundary checks for uniformity, closeness, flattening, and identity
distribution testing. -/

namespace CslibFrontierTests.DistributionTestingUniformity

open Cslib.Probability.PMF Cslib.DistributionTesting

/-! ### Concrete collision, occurrence, and flattening counts -/

example : collisionCount (![0, 1, 0, 0] : Fin 4 → Fin 2) = 3 := by decide
example : collisionCount (![0, 1, 2] : Fin 3 → Fin 3) = 0 := by decide

example : crossCollisionCount (![0, 1, 0] : Fin 3 → Fin 2) (![0, 0] : Fin 2 → Fin 2) = 4 := by
  decide

example : crossCollisionCount (![0, 0] : Fin 2 → Fin 2) (![1, 1, 1] : Fin 3 → Fin 2) = 0 := by
  decide

example : closenessStatistic (![0, 0] : Fin 2 → Fin 2) ![0, 1] = 0 := by
  have h1 : collisionCount (![0, 0] : Fin 2 → Fin 2) = 1 := by decide
  have h2 : collisionCount (![0, 1] : Fin 2 → Fin 2) = 0 := by decide
  have h3 : crossCollisionCount (![0, 0] : Fin 2 → Fin 2) ![0, 1] = 2 := by decide
  rw [closenessStatistic_eq, h1, h2, h3]
  norm_num

example : occurrenceCount (![0, 1, 0] : Fin 3 → Fin 2) 0 = 2 := by decide
example : flatteningCount (![0, 1] : Fin 2 → Fin 2) ![0, 0] 0 = 3 := by decide
example : flatteningCount (![0, 1] : Fin 2 → Fin 2) ![0, 0] 1 = 1 := by decide

/-! ### Identity-reduction grain and empty-leftover boundary -/

private noncomputable def third : PMF Bool :=
  PMF.ofFintype (fun b => if b then 2 / 3 else 1 / 3) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [ENNReal.div_add_div_same, show (2 : ENNReal) + 1 = 3 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num))

example : identityBlock third none = 1 := by
  have h0 : identityGrain third false = 1 := by
    have hf : (third false).toReal = 1 / 3 := by
      simp only [third, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true]
      rw [ENNReal.toReal_div]; norm_num
    rw [identityGrain, hf, Fintype.card_bool, Nat.floor_eq_iff (by norm_num)]
    norm_num
  have h1 : identityGrain third true = 2 := by
    have ht : (third true).toReal = 2 / 3 := by
      simp only [third, PMF.ofFintype_apply, ↓reduceIte]
      rw [ENNReal.toReal_div]; norm_num
    rw [identityGrain, ht, Fintype.card_bool, Nat.floor_eq_iff (by norm_num)]
    norm_num
  rw [identityBlock_none, Fintype.sum_bool, h0, h1, Fintype.card_bool]
  norm_num

example : identityBlock (PMF.pure (0 : Fin 4)) none = 0 := by
  rw [identityBlock_none]
  simp [identityGrain, Fin.sum_univ_four, PMF.pure_apply]
  norm_num

/-! ### Uniformity lower-bound negative witnesses -/

-- Birthday bound: no single-sample tester distinguishes uniform on `Fin 4` at distance `1 / 2`.
example (T : (Fin 1 → Fin 4) → PMF Bool) : ¬ IsTester T {uniformOfFintype (Fin 4)} (1 / 2) := by
  intro hT
  have h := four_mul_card_le_of_isTester_uniform ⟨2, by simp⟩ hT
  simp at h

-- No tester has proximity `0`, at any sample size.
example (k : ℕ) (T : (Fin k → Fin 4) → PMF Bool) : ¬ IsTester T {uniformOfFintype (Fin 4)} 0 := by
  intro hT
  have h := card_le_of_isTester_uniform ⟨2, by simp⟩ hT (by norm_num)
  norm_num at h

end CslibFrontierTests.DistributionTestingUniformity
