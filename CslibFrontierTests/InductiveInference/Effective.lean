/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module

import CslibFrontier.Foundations.Computability.ComputablePred
import CslibFrontier.MachineLearning.InductiveInference.Effective

/-! Checks for effective identification of indexed families. The final segments `{n | i ≤ n}` of
`ℕ` form a uniformly decidable family of finite thickness, so they are effectively identifiable
even though they form an infinite descending chain. `ℕ` (at index `0`) together with the initial
segments `{n | n + 1 < i}` (at index `i > 0`) forms a uniformly decidable family that is not
effectively identifiable, because its range is not even identifiable in the ineffective sense. -/

namespace CslibFrontierTests.InductiveInference.Effective

open Set Cslib.MachineLearning.InductiveInference

/-- The final segments of `ℕ` are effectively identifiable, by finite thickness. -/
example : EffectivelyIdentifiable fun i : ℕ ↦ {n : ℕ | i ≤ n} :=
  let ⟨_, hM, h⟩ := exists_computable_identifiesIndex_of_finiteThickness
    ((ComputablePred.nat_le Computable.fst Computable.snd).of_eq fun _ ↦ Iff.rfl)
    fun x ↦ ((finite_Iic x).image fun i : ℕ ↦ {n : ℕ | i ≤ n}).subset fun _ ⟨⟨i, hi⟩, hx⟩ ↦
      ⟨i, by rw [← hi] at hx; exact hx, hi⟩
  ⟨_, hM.partrec, h⟩

/-- `ℕ` together with its initial segments is uniformly decidable ... -/
example : UniformlyDecidable fun i : ℕ ↦ {n : ℕ | i = 0 ∨ n + 1 < i} :=
  ((ComputablePred.nat_le Computable.fst (Computable.const 0)).or
    (ComputablePred.nat_lt (Computable.succ.comp Computable.snd) Computable.fst)).of_eq fun _ ↦ by
      simp

/-- ... but not effectively identifiable. -/
example : ¬EffectivelyIdentifiable fun i : ℕ ↦ {n : ℕ | i = 0 ∨ n + 1 < i} := fun h ↦
  not_identifiable_of_strictMono_iUnion
    (𝓛 := range fun i : ℕ ↦ {n : ℕ | i = 0 ∨ n + 1 < i}) (A := Iio)
    (fun _ _ hab ↦ Iio_ssubset_Iio_iff.mpr hab)
    (fun k ↦ ⟨k + 1, by ext n; simp⟩) ⟨0, by ext n; simp⟩ h.identifiable

end CslibFrontierTests.InductiveInference.Effective
