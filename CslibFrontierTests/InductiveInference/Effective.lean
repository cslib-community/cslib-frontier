/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module

import CslibFrontier.Foundations.Computability.ComputablePred
import CslibFrontier.MachineLearning.InductiveInference.Effective

/-! Checks for effective identification of indexed families. A uniformly decidable family that
lists `ℕ` at every even index and the final segment `{n | i / 2 ≤ n}` at an odd index `i` has
finite thickness counted by languages (though not by indices), so it is effectively identifiable,
even though its final segments form an infinite descending chain. `ℕ` (at index `0`) together
with the initial segments `{n | n + 1 < i}` (at index `i > 0`) forms a uniformly decidable family
that is not effectively identifiable, because its range is not even identifiable in the
ineffective sense. -/

namespace CslibFrontierTests.InductiveInference.Effective

open Set Cslib.MachineLearning.InductiveInference

/-- `ℕ` at every even index, and the final segment `{n | i / 2 ≤ n}` at an odd index `i`. Each
string lies in finitely many of these languages but at infinitely many indices (all even ones), so
finite thickness must count languages, not indices. The family is effectively identifiable. -/
example : EffectivelyIdentifiable fun i : ℕ ↦ {n : ℕ | i % 2 = 0 ∨ i / 2 ≤ n} :=
  have hdec : UniformlyDecidable fun i : ℕ ↦ {n : ℕ | i % 2 = 0 ∨ i / 2 ≤ n} :=
    ((ComputablePred.nat_le (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)).to_comp
      (Computable.const 0)).or (ComputablePred.nat_le
        (Primrec.nat_div.comp Primrec.fst (Primrec.const 2)).to_comp Computable.snd)).of_eq
      fun _ ↦ by simp
  let ⟨_, hM, h⟩ := exists_computable_identifiesIndex_of_finiteThickness hdec
    fun x ↦ (((finite_Iic x).image fun m : ℕ ↦ {n : ℕ | m ≤ n}).insert univ).subset
      fun _ ⟨⟨i, hi⟩, hx⟩ ↦ by
        subst hi
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · exact .inl (by ext n; simp [h])
        · have hx : i / 2 ≤ x := by simpa [h] using hx
          exact .inr ⟨i / 2, hx, by ext n; simp [h]⟩
  ⟨_, hM.partrec, h⟩

/-- At infinitely many indices the family above is `ℕ`. -/
example : {i : ℕ | {n : ℕ | i % 2 = 0 ∨ i / 2 ≤ n} = univ}.Infinite :=
  infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
    (fun _ _ h ↦ by simpa using h) fun k ↦ by ext n; simp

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
