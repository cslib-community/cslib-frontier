/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Fooling.CohenPolyPRG.FourierCancellation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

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

example (p : BitString 2 → ZMod 2) (x : BitString 2) : |polySign p x| = 1 :=
  abs_polySign p x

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
