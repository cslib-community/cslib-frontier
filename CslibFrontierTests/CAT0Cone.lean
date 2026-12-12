/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Foundations.Geometry.CAT0.Completion

/-! Tests for the pairing and Euclidean cones. -/

namespace CslibFrontierTests.CAT0Cone

open Cslib Cslib.CAT0 UniformSpace

-- The pairing at `0` of two reals is their product.
example (x z : ℝ) : pairing 0 x z = x * z := by
  simp only [pairing, Real.dist_eq, zero_sub, abs_neg, sq_abs]
  ring

-- Cauchy–Schwarz.
example (x z : ℝ) : |pairing 0 x z| ≤ dist 0 x * dist 0 z := abs_pairing_le 0 x z

/-- The real line with multiplication as dilation is a Euclidean cone. -/
noncomputable def realCone : EuclideanCone ℝ where
  tip := 0
  dilate τ z := τ * z
  dist_dilate_sq τ _ x z := by
    simp only [pairing, Real.dist_eq, zero_sub, abs_neg, sq_abs]
    ring

-- In the product of copies, symmetrized sites are unit when the squared norms sum to `d`.
example (U : Fin 2 → ℝ) (hU : ∑ i, dist realCone.tip (U i) ^ 2 = 2) (i : Fin 2) :
    dist (realCone.pi (Fin 2)).tip (realCone.symmetrize fun h => U (i + h)) = 1 :=
  realCone.symmetrize_unit U (by simpa using hU) i

-- Concrete `d = 1` boundary and `d = 2` mean identities for `dist_tip_symmetrize_sq` and
-- `pairing_symmetrize`.
example :
    dist (realCone.pi (Fin 1)).tip (realCone.symmetrize (![3] : Fin 1 → ℝ)) ^ 2 = 9 ∧
    pairing (realCone.pi (Fin 1)).tip (realCone.symmetrize (![3] : Fin 1 → ℝ))
      (realCone.symmetrize (![4] : Fin 1 → ℝ)) = 12 := by
  rw [realCone.dist_tip_symmetrize_sq, realCone.pairing_symmetrize]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, realCone, pairing, Real.dist_eq, zero_sub,
    abs_neg, sq_abs, Nat.cast_one, div_one]
  norm_num

example :
    dist (realCone.pi (Fin 2)).tip (realCone.symmetrize (![1, 3] : Fin 2 → ℝ)) ^ 2 = 5 ∧
    pairing (realCone.pi (Fin 2)).tip (realCone.symmetrize (![1, 3] : Fin 2 → ℝ))
      (realCone.symmetrize (![2, 4] : Fin 2 → ℝ)) = 7 := by
  rw [realCone.dist_tip_symmetrize_sq, realCone.pairing_symmetrize]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    realCone, pairing, Real.dist_eq, zero_sub, abs_neg, sq_abs, Nat.cast_ofNat]
  norm_num

/-! ### Completion of a nonseparated pseudometric space -/

-- A copy of `ℝ × Bool` in which distances ignore the label.
private structure LabelledReal where
  value : ℝ
  label : Bool

local instance : PseudoMetricSpace LabelledReal :=
  PseudoMetricSpace.induced LabelledReal.value inferInstance

private theorem dist_labelled (x y : LabelledReal) : dist x y = dist x.value y.value := rfl

-- Distinct labels of the same real collapse in the metric completion.
example : (⟨0, false⟩ : LabelledReal) ≠ ⟨0, true⟩ ∧
    ((⟨0, false⟩ : LabelledReal) : Completion LabelledReal) = (⟨0, true⟩ : LabelledReal) := by
  refine ⟨by simp, dist_eq_zero.mp ?_⟩
  rw [Completion.dist_eq, dist_labelled, dist_self]

example : CompleteCAT0Space (Completion LabelledReal) :=
  CompleteCAT0Space.completion fun x y =>
    ⟨⟨mid x.value y.value, false⟩, fun z => by
      simpa only [dist_labelled] using isPointAt_mid x.value y.value z.value⟩

private noncomputable def labelledCone : EuclideanCone LabelledReal where
  tip := ⟨realCone.tip, false⟩
  dilate τ z := ⟨realCone.dilate τ z.value, z.label⟩
  dist_dilate_sq τ hτ x z := by
    simpa only [dist_labelled, pairing] using realCone.dist_dilate_sq τ hτ x.value z.value

example (x : LabelledReal) : labelledCone.completion.dilate 2 x = labelledCone.dilate 2 x :=
  labelledCone.completion_dilate_coe (by norm_num) x

example (z : Completion LabelledReal) :
    labelledCone.completion.dilate 0 z = labelledCone.completion.tip := by
  apply dist_eq_zero.mp
  rw [dist_comm, EuclideanCone.dist_tip_dilate _ (by norm_num), zero_mul]

end CslibFrontierTests.CAT0Cone
