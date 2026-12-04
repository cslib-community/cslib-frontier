/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

import CslibFrontier.MachineLearning.CompressedSensing.RIP
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for Restricted Isometry Property and sparse recovery

Positive witnesses using `(1 : Matrix (Fin 3) (Fin 3) ℝ)` for `IsRIP`,
`abs_inner_le_of_isRIP_disjoint`, exact `ℓ₀` recovery (`eq_of_isRIP_l0`), exact `ℓ₁` recovery
(`eq_of_isRIP_l1`), stable `ℓ₁` recovery (`l2Norm_sub_le_of_isRIP_l1`), and the `s = 0`
boundary; plus negative witnesses using the coordinate-dropping matrix
`dropLast : Matrix (Fin 2) (Fin 3) ℝ`, which fails `IsRIP ε 1` for every `ε < 1` and fails both
`ℓ₀` and `ℓ₁` exact recovery on `1`-sparse vectors.
-/

namespace CslibFrontierTests.CompressedSensingRIP

open Cslib.MachineLearning.CompressedSensing
open scoped Matrix

private theorem supportCard_le_one_of_eq_zero {v : Fin 3 → ℝ} (k : Fin 3)
    (hk : ∀ j : Fin 3, j ≠ k → v j = 0) : supportCard v ≤ 1 := by
  classical
  have hsub : (Finset.univ.filter fun j => v j ≠ 0) ⊆ {k} := by
    intro j hj
    rw [Finset.mem_singleton]
    by_contra hne
    exact (Finset.mem_filter.mp hj).2 (hk j hne)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton k)

private theorem one_quarter_lt_threshold : (1 / 4 : ℝ) < 1 / (1 + Real.sqrt 2) := by
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- `1 : Matrix (Fin 3) (Fin 3) ℝ` satisfies `(0, 3)`-RIP. -/
theorem isRIP_id3_zero : IsRIP (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 3 := by
  intro v _
  rw [Matrix.one_mulVec, sub_zero, add_zero, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- Monotonicity yields `(1 / 4, 2)`-RIP for `1 : Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem isRIP_id3_quarter : IsRIP (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 / 4) 2 :=
  (isRIP_id3_zero.mono (by omega : 2 ≤ 3)).mono_eps (by norm_num)

/-- Near-orthogonality witness on disjoint singleton supports `{0}` and `{1}`. -/
theorem abs_inner_id3_witness :
    |((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ restrict ({0} : Finset (Fin 3)) ![3, 5, 0]) ⬝ᵥ
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ restrict ({1} : Finset (Fin 3)) ![3, 5, 0])| ≤
      (1 / 4 : ℝ) * l2Norm (restrict ({0} : Finset (Fin 3)) ![3, 5, 0]) *
        l2Norm (restrict ({1} : Finset (Fin 3)) ![3, 5, 0]) :=
  abs_inner_le_of_isRIP_disjoint (s := 1) isRIP_id3_quarter (by decide)
    (by decide) (by decide) ![3, 5, 0] ![3, 5, 0]

/-- Exact `ℓ₀` recovery witness for `![2, 0, 0]` under `1 : Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem exact_l0_id3_witness {x' : Fin 3 → ℝ}
    (hW : (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x' = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![2, 0, 0])
    (hx' : supportCard x' ≤ 1) : x' = ![2, 0, 0] := by
  have hsupp : supportCard (![2, 0, 0] : Fin 3 → ℝ) ≤ 1 :=
    supportCard_le_one_of_eq_zero 0 fun j hj => by
      match j with
      | ⟨0, _⟩ => exact (hj rfl).elim
      | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  exact eq_of_isRIP_l0 isRIP_id3_quarter (by norm_num) hsupp hx' hW

/-- Exact `ℓ₁` recovery witness for `![2, 0, 0]` under `1 : Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem exact_l1_id3_witness {x' : Fin 3 → ℝ}
    (hW : (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x' = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![2, 0, 0])
    (hl1 : l1Norm x' ≤ l1Norm (![2, 0, 0] : Fin 3 → ℝ)) : x' = ![2, 0, 0] := by
  have hsupp : supportCard (![2, 0, 0] : Fin 3 → ℝ) ≤ 1 :=
    supportCard_le_one_of_eq_zero 0 fun j hj => by
      match j with
      | ⟨0, _⟩ => exact (hj rfl).elim
      | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  exact eq_of_isRIP_l1 isRIP_id3_quarter one_quarter_lt_threshold hsupp hW hl1

/-- Stable `ℓ₁` recovery instantiation on `x = ![1, 1 / 4, 0]` and `z = ![1, 0, 0]`. -/
theorem stable_l1_id3_witness {x' : Fin 3 → ℝ}
    (hW : (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x' =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 1 / 4, 0])
    (hl1 : l1Norm x' ≤ l1Norm (![1, 1 / 4, 0] : Fin 3 → ℝ)) :
    l2Norm (x' - ![1, 1 / 4, 0]) ≤
      (2 * (1 + (Real.sqrt 2 - 1) * (1 / 4)) / (1 - (1 + Real.sqrt 2) * (1 / 4))) *
        (l1Norm ((![1, 1 / 4, 0] : Fin 3 → ℝ) - ![1, 0, 0]) / Real.sqrt 1) := by
  have hz : supportCard (![1, 0, 0] : Fin 3 → ℝ) ≤ 1 :=
    supportCard_le_one_of_eq_zero 0 fun j hj => by
      match j with
      | ⟨0, _⟩ => exact (hj rfl).elim
      | ⟨1, _⟩ | ⟨2, _⟩ => rfl
  exact l2Norm_sub_le_of_isRIP_l1 (by omega : 0 < 1) isRIP_id3_quarter (by norm_num)
    one_quarter_lt_threshold hW hl1 hz

/-- Boundary witness at `s = 0` for both `ℓ₀` and `ℓ₁` recovery. -/
theorem recovery_zero_sparsity_witness {x x' : Fin 3 → ℝ} (hx : supportCard x ≤ 0)
    (hx' : supportCard x' ≤ 0)
    (hW : (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x' = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x)
    (hl1 : l1Norm x' ≤ l1Norm x) :
    x' = x ∧ x = 0 := by
  have hrip0 : IsRIP (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 (2 * 0) :=
    isRIP_id3_zero.mono (by omega)
  have heq0 : x' = x := eq_of_isRIP_l0 hrip0 (by norm_num) hx hx' hW
  have _heq1 : x' = x := eq_of_isRIP_l1 hrip0 (div_pos one_pos (by positivity)) hx hW hl1
  have hx0 : x = 0 := by
    ext j
    by_contra hj
    have hpos : 1 ≤ supportCard x :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    omega
  exact ⟨heq0, hx0⟩

/-- Coordinate-dropping measurement matrix `[1 0 0; 0 1 0]`, used as a negative RIP witness. -/
def dropLast : Matrix (Fin 2) (Fin 3) ℝ :=
  fun i j => if i.val = j.val then 1 else 0

/-- `dropLast` annihilates the `1`-sparse standard basis vector `![0, 0, 1]`. -/
theorem dropLast_mulVec_e2 : dropLast *ᵥ ![0, 0, 1] = 0 := by
  ext i
  match i with
  | ⟨0, _⟩ => simp [dropLast, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  | ⟨1, _⟩ => simp [dropLast, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `dropLast` fails `(ε, 1)`-RIP for every `ε < 1`. -/
theorem not_isRIP_dropLast {ε : ℝ} (hε : ε < 1) : ¬ IsRIP dropLast ε 1 := by
  intro hrip
  have hsupp : supportCard (![0, 0, 1] : Fin 3 → ℝ) ≤ 1 :=
    supportCard_le_one_of_eq_zero 2 fun j hj => by
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => exact (hj rfl).elim
  have hlo := (hrip ![0, 0, 1] hsupp).1
  have hl2 : l2NormSq (![0, 0, 1] : Fin 3 → ℝ) = 1 := by
    simp [l2NormSq, Fin.sum_univ_three]
  have hzero : l2NormSq (dropLast *ᵥ ![0, 0, 1]) = 0 := by
    rw [dropLast_mulVec_e2]
    simp [l2NormSq]
  rw [hl2, hzero, mul_one] at hlo
  linarith

/-- Without RIP, both `ℓ₀` and `ℓ₁` exact recovery fail on `1`-sparse vectors. -/
theorem dropLast_fails_l0_and_l1 :
    dropLast *ᵥ (0 : Fin 3 → ℝ) = dropLast *ᵥ ![0, 0, 1] ∧
      supportCard (0 : Fin 3 → ℝ) ≤ 1 ∧ supportCard (![0, 0, 1] : Fin 3 → ℝ) ≤ 1 ∧
      l1Norm (0 : Fin 3 → ℝ) ≤ l1Norm (![0, 0, 1] : Fin 3 → ℝ) ∧
      (0 : Fin 3 → ℝ) ≠ ![0, 0, 1] := by
  have hsupp1 : supportCard (![0, 0, 1] : Fin 3 → ℝ) ≤ 1 :=
    supportCard_le_one_of_eq_zero 2 fun j hj => by
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => exact (hj rfl).elim
  refine ⟨?_, ?_, hsupp1, ?_, ?_⟩
  · rw [dropLast_mulVec_e2, Matrix.mulVec_zero]
  · simp [supportCard]
  · simp [l1Norm, Fin.sum_univ_three]
  · intro h
    have := congrFun h 2
    simp at this

end CslibFrontierTests.CompressedSensingRIP
