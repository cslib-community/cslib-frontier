/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.MachineLearning.CompressedSensing.RIP
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for Restricted Isometry Property and sparse recovery

Checks:
1. Positive identity witness `(1 : Matrix (Fin 3) (Fin 3) ℝ)` for `IsRIP`,
   `abs_inner_le_of_isRIP_disjoint`, `eq_of_isRIP_l0`, `eq_of_isRIP_l1`,
   `l1Norm_sub_le_of_isRIP_l1`, `l2Norm_sub_le_of_isRIP_l1`, and the `s = 0` boundary.
2. Genuine compressive `3 × 4` simplex/Hadamard witness `hadamardFrame : Matrix (Fin 3) (Fin 4) ℝ`,
   which has a nontrivial kernel (`hadamardFrame *ᵥ ![1, 1, 1, 1] = 0`) yet satisfies
   `IsRIP hadamardFrame (1 / 3) 2` with `1 / 3 < 1 / (1 + Real.sqrt 2)` and certifies both
   exact `ℓ₀`/`ℓ₁` recovery and `ℓ₁`/`ℓ₂` stable recovery.
3. Negative / sharpness witness `dropLast : Matrix (Fin 2) (Fin 3) ℝ`, which fails `IsRIP ε 1`
   for every `ε < 1` and fails both `ℓ₀` and `ℓ₁` exact recovery on `1`-sparse vectors.
-/

public section

namespace CslibFrontierTests.CompressedSensingRIP

open Cslib.MachineLearning.CompressedSensing
open scoped Matrix

private theorem supportCard_le_one_of_eq_zero {κ : Type*} [Fintype κ]
    {v : κ → ℝ} (k : κ) (hk : ∀ j : κ, j ≠ k → v j = 0) : supportCard v ≤ 1 := by
  classical
  have hsub : (Finset.univ.filter fun j => v j ≠ 0) ⊆ {k} := by
    intro j hj
    rw [Finset.mem_singleton]
    by_contra hne
    exact (Finset.mem_filter.mp hj).2 (hk j hne)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton k)

private theorem one_third_lt_threshold : (1 / 3 : ℝ) < 1 / (1 + Real.sqrt 2) := by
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

/-- Boundary witness at `s = 0` for exact `ℓ₀`, exact `ℓ₁`, and stable `ℓ₁` recovery. -/
theorem recovery_zero_sparsity_witness {x x' : Fin 3 → ℝ} (hx : supportCard x ≤ 0)
    (hx' : supportCard x' ≤ 0)
    (hW : (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x' = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x)
    (hl1 : l1Norm x' ≤ l1Norm x) :
    x' = x ∧ x = 0 := by
  have hrip0 : IsRIP (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 (2 * 0) :=
    isRIP_id3_zero.mono (by omega)
  have heq0 : x' = x := eq_of_isRIP_l0 hrip0 (by norm_num) hx hx' hW
  have _heq1 : x' = x := eq_of_isRIP_l1 hrip0 (div_pos one_pos (by positivity)) hx hW hl1
  have _hl1_bound := l1Norm_sub_le_of_isRIP_l1 hrip0 le_rfl (div_pos one_pos (by positivity))
    hW hl1 hx
  have hx0 : x = 0 := by
    ext j
    by_contra hj
    have hpos : 1 ≤ supportCard x :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    omega
  exact ⟨heq0, hx0⟩

/-- Genuine compressive `3 × 4` sensing matrix `(1 / √3) • ![![1, 1, -1, -1], ![1, -1, 1, -1],
![1, -1, -1, 1]]` whose columns have unit `ℓ₂` norm and pairwise inner products `-1 / 3`. -/
noncomputable def hadamardFrame : Matrix (Fin 3) (Fin 4) ℝ :=
  (1 / Real.sqrt 3) • Matrix.of ![![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]

private theorem hadamardFrame_mulVec_apply (v : Fin 4 → ℝ) :
    hadamardFrame *ᵥ v =
      (1 / Real.sqrt 3) •
        ![v 0 + v 1 - v 2 - v 3, v 0 - v 1 + v 2 - v 3, v 0 - v 1 - v 2 + v 3] := by
  ext i
  rw [hadamardFrame, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  congr 1
  match i with
  | ⟨0, _⟩ =>
      change (1 : ℝ) * v 0 + 1 * v 1 + (-1) * v 2 + (-1) * v 3 = v 0 + v 1 - v 2 - v 3
      ring
  | ⟨1, _⟩ =>
      change (1 : ℝ) * v 0 + (-1) * v 1 + 1 * v 2 + (-1) * v 3 = v 0 - v 1 + v 2 - v 3
      ring
  | ⟨2, _⟩ =>
      change (1 : ℝ) * v 0 + (-1) * v 1 + (-1) * v 2 + 1 * v 3 = v 0 - v 1 - v 2 + v 3
      ring

/-- `hadamardFrame` has a nontrivial kernel containing `![1, 1, 1, 1]`. -/
theorem hadamardFrame_mulVec_ones : hadamardFrame *ᵥ ![1, 1, 1, 1] = 0 := by
  rw [hadamardFrame_mulVec_apply]
  ext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
      change (1 / Real.sqrt 3) * _ = (0 : ℝ)
      norm_num

private theorem hadamardFrame_l2NormSq (v : Fin 4 → ℝ) :
    l2NormSq (hadamardFrame *ᵥ v) =
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
        (2 / 3) * (v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3) := by
  rw [hadamardFrame_mulVec_apply, l2NormSq, Fin.sum_univ_three]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiv (a : ℝ) : ((1 / Real.sqrt 3) * a) ^ 2 = a ^ 2 / 3 := by
    rw [mul_pow, one_div_pow, hsq]; ring
  change ((1 / Real.sqrt 3) * (v 0 + v 1 - v 2 - v 3)) ^ 2 +
      ((1 / Real.sqrt 3) * (v 0 - v 1 + v 2 - v 3)) ^ 2 +
      ((1 / Real.sqrt 3) * (v 0 - v 1 - v 2 + v 3)) ^ 2 = _
  rw [hdiv, hdiv, hdiv]
  ring

private theorem abs_mul_le_half_sum_sq (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  have h1 : 0 ≤ (a + b) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  rw [add_sq] at h1
  rw [sub_sq] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem not_three_ne_zero_of_supportCard_le_two {v : Fin 4 → ℝ} (hv : supportCard v ≤ 2)
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : v a ≠ 0) (hb : v b ≠ 0) (hc : v c ≠ 0) : False := by
  classical
  have hsub : ({a, b, c} : Finset (Fin 4)) ⊆ Finset.univ.filter fun j => v j ≠ 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
  have h3 : ({a, b, c} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hab, hac, hbc]
  have := (Finset.card_le_card hsub).trans hv
  omega

/-- `hadamardFrame` satisfies `(1 / 3, 2)`-RIP across all `2`-sparse vectors in `ℝ⁴`. -/
theorem isRIP_hadamardFrame : IsRIP hadamardFrame (1 / 3) 2 := by
  intro v hv
  have hl2 : l2NormSq v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    simp [l2NormSq, Fin.sum_univ_four]
  rw [hadamardFrame_l2NormSq, hl2]
  have hcross :
      |v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3| ≤
        (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by
    by_cases h0 : v 0 = 0 <;> by_cases h1 : v 1 = 0 <;>
      by_cases h2 : v 2 = 0 <;> by_cases h3 : v 3 = 0
    · simp [h0, h1, h2, h3]
    · calc |v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3|
          = 0 := by simp [h0, h1, h2]
        _ ≤ (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by positivity
    · calc |v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3|
          = 0 := by simp [h0, h1, h3]
        _ ≤ (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by positivity
    · calc |v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3|
          = |v 2 * v 3| := by simp [h0, h1]
        _ ≤ (v 2 ^ 2 + v 3 ^ 2) / 2 := abs_mul_le_half_sum_sq (v 2) (v 3)
        _ = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by simp [h0, h1]
    · calc |v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3|
          = 0 := by simp [h0, h2, h3]
        _ ≤ (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by positivity
    · calc |v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3|
          = |v 1 * v 3| := by simp [h0, h2]
        _ ≤ (v 1 ^ 2 + v 3 ^ 2) / 2 := abs_mul_le_half_sum_sq (v 1) (v 3)
        _ = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by simp [h0, h2]
    · calc |v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3|
          = |v 1 * v 2| := by simp [h0, h3]
        _ ≤ (v 1 ^ 2 + v 2 ^ 2) / 2 := abs_mul_le_half_sum_sq (v 1) (v 2)
        _ = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by simp [h0, h3]
    · exact absurd (not_three_ne_zero_of_supportCard_le_two hv (by decide) (by decide) (by decide)
        h1 h2 h3) id
    · calc |v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3|
          = 0 := by simp [h1, h2, h3]
        _ ≤ (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by positivity
    · calc |v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3|
          = |v 0 * v 3| := by simp [h1, h2]
        _ ≤ (v 0 ^ 2 + v 3 ^ 2) / 2 := abs_mul_le_half_sum_sq (v 0) (v 3)
        _ = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by simp [h1, h2]
    · calc |v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3|
          = |v 0 * v 2| := by simp [h1, h3]
        _ ≤ (v 0 ^ 2 + v 2 ^ 2) / 2 := abs_mul_le_half_sum_sq (v 0) (v 2)
        _ = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by simp [h1, h3]
    · exact absurd (not_three_ne_zero_of_supportCard_le_two hv (by decide) (by decide) (by decide)
        h0 h2 h3) id
    · calc |v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3|
          = |v 0 * v 1| := by simp [h2, h3]
        _ ≤ (v 0 ^ 2 + v 1 ^ 2) / 2 := abs_mul_le_half_sum_sq (v 0) (v 1)
        _ = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 := by simp [h2, h3]
    · exact absurd (not_three_ne_zero_of_supportCard_le_two hv (by decide) (by decide) (by decide)
        h0 h1 h3) id
    · exact absurd (not_three_ne_zero_of_supportCard_le_two hv (by decide) (by decide) (by decide)
        h0 h1 h2) id
    · exact absurd (not_three_ne_zero_of_supportCard_le_two hv (by decide) (by decide) (by decide)
        h0 h1 h2) id
  have ⟨hlo, hhi⟩ := abs_le.mp hcross
  constructor <;> linarith

/-- Exact `ℓ₀` recovery witness on compressive `hadamardFrame` despite nontrivial kernel. -/
theorem exact_l0_hadamardFrame_witness {x' : Fin 4 → ℝ}
    (hW : hadamardFrame *ᵥ x' = hadamardFrame *ᵥ ![2, 0, 0, 0])
    (hx' : supportCard x' ≤ 1) : x' = ![2, 0, 0, 0] := by
  have hsupp : supportCard (![2, 0, 0, 0] : Fin 4 → ℝ) ≤ 1 :=
    supportCard_le_one_of_eq_zero 0 fun j hj => by
      match j with
      | ⟨0, _⟩ => exact (hj rfl).elim
      | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  exact eq_of_isRIP_l0 isRIP_hadamardFrame (by norm_num) hsupp hx' hW

/-- Exact `ℓ₁` recovery witness on compressive `hadamardFrame` (`1 / 3 < 1 / (1 + √2)`). -/
theorem exact_l1_hadamardFrame_witness {x' : Fin 4 → ℝ}
    (hW : hadamardFrame *ᵥ x' = hadamardFrame *ᵥ ![2, 0, 0, 0])
    (hl1 : l1Norm x' ≤ l1Norm (![2, 0, 0, 0] : Fin 4 → ℝ)) : x' = ![2, 0, 0, 0] := by
  have hsupp : supportCard (![2, 0, 0, 0] : Fin 4 → ℝ) ≤ 1 :=
    supportCard_le_one_of_eq_zero 0 fun j hj => by
      match j with
      | ⟨0, _⟩ => exact (hj rfl).elim
      | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  exact eq_of_isRIP_l1 isRIP_hadamardFrame one_third_lt_threshold hsupp hW hl1

/-- Stable `ℓ₁` recovery (both `ℓ₁` and `ℓ₂` bounds) on `hadamardFrame` for nearly `1`-sparse
`x = ![1, 1 / 4, 0, 0]` and `z = ![1, 0, 0, 0]`. -/
theorem stable_l1_hadamardFrame_witness {x' : Fin 4 → ℝ}
    (hW : hadamardFrame *ᵥ x' = hadamardFrame *ᵥ ![1, 1 / 4, 0, 0])
    (hl1 : l1Norm x' ≤ l1Norm (![1, 1 / 4, 0, 0] : Fin 4 → ℝ)) :
    l2Norm (x' - ![1, 1 / 4, 0, 0]) ≤
        (2 * (1 + (Real.sqrt 2 - 1) * (1 / 3)) / (1 - (1 + Real.sqrt 2) * (1 / 3))) *
          (l1Norm ((![1, 1 / 4, 0, 0] : Fin 4 → ℝ) - ![1, 0, 0, 0]) / Real.sqrt 1) ∧
      l1Norm (x' - ![1, 1 / 4, 0, 0]) ≤
        (2 * (1 + (Real.sqrt 2 - 1) * (1 / 3)) / (1 - (1 + Real.sqrt 2) * (1 / 3))) *
          l1Norm ((![1, 1 / 4, 0, 0] : Fin 4 → ℝ) - ![1, 0, 0, 0]) := by
  have hz : supportCard (![1, 0, 0, 0] : Fin 4 → ℝ) ≤ 1 :=
    supportCard_le_one_of_eq_zero 0 fun j hj => by
      match j with
      | ⟨0, _⟩ => exact (hj rfl).elim
      | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  refine ⟨?_, l1Norm_sub_le_of_isRIP_l1 isRIP_hadamardFrame (by norm_num)
    one_third_lt_threshold hW hl1 hz⟩
  simpa only [Nat.cast_one] using l2Norm_sub_le_of_isRIP_l1 (by omega : 0 < 1)
    isRIP_hadamardFrame (by norm_num) one_third_lt_threshold hW hl1 hz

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

end
