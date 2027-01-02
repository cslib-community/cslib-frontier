/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate (Mathlib, `Mathlib/LinearAlgebra/Matrix/Laplacian.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.Order.BigOperators.Group.Finset -- shake: keep
import Mathlib.LinearAlgebra.Matrix.Notation -- shake: keep
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Energy and kernel of a weighted Laplacian

For a symmetric real weight matrix, the quadratic form of `Matrix.laplacian` is half the sum
of the weighted squared differences over ordered pairs. With nonnegative weights, a potential
is in the kernel exactly when it agrees at the two ends of every positive-weight edge.
Diagonal weights are allowed: a loop contributes zero to the Laplacian and to the energy.

## Main results

* `Cslib.ForMathlib.Matrix.dotProduct_mulVec_laplacian`: the weighted energy identity.
* `Cslib.ForMathlib.Matrix.laplacian_mulVec_eq_zero_iff_forall_pos`: the kernel characterization.
-/

public section

open Matrix

namespace Cslib.ForMathlib.Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Laplacian at a vertex sums the outgoing weights times the corresponding potential
differences. This formula does not require symmetry. -/
theorem laplacian_mulVec_apply_eq_sum {R : Type*} [Ring R]
    (A : Matrix V V R) (φ : V → R) (x : V) :
    (A.laplacian *ᵥ φ) x = ∑ y, A x y * (φ x - φ y) := by
  simp only [mulVec, dotProduct, laplacian_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Fintype.sum_ite_eq, Finset.sum_mul, mul_sub]

/-- The currents produced by a symmetric weight matrix sum to zero. -/
theorem sum_laplacian_mulVec_eq_zero {R : Type*} [Ring R] {A : Matrix V V R}
    (hA : A.IsSymm) (φ : V → R) : ∑ x, (A.laplacian *ᵥ φ) x = 0 := by
  have hcol (y : V) : ∑ x, A.laplacian x y = 0 :=
    sum_laplacian_apply_eq_zero_of_balanced A y (Finset.sum_congr rfl fun x _ ↦ hA.apply x y)
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]

/-- The quadratic form of a symmetric weight matrix's Laplacian is half the sum of its weighted
squared potential differences over ordered pairs. The weights need not be nonnegative. -/
theorem dotProduct_mulVec_laplacian {A : Matrix V V ℝ} (hA : A.IsSymm) (φ : V → ℝ) :
    φ ⬝ᵥ (A.laplacian *ᵥ φ) = (∑ x, ∑ y, A x y * (φ x - φ y) ^ 2) / 2 := by
  have hswap : (∑ x, ∑ y, φ x * (A x y * (φ x - φ y))) =
      ∑ x, ∑ y, φ y * (A x y * (φ y - φ x)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hA.apply x y]
  simp only [dotProduct, laplacian_mulVec_apply_eq_sum, Finset.mul_sum]
  calc
    _ = ((∑ x, ∑ y, φ x * (A x y * (φ x - φ y))) +
        (∑ x, ∑ y, φ y * (A x y * (φ y - φ x)))) / 2 := by
      rw [← hswap, add_self_div_two]
    _ = _ := by
      simp only [← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- For a symmetric, entrywise nonnegative weight matrix, a potential has zero Laplacian
exactly when it agrees at the two ends of every positive-weight edge. Equality then propagates
along any chain of such edges. -/
theorem laplacian_mulVec_eq_zero_iff_forall_pos {A : Matrix V V ℝ} (hA : A.IsSymm)
    (h_nonneg : ∀ x y, 0 ≤ A x y) (φ : V → ℝ) :
    A.laplacian *ᵥ φ = 0 ↔ ∀ x y, 0 < A x y → φ x = φ y := by
  constructor
  · intro h x y hxy
    have henergy := dotProduct_mulVec_laplacian hA φ
    rw [h, dotProduct_zero] at henergy
    have hsum := (div_eq_zero_iff.mp henergy.symm).resolve_right two_ne_zero
    have h_nonneg_term (i j : V) : 0 ≤ A i j * (φ i - φ j) ^ 2 :=
      mul_nonneg (h_nonneg i j) (sq_nonneg _)
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ h_nonneg_term i j).mp hsum x (Finset.mem_univ x)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h_nonneg_term x j).mp
      hrow y (Finset.mem_univ y)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hxy.ne'))
  · intro h
    funext x
    rw [laplacian_mulVec_apply_eq_sum, Pi.zero_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rcases eq_or_lt_of_le (h_nonneg x y) with hzero | hpos
    · rw [← hzero, zero_mul]
    · rw [h x y hpos, sub_self, mul_zero]

private example : (!![(7 : ℝ), 0; 0, 0]).laplacian = 0 := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    norm_num [Matrix.laplacian_apply, Fin.sum_univ_two]

private example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 2, 0; 2, 0, 3; 0, 3, 0]
    let φ : Fin 3 → ℝ := ![0, 1, 3]
    φ ⬝ᵥ (A.laplacian *ᵥ φ) = 14 := by
  intro A φ
  have hA : A.IsSymm := by
    refine Matrix.IsSymm.ext fun x y ↦ ?_
    fin_cases x <;> fin_cases y <;> rfl
  rw [dotProduct_mulVec_laplacian hA]
  norm_num [A, φ, Fin.sum_univ_three]

end Cslib.ForMathlib.Matrix
