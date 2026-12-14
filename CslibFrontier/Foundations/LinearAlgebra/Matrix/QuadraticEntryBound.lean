/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, entrywise bounds for quadratic forms on matrix spaces)

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Entrywise bounds for quadratic forms on matrix spaces

For a real matrix `v : Matrix ι κ ℝ`, flattened to `Function.uncurry v : ι × κ → ℝ`, and a matrix
`E` indexed by `ι × κ`, an entrywise bound `|E p q| ≤ M` controls the quadratic form
`vᵀ E v` by `(|ι| * |κ|) * M` times the squared Frobenius norm `tr(vᵀ v)`.

## Main results

* `Matrix.trace_transpose_mul_self_eq_sum_sq`: `tr(xᵀ x)` is the sum of the squared entries of `x`.
* `Matrix.abs_quad_le_of_abs_entry`: if `|E p q| ≤ M` for all `p, q`, then
  `|vᵀ E v| ≤ (|ι| * |κ|) * M * tr(vᵀ v)`.
-/

public section

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The trace of `xᵀ * x` is the sum of the squared entries of `x`. -/
theorem trace_transpose_mul_self_eq_sum_sq {R : Type*} [Semiring R] (x : Matrix ι κ R) :
    (xᵀ * x).trace = ∑ p : ι × κ, Function.uncurry x p ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, sq]
  exact Finset.sum_comm

/-- Entry-bound to quadratic-form bound via Cauchy–Schwarz: if `|E p q| ≤ M` for all `p, q`, then
`|vᵀ E v| ≤ (|ι| * |κ|) * M * tr(vᵀ v)`. -/
theorem abs_quad_le_of_abs_entry {E : Matrix (ι × κ) (ι × κ) ℝ} {M : ℝ}
    (hE : ∀ p q, |E p q| ≤ M) (v : Matrix ι κ ℝ) :
    |Function.uncurry v ⬝ᵥ E *ᵥ Function.uncurry v| ≤
      (Fintype.card ι * Fintype.card κ : ℝ) * M * (vᵀ * v).trace := by
  by_cases hemp : IsEmpty (ι × κ)
  · simp only [dotProduct, Matrix.trace, Matrix.diag_apply, Finset.univ_eq_empty,
      Finset.sum_empty, abs_zero]
    have hcard : Fintype.card ι * Fintype.card κ = 0 := by
      rw [← Fintype.card_prod]
      exact Fintype.card_eq_zero
    simp only [← Nat.cast_mul, hcard, Nat.cast_zero, zero_mul, le_refl]
  · obtain ⟨p₀⟩ := not_isEmpty_iff.mp hemp
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hE p₀ p₀)
    have hsum : Function.uncurry v ⬝ᵥ E *ᵥ Function.uncurry v =
        ∑ p : ι × κ, ∑ q : ι × κ, Function.uncurry v p * E p q * Function.uncurry v q := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    have hstep1 : |Function.uncurry v ⬝ᵥ E *ᵥ Function.uncurry v| ≤
        M * (∑ p : ι × κ, |Function.uncurry v p|) ^ 2 := by
      rw [hsum, sq, Finset.sum_mul, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [abs_mul, abs_mul]
      calc |Function.uncurry v p| * |E p q| * |Function.uncurry v q|
          ≤ |Function.uncurry v p| * M * |Function.uncurry v q| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hE p q) (abs_nonneg _)) (abs_nonneg _)
        _ = M * (|Function.uncurry v p| * |Function.uncurry v q|) := by ring
    have hcs : (∑ p : ι × κ, |Function.uncurry v p|) ^ 2 ≤
        (Fintype.card ι * Fintype.card κ : ℝ) * (vᵀ * v).trace := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × κ))
        (fun _ => (1 : ℝ)) (fun p => |Function.uncurry v p|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_prod, Nat.cast_mul, sq_abs] at h
      rwa [trace_transpose_mul_self_eq_sum_sq]
    calc |Function.uncurry v ⬝ᵥ E *ᵥ Function.uncurry v|
        ≤ M * (∑ p : ι × κ, |Function.uncurry v p|) ^ 2 := hstep1
      _ ≤ M * ((Fintype.card ι * Fintype.card κ : ℝ) * (vᵀ * v).trace) :=
          mul_le_mul_of_nonneg_left hcs hM0
      _ = (Fintype.card ι * Fintype.card κ : ℝ) * M * (vᵀ * v).trace := by ring

end Matrix
