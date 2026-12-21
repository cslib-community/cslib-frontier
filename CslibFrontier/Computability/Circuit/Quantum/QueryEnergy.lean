/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Basic

/-!
# Energy bounds for families of operators

A sum of squared norms bounds the combined effect of a family of operations on a state.
`Cslib.Quantum.sum_norm_sq_place_sub_kronecker_le` lifts such a bound on gate differences
to a larger register, with an arbitrary finite reference system.

## Main definitions

* `Cslib.Quantum.SumSqBound` bounds the sum of squared output norms of a family of operators.

## Main results

* `Cslib.Quantum.SumSqBound.kronecker_one` and `Cslib.Quantum.SumSqBound.submatrix` preserve
  the bound under extension by the identity and reindexing by an equivalence.
* `Cslib.Quantum.sum_norm_sq_place_sub_kronecker_le` lifts a gate-difference bound to selected
  wires with an untouched reference.
-/

public section

namespace Cslib.Quantum

open Matrix Finset Function
open scoped Kronecker

local notation "Op " n:max => Matrix (Fin n → Bool) (Fin n → Bool) ℂ

/-- A family of operators `A n` whose outputs on every vector `v` have total squared norm at most
`c² ‖v‖²`. -/
@[expose] def SumSqBound {N ι : Type*} [Fintype N] [Fintype ι] [DecidableEq ι]
    (A : N → Matrix ι ι ℂ)
    (c : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℂ ι, ∑ n, ‖(A n).toEuclideanLin v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2

namespace SumSqBound

variable {N ι κ : Type*} [Fintype N] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The slice `φ(·, r)` of a vector on a product space. -/
private def slice {R : Type*} (φ : EuclideanSpace ℂ (ι × R)) (r : R) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => φ.ofLp (i, r)

omit [DecidableEq ι] in
private theorem norm_sq_eq_sum_slice {R : Type*} [Fintype R] (φ : EuclideanSpace ℂ (ι × R)) :
    ‖φ‖ ^ 2 = ∑ r, ‖slice φ r‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, slice]
  exact sum_comm

/-- **Tensoring with an identity preserves the bound**: decompose along the second factor. -/
theorem kronecker_one {A : N → Matrix ι ι ℂ} {c : ℝ} (h : SumSqBound A c) (R : Type*) [Fintype R]
    [DecidableEq R] : SumSqBound (fun n => A n ⊗ₖ (1 : Matrix R R ℂ)) c := by
  intro φ
  have hslice (n : N) : slice ((A n ⊗ₖ (1 : Matrix R R ℂ)).toEuclideanLin φ) =
      fun r => (A n).toEuclideanLin (slice φ r) := by
    funext r
    ext i
    simp only [slice, Matrix.ofLp_toLpLin, mulVec, dotProduct,
      Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp only [norm_sq_eq_sum_slice ((A _ ⊗ₖ (1 : Matrix R R ℂ)).toEuclideanLin φ), hslice,
    norm_sq_eq_sum_slice φ, mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun r _ => h (slice φ r)

/-- **Reindexing along an equivalence preserves the bound.** -/
theorem submatrix {A : N → Matrix ι ι ℂ} {c : ℝ} (h : SumSqBound A c) (e : κ ≃ ι) :
    SumSqBound (fun n => (A n).submatrix e e) c := by
  intro v
  let w : EuclideanSpace ℂ ι := WithLp.toLp 2 (v.ofLp ∘ e.symm)
  have hnorm (u : ι → ℂ) : ‖(WithLp.toLp 2 (u ∘ e) : EuclideanSpace ℂ κ)‖ =
      ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ := by
    simp only [EuclideanSpace.norm_eq, Function.comp_apply]
    congr 1
    exact e.sum_comp fun i => ‖u i‖ ^ 2
  have hv : ‖v‖ = ‖w‖ := by
    simpa [w, Function.comp_def] using hnorm (v.ofLp ∘ e.symm)
  have happ (n : N) :
      ‖((A n).submatrix e e).toEuclideanLin v‖ = ‖(A n).toEuclideanLin w‖ := by
    rw [Matrix.toLpLin_apply, submatrix_mulVec_equiv, hnorm, Matrix.toLpLin_apply]
  simp only [happ, hv]
  exact h w

end SumSqBound

/-- **A gate-level bound survives placement and a reference system.** If the gates `U n` differ
from `U₀` with `∑ n, ‖(U n - U₀) v‖² ≤ c² ‖v‖²`, the same holds after placing them on the wires
`e` of a larger register, tensored with the identity on a reference system `Ref`. -/
theorem sum_norm_sq_place_sub_kronecker_le {N : Type*} [Fintype N] {k m : ℕ} {U : N → Gate k}
    {U₀ : Gate k} {c : ℝ}
    (hU : SumSqBound (fun n => (U n : Op k) - (U₀ : Op k)) c)
    (e : Fin k ↪ Fin m) (Ref : Type*) [Fintype Ref] [DecidableEq Ref] :
    ∀ φ : EuclideanSpace ℂ ((Fin m → Bool) × Ref),
      ∑ n, ‖(((place e (U n) : Op m) - (place e U₀ : Op m)) ⊗ₖ
        (1 : Matrix Ref Ref ℂ)).toEuclideanLin φ‖ ^ 2 ≤ c ^ 2 * ‖φ‖ ^ 2 := by
  have hplace (n : N) : (place e (U n) : Op m) - (place e U₀ : Op m) =
      (((U n : Op k) - (U₀ : Op k)) ⊗ₖ
        (1 : Matrix ({j // ¬∃ i, e i = j} → Bool) _ ℂ)).submatrix
        (splitEquiv e) (splitEquiv e) := by
    ext y x
    simp only [place, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.sub_apply, submatrix_apply,
      kroneckerMap_apply, sub_mul]
  have h := ((hU.kronecker_one ({j // ¬∃ i, e i = j} → Bool)).submatrix
    (splitEquiv e)).kronecker_one Ref
  simp only [← hplace] at h
  exact h

end Cslib.Quantum
