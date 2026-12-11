/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic

/-!
# Tensor powers of Sylvester–Hadamard matrices

This module defines the `d`-fold Kronecker power `Cslib.BitString.tensorHadamard R d t` of
`Matrix.sylvesterHadamard R t` over any commutative ring `R`, indexed by `Fin ((2 ^ t) ^ d)` via
`finFunctionFinEquiv.symm`, and proves its entrywise `±1` property and orthogonality / involution
identities.

## Main definitions

* `Cslib.BitString.tensorHadamard`: the `d`-fold Kronecker power of `Matrix.sylvesterHadamard R t`
  indexed by `Fin ((2 ^ t) ^ d)` via `finFunctionFinEquiv.symm`.

## Main results

* `Cslib.BitString.tensorHadamard_apply_eq_one_or_neg_one`: every entry is `1` or `-1`.
* `Cslib.BitString.tensorHadamard_mul_self`: `H * H = ((2 ^ t) ^ d : R) • 1`.
* `Cslib.BitString.tensorHadamard_mulVec_mulVec`: `H.mulVec (H.mulVec v) = ((2 ^ t) ^ d : R) • v`.
-/

public section

open scoped Matrix

namespace Cslib.BitString

/-- The `d`-fold Kronecker power `H_M = (Matrix.sylvesterHadamard R t)^{\otimes d}` of order
`M = (2 ^ t) ^ d`, indexed by `Fin ((2 ^ t) ^ d)` via `finFunctionFinEquiv.symm`. -/
def tensorHadamard (R : Type*) [CommRing R] (d t : ℕ) :
    Matrix (Fin ((2 ^ t) ^ d)) (Fin ((2 ^ t) ^ d)) R :=
  Matrix.of fun a b =>
    ∏ s : Fin d,
      Matrix.sylvesterHadamard R t (finFunctionFinEquiv.symm a s)
        (finFunctionFinEquiv.symm b s)

/-- Entrywise formula for `tensorHadamard R d t`. -/
@[simp]
theorem tensorHadamard_apply (R : Type*) [CommRing R] (d t : ℕ) (a b : Fin ((2 ^ t) ^ d)) :
    tensorHadamard R d t a b =
      ∏ s : Fin d,
        Matrix.sylvesterHadamard R t (finFunctionFinEquiv.symm a s)
          (finFunctionFinEquiv.symm b s) := by
  rfl

/-- Every entry of `tensorHadamard R d t` is `1` or `-1`. -/
theorem tensorHadamard_apply_eq_one_or_neg_one (R : Type*) [CommRing R] (d t : ℕ)
    (a b : Fin ((2 ^ t) ^ d)) :
    tensorHadamard R d t a b = 1 ∨ tensorHadamard R d t a b = -1 := by
  rw [tensorHadamard_apply]
  refine Finset.prod_induction _ (fun x : R => x = 1 ∨ x = -1)
    (fun _ _ hx hy => by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp)
    (Or.inl rfl) fun s _ => Matrix.sylvesterHadamard_apply_eq_one_or_neg_one R t _ _

/-- `tensorHadamard R d t` squares to `((2 ^ t) ^ d : R) • 1`. -/
theorem tensorHadamard_mul_self (R : Type*) [CommRing R] (d t : ℕ) :
    tensorHadamard R d t * tensorHadamard R d t =
      (((2 ^ t) ^ d : ℕ) : R) • (1 : Matrix (Fin ((2 ^ t) ^ d)) (Fin ((2 ^ t) ^ d)) R) := by
  have h1D : Matrix.sylvesterHadamard R t * Matrix.sylvesterHadamard R t =
      ((2 ^ t : ℕ) : R) • (1 : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) R) := by
    let _ : StarRing R := starRingOfComm
    let _ : TrivialStar R := ⟨fun _ => rfl⟩
    have hH := (Matrix.isHadamard_sylvesterHadamard R t).conjTranspose_mul
    have hconj : (Matrix.sylvesterHadamard R t)ᴴ = Matrix.sylvesterHadamard R t := by
      ext i j
      rw [Matrix.conjTranspose_apply, star_trivial]
      exact (congr_fun₂ (Matrix.transpose_sylvesterHadamard R t) j i).symm
    simpa only [hconj, Fintype.card_fin] using hH
  have hdef : tensorHadamard R d t =
      (Cslib.Tensor.piKronecker fun _ : Fin d => Matrix.sylvesterHadamard R t).submatrix
        finFunctionFinEquiv.symm finFunctionFinEquiv.symm :=
    rfl
  rw [hdef, Matrix.submatrix_mul_equiv _ _ _ finFunctionFinEquiv.symm _,
    Cslib.Tensor.piKronecker_mul, h1D]
  have hpi :
      (Cslib.Tensor.piKronecker fun _ : Fin d =>
          ((2 ^ t : ℕ) : R) • (1 : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) R)) =
        (((2 ^ t) ^ d : ℕ) : R) •
          (1 : Matrix (Fin d → Fin (2 ^ t)) (Fin d → Fin (2 ^ t)) R) := by
    rw [← Cslib.Tensor.piKronecker_one]
    ext a b
    simp only [Cslib.Tensor.piKronecker_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  rw [hpi]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]

/-- Applying `tensorHadamard R d t` twice scales any vector by `(2 ^ t) ^ d`. -/
theorem tensorHadamard_mulVec_mulVec (R : Type*) [CommRing R] (d t : ℕ)
    (v : Fin ((2 ^ t) ^ d) → R) :
    (tensorHadamard R d t).mulVec ((tensorHadamard R d t).mulVec v) =
      (((2 ^ t) ^ d : ℕ) : R) • v := by
  rw [Matrix.mulVec_mulVec, tensorHadamard_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec]

end Cslib.BitString
