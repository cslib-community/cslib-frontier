/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness

/-!
# Correctness of Bird's matrix-level determinant recurrence

Mathlib's `Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs` defines both the matrix-level
division-free determinant recurrence `BirdDet.Spec.birdDet` [Bird2011] and the flat-array version
`BirdDet.birdDet`, while `Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness` publicly
exports only the flat-array correctness theorem `BirdDet.det_eq_birdDet`.

This module bridges the two representations via `Matrix.toArray` to expose the matrix-level
correctness theorem `Cslib.Matrix.BirdDet.spec_eq_det` over an arbitrary commutative ring.

## Main results

* `Cslib.Matrix.BirdDet.spec_eq_det`: `BirdDet.Spec.birdDet A = A.det` for every `n × n` matrix
  `A` over a commutative ring.

## References

* [R. S. Bird, *A simple division-free algorithm for computing determinants*][Bird2011]
-/

public section

namespace Cslib.Matrix.BirdDet

private theorem sumFrom_eq_sum_filter {R : Type*} [CommRing R] (n : ℕ) (f : ℕ → R) (lo : ℕ) :
    BirdDet.sumFrom n lo f = ∑ k : Fin n with lo ≤ k.val, f k.val := by
  induction lo using BirdDet.sumFrom_induct n with
  | step lo hlo ih =>
    have hset : Finset.univ.filter (fun k : Fin n => lo ≤ k.val) =
        insert ⟨lo, hlo⟩ (Finset.univ.filter (fun k : Fin n => lo + 1 ≤ k.val)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [BirdDet.sumFrom_step n lo f hlo, ih, hset, Finset.sum_insert]
    simp
  | stop lo hlo =>
    have hempty : Finset.univ.filter (fun k : Fin n => lo ≤ k.val) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [BirdDet.sumFrom_stop n lo f hlo, hempty, Finset.sum_empty]

private theorem sumFrom_eq_sum_Ioi {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (f : ℕ → R) :
    BirdDet.sumFrom n (i.val + 1) f = ∑ k ∈ Finset.Ioi i, f k.val := by
  rw [sumFrom_eq_sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def]
  omega

private theorem get_toArray {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    BirdDet.get n A.toArray i.val j.val = A i j := by
  have h : Matrix.ofArray A.toArray A.size_toArray i j = A i j := by
    rw [Matrix.ofArray_toArray]
  rw [Matrix.ofArray_eq_of_getD] at h
  simpa only [Matrix.of_apply, ← BirdDet.get_eq] using h

private theorem iterate_stepEntry_toArray {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (t : ℕ) (i j : Fin n) :
    (BirdDet.stepEntry n A.toArray)^[t] (BirdDet.get n A.toArray) i.val j.val =
      (BirdDet.Spec.stepEntry A)^[t] A i j := by
  induction t generalizing i j with
  | zero => exact get_toArray A i j
  | succ t ih =>
    simp_rw [Function.iterate_succ_apply', BirdDet.stepEntry_eq, BirdDet.Spec.stepEntry_eq,
      Matrix.of_apply, sumFrom_eq_sum_Ioi, ih, get_toArray]

/-- Bird's division-free matrix recurrence `BirdDet.Spec.birdDet` computes `Matrix.det` over any
commutative ring. -/
theorem spec_eq_det {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    BirdDet.Spec.birdDet A = A.det := by
  have hdet : A.det = BirdDet.birdDet n A.toArray := by
    simpa only [Matrix.ofArray_toArray] using BirdDet.det_eq_birdDet A.toArray A.size_toArray
  rw [hdet]
  cases n with
  | zero => rw [BirdDet.Spec.birdDetSpec_zero, BirdDet.birdDet_zero]
  | succ k =>
    rw [BirdDet.Spec.birdDetSpec_succ, BirdDet.birdDet_succ]
    exact congrArg ((-1 : R) ^ k * ·) (iterate_stepEntry_toArray A k 0 0).symm

end Cslib.Matrix.BirdDet
