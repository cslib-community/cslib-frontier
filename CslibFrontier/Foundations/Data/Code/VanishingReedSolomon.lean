/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange

/-!
# Vanishing Reed–Solomon codes

A vanishing Reed–Solomon code is obtained from an ordinary Reed–Solomon code by
multiplying its coordinates by the value of the nodal polynomial of the vanishing
set. The quotient degree bound decreases by the number of prescribed roots.
The evaluation points need not contain the prescribed roots.

## Main definitions

* `Cslib.Code.vanishingReedSolomon`: the coordinatewise nodal image of a Reed–Solomon code.

## Main results

* `Cslib.Code.mem_vanishingReedSolomon_iff_quotient`: a member has a Reed–Solomon
  quotient word whose coordinatewise nodal product recovers it.
* `Cslib.Code.mem_vanishingReedSolomon`: the code consists exactly of evaluations
  of polynomials of degree below the original bound that vanish at the prescribed roots.

## References

* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008],
  Definition 3.11 and the algebraic step in §4.1.
-/

public section

namespace Cslib.Code

open Polynomial

variable {F ι : Type*} [Field F]

/-- The image of the Reed–Solomon code under coordinatewise multiplication by the
nodal polynomial evaluated at `α`. The degree bound `k` is exclusive. -/
noncomputable def vanishingReedSolomon (α : ι → F) (H : Finset F) (k : ℕ) :
    Submodule F (ι → F) :=
  (reedSolomon α (k - H.card)).map
    (LinearMap.pi fun i => (Lagrange.nodal H id).eval (α i) • LinearMap.proj i)

/-- A vanishing codeword is the coordinatewise nodal product of a Reed–Solomon quotient word. -/
theorem mem_vanishingReedSolomon_iff_quotient {α : ι → F} {H : Finset F} {k : ℕ} {w : ι → F} :
    w ∈ vanishingReedSolomon α H k ↔
      ∃ v ∈ reedSolomon α (k - H.card), (fun i => (Lagrange.nodal H id).eval (α i) * v i) = w := by
  rw [vanishingReedSolomon, Submodule.mem_map]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  have hv : (LinearMap.pi fun i => (Lagrange.nodal H id).eval (α i) •
      (LinearMap.proj i : (ι → F) →ₗ[F] F)) v =
      fun i => (Lagrange.nodal H id).eval (α i) * v i := by
    funext i
    simp [LinearMap.pi_apply, smul_eq_mul]
  rw [hv]

/-- A word is in the vanishing code exactly when it evaluates a polynomial of
degree less than `k` that vanishes at every point of `H`, as in [BenSassonSudan2008],
Definition 3.11, with an exclusive degree bound. -/
theorem mem_vanishingReedSolomon {α : ι → F} {H : Finset F} {k : ℕ} {w : ι → F} :
    w ∈ vanishingReedSolomon α H k ↔
      ∃ p : F[X], p.degree < k ∧ (∀ h ∈ H, p.eval h = 0) ∧ (fun i => p.eval (α i)) = w := by
  have hroots : (H : Set F).Pairwise fun i j => IsUnit (id i - id j) :=
    fun _ _ _ _ hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hij)
  have hdegree (q : F[X]) :
      ((Lagrange.nodal H id) * q).degree < k ↔ q.degree < k - H.card := by
    by_cases hq : q = 0
    · simp [hq]
    rw [degree_mul, Lagrange.degree_nodal, degree_eq_natDegree hq]
    simp only [Nat.cast_withBot, ← WithBot.coe_add, WithBot.coe_lt_coe]
    omega
  rw [mem_vanishingReedSolomon_iff_quotient]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨q, hq, rfl⟩ := mem_reedSolomon.mp hv
    refine ⟨Lagrange.nodal H id * q, (hdegree q).mpr hq,
      (Lagrange.nodal_dvd_iff_eval_eq_zero hroots).mp (dvd_mul_right _ _), ?_⟩
    funext i
    simp
  · rintro ⟨p, hp, hzero, rfl⟩
    obtain ⟨q, rfl⟩ := (Lagrange.nodal_dvd_iff_eval_eq_zero hroots).mpr hzero
    refine ⟨fun i => q.eval (α i), mem_reedSolomon.mpr ⟨q, (hdegree q).mp hp, rfl⟩, ?_⟩
    funext i
    simp

end Cslib.Code
