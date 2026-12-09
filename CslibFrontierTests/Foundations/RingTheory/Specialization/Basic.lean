/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of CslibFrontier.Foundations.RingTheory.Specialization.Basic)

public import CslibFrontier.Foundations.RingTheory.Specialization.Basic
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Unit tests for `Cslib.RingTheory.Specialization` -/

open Cslib.RingTheory.Specialization

namespace CslibFrontierTests.Foundations.RingTheory.Specialization.Basic

-- 1. `exists_common_nontrivial_ring` in characteristic 0 (universe 0 and explicit universe 1).

example :
    ∃ (T : Type) (_ : CommRing T) (_ : Nontrivial T)
      (f : ℚ →+* T) (g : AlgebraicClosure ℚ →+* T),
      f (2 : ℚ) = g (2 : AlgebraicClosure ℚ) ∧ (1 : T) ≠ 0 := by
  obtain ⟨T, _, _, ⟨f⟩, ⟨g⟩⟩ := exists_common_nontrivial_ring.{0} ℚ (AlgebraicClosure ℚ) 0
  refine ⟨T, inferInstance, inferInstance, f, g, ?_, one_ne_zero⟩
  rw [map_ofNat, map_ofNat]

example :
    ∃ (T : Type 1) (_ : CommRing T) (_ : Nontrivial T)
      (f : ULift.{1} ℚ →+* T) (g : AlgebraicClosure ℚ →+* T),
      f (ULift.up (3 : ℚ)) = g (3 : AlgebraicClosure ℚ) ∧ (1 : T) ≠ 0 := by
  obtain ⟨T, _, _, ⟨f⟩, ⟨g⟩⟩ :=
    exists_common_nontrivial_ring.{1} (ULift.{1} ℚ) (AlgebraicClosure ℚ) 0
  refine ⟨T, inferInstance, inferInstance, f, g, ?_, one_ne_zero⟩
  have h3 : (ULift.up (3 : ℚ) : ULift.{1} ℚ) = (3 : ULift.{1} ℚ) := rfl
  rw [h3, map_ofNat, map_ofNat]

-- 2. `exists_common_nontrivial_ring` in characteristic 2 (universe 0 and explicit universe 1).

example :
    ∃ (T : Type) (_ : CommRing T) (_ : Nontrivial T)
      (f : ZMod 2 →+* T) (g : AlgebraicClosure (ZMod 2) →+* T),
      f 1 = g 1 ∧ f 0 + g 1 = 1 ∧ (1 : T) ≠ 0 := by
  obtain ⟨T, _, _, ⟨f⟩, ⟨g⟩⟩ :=
    exists_common_nontrivial_ring.{0} (ZMod 2) (AlgebraicClosure (ZMod 2)) 2
  exact ⟨T, inferInstance, inferInstance, f, g, by simp, by simp, one_ne_zero⟩

example :
    ∃ (T : Type 1) (_ : CommRing T) (_ : Nontrivial T)
      (f : ULift.{1} (ZMod 2) →+* T) (g : AlgebraicClosure (ZMod 2) →+* T),
      f 1 = g 1 ∧ (2 : T) = 0 ∧ (1 : T) ≠ 0 := by
  obtain ⟨T, _, _, ⟨f⟩, ⟨g⟩⟩ :=
    exists_common_nontrivial_ring.{1} (ULift.{1} (ZMod 2)) (AlgebraicClosure (ZMod 2)) 2
  refine ⟨T, inferInstance, inferInstance, f, g, by simp, ?_, one_ne_zero⟩
  have h2 : (2 : AlgebraicClosure (ZMod 2)) = 0 := by
    change ((2 : ℕ) : AlgebraicClosure (ZMod 2)) = 0
    exact CharP.cast_eq_zero (AlgebraicClosure (ZMod 2)) 2
  have h2' := congrArg g h2
  rw [map_ofNat, map_zero] at h2'
  exact h2'

-- 3. `exists_subring_hom_algClosed` on empty and nonempty finite sets in polynomial rings.

example :
    ∃ (A : Subring (Polynomial (AlgebraicClosure ℚ))) (ψ : A →+* AlgebraicClosure ℚ),
      ψ 1 = 1 := by
  obtain ⟨A, _, ⟨ψ⟩⟩ :=
    exists_subring_hom_algClosed (Polynomial.C : AlgebraicClosure ℚ →+* Polynomial _) ∅
  exact ⟨A, ψ, map_one ψ⟩

example :
    ∃ (A : Subring (Polynomial (AlgebraicClosure ℚ)))
      (hx : (Polynomial.X : Polynomial (AlgebraicClosure ℚ)) ∈ A)
      (hx2 : (Polynomial.X ^ 2 + 1 : Polynomial (AlgebraicClosure ℚ)) ∈ A)
      (ψ : A →+* AlgebraicClosure ℚ),
      ψ ⟨Polynomial.X ^ 2 + 1, hx2⟩ = ψ ⟨Polynomial.X, hx⟩ ^ 2 + 1 := by
  classical
  let K := AlgebraicClosure ℚ
  let S : Finset (Polynomial K) := {Polynomial.X, Polynomial.X ^ 2 + 1}
  obtain ⟨A, hA, ⟨ψ⟩⟩ := exists_subring_hom_algClosed (Polynomial.C : K →+* Polynomial K) S
  have hx : (Polynomial.X : Polynomial K) ∈ A :=
    hA (Finset.mem_coe.mpr (by simp [S]))
  have hx2 : (Polynomial.X ^ 2 + 1 : Polynomial K) ∈ A :=
    hA (Finset.mem_coe.mpr (by simp [S]))
  refine ⟨A, hx, hx2, ψ, ?_⟩
  have hsub :
      (⟨Polynomial.X ^ 2 + 1, hx2⟩ : A) = ⟨Polynomial.X, hx⟩ ^ 2 + 1 := by
    apply Subtype.ext
    simp
  rw [hsub, map_add, map_pow, map_one]

example :
    ∃ (A : Subring (MvPolynomial (Fin 2) (AlgebraicClosure (ZMod 2))))
      (hx0 : MvPolynomial.X (0 : Fin 2) ∈ A)
      (hx1 : MvPolynomial.X (1 : Fin 2) ∈ A)
      (hxprod : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 + MvPolynomial.X 0 ∈ A)
      (ψ : A →+* AlgebraicClosure (ZMod 2)),
      ψ ⟨MvPolynomial.X 0, hx0⟩ + ψ ⟨MvPolynomial.X 0, hx0⟩ = 0 ∧
      ψ ⟨MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0, hxprod⟩ =
        ψ ⟨MvPolynomial.X 0, hx0⟩ * (ψ ⟨MvPolynomial.X 1, hx1⟩ + 1) := by
  classical
  let K := AlgebraicClosure (ZMod 2)
  let S : Finset (MvPolynomial (Fin 2) K) :=
    {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0}
  obtain ⟨A, hA, ⟨ψ⟩⟩ := exists_subring_hom_algClosed (MvPolynomial.C : K →+* _) S
  have hx0 : MvPolynomial.X (0 : Fin 2) ∈ A :=
    hA (Finset.mem_coe.mpr (by simp [S]))
  have hx1 : MvPolynomial.X (1 : Fin 2) ∈ A :=
    hA (Finset.mem_coe.mpr (by simp [S]))
  have hxprod : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 + MvPolynomial.X 0 ∈ A :=
    hA (Finset.mem_coe.mpr (by simp [S]))
  refine ⟨A, hx0, hx1, hxprod, ψ, ?_, ?_⟩
  · rw [← two_mul]
    have h2 : (2 : K) = 0 := by
      change ((2 : ℕ) : K) = 0
      exact CharP.cast_eq_zero K 2
    rw [h2, zero_mul]
  · have hsub :
        (⟨MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0, hxprod⟩ : A) =
          ⟨MvPolynomial.X 0, hx0⟩ * (⟨MvPolynomial.X 1, hx1⟩ + 1) := by
      apply Subtype.ext
      simp [mul_add]
    rw [hsub, map_mul, map_add, map_one]

-- 4. Standard-axiom verification.

/--
info: 'Cslib.RingTheory.Specialization.exists_common_nontrivial_ring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_common_nontrivial_ring

/--
info: 'Cslib.RingTheory.Specialization.exists_subring_hom_algClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_subring_hom_algClosed

end CslibFrontierTests.Foundations.RingTheory.Specialization.Basic
