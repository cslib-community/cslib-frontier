/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.FieldTheory.Finite.FiniteType
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Rat
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Tactic.NormNum

/-!
# Strict client tests for `Cslib.FieldTheory.FiniteType`

Plain `import` client (zero `import all`) exercising all three public theorems of
`CslibFrontier.Foundations.FieldTheory.Finite.FiniteType`:

1. `finite_of_intCast_finiteType` on `ZMod 2`, `ZMod 5`, and `ULift.{1} (ZMod 5)` (verifying
   universe polymorphism at `u = 1`).
2. `finiteType_int_subring_closure_finset` on concrete finite generator sets in `ℤ`, `ℚ`, and
   `ULift.{1} ℚ`.
3. `exists_finiteField_ringHom_subring_closure` on `α = 1 / 2` and `β = 3 / 4` inside
   `ℤ[1 / 2] ⊆ ℚ` (checking nontrivial consequences such as `(2 : F) ≠ 0` and `(3 : F) ≠ 0`),
   as well as a `Type 1` witness in `ULift.{1} ℚ`.
4. Verification that no global `IsJacobsonRing ℤ` instance is leaked publicly, and `#print axioms`
   audits confirming standard Lean axioms only.
-/

namespace CslibFrontierTests.Foundations.FieldTheory.Finite.FiniteType

open Cslib.FieldTheory.FiniteType

/-! ### 1. `finite_of_intCast_finiteType` concrete & universe-polymorphic witnesses -/

example : Finite (ZMod 2) :=
  finite_of_intCast_finiteType (ZMod 2)
    (RingHom.FiniteType.of_surjective _ fun y => ZMod.intCast_surjective y)

example : Finite (ZMod 5) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact finite_of_intCast_finiteType (ZMod 5)
    (RingHom.FiniteType.of_surjective _ fun y => ZMod.intCast_surjective y)

example : Finite (ULift.{1} (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hsurj : Function.Surjective (Int.castRingHom (ULift.{1} (ZMod 5))) := by
    intro ⟨y⟩
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨n, rfl⟩
  exact finite_of_intCast_finiteType (ULift.{1} (ZMod 5))
    (RingHom.FiniteType.of_surjective _ hsurj)

/-! ### 2. `finiteType_int_subring_closure_finset` concrete witnesses -/

example :
    let S : Finset ℤ := {2, -3}
    Algebra.FiniteType ℤ (Subring.closure (S : Set ℤ)) :=
  finiteType_int_subring_closure_finset {2, -3}

example :
    let S : Finset ℚ := {(1 / 2 : ℚ)}
    Algebra.FiniteType ℤ (Subring.closure (S : Set ℚ)) :=
  finiteType_int_subring_closure_finset {(1 / 2 : ℚ)}

example :
    let S : Finset (ULift.{1} ℚ) := {ULift.up (1 / 2 : ℚ)}
    Algebra.FiniteType ℤ (Subring.closure (S : Set (ULift.{1} ℚ))) :=
  finiteType_int_subring_closure_finset {ULift.up (1 / 2 : ℚ)}

/-! ### 3. `exists_finiteField_ringHom_subring_closure` concrete witnesses -/

example :
    let S : Finset ℚ := {(1 / 2 : ℚ)}
    let α : Subring.closure (S : Set ℚ) :=
      ⟨(1 / 2 : ℚ), Subring.subset_closure (by simp [S])⟩
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (π : Subring.closure (S : Set ℚ) →+* F),
      π α ≠ 0 ∧ (2 : F) ≠ 0 := by
  intro S α
  have hα : α ≠ 0 := by
    intro h0
    have hval : (1 / 2 : ℚ) = 0 := congrArg Subtype.val h0
    norm_num at hval
  obtain ⟨F, _, _, π, hπ⟩ := exists_finiteField_ringHom_subring_closure S hα
  have h2mul : (2 : Subring.closure (S : Set ℚ)) * α = 1 := by
    apply Subtype.ext
    change (2 : ℚ) * (1 / 2) = 1
    norm_num
  have h2 : (2 : F) ≠ 0 := by
    intro h20
    have h1 : (1 : F) = 0 := by
      calc (1 : F) = π ((2 : Subring.closure (S : Set ℚ)) * α) := by rw [h2mul, map_one]
        _ = (2 : F) * π α := by rw [map_mul, map_ofNat]
        _ = 0 := by rw [h20, zero_mul]
    exact one_ne_zero h1
  exact ⟨F, inferInstance, inferInstance, π, hπ, h2⟩

example :
    let S : Finset ℚ := {(1 / 2 : ℚ)}
    have hhalf : (1 / 2 : ℚ) ∈ Subring.closure (S : Set ℚ) :=
      Subring.subset_closure (by simp [S])
    have h34 : (3 / 4 : ℚ) ∈ Subring.closure (S : Set ℚ) := by
      have hsq : (1 / 2 : ℚ) * (1 / 2 : ℚ) ∈ Subring.closure (S : Set ℚ) :=
        Subring.mul_mem _ hhalf hhalf
      have h3 : (3 : ℚ) * ((1 / 2 : ℚ) * (1 / 2 : ℚ)) ∈ Subring.closure (S : Set ℚ) :=
        Subring.mul_mem _ (natCast_mem _ 3) hsq
      convert h3 using 1
      norm_num
    let β : Subring.closure (S : Set ℚ) := ⟨(3 / 4 : ℚ), h34⟩
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (π : Subring.closure (S : Set ℚ) →+* F),
      π β ≠ 0 ∧ (3 : F) ≠ 0 := by
  intro S hhalf h34 β
  have hβ : β ≠ 0 := by
    intro h0
    have hval : (3 / 4 : ℚ) = 0 := congrArg Subtype.val h0
    norm_num at hval
  obtain ⟨F, _, _, π, hπ⟩ := exists_finiteField_ringHom_subring_closure S hβ
  have h4β : (4 : Subring.closure (S : Set ℚ)) * β = 3 := by
    apply Subtype.ext
    change (4 : ℚ) * (3 / 4) = 3
    norm_num
  have h3 : (3 : F) ≠ 0 := by
    intro h30
    have h4 : (4 : F) ≠ 0 := by
      intro h40
      have hhalfEq : (2 : Subring.closure (S : Set ℚ)) * ⟨1 / 2, hhalf⟩ = 1 := by
        apply Subtype.ext
        change (2 : ℚ) * (1 / 2) = 1
        norm_num
      have h20 : (2 : F) = 0 := by
        have hsq : (2 : F) * (2 : F) = 0 := by
          have : (2 : F) * (2 : F) = (4 : F) := by norm_num
          rw [this, h40]
        exact mul_self_eq_zero.mp hsq
      have h10 : (1 : F) = 0 := by
        calc (1 : F) = π ((2 : Subring.closure (S : Set ℚ)) * ⟨1 / 2, hhalf⟩) := by
              rw [hhalfEq, map_one]
          _ = (2 : F) * π ⟨1 / 2, hhalf⟩ := by rw [map_mul, map_ofNat]
          _ = 0 := by rw [h20, zero_mul]
      exact one_ne_zero h10
    have hprod : (4 : F) * π β = 0 := by
      calc (4 : F) * π β = π ((4 : Subring.closure (S : Set ℚ)) * β) := by
            rw [map_mul, map_ofNat]
        _ = π 3 := by rw [h4β]
        _ = (3 : F) := map_ofNat π 3
        _ = 0 := h30
    exact (mul_ne_zero h4 hπ) hprod
  exact ⟨F, inferInstance, inferInstance, π, hπ, h3⟩

example :
    let S : Finset (ULift.{1} ℚ) := {ULift.up (1 / 2 : ℚ)}
    let α : Subring.closure (S : Set (ULift.{1} ℚ)) :=
      ⟨ULift.up (1 / 2 : ℚ), Subring.subset_closure (by simp [S])⟩
    ∃ (F : Type 1) (_ : Field F) (_ : Fintype F)
      (π : Subring.closure (S : Set (ULift.{1} ℚ)) →+* F), π α ≠ 0 := by
  intro S α
  have hα : α ≠ 0 := by
    intro h0
    have hval : (1 / 2 : ℚ) = 0 := congrArg (fun x => x.val.down) h0
    norm_num at hval
  exact exists_finiteField_ringHom_subring_closure S hα

/-! ### 4. No leaked global `IsJacobsonRing ℤ` instance -/

example : True := by
  fail_if_success
    have : IsJacobsonRing ℤ := inferInstance
  trivial

/-! ### 5. Axiom audits -/

/--
info: 'Cslib.FieldTheory.FiniteType.finite_of_intCast_finiteType' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finite_of_intCast_finiteType

/--
info: 'Cslib.FieldTheory.FiniteType.finiteType_int_subring_closure_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finiteType_int_subring_closure_finset

/--
info: 'Cslib.FieldTheory.FiniteType.exists_finiteField_ringHom_subring_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_finiteField_ringHom_subring_closure

end CslibFrontierTests.Foundations.FieldTheory.Finite.FiniteType
