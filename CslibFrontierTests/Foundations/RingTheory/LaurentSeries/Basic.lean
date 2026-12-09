/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of CslibFrontier.Foundations.RingTheory.LaurentSeries.Basic)

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.Basic
import Mathlib.Data.ZMod.Basic

/-! # Unit tests for `Cslib.RingTheory.LaurentSeries` -/

open Cslib.RingTheory.LaurentSeries
open scoped LaurentPolynomial LaurentSeries

namespace CslibFrontierTests.Foundations.RingTheory.LaurentSeries.Basic

-- 1. `ofLaurentPolynomial` and `coeff_ofLaurentPolynomial` over `ℚ`, `ZMod 2`, and `ℤ`.

example :
    (ofLaurentPolynomial (R := ℚ)
      (LaurentPolynomial.C 3 * LaurentPolynomial.T (-2) +
        LaurentPolynomial.C 5 * LaurentPolynomial.T 1)).coeff (-2) = 3 := by
  simp [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]

example :
    (ofLaurentPolynomial (R := ℚ)
      (LaurentPolynomial.C 3 * LaurentPolynomial.T (-2) +
        LaurentPolynomial.C 5 * LaurentPolynomial.T 1)).coeff 0 = 0 := by
  simp [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]

example :
    (ofLaurentPolynomial (R := ZMod 2)
      (LaurentPolynomial.T (-1) + 1 + LaurentPolynomial.T 2)).coeff (-1) = 1 := by
  rw [coeff_ofLaurentPolynomial, ← LaurentPolynomial.T_zero (R := ZMod 2)]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, LaurentPolynomial.T_apply]
  decide

example :
    (ofLaurentPolynomial (R := ℤ)
      (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1)).coeff 0 = 1 := by
  rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]
  simp

-- 2. `exists_laurentPolynomial_agree_lt` at negative, below-order, and positive cutoffs.

example :
    ∃ p : ℚ[T;T⁻¹],
      (ofLaurentPolynomial p).coeff (-3) = 2 ∧ (ofLaurentPolynomial p).coeff (-2) = 0 := by
  let c : ℚ⸨X⸩ := HahnSeries.single (-3) 2 + HahnSeries.single 1 7
  obtain ⟨p, hp⟩ := exists_laurentPolynomial_agree_lt c (-1)
  refine ⟨p, ?_, ?_⟩
  · rw [hp (-3) (by decide)]
    simp [c]
  · rw [hp (-2) (by decide)]
    simp [c]

example :
    ∃ p : ℚ[T;T⁻¹],
      (ofLaurentPolynomial p).coeff (-3) = 2 ∧ (ofLaurentPolynomial p).coeff 1 = 7 := by
  let c : ℚ⸨X⸩ := HahnSeries.single (-3) 2 + HahnSeries.single 1 7
  obtain ⟨p, hp⟩ := exists_laurentPolynomial_agree_lt c 2
  refine ⟨p, ?_, ?_⟩
  · rw [hp (-3) (by decide)]
    simp [c]
  · rw [hp 1 (by decide)]
    simp [c]

example :
    ∃ p : ℤ[T;T⁻¹], ∀ i < (-2 : ℤ), (ofLaurentPolynomial p).coeff i = 0 := by
  let c : ℤ⸨X⸩ := HahnSeries.single (-1) 4 + HahnSeries.single 2 (-3)
  obtain ⟨p, hp⟩ := exists_laurentPolynomial_agree_lt c (-2)
  refine ⟨p, fun i hi => ?_⟩
  rw [hp i hi]
  have h1 : i ≠ -1 := by omega
  have h2 : i ≠ 2 := by omega
  simp [c, h1, h2]

-- 3. `mapHom` definitional coefficient evaluation (`rfl`), concrete base change, and injectivity.

example (s : ℤ⸨X⸩) (i : ℤ) :
    (mapHom (Int.castRingHom ℚ) s).coeff i = ((s.coeff i : ℤ) : ℚ) :=
  rfl

example :
    (mapHom (Int.castRingHom (ZMod 2))
      (HahnSeries.single (-1) (3 : ℤ) + HahnSeries.single 2 (4 : ℤ))).coeff (-1) = 1 ∧
    (mapHom (Int.castRingHom (ZMod 2))
      (HahnSeries.single (-1) (3 : ℤ) + HahnSeries.single 2 (4 : ℤ))).coeff 2 = 0 := by
  constructor
  · rw [coeff_mapHom, HahnSeries.coeff_add, HahnSeries.coeff_single_same,
      HahnSeries.coeff_single_of_ne (by decide), add_zero]
    decide
  · rw [coeff_mapHom, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (by decide),
      HahnSeries.coeff_single_same, zero_add]
    decide

example : Function.Injective (mapHom (Int.castRingHom ℚ)) :=
  mapHom_injective Int.cast_injective

example :
    mapHom (Int.castRingHom ℚ) (HahnSeries.single (-1) (1 : ℤ)) ≠
      mapHom (Int.castRingHom ℚ) (HahnSeries.single (-1) (2 : ℤ)) := by
  intro h
  have hEq : HahnSeries.single (-1 : ℤ) (1 : ℤ) = HahnSeries.single (-1 : ℤ) (2 : ℤ) :=
    mapHom_injective Int.cast_injective h
  have hCoeff := congrArg (fun f : ℤ⸨X⸩ => f.coeff (-1)) hEq
  simp at hCoeff

-- 4. Standard-axiom verification.

/--
info: 'Cslib.RingTheory.LaurentSeries.ofLaurentPolynomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ofLaurentPolynomial

/--
info: 'Cslib.RingTheory.LaurentSeries.coeff_ofLaurentPolynomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coeff_ofLaurentPolynomial

/--
info: 'Cslib.RingTheory.LaurentSeries.exists_laurentPolynomial_agree_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_laurentPolynomial_agree_lt

/--
info: 'Cslib.RingTheory.LaurentSeries.mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mapHom

/--
info: 'Cslib.RingTheory.LaurentSeries.coeff_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coeff_mapHom

/--
info: 'Cslib.RingTheory.LaurentSeries.mapHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mapHom_injective

end CslibFrontierTests.Foundations.RingTheory.LaurentSeries.Basic
