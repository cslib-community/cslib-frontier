/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean)

public import CslibFrontier.Init
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Shifted Autocorrelation of the Finite-Field Quadratic Character

This module establishes the classical shifted autocorrelation identity for Mathlib's finite-field
quadratic character `quadraticChar F` over any finite field `F` of odd characteristic
(`ringChar F ≠ 2`), strictly without `Real` (enforced by `assert_not_exists Real`):

* `sum_quadraticChar_mul_add`: `∑ x : F, quadraticChar F x * quadraticChar F (x + d) =
  (if d = 0 then (Fintype.card F : ℤ) else 0) - 1`.
* `sum_quadraticChar_sub_mul_sub`: translated form
  `∑ x : F, quadraticChar F (x - a) * quadraticChar F (x - b) =
  (if a = b then (Fintype.card F : ℤ) else 0) - 1`.
* `sum_quadraticChar_sub_left_mul_sub_left`: reflected form
  `∑ x : F, quadraticChar F (a - x) * quadraticChar F (b - x) =
  (if a = b then (Fintype.card F : ℤ) else 0) - 1`.

## Main results

* `Cslib.NumberTheory.FiniteField.sum_quadraticChar_mul_add`: shifted autocorrelation of
  `quadraticChar F`.
* `Cslib.NumberTheory.FiniteField.sum_quadraticChar_sub_mul_sub`: right-shifted autocorrelation.
* `Cslib.NumberTheory.FiniteField.sum_quadraticChar_sub_left_mul_sub_left`: left-shifted
  autocorrelation.
-/

assert_not_exists Real

public section

namespace Cslib.NumberTheory.FiniteField

open scoped BigOperators

/-- Shifted autocorrelation of the finite-field quadratic character over `ℤ`:
`∑ x : F, quadraticChar F x * quadraticChar F (x + d) = q δ_{d, 0} - 1` for every finite field `F`
of odd characteristic (`ringChar F ≠ 2`). -/
theorem sum_quadraticChar_mul_add {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (d : F) :
    ∑ x : F, quadraticChar F x * quadraticChar F (x + d) =
      (if d = 0 then (Fintype.card F : ℤ) else 0) - 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), quadraticChar_zero, zero_mul, zero_add]
  by_cases hd : d = 0
  · subst hd
    have hones : ∑ x ∈ Finset.univ.erase (0 : F), quadraticChar F x * quadraticChar F (x + 0) =
        ∑ _x ∈ Finset.univ.erase (0 : F), (1 : ℤ) :=
      Finset.sum_congr rfl fun x hx => by
        rw [add_zero, ← sq]
        exact quadraticChar_sq_one (Finset.ne_of_mem_erase hx)
    rw [hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      nsmul_eq_mul, mul_one]
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    simp only [↓reduceIte]
    omega
  · simp only [hd, ↓reduceIte, zero_sub]
    have hterm (u : F) (hu : u ∈ Finset.univ.erase (0 : F)) :
        quadraticChar F u * quadraticChar F (u + d) = quadraticChar F (1 + d * u⁻¹) := by
      have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
      have hinv : quadraticChar F u = quadraticChar F u⁻¹ := by
        rw [← MulChar.inv_apply', (quadraticChar_isQuadratic F).inv]
      rw [hinv, ← map_mul, mul_add, inv_mul_cancel₀ hu0, mul_comm u⁻¹ d]
    rw [Finset.sum_congr rfl hterm]
    have hbij : ∑ u ∈ Finset.univ.erase (0 : F), quadraticChar F (1 + d * u⁻¹) =
        ∑ t ∈ Finset.univ.erase (1 : F), quadraticChar F t := by
      refine Finset.sum_bij (fun u _ => 1 + d * u⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro u hu
        have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
        exact Finset.mem_erase.mpr ⟨by simp [hd, hu0], Finset.mem_univ _⟩
      · intro u₁ _ u₂ _ heq
        exact inv_injective (mul_left_cancel₀ hd (add_left_cancel heq))
      · intro t ht
        have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase ht)
        refine ⟨d * (t - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hd (inv_ne_zero ht1),
          Finset.mem_univ _⟩, ?_⟩
        rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, add_sub_cancel]
    rw [hbij]
    have hsum := quadraticChar_sum_zero hchar
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : F)), map_one] at hsum
    omega

/-- Right-shifted quadratic-character autocorrelation:
`∑ x : F, quadraticChar F (x - a) * quadraticChar F (x - b) = q δ_{a, b} - 1` for every finite
field `F` of odd characteristic (`ringChar F ≠ 2`). -/
theorem sum_quadraticChar_sub_mul_sub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (a b : F) :
    ∑ x : F, quadraticChar F (x - a) * quadraticChar F (x - b) =
      (if a = b then (Fintype.card F : ℤ) else 0) - 1 := by
  have hshift : ∑ x : F, quadraticChar F (x - a) * quadraticChar F (x - b) =
      ∑ u : F, quadraticChar F u * quadraticChar F (u + (a - b)) := by
    rw [← Equiv.sum_comp (Equiv.subRight a).symm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Equiv.subRight_symm_apply, add_sub_cancel_right, add_sub_assoc]
  rw [hshift, sum_quadraticChar_mul_add hchar (a - b)]
  simp [sub_eq_zero]

/-- Left-shifted quadratic-character autocorrelation:
`∑ x : F, quadraticChar F (a - x) * quadraticChar F (b - x) = q δ_{a, b} - 1` for every finite
field `F` of odd characteristic (`ringChar F ≠ 2`). -/
theorem sum_quadraticChar_sub_left_mul_sub_left {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (a b : F) :
    ∑ x : F, quadraticChar F (a - x) * quadraticChar F (b - x) =
      (if a = b then (Fintype.card F : ℤ) else 0) - 1 := by
  have hshift : ∑ x : F, quadraticChar F (a - x) * quadraticChar F (b - x) =
      ∑ u : F, quadraticChar F u * quadraticChar F (u + (b - a)) := by
    refine (Finset.sum_congr rfl fun x _ => ?_).trans
      (Equiv.sum_comp (Equiv.subLeft a) fun u => quadraticChar F u * quadraticChar F (u + (b - a)))
    simp only [Equiv.subLeft_apply]
    congr 2
    rw [add_comm (a - x), sub_add_sub_cancel]
  rw [hshift, sum_quadraticChar_mul_add hchar (b - a)]
  simp [sub_eq_zero, eq_comm]

end Cslib.NumberTheory.FiniteField
