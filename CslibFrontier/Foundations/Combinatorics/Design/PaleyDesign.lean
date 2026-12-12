/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Design.BruckRyserChowla
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paley Symmetric Designs and Type-I Hadamard Matrices

This module formalizes Paley's (1933) Type-I construction [Paley1933] over every finite field `F`
with `|F| ≡ 3 (mod 4)` (strictly without `Real`, enforced by `assert_not_exists Real`):

* `paleyDesignInc F`: computable quadratic-residue difference-set incidence on `F` (`x - b` is a
  nonzero square in `F`).
* `paleyHadamardMatrix R F`: computable bordered `(|F| + 1) × (|F| + 1)` `{-1, +1}` Paley Type-I
  Hadamard matrix over an arbitrary ring `R`.
* `isSymmetricDesign_paleyDesignInc`: proves that `paleyDesignInc F` is a symmetric
  `(q, (q - 1) / 2, (q - 3) / 4)` block design for every finite field `F` with `q = |F| ≡ 3 (mod 4)`
  (including `q = 3`).
* `isHadamard_paleyHadamardMatrix`: proves `(paleyHadamardMatrix R F).IsHadamard` over every
  `[Ring R] [StarRing R]` and every finite field `F` with `q = |F| ≡ 3 (mod 4)`.

Both theorems reuse Mathlib's `quadraticChar`, `quadraticChar_sum_zero`, `MulChar.inv_apply'`,
`FiniteField.isSquare_neg_one_iff`, and `Matrix.IsHadamard`.

## Main definitions

* `Cslib.Combinatorics.Design.paleyDesignInc`: quadratic-residue difference-set incidence on `F`.
* `Cslib.Combinatorics.Design.paleyHadamardMatrix`: bordered Paley Type-I Hadamard matrix over an
  arbitrary ring `R`.

## Main results

* `Cslib.Combinatorics.Design.isSymmetricDesign_paleyDesignInc`: Paley symmetric design parameters
  for every finite field `F` with `Fintype.card F % 4 = 3`.
* `Cslib.Combinatorics.Design.isHadamard_paleyHadamardMatrix`:
  `(paleyHadamardMatrix R F).IsHadamard` over every `[Ring R] [StarRing R]` and finite field `F`
  with `Fintype.card F % 4 = 3`.

## References

* [R. E. A. C. Paley, *On orthogonal matrices*][Paley1933].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Design

open scoped BigOperators Matrix

/-- Computable quadratic-residue difference-set incidence on a finite field `F`: `x` is incident
to `b` when `x - b` is a nonzero square in `F`. -/
@[expose] def paleyDesignInc (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (x b : F) : Bool :=
  decide (x ≠ b ∧ ∃ y : F, x - b = y * y)

/-- Computable bordered `(|F| + 1) × (|F| + 1)` Paley Type-I `{-1, +1}` Hadamard matrix over an
arbitrary ring `R`. -/
@[expose] def paleyHadamardMatrix (R : Type*) [Ring R] (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] : Matrix (Option F) (Option F) R :=
  Matrix.of fun r c =>
    match r, c with
    | none, none => 1
    | none, some _ => -1
    | some _, none => 1
    | some x, some y => if x = y then 1 else if paleyDesignInc F x y = true then 1 else -1

section PaleyHelpers

private theorem ringChar_ne_two_of_card_mod_four {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := fun h2 => by
  have := FiniteField.even_card_of_char_two h2
  omega

private theorem quadraticChar_neg_of_card_mod_four {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 4 = 3) (a : F) :
    quadraticChar F (-a) = -quadraticChar F a := by
  have hneg : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (mt FiniteField.isSquare_neg_one_iff.mp (by omega))
  rw [← neg_one_mul, map_mul, hneg, neg_one_mul]

private theorem two_mul_paleyDesignInc {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (x b : F) :
    2 * (if paleyDesignInc F x b = true then (1 : ℤ) else 0) =
      (if x = b then 0 else 1) + quadraticChar F (x - b) := by
  by_cases hxb : x = b
  · subst hxb
    simp [paleyDesignInc]
  · have hne : x - b ≠ 0 := sub_ne_zero.mpr hxb
    by_cases hsq : IsSquare (x - b)
    · have htrue : paleyDesignInc F x b = true := by
        simp only [paleyDesignInc, decide_eq_true_eq]
        exact ⟨hxb, hsq⟩
      simp only [htrue, hxb, ↓reduceIte, (quadraticChar_one_iff_isSquare hne).mpr hsq]
      ring
    · have hfalse : paleyDesignInc F x b = false := by
        simp only [paleyDesignInc, decide_eq_false_iff_not]
        exact fun h => hsq h.2
      simp only [hfalse, Bool.false_eq_true, hxb, ↓reduceIte,
        quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
      ring

private theorem sum_quadraticChar_sub {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (b : F) : ∑ x : F, quadraticChar F (x - b) = 0 := by
  change ∑ x : F, quadraticChar F (Equiv.subRight b x) = 0
  rw [Equiv.sum_comp (Equiv.subRight b) (quadraticChar F)]
  exact quadraticChar_sum_zero hchar

private theorem sum_quadraticChar_mul_shift {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {b₁ b₂ : F} (hne : b₁ ≠ b₂) :
    ∑ x : F, quadraticChar F (x - b₁) * quadraticChar F (x - b₂) = -1 := by
  let d : F := b₁ - b₂
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hshift : ∑ x : F, quadraticChar F (x - b₁) * quadraticChar F (x - b₂) =
      ∑ u : F, quadraticChar F u * quadraticChar F (u + d) := by
    rw [← Equiv.sum_comp (Equiv.subRight b₁).symm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Equiv.subRight_symm_apply, add_sub_cancel_right, d]
    ring_nf
  rw [hshift, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), quadraticChar_zero, zero_mul,
    zero_add]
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
  linarith

private theorem paleyHadamardMatrix_apply_eq_one_or_neg_one {R : Type*} [Ring R] {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (r c : Option F) :
    paleyHadamardMatrix R F r c = 1 ∨ paleyHadamardMatrix R F r c = -1 := by
  cases r <;> cases c <;> dsimp only [paleyHadamardMatrix, Matrix.of_apply] <;>
    first | exact Or.inl rfl | exact Or.inr rfl | (split_ifs <;> simp)

private theorem paleyHadamardMatrix_apply_mem_unitary {R : Type*} [Ring R] [StarRing R] {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (r c : Option F) :
    paleyHadamardMatrix R F r c ∈ unitary R := by
  rcases paleyHadamardMatrix_apply_eq_one_or_neg_one (R := R) r c with h | h <;>
    simp [h, Unitary.mem_iff]

end PaleyHelpers

/-- **Paley Type-I Symmetric Design** (from Paley's quadratic-residue construction [Paley1933]):
for every finite field `F` with `q = Fintype.card F` satisfying `q % 4 = 3` (including `q = 3`),
`paleyDesignInc F` is a symmetric `(q, (q - 1) / 2, (q - 3) / 4)` block design. -/
theorem isSymmetricDesign_paleyDesignInc (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) :
    IsSymmetricDesign (paleyDesignInc F) (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Fintype.card F - 3) / 4) := by
  have hchar := ringChar_ne_two_of_card_mod_four hq
  have hsum_sub := sum_quadraticChar_sub hchar
  refine ⟨rfl, rfl, fun b => ?_, fun b₁ b₂ hne => ?_⟩
  · have hZ : 2 * ((Finset.univ.filter fun x : F => paleyDesignInc F x b = true).card : ℤ) =
        (Fintype.card F : ℤ) - 1 := by
      have hstep (x : F) : (if x = b then (0 : ℤ) else 1) = 1 - if x = b then 1 else 0 := by
        by_cases h : x = b <;> simp [h]
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, two_mul_paleyDesignInc,
        Finset.sum_add_distrib, hsum_sub, add_zero, hstep, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul, mul_one]
    omega
  · have hZ : 4 * ((Finset.univ.filter fun x : F =>
        paleyDesignInc F x b₁ = true ∧ paleyDesignInc F x b₂ = true).card : ℤ) =
        (Fintype.card F : ℤ) - 3 := by
      have hprod (x : F) :
          4 * (if paleyDesignInc F x b₁ = true ∧ paleyDesignInc F x b₂ = true then (1 : ℤ) else 0) =
            ((if x = b₁ then (0 : ℤ) else 1) + quadraticChar F (x - b₁)) *
              ((if x = b₂ then 0 else 1) + quadraticChar F (x - b₂)) := by
        rw [← two_mul_paleyDesignInc x b₁, ← two_mul_paleyDesignInc x b₂]
        cases paleyDesignInc F x b₁ <;> cases paleyDesignInc F x b₂ <;> simp
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hprod, add_mul, mul_add,
        Finset.sum_add_distrib]
      have h1 : ∑ x : F, (if x = b₁ then (0 : ℤ) else 1) * (if x = b₂ then 0 else 1) =
          (Fintype.card F : ℤ) - 2 := by
        have hstep (x : F) : (if x = b₁ then (0 : ℤ) else 1) * (if x = b₂ then 0 else 1) =
            1 - (if x = b₁ then 1 else 0) - (if x = b₂ then 1 else 0) := by
          by_cases h1 : x = b₁
          · subst h1
            simp [hne]
          · by_cases h2 : x = b₂
            · subst h2
              simp [h1]
            · simp [h1, h2]
        simp only [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul, mul_one]
        ring
      have h2 : ∑ x : F, (if x = b₁ then (0 : ℤ) else 1) * quadraticChar F (x - b₂) =
          -quadraticChar F (b₁ - b₂) := by
        have hstep (x : F) : (if x = b₁ then (0 : ℤ) else 1) * quadraticChar F (x - b₂) =
            quadraticChar F (x - b₂) - if x = b₁ then quadraticChar F (x - b₂) else 0 := by
          by_cases h1 : x = b₁ <;> simp [h1]
        simp only [hstep, Finset.sum_sub_distrib, hsum_sub, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, zero_sub]
      have h3 : ∑ x : F, quadraticChar F (x - b₁) * (if x = b₂ then (0 : ℤ) else 1) =
          quadraticChar F (b₁ - b₂) := by
        have hstep (x : F) : quadraticChar F (x - b₁) * (if x = b₂ then (0 : ℤ) else 1) =
            quadraticChar F (x - b₁) - if x = b₂ then quadraticChar F (x - b₁) else 0 := by
          by_cases h2 : x = b₂ <;> simp [h2]
        simp only [hstep, Finset.sum_sub_distrib, hsum_sub, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, zero_sub, ← neg_sub b₁ b₂, quadraticChar_neg_of_card_mod_four hq, neg_neg]
      rw [h1, h2, h3, sum_quadraticChar_mul_shift hchar hne]
      ring
    omega

/-- **Paley (1933) Type-I Hadamard Matrix** [Paley1933]: for every `*`-ring `R` and every finite
field `F` with `q = Fintype.card F` satisfying `q % 4 = 3` (including `q = 3`), the bordered
`(q + 1) × (q + 1)` `{-1, +1}` matrix `paleyHadamardMatrix R F` satisfies `Matrix.IsHadamard`. -/
theorem isHadamard_paleyHadamardMatrix (R : Type*) [Ring R] [StarRing R]
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 3) :
    (paleyHadamardMatrix R F).IsHadamard := by
  have hchar := ringChar_ne_two_of_card_mod_four hq
  have hchi_neg := quadraticChar_neg_of_card_mod_four hq
  have hsum_sub (b : F) : ∑ x : F, quadraticChar F (b - x) = 0 := by
    simpa only [Equiv.subLeft_apply] using
      (Equiv.sum_comp (Equiv.subLeft b) (quadraticChar F)).trans (quadraticChar_sum_zero hchar)
  have hhad_eq (x y : F) :
      (if x = y then (1 : ℤ) else if paleyDesignInc F x y = true then 1 else -1) =
        (if x = y then 1 else 0) + quadraticChar F (x - y) := by
    have h := two_mul_paleyDesignInc x y
    by_cases hxy : x = y
    · simp [hxy]
    · cases hp : paleyDesignInc F x y <;>
        simp only [hxy, hp, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> linarith
  have hmul_int : paleyHadamardMatrix ℤ F * (paleyHadamardMatrix ℤ F)ᴴ =
      (Fintype.card (Option F) : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
    ext r c
    by_cases hrc : r = c
    · subst hrc
      have hsq (k : Option F) : paleyHadamardMatrix ℤ F r k * paleyHadamardMatrix ℤ F r k = 1 := by
        rcases paleyHadamardMatrix_apply_eq_one_or_neg_one (R := ℤ) r k with h | h <;> simp [h]
      simp [Matrix.mul_apply, hsq]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, paleyHadamardMatrix,
        Matrix.of_apply, Fintype.sum_option, Matrix.smul_apply, Matrix.one_apply, hrc, ↓reduceIte,
        smul_zero]
      cases r <;> cases c
      · exact (hrc rfl).elim
      · simp only [one_mul, neg_mul, hhad_eq, Finset.sum_neg_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsum_sub]
        ring
      · simp only [mul_one, mul_neg, hhad_eq, Finset.sum_neg_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsum_sub]
        ring
      · rename_i x y
        have hxy : x ≠ y := fun h => hrc (congrArg some h)
        have hchi2 : ∑ z : F, quadraticChar F (x - z) * quadraticChar F (y - z) = -1 := by
          simpa only [← neg_sub _ x, ← neg_sub _ y, hchi_neg, neg_mul_neg] using
            sum_quadraticChar_mul_shift hchar hxy
        simp only [one_mul, hhad_eq, add_mul, mul_add, Finset.sum_add_distrib, hchi2,
          ite_mul, mul_ite, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, hxy, ↓reduceIte, ← neg_sub x y, hchi_neg]
        ring
  have hH_int : (paleyHadamardMatrix ℤ F).IsHadamard :=
    Matrix.IsHadamard.of_mul_conjTranspose paleyHadamardMatrix_apply_mem_unitary hmul_int
      (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  let φ := RingHom.mapMatrix (m := Option F) (Int.castRingHom R)
  have hmap : paleyHadamardMatrix R F = φ (paleyHadamardMatrix ℤ F) := by
    ext r c
    cases r <;> cases c <;> simp [φ, paleyHadamardMatrix]
  have hconj : (paleyHadamardMatrix R F)ᴴ = φ (paleyHadamardMatrix ℤ F)ᴴ := by
    ext r c
    simp [φ, hmap, Matrix.conjTranspose_apply]
  have hlift {A B : Matrix (Option F) (Option F) ℤ}
      (h : A * B = (Fintype.card (Option F) : ℤ) • 1) :
      φ A * φ B = (Fintype.card (Option F) : R) • 1 := by
    have h' := congrArg φ h
    rwa [Nat.cast_smul_eq_nsmul, map_mul, map_nsmul, map_one, ← Nat.cast_smul_eq_nsmul R] at h'
  exact ⟨paleyHadamardMatrix_apply_mem_unitary,
    by simpa only [← hmap, ← hconj] using hlift hH_int.mul_conjTranspose,
    by simpa only [← hmap, ← hconj] using hlift hH_int.conjTranspose_mul⟩

/-! ### Non-vacuity and concrete prime-field witnesses -/

section Examples

private example :
    IsSymmetricDesign (paleyDesignInc (ZMod 3)) 3 1 0 ∧
      (paleyHadamardMatrix ℤ (ZMod 3)).IsHadamard :=
  ⟨isSymmetricDesign_paleyDesignInc (ZMod 3) rfl, isHadamard_paleyHadamardMatrix ℤ (ZMod 3) rfl⟩

private example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    IsSymmetricDesign (paleyDesignInc (ZMod 7)) 7 3 1 ∧
      (paleyHadamardMatrix ℤ (ZMod 7)).IsHadamard := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨isSymmetricDesign_paleyDesignInc (ZMod 7) rfl,
    isHadamard_paleyHadamardMatrix ℤ (ZMod 7) rfl⟩

end Examples

end Cslib.Combinatorics.Design
