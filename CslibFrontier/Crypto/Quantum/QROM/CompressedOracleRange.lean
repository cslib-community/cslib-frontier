/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Quantum.Fourier
import CslibFrontier.Tactic.SumRing

/-!
# Additive Oracle Ranges and Unitary Fourier Transform for the Compressed Oracle

This module defines `QromRange Y`, a finite additive group equipped with a symmetric orthonormal
character basis diagonalizing the additive quantum oracle step `addStep`, together with its unitary
Fourier transform `QromRange.fourierEquiv` and standard instances for `BitString m`
(Walsh–Hadamard) and `ZMod M` (QFT).

## Main definitions

* `Cslib.Crypto.QROM.QromRange`: finite additive oracle range with a symmetric orthonormal character
  basis diagonalizing `addStep`.
* `Cslib.Crypto.QROM.QromRange.fourierEquiv`: unitary Fourier transform on `ℂ^Y`.
* `Cslib.Crypto.QROM.bitStringQromRange`: Walsh–Hadamard `QromRange` on `BitString m`.
* `Cslib.Crypto.QROM.zModQromRange`: QFT `QromRange` on `ZMod M` (`[NeZero M]`).

## Main results

* `Cslib.Crypto.QROM.QromRange.norm_char`, `Cslib.Crypto.QROM.QromRange.sum_char_orth`: unit
  modulus and orthogonality derived from the character axioms.
* `Cslib.Crypto.QROM.QromRange.fourierEquiv_addStep`: `fourierEquiv` diagonalizes `addStep h` with
  eigenvalues `ω(u, h)`.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
* [K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, *On the Compressed-Oracle Technique, and
  Post-Quantum Security of Proofs of Sequential Work*][CFHL2021], EUROCRYPT 2021
  (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum Cslib.BitString
open scoped BigOperators

/-! ### Additive oracle range with symmetric orthonormal character basis -/

/-- A finite additive group `Y` equipped with a symmetric orthonormal character basis `char`
diagonalizing `addStep`, covering both `BitString m` (XOR / Walsh–Hadamard) and `ZMod M` (QFT). -/
structure QromRange (Y : Type*) [Fintype Y] [DecidableEq Y] [AddCommGroup Y] where
  /-- Character values `ω(u, h)` on `Y × Y`. -/
  char : Y → Y → ℂ
  /-- Trivial character at `u = 0`. -/
  char_zero_left : ∀ h : Y, char 0 h = 1
  /-- Symmetry `ω(u, h) = ω(h, u)`. -/
  char_comm : ∀ u h : Y, char u h = char h u
  /-- Homomorphism in the second argument `ω(u, h₁ + h₂) = ω(u, h₁) * ω(u, h₂)`. -/
  char_add_right : ∀ u h₁ h₂ : Y, char u (h₁ + h₂) = char u h₁ * char u h₂
  /-- Complex conjugation negates the frequency: `star (ω(u, h)) = ω(-u, h)`. -/
  char_neg_left : ∀ u h : Y, star (char u h) = char (-u) h
  /-- Non-trivial characters sum to zero. -/
  sum_char_eq_zero : ∀ u : Y, u ≠ 0 → ∑ h : Y, char u h = 0

namespace QromRange

variable {Y : Type*} [Fintype Y] [DecidableEq Y] [AddCommGroup Y] (R : QromRange Y)

/-- `star (ω(u, h)) * ω(u, h) = 1`. -/
theorem star_char_mul_char (u h : Y) : star (R.char u h) * R.char u h = 1 := by
  rw [R.char_neg_left, R.char_comm (-u) h, R.char_comm u h, ← R.char_add_right, neg_add_cancel,
    R.char_comm, R.char_zero_left]

/-- `ω(u, h) * star (ω(u, h)) = 1`. -/
theorem char_mul_star_char (u h : Y) : R.char u h * star (R.char u h) = 1 := by
  rw [mul_comm, R.star_char_mul_char]

/-- Unit modulus `|ω(u, h)| = 1`. -/
theorem norm_char (u h : Y) : ‖R.char u h‖ = 1 := by
  have hsq : ((‖R.char u h‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, R.char_mul_star_char]
  have hsq' : ‖R.char u h‖ ^ 2 = 1 := by exact_mod_cast hsq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hsq')

/-- Every character value is nonzero. -/
theorem char_ne_zero (u h : Y) : R.char u h ≠ 0 := by
  intro h0
  have hn := R.norm_char u h
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

/-- Character orthogonality: `∑_h star(ω(u, h)) * ω(v, h) = |Y| · δ_{u,v}`. -/
theorem sum_char_orth (u v : Y) :
    ∑ h : Y, star (R.char u h) * R.char v h = if u = v then (Fintype.card Y : ℂ) else 0 := by
  have hterm (h : Y) : star (R.char u h) * R.char v h = R.char (v - u) h := by
    rw [R.char_neg_left, R.char_comm (-u) h, R.char_comm v h, ← R.char_add_right,
      neg_add_eq_sub, R.char_comm]
  simp_rw [hterm]
  by_cases huv : u = v
  · subst huv
    simp only [sub_self, R.char_zero_left, sum_const, card_univ, nsmul_eq_mul, mul_one, ↓reduceIte]
  · simp only [huv, ↓reduceIte, R.sum_char_eq_zero _ (sub_ne_zero.mpr (Ne.symm huv))]

/-- Orthogonality in the first argument (from symmetry). -/
theorem sum_char_mul_star_left (h₁ h₂ : Y) :
    ∑ u : Y, star (R.char u h₁) * R.char u h₂ = if h₁ = h₂ then (Fintype.card Y : ℂ) else 0 := by
  simpa only [R.char_comm] using R.sum_char_orth h₁ h₂

private theorem fourier_norm_map (φ : EuclideanSpace ℂ Y) :
    ‖(WithLp.toLp 2 fun u : Y =>
        (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) * ∑ h : Y, R.char u h * φ.ofLp h :
      EuclideanSpace ℂ Y)‖ = ‖φ‖ := by
  have hcard : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let c : ℂ := (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)
  have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hinner : ∑ u : Y, ((‖c * ∑ h : Y, R.char u h * φ.ofLp h‖ ^ 2 : ℝ) : ℂ) =
      ∑ h : Y, ((‖φ.ofLp h‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hnorm]
    have hc_star : starRingEnd ℂ c = c := Complex.conj_ofReal _
    have hswap :
        ∑ u : Y, star (c * ∑ h : Y, R.char u h * φ.ofLp h) *
            (c * ∑ h : Y, R.char u h * φ.ofLp h) =
        (c * c) * ∑ h₁ : Y, ∑ h₂ : Y,
            (∑ u : Y, star (R.char u h₁) * R.char u h₂) * (star (φ.ofLp h₁) * φ.ofLp h₂) := by
      simp only [star_mul', star_sum, Complex.star_def, hc_star]
      sum_ring
    rw [hswap, Cslib.Quantum.sqrt_inv_mul_sqrt_inv]
    simp only [R.sum_char_mul_star_left, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte,
      ← mul_sum, inv_mul_cancel_left₀ hcard]
  have hreal : ∑ u : Y, ‖c * ∑ h : Y, R.char u h * φ.ofLp h‖ ^ 2 =
      ∑ h : Y, ‖φ.ofLp h‖ ^ 2 := by exact_mod_cast hinner
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact hreal

/-- Unitary Fourier transform `(F φ)(u) = |Y|^{-1/2} ∑_h ω(u, h) φ(h)` diagonalizing `addStep`. -/
noncomputable def fourierEquiv : EuclideanSpace ℂ Y ≃ₗᵢ[ℂ] EuclideanSpace ℂ Y where
  toFun φ := WithLp.toLp 2 fun u =>
    (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) * ∑ h : Y, R.char u h * φ.ofLp h
  invFun ψ := WithLp.toLp 2 fun h =>
    (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) * ∑ u : Y, star (R.char u h) * ψ.ofLp u
  map_add' φ₁ φ₂ := by
    ext u
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c φ := by
    ext u
    sum_ring [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
  left_inv φ := by
    ext h
    have hcard : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let c : ℂ := (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)
    have hswap : c * ∑ u : Y, star (R.char u h) * (c * ∑ h' : Y, R.char u h' * φ.ofLp h') =
        (c * c) * ∑ h' : Y, (∑ u : Y, star (R.char u h) * R.char u h') * φ.ofLp h' := by
      sum_ring
    change c * ∑ u : Y, star (R.char u h) * (c * ∑ h' : Y, R.char u h' * φ.ofLp h') = φ.ofLp h
    rw [hswap, Cslib.Quantum.sqrt_inv_mul_sqrt_inv]
    simp only [R.sum_char_mul_star_left, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte,
      inv_mul_cancel_left₀ hcard]
  right_inv ψ := by
    ext u
    have hcard : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let c : ℂ := (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)
    have hswap : c * ∑ h : Y, R.char u h * (c * ∑ u' : Y, star (R.char u' h) * ψ.ofLp u') =
        (c * c) * ∑ u' : Y, (∑ h : Y, star (R.char u' h) * R.char u h) * ψ.ofLp u' := by
      sum_ring
    change c * ∑ h : Y, R.char u h * (c * ∑ u' : Y, star (R.char u' h) * ψ.ofLp u') = ψ.ofLp u
    rw [hswap, Cslib.Quantum.sqrt_inv_mul_sqrt_inv]
    simp only [R.sum_char_orth, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
      inv_mul_cancel_left₀ hcard]
  norm_map' φ := R.fourier_norm_map φ

/-- Coordinate evaluation of `R.fourierEquiv φ`. -/
@[simp] theorem fourierEquiv_apply (φ : EuclideanSpace ℂ Y) (u : Y) :
    (R.fourierEquiv φ).ofLp u =
      (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) * ∑ h : Y, R.char u h * φ.ofLp h := by
  rfl

/-- Coordinate evaluation of `R.fourierEquiv.symm ψ`. -/
@[simp] theorem fourierEquiv_symm_apply (ψ : EuclideanSpace ℂ Y) (h : Y) :
    (R.fourierEquiv.symm ψ).ofLp h =
      (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) * ∑ u : Y, star (R.char u h) * ψ.ofLp u := by
  rfl

/-- `fourierEquiv R` diagonalizes `addStep h`: `(F (addStep h φ))(u) = ω(u, h) * (F φ)(u)`. -/
theorem fourierEquiv_addStep (h : Y) (φ : EuclideanSpace ℂ Y) (u : Y) :
    (R.fourierEquiv (addStep h φ)).ofLp u = R.char u h * (R.fourierEquiv φ).ofLp u := by
  simp only [fourierEquiv_apply, addStep_apply]
  rw [Fintype.sum_equiv (Equiv.subRight h) _ (fun y' => R.char u (y' + h) * φ.ofLp y')
    (fun y => by simp)]
  sum_ring [R.char_add_right]

end QromRange

/-- Standard `QromRange` instance on `BitString m` (`𝔽₂^m`) via Walsh–Hadamard signs. -/
noncomputable def bitStringQromRange (m : ℕ) : QromRange (BitString m) where
  char u h := ((signVal (u ⬝ᵥ h) : ℝ) : ℂ)
  char_zero_left h := by
    simp only [zero_dotProduct, show (0 : Bool) = false from rfl, signVal_false, Complex.ofReal_one]
  char_comm u h := by rw [dotProduct_comm]
  char_add_right u h₁ h₂ := by
    have hdot : u ⬝ᵥ (h₁ + h₂) = ((u ⬝ᵥ h₁) ^^ (u ⬝ᵥ h₂)) := dotProduct_add u h₁ h₂
    rw [hdot, signVal_xor, Complex.ofReal_mul]
  char_neg_left u h := by
    have hneg : -u = u := funext fun k => by change -(u k) = u k; cases u k <;> rfl
    rw [hneg, Complex.star_def, Complex.conj_ofReal]
  sum_char_eq_zero u hu := by
    have h := Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct (0 : BitString m) u
    simp only [zero_dotProduct, show (0 : Bool) = false from rfl, signVal_false, one_mul,
      Ne.symm hu, ↓reduceIte] at h
    rw [← Complex.ofReal_sum, h, Complex.ofReal_zero]

/-- Standard `QromRange` instance on `ZMod M` (`[NeZero M]`) via `ZMod.stdAddChar` (QFT). -/
noncomputable def zModQromRange (M : ℕ) [NeZero M] : QromRange (ZMod M) where
  char u h := ZMod.stdAddChar (u * h)
  char_zero_left h := by simp only [zero_mul, AddChar.map_zero_eq_one]
  char_comm u h := by rw [mul_comm]
  char_add_right u h₁ h₂ := by rw [mul_add, AddChar.map_add_eq_mul]
  char_neg_left u h := by rw [neg_mul, AddChar.map_neg_eq_conj, Complex.star_def]
  sum_char_eq_zero u hu := by
    simpa only [mul_comm u, hu, ↓reduceIte, Nat.cast_zero] using
      AddChar.sum_mulShift (ψ := ZMod.stdAddChar) u (ZMod.isPrimitive_stdAddChar M)

end Cslib.Crypto.QROM
