/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Fourier analysis on finite abelian groups

This module provides the expectation-normalized complex Fourier transform on an arbitrary finite
additive abelian group `G`, built on Mathlib's `AddChar G ℂ` and Pontryagin duality
(`Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality`).

For `f : G → ℂ` and `χ : AddChar G ℂ`, the Fourier coefficient is
`f̂(χ) = 𝔼 x : G, f x * conj (χ x)`. Bundling the transform as a `ℂ`-linear equivalence
`fourierCoeff : (G → ℂ) ≃ₗ[ℂ] (AddChar G ℂ → ℂ)` gives linearity, injectivity, surjectivity, and
both directions of Fourier inversion in one object.

## Main definitions

* `Cslib.Fourier.fourierCoeff`: the normalized Fourier transform
  `(G → ℂ) ≃ₗ[ℂ] (AddChar G ℂ → ℂ)`, sending `f` to `χ ↦ 𝔼 x, f x * conj (χ x)` with inverse
  `g ↦ x ↦ ∑ χ, g χ * χ x`.
* `Cslib.Fourier.fourierL1`: the total `L₁` Fourier norm `∑ χ, ‖f̂(χ)‖`.

## Main results

* `Cslib.Fourier.fourierCoeff_char`: character orthonormality `χ̂₀(χ) = 1` if `χ = χ₀`, else `0`.
* `Cslib.Fourier.fourierCoeff_const`: Fourier coefficients of a constant function.
* `Cslib.Fourier.fourierCoeff_translate`: translation multiplies `f̂(χ)` by `χ a`.
* `Cslib.Fourier.fourierCoeff_comp_addEquiv`: pullback along a group isomorphism `φ : G ≃+ H`.
* `Cslib.Fourier.norm_fourierCoeff_le`: uniform `L_∞` bound `‖f̂(χ)‖ ≤ M` when `∀ x, ‖f x‖ ≤ M`.
* `Cslib.Fourier.sum_fourierCoeff_mul_char`: Fourier inversion `∑ χ, f̂(χ) * χ x = f x`.
* `Cslib.Fourier.fourierCoeff_sum_mul_char`: dual inversion on a character expansion.
* `Cslib.Fourier.sum_fourierCoeff_mul_conj`: Plancherel identity.
* `Cslib.Fourier.expect_translate_mul_conj`: Plancherel autocorrelation identity.
* `Cslib.Fourier.sum_norm_sq_fourierCoeff`: Parseval identity `∑ χ, ‖f̂(χ)‖² = 𝔼 x, ‖f x‖²`.
* `Cslib.Fourier.exists_addChar_ne_one`: every nontrivial finite abelian group admits a nontrivial
  complex additive character.
-/

public section

open scoped BigOperators ComplexConjugate

namespace Cslib.Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem expect_char_mul_conj (χ₀ χ : AddChar G ℂ) :
    𝔼 x : G, χ₀ x * conj (χ x) = if χ = χ₀ then 1 else 0 := by
  have hprod : (fun x : G => χ₀ x * conj (χ x)) = fun x => (χ₀ - χ) x := by
    funext x
    rw [sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply, AddChar.map_neg_eq_conj]
  rw [hprod, AddChar.expect_eq_ite]
  simp only [sub_eq_zero, eq_comm]

/-- Normalized complex Fourier transform on a finite abelian group `G`, bundled as a `ℂ`-linear
equivalence `(G → ℂ) ≃ₗ[ℂ] (AddChar G ℂ → ℂ)` sending `f` to `χ ↦ 𝔼 x : G, f x * conj (χ x)`,
with inverse `g ↦ x ↦ ∑ χ : AddChar G ℂ, g χ * χ x`. -/
noncomputable def fourierCoeff : (G → ℂ) ≃ₗ[ℂ] (AddChar G ℂ → ℂ) where
  toFun f χ := 𝔼 x : G, f x * conj (χ x)
  invFun g x := ∑ χ : AddChar G ℂ, g χ * χ x
  map_add' f g := by
    funext χ
    simp only [Pi.add_apply, add_mul, Finset.expect_add_distrib]
  map_smul' c f := by
    funext χ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_expect]
  left_inv f := by
    classical
    funext x
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc ∑ χ : AddChar G ℂ, (𝔼 y : G, f y * conj (χ y)) * χ x
        = (Fintype.card G : ℂ)⁻¹ *
            ∑ χ : AddChar G ℂ, ∑ y : G, f y * (conj (χ y) * χ x) := by
          simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum, Finset.sum_mul,
            mul_assoc]
      _ = (Fintype.card G : ℂ)⁻¹ * ∑ y : G, f y * ∑ χ : AddChar G ℂ, χ (x - y) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, mul_comm (χ x)]
      _ = (Fintype.card G : ℂ)⁻¹ * (f x * (Fintype.card G : ℂ)) := by
          simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
      _ = f x := by
          rw [mul_comm (f x), inv_mul_cancel_left₀ hcard]
  right_inv g := by
    funext χ
    calc 𝔼 x : G, (∑ ψ : AddChar G ℂ, g ψ * ψ x) * conj (χ x)
        = ∑ ψ : AddChar G ℂ, g ψ * 𝔼 x : G, ψ x * conj (χ x) := by
          simp_rw [Finset.sum_mul, mul_assoc, Finset.expect_sum_comm, Finset.mul_expect]
      _ = g χ := by
          simp_rw [expect_char_mul_conj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]

theorem fourierCoeff_apply (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff f χ = 𝔼 x : G, f x * conj (χ x) := by
  rfl

theorem fourierCoeff_symm_apply (g : AddChar G ℂ → ℂ) (x : G) :
    fourierCoeff.symm g x = ∑ χ : AddChar G ℂ, g χ * χ x := by
  rfl

theorem fourierCoeff_eq_inv_mul_sum (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff f χ = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x * conj (χ x) := by
  rw [fourierCoeff_apply, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

/-- The zero-frequency Fourier coefficient is the uniform expectation `𝔼 x : G, f x`. -/
@[simp]
theorem fourierCoeff_zero_char (f : G → ℂ) :
    fourierCoeff f (0 : AddChar G ℂ) = 𝔼 x : G, f x := by
  simp [fourierCoeff_apply]

/-- Orthonormality of additive characters: `fourierCoeff χ₀ χ` is `1` if `χ = χ₀`, else `0`. -/
theorem fourierCoeff_char (χ₀ χ : AddChar G ℂ) :
    fourierCoeff (⇑χ₀) χ = if χ = χ₀ then 1 else 0 :=
  expect_char_mul_conj χ₀ χ

theorem fourierCoeff_const_mul (c : ℂ) (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => c * f x) χ = c * fourierCoeff f χ := by
  change fourierCoeff (c • f) χ = c • fourierCoeff f χ
  rw [map_smul, Pi.smul_apply]

/-- A constant function `c` is supported solely on the trivial character `0`. -/
theorem fourierCoeff_const (c : ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (fun _ : G => c) χ = if χ = 0 then c else 0 := by
  have hc : (fun _ : G => c) = fun x => c * (0 : AddChar G ℂ) x := by
    funext x
    simp
  rw [hc, fourierCoeff_const_mul, fourierCoeff_char]
  split_ifs <;> simp

theorem fourierCoeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => ∑ i ∈ s, g i x) χ = ∑ i ∈ s, fourierCoeff (g i) χ := by
  simp only [fourierCoeff_apply, Finset.sum_mul, Finset.expect_sum_comm]

/-- Translation rule: shifting the input by `a` multiplies the `χ`-coefficient by `χ a`. -/
theorem fourierCoeff_translate (f : G → ℂ) (a : G) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => f (x + a)) χ = χ a * fourierCoeff f χ := by
  rw [fourierCoeff_apply, fourierCoeff_apply, Finset.mul_expect]
  refine Fintype.expect_equiv (Equiv.addRight a) _ _ fun x => ?_
  have hχ : conj (χ x) = χ a * conj (χ (x + a)) := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    abel
  rw [Equiv.coe_addRight, hχ]
  ring

/-- Pullback along an additive group isomorphism `φ : G ≃+ H` acts on characters by
precomposition with `φ.symm`. -/
theorem fourierCoeff_comp_addEquiv {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : G ≃+ H) (f : H → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (f ∘ φ) χ = fourierCoeff f (χ.compAddMonoidHom φ.symm.toAddMonoidHom) := by
  simp only [fourierCoeff_apply, Function.comp_apply, AddChar.compAddMonoidHom_apply,
    AddEquiv.coe_toAddMonoidHom]
  exact Fintype.expect_equiv φ.toEquiv _ _ fun x => by
    rw [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, φ.symm_apply_apply]

/-- Every Fourier coefficient is bounded in norm by any pointwise upper bound on `‖f‖`. -/
theorem norm_fourierCoeff_le {f : G → ℂ} {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M) (χ : AddChar G ℂ) :
    ‖fourierCoeff f χ‖ ≤ M := by
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [fourierCoeff_eq_inv_mul_sum, norm_mul, norm_inv, Complex.norm_natCast]
  calc (Fintype.card G : ℝ)⁻¹ * ‖∑ x : G, f x * conj (χ x)‖
      ≤ (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖f x * conj (χ x)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard.le)
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _x : G, M := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_)
          (inv_nonneg.mpr hcard.le)
        simpa only [norm_mul, RCLike.norm_conj, χ.norm_apply, mul_one] using hf x
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']

/-- **Fourier inversion** over any finite abelian group `G`: `∑ χ, f̂(χ) * χ x = f x`. -/
theorem sum_fourierCoeff_mul_char (f : G → ℂ) (x : G) :
    ∑ χ : AddChar G ℂ, fourierCoeff f χ * χ x = f x :=
  congrFun (fourierCoeff.symm_apply_apply f) x

/-- Dual Fourier inversion: the `χ`-coefficient of `x ↦ ∑ ψ, g ψ * ψ x` is `g χ`. -/
theorem fourierCoeff_sum_mul_char (g : AddChar G ℂ → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => ∑ ψ : AddChar G ℂ, g ψ * ψ x) χ = g χ :=
  congrFun (fourierCoeff.apply_symm_apply g) χ

/-- **Plancherel identity** over any finite abelian group `G`:
`∑ χ, f̂(χ) * conj (ĝ(χ)) = 𝔼 x, f x * conj (g x)`. -/
theorem sum_fourierCoeff_mul_conj (f g : G → ℂ) :
    ∑ χ : AddChar G ℂ, fourierCoeff f χ * conj (fourierCoeff g χ) =
      𝔼 x : G, f x * conj (g x) := by
  have hrew : ∀ x : G, f x * conj (g x) =
      ∑ χ : AddChar G ℂ, fourierCoeff f χ * (χ x * conj (g x)) := fun x => by
    conv_lhs => rw [← sum_fourierCoeff_mul_char f x]
    simp_rw [Finset.sum_mul, mul_assoc]
  simp_rw [hrew, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [← Finset.mul_expect]
  congr 1
  rw [fourierCoeff_apply, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    map_div₀, map_sum, map_natCast]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [map_mul, Complex.conj_conj, mul_comm]

/-- **Plancherel autocorrelation identity** over any finite abelian group `G`:
`𝔼 u, f (u + z₁) * conj (f (u + z₂)) = ∑ χ, ‖f̂(χ)‖² * (χ z₁ * conj (χ z₂))`. -/
theorem expect_translate_mul_conj (f : G → ℂ) (z₁ z₂ : G) :
    𝔼 u : G, f (u + z₁) * conj (f (u + z₂)) =
      ∑ χ : AddChar G ℂ, ((‖fourierCoeff f χ‖ ^ 2 : ℝ) : ℂ) * (χ z₁ * conj (χ z₂)) := by
  rw [← sum_fourierCoeff_mul_conj]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [fourierCoeff_translate, fourierCoeff_translate, map_mul, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  ring

/-- **Parseval identity** over any finite abelian group `G`:
`∑ χ, ‖f̂(χ)‖² = 𝔼 x, ‖f x‖²`. -/
theorem sum_norm_sq_fourierCoeff (f : G → ℂ) :
    ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ^ 2 = 𝔼 x : G, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_expect]
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq] using
    sum_fourierCoeff_mul_conj f f

/-- Total `L₁` Fourier norm `L₁(f) = ∑ χ, ‖f̂(χ)‖` on a finite abelian group `G`. -/
noncomputable def fourierL1 (f : G → ℂ) : ℝ :=
  ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖

theorem fourierL1_eq_sum (f : G → ℂ) :
    fourierL1 f = ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ := by
  rfl

@[simp]
theorem fourierL1_zero : fourierL1 (0 : G → ℂ) = 0 := by
  simp [fourierL1]

/-- Every nontrivial finite additive abelian group admits a nontrivial complex additive character
(by Pontryagin duality `AddChar.card_eq`). -/
theorem exists_addChar_ne_one (H : Type*) [AddCommGroup H] [Finite H] [Nontrivial H] :
    ∃ ψ : AddChar H ℂ, ψ ≠ 1 := by
  cases nonempty_fintype H
  have hcard : 1 < Fintype.card (AddChar H ℂ) := by
    rw [AddChar.card_eq]
    exact Fintype.one_lt_card
  exact Fintype.exists_ne_of_one_lt_card hcard 1

end Cslib.Fourier
