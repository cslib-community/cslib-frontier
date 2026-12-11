/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import CslibFrontier.Foundations.Algebra.Shear
import CslibFrontier.Foundations.Analysis.Fourier.FiniteAbelian

/-!
# The discrete Fourier transform on `ZMod N × ZMod N`

The Fourier transform of `f : ZMod N × ZMod N → ℂ` at the frequency `ξ` is
`∑ v, e (-(ξ.1 * v.1 + ξ.2 * v.2)) * f v`, where `e = ZMod.stdAddChar` sends `j` to
`exp (2 π i j / N)`. This is Mathlib's `ZMod.dft` in each coordinate, written for the two
coordinates together. The characters `v ↦ e (ξ.1 * v.1 + ξ.2 * v.2)` are orthogonal, so the
transform preserves the `ℓ²` norm up to the factor `N ^ 2` (Parseval's identity).

Translations and shears of the plane act on the transform by simple rules: a translation by `t`
multiplies the transform at `ξ` by `e (ξ.1 * t.1 + ξ.2 * t.2)`, and the shear
`(x, y) ↦ (x + k * y, y)` acts on the frequencies by the transposed inverse shear
`(a, b) ↦ (a, b - k * a)`, and symmetrically for `(x, y) ↦ (x, y + k * x)`.

## Main definitions

* `ZMod.dftProd`: the discrete Fourier transform on `ZMod N × ZMod N`.

## Main results

* `ZMod.sum_conj_mul_dftProd`: Plancherel's identity
  `∑ ξ, conj (dftProd f ξ) * dftProd g ξ = (N : ℂ) ^ 2 * ∑ v, conj (f v) * g v`.
* `ZMod.sum_norm_sq_dftProd`: Parseval's identity
  `∑ ξ, ‖dftProd f ξ‖ ^ 2 = N ^ 2 * ∑ v, ‖f v‖ ^ 2`.
* `ZMod.dftProd_zero`: the transform at the zero frequency is the sum of the values.
* `ZMod.dftProd_comp_add`: translation multiplies the transform by a character value.
* `ZMod.dftProd_comp_shearFst`, `ZMod.dftProd_comp_shearSnd`: shears permute the frequencies.
* `ZMod.dftProd_add`, `ZMod.dftProd_smul`, `ZMod.dftProd_injective`, `ZMod.dftProd_surjective`: the
  transform is a linear bijection.
* `ZMod.dftProd_const_of_ne_zero`: a constant has no nonzero frequencies.
* `ZMod.sum_norm_sq_dftProd_translate`, `ZMod.sum_norm_sq_dftProd_shearFst_sub`,
  `ZMod.sum_norm_sq_dftProd_shearSnd_sub`: Parseval's identity for the change along a translation,
  and for the difference of two functions, one of them sheared.
-/

public section

namespace ZMod

open Finset ComplexConjugate Cslib.Fourier

variable {N : ℕ} [NeZero N]

private noncomputable def prodChar : (ZMod N × ZMod N) ≃+ AddChar (ZMod N × ZMod N) ℂ :=
  AddEquiv.ofBijective
    ({ toFun ξ :=
         { toFun v := stdAddChar (ξ.1 * v.1 + ξ.2 * v.2)
           map_zero_eq_one' := by simp
           map_add_eq_mul' v w := by
             rw [← AddChar.map_add_eq_mul]
             congr 1
             simp only [Prod.fst_add, Prod.snd_add]
             ring }
       map_zero' := by
         ext v
         simp
       map_add' ξ ζ := by
         ext v
         simp only [AddChar.coe_mk, AddChar.add_apply, ← AddChar.map_add_eq_mul,
           Prod.fst_add, Prod.snd_add]
         congr 1
         ring } : (ZMod N × ZMod N) →+ AddChar (ZMod N × ZMod N) ℂ)
    (by
      rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
      refine ⟨fun ξ ζ h ↦ Prod.ext ?_ ?_, rfl⟩
      · exact injective_stdAddChar (by simpa using DFunLike.congr_fun h (1, 0))
      · exact injective_stdAddChar (by simpa using DFunLike.congr_fun h (0, 1)))

private theorem prodChar_apply (ξ v : ZMod N × ZMod N) :
    prodChar ξ v = stdAddChar (ξ.1 * v.1 + ξ.2 * v.2) :=
  rfl

/-- The discrete Fourier transform of `f : ZMod N × ZMod N → ℂ` at the frequency `ξ`:
`∑ v, e (-(ξ.1 * v.1 + ξ.2 * v.2)) * f v` with `e = ZMod.stdAddChar`. -/
noncomputable def dftProd (f : ZMod N × ZMod N → ℂ) (ξ : ZMod N × ZMod N) : ℂ :=
  ∑ v, stdAddChar (-(ξ.1 * v.1 + ξ.2 * v.2)) * f v

private theorem dftProd_eq_fourierCoeff (f : ZMod N × ZMod N → ℂ) (ξ : ZMod N × ZMod N) :
    dftProd f ξ = (Fintype.card (ZMod N × ZMod N) : ℂ) * fourierCoeff f (prodChar ξ) := by
  rw [fourierCoeff_eq_inv_mul_sum,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), dftProd]
  exact sum_congr rfl fun v _ ↦ by rw [prodChar_apply, ← AddChar.map_neg_eq_conj, mul_comm]

/-- The transform at the zero frequency is the sum of the values. -/
@[simp]
theorem dftProd_zero (f : ZMod N × ZMod N → ℂ) : dftProd f 0 = ∑ v, f v := by
  simp [dftProd]

/-- The transform preserves subtraction. -/
theorem dftProd_sub (f g : ZMod N × ZMod N → ℂ) :
    dftProd (f - g) = dftProd f - dftProd g := by
  ext ξ
  simp only [dftProd_eq_fourierCoeff, map_sub, Pi.sub_apply, mul_sub]

/-- **Plancherel's identity** on `ZMod N × ZMod N`:
`∑ ξ, conj (dftProd f ξ) * dftProd g ξ = (N : ℂ) ^ 2 * ∑ v, conj (f v) * g v`. -/
theorem sum_conj_mul_dftProd (f g : ZMod N × ZMod N → ℂ) :
    ∑ ξ, conj (dftProd f ξ) * dftProd g ξ = (N : ℂ) ^ 2 * ∑ v, conj (f v) * g v := by
  have hcard : (Fintype.card (ZMod N × ZMod N) : ℂ) = (N : ℂ) ^ 2 := by
    simp [Fintype.card_prod, sq]
  have hne : ((N : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  simp_rw [dftProd_eq_fourierCoeff, map_mul, map_natCast, hcard,
    show ∀ a b : ℂ, (N : ℂ) ^ 2 * a * ((N : ℂ) ^ 2 * b) = ((N : ℂ) ^ 2 * (N : ℂ) ^ 2) * (b * a)
      by intros; ring, ← mul_sum]
  rw [Fintype.sum_equiv prodChar.toEquiv
      (fun ξ ↦ fourierCoeff g (prodChar ξ) * conj (fourierCoeff f (prodChar ξ)))
      (fun χ ↦ fourierCoeff g χ * conj (fourierCoeff f χ)) fun _ ↦ rfl,
    sum_fourierCoeff_mul_conj, Fintype.expect_eq_sum_div_card, hcard, mul_assoc,
    mul_div_cancel₀ _ hne]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- **Parseval's identity** on `ZMod N × ZMod N`. -/
theorem sum_norm_sq_dftProd (f : ZMod N × ZMod N → ℂ) :
    ∑ ξ, ‖dftProd f ξ‖ ^ 2 = N ^ 2 * ∑ v, ‖f v‖ ^ 2 := by
  have hcard : (Fintype.card (ZMod N × ZMod N) : ℝ) = (N : ℝ) ^ 2 := by
    simp [Fintype.card_prod, sq]
  have hne : ((N : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  simp_rw [dftProd_eq_fourierCoeff, norm_mul, Complex.norm_natCast, mul_pow, ← mul_sum]
  rw [Fintype.sum_equiv prodChar.toEquiv (fun ξ ↦ ‖fourierCoeff f (prodChar ξ)‖ ^ 2)
      (fun χ ↦ ‖fourierCoeff f χ‖ ^ 2) fun _ ↦ rfl,
    sum_norm_sq_fourierCoeff, Fintype.expect_eq_sum_div_card, hcard, sq ((N : ℝ) ^ 2),
    mul_assoc, mul_div_cancel₀ _ hne]

/-- **Translation** multiplies the transform at `ξ` by `e (ξ.1 * t.1 + ξ.2 * t.2)`. -/
theorem dftProd_comp_add (f : ZMod N × ZMod N → ℂ) (t ξ : ZMod N × ZMod N) :
    dftProd (fun v ↦ f (v + t)) ξ = stdAddChar (ξ.1 * t.1 + ξ.2 * t.2) * dftProd f ξ := by
  rw [dftProd_eq_fourierCoeff, dftProd_eq_fourierCoeff, fourierCoeff_translate, prodChar_apply,
    mul_left_comm]

private def shearFstAddEquiv (k : ZMod N) : (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N) where
  __ := Cslib.shearFst k
  map_add' v w := Prod.ext (by simp only [Cslib.shearFst, Prod.fst_add, Prod.snd_add]; ring) rfl

private def shearSndAddEquiv (k : ZMod N) : (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N) where
  __ := Cslib.shearSnd k
  map_add' v w := Prod.ext rfl (by simp only [Cslib.shearSnd, Prod.fst_add, Prod.snd_add]; ring)

/-- **The shear `(x, y) ↦ (x + k * y, y)`** acts on frequencies by `(a, b) ↦ (a, b - k * a)`. -/
theorem dftProd_comp_shearFst (f : ZMod N × ZMod N → ℂ) (k : ZMod N) (ξ : ZMod N × ZMod N) :
    dftProd (fun v ↦ f (v.1 + k * v.2, v.2)) ξ = dftProd f (ξ.1, ξ.2 - k * ξ.1) := by
  simp only [dftProd_eq_fourierCoeff]
  congr 1
  refine (fourierCoeff_comp_addEquiv (shearFstAddEquiv k) f (prodChar ξ)).trans
    (congrArg _ <| DFunLike.ext _ _ fun v ↦ ?_)
  change stdAddChar (ξ.1 * (v.1 - k * v.2) + ξ.2 * v.2) =
    stdAddChar (ξ.1 * v.1 + (ξ.2 - k * ξ.1) * v.2)
  congr 1
  ring

/-- **The shear `(x, y) ↦ (x, y + k * x)`** acts on frequencies by `(a, b) ↦ (a - k * b, b)`. -/
theorem dftProd_comp_shearSnd (f : ZMod N × ZMod N → ℂ) (k : ZMod N) (ξ : ZMod N × ZMod N) :
    dftProd (fun v ↦ f (v.1, v.2 + k * v.1)) ξ = dftProd f (ξ.1 - k * ξ.2, ξ.2) := by
  simp only [dftProd_eq_fourierCoeff]
  congr 1
  refine (fourierCoeff_comp_addEquiv (shearSndAddEquiv k) f (prodChar ξ)).trans
    (congrArg _ <| DFunLike.ext _ _ fun v ↦ ?_)
  change stdAddChar (ξ.1 * v.1 + ξ.2 * (v.2 - k * v.1)) =
    stdAddChar ((ξ.1 - k * ξ.2) * v.1 + ξ.2 * v.2)
  congr 1
  ring

/-- The transform is additive. -/
theorem dftProd_add (f g : ZMod N × ZMod N → ℂ) : dftProd (f + g) = dftProd f + dftProd g := by
  ext ξ
  simp only [dftProd_eq_fourierCoeff, map_add, Pi.add_apply, mul_add]

/-- The transform is homogeneous. -/
theorem dftProd_smul (c : ℂ) (f : ZMod N × ZMod N → ℂ) : dftProd (c • f) = c • dftProd f := by
  ext ξ
  rw [Pi.smul_apply, dftProd_eq_fourierCoeff, dftProd_eq_fourierCoeff, fourierCoeff.map_smul,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The transform is injective. -/
theorem dftProd_injective : Function.Injective (dftProd (N := N)) := fun f g h ↦ by
  refine fourierCoeff.injective (funext <| prodChar.surjective.forall.mpr fun ξ ↦ ?_)
  have hξ := congrFun h ξ
  simp only [dftProd_eq_fourierCoeff] at hξ
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hξ

/-- The transform is surjective. -/
theorem dftProd_surjective : Function.Surjective (dftProd (N := N)) := fun g ↦ by
  have hne : (Fintype.card (ZMod N × ZMod N) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fourierCoeff.symm (fun χ ↦ (Fintype.card (ZMod N × ZMod N) : ℂ)⁻¹ *
    g (prodChar.symm χ)), funext fun ξ ↦ ?_⟩
  rw [dftProd_eq_fourierCoeff, fourierCoeff.apply_symm_apply, prodChar.symm_apply_apply,
    mul_inv_cancel_left₀ hne]

/-- **A constant has no nonzero frequencies**. -/
theorem dftProd_const_of_ne_zero (c : ℂ) {ξ : ZMod N × ZMod N} (hξ : ξ ≠ 0) :
    dftProd (fun _ ↦ c) ξ = 0 := by
  simp [dftProd_eq_fourierCoeff, fourierCoeff_const, hξ]

/-- **Parseval's identity for the change along a translation**: the transform of the change of
`f` along the translation by `t` is the transform of `f` times `e (ξ.1 * t.1 + ξ.2 * t.2) - 1`. -/
theorem sum_norm_sq_dftProd_translate (f : ZMod N × ZMod N → ℂ) (t : ZMod N × ZMod N) :
    ∑ ξ, ‖stdAddChar (ξ.1 * t.1 + ξ.2 * t.2) - 1‖ ^ 2 * ‖dftProd f ξ‖ ^ 2 =
      N ^ 2 * ∑ v, ‖f (v + t) - f v‖ ^ 2 := by
  change _ = N ^ 2 * ∑ v, ‖((fun v ↦ f (v + t)) - f) v‖ ^ 2
  rw [← sum_norm_sq_dftProd]
  exact sum_congr rfl fun ξ _ ↦ by
    rw [dftProd_sub, Pi.sub_apply, dftProd_comp_add, ← sub_one_mul, norm_mul, mul_pow]

/-- **Parseval's identity for the difference of two functions along the shear**
`(x, y) ↦ (x + k * y, y)`: it acts on the frequencies by the dual shear `(a, b) ↦ (a, b - k * a)`.
-/
theorem sum_norm_sq_dftProd_shearFst_sub (f g : ZMod N × ZMod N → ℂ) (k : ZMod N) :
    ∑ ξ, ‖dftProd f (Cslib.shearSnd (-k) ξ) - dftProd g ξ‖ ^ 2 =
      N ^ 2 * ∑ v, ‖f (Cslib.shearFst k v) - g v‖ ^ 2 := by
  change _ = N ^ 2 * ∑ v, ‖((fun (v : ZMod N × ZMod N) ↦ f (v.1 + k * v.2, v.2)) - g) v‖ ^ 2
  rw [← sum_norm_sq_dftProd]
  exact sum_congr rfl fun ξ _ ↦ by
    rw [dftProd_sub, Pi.sub_apply, dftProd_comp_shearFst, Cslib.shearSnd_apply, neg_mul,
      ← sub_eq_add_neg]

/-- **Parseval's identity for the difference of two functions along the shear**
`(x, y) ↦ (x, y + k * x)`: it acts on the frequencies by the dual shear `(a, b) ↦ (a - k * b, b)`.
-/
theorem sum_norm_sq_dftProd_shearSnd_sub (f g : ZMod N × ZMod N → ℂ) (k : ZMod N) :
    ∑ ξ, ‖dftProd f (Cslib.shearFst (-k) ξ) - dftProd g ξ‖ ^ 2 =
      N ^ 2 * ∑ v, ‖f (Cslib.shearSnd k v) - g v‖ ^ 2 := by
  change _ = N ^ 2 * ∑ v, ‖((fun (v : ZMod N × ZMod N) ↦ f (v.1, v.2 + k * v.1)) - g) v‖ ^ 2
  rw [← sum_norm_sq_dftProd]
  exact sum_congr rfl fun ξ _ ↦ by
    rw [dftProd_sub, Pi.sub_apply, dftProd_comp_shearSnd, Cslib.shearFst_apply, neg_mul,
      ← sub_eq_add_neg]

end ZMod
