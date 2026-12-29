/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Regularity
import Mathlib.Basic.Complex.Basic

/-!
# Exact Fourier expansion and exponential regularity of `mod₃`

The Boolean function `mod₃ : {-1, 1}ⁿ → {0, 1}` outputs `1` if and only if the sum of the input
signs `∑ i, signVal (x i)` is divisible by `3` (`Cslib.BitString.mod3`)
[O'Donnell, Exercise 6.21][ODonnell2014].

Using a primitive cube root of unity `ω = -1 / 2 + (√3 / 2) i ∈ ℂ`, the `{0, 1}` indicator of
divisibility by `3` is `(1 + 2 * Re (ω ^ (∑ i, signVal (x i)))) / 3`. Expanding
`∏ i, (-1 / 2 + (√3 / 2) i * signVal (x i))` yields the exact Fourier expansion
(`Cslib.BitString.bitVal_mod3_eq_sum`, `Cslib.BitString.fourierCoeff_bitVal_mod3_empty`,
`Cslib.BitString.fourierCoeff_bitVal_mod3_of_nonempty`):
`mod₃(x) = 1 / 3 + (2 / 3) * (-1 / 2) ^ n *`
`∑_{|S| even} (-1) ^ ((|S| mod 4) / 2) * √3 ^ |S| * χ_S(x)`.
Since `√3 ≥ 1` and `|S| ≤ n`, every nonempty Fourier coefficient has magnitude at most
`(2 / 3) * (√3 / 2) ^ n`, proving that `mod₃` is `(2 / 3) * (√3 / 2) ^ n`-regular
(`Cslib.BitString.isFourierRegular_bitVal_mod3`).

## Main definitions

* `Cslib.BitString.mod3`: indicator of `3 ∣ ∑ i, signVal (x i)` on the Boolean cube.

## Main results

* `Cslib.BitString.bitVal_mod3_eq_sum`: exact Fourier expansion of `bitVal ℝ ∘ mod3`.
* `Cslib.BitString.fourierCoeff_bitVal_mod3_empty`,
  `Cslib.BitString.fourierCoeff_bitVal_mod3_of_nonempty`: exact Fourier coefficients of
  `bitVal ℝ ∘ mod3`.
* `Cslib.BitString.isFourierRegular_bitVal_mod3`: `mod3` is `(2 / 3) * (√3 / 2) ^ n`-regular.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Exercise 6.21][ODonnell2014]
-/

@[expose] public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The Boolean function `mod₃` on `ι → Bool` [O'Donnell, Exercise 6.21][ODonnell2014]: `true`
if and only if the sum of the `±1` signs of the input coordinates is divisible by `3`. -/
def mod3 (x : ι → Bool) : Bool :=
  decide ((3 : ℤ) ∣ ∑ i : ι, if x i then (-1 : ℤ) else 1)

private noncomputable def omega3 : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

private theorem omega3_ne_zero : omega3 ≠ 0 := by
  intro h
  have hre : omega3.re = 0 := congrArg Complex.re h
  norm_num [omega3] at hre

private theorem omega3_sq : omega3 ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  apply Complex.ext
  · simp only [sq, Complex.mul_re, omega3]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [sq, Complex.mul_im, omega3]
    ring

private theorem omega3_cube : omega3 ^ 3 = 1 := by
  rw [pow_succ, omega3_sq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.one_re, omega3]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [Complex.mul_im, Complex.one_im, omega3]
    ring

private theorem omega3_inv : omega3⁻¹ = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  rw [← one_mul omega3⁻¹, ← omega3_cube, pow_succ, mul_inv_cancel_right₀ omega3_ne_zero, omega3_sq]

private theorem one_add_two_mul_omega3_zpow_re (k : ℤ) :
    (1 + 2 * (omega3 ^ k).re) / 3 = if (3 : ℤ) ∣ k then 1 else 0 := by
  have hk : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
  have hpow : omega3 ^ k = omega3 ^ (k % 3) := by
    conv_lhs => rw [hk]
    rw [zpow_add₀ omega3_ne_zero, zpow_mul, show omega3 ^ (3 : ℤ) = 1 from by
      simpa using omega3_cube, one_zpow, one_mul]
  rw [hpow]
  have hmod_ge : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
  have hmod_lt : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
  have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hdvd : (3 : ℤ) ∣ k := Int.dvd_of_emod_eq_zero h0
    rw [h0, zpow_zero, ite_eq_left hdvd]
    norm_num
  · have hndvd : ¬(3 : ℤ) ∣ k := fun h => by have := Int.emod_eq_zero_of_dvd h; omega
    rw [h1, zpow_one, ite_eq_right hndvd]
    norm_num [omega3]
  · have hndvd : ¬(3 : ℤ) ∣ k := fun h => by have := Int.emod_eq_zero_of_dvd h; omega
    rw [h2, show omega3 ^ (2 : ℤ) = omega3 ^ 2 from rfl, omega3_sq, ite_eq_right hndvd]
    norm_num

private theorem omega3_zpow_sign (b : Bool) :
    omega3 ^ (if b then (-1 : ℤ) else 1) =
      (-1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℝ) * (signVal b : ℂ) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zpow_one, signVal_false, Complex.ofReal_one, mul_one]
    apply Complex.ext <;> simp [omega3]
  · simp only [↓reduceIte, zpow_neg_one, omega3_inv, signVal_true, Complex.ofReal_neg,
      Complex.ofReal_one, mul_neg, mul_one]
    apply Complex.ext <;> simp

private theorem re_neg_I_pow (k : ℕ) :
    ((-Complex.I) ^ k).re = if Even k then (-1 : ℝ) ^ ((k % 4) / 2) else 0 := by
  have hk : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  have hpow : (-Complex.I) ^ k = (-Complex.I) ^ (k % 4) := by
    conv_lhs => rw [hk]
    have h4 : (-Complex.I) ^ 4 = 1 := by
      rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul, Complex.I_pow_four]
    rw [pow_add, pow_mul, h4, one_pow, one_mul]
  rw [hpow]
  have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · have hev : Even k := ⟨2 * (k / 4), by omega⟩
    rw [h0, pow_zero, ite_eq_left hev]; norm_num
  · have hodd : ¬Even k := by rw [Nat.not_even_iff_odd]; exact ⟨2 * (k / 4), by omega⟩
    rw [h1, pow_one, ite_eq_right hodd]; simp
  · have hev : Even k := ⟨2 * (k / 4) + 1, by omega⟩
    rw [h2, ite_eq_left hev]; norm_num [sq]
  · have hodd : ¬Even k := by rw [Nat.not_even_iff_odd]; exact ⟨2 * (k / 4) + 1, by omega⟩
    rw [h3, ite_eq_right hodd]; simp [pow_succ]

private theorem re_omega3_zpow_sum (x : ι → Bool) :
    (omega3 ^ (∑ i : ι, if x i then (-1 : ℤ) else 1)).re =
      (-1 / 2 : ℝ) ^ Fintype.card ι *
        ∑ S : Finset ι with Even #S,
          (-1 : ℝ) ^ ((#S % 4) / 2) * Real.sqrt 3 ^ #S * chi ℝ S x := by
  classical
  have hzpow_sum : ∀ s : Finset ι,
      omega3 ^ (∑ i ∈ s, if x i then (-1 : ℤ) else 1) =
        ∏ i ∈ s, omega3 ^ (if x i then (-1 : ℤ) else 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, prod_insert ha, zpow_add₀ omega3_ne_zero, ih]
  have hprod : omega3 ^ (∑ i : ι, if x i then (-1 : ℤ) else 1) =
      ∏ i : ι, ((-1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℝ) * (signVal (x i) : ℂ)) := by
    rw [hzpow_sum]
    exact prod_congr rfl fun i _ => omega3_zpow_sign (x i)
  rw [hprod, prod_add]
  have hpowerset :
      (∑ S ∈ (univ : Finset ι).powerset,
          (∏ _i ∈ S, (-1 / 2 : ℂ)) *
            ∏ i ∈ univ \ S, (Complex.I * (Real.sqrt 3 / 2 : ℝ) * (signVal (x i) : ℂ))) =
        ∑ S : Finset ι,
          (-1 / 2 : ℂ) ^ Fintype.card ι *
            ((-Complex.I) ^ #S * ((Real.sqrt 3 ^ #S * chi ℝ S x : ℝ) : ℂ)) := by
    rw [powerset_univ]
    refine Fintype.sum_equiv ⟨compl, compl, compl_compl, compl_compl⟩ _ _ fun S => ?_
    change (∏ _i ∈ S, (-1 / 2 : ℂ)) *
        ∏ i ∈ univ \ S, (Complex.I * (Real.sqrt 3 / 2 : ℝ) * (signVal (x i) : ℂ)) =
      (-1 / 2 : ℂ) ^ Fintype.card ι *
        ((-Complex.I) ^ #Sᶜ * ((Real.sqrt 3 ^ #Sᶜ * chi ℝ Sᶜ x : ℝ) : ℂ))
    rw [← compl_eq_univ_sdiff, prod_const, prod_mul_distrib, prod_const]
    have hchi : (∏ i ∈ Sᶜ, (signVal (x i) : ℂ)) = (chi ℝ Sᶜ x : ℂ) := by
      rw [chi_eq_prod_signVal]
      induction Sᶜ using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [prod_insert ha, ih]
    rw [hchi, Complex.ofReal_mul, Complex.ofReal_pow]
    have hfactor : Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) =
        (-1 / 2 : ℂ) * (-Complex.I * (Real.sqrt 3 : ℂ)) := by
      push_cast; ring
    rw [hfactor, mul_pow, mul_pow, ← card_add_card_compl S, pow_add]
    ring
  have hre_sum :
      (∑ S : Finset ι,
        (-1 / 2 : ℂ) ^ Fintype.card ι *
          ((-Complex.I) ^ #S * ((Real.sqrt 3 ^ #S * chi ℝ S x : ℝ) : ℂ))).re =
      ∑ S : Finset ι,
        ((-1 / 2 : ℂ) ^ Fintype.card ι *
          ((-Complex.I) ^ #S * ((Real.sqrt 3 ^ #S * chi ℝ S x : ℝ) : ℂ))).re :=
    map_sum Complex.reAddGroupHom _ _
  rw [hpowerset, hre_sum]
  have hterm : ∀ S : Finset ι,
      ((-1 / 2 : ℂ) ^ Fintype.card ι *
        ((-Complex.I) ^ #S * ((Real.sqrt 3 ^ #S * chi ℝ S x : ℝ) : ℂ))).re =
      (-1 / 2 : ℝ) ^ Fintype.card ι *
        (if Even #S then (-1 : ℝ) ^ ((#S % 4) / 2) * Real.sqrt 3 ^ #S * chi ℝ S x else 0) := by
    intro S
    have h1 : (-1 / 2 : ℂ) ^ Fintype.card ι = (((-1 / 2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h1, Complex.re_ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, re_neg_I_pow]
    split_ifs <;> ring
  simp_rw [hterm, ← mul_sum, sum_ite, sum_const_zero, add_zero]

/-- **Exact Fourier expansion of `mod₃`** [O'Donnell, Exercise 6.21][ODonnell2014]:
`mod₃(x) = 1 / 3 + (2 / 3) * (-1 / 2) ^ n *`
`∑_{|S| even} (-1) ^ ((|S| mod 4) / 2) * √3 ^ |S| * χ_S(x)`. -/
theorem bitVal_mod3_eq_sum (x : ι → Bool) :
    bitVal ℝ (mod3 x) =
      1 / 3 + 2 / 3 * (-1 / 2 : ℝ) ^ Fintype.card ι *
        ∑ S : Finset ι with Even #S,
          (-1 : ℝ) ^ ((#S % 4) / 2) * Real.sqrt 3 ^ #S * chi ℝ S x := by
  have hbit : bitVal ℝ (mod3 x) =
      if (3 : ℤ) ∣ ∑ i : ι, if x i then (-1 : ℤ) else 1 then 1 else 0 := by
    simp only [mod3, bitVal]
    split_ifs <;> simp_all
  rw [hbit, ← one_add_two_mul_omega3_zpow_re, re_omega3_zpow_sum]
  ring

private theorem fourierCoeff_bitVal_mod3 [DecidableEq ι] (S : Finset ι) :
    fourierCoeff (fun x : ι → Bool => bitVal ℝ (mod3 x)) S =
      (if S = ∅ then (1 / 3 : ℝ) else 0) +
        if Even #S then
          2 / 3 * (-1 / 2 : ℝ) ^ Fintype.card ι * (-1 : ℝ) ^ ((#S % 4) / 2) * Real.sqrt 3 ^ #S
        else 0 := by
  let c : Finset ι → ℝ := fun T =>
    if Even #T then
      2 / 3 * (-1 / 2 : ℝ) ^ Fintype.card ι * (-1 : ℝ) ^ ((#T % 4) / 2) * Real.sqrt 3 ^ #T
    else 0
  have hexp : (fun x : ι → Bool => bitVal ℝ (mod3 x)) =
      fun x => (1 / 3 : ℝ) + ∑ T : Finset ι, c T * chi ℝ T x := by
    funext x
    rw [bitVal_mod3_eq_sum, mul_sum, sum_filter]
    congr 1
    refine sum_congr rfl fun T _ => ?_
    dsimp only [c]
    split_ifs <;> ring
  rw [hexp, fourierCoeff_add, fourierCoeff_const, fourierCoeff_sum_mul_chi]

/-- The empty Fourier coefficient (expectation) of `mod₃` is `1 / 3 + (2 / 3) * (-1 / 2) ^ n`. -/
theorem fourierCoeff_bitVal_mod3_empty [DecidableEq ι] :
    fourierCoeff (fun x : ι → Bool => bitVal ℝ (mod3 x)) ∅ =
      1 / 3 + 2 / 3 * (-1 / 2 : ℝ) ^ Fintype.card ι := by
  rw [fourierCoeff_bitVal_mod3]
  simp only [↓reduceIte, card_empty, Even.zero, Nat.zero_mod, Nat.zero_div, pow_zero, mul_one]

/-- The nonempty Fourier coefficients of `mod₃` [O'Donnell, Exercise 6.21][ODonnell2014]:
for `S.Nonempty`, `mod₃^(S)` is `(2 / 3) * (-1 / 2) ^ n * (-1) ^ ((|S| mod 4) / 2) * √3 ^ |S|`
when `|S|` is even and `0` when `|S|` is odd. -/
theorem fourierCoeff_bitVal_mod3_of_nonempty [DecidableEq ι] {S : Finset ι} (hS : S.Nonempty) :
    fourierCoeff (fun x : ι → Bool => bitVal ℝ (mod3 x)) S =
      if Even #S then
        2 / 3 * (-1 / 2 : ℝ) ^ Fintype.card ι * (-1 : ℝ) ^ ((#S % 4) / 2) * Real.sqrt 3 ^ #S
      else 0 := by
  rw [fourierCoeff_bitVal_mod3, ite_eq_right hS.ne_empty, zero_add]

/-- **Exponential regularity of `mod₃`** [O'Donnell, Exercise 6.21][ODonnell2014]:
`bitVal ℝ ∘ mod3` is `(2 / 3) * (√3 / 2) ^ n`-regular. -/
theorem isFourierRegular_bitVal_mod3 [DecidableEq ι] :
    IsFourierRegular (2 / 3 * (Real.sqrt 3 / 2) ^ Fintype.card ι)
      (fun x : ι → Bool => bitVal ℝ (mod3 x)) := by
  intro S hS
  rw [fourierCoeff_bitVal_mod3_of_nonempty hS]
  split_ifs with hev
  · have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hpow_le : Real.sqrt 3 ^ #S ≤ Real.sqrt 3 ^ Fintype.card ι :=
      pow_le_pow_right₀ hsqrt1 (card_le_univ S)
    have habs :
        |2 / 3 * (-1 / 2 : ℝ) ^ Fintype.card ι * (-1 : ℝ) ^ ((#S % 4) / 2) * Real.sqrt 3 ^ #S| =
          2 / 3 * (1 / 2 : ℝ) ^ Fintype.card ι * Real.sqrt 3 ^ #S := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
      have h1 : |(2 / 3 : ℝ)| = 2 / 3 := by norm_num
      have h2 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      have h3 : |(-1 : ℝ)| = 1 := by norm_num
      have h4 : |Real.sqrt 3| = Real.sqrt 3 := abs_of_nonneg (Real.sqrt_nonneg 3)
      rw [h1, h2, h3, h4, one_pow, mul_one]
    have hrhs : 2 / 3 * (Real.sqrt 3 / 2) ^ Fintype.card ι =
        2 / 3 * (1 / 2 : ℝ) ^ Fintype.card ι * Real.sqrt 3 ^ Fintype.card ι := by
      rw [mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * Real.sqrt 3 = Real.sqrt 3 / 2 by ring]
    rw [habs, hrhs]
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  · rw [abs_zero]
    positivity

end Cslib.BitString
