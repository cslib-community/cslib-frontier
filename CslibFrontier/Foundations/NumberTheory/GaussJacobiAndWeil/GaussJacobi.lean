/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.GaussJacobiAndWeil.CharacterSums

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Finite-Field Gauss Sums and Multi-Variable Jacobi Sums (`0 Real`, `0 Complex`)

Purely algebraic, zero-`Real`, zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) theory of finite-field Gauss sums and multi-variable Jacobi sums
valued in an arbitrary field `L`:

* Gauss sum `finGaussSum`, trivial evaluations, multiplicative dilation and conjugation sign,
  Gauss's exact norm identity `G(χ, ψ) G(χ⁻¹, ψ⁻¹) = q`, and the odd-characteristic quadratic
  Gauss-sum square law `G(η, ψ)² = (-1)^((q - 1) / 2) q`.
* Multi-variable Jacobi sums `finJacobiSumAt`, `finJacobiSum`, `finJacobiSumZero`, unit scaling,
  universal Gauss–Jacobi master identity `∏ G(χᵢ, ψ) = J₀(χ) + J(χ) G(∏ χᵢ, ψ)`, non-degenerate
  and homogeneous Gauss factorizations, and exact algebraic norms `J(χ) J(χ⁻¹) = q^(k - 1)`.

## Main definitions

* `Cslib.NumberTheory.GaussJacobiAndWeil.finGaussSum`: finite-field Gauss sum `G(χ, ψ)`.
* `Cslib.NumberTheory.GaussJacobiAndWeil.finJacobiSumAt`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.finJacobiSum`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.finJacobiSumZero`: affine, unit, and homogeneous
  `k`-variable Jacobi sums.

## Main results

* `Cslib.NumberTheory.GaussJacobiAndWeil.finGaussSum_mul_inv_left`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.finGaussSum_mul_inv`: Gauss's exact norm identities.
* `Cslib.NumberTheory.GaussJacobiAndWeil.existsUnique_finMulChar_quadratic`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.finMulChar_quadratic_neg_one`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.finGaussSum_quadratic_sq`: quadratic Gauss-sum square law.
* `Cslib.NumberTheory.GaussJacobiAndWeil.prod_finGaussSum_eq_jacobi_master`: universal master
  identity relating products of Gauss sums to `finJacobiSumZero` and `finJacobiSum`.
* `Cslib.NumberTheory.GaussJacobiAndWeil.prod_finGaussSum_eq_mul_finJacobiSum`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.finJacobiSum_mul_inv_nondeg`: non-degenerate Jacobi
  factorization and exact algebraic norm.
* `Cslib.NumberTheory.GaussJacobiAndWeil.finJacobiSum_eq_neg_mul_init`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.prod_finGaussSum_eq_neg_card_mul_finJacobiSum`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.finJacobiSum_mul_inv_homog`: homogeneous Jacobi reduction,
  factorization, and exact algebraic norm.

## References

* C. F. Gauss, *Disquisitiones Arithmeticae*, G. Fleischer, Leipzig, 1801, §§IV, VII.
* C. F. Gauss, *Summatio quarumdam serierum singularium*, Comment. Soc. Reg. Sci. Gottingensis
  Recentiores 1 (1811; presented 1808), 1–40.
* C. G. J. Jacobi, *De residuis cubicis commentatio numerosa*, J. Reine Angew. Math. 2 (1827),
  66–69; *Über die Kreistheilung und ihre Anwendung auf die Zahlentheorie*, J. Reine Angew. Math.
  30 (1846), 166–182.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer, New York, 1990, Ch. 8.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.GaussJacobiAndWeil

open scoped BigOperators

universe u v

/-! ### Finite-field Gauss sums -/

/-- **Finite-field Gauss sum** `G(χ, ψ) = ∑_{u : Fˣ} χ(u) ψ(u)` valued in any field `L`. -/
@[expose] def finGaussSum {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F] [Field L]
    (χ : Fˣ →* Lˣ) (ψ : Multiplicative F →* Lˣ) : L :=
  ∑ u : Fˣ, (χ u).val * (ψ (Multiplicative.ofAdd u.val)).val

/-- Agreement of `finGaussSum` with the full-field sum `∑ x : F, χ(x) ψ(x)`. -/
theorem finGaussSum_eq_sum_univ {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] (χ : Fˣ →* Lˣ) (ψ : Multiplicative F →* Lˣ) :
    finGaussSum χ ψ = ∑ x : F, evalFinMulChar χ x * evalFinAddChar ψ x := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)),
    evalFinMulChar_zero, zero_mul, add_zero]
  unfold finGaussSum evalFinAddChar
  refine Finset.sum_bij (fun u _ => u.val)
    (fun u _ => Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => Units.ext h)
    (fun x hx => ⟨Units.mk0 x (Finset.ne_of_mem_erase hx), Finset.mem_univ _, rfl⟩)
    (fun u _ => by rw [evalFinMulChar_units])

theorem finGaussSum_one_one (F : Type u) (L : Type v) [Field F] [Fintype F] [DecidableEq F]
    [Field L] :
    finGaussSum (1 : Fˣ →* Lˣ) (1 : Multiplicative F →* Lˣ) = (Fintype.card F : L) - 1 := by
  simp only [finGaussSum, MonoidHom.one_apply, Units.val_one, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_units_finite_field, cast_card_units_eq]

theorem finGaussSum_one_ne_one {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {ψ : Multiplicative F →* Lˣ} (hψ : ψ ≠ 1) :
    finGaussSum (1 : Fˣ →* Lˣ) ψ = -1 := by
  have hfull := sum_evalFinAddChar_ne_one hψ
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)), evalFinAddChar_zero] at hfull
  have hsum_u : finGaussSum (1 : Fˣ →* Lˣ) ψ =
      ∑ x ∈ Finset.univ.erase (0 : F), evalFinAddChar ψ x := by
    unfold finGaussSum evalFinAddChar
    simp only [MonoidHom.one_apply, Units.val_one, one_mul]
    refine Finset.sum_bij (fun u _ => u.val)
      (fun u _ => Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Units.ext h)
      (fun x hx => ⟨Units.mk0 x (Finset.ne_of_mem_erase hx), Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_u]
  linear_combination hfull

theorem finGaussSum_ne_one_one {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {χ : Fˣ →* Lˣ} (hχ : χ ≠ 1) :
    finGaussSum χ (1 : Multiplicative F →* Lˣ) = 0 := by
  simp only [finGaussSum, MonoidHom.one_apply, Units.val_one, mul_one]
  exact sum_finMulChar_units_ne_one hχ

/-- Multiplicative dilation law `∑ u, χ(u) ψ(a u) = χ⁻¹(a) G(χ, ψ)`. -/
theorem finGaussSum_dilation {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] (χ : Fˣ →* Lˣ) (ψ : Multiplicative F →* Lˣ) (a : Fˣ) :
    ∑ u : Fˣ, (χ u).val * evalFinAddChar ψ (a.val * u.val) =
      (χ⁻¹ a).val * finGaussSum χ ψ := by
  unfold finGaussSum evalFinAddChar
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft a⁻¹)]
  refine Finset.sum_congr rfl fun u _ => ?_
  change (χ (a⁻¹ * u)).val * (ψ (Multiplicative.ofAdd (a.val * (a⁻¹ * u).val))).val =
    (χ⁻¹ a).val * ((χ u).val * (ψ (Multiplicative.ofAdd u.val)).val)
  have hab : a.val * (a⁻¹ * u).val = u.val := by
    rw [← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hab, map_mul, map_inv, MonoidHom.inv_apply, Units.val_mul, mul_assoc]

/-- Additive-conjugation sign `G(χ⁻¹, ψ⁻¹) = χ(-1) G(χ⁻¹, ψ)`. -/
theorem finGaussSum_inv_inv {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] (χ : Fˣ →* Lˣ) (ψ : Multiplicative F →* Lˣ) :
    finGaussSum χ⁻¹ ψ⁻¹ = (χ (-1)).val * finGaussSum χ⁻¹ ψ := by
  have hconj : finGaussSum χ⁻¹ ψ⁻¹ =
      ∑ u : Fˣ, (χ⁻¹ u).val * evalFinAddChar ψ ((-1 : Fˣ).val * u.val) := by
    unfold finGaussSum evalFinAddChar
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Units.val_neg, Units.val_one, neg_one_mul, ofAdd_neg, map_inv, MonoidHom.inv_apply]
  rw [hconj, finGaussSum_dilation χ⁻¹ ψ (-1), mulChar_inv_inv]

/-- **C. F. Gauss's Norm Identity (same additive character):** for every finite field `F`
(including characteristic `2`), every target field `L`, and nontrivial `χ`, `ψ`,
`G(χ, ψ) * G(χ⁻¹, ψ) = χ(-1) * q`. -/
theorem finGaussSum_mul_inv_left {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {χ : Fˣ →* Lˣ} {ψ : Multiplicative F →* Lˣ} (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    finGaussSum χ ψ * finGaussSum χ⁻¹ ψ = (χ (-1)).val * (Fintype.card F : L) := by
  have hswap : finGaussSum χ ψ * finGaussSum χ⁻¹ ψ =
      ∑ t : Fˣ, (χ t).val * ∑ v : Fˣ, evalFinAddChar ψ ((t.val + 1) * v.val) := by
    unfold finGaussSum
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans ∑ v : Fˣ, ∑ t : Fˣ, (χ t).val * evalFinAddChar ψ ((t.val + 1) * v.val)
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Equiv.sum_comp (Equiv.mulRight v)]
      refine Finset.sum_congr rfl fun t _ => ?_
      change (χ (t * v)).val * (ψ (Multiplicative.ofAdd (t * v).val)).val *
          ((χ⁻¹ v).val * (ψ (Multiplicative.ofAdd v.val)).val) =
        (χ t).val * evalFinAddChar ψ ((t.val + 1) * v.val)
      have hadd : evalFinAddChar ψ ((t.val + 1) * v.val) =
          (ψ (Multiplicative.ofAdd (t * v).val)).val *
            (ψ (Multiplicative.ofAdd v.val)).val := by
        rw [add_mul, one_mul, evalFinAddChar_add]
        unfold evalFinAddChar
        rw [Units.val_mul]
      have hchi : (χ (t * v)).val * (χ⁻¹ v).val = (χ t).val := by
        rw [map_mul, MonoidHom.inv_apply, Units.val_mul, mul_assoc, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, mul_one]
      rw [hadd]
      linear_combination (ψ (Multiplicative.ofAdd (t * v).val)).val *
        (ψ (Multiplicative.ofAdd v.val)).val * hchi
    · rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_erase_add _ _ (Finset.mem_univ (-1 : Fˣ))]
  have hneg1 : ∑ v : Fˣ, evalFinAddChar ψ (((-1 : Fˣ).val + 1) * v.val) =
      (Fintype.card F : L) - 1 := by
    simp only [Units.val_neg, Units.val_one, neg_add_cancel, zero_mul, evalFinAddChar_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      card_units_finite_field, cast_card_units_eq]
  have hother : ∀ t ∈ Finset.univ.erase (-1 : Fˣ),
      ∑ v : Fˣ, evalFinAddChar ψ ((t.val + 1) * v.val) = -1 := fun t ht => by
    have ht1_ne : t.val + 1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase ht <| Units.ext <| by
      simp only [Units.val_neg, Units.val_one]; linear_combination h0
    have hd := finGaussSum_dilation (1 : Fˣ →* Lˣ) ψ (Units.mk0 (t.val + 1) ht1_ne)
    simp only [MonoidHom.inv_apply, MonoidHom.one_apply, inv_one, Units.val_one, one_mul] at hd
    exact hd.trans (finGaussSum_one_ne_one hψ)
  have herase_sum : (∑ t ∈ Finset.univ.erase (-1 : Fˣ),
      (χ t).val * ∑ v : Fˣ, evalFinAddChar ψ ((t.val + 1) * v.val)) =
      -(∑ t ∈ Finset.univ.erase (-1 : Fˣ), (χ t).val) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t ht => by rw [hother t ht, mul_neg_one]
  have horth := sum_finMulChar_units_ne_one hχ
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (-1 : Fˣ))] at horth
  rw [herase_sum, hneg1]
  linear_combination -horth

/-- **C. F. Gauss's Exact Norm Identity:** `G(χ, ψ) * G(χ⁻¹, ψ⁻¹) = q` for nontrivial `χ`, `ψ`. -/
theorem finGaussSum_mul_inv {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {χ : Fˣ →* Lˣ} {ψ : Multiplicative F →* Lˣ} (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    finGaussSum χ ψ * finGaussSum χ⁻¹ ψ⁻¹ = (Fintype.card F : L) := by
  rw [finGaussSum_inv_inv χ ψ, ← mul_assoc, mul_comm (finGaussSum χ ψ) ((χ (-1)).val), mul_assoc,
    finGaussSum_mul_inv_left hχ hψ, ← mul_assoc, ← Units.val_mul, ← map_mul, neg_one_mul, neg_neg,
    map_one, Units.val_one, one_mul]

private theorem card_units_even_of_char_ne_two (F : Type u) [Field F] [Fintype F]
    (hF2 : ringChar F ≠ 2) : 2 ∣ Fintype.card F - 1 := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  obtain ⟨_, _, hcardF⟩ := FiniteField.card F (ringChar F)
  have hq_odd : Odd (Fintype.card F) := hcardF ▸ (hp.odd_of_ne_two hF2).pow
  rcases hq_odd with ⟨k, hk⟩
  exact ⟨k, by omega⟩

private theorem finMulChar_quadratic_apply_gen {F : Type u} {L : Type v} [Field F] [Field L]
    {g₀ : Fˣ} (hgen_g₀ : ∀ u : Fˣ, u ∈ Subgroup.zpowers g₀)
    {η : Fˣ →* Lˣ} (hη1 : η ≠ 1) (hη2 : η ^ 2 = 1) : (η g₀).val = -1 := by
  have hsq : ((η g₀).val) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hη2, MonoidHom.one_apply, Units.val_one]
  rcases sq_eq_one_iff.mp hsq with hg1 | hgm1
  · exact absurd ((MonoidHom.eq_iff_eq_on_generator hgen_g₀ _ _).mpr (Units.ext hg1)) hη1
  · exact hgm1

/-- Existence and uniqueness of the nontrivial quadratic character `η : Fˣ →* Lˣ` when
`ringChar F ≠ 2` and `(2 : L) ≠ 0`. -/
theorem existsUnique_finMulChar_quadratic (F : Type u) (L : Type v) [Field F] [Finite F]
    [Field L] (hF2 : ringChar F ≠ 2) (hL2 : (2 : L) ≠ 0) :
    ∃! η : Fˣ →* Lˣ, η ≠ 1 ∧ η ^ 2 = 1 := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨g₀, hord_g₀, hgen_g₀⟩ := exists_cyclic_gen_units F
  have hM_even : 2 ∣ Fintype.card F - 1 := card_units_even_of_char_ne_two F hF2
  have hneg1_L_ne : (-1 : Lˣ) ≠ 1 := fun h1 => hL2 <| by
    have hv : (-1 : L) = 1 := congrArg Units.val h1; linear_combination -hv
  have hord_neg1_L : orderOf (-1 : Lˣ) = 2 :=
    orderOf_eq_prime (by rw [neg_one_sq]) hneg1_L_ne
  have hdvd_g₀ : orderOf (-1 : Lˣ) ∣ orderOf g₀ := by rw [hord_neg1_L, hord_g₀]; exact hM_even
  let η₀ : Fˣ →* Lˣ := monoidHomOfForallMemZpowers hgen_g₀ hdvd_g₀
  have hη₀_gen : η₀ g₀ = -1 := monoidHomOfForallMemZpowers_apply_gen hgen_g₀ hdvd_g₀
  have hη₀_ne : η₀ ≠ 1 := fun h1 =>
    hneg1_L_ne (hη₀_gen.symm.trans (congrArg (fun f : Fˣ →* Lˣ => f g₀) h1))
  have hη₀_sq : η₀ ^ 2 = 1 := (MonoidHom.eq_iff_eq_on_generator hgen_g₀ _ _).mpr <| by
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, hη₀_gen, neg_one_sq]
  refine ⟨η₀, ⟨hη₀_ne, hη₀_sq⟩, fun η ⟨hη1, hη2⟩ => ?_⟩
  apply (MonoidHom.eq_iff_eq_on_generator hgen_g₀ _ _).mpr
  rw [hη₀_gen]; exact Units.ext (finMulChar_quadratic_apply_gen hgen_g₀ hη1 hη2)

/-- Value at `-1` of any nontrivial quadratic character `η : Fˣ →* Lˣ` in odd characteristic. -/
theorem finMulChar_quadratic_neg_one {F : Type u} {L : Type v} [Field F] [Fintype F] [Field L]
    (hF2 : ringChar F ≠ 2) {η : Fˣ →* Lˣ} (hη1 : η ≠ 1) (hη2 : η ^ 2 = 1) :
    (η (-1)).val = (-1 : L) ^ ((Fintype.card F - 1) / 2) := by
  obtain ⟨g₀, hord_g₀, hgen_g₀⟩ := exists_cyclic_gen_units F
  set M := Fintype.card F - 1
  have hM_even : 2 ∣ M := card_units_even_of_char_ne_two F hF2
  have hη_gen : (η g₀).val = -1 := finMulChar_quadratic_apply_gen hgen_g₀ hη1 hη2
  have hneg1_eq_pow : (-1 : Fˣ) = g₀ ^ (M / 2) := by
    have hpow_sq : (g₀ ^ (M / 2)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hM_even, ← hord_g₀, pow_orderOf_eq_one]
    have hval_sq : ((g₀ ^ (M / 2)).val) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hpow_sq, Units.val_one]
    rcases sq_eq_one_iff.mp hval_sq with hp1 | hm1
    · exfalso
      have hdvdM : orderOf g₀ ∣ M / 2 := orderOf_dvd_of_pow_eq_one (Units.ext hp1)
      rw [hord_g₀] at hdvdM
      rcases hM_even with ⟨k, hk⟩
      have hM_pos : 1 ≤ M := Nat.sub_pos_of_lt Fintype.one_lt_card
      have hle : M ≤ M / 2 := Nat.le_of_dvd (by omega) hdvdM
      omega
    · exact (Units.ext hm1).symm
  rw [hneg1_eq_pow, map_pow, Units.val_pow_eq_pow_val, hη_gen]

/-- **Quadratic Gauss Sum Law (Gauss 1801/1811):** for any odd-characteristic finite field `F`,
any nontrivial quadratic character `η : Fˣ →* Lˣ`, and any nontrivial additive character `ψ`,
`(finGaussSum η ψ) ^ 2 = (-1) ^ ((q - 1) / 2) * q`. -/
theorem finGaussSum_quadratic_sq {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] (hF2 : ringChar F ≠ 2) {η : Fˣ →* Lˣ} (hη1 : η ≠ 1) (hη2 : η ^ 2 = 1)
    {ψ : Multiplicative F →* Lˣ} (hψ : ψ ≠ 1) :
    (finGaussSum η ψ) ^ 2 = (-1 : L) ^ ((Fintype.card F - 1) / 2) * (Fintype.card F : L) := by
  have hinv : η⁻¹ = η := (mulChar_eq_inv_of_mul_eq_one (by rw [← sq]; exact hη2)).symm
  have hmul := finGaussSum_mul_inv_left hη1 hψ
  rw [hinv, ← sq, finMulChar_quadratic_neg_one hF2 hη1 hη2] at hmul
  exact hmul

/-! ### Multi-variable Jacobi sums -/

/-- Multi-variable Jacobi sum on the affine hyperplane `∑ i : Fin k, x i = c` in `F ^ k`. -/
@[expose] def finJacobiSumAt {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {k : ℕ} (c : F) (χ : Fin k → (Fˣ →* Lˣ)) : L :=
  ∑ x : Fin k → F, if ∑ i : Fin k, x i = c then ∏ i : Fin k, evalFinMulChar (χ i) (x i) else 0

/-- Standard `k`-variable Jacobi sum `J(χ₀, …, χ_{k-1}) = ∑_{x₀ + ⋯ + x_{k-1} = 1} ∏ χ_i(x_i)`. -/
@[expose] def finJacobiSum {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {k : ℕ} (χ : Fin k → (Fˣ →* Lˣ)) : L :=
  finJacobiSumAt (1 : F) χ

/-- Homogeneous `k`-variable Jacobi sum
`J₀(χ₀, …, χ_{k-1}) = ∑_{x₀ + ⋯ + x_{k-1} = 0} ∏ χ_i(x_i)`. -/
@[expose] def finJacobiSumZero {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {k : ℕ} (χ : Fin k → (Fˣ →* Lˣ)) : L :=
  finJacobiSumAt (0 : F) χ

theorem finJacobiSum_fin0 {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] (χ₀ : Fin 0 → (Fˣ →* Lˣ)) : finJacobiSum χ₀ = 0 := by
  unfold finJacobiSum finJacobiSumAt
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one, ↓reduceIte, Finset.sum_const_zero]

theorem finJacobiSumZero_fin0 {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] (χ₀ : Fin 0 → (Fˣ →* Lˣ)) : finJacobiSumZero χ₀ = 1 := by
  unfold finJacobiSumZero finJacobiSumAt
  simp only [Finset.univ_eq_empty, Finset.sum_empty, ↓reduceIte, Finset.prod_empty,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_smul]

theorem finJacobiSum_fin1 {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] (χ₁ : Fin 1 → (Fˣ →* Lˣ)) : finJacobiSum χ₁ = 1 := by
  unfold finJacobiSum finJacobiSumAt
  rw [Fintype.sum_eq_single (fun _ => (1 : F))]
  · simp only [Fin.sum_univ_one, ↓reduceIte, Fin.prod_univ_one, evalFinMulChar_one]
  · intro x hx
    apply ite_eq_right
    intro hs
    apply hx
    funext i
    rw [Fin.eq_zero i]
    simpa only [Fin.sum_univ_one] using hs

theorem finJacobiSumZero_fin1 {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] (χ₁ : Fin 1 → (Fˣ →* Lˣ)) : finJacobiSumZero χ₁ = 0 := by
  unfold finJacobiSumZero finJacobiSumAt
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with hs
  · rw [Fin.sum_univ_one] at hs
    rw [Fin.prod_univ_one, hs, evalFinMulChar_zero]
  · rfl

/-- Unit scaling law `J_a(χ) = (∏ i, χ i)(a) * J(χ)` for `a : Fˣ`. -/
theorem finJacobiSumAt_unit_smul {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {k : ℕ} (χ : Fin k → (Fˣ →* Lˣ)) (a : Fˣ) :
    finJacobiSumAt a.val χ = ((∏ i : Fin k, χ i) a).val * finJacobiSum χ := by
  unfold finJacobiSum finJacobiSumAt
  rw [Finset.mul_sum]
  let e : (Fin k → F) ≃ (Fin k → F) :=
    { toFun := fun y i => a.val * y i
      invFun := fun x i => a⁻¹.val * x i
      left_inv := fun y => funext fun i => by simp only [← mul_assoc, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun x => funext fun i => by simp only [← mul_assoc, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_mul] }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsum_iff : (∑ i : Fin k, e y i = a.val) ↔ (∑ i : Fin k, y i = 1) := by
    simp only [e, Equiv.coe_fn_mk, ← Finset.mul_sum]
    exact ⟨fun h => mul_left_cancel₀ a.ne_zero (h.trans (mul_one a.val).symm),
      fun h => by rw [h, mul_one]⟩
  by_cases hy : ∑ i : Fin k, y i = 1
  · rw [ite_eq_left (hsum_iff.mpr hy), ite_eq_left hy]
    have hprod_a : ((∏ i : Fin k, χ i) a).val = ∏ i : Fin k, evalFinMulChar (χ i) a.val := by
      rw [MonoidHom.finsetProd_apply, ← Units.coeHom_apply, map_prod]
      exact Finset.prod_congr rfl fun i _ => (evalFinMulChar_units (χ i) a).symm
    rw [hprod_a, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => evalFinMulChar_mul (χ i) a.val (y i)
  · rw [ite_eq_right (mt hsum_iff.mp hy), ite_eq_right hy, mul_zero]

/-- **Universal Gauss–Jacobi Master Identity** (valid for ALL `k : ℕ`, ALL `χ`, and ALL `ψ`):
`∏ i, G(χ i, ψ) = J₀(χ) + J(χ) * G(∏ i, χ i, ψ)`. -/
theorem prod_finGaussSum_eq_jacobi_master {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] {k : ℕ} (χ : Fin k → (Fˣ →* Lˣ))
    (ψ : Multiplicative F →* Lˣ) :
    ∏ i : Fin k, finGaussSum (χ i) ψ =
      finJacobiSumZero χ + finJacobiSum χ * finGaussSum (∏ i : Fin k, χ i) ψ := by
  have hexp : ∏ i : Fin k, finGaussSum (χ i) ψ =
      ∑ x : Fin k → F, (∏ i : Fin k, evalFinMulChar (χ i) (x i)) *
        evalFinAddChar ψ (∑ i : Fin k, x i) := by
    simp_rw [finGaussSum_eq_sum_univ]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    unfold evalFinAddChar
    rw [← Units.coeHom_apply, ofAdd_sum, map_prod ψ, map_prod (Units.coeHom L)]
    rfl
  have hgroup : ∑ x : Fin k → F, (∏ i : Fin k, evalFinMulChar (χ i) (x i)) *
        evalFinAddChar ψ (∑ i : Fin k, x i) =
      ∑ c : F, finJacobiSumAt c χ * evalFinAddChar ψ c := by
    unfold finJacobiSumAt
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (∑ i : Fin k, x i)]
    · simp only [↓reduceIte]
    · intro c _ hc
      simp only [hc.symm, ↓reduceIte, zero_mul]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  rw [hexp, hgroup, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)), add_comm]
  congr 1
  · rw [evalFinAddChar_zero, mul_one]; rfl
  · have hunits : ∑ c ∈ Finset.univ.erase (0 : F), finJacobiSumAt c χ * evalFinAddChar ψ c =
        ∑ a : Fˣ, finJacobiSumAt a.val χ * evalFinAddChar ψ a.val := by
      refine Finset.sum_bij (fun c hc => Units.mk0 c (Finset.ne_of_mem_erase hc))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Units.val h)
        (fun a _ => ⟨a.val, Finset.mem_erase.mpr ⟨a.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hunits]
    unfold finGaussSum evalFinAddChar
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [finJacobiSumAt_unit_smul]
    ring

private theorem sum_finJacobiSumAt_eq_zero {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] {k : ℕ} (hk : 1 ≤ k) {χ : Fin k → (Fˣ →* Lˣ)}
    (hnt : ∀ i : Fin k, χ i ≠ 1) :
    finJacobiSumZero χ + finJacobiSum χ * ∑ a : Fˣ, ((∏ i : Fin k, χ i) a).val = 0 := by
  have hm := prod_finGaussSum_eq_jacobi_master χ (1 : Multiplicative F →* Lˣ)
  have hlhs : ∏ i : Fin k, finGaussSum (χ i) (1 : Multiplicative F →* Lˣ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) (finGaussSum_ne_one_one (hnt ⟨0, hk⟩))
  have hrhs : finGaussSum (∏ i : Fin k, χ i) (1 : Multiplicative F →* Lˣ) =
      ∑ a : Fˣ, ((∏ i : Fin k, χ i) a).val := by
    unfold finGaussSum
    simp only [MonoidHom.one_apply, Units.val_one, mul_one]
  rw [hlhs, hrhs] at hm
  exact hm.symm

/-- Pushforward of a multiplicative character along a field homomorphism `φ : L →+* K`. -/
@[expose] def mapMulChar {F : Type u} {L : Type v} {K : Type*} [Field F] [Field L] [Field K]
    (φ : L →+* K) (χ : Fˣ →* Lˣ) : Fˣ →* Kˣ :=
  (Units.map φ.toMonoidHom).comp χ

theorem mapMulChar_ne_one {F : Type u} {L : Type v} {K : Type*} [Field F] [Field L]
    [Field K] (φ : L →+* K) (χ : Fˣ →* Lˣ) (hχ : χ ≠ 1) :
    mapMulChar φ χ ≠ 1 := by
  intro h1
  apply hχ
  refine MonoidHom.ext fun u => Units.ext (φ.injective ?_)
  have hu : φ (χ u).val = 1 := congrArg (fun f : Fˣ →* Kˣ => (f u).val) h1
  simpa only [MonoidHom.one_apply, Units.val_one, map_one] using hu

private theorem mapMulChar_prod {F : Type u} {L : Type v} {K : Type*} [Field F] [Field L]
    [Field K] (φ : L →+* K) {k : ℕ} (χ : Fin k → (Fˣ →* Lˣ)) :
    (∏ i : Fin k, mapMulChar φ (χ i)) = mapMulChar φ (∏ i : Fin k, χ i) := by
  refine MonoidHom.ext fun u => Units.ext ?_
  simp only [MonoidHom.finsetProd_apply, mapMulChar, MonoidHom.comp_apply]
  change (Units.coeHom K (∏ x : Fin k, Units.map φ.toMonoidHom (χ x u))) =
    φ (Units.coeHom L (∏ x : Fin k, χ x u))
  rw [map_prod, map_prod, map_prod]
  rfl

theorem mapMulChar_tuple_nondeg {F : Type u} {L : Type v} {K : Type*} [Field F]
    [Field L] [Field K] (φ : L →+* K) {k : ℕ} {χ : Fin k → (Fˣ →* Lˣ)}
    (hnt : ∀ i : Fin k, χ i ≠ 1) (hprod : ∏ i : Fin k, χ i ≠ 1) :
    (∀ i : Fin k, mapMulChar φ (χ i) ≠ 1) ∧
      (∏ i : Fin k, mapMulChar φ (χ i)) ≠ 1 :=
  ⟨fun i => mapMulChar_ne_one φ (χ i) (hnt i),
   (mapMulChar_prod φ χ).symm ▸ mapMulChar_ne_one φ (∏ i : Fin k, χ i) hprod⟩

theorem fin_init_mulChar_nondeg {G : Type*} {H : Type*} [CommGroup G] [CommGroup H]
    {n : ℕ} {χ : Fin (n + 1) → (G →* H)}
    (hnt : ∀ i : Fin (n + 1), χ i ≠ 1) (hprod : ∏ i : Fin (n + 1), χ i = 1) :
    (∀ i : Fin n, Fin.init χ i ≠ 1) ∧
      (∏ i : Fin n, Fin.init χ i = (χ (Fin.last n))⁻¹) ∧
      (∏ i : Fin n, Fin.init χ i ≠ 1) := by
  have hp : ∏ i : Fin n, Fin.init χ i = (χ (Fin.last n))⁻¹ := by
    apply mulChar_eq_inv_of_mul_eq_one
    change (∏ i : Fin n, χ i.castSucc) * χ (Fin.last n) = 1
    rwa [← Fin.prod_univ_castSucc]
  exact ⟨fun i => hnt i.castSucc, hp, hp ▸ mulChar_inv_ne_one (hnt (Fin.last n))⟩

theorem map_finJacobiSumAt {F : Type u} {L : Type v} {K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field L] [Field K] (φ : L →+* K) {k : ℕ} (c : F)
    (χ : Fin k → (Fˣ →* Lˣ)) :
    φ (finJacobiSumAt c χ) = finJacobiSumAt c (fun i => mapMulChar φ (χ i)) := by
  unfold finJacobiSumAt
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hs
  · rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold evalFinMulChar
    split_ifs with hx
    · exact map_zero φ
    · rfl
  · exact map_zero φ

/-- Vanishing of the homogeneous Jacobi sum when `∏ χ i ≠ 1`. -/
theorem finJacobiSumZero_eq_zero_of_prod_ne_one {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] {k : ℕ} (hk : 1 ≤ k) {χ : Fin k → (Fˣ →* Lˣ)}
    (hnt : ∀ i : Fin k, χ i ≠ 1) (hprod : ∏ i : Fin k, χ i ≠ 1) :
    finJacobiSumZero χ = 0 := by
  have hsum := sum_finJacobiSumAt_eq_zero hk hnt
  rw [sum_finMulChar_units_ne_one hprod, mul_zero, add_zero] at hsum
  exact hsum

/-- Non-degenerate multi-variable Gauss–Jacobi factorization (`∏ χ i ≠ 1`). -/
theorem prod_finGaussSum_eq_mul_finJacobiSum {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] {k : ℕ} (hk : 1 ≤ k) {χ : Fin k → (Fˣ →* Lˣ)}
    (hnt : ∀ i : Fin k, χ i ≠ 1) (hprod : ∏ i : Fin k, χ i ≠ 1)
    (ψ : Multiplicative F →* Lˣ) :
    ∏ i : Fin k, finGaussSum (χ i) ψ = finGaussSum (∏ i : Fin k, χ i) ψ * finJacobiSum χ := by
  rw [prod_finGaussSum_eq_jacobi_master χ ψ, finJacobiSumZero_eq_zero_of_prod_ne_one hk hnt hprod,
    zero_add, mul_comm]

/-- Exact algebraic norm `J(χ) * J(χ⁻¹) = q ^ (k - 1)` for non-degenerate `χ` over any `CharZero`
field `L`. -/
theorem finJacobiSum_mul_inv_nondeg {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] [CharZero L] {k : ℕ} (hk : 1 ≤ k)
    {χ : Fin k → (Fˣ →* Lˣ)} (hnt : ∀ i : Fin k, χ i ≠ 1) (hprod : ∏ i : Fin k, χ i ≠ 1) :
    finJacobiSum χ * finJacobiSum (fun i => (χ i)⁻¹) = (Fintype.card F : L) ^ (k - 1) := by
  let K := AlgebraicClosure L
  let φ : L →+* K := algebraMap L K
  let χK : Fin k → (Fˣ →* Kˣ) := fun i => mapMulChar φ (χ i)
  obtain ⟨hntK, hprodK⟩ := mapMulChar_tuple_nondeg φ hnt hprod
  have hntK_inv : ∀ i : Fin k, (χK i)⁻¹ ≠ 1 := fun i => mulChar_inv_ne_one (hntK i)
  have hprodK_inv : ∏ i : Fin k, (χK i)⁻¹ ≠ 1 := by
    rw [mulChar_prod_inv]; exact mulChar_inv_ne_one hprodK
  obtain ⟨ψ, hψ⟩ := exists_finAddChar_ne_one F K
  have hf1 := prod_finGaussSum_eq_mul_finJacobiSum hk hntK hprodK ψ
  have hf2 := prod_finGaussSum_eq_mul_finJacobiSum hk hntK_inv hprodK_inv ψ⁻¹
  have hlhs_prod : (∏ i : Fin k, finGaussSum (χK i) ψ) *
      (∏ i : Fin k, finGaussSum (χK i)⁻¹ ψ⁻¹) = (Fintype.card F : K) ^ k := by
    rw [← Finset.prod_mul_distrib]
    have hcongr : (∏ i : Fin k, finGaussSum (χK i) ψ * finGaussSum (χK i)⁻¹ ψ⁻¹) =
        ∏ _i : Fin k, (Fintype.card F : K) :=
      Finset.prod_congr rfl fun i _ => finGaussSum_mul_inv (hntK i) hψ
    rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrhs_prod : (finGaussSum (∏ i : Fin k, χK i) ψ * finJacobiSum χK) *
      (finGaussSum (∏ i : Fin k, (χK i)⁻¹) ψ⁻¹ * finJacobiSum (fun i => (χK i)⁻¹)) =
      (Fintype.card F : K) * (finJacobiSum χK * finJacobiSum (fun i => (χK i)⁻¹)) := by
    rw [mulChar_prod_inv]
    have hgnorm := finGaussSum_mul_inv hprodK hψ
    linear_combination (finJacobiSum χK * finJacobiSum (fun i => (χK i)⁻¹)) * hgnorm
  have hq_ne0 : (Fintype.card F : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero Fintype.card_ne_zero).ne'
  have hpow_split :
      (Fintype.card F : K) ^ k = (Fintype.card F : K) * (Fintype.card F : K) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hK_eq : finJacobiSum χK * finJacobiSum (fun i => (χK i)⁻¹) =
      (Fintype.card F : K) ^ (k - 1) :=
    mul_left_cancel₀ hq_ne0 (by rw [← hrhs_prod, ← hf1, ← hf2, hlhs_prod, hpow_split])
  apply φ.injective
  unfold finJacobiSum at hK_eq ⊢
  rw [map_mul, map_pow, map_natCast, map_finJacobiSumAt φ 1 χ,
    map_finJacobiSumAt φ 1 (fun i => (χ i)⁻¹)]
  have hinv_map : (fun i => mapMulChar φ (χ i)⁻¹) = (fun i => (χK i)⁻¹) := funext fun i =>
    MonoidHom.ext fun u => Units.ext <| by
      change φ ((χ i u)⁻¹).val = ((χK i u)⁻¹).val
      rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀ φ]; rfl
  rwa [hinv_map]

/-- Reduction of the homogeneous Jacobi sum `J₀(χ)` to the `(n)`-variable `J(Fin.init χ)`. -/
theorem finJacobiSumZero_eq_pred_mul_init {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] {n : ℕ} {χ : Fin (n + 1) → (Fˣ →* Lˣ)}
    (hprod : ∏ i : Fin (n + 1), χ i = 1) :
    finJacobiSumZero χ =
      ((Fintype.card F : L) - 1) * (χ (Fin.last n) (-1)).val * finJacobiSum (Fin.init χ) := by
  have hinit_prod : ∏ i : Fin n, Fin.init χ i = (χ (Fin.last n))⁻¹ := by
    apply mulChar_eq_inv_of_mul_eq_one
    change (∏ i : Fin n, χ i.castSucc) * χ (Fin.last n) = 1
    rwa [← Fin.prod_univ_castSucc]
  unfold finJacobiSumZero finJacobiSumAt
  let eqv : (Fin n → F) × F ≃ (Fin (n + 1) → F) :=
    { toFun := fun p => Fin.snoc p.fst p.snd
      invFun := fun x => (Fin.init x, x (Fin.last n))
      left_inv := fun p => Prod.ext (by simp only [Fin.init_snoc]) (by simp only [Fin.snoc_last])
      right_inv := fun x => Fin.snoc_init_self x }
  rw [← Equiv.sum_comp eqv]
  trans ∑ z : F, ∑ y : Fin n → F,
      if (∑ i : Fin n, y i) + z = 0 then
        (∏ i : Fin n, evalFinMulChar (Fin.init χ i) (y i)) *
          evalFinMulChar (χ (Fin.last n)) z else 0
  · refine ((Fintype.sum_prod_type' fun y z =>
        if ∑ i : Fin (n + 1), eqv (y, z) i = 0 then
          ∏ i : Fin (n + 1), evalFinMulChar (χ i) (eqv (y, z) i) else 0).trans
        Finset.sum_comm).trans ?_
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by
      simp only [eqv, Equiv.coe_fn_mk, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)),
    Finset.sum_eq_zero (s := Finset.univ)
      (fun y _ => by rw [evalFinMulChar_zero, mul_zero, ite_self]),
    add_zero]
  have hunits : (∑ z ∈ Finset.univ.erase (0 : F), ∑ y : Fin n → F,
      if (∑ i : Fin n, y i) + z = 0 then
        (∏ i : Fin n, evalFinMulChar (Fin.init χ i) (y i)) *
          evalFinMulChar (χ (Fin.last n)) z else 0) =
      ∑ _a : Fˣ, (χ (Fin.last n) (-1)).val * finJacobiSum (Fin.init χ) := by
    refine Finset.sum_bij (fun z hz => -Units.mk0 z (Finset.ne_of_mem_erase hz))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Units.val (neg_inj.mp h))
      (fun a _ => ⟨(-a).val, Finset.mem_erase.mpr ⟨(-a).ne_zero, Finset.mem_univ _⟩,
        Units.ext (by change -(Units.mk0 (-a).val _) = a.val; rw [Units.mk0_val, Units.val_neg,
          neg_neg])⟩)
      (fun z hz => ?_)
    set a : Fˣ := -Units.mk0 z (Finset.ne_of_mem_erase hz)
    have hz_eq : z = (-a).val := by
      change z = (- -Units.mk0 z (Finset.ne_of_mem_erase hz)).val; rw [neg_neg]; rfl
    have hterm : ∀ y : Fin n → F,
        (if (∑ i : Fin n, y i) + z = 0 then
          (∏ i : Fin n, evalFinMulChar (Fin.init χ i) (y i)) *
            evalFinMulChar (χ (Fin.last n)) z else 0) =
        (if ∑ i : Fin n, y i = a.val then
          ∏ i : Fin n, evalFinMulChar (Fin.init χ i) (y i) else 0) *
          evalFinMulChar (χ (Fin.last n)) (-a).val := fun y => by
      have hcond : ((∑ i : Fin n, y i) + z = 0) ↔ (∑ i : Fin n, y i = a.val) := by
        rw [hz_eq, Units.val_neg]; constructor <;> intro h <;> linear_combination h
      by_cases hy : ∑ i : Fin n, y i = a.val
      · rw [ite_eq_left (hcond.mpr hy), ite_eq_left hy, hz_eq]
      · rw [ite_eq_right (mt hcond.mp hy), ite_eq_right hy, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul]
    change finJacobiSumAt a.val (Fin.init χ) * evalFinMulChar (χ (Fin.last n)) (-a).val = _
    rw [finJacobiSumAt_unit_smul (Fin.init χ) a, hinit_prod, evalFinMulChar_units]
    have hneg_a : (-a : Fˣ) = (-1 : Fˣ) * a := Units.ext (neg_one_mul a.val).symm
    rw [hneg_a, map_mul, MonoidHom.inv_apply, Units.val_mul]
    have hcancel : ((χ (Fin.last n) a)⁻¹).val * (χ (Fin.last n) a).val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    linear_combination (χ (Fin.last n) (-1)).val * finJacobiSum (Fin.init χ) * hcancel
  rw [hunits, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_units_finite_field,
    cast_card_units_eq, mul_assoc]

/-- Homogeneous relation `J₀(χ) = -(q - 1) * J(χ)` when `∏ χ i = 1` and each `χ i ≠ 1`. -/
theorem finJacobiSumZero_eq_neg_pred_mul_finJacobiSum {F : Type u} {L : Type v} [Field F]
    [Fintype F] [DecidableEq F] [Field L] {n : ℕ} {χ : Fin (n + 1) → (Fˣ →* Lˣ)}
    (hnt : ∀ i : Fin (n + 1), χ i ≠ 1) (hprod : ∏ i : Fin (n + 1), χ i = 1) :
    finJacobiSumZero χ = -((Fintype.card F : L) - 1) * finJacobiSum χ := by
  have hs := sum_finJacobiSumAt_eq_zero (Nat.le_add_left 1 n) hnt
  rw [hprod, sum_finMulChar_units_one] at hs
  linear_combination hs

/-- Homogeneous reduction `J(χ) = -χ_n(-1) * J(Fin.init χ)` when `∏ χ i = 1`. -/
theorem finJacobiSum_eq_neg_mul_init {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] [CharZero L] {n : ℕ} {χ : Fin (n + 1) → (Fˣ →* Lˣ)}
    (hnt : ∀ i : Fin (n + 1), χ i ≠ 1) (hprod : ∏ i : Fin (n + 1), χ i = 1) :
    finJacobiSum χ = -(χ (Fin.last n) (-1)).val * finJacobiSum (Fin.init χ) := by
  have hj0_1 := finJacobiSumZero_eq_neg_pred_mul_finJacobiSum hnt hprod
  have hj0_2 := finJacobiSumZero_eq_pred_mul_init hprod
  have hqm1_ne0 : ((Fintype.card F : L) - 1) ≠ 0 := by
    rw [← cast_card_units_eq F L]
    exact Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  apply mul_left_cancel₀ hqm1_ne0
  linear_combination hj0_1 - hj0_2

/-- Homogeneous Gauss–Jacobi factorization `∏ G(χ i, ψ) = -q * J(χ)` for `∏ χ i = 1`, `ψ ≠ 1`. -/
theorem prod_finGaussSum_eq_neg_card_mul_finJacobiSum {F : Type u} {L : Type v} [Field F]
    [Fintype F] [DecidableEq F] [Field L] {n : ℕ} {χ : Fin (n + 1) → (Fˣ →* Lˣ)}
    (hnt : ∀ i : Fin (n + 1), χ i ≠ 1) (hprod : ∏ i : Fin (n + 1), χ i = 1)
    {ψ : Multiplicative F →* Lˣ} (hψ : ψ ≠ 1) :
    ∏ i : Fin (n + 1), finGaussSum (χ i) ψ = -(Fintype.card F : L) * finJacobiSum χ := by
  have hm := prod_finGaussSum_eq_jacobi_master χ ψ
  rw [hprod, finGaussSum_one_ne_one hψ, finJacobiSumZero_eq_neg_pred_mul_finJacobiSum hnt hprod]
    at hm
  linear_combination hm

/-- Homogeneous Gauss–Jacobi factorization `∏ G(χ i, ψ) = q * χ_n(-1) * J(Fin.init χ)`. -/
theorem prod_finGaussSum_eq_card_mul_init {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] [CharZero L] {n : ℕ} {χ : Fin (n + 1) → (Fˣ →* Lˣ)}
    (hnt : ∀ i : Fin (n + 1), χ i ≠ 1) (hprod : ∏ i : Fin (n + 1), χ i = 1)
    {ψ : Multiplicative F →* Lˣ} (hψ : ψ ≠ 1) :
    ∏ i : Fin (n + 1), finGaussSum (χ i) ψ =
      (Fintype.card F : L) * (χ (Fin.last n) (-1)).val * finJacobiSum (Fin.init χ) := by
  rw [prod_finGaussSum_eq_neg_card_mul_finJacobiSum hnt hprod hψ,
    finJacobiSum_eq_neg_mul_init hnt hprod]
  ring

/-- Exact algebraic norm `J(Fin.init χ) * J((Fin.init χ)⁻¹) = q ^ (n - 1)` in the homogeneous
case. -/
theorem finJacobiSum_init_mul_inv_homog {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] [CharZero L] {n : ℕ} (hn : 1 ≤ n)
    {χ : Fin (n + 1) → (Fˣ →* Lˣ)} (hnt : ∀ i : Fin (n + 1), χ i ≠ 1)
    (hprod : ∏ i : Fin (n + 1), χ i = 1) :
    finJacobiSum (Fin.init χ) * finJacobiSum (fun i => (Fin.init χ i)⁻¹) =
      (Fintype.card F : L) ^ (n - 1) := by
  obtain ⟨hinit_nt, _, hinit_prod_ne⟩ := fin_init_mulChar_nondeg hnt hprod
  exact finJacobiSum_mul_inv_nondeg hn hinit_nt hinit_prod_ne

/-- Exact algebraic norm `J(χ) * J(χ⁻¹) = q ^ (n - 1)` for homogeneous `χ` (`∏ χ i = 1`). -/
theorem finJacobiSum_mul_inv_homog {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] [CharZero L] {n : ℕ} (hn : 1 ≤ n)
    {χ : Fin (n + 1) → (Fˣ →* Lˣ)} (hnt : ∀ i : Fin (n + 1), χ i ≠ 1)
    (hprod : ∏ i : Fin (n + 1), χ i = 1) :
    finJacobiSum χ * finJacobiSum (fun i => (χ i)⁻¹) = (Fintype.card F : L) ^ (n - 1) := by
  have hprod_inv : ∏ i : Fin (n + 1), (χ i)⁻¹ = 1 := by
    rw [mulChar_prod_inv]
    exact MonoidHom.ext fun u => by rw [MonoidHom.inv_apply, hprod, MonoidHom.one_apply, inv_one]
  have hnt_inv : ∀ i : Fin (n + 1), (χ i)⁻¹ ≠ 1 := fun i => mulChar_inv_ne_one (hnt i)
  have hj_rel := finJacobiSum_eq_neg_mul_init hnt hprod
  have hj_rel_inv := finJacobiSum_eq_neg_mul_init hnt_inv hprod_inv
  have hnorm_init := finJacobiSum_init_mul_inv_homog hn hnt hprod
  have hsign_cancel : (-(χ (Fin.last n) (-1)).val) * (-((χ (Fin.last n))⁻¹ (-1)).val) = 1 := by
    rw [neg_mul_neg, MonoidHom.inv_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [hj_rel, hj_rel_inv]
  have hinit_inv_eq : (Fin.init fun i => (χ i)⁻¹) = (fun i => (Fin.init χ i)⁻¹) := rfl
  rw [hinit_inv_eq]
  linear_combination finJacobiSum (Fin.init χ) * finJacobiSum (fun i => (Fin.init χ i)⁻¹) *
    hsign_cancel + hnorm_init

end Cslib.NumberTheory.GaussJacobiAndWeil

end
