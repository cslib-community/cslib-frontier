/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.TraceAndGaussSums

import CslibFrontier.Tactic.FinsetCard

/-!
# Kloosterman Moments and Salié's (1931) Exact Twisted Evaluation

This module defines the Kloosterman sum `kloostermanSum` and the Salié twisted Kloosterman sum
`salieSum` over an arbitrary finite field `F`, and establishes:

* Symmetry, reality, degenerate `a = 0` value, and exact 1st, 2nd, and 3rd moments of Kloosterman
  sums over every finite field `F` (including characteristics `2` and `3`).
* Salié's (1931) closed-form evaluation of `salieSum` via quadratic Gauss sums and the immediate
  `‖salieSum ψ a b‖ ≤ 2 √|F|` bound in odd characteristic.

## Main results

* `Cslib.NumberTheory.kloostermanSum`, `Cslib.NumberTheory.salieSum`: Kloosterman and Salié sums.
* `Cslib.NumberTheory.kloostermanSum_comm`, `Cslib.NumberTheory.kloostermanSum_one_eq_sum_ite`,
  `Cslib.NumberTheory.kloostermanSum_zero_left`: symmetry, full-field `ite` rewrite, and
  degenerate `a = 0` evaluation shared with the Weil-bound and modular-inverse submodules.
* `Cslib.NumberTheory.kloostermanSum_moments`: combined statement of all symmetry, reality, and
  1st–3rd moment identities.
* `Cslib.NumberTheory.salieSum_eq_and_norm_le`: Salié's exact closed form and `2 √|F|` bound.

## Implementation notes

Breaking the 1st, 2nd, and 3rd Kloosterman moments and the Salié fiber-sum identity into `private`
sub-lemmas keeps each proof focused on a single algebraic reindexing, while preserving the bundled
`kloostermanSum_moments` and `salieSum_eq_and_norm_le` APIs verbatim and avoiding callerless public
exports.

## References

* H. Salié, *Über die Kloostermanschen Summen `S(u, v; q)`*, Math. Z. 34 (1931), 91–109.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloq. Publ. 53, 2004, Ch. 11.
-/

public section

namespace Cslib.NumberTheory

open Finset
open scoped BigOperators

universe u

/-! ### Definitions and elementary symmetries -/

section BasicDefs

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/-- Kloosterman sum `K(a, b; ψ) = ∑ x : Fˣ, ψ (a * x + b * x⁻¹)` over any finite field `F`. -/
@[expose] noncomputable def kloostermanSum (ψ : AddChar F ℂ) (a b : F) : ℂ :=
  ∑ x : Fˣ, ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F))

/-- Salié twisted Kloosterman sum `S(a, b; ψ) = ∑ x : Fˣ, χ₂(x) * ψ(a * x + b * x⁻¹)`. -/
@[expose] noncomputable def salieSum (ψ : AddChar F ℂ) (a b : F) : ℂ :=
  ∑ x : Fˣ, (quadraticChar F (x : F) : ℂ) * ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F))

/-- Symmetry of Kloosterman sums `K(a, b; ψ) = K(b, a; ψ)` via `x ↦ x⁻¹`. -/
theorem kloostermanSum_comm (ψ : AddChar F ℂ) (a b : F) :
    kloostermanSum ψ a b = kloostermanSum ψ b a := by
  dsimp only [kloostermanSum]
  refine Fintype.sum_equiv (Equiv.inv Fˣ) _ _ fun x => ?_
  simp only [Equiv.inv_apply, inv_inv]
  rw [add_comm]

private theorem kloostermanSum_im_eq_zero (ψ : AddChar F ℂ) (a b : F) :
    (kloostermanSum ψ a b).im = 0 := by
  have hstar : star (kloostermanSum ψ a b) = kloostermanSum ψ a b := by
    dsimp only [kloostermanSum]
    rw [star_sum]
    let negEquiv : Fˣ ≃ Fˣ :=
      { toFun := fun x => -x
        invFun := fun x => -x
        left_inv := neg_neg
        right_inv := neg_neg }
    refine Fintype.sum_equiv negEquiv _ _ fun x => ?_
    change star (ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F))) =
      ψ (a * ((-x : Fˣ) : F) + b * (((-x)⁻¹ : Fˣ) : F))
    rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj]
    congr 1
    have hneg_inv : (((-x)⁻¹ : Fˣ) : F) = -((x⁻¹ : Fˣ) : F) := by
      rw [Units.val_inv_eq_inv_val, Units.val_neg, inv_neg, Units.val_inv_eq_inv_val]
    rw [Units.val_neg, hneg_inv]
    ring
  exact Complex.conj_eq_iff_im.mp hstar

/-- Express `kloostermanSum ψ 1 a` as a full-field sum with `0` at `x = 0`. -/
theorem kloostermanSum_one_eq_sum_ite (ψ : AddChar F ℂ) (a : F) :
    (∑ x : F, if x = 0 then (0 : ℂ) else ψ (x + a * x⁻¹)) = kloostermanSum ψ 1 a := by
  dsimp only [kloostermanSum]
  have hu := sum_units_eq_sum_sub_zero (fun x : F => if x = 0 then (0 : ℂ) else ψ (x + a * x⁻¹))
  simp only [↓reduceIte, sub_zero] at hu
  rw [← hu]
  refine sum_congr rfl fun u _ => ?_
  rw [ite_eq_right u.ne_zero, one_mul, Units.val_inv_eq_inv_val]

end BasicDefs

/-! ### Exact 1st, 2nd, and 3rd Kloosterman moments -/

section KloostermanMoments

variable (F : Type u) [Field F] [Fintype F] [DecidableEq F]

/-- Degenerate Kloosterman sum `K(0, b; ψ) = -1` for `b ≠ 0`. -/
theorem kloostermanSum_zero_left {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {b : F} (hb : b ≠ 0) :
    kloostermanSum ψ 0 b = -1 := by
  dsimp only [kloostermanSum]
  simp only [zero_mul, zero_add]
  have hinv_sum : (∑ x : Fˣ, ψ (b * ((x⁻¹ : Fˣ) : F))) = ∑ y : Fˣ, ψ (b * (y : F)) :=
    Fintype.sum_equiv (Equiv.inv Fˣ) _ _ fun _ => rfl
  rw [hinv_sum, sum_units_eq_sum_sub_zero (fun y => ψ (b * y)),
    sum_addChar_mul_left_eq_zero hψ hb, mul_zero, ψ.map_zero_eq_one, zero_sub]

private theorem sum_kloostermanSum {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (b : F) :
    (∑ a : F, kloostermanSum ψ a b) = 0 := by
  dsimp only [kloostermanSum]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  simp_rw [ψ.map_add_eq_mul, ← sum_mul]
  rw [AddChar.sum_mulShift (x : F) (AddChar.IsPrimitive.of_ne_one hψ), Nat.cast_ite,
    Nat.cast_zero, ite_eq_right x.ne_zero, zero_mul]

private theorem sum_norm_sq_kloostermanSum {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (b : F) :
    (∑ a : F, ‖kloostermanSum ψ a b‖ ^ 2) = (Fintype.card F : ℝ) ^ 2 - Fintype.card F := by
  let q := Fintype.card F
  have hC : (∑ a : F, ((‖kloostermanSum ψ a b‖ ^ 2 : ℝ) : ℂ)) =
      (q : ℂ) ^ 2 - (q : ℂ) := by
    have hterm : ∀ a : F,
        ((‖kloostermanSum ψ a b‖ ^ 2 : ℝ) : ℂ) =
          kloostermanSum ψ a b * star (kloostermanSum ψ a b) := by
      intro a
      change _ = kloostermanSum ψ a b * (starRingEnd ℂ) (kloostermanSum ψ a b)
      rw [Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [hterm]
    dsimp only [kloostermanSum]
    simp_rw [star_sum, sum_mul, mul_sum]
    rw [sum_comm]
    have hswap2 :
        (∑ x : Fˣ, ∑ a : F, ∑ y : Fˣ,
            ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F)) *
              star (ψ (a * (y : F) + b * ((y⁻¹ : Fˣ) : F)))) =
          ∑ x : Fˣ, ∑ y : Fˣ,
            ψ (b * (((x⁻¹ : Fˣ) : F) - ((y⁻¹ : Fˣ) : F))) *
              ∑ a : F, ψ (a * ((x : F) - (y : F))) := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj, ← ψ.map_add_eq_mul,
        ← ψ.map_add_eq_mul]
      congr 1
      ring
    rw [hswap2]
    simp_rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ), Nat.cast_ite,
      Nat.cast_zero, sub_eq_zero, Units.ext_iff.symm]
    have hdiag : ∀ x : Fˣ,
        (∑ y : Fˣ, ψ (b * (((x⁻¹ : Fˣ) : F) - ((y⁻¹ : Fˣ) : F))) *
            if x = y then (Fintype.card F : ℂ) else 0) = (q : ℂ) := by
      intro x
      rw [sum_eq_single x]
      · simp [q, ψ.map_zero_eq_one]
      · intro y _ hyx
        rw [ite_eq_right hyx.symm, mul_zero]
      · intro hnot
        exact absurd (mem_univ x) hnot
    simp_rw [hdiag]
    rw [sum_const, card_univ, Fintype.card_units, nsmul_eq_mul]
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    dsimp only [q]
    push_cast [hq1]
    ring
  rw [← Complex.ofReal_sum] at hC
  have hcast_rhs : (q : ℂ) ^ 2 - (q : ℂ) = (((q : ℝ) ^ 2 - (q : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_natCast]
  exact Complex.ofReal_injective (hC.trans hcast_rhs)

private theorem sum_cube_kloostermanSum {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {b : F} (hb : b ≠ 0) :
    (∑ a : F, kloostermanSum ψ a b ^ 3) =
      (Fintype.card F : ℂ) ^ 2 * ((#{t : F | t ^ 2 + t + 1 = 0} : ℂ) - 1) +
        2 * (Fintype.card F : ℂ) := by
  let q := Fintype.card F
  -- Phase 1: expand the cube and use orthogonality in `a` to enforce `x + y + z = 0`.
  have hexp3 : ∀ a : F, kloostermanSum ψ a b ^ 3 =
      ∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ,
        ψ (b * (((x⁻¹ : Fˣ) : F) + ((y⁻¹ : Fˣ) : F) + ((z⁻¹ : Fˣ) : F))) *
          ψ (a * ((x : F) + (y : F) + (z : F))) := by
    intro a
    rw [pow_three]
    dsimp only [kloostermanSum]
    simp_rw [sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hexp3]
  rw [sum_comm]
  have hpull_a :
      (∑ x : Fˣ, ∑ a : F, ∑ y : Fˣ, ∑ z : Fˣ,
          ψ (b * (((x⁻¹ : Fˣ) : F) + ((y⁻¹ : Fˣ) : F) + ((z⁻¹ : Fˣ) : F))) *
            ψ (a * ((x : F) + (y : F) + (z : F)))) =
        ∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ,
          ψ (b * (((x⁻¹ : Fˣ) : F) + ((y⁻¹ : Fˣ) : F) + ((z⁻¹ : Fˣ) : F))) *
            ∑ a : F, ψ (a * ((x : F) + (y : F) + (z : F))) := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => (mul_sum univ _ _).symm
  rw [hpull_a]
  simp_rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ), Nat.cast_ite,
    Nat.cast_zero]
  -- Phase 2: collapse `z = -(x + y)` and reindex `y = x * u` to separate `x` and `u`.
  have hcollapse_z : ∀ x y : Fˣ,
      (∑ z : Fˣ, ψ (b * (((x⁻¹ : Fˣ) : F) + ((y⁻¹ : Fˣ) : F) + ((z⁻¹ : Fˣ) : F))) *
          if (x : F) + (y : F) + (z : F) = 0 then (q : ℂ) else 0) =
        if (x : F) + (y : F) ≠ 0 then
          (q : ℂ) * ψ (b * (((x⁻¹ : Fˣ) : F) + ((y⁻¹ : Fˣ) : F) - ((x : F) + (y : F))⁻¹))
        else 0 := by
    intro x y
    split_ifs with hxy
    · let z₀ : Fˣ := Units.mk0 (-((x : F) + (y : F))) (neg_ne_zero.mpr hxy)
      rw [sum_eq_single z₀]
      · have hz0_eq : (x : F) + (y : F) + (z₀ : F) = 0 := by simp [z₀]
        have hz0_inv : ((z₀⁻¹ : Fˣ) : F) = -((x : F) + (y : F))⁻¹ := by
          rw [Units.val_inv_eq_inv_val]
          change (-((x : F) + (y : F)))⁻¹ = -((x : F) + (y : F))⁻¹
          exact neg_inv.symm
        rw [ite_eq_left hz0_eq, hz0_inv, mul_comm, ← sub_eq_add_neg]
      · intro z _ hzne
        have hsum_ne : (x : F) + (y : F) + (z : F) ≠ 0 := by
          intro h0
          apply hzne
          ext
          simp only [z₀, Units.val_mk0]
          exact eq_neg_of_add_eq_zero_right h0
        rw [ite_eq_right hsum_ne, mul_zero]
      · intro hnot
        exact absurd (mem_univ z₀) hnot
    · push Not at hxy
      refine sum_eq_zero fun z _ => ?_
      have hne : (x : F) + (y : F) + (z : F) ≠ 0 := by
        rw [hxy, zero_add]
        exact z.ne_zero
      rw [ite_eq_right hne, mul_zero]
  rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => hcollapse_z x y]
  have hreindex_y : ∀ x : Fˣ,
      (∑ y : Fˣ, if (x : F) + (y : F) ≠ 0 then
          (q : ℂ) * ψ (b * (((x⁻¹ : Fˣ) : F) + ((y⁻¹ : Fˣ) : F) - ((x : F) + (y : F))⁻¹))
        else 0) =
        ∑ u : Fˣ, if (1 : F) + (u : F) ≠ 0 then
          (q : ℂ) * ψ (b * ((x⁻¹ : Fˣ) : F) *
            (((u : F) ^ 2 + (u : F) + 1) * ((u : F) * (1 + (u : F)))⁻¹))
        else 0 := by
    intro x
    refine (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun u => ?_).symm
    symm
    change (if (x : F) + ↑(x * u) ≠ 0 then
        (q : ℂ) * ψ (b * (((x⁻¹ : Fˣ) : F) + (((x * u)⁻¹ : Fˣ) : F) -
          ((x : F) + ↑(x * u))⁻¹)) else 0) = _
    rw [Units.val_mul]
    have hcond : ((x : F) + (x : F) * (u : F) ≠ 0) ↔ ((1 : F) + (u : F) ≠ 0) := by
      have hfac : (x : F) + (x : F) * (u : F) = (x : F) * (1 + (u : F)) := by ring
      rw [hfac, mul_ne_zero_iff]
      exact ⟨fun h => h.2, fun h => ⟨x.ne_zero, h⟩⟩
    by_cases hu1 : (1 : F) + (u : F) ≠ 0
    · have hx1 : (x : F) + (x : F) * (u : F) ≠ 0 := hcond.mpr hu1
      rw [ite_eq_left hx1, ite_eq_left hu1]
      congr 2
      have hx_ne : (x : F) ≠ 0 := x.ne_zero
      have hu_ne : (u : F) ≠ 0 := u.ne_zero
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp [hx_ne, hu_ne, hu1, hx1]
      ring
    · have hx1 : ¬ ((x : F) + (x : F) * (u : F) ≠ 0) := fun h => hu1 (hcond.mp h)
      rw [ite_eq_right hx1, ite_eq_right hu1]
  simp_rw [hreindex_y]
  rw [sum_comm]
  -- Phase 3: evaluate the inner sum over `x : Fˣ` by whether `u ^ 2 + u + 1 = 0`.
  let S_good : Finset Fˣ := univ.filter fun u : Fˣ => (1 : F) + (u : F) ≠ 0
  have hsum_u :
      (∑ u : Fˣ, ∑ x : Fˣ,
          if (1 : F) + (u : F) ≠ 0 then
            (q : ℂ) * ψ (b * ((x⁻¹ : Fˣ) : F) *
              (((u : F) ^ 2 + (u : F) + 1) * ((u : F) * (1 + (u : F)))⁻¹))
          else 0) =
        ∑ u ∈ S_good, (q : ℂ) *
          if (u : F) ^ 2 + (u : F) + 1 = 0 then ((q - 1 : ℕ) : ℂ) else -1 := by
    rw [← sum_filter_add_sum_filter_not univ (fun u : Fˣ => (1 : F) + (u : F) ≠ 0)]
    have hbad :
        (∑ u ∈ univ.filter (fun u : Fˣ => ¬ ((1 : F) + (u : F) ≠ 0)),
            ∑ x : Fˣ, if (1 : F) + (u : F) ≠ 0 then
              (q : ℂ) * ψ (b * ((x⁻¹ : Fˣ) : F) *
                (((u : F) ^ 2 + (u : F) + 1) * ((u : F) * (1 + (u : F)))⁻¹))
            else 0) = 0 := by
      refine sum_eq_zero fun u hu => sum_eq_zero fun x _ => ?_
      have hnot : ¬ ((1 : F) + (u : F) ≠ 0) := (mem_filter.mp hu).2
      simp only [hnot, ↓reduceIte]
    rw [hbad, add_zero]
    refine sum_congr rfl fun u hu => ?_
    have hu1 : (1 : F) + (u : F) ≠ 0 := (mem_filter.mp hu).2
    simp_rw [ite_eq_left hu1]
    rw [← mul_sum]
    congr 1
    let w : F := b * (((u : F) ^ 2 + (u : F) + 1) * ((u : F) * (1 + (u : F)))⁻¹)
    have hinv_x :
        (∑ x : Fˣ, ψ (b * ((x⁻¹ : Fˣ) : F) *
            (((u : F) ^ 2 + (u : F) + 1) * ((u : F) * (1 + (u : F)))⁻¹))) =
          ∑ y : Fˣ, ψ (w * (y : F)) := by
      refine Fintype.sum_equiv (Equiv.inv Fˣ) _ _ fun y => ?_
      simp only [Equiv.inv_apply, w]
      congr 1
      ring
    rw [hinv_x]
    by_cases hquad : (u : F) ^ 2 + (u : F) + 1 = 0
    · have hw0 : w = 0 := by
        dsimp only [w]
        rw [hquad, zero_mul, mul_zero]
      rw [ite_eq_left hquad]
      have hsum_w0 : (∑ y : Fˣ, ψ (w * (y : F))) = ((Fintype.card F - 1 : ℕ) : ℂ) := by
        simp_rw [hw0, zero_mul, ψ.map_zero_eq_one]
        rw [sum_const, card_univ, Fintype.card_units, nsmul_eq_mul, mul_one]
      exact hsum_w0
    · have hw_ne : w ≠ 0 :=
        mul_ne_zero hb (mul_ne_zero hquad (inv_ne_zero (mul_ne_zero u.ne_zero hu1)))
      rw [ite_eq_right hquad, sum_units_eq_sum_sub_zero (fun z => ψ (w * z)),
        sum_addChar_mul_left_eq_zero hψ hw_ne,
        mul_zero, ψ.map_zero_eq_one, zero_sub]
  rw [hsum_u]
  -- Phase 4: count `#S_good = q - 2` and roots of `t ^ 2 + t + 1 = 0` inside `S_good`.
  let R_roots : Finset F := {t : F | t ^ 2 + t + 1 = 0}
  let U_roots : Finset Fˣ := S_good.filter fun u : Fˣ => (u : F) ^ 2 + (u : F) + 1 = 0
  have hS_good_card : #S_good = q - 2 := by
    have himg : S_good.image (fun u : Fˣ => (u : F)) = (univ.erase (0 : F)).erase (-1 : F) := by
      ext t
      simp only [S_good, mem_image, mem_filter, mem_univ, true_and, mem_erase, ne_eq]
      constructor
      · rintro ⟨u, hu1, rfl⟩
        refine ⟨fun hneg => hu1 ?_, u.ne_zero, trivial⟩
        rw [hneg]
        ring
      · rintro ⟨ht_neg1, ht0, _⟩
        exact ⟨Units.mk0 t ht0, fun h1 => ht_neg1 (eq_neg_of_add_eq_zero_right h1), rfl⟩
    have h0_ne_neg1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hcard_img := congrArg Finset.card himg
    rw [card_image_of_injective _ Units.val_injective,
      card_erase_of_mem (mem_erase.mpr ⟨h0_ne_neg1, mem_univ _⟩),
      card_erase_of_mem (mem_univ (0 : F)), card_univ] at hcard_img
    exact hcard_img
  have hU_roots_card : #U_roots = #R_roots := by
    have himg : U_roots.image (fun u : Fˣ => (u : F)) = R_roots := by
      ext t
      simp only [U_roots, S_good, R_roots, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨u, ⟨_, hq⟩, rfl⟩
        exact hq
      · intro hq
        have ht0 : t ≠ 0 := fun h0 => by simp [h0] at hq
        have ht1 : (1 : F) + t ≠ 0 := fun h1 => by
          have ht_eq : t = -1 := eq_neg_of_add_eq_zero_right h1
          rw [ht_eq] at hq
          ring_nf at hq
          exact one_ne_zero hq
        exact ⟨Units.mk0 t ht0, ⟨ht1, hq⟩, rfl⟩
    rw [← himg, card_image_of_injective _ Units.val_injective]
  rw [← mul_sum, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcomp_card : #(S_good.filter fun u : Fˣ => ¬ ((u : F) ^ 2 + (u : F) + 1 = 0)) =
      #S_good - #U_roots := by
    dsimp only [U_roots]
    finset_card
  have hU_le : #U_roots ≤ #S_good := card_filter_le _ _
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hq_ge1 : 1 ≤ q := by omega
  rw [hcomp_card, hU_roots_card]
  have hS_cast : ((#S_good - #R_roots : ℕ) : ℂ) = ((q - 2 : ℕ) : ℂ) - (#R_roots : ℂ) := by
    have hle : #R_roots ≤ q - 2 := by
      rw [← hU_roots_card, ← hS_good_card]
      exact hU_le
    rw [hS_good_card]
    push_cast [hle]
    rfl
  rw [hS_cast]
  push_cast [hq_ge2, hq_ge1]
  ring

/-- Symmetry, reality, and exact 1st, 2nd, and Salié (1931) 3rd moments of Kloosterman sums over
every finite field `F` (including characteristics `2` and `3`). -/
theorem kloostermanSum_moments {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {b : F} (hb : b ≠ 0) :
    (∀ a : F, kloostermanSum ψ a b = kloostermanSum ψ b a ∧ (kloostermanSum ψ a b).im = 0) ∧
      kloostermanSum ψ 0 b = -1 ∧
      (∑ a : F, kloostermanSum ψ a b) = 0 ∧
      (∑ a : F, ‖kloostermanSum ψ a b‖ ^ 2) = (Fintype.card F : ℝ) ^ 2 - Fintype.card F ∧
      (∑ a : F, kloostermanSum ψ a b ^ 3) =
        (Fintype.card F : ℂ) ^ 2 * ((#{t : F | t ^ 2 + t + 1 = 0} : ℂ) - 1) +
          2 * (Fintype.card F : ℂ) :=
  ⟨fun a => ⟨kloostermanSum_comm ψ a b, kloostermanSum_im_eq_zero ψ a b⟩,
   kloostermanSum_zero_left F hψ hb,
   sum_kloostermanSum F hψ b,
   sum_norm_sq_kloostermanSum F hψ b,
   sum_cube_kloostermanSum F hψ hb⟩

/-! ### Salié's (1931) closed-form evaluation and `2 √|F|` bound -/

private theorem quadraticChar_inv_eq {x : F} (hx : x ≠ 0) :
    quadraticChar F x⁻¹ = quadraticChar F x := by
  have h1 : quadraticChar F x * quadraticChar F x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  calc quadraticChar F x⁻¹
      = quadraticChar F x ^ 2 * quadraticChar F x⁻¹ := by rw [quadraticChar_sq_one hx, one_mul]
    _ = quadraticChar F x * (quadraticChar F x * quadraticChar F x⁻¹) := by ring
    _ = quadraticChar F x := by rw [h1, mul_one]

private theorem sum_quadraticChar_fiber_add_inv (hchar : ringChar F ≠ 2) (t : F) :
    (∑ u ∈ univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t),
        (quadraticChar F (u : F) : ℂ)) =
      (quadraticChar F t : ℂ) + (quadraticChar F (t + 4) : ℂ) := by
  have htwo_ne : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hu_eq_iff : ∀ u : Fˣ,
      ((u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t) ↔ ((u : F) - 1) ^ 2 = t * (u : F) := by
    intro u
    have hu_ne : (u : F) ≠ 0 := u.ne_zero
    rw [Units.val_inv_eq_inv_val]
    constructor
    · intro h
      have hm : ((u : F) + (u : F)⁻¹ - 2) * (u : F) = t * (u : F) :=
        congrArg (· * (u : F)) h
      rw [sub_mul, add_mul, inv_mul_cancel₀ hu_ne] at hm
      linear_combination hm
    · intro h
      apply mul_right_cancel₀ hu_ne
      rw [sub_mul, add_mul, inv_mul_cancel₀ hu_ne]
      linear_combination h
  by_cases ht0 : t = 0
  · subst ht0
    have hf0 : univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = 0) = {1} := by
      ext u
      rw [mem_filter, mem_singleton, hu_eq_iff, zero_mul, sq_eq_zero_iff, sub_eq_zero,
        Units.ext_iff, Units.val_one]
      simp
    have h4_sq : quadraticChar F (0 + 4) = 1 := by
      have h4 : (0 + 4 : F) = (2 : F) ^ 2 := by ring
      rw [h4, quadraticChar_sq_one' htwo_ne]
    rw [hf0, sum_singleton, Units.val_one, map_one, quadraticChar_zero, h4_sq]
    norm_num
  · by_cases ht4 : t + 4 = 0
    · have hf4 : univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t) = {-1} := by
        ext u
        rw [mem_filter, mem_singleton, hu_eq_iff, Units.ext_iff, Units.val_neg, Units.val_one]
        simp only [mem_univ, true_and]
        have hplus :
            ((u : F) - 1) ^ 2 - t * (u : F) = ((u : F) + 1) ^ 2 - (t + 4) * (u : F) := by ring
        constructor
        · intro h
          have h2 : ((u : F) + 1) ^ 2 = 0 := by linear_combination h - hplus + u * ht4
          exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp h2)
        · intro hu_neg
          rw [hu_neg]
          linear_combination ht4
      have hq_t : quadraticChar F t = quadraticChar F (-1) := by
        have ht_eq : t = (-1 : F) * (2 : F) ^ 2 := by linear_combination ht4
        rw [ht_eq, map_mul, quadraticChar_sq_one' htwo_ne, mul_one]
      rw [hf4, sum_singleton, Units.val_neg, Units.val_one, ht4, quadraticChar_zero, hq_t]
      simp
    · -- General case `t ≠ 0`, `t + 4 ≠ 0`: every root has `χ₂(u) = χ₂(t)`, and
      -- `#roots = 1 + χ₂(t * (t + 4))` via `w = 2 * u - (t + 2)`.
      have hval_const : ∀ u ∈ univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t),
          (quadraticChar F (u : F) : ℂ) = (quadraticChar F t : ℂ) := by
        intro u hu
        have hrel := (hu_eq_iff u).mp (mem_filter.mp hu).2
        have hu1_ne : (u : F) - 1 ≠ 0 := fun h0 => by
          rw [h0, zero_pow (by decide)] at hrel
          exact mul_ne_zero ht0 u.ne_zero hrel.symm
        have hq1 : quadraticChar F (((u : F) - 1) ^ 2) = 1 := quadraticChar_sq_one' hu1_ne
        rw [hrel, map_mul] at hq1
        have hqt2 := quadraticChar_sq_one ht0
        have heq_int : quadraticChar F (u : F) = quadraticChar F t := by
          calc quadraticChar F (u : F)
              = quadraticChar F t ^ 2 * quadraticChar F (u : F) := by rw [hqt2, one_mul]
            _ = quadraticChar F t * (quadraticChar F t * quadraticChar F (u : F)) := by ring
            _ = quadraticChar F t := by rw [hq1, mul_one]
        rw [heq_int]
      rw [sum_congr rfl hval_const, sum_const, nsmul_eq_mul]
      have hcard_roots :
          (#(univ.filter fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t) : ℤ) =
            1 + quadraticChar F (t * (t + 4)) := by
        rw [add_comm 1, ← quadraticChar_card_sqrts hchar (t * (t + 4))]
        refine Nat.cast_inj.mpr ?_
        refine card_bij (fun u _ => 2 * (u : F) - (t + 2)) ?_ ?_ ?_
        · intro u hu
          rw [mem_filter] at hu
          rw [Set.mem_toFinset]
          have hrel : ((u : F) - 1) ^ 2 = t * (u : F) := (hu_eq_iff u).mp hu.2
          change (2 * (u : F) - (t + 2)) ^ 2 = t * (t + 4)
          linear_combination 4 * hrel
        · intro u₁ _ u₂ _ hw
          apply Units.ext
          apply mul_left_cancel₀ htwo_ne
          linear_combination hw
        · intro w hw
          let u_cand : F := (w + (t + 2)) * (2 : F)⁻¹
          have hsq_w : w ^ 2 = t * (t + 4) := Set.mem_toFinset.mp hw
          have hcand_eq : (u_cand - 1) ^ 2 = t * u_cand := by
            dsimp only [u_cand]
            field_simp [htwo_ne]
            linear_combination hsq_w
          have hcand_ne : u_cand ≠ 0 := fun h0 => by
            rw [h0] at hcand_eq
            norm_num at hcand_eq
          refine ⟨Units.mk0 u_cand hcand_ne, ?_, ?_⟩
          · rw [mem_filter]
            exact ⟨mem_univ _, (hu_eq_iff _).mpr hcand_eq⟩
          · dsimp only [u_cand]
            simp only [Units.val_mk0]
            field_simp [htwo_ne]
            ring
      have hcast_card :
          ((#(univ.filter fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t) : ℕ) : ℂ) =
            1 + (quadraticChar F t : ℂ) * (quadraticChar F (t + 4) : ℂ) := by
        have h := congrArg (Int.cast : ℤ → ℂ) hcard_roots
        rw [Int.cast_natCast, Int.cast_add, Int.cast_one, map_mul, Int.cast_mul] at h
        exact h
      rw [hcast_card]
      have hqt_sq : (quadraticChar F t : ℂ) * (quadraticChar F t : ℂ) = 1 := by
        rw [← Int.cast_mul, ← sq, quadraticChar_sq_one ht0, Int.cast_one]
      calc (1 + (quadraticChar F t : ℂ) * (quadraticChar F (t + 4) : ℂ)) *
            (quadraticChar F t : ℂ)
          = (quadraticChar F t : ℂ) +
              ((quadraticChar F t : ℂ) * (quadraticChar F t : ℂ)) *
                (quadraticChar F (t + 4) : ℂ) := by ring
        _ = (quadraticChar F t : ℂ) + (quadraticChar F (t + 4) : ℂ) := by
            rw [hqt_sq, one_mul]

/-- Salié's (1931) exact closed-form evaluation of twisted Kloosterman sums and `2 √|F|` bound
over every odd-characteristic finite field `F`. -/
theorem salieSum_eq_and_norm_le
    (hchar : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    salieSum ψ a b = (quadraticChar F a : ℂ) *
        gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ *
        ∑ y ∈ univ.filter (fun y : F => y ^ 2 = a * b), ψ (2 * y) ∧
      ‖salieSum ψ a b‖ ≤ 2 * Real.sqrt (Fintype.card F) := by
  let χ₂ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hχ₂_apply : ∀ x : F, χ₂ x = (quadraticChar F x : ℂ) := fun _ => rfl
  have htwo_ne : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  -- Phase 1: prove the closed-form identity by splitting on whether `a * b` is a square.
  have hclosed :
      salieSum ψ a b = (quadraticChar F a : ℂ) * gaussSum χ₂ ψ *
        ∑ y ∈ univ.filter (fun y : F => y ^ 2 = a * b), ψ (2 * y) := by
    by_cases hsq : IsSquare (a * b)
    · obtain ⟨c, hc_mul⟩ := hsq
      have hc_sq : c ^ 2 = a * b := by rw [sq, ← hc_mul]
      have hc_ne : c ≠ 0 := fun hc0 =>
        mul_ne_zero ha hb (by rw [← hc_sq, hc0, zero_pow (by decide)])
      have hc_ne_neg : c ≠ -c := fun heq => by
        have h2c : (2 : F) * c = 0 := by linear_combination heq
        exact mul_ne_zero htwo_ne hc_ne h2c
      have hfilt : univ.filter (fun y : F => y ^ 2 = a * b) = {c, -c} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ← hc_sq,
          sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilt, sum_pair hc_ne_neg]
      -- Reindex `x = (c / a) * u`, then sum over fibers of `u ↦ u + u⁻¹ - 2`.
      let u_scale : Fˣ := Units.mk0 c hc_ne * (Units.mk0 a ha)⁻¹
      have hscale_salie :
          salieSum ψ a b =
            (quadraticChar F c : ℂ) * (quadraticChar F a : ℂ) *
              ∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) *
                ψ (c * ((u : F) + ((u⁻¹ : Fˣ) : F))) := by
        dsimp only [salieSum]
        rw [mul_sum]
        refine (Fintype.sum_equiv (Equiv.mulLeft u_scale) _ _ fun u => ?_).symm
        change (quadraticChar F c : ℂ) * (quadraticChar F a : ℂ) *
            ((quadraticChar F (u : F) : ℂ) * ψ (c * ((u : F) + ((u⁻¹ : Fˣ) : F)))) =
          (quadraticChar F ((u_scale * u : Fˣ) : F) : ℂ) *
            ψ (a * ((u_scale * u : Fˣ) : F) + b * (((u_scale * u)⁻¹ : Fˣ) : F))
        have hval_s : (u_scale : F) = c * a⁻¹ := rfl
        have hinv_s : ((u_scale⁻¹ : Fˣ) : F) = a * c⁻¹ := by
          simp [u_scale, mul_inv_rev, mul_comm]
        have hquad_s : quadraticChar F ((u_scale * u : Fˣ) : F) =
            quadraticChar F c * quadraticChar F a * quadraticChar F (u : F) := by
          rw [Units.val_mul, map_mul, hval_s, map_mul, quadraticChar_inv_eq F ha]
        have harg : a * ((u_scale * u : Fˣ) : F) + b * (((u_scale * u)⁻¹ : Fˣ) : F) =
            c * ((u : F) + ((u⁻¹ : Fˣ) : F)) := by
          have hmul1 : ((u_scale * u : Fˣ) : F) = c * a⁻¹ * (u : F) := rfl
          have hmul2 : (((u_scale * u)⁻¹ : Fˣ) : F) = ((u⁻¹ : Fˣ) : F) * (a * c⁻¹) := by
            rw [mul_inv_rev, Units.val_mul, hinv_s]
          rw [hmul1, hmul2]
          have hb_eq : b = c ^ 2 * a⁻¹ := by
            rw [hc_sq, mul_comm a b, mul_assoc, mul_inv_cancel₀ ha, mul_one]
          rw [hb_eq]
          field_simp [ha, hc_ne]
        rw [hquad_s, harg]
        push_cast
        ring
      have hsum_fibers :
          (∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) * ψ (c * ((u : F) + ((u⁻¹ : Fˣ) : F)))) =
            (ψ (2 * c) + ψ (2 * (-c))) * gaussSum χ₂ (ψ.mulShift c) := by
        have hpart := sum_fiberwise_of_maps_to (s := (univ : Finset Fˣ)) (t := (univ : Finset F))
          (g := fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2)
          (f := fun u : Fˣ => (quadraticChar F (u : F) : ℂ) *
            ψ (c * ((u : F) + ((u⁻¹ : Fˣ) : F))))
          (fun _ _ => mem_univ _)
        rw [← hpart]
        have hcongr_t : ∀ t : F,
            (∑ u ∈ univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t),
                (quadraticChar F (u : F) : ℂ) * ψ (c * ((u : F) + ((u⁻¹ : Fˣ) : F)))) =
              ((quadraticChar F t : ℂ) + (quadraticChar F (t + 4) : ℂ)) * ψ (c * (t + 2)) := by
          intro t
          have h1 : ∀ u ∈ univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t),
              (quadraticChar F (u : F) : ℂ) * ψ (c * ((u : F) + ((u⁻¹ : Fˣ) : F))) =
                (quadraticChar F (u : F) : ℂ) * ψ (c * (t + 2)) := by
            intro u hu
            have hut : (u : F) + ((u⁻¹ : Fˣ) : F) = t + 2 :=
              eq_add_of_sub_eq (mem_filter.mp hu).2
            rw [hut]
          rw [sum_congr rfl h1, ← sum_mul, sum_quadraticChar_fiber_add_inv F hchar t]
        simp_rw [hcongr_t, add_mul]
        rw [sum_add_distrib]
        have hs1 : (∑ t : F, (quadraticChar F t : ℂ) * ψ (c * (t + 2))) =
            ψ (2 * c) * gaussSum χ₂ (ψ.mulShift c) := by
          dsimp only [gaussSum]
          rw [mul_sum]
          refine sum_congr rfl fun t _ => ?_
          rw [hχ₂_apply, AddChar.mulShift_apply, mul_add, ψ.map_add_eq_mul, mul_comm c 2]
          ring
        have hs2 : (∑ t : F, (quadraticChar F (t + 4) : ℂ) * ψ (c * (t + 2))) =
            ψ (2 * (-c)) * gaussSum χ₂ (ψ.mulShift c) := by
          dsimp only [gaussSum]
          rw [mul_sum]
          refine Fintype.sum_equiv (Equiv.addRight (4 : F)) _ _ fun t => ?_
          change (quadraticChar F (t + 4) : ℂ) * ψ (c * (t + 2)) =
            ψ (2 * -c) * (χ₂ (t + 4) * (ψ.mulShift c) (t + 4))
          rw [hχ₂_apply, AddChar.mulShift_apply]
          have hexp : c * (t + 2) = 2 * (-c) + c * (t + 4) := by ring
          rw [hexp, ψ.map_add_eq_mul]
          ring
        rw [hs1, hs2, ← add_mul]
      have hgauss_shift :
          gaussSum χ₂ (ψ.mulShift c) = (quadraticChar F c : ℂ) * gaussSum χ₂ ψ := by
        dsimp only [gaussSum]
        rw [mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft₀ c hc_ne) _ _ fun z => ?_
        change χ₂ z * (ψ.mulShift c) z =
          (quadraticChar F c : ℂ) * (χ₂ (c * z) * ψ (c * z))
        rw [AddChar.mulShift_apply, map_mul χ₂, hχ₂_apply, hχ₂_apply]
        have hcsq : (quadraticChar F c : ℂ) * (quadraticChar F c : ℂ) = 1 := by
          rw [← Int.cast_mul, ← sq, quadraticChar_sq_one hc_ne, Int.cast_one]
        calc (quadraticChar F z : ℂ) * ψ (c * z)
            = 1 * ((quadraticChar F z : ℂ) * ψ (c * z)) := (one_mul _).symm
          _ = ((quadraticChar F c : ℂ) * (quadraticChar F c : ℂ)) *
                ((quadraticChar F z : ℂ) * ψ (c * z)) := by rw [hcsq]
          _ = (quadraticChar F c : ℂ) *
                ((quadraticChar F c : ℂ) * (quadraticChar F z : ℂ) * ψ (c * z)) := by ring
      have hqc_sq : (quadraticChar F c : ℂ) * (quadraticChar F c : ℂ) = 1 := by
        rw [← Int.cast_mul, ← sq, quadraticChar_sq_one hc_ne, Int.cast_one]
      rw [hscale_salie, hsum_fibers, hgauss_shift]
      calc (quadraticChar F c : ℂ) * (quadraticChar F a : ℂ) *
            ((ψ (2 * c) + ψ (2 * -c)) * ((quadraticChar F c : ℂ) * gaussSum χ₂ ψ))
          = ((quadraticChar F c : ℂ) * (quadraticChar F c : ℂ)) *
              ((quadraticChar F a : ℂ) * gaussSum χ₂ ψ * (ψ (2 * c) + ψ (2 * -c))) := by
            ring
        _ = (quadraticChar F a : ℂ) * gaussSum χ₂ ψ * (ψ (2 * c) + ψ (2 * -c)) := by
            rw [hqc_sq, one_mul]
    · -- Non-square `a * b`: filter is empty and `x ↦ (b / a) * x⁻¹` negates `salieSum`.
      have hfilt_empty : univ.filter (fun y : F => y ^ 2 = a * b) = ∅ := by
        ext y
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [hfilt_empty, sum_empty, mul_zero]
      let u_ab : Fˣ := Units.mk0 b hb * (Units.mk0 a ha)⁻¹
      have hneg_self : salieSum ψ a b = -salieSum ψ a b := by
        dsimp only [salieSum]
        rw [← sum_neg_distrib]
        refine Fintype.sum_equiv ((Equiv.inv Fˣ).trans (Equiv.mulLeft u_ab)) _ _ fun x => ?_
        change (quadraticChar F (x : F) : ℂ) * ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F)) =
          -((quadraticChar F ((u_ab * x⁻¹ : Fˣ) : F) : ℂ) *
            ψ (a * ((u_ab * x⁻¹ : Fˣ) : F) + b * (((u_ab * x⁻¹)⁻¹ : Fˣ) : F)))
        have hval_u : (u_ab : F) = b * a⁻¹ := rfl
        have hinv_u : (((u_ab * x⁻¹)⁻¹ : Fˣ) : F) = a * b⁻¹ * (x : F) := by
          simp [u_ab, mul_inv_rev, mul_comm]
        have harg :
            a * ((u_ab * x⁻¹ : Fˣ) : F) + b * (((u_ab * x⁻¹)⁻¹ : Fˣ) : F) =
              a * (x : F) + b * ((x⁻¹ : Fˣ) : F) := by
          rw [Units.val_mul, hval_u, hinv_u, Units.val_inv_eq_inv_val]
          field_simp [ha, hb]
          ring
        have hq_ab : quadraticChar F (a * b) = -1 :=
          quadraticChar_neg_one_iff_not_isSquare.mpr hsq
        have hq_u : quadraticChar F ((u_ab * x⁻¹ : Fˣ) : F) = -quadraticChar F (x : F) := by
          rw [Units.val_mul, map_mul, hval_u, Units.val_inv_eq_inv_val]
          have hba : quadraticChar F (b * a⁻¹) = -1 := by
            have hid_ba : b * a⁻¹ = (a * b) * (a⁻¹) ^ 2 := by field_simp [ha]
            rw [hid_ba, map_mul, hq_ab, quadraticChar_sq_one' (inv_ne_zero ha), mul_one]
          rw [hba, quadraticChar_inv_eq F x.ne_zero, neg_one_mul]
        rw [harg, hq_u, Int.cast_neg, neg_mul, neg_neg]
      have h2S : (2 : ℂ) * salieSum ψ a b = 0 := by linear_combination hneg_self
      exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)
  -- Phase 2: deduce `‖salieSum ψ a b‖ ≤ 2 √|F|` from the closed form and `‖G(χ₂, ψ)‖ = √|F|`.
  refine ⟨hclosed, ?_⟩
  rw [hclosed, norm_mul, norm_mul]
  have hnorm_qa : ‖(quadraticChar F a : ℂ)‖ = 1 := by
    rcases quadraticChar_dichotomy ha with h1 | h2
    · simp [h1]
    · simp [h2]
  have hχ₂_ne : χ₂ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ)
      Int.cast_injective).mpr (quadraticChar_ne_one hchar)
  have hnorm_G : ‖gaussSum χ₂ ψ‖ = Real.sqrt (Fintype.card F) :=
    ((gaussSum_norm_sq hψ χ₂).2 hχ₂_ne).2
  have hcard_le2 : #(univ.filter fun y : F => y ^ 2 = a * b) ≤ 2 := by
    by_cases hsq : IsSquare (a * b)
    · obtain ⟨c, hc_mul⟩ := hsq
      have hsub : univ.filter (fun y : F => y ^ 2 = a * b) ⊆ {c, -c} := by
        intro y hy
        have hyeq : y ^ 2 = c ^ 2 := by rw [(mem_filter.mp hy).2, sq, hc_mul]
        simpa only [mem_insert, mem_singleton, sq_eq_sq_iff_eq_or_eq_neg] using hyeq
      exact (card_le_card hsub).trans (card_insert_le c {-c})
    · have hempty : univ.filter (fun y : F => y ^ 2 = a * b) = ∅ := by
        ext y
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun hy => hsq ⟨y, by rw [← sq, hy]⟩
      rw [hempty, card_empty]
      decide
  have hnorm_sum : ‖∑ y ∈ univ.filter (fun y : F => y ^ 2 = a * b), ψ (2 * y)‖ ≤ 2 := by
    calc ‖∑ y ∈ univ.filter (fun y : F => y ^ 2 = a * b), ψ (2 * y)‖
        ≤ ∑ y ∈ univ.filter (fun y : F => y ^ 2 = a * b), ‖ψ (2 * y)‖ := norm_sum_le _ _
      _ = (#(univ.filter fun y : F => y ^ 2 = a * b) : ℝ) := by
          simp_rw [addChar_norm_one]
          simp
      _ ≤ 2 := by exact_mod_cast hcard_le2
  rw [hnorm_qa, one_mul, hnorm_G, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hnorm_sum (Real.sqrt_nonneg _)

end KloostermanMoments

end Cslib.NumberTheory
