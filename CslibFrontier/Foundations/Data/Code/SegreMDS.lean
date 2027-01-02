/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.GRSThreshold
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MDSSystematic

/-!
# Segre's theorem for three-dimensional MDS codes

Over a field with an odd number `q` of elements, every MDS code of length `q + 1` and dimension `3`
is an extended GRS code. In geometric terms, a set of `q + 1` points of the projective plane with no
three on a line is a conic. Such a set is a `3 × (q - 2)` matrix `A` with nonsingular square
submatrices, together with the three unit vectors.

Scale the first row of `A` to `1`, and let `(a j, b j)` be the column `j`. The values `a j`, the
values `b j`, the ratios `a j / b j`, and the slopes of the lines from the point `(a l, b l)` to the
origin and to the other points are four lists of nonzero elements, and each misses one element. The
element missing from the last list is the slope of the tangent. By Wilson's theorem, each list
satisfies a relation between the product of its elements and the product of their differences from
the element `l`. Together the four relations give `1 + α / a l + β / b l = 0`, with `α` and `β` the
inverses of `∏ j, a j` and `∏ j, b j`. Hence the matrix of inverses has rank two, and `A` is an
extended Cauchy matrix.

## Main results

* `Cslib.Code.isExtendedCauchy_of_odd`: the theorem for matrices.
* `Cslib.Code.isExtendedGRS_of_finrank_eq_three_of_odd`: the theorem for codes.
* `Cslib.Code.mdsMaxLength_four_of_odd`, `Cslib.Code.mdsMaxLength_card_sub_two_of_odd`: two
  further cases of the MDS conjecture.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §§11.4–11.5, pp. 345–350][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Matrix
open Cslib.Code.MacWilliamsGleason
open Cslib.ForMathlib
open Cslib.ForMathlib.Matrix (IsExtendedCauchy)

variable {F : Type*} [Field F]

/-- Let `f` list all nonzero elements of a finite field except one. By Wilson's theorem, for the
elements and for their differences from `f l`, the missing element can be computed from the product
`P` of the other `f j`, and also from the product `Q` of the `f j - f l`. Comparing the two gives
this relation. -/
private theorem prod_add_prod_sub_eq_zero [Fintype F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι + 2 = Fintype.card F) {f : ι → F} (hf : f.Injective) (h0 : ∀ j, f j ≠ 0)
    (l : ι) : ∏ j ∈ univ.erase l, f j + ∏ j ∈ univ.erase l, (f j - f l) +
      f l ^ 2 * (∏ j ∈ univ.erase l, f j) * ∏ j ∈ univ.erase l, (f j - f l) = 0 := by
  classical
  obtain ⟨d, hd0, hd⟩ : ∃ d, d ≠ 0 ∧ ∀ j, f j ≠ d := by
    by_contra! h
    have h1 := Fintype.card_le_of_surjective (fun o : Option ι => o.elim 0 f) fun x => by
      by_cases hx : x = 0
      · exact ⟨none, hx.symm⟩
      · exact (h x hx).imp' some fun _ => id
    rw [Fintype.card_option] at h1
    omega
  let g (o : Option (Option ι)) : F := o.elim 0 fun o => o.elim d f
  have hg : g.Bijective := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [← hι]⟩
    rintro (_ | _ | i) (_ | _ | j) h
    exacts [rfl, (hd0 h.symm).elim, (h0 j h.symm).elim, (hd0 h).elim, rfl, (hd j h.symm).elim,
      (h0 i h).elim, (hd i h).elim, by rw [hf h]]
  have wilson (y : F) : ∏ o, (if g o = y then 1 else g o - y) = -1 := by
    rw [hg.prod_comp fun x => if x = y then 1 else x - y, ← Equiv.prod_comp (Equiv.addRight y),
      ← mul_prod_erase univ _ (mem_univ (0 : F))]
    have h := congrArg Units.val (FiniteField.prod_univ_units_id_eq_neg_one (K := F))
    rw [Units.coe_prod, Units.val_neg, Units.val_one] at h
    simp only [Equiv.coe_addRight, zero_add, ite_true, one_mul, add_eq_right, add_sub_cancel_right]
    rw [← h]
    symm
    refine prod_bij (fun u _ => (u : F)) (by simp) (fun _ _ _ _ h => Units.ext h)
      (fun x hx => ⟨Units.mk0 x (by simpa using hx), mem_univ _, rfl⟩) fun u _ => ?_
    rw [ite_eq_right u.ne_zero]
  have h1 := wilson 0
  have h2 := wilson (f l)
  simp only [Fintype.prod_option, g, Option.elim_none, Option.elim_some, hd0, h0, (h0 l).symm,
    (hd l).symm, hf.eq_iff, ite_true, ite_false, one_mul, sub_zero, zero_sub] at h1 h2
  rw [← mul_prod_erase _ _ (mem_univ l)] at h1 h2
  rw [ite_eq_left rfl, one_mul, prod_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj)] at h2
  linear_combination (∏ j ∈ univ.erase l, (f j - f l)) * h1 + (∏ j ∈ univ.erase l, f j) * h2

/-- The linear relation between the inverses. It is equation (11.6) of [Roth2006], p. 350, after
division. The constants there are `a₀ = -(∏ j, a j)⁻¹` and `b₀ = -(∏ j, b j)⁻¹`. -/
private theorem one_add_inv_add_inv_eq_zero [Fintype F] (h2 : (2 : F) ≠ 0) {ι : Type*}
    [Fintype ι] (hι : Fintype.card ι + 2 = Fintype.card F) {a b : ι → F} (ha0 : ∀ j, a j ≠ 0)
    (hb0 : ∀ j, b j ≠ 0) (ha : a.Injective) (hb : b.Injective)
    (hab : Function.Injective fun j => a j / b j) (l : ι)
    (hdet : ∀ i j, i ≠ l → j ≠ l →
      (a i - a l) * (b j - b l) = (a j - a l) * (b i - b l) → i = j) :
    1 + (∏ j, a j)⁻¹ * (a l)⁻¹ + (∏ j, b j)⁻¹ * (b l)⁻¹ = 0 := by
  classical
  have hal := ha0 l
  have hbl := hb0 l
  have hsub {j : ι} (hj : j ≠ l) : b j - b l ≠ 0 := sub_ne_zero.mpr (hb.ne hj)
  -- The slopes of the lines from the point `l` to the origin and to the other points.
  let s (j : ι) : F := if j = l then a l / b l else (a j - a l) / (b j - b l)
  have hs0 (j : ι) : s j ≠ 0 := by
    by_cases hj : j = l
    · simp [s, hj, hal, hbl]
    · simpa [s, hj] using ⟨sub_ne_zero.mpr (ha.ne hj), hsub hj⟩
  have hsj {j : ι} (hj : j ≠ l) : (a j - a l) / (b j - b l) ≠ a l / b l := fun h => hj (hab (by
    rw [div_eq_div_iff (hsub hj) hbl] at h
    exact (div_eq_div_iff (hb0 j) hbl).mpr (by linear_combination h)))
  have hs : s.Injective := fun i j h => by
    by_cases hi : i = l <;> by_cases hj : j = l <;> simp only [s, hi, hj, ite_true, ite_false] at h
    exacts [hi.trans hj.symm, (hsj hj h.symm).elim, (hsj hi h).elim,
      hdet i j hi hj ((div_eq_div_iff (hsub hi) (hsub hj)).mp h)]
  have za := prod_add_prod_sub_eq_zero hι ha ha0 l
  have zb := prod_add_prod_sub_eq_zero hι hb hb0 l
  have zr := prod_add_prod_sub_eq_zero hι hab (fun j => div_ne_zero (ha0 j) (hb0 j)) l
  have zs := prod_add_prod_sub_eq_zero hι hs hs0 l
  -- Over the other points, `s j - s l = b j * (a j / b j - a l / b l) / (b j - b l)`.
  rw [prod_congr rfl fun j hj => show s j - s l = b j * (a j / b j - a l / b l) / (b j - b l) by
      have hj := ne_of_mem_erase hj
      have := hsub hj
      have := hb0 j
      simp only [s, hj, ite_true, ite_false]
      field_simp
      ring,
    prod_congr rfl fun j hj => show s j = (a j - a l) / (b j - b l) from
      ite_eq_right (ne_of_mem_erase hj), show s l = a l / b l from ite_eq_left rfl,
    prod_div_distrib, prod_div_distrib, prod_mul_distrib] at zs
  rw [prod_div_distrib] at zr
  rw [← mul_prod_erase _ a (mem_univ l), ← mul_prod_erase _ b (mem_univ l)]
  have hPa : ∏ j ∈ univ.erase l, a j ≠ 0 := prod_ne_zero_iff.mpr fun j _ => ha0 j
  have hPb : ∏ j ∈ univ.erase l, b j ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hb0 j
  have hQb : ∏ j ∈ univ.erase l, (b j - b l) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => hsub (ne_of_mem_erase hj)
  generalize ∏ j ∈ univ.erase l, a j = P at *
  generalize ∏ j ∈ univ.erase l, b j = P' at *
  generalize ∏ j ∈ univ.erase l, (a j - a l) = Q at *
  generalize ∏ j ∈ univ.erase l, (b j - b l) = Q' at *
  generalize ∏ j ∈ univ.erase l, (a j / b j - a l / b l) = R at *
  generalize a l = x at *
  generalize b l = y at *
  have zr : y ^ 2 * P + y ^ 2 * P' * R + x ^ 2 * P * R = 0 := by
    field_simp at zr; linear_combination zr
  have zs : y ^ 2 * Q * Q' + y ^ 2 * P' * R * Q' + x ^ 2 * Q * P' * R = 0 := by
    field_simp at zs; linear_combination zs
  have h : 2 * y ^ 2 * P * P' * (x ^ 2 * y ^ 2 * P * P' + y ^ 2 * P' + x ^ 2 * P) = 0 := by
    linear_combination (1 + x ^ 2 * P) * (1 + y ^ 2 * P') * (y ^ 2 * P' + x ^ 2 * P) * zs -
      y ^ 2 * (y ^ 2 * P' + x ^ 2 * P) * (Q' * (1 + y ^ 2 * P') * za - P * zb) -
      y ^ 2 * P' * (1 + x ^ 2 * P) * (R * (y ^ 2 * P' + x ^ 2 * P) * zb - P' * zr) -
      x ^ 2 * P' * (1 + y ^ 2 * P') * (R * (y ^ 2 * P' + x ^ 2 * P) * za - P * zr)
  have h := (mul_eq_zero.mp h).resolve_left (by simp [h2, hbl, hPa, hPb])
  field_simp
  linear_combination h

/-- **Segre's theorem for matrices.** Over a field with an odd number `q` of elements, every
`3 × (q - 2)` matrix with nonsingular square submatrices is an extended Cauchy matrix. -/
theorem isExtendedCauchy_of_odd [Fintype F] (hq : Odd (Fintype.card F)) {r : ℕ}
    (hr : r + 2 = Fintype.card F) {A : Matrix (Fin 3) (Fin r) F} (hA : A.IsTotallyRegular) :
    IsExtendedCauchy A := by
  have hA0 (i j) := hA.apply_ne_zero i j
  by_cases hr2 : r ≤ 1
  · -- A single column with its node at infinity.
    have : Subsingleton (Fin r) := Fin.subsingleton_iff_le_one.mpr hr2
    obtain ⟨x⟩ : Nonempty (Fin 3 ↪ F) := Function.Embedding.nonempty_of_card_le (by
      have := Nat.odd_iff.mp hq
      have := Fintype.one_lt_card (α := F)
      rw [Fintype.card_fin]
      omega)
    exact .of_subsingleton x hA0
  have h2 : (2 : F) ≠ 0 :=
    Ring.two_ne_zero (mt FiniteField.even_card_of_char_two (by rw [Nat.odd_iff.mp hq]; decide))
  have hι : Fintype.card (Fin r) + 2 = Fintype.card F := by simpa using hr
  have hrel (l) := one_add_inv_add_inv_eq_zero h2 hι (a := fun j => A 1 j / A 0 j)
    (b := fun j => A 2 j / A 0 j)
    (fun j => div_ne_zero (hA0 _ _) (hA0 _ _)) (fun j => div_ne_zero (hA0 _ _) (hA0 _ _))
    (hA.div_injective (by decide)) (hA.div_injective (by decide))
    (by simpa only [div_div_div_cancel_right₀ (hA0 0 _)] using
      hA.div_injective (a := 1) (b := 2) (by decide))
    l (fun c d hc hd h => by
      by_contra hcd
      refine hA 3 id ![l, c, d] Function.injective_id ?_ ?_
      · intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all [Ne.symm hc, Ne.symm hd, Ne.symm hcd]
      · field_simp [hA0] at h
        rw [Matrix.det_fin_three]
        simp only [Matrix.submatrix_apply, id, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        exact mul_left_cancel₀ (hA0 0 l) (by linear_combination h))
  refine .of_isTotallyRegular hA (by omega) (by omega) fun e f => ?_
  let w : Fin 3 → F := ![1, (∏ j, A 1 j / A 0 j)⁻¹, (∏ j, A 2 j / A 0 j)⁻¹]
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨w ∘ e, fun h => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp e.injective) 0
    simpa [w, hx] using congrFun h x
  · ext j
    refine (Equiv.sum_comp (Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective))
      fun i => w i * (A i (f j))⁻¹).trans ?_
    rw [Pi.zero_apply]
    simp only [w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (norm := skip) (A 0 (f j))⁻¹ * hrel (f j)
    simp only [inv_div]
    field_simp [hA0]
    ring

/-- **Segre's theorem for codes**, [Roth2006], Proposition 11.25, p. 347. Over a field with an odd
number `q` of elements, every MDS code of length `q + 1` and dimension three is an extended GRS
code. Its locators are then all the elements of the field and infinity, so it is doubly extended.
The source assumes `q ≥ 5`. -/
theorem isExtendedGRS_of_finrank_eq_three_of_odd [DecidableEq F] [Fintype F]
    (hq : Odd (Fintype.card F)) {n : ℕ} (hn : n = Fintype.card F + 1)
    {C : Submodule F (Fin n → F)} (hC : IsMDSCode C) (hk : Module.finrank F C = 3) :
    IsExtendedGRS C := by
  have hq1 := Fintype.one_lt_card (α := F)
  have hq2 := Nat.odd_iff.mp hq
  obtain ⟨r, rfl⟩ : ∃ r, n = 3 + (r + 1) := ⟨n - 4, by omega⟩
  obtain ⟨A, hAr, hA⟩ := hC.exists_map_funCongrLeft_eq hk finSumFinEquiv
  rw [← isExtendedGRS_map_funCongrLeft_iff finSumFinEquiv, hA, isExtendedGRS_range_fromCols_one_iff]
  exact isExtendedCauchy_of_odd hq (by omega) hAr

section MaxLength

variable [Fintype F]

local notation "q" => Fintype.card F

/-- The threshold for dimension three, [Roth2006], Example 11.2, p. 345. -/
theorem grsThreshold_three_le_of_odd (hq : Odd q) : grsThreshold F 3 ≤ q + 1 := by
  classical
  have hq1 := Fintype.one_lt_card (α := F)
  refine grsThreshold_le (by obtain ⟨m, hm⟩ := hq; omega) fun n hn C hC hk => ?_
  have h : (n : ℕ∞) ≤ ((q + 1 : ℕ) : ℕ∞) :=
    (le_mdsMaxLength_of_isMDSCode hC hk).trans (mdsMaxLength_three_le_of_odd hq)
  exact isExtendedGRS_of_finrank_eq_three_of_odd hq ((Nat.cast_le.mp h).antisymm hn) hC hk

/-- [Roth2006], Proposition 11.26, p. 350, for `k = 4`. -/
theorem mdsMaxLength_four_of_odd (hq : Odd q) (hq5 : 5 ≤ q) :
    mdsMaxLength F 4 = ((q + 1 : ℕ) : ℕ∞) := by
  have h := grsThreshold_three_le_of_odd hq
  exact mdsMaxLength_eq_of_mem_intervals (K := 3) (J := q - 2) le_rfl h (by omega) (by omega)
    (by omega)

/-- [Roth2006], Proposition 11.26, p. 350, for `k = q - 2`. -/
theorem mdsMaxLength_card_sub_two_of_odd (hq : Odd q) (hq5 : 5 ≤ q) :
    mdsMaxLength F (q - 2) = ((q + 1 : ℕ) : ℕ∞) := by
  have h := grsThreshold_three_le_of_odd hq
  exact mdsMaxLength_eq_of_mem_intervals (K := 3) (J := q - 2) le_rfl h (by omega) (by omega)
    (by omega)

/-- The MDS conjecture holds over the fields with at most seven elements. No field has six.
Apart from `k = 1`, the dimensions `2, 3, 4, q - 2, q - 1` and those from `q` on are all. -/
theorem mdsConjecture_of_card_le (hq : q ≤ 7) : MDSConjecture F := by
  have h6 : q ≠ 6 := fun h => by
    have h1 := FiniteField.isPrimePow_card F
    rw [h] at h1
    exact absurd ((isPrimePow_nat_iff_bounded 6).mp h1) (by decide)
  refine mdsConjecture_iff.mpr ⟨fun k hk hkq => ?_, fun he h5 => ?_⟩
  · have h7 : q = 7 := by omega
    have ho : Odd q := by rw [h7]; decide
    rcases (by omega : k = 4 ∨ k = q - 2) with rfl | rfl
    · exact (mdsMaxLength_four_of_odd ho (by omega)).le
    · exact (mdsMaxLength_card_sub_two_of_odd ho (by omega)).le
  · obtain ⟨m, hm⟩ := he
    omega

end MaxLength

end Cslib.Code
