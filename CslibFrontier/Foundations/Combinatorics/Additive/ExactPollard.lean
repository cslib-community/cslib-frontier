/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Zify
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Pollard's bound at an attained representation count

Let `A` and `B` be arbitrary subsets of a finite cyclic group, of sizes `a` and `b`.
If one sum has exactly `t` representations, then counting at most `t` representations
at each sum gives a total of at least `t * (a + b - t)`. This is an original result.
No unit-difference condition is needed. The hypothesis concerns a sum of the two
sets, not a difference. A level skipped by the representation count need not work.

## Main results

* `Cslib.cyclic_pollard_of_exact` proves the sharp truncated sum bound at an attained level.

## Determinant argument

Embed the group multiplicatively in a field and put `p = a - t`. The columns of a
square matrix correspond to the images `x` of the first set. Its top `t` rows are
the powers of `x` starting at exponent zero. Its bottom `p` rows are the analogous
powers multiplied by the polynomial whose roots are the products of `x` with
the images of the second set.

* At the specified sum, exactly `t` columns vanish in the lower block. Two
  Vandermonde determinants show that the determinant polynomial is nonzero.
* At a sum with `r` representations, each determinant term has at least `r - t`
  vanishing factors, counted with multiplicity.
* In expanding a lower row, choosing `k` constant terms increases the exponent
  of `x` by `k` and lowers the polynomial degree by `k`. Equal row exponents
  annihilate the determinant. Distinct exponents cost at least `p * t` in degree.

Thus the total excess over the cap is at most `p * (b - t)`. The final step
uses the complex exponential to realize every finite cyclic group.
-/

open Finset Polynomial Matrix

namespace Cslib.ExactLevel

variable {K : Type*} [Field K] {t p : ℕ}

private noncomputable def factor (B : Finset K) (x : K) : K[X] :=
  ∏ y ∈ B, (X - C (x * y))

private noncomputable def cert (B : Finset K) (a : Fin t ⊕ Fin p → K) :
    Matrix (Fin t ⊕ Fin p) (Fin t ⊕ Fin p) K[X] :=
  Matrix.of fun i j => Sum.elim (fun r : Fin t => C (a j ^ r.val))
    (fun r : Fin p => C (a j ^ r.val) * factor B (a j)) i

private theorem sum_ge_index (f : Fin p → ℕ) (hf : Function.Injective f) :
    ∑ i : Fin p, i.val ≤ ∑ i, f i := by
  let S := univ.image f
  have hc : #S = p := by simp [S, card_image_of_injective _ hf]
  let e := S.orderEmbOfFin hc
  have him : univ.image e = S := S.image_orderEmbOfFin_univ hc
  have hsum : ∑ i, f i = ∑ i ∈ S, i := by unfold S; rw [sum_image hf.injOn]
  rw [hsum, ← him, sum_image e.injective.injOn]
  refine sum_le_sum fun i _ => ?_
  have h : (Iio i).image e ⊆ range (e i) :=
    image_subset_iff.mpr fun _ hj => mem_range.mpr (e.strictMono (mem_Iio.mp hj))
  simpa only [card_image_of_injective _ e.injective, Fin.card_Iio, card_range] using card_le_card h

-- In a nonzero term, the new exponents avoid the first t and one another.
private theorem exponent_bound (b : ℕ) (hb : t ≤ b) (k : Fin p → ℕ) (hk : ∀ i, k i ≤ b)
    (hinj : Function.Injective (Sum.elim (fun i : Fin t => i.val)
      (fun i : Fin p => i.val + k i))) : ∑ i, (b - k i) ≤ p * (b - t) := by
  have ht (i : Fin p) : t ≤ i.val + k i := by
    by_contra! h
    exact Sum.inl_ne_inr (hinj (a₁ := Sum.inl ⟨_, h⟩) (a₂ := Sum.inr i) rfl)
  let f (i : Fin p) := i.val + k i - t
  have hi : Function.Injective f := by
    intro i j h
    exact Sum.inr.inj (hinj (a₁ := Sum.inr i) (a₂ := Sum.inr j)
      ((tsub_left_inj (ht i) (ht j)).mp h))
  have h := sum_ge_index f hi
  have eq : ∑ i, (b - k i) + ∑ i, f i = ∑ i : Fin p, (b - t + i.val) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := ht i
    have := hk i
    unfold f
    omega
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at eq
  omega

private theorem row_expansion (B : Finset K) (x : K) (r : ℕ) :
    C (x ^ r) * factor B x =
      ∑ S ∈ B.powerset, ((∏ y ∈ S, C (-y)) * X ^ (#B - #S)) * C (x ^ (r + #S)) := by
  classical
  have h (y : K) : X - C (x * y) = C (-y) * C x + X := by
    rw [sub_eq_add_neg, map_neg, neg_mul, ← map_mul, mul_comm y, add_comm]
  simp only [factor, h]
  rw [Finset.prod_add, Finset.mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset (mem_powerset.mp hS),
    pow_add, map_mul, map_pow, map_pow]
  ring

private def powers (a : Fin t ⊕ Fin p → K) (S : Fin p → Finset K) :
    Matrix (Fin t ⊕ Fin p) (Fin t ⊕ Fin p) K :=
  Matrix.of fun i j => a j ^ Sum.elim (fun r : Fin t => r.val)
    (fun r : Fin p => r.val + #(S r)) i

-- Multilinearity separates the polynomial weight from the determinant of powers.
private theorem det_expansion
    (B : Finset K) (a : Fin t ⊕ Fin p → K) :
    (cert B a).det = ∑ S ∈ Fintype.piFinset (fun _ : Fin p => B.powerset),
      (∏ i, (∏ y ∈ S i, C (-y)) * X ^ (#B - #(S i))) * C (powers a S).det := by
  rw [← det_transpose, det_apply']
  simp only [Fintype.prod_sum_type, transpose_apply, cert, of_apply, Sum.elim_inl,
    Sum.elim_inr, row_expansion, prod_univ_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [RingHom.map_det, ← det_transpose, det_apply', mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Fintype.prod_sum_type, transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    powers, of_apply, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib]
  ring

private theorem degree_bound
    (B : Finset K) (a : Fin t ⊕ Fin p → K) (hb : t ≤ #B) :
    (cert B a).det.natDegree ≤ p * (#B - t) := by
  rw [det_expansion]
  refine natDegree_sum_le_of_forall_le _ _ fun S hS => ?_
  by_cases hn : Function.Injective (Sum.elim (fun i : Fin t => i.val)
      (fun i : Fin p => i.val + #(S i)))
  · have hk (i : Fin p) : #(S i) ≤ #B :=
      card_le_card (mem_powerset.mp (Fintype.mem_piFinset.mp hS i))
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero]
    refine (natDegree_prod_le _ _).trans ((sum_le_sum ?_).trans
      (exponent_bound #B hb (fun i => #(S i)) hk hn))
    intro i _
    rw [← map_prod]
    exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow, zero_add])
  · unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i, j, hij, hne⟩ := hn
    have h : (powers a S).det = 0 := by
      refine det_zero_of_row_eq hne (funext fun r => ?_)
      simp only [powers, of_apply, hij]
    simp [h]

-- At the given level the matrix specializes to two Vandermonde blocks
-- on the diagonal, with a nonzero multiplier on each remaining column.
private theorem nonzero [DecidableEq K] (B : Finset K) (a : Fin t ⊕ Fin p → K)
    (ha : Function.Injective a) (z : K)
    (hz : ∀ j, z ∈ B.image (fun y => a j * y) ↔ Sum.isLeft j = true) :
    (cert B a).det ≠ 0 := by
  let f (j : Fin t ⊕ Fin p) := eval z (factor B (a j))
  have hf (j) : f j = 0 ↔ Sum.isLeft j = true := by
    rw [← hz, mem_image]
    simp only [f, factor, eval_prod, eval_sub, eval_X, eval_C, prod_eq_zero_iff, sub_eq_zero]
    exact exists_congr fun y => and_congr_right fun _ => eq_comm
  let u := fun i : Fin t => a (.inl i)
  let v := fun i : Fin p => a (.inr i)
  let w := fun i : Fin p => f (.inr i)
  have hm : (evalRingHom z).mapMatrix (cert B a) =
      fromBlocks (vandermonde u)ᵀ (Matrix.of fun i j => v j ^ i.val)
        0 (Matrix.of fun i j => w j * (vandermonde v)ᵀ i j) := by
    ext (i | i) (j | j)
    · change eval z (C (a (.inl j) ^ i.val)) = u j ^ i.val
      exact eval_C
    · change eval z (C (a (.inr j) ^ i.val)) = v j ^ i.val
      exact eval_C
    · change eval z (C (a (.inl j) ^ i.val) * factor B (a (.inl j))) = 0
      rw [eval_mul, show eval z (factor B (a (.inl j))) = 0 from (hf _).mpr rfl, mul_zero]
    · change eval z (C (a (.inr j) ^ i.val) * factor B (a (.inr j))) = w j * v j ^ i.val
      simp only [eval_mul, eval_C, w, v, f, mul_comm]
  have hw : ∏ j, w j ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j _ h => ?_
    exact Bool.false_ne_true ((hf (.inr j)).mp h)
  have hu : (vandermonde u).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr (ha.comp Sum.inl_injective)
  have hv : (vandermonde v).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr (ha.comp Sum.inr_injective)
  intro h
  have he := congrArg (evalRingHom z) h
  rw [RingHom.map_det, hm, det_fromBlocks_zero₂₁, det_mul_row, det_transpose,
    det_transpose, map_zero] at he
  exact mul_ne_zero hu (mul_ne_zero hw hv) he

-- For each determinant term, at most t columns use a row from the first block.
-- Every other column containing a representation contributes a linear factor.
private theorem root_bound [DecidableEq K] (B : Finset K) (a : Fin t ⊕ Fin p → K) (z : K)
    (hn : (cert B a).det ≠ 0) :
    #{j | z ∈ B.image (fun y => a j * y)} - t ≤ (cert B a).det.rootMultiplicity z := by
  rw [le_rootMultiplicity_iff hn, det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let S := univ.filter fun j => z ∈ B.image (fun y => a j * y)
  let T := univ.image (fun i : Fin t => σ.symm (Sum.inl i))
  have ht : #T ≤ t := card_image_le.trans (by simp)
  have he : #S - t ≤ #(S \ T) := (Nat.sub_le_sub_left ht _).trans (le_card_sdiff T S)
  refine (pow_dvd_pow (X - C z) he).trans ?_
  refine Dvd.dvd.trans ?_ (prod_dvd_prod_of_subset (S \ T) univ _ (subset_univ _))
  rw [← Finset.prod_const]
  refine prod_dvd_prod_of_dvd _ _ fun j hj => ?_
  obtain ⟨hs, ht'⟩ := mem_sdiff.mp hj
  rcases hσ : σ j with i | i
  · exact False.elim (ht' (mem_image.mpr ⟨i, mem_univ _, by rw [← hσ, σ.symm_apply_apply]⟩))
  obtain ⟨y, hy, hz⟩ := mem_image.mp (mem_filter.mp hs).2
  change X - C z ∣ C (a j ^ i.val) * factor B (a j)
  rw [← hz]
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun w => X - C (a j * w)) hy) _

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

-- Enumerate the active columns first.
private theorem order_columns (A B : Finset G) (w : G) {t : ℕ}
    (hw : #{x ∈ A | w - x ∈ B} = t) :
    ∃ a : Fin t ⊕ Fin (#A - t) → G, Function.Injective a ∧ univ.image a = A ∧
      ∀ j, w - a j ∈ B ↔ Sum.isLeft j = true := by
  let P (x : A) := w - x.val ∈ B
  let : DecidablePred P := fun _ => inferInstanceAs (Decidable (_ ∈ B))
  have hc : Fintype.card {x // P x} = t := by
    rw [Fintype.card_subtype, show (univ : Finset A) = A.attach from rfl,
      filter_attach (fun x => w - x ∈ B), card_map, card_attach, hw]
  have hd : Fintype.card {x // ¬ P x} = #A - t := by
    rw [Fintype.card_subtype_compl, hc, Fintype.card_coe]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let f := (Fintype.equivFinOfCardEq hd).symm
  let g := (Equiv.sumCongr e f).trans (Equiv.sumCompl P)
  refine ⟨Subtype.val ∘ g, Subtype.val_injective.comp g.injective, ?_, ?_⟩
  · rw [← image_image, image_univ_equiv, show (univ : Finset A) = A.attach from rfl,
      attach_image_val]
  · rintro (i | i)
    · exact iff_of_true (e i).property rfl
    · exact iff_of_false (f i).property (by simp)

private theorem total [Fintype G] (A B : Finset G) :
    ∑ z : G, #{x ∈ A | z - x ∈ B} = #A * #B := by
  have eq (z : G) : #{x ∈ A | z - x ∈ B} = ∑ x ∈ A, if z - x ∈ B then 1 else 0 := by simp
  simp only [eq]
  rw [sum_comm]
  have h (x : G) : (∑ z : G, if z - x ∈ B then 1 else 0 : ℕ) = #B := by
    exact (Equiv.sum_comp (Equiv.subRight x) (fun z => if z ∈ B then (1 : ℕ) else 0)).trans
      (by simp)
  simp [h]

-- Convert the determinant bounds into a count by subtracting the excess.
private theorem estimate [Fintype G] (χ : G → K) (hi : Function.Injective χ)
    (hm : ∀ x y, χ (x + y) = χ x * χ y)
    (A B : Finset G) (w : G) (t : ℕ) (hw : #{x ∈ A | w - x ∈ B} = t) :
    t * (#A + #B - t) ≤ ∑ z : G, min t #{x ∈ A | z - x ∈ B} := by
  classical
  obtain ⟨a, ha, him, hs⟩ := order_columns A B w hw
  let D := B.image χ
  let c := χ ∘ a
  have mem (z : G) (j) : χ z ∈ D.image (fun y => c j * y) ↔ z - a j ∈ B := by
    constructor
    · intro h
      obtain ⟨_, hy, he⟩ := mem_image.mp h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hy
      have hz : a j + y = z := hi ((hm _ _).trans he)
      rwa [← hz, add_sub_cancel_left]
    · intro h
      exact mem_image.mpr ⟨_, mem_image_of_mem χ h, (hm _ _).symm.trans
        (congrArg χ (add_sub_cancel _ _))⟩
  have hna : t ≤ #A := hw ▸ card_filter_le A (fun x => w - x ∈ B)
  have hnb : t ≤ #B := by
    rw [← hw]
    exact card_le_card_of_injOn (fun x => w - x) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => sub_right_inj.mp h)
  have hd : #D = #B := card_image_of_injective B hi
  have hn := nonzero D c (hi.comp ha) (χ w) fun j => (mem w j).trans (hs j)
  have hdeg := degree_bound D c (by omega)
  rw [hd] at hdeg
  have hlow (z : G) : #{x ∈ A | z - x ∈ B} - t ≤
      (cert D c).det.rootMultiplicity (χ z) := by
    have h := root_bound D c (χ z) hn
    simpa only [← him, filter_image, card_image_of_injective _ ha, mem] using h
  have hroots := ForMathlib.Polynomial.sum_rootMultiplicity_le_natDegree
    (cert D c).det (univ.image χ)
  rw [sum_image hi.injOn] at hroots
  have h := (sum_le_sum (s := univ) fun z _ => hlow z).trans (hroots.trans hdeg)
  have he : (∑ z : G, min t #{x ∈ A | z - x ∈ B}) +
      ∑ z : G, (#{x ∈ A | z - x ∈ B} - t) = #A * #B := by
    rw [← total, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by omega
  have eq : t * (#A + #B - t) + (#A - t) * (#B - t) = #A * #B := by
    zify [hna, hnb, show t ≤ #A + #B by omega]
    ring
  omega

end Cslib.ExactLevel

namespace Cslib

/-- Pollard's inequality in a cyclic group at a level attained by the representation count. -/
public theorem cyclic_pollard_of_exact {N : ℕ} [NeZero N] (A B : Finset (ZMod N))
    (w : ZMod N) (t : ℕ) (hw : #{x ∈ A | w - x ∈ B} = t) :
    t * (#A + #B - t) ≤ ∑ z : ZMod N, min t #{x ∈ A | z - x ∈ B} :=
  ExactLevel.estimate ZMod.stdAddChar ZMod.injective_stdAddChar
    ZMod.stdAddChar.map_add_eq_mul A B w t hw

end Cslib
