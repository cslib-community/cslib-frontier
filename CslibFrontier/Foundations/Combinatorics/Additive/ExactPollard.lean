/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Zify
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pollard's bound at an attained representation count

Let `A` and `B` be arbitrary subsets of a finite cyclic group, of sizes `a` and `b`.
If one sum has exactly `t` representations, then counting at most `t` representations
at each sum gives a total of at least `t * (a + b - t)`. This is an original result.
No unit-difference condition is needed. The hypothesis concerns a sum of the two
sets, not a difference. A level skipped by the representation count need not work.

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
  have hc : #S = p := by
    unfold S
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  let e := S.orderEmbOfFin hc
  have hsum : ∑ i, f i = ∑ i ∈ S, i := by unfold S; rw [sum_image hf.injOn]
  rw [hsum]
  conv_rhs => rw [← S.image_orderEmbOfFin_univ hc]
  rw [sum_image e.injective.injOn]
  refine sum_le_sum fun i _ => ?_
  have lower (j : ℕ) (hj : j < p) : j ≤ e ⟨j, hj⟩ := by
    induction j with
    | zero => omega
    | succ j ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (e.strictMono (show (⟨j, by omega⟩ : Fin p) < ⟨j + 1, hj⟩ from Nat.lt_succ_self _)))
  exact lower i.val i.isLt

-- In a nonzero term, the new exponents avoid the first t and one another.
private theorem exponent_bound (b : ℕ) (hb : t ≤ b) (k : Fin p → ℕ) (hk : ∀ i, k i ≤ b)
    (hinj : Function.Injective (Sum.elim (fun i : Fin t => i.val)
      (fun i : Fin p => i.val + k i))) : ∑ i, (b - k i) ≤ p * (b - t) := by
  have ht (i : Fin p) : t ≤ i.val + k i := by
    by_contra! h
    have he : (Sum.inl ⟨_, h⟩ : Fin t ⊕ Fin p) = Sum.inr i := hinj rfl
    contradiction
  let f (i : Fin p) := i.val + k i - t
  have hi : Function.Injective f := by
    intro i j h
    unfold f at h
    have he : i.val + k i = j.val + k j := by
      have := ht i
      have := ht j
      omega
    have he' : (Sum.inr i : Fin t ⊕ Fin p) = Sum.inr j := hinj he
    exact Sum.inr.inj he'
  have h := sum_ge_index f hi
  have eq : ∑ i, (b - k i) + ∑ i, f i = ∑ i : Fin p, (b - t + i.val) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      unfold f
      have := ht i
      have := hk i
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
  let S := {x ∈ A | w - x ∈ B}
  let U := A \ S
  have hs : S ⊆ A := filter_subset _ _
  have hu : #U = #A - t := by unfold U; rw [card_sdiff_of_subset hs, hw]
  let e : Fin t ≃ S := (Finset.equivFinOfCardEq hw).symm
  let f : Fin (#A - t) ≃ U := (Finset.equivFinOfCardEq hu).symm
  let a : Fin t ⊕ Fin (#A - t) → G := Sum.elim (fun i => (e i).val) (fun i => (f i).val)
  have h (j) : a j ∈ A ∧ (w - a j ∈ B ↔ Sum.isLeft j = true) := by
    cases j with
    | inl i =>
      obtain ⟨ha, hb⟩ := mem_filter.mp (e i).property
      exact ⟨ha, iff_of_true hb rfl⟩
    | inr i =>
      obtain ⟨ha, hn⟩ := mem_sdiff.mp (f i).property
      exact ⟨ha, iff_of_false (fun hb => hn (mem_filter.mpr ⟨ha, hb⟩)) (by simp)⟩
  have he : univ.image a = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      exact (h j).1
    · intro hx
      by_cases h' : x ∈ S
      · exact mem_image.mpr ⟨.inl (e.symm ⟨x, h'⟩), mem_univ _, by simp [a]⟩
      · have h'' : x ∈ U := mem_sdiff.mpr ⟨hx, h'⟩
        exact mem_image.mpr ⟨.inr (f.symm ⟨x, h''⟩), mem_univ _, by simp [a]⟩
  refine ⟨a, ?_, he, fun j => (h j).2⟩
  have ht : t ≤ #A := hw ▸ card_le_card hs
  have hc : #(univ.image a) = #(univ : Finset (Fin t ⊕ Fin (#A - t))) := by
    rw [he, card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  exact fun i j hij => (card_image_iff.mp hc) (mem_univ i) (mem_univ j) hij

omit [DecidableEq G] [AddCommGroup G] in
private theorem roots_budget [Fintype G] (χ : G → K) (hi : Function.Injective χ)
    (P : K[X]) :
    ∑ z : G, P.rootMultiplicity (χ z) ≤ P.natDegree := by
  classical
  have h : ∑ z : G, P.rootMultiplicity (χ z) =
      ∑ y ∈ univ.image χ, P.roots.count y := by
    rw [sum_image hi.injOn]
    simp only [Polynomial.count_roots]
  rw [h]
  refine le_trans ?_ (card_roots' P)
  rw [← Multiset.sum_count_eq_card (s := univ.image χ ∪ P.roots.toFinset)
    (m := P.roots) (fun _ ha => mem_union_right _ (Multiset.mem_toFinset.mpr ha))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)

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
  have h := (sum_le_sum (s := univ) fun z _ => hlow z).trans
    ((roots_budget χ hi _).trans hdeg)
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
    t * (#A + #B - t) ≤ ∑ z : ZMod N, min t #{x ∈ A | z - x ∈ B} := by
  let χ : ZMod N → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * x.val / N)
  have hm (x y : ZMod N) : χ (x + y) = χ x * χ y := by
    unfold χ
    rw [← Complex.exp_add]
    by_cases h : x.val + y.val < N
    · rw [ZMod.val_add_of_lt h, Nat.cast_add]
      ring_nf
    · have he := ZMod.val_add_val_of_le (le_of_not_gt h)
      have he' : (x.val : ℂ) + y.val = (x + y).val + (N : ℂ) := by exact_mod_cast he
      symm
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨1, ?_⟩
      rw [← add_div, ← mul_add, he', Int.cast_one]
      have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      rw [mul_add, add_div, mul_div_cancel_right₀ _ hn, one_mul]
  have hi : Function.Injective χ := by
    intro x y h
    have he : χ (x - y) = 1 := by
      have hz := hm (x - y) y
      rw [sub_add_cancel, h] at hz
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hz.symm.trans (one_mul _).symm)
    have hd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (NeZero.ne N)).mp he
    have hz := Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt (x - y))
    apply sub_eq_zero.mp
    simpa using congrArg (Nat.cast : ℕ → ZMod N) hz
  exact ExactLevel.estimate χ hi hm A B w t hw

end Cslib
