/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.Basic
public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.LargeField
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Polylogarithmic partition-rank vs. analytic-rank bounds over `ZMod 2`

This module proves pure-integer analytic-rank subadditivity over `ZMod 2` (`𝔽₂`)
([Lovett2019], Theorem 1.5) and combines it via finite-field base change with the large-field
linear theorem (`Cslib.Tensor.hasPartitionRank_of_large_field`, [MoshkovitzZhu2022],
arXiv:2211.05780v2, Theorem 1.6) to obtain an unconditional explicit all-order partition-rank
upper bound for multilinear forms `T : (∀ k : Fin d, V k) →ₘₗ[ZMod 2] ZMod 2`.

The base-change route from Theorem 1.6 yields a polylogarithmic overhead `(log₂ a) ^ (d - 1)`
over `ZMod 2` (the `O_d(a · (log a) ^ (d - 1))` regime noted in [MoshkovitzZhu2022],
arXiv:2211.05780v2, Remark 1.1), using purely algebraic and integer-counting arguments with zero
`Real`, `Complex`, or `MeasureTheory` imports. Extending from `ZMod 2` to all finite fields and
improving the polylogarithmic factor to the first-power `O_d(a · log a)` bound of
[MoshkovitzZhu2022], Theorem 2 is tracked in #15021.

## Main definitions

* `Cslib.Tensor.moshkovitzZhuBound`: explicit monotone bound of order `O_d(a · (log₂ a) ^ (d - 1))`
  for `ZMod 2` multilinear forms of order `d`.

## Main results

* `Cslib.Tensor.card_sliceZeroFinset_mul_le_zmod_two`: pure-integer analytic-rank subadditivity
  over `ZMod 2` ([Lovett2019], Theorem 1.5).
* `Cslib.Tensor.monotone_moshkovitzZhuBound`: monotonicity of `moshkovitzZhuBound d`.
* `Cslib.Tensor.hasPartitionRank_moshkovitzZhuBound_zmod_two`: unconditional `ZMod 2`
  partition-rank bound `O_d(a · (log₂ a) ^ (d - 1))` for all `d ≥ 2` (after [MoshkovitzZhu2022],
  arXiv:2211.05780v2, Remark 1.1; see #15021 for all finite fields and Theorem 2).

## References

* [Lovett2019], Theorem 1.5 (subadditivity of analytic rank).
* [MoshkovitzZhu2022], arXiv:2211.05780v2, Theorem 1.6 and Remark 1.1 (large-field linear bound
  and polylogarithmic base-change regime; see #15021 for Theorem 2 over all finite fields).
-/

public section

namespace Cslib.Tensor

open scoped BigOperators

/-- Explicit monotone polylogarithmic partition-rank bound of order `O_d(a · (log₂ a) ^ (d - 1))`
for `ZMod 2` (`𝔽₂`) multilinear forms of order `d` (arising from base change on
[MoshkovitzZhu2022], arXiv:2211.05780v2, Theorem 1.6 as in Remark 1.1; see #15021 for the
first-power log Theorem 2 bound over all finite fields). -/
@[expose] def moshkovitzZhuBound (d a : ℕ) : ℕ :=
  if a = 0 then 0
  else if d ≤ 2 then a
  else
    let k := d - 2
    let L := Nat.log 2 a
    let s := Nat.log 2 (L + 1) + 3 * k + 2
    let m := k * L + k ^ 2 * s + 2 * d - 2
    (2 ^ (d - 1) - 1) * a * m ^ (d - 1)

/-! ### Pure-integer analytic-rank subadditivity over `ZMod 2` ([Lovett2019], Theorem 1.5) -/

section LovettSubadditivity

private lemma negOnePow_zmod_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  revert a b
  decide

private lemma sum_negOnePow_eq_ite_of_add {U : Type*} [AddCommGroup U] [Fintype U]
    (ℓ : U → ZMod 2) (hℓ : ∀ u v, ℓ (u + v) = ℓ u + ℓ v) :
    ∑ v : U, (-1 : ℤ) ^ (ℓ v).val = if ∀ v, ℓ v = 0 then (Fintype.card U : ℤ) else 0 := by
  classical
  by_cases h0 : ∀ v, ℓ v = 0
  · simp only [h0, implies_true, ↓reduceIte, ZMod.val_zero, pow_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  · simp only [h0, ↓reduceIte]
    obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ 0 := not_forall.mp h0
    have hshift : ∑ v : U, (-1 : ℤ) ^ (ℓ (v + w)).val = ∑ v : U, (-1 : ℤ) ^ (ℓ v).val :=
      Fintype.sum_equiv (Equiv.addRight w) _ _ fun _ => rfl
    have hneg_val : ∀ a b : ZMod 2, b ≠ 0 → (-1 : ℤ) ^ (a + b).val = -((-1 : ℤ) ^ a.val) := by
      decide
    have hneg : ∑ v : U, (-1 : ℤ) ^ (ℓ (v + w)).val = -(∑ v : U, (-1 : ℤ) ^ (ℓ v).val) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [hℓ v w, hneg_val (ℓ v) (ℓ w) hw]
    linarith

private lemma piSplitAt_symm_update {d : ℕ} {V : Fin d → Type*} (j : Fin d)
    (y : ∀ k : {k : Fin d // k ≠ j}, V k.val) (v w : V j) :
    Function.update ((Equiv.piSplitAt j V).symm (v, y)) j w =
      (Equiv.piSplitAt j V).symm (w, y) := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp only [Function.update_self, Equiv.piSplitAt_symm_apply, ↓reduceDIte]
  · simp only [Function.update_of_ne hk, Equiv.piSplitAt_symm_apply, hk, ↓reduceDIte]

private lemma sum_negOnePow_eq_card_sliceZeroFinset {d : ℕ} {V : Fin d → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)] [∀ k, Fintype (V k)]
    (j : Fin d) (R : (∀ k : Fin d, V k) →ₘₗ[ZMod 2] ZMod 2) :
    ∑ x : ∀ k : Fin d, V k, (-1 : ℤ) ^ (R x).val =
      (Fintype.card (V j) : ℤ) * ((sliceZeroFinset j R).card : ℤ) := by
  classical
  let e := Equiv.piSplitAt j V
  rw [Fintype.sum_equiv e (fun x => (-1 : ℤ) ^ (R x).val)
      (fun p => (-1 : ℤ) ^ (R (e.symm p)).val)
      (fun x => congrArg (fun a => (-1 : ℤ) ^ (R a).val) (e.left_inv x).symm),
    Fintype.sum_prod_type_right]
  have hinner : ∀ y : ∀ k : {k : Fin d // k ≠ j}, V k.val,
      ∑ v : V j, (-1 : ℤ) ^ (R (e.symm (v, y))).val =
        if y ∈ sliceZeroFinset j R then (Fintype.card (V j) : ℤ) else 0 := fun y => by
    have hadd : ∀ u v : V j, R (e.symm (u + v, y)) = R (e.symm (u, y)) + R (e.symm (v, y)) :=
      fun u v => by
        rw [← piSplitAt_symm_update j y 0 (u + v), R.map_update_add,
          piSplitAt_symm_update, piSplitAt_symm_update]
    rw [sum_negOnePow_eq_ite_of_add (fun v => R (e.symm (v, y))) hadd]
    simp only [mem_sliceZeroFinset_iff, e]
  simp_rw [hinner]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma abs_sum_negOnePow_elim_mode {d : ℕ} {V : Fin d → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)] [∀ k, Fintype (V k)]
    (k : Fin d) (R : (∀ m : Fin d, V m) →ₘₗ[ZMod 2] ZMod 2)
    (L : Finset (Fin d) → (∀ m : Fin d, V m) → ZMod 2)
    (hL_indep : ∀ I x y, (∀ m ∈ I, x m = y m) → L I x = L I y)
    (hL_add : ∀ I, k ∈ I → ∀ x (u v : V k),
      L I (Function.update x k (u + v)) = L I (Function.update x k u) + L I (Function.update x k v))
    (F : Finset (Finset (Fin d))) :
    |∑ x : ∀ m : Fin d, V m, (-1 : ℤ) ^ (R x + ∑ I ∈ F, L I x).val| ≤
      ∑ x : ∀ m : Fin d, V m, (-1 : ℤ) ^ (R x + ∑ I ∈ F.filter (fun I => k ∈ I), L I x).val := by
  classical
  let e := Equiv.piSplitAt k V
  let F1 := F.filter fun I => k ∈ I
  let F0 := F.filter fun I => k ∉ I
  have hsplit : ∀ x, R x + ∑ I ∈ F, L I x = (∑ I ∈ F0, L I x) + (R x + ∑ I ∈ F1, L I x) :=
    fun x => by
      rw [← Finset.sum_filter_add_sum_filter_not F (fun I => k ∈ I) (fun I => L I x)]
      ring
  rw [Fintype.sum_equiv e _ (fun p => (-1 : ℤ) ^ (R (e.symm p) + ∑ I ∈ F, L I (e.symm p)).val)
      (fun x => by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right]
  rw [Fintype.sum_equiv e _ (fun p => (-1 : ℤ) ^ (R (e.symm p) + ∑ I ∈ F1, L I (e.symm p)).val)
      (fun x => by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have hA_indep : ∀ v : V k, ∑ I ∈ F0, L I (e.symm (v, y)) = ∑ I ∈ F0, L I (e.symm (0, y)) :=
    fun v => Finset.sum_congr rfl fun I hI => hL_indep I _ _ fun m hm => by
      have hmk : m ≠ k := fun h => (Finset.mem_filter.mp hI).2 (h ▸ hm)
      simp only [e, Equiv.piSplitAt_symm_apply, hmk, ↓reduceDIte]
  have hfact : ∑ v : V k, (-1 : ℤ) ^ (R (e.symm (v, y)) + ∑ I ∈ F, L I (e.symm (v, y))).val =
      (-1 : ℤ) ^ (∑ I ∈ F0, L I (e.symm (0, y))).val *
        ∑ v : V k, (-1 : ℤ) ^ (R (e.symm (v, y)) + ∑ I ∈ F1, L I (e.symm (v, y))).val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hsplit, negOnePow_zmod_add, hA_indep v]
  have hP_add : ∀ u v : V k,
      R (e.symm (u + v, y)) + ∑ I ∈ F1, L I (e.symm (u + v, y)) =
        (R (e.symm (u, y)) + ∑ I ∈ F1, L I (e.symm (u, y))) +
        (R (e.symm (v, y)) + ∑ I ∈ F1, L I (e.symm (v, y))) := fun u v => by
    have hRadd : R (e.symm (u + v, y)) = R (e.symm (u, y)) + R (e.symm (v, y)) := by
      rw [← piSplitAt_symm_update k y 0 (u + v), R.map_update_add,
        piSplitAt_symm_update, piSplitAt_symm_update]
    have hLadd : ∑ I ∈ F1, L I (e.symm (u + v, y)) =
        ∑ I ∈ F1, L I (e.symm (u, y)) + ∑ I ∈ F1, L I (e.symm (v, y)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [← piSplitAt_symm_update k y 0 (u + v), hL_add I (Finset.mem_filter.mp hI).2,
        piSplitAt_symm_update, piSplitAt_symm_update]
    rw [hRadd, hLadd]
    ring
  have hS_nonneg :
      0 ≤ ∑ v : V k, (-1 : ℤ) ^ (R (e.symm (v, y)) + ∑ I ∈ F1, L I (e.symm (v, y))).val := by
    rw [sum_negOnePow_eq_ite_of_add _ hP_add]
    split_ifs <;> positivity
  rw [hfact, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hS_nonneg]

private lemma abs_sum_negOnePow_add_lower_le {d : ℕ} (hd : 1 ≤ d) {V : Fin d → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)] [∀ k, Fintype (V k)]
    (R : (∀ k : Fin d, V k) →ₘₗ[ZMod 2] ZMod 2)
    (L : Finset (Fin d) → (∀ k : Fin d, V k) → ZMod 2)
    (hL_indep : ∀ I x y, (∀ m ∈ I, x m = y m) → L I x = L I y)
    (hL_add : ∀ I (k : Fin d), k ∈ I → ∀ x (u v : V k),
      L I (Function.update x k (u + v)) =
        L I (Function.update x k u) + L I (Function.update x k v)) :
    |∑ x : ∀ k : Fin d, V k,
      (-1 : ℤ) ^ (R x + ∑ I ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)), L I x).val| ≤
    ∑ x : ∀ k : Fin d, V k, (-1 : ℤ) ^ (R x).val := by
  classical
  let Psub : Finset (Finset (Fin d)) := Finset.univ.erase Finset.univ
  let Fset (r : ℕ) : Finset (Finset (Fin d)) :=
    Psub.filter fun I => ∀ j : Fin d, j.val < r → j ∈ I
  have hFsucc : ∀ (r : ℕ) (hr : r < d),
      (Fset r).filter (fun I => (⟨r, hr⟩ : Fin d) ∈ I) = Fset (r + 1) := fun r hr => by
    ext I
    simp only [Fset, Finset.mem_filter]
    refine ⟨fun ⟨⟨hI, hlt⟩, hkI⟩ => ⟨hI, fun j hj => ?_⟩,
      fun ⟨hI, hlt⟩ => ⟨⟨hI, fun j hj => hlt j (by omega)⟩, hlt ⟨r, hr⟩ (Nat.lt_succ_self r)⟩⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | h
    · exact hlt j h
    · exact (show j = ⟨r, hr⟩ from Fin.ext h) ▸ hkI
  have hchain : ∀ r ≤ d,
      |∑ x : ∀ k : Fin d, V k, (-1 : ℤ) ^ (R x + ∑ I ∈ Fset 0, L I x).val| ≤
        |∑ x : ∀ k : Fin d, V k, (-1 : ℤ) ^ (R x + ∑ I ∈ Fset r, L I x).val| := by
    intro r hrd
    induction r with
    | zero => exact le_rfl
    | succ r ih =>
      have hstep := abs_sum_negOnePow_elim_mode ⟨r, by omega⟩ R L hL_indep
        (fun I hk => hL_add I ⟨r, by omega⟩ hk) (Fset r)
      rw [hFsucc r (by omega)] at hstep
      exact (ih (by omega)).trans (hstep.trans (le_abs_self _))
  have hF0 : Fset 0 = Psub :=
    Finset.filter_true_of_mem fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)
  have hFd : Fset d = ∅ := Finset.filter_eq_empty_iff.mpr fun I hI h =>
    (Finset.mem_erase.mp hI).1 (Finset.eq_univ_iff_forall.mpr fun j => h j j.isLt)
  have hnonneg : 0 ≤ ∑ x : ∀ k : Fin d, V k, (-1 : ℤ) ^ (R x).val := by
    rw [sum_negOnePow_eq_card_sliceZeroFinset ⟨0, hd⟩ R]
    positivity
  simpa only [hF0, hFd, Finset.sum_empty, add_zero, abs_of_nonneg hnonneg] using hchain d le_rfl

/-- Pure-integer analytic-rank subadditivity over `ZMod 2` ([Lovett2019], Theorem 1.5): for any
`d`-linear forms `S, T : (∀ k : Fin d, V k) →ₘₗ[ZMod 2] ZMod 2` over finite `ZMod 2`-vector
spaces and any mode `j : Fin d`,
`(sliceZeroFinset j S).card * (sliceZeroFinset j T).card ≤ (∏ k ≠ j, |V k|) * |Z_j(S + T)|`. -/
theorem card_sliceZeroFinset_mul_le_zmod_two {d : ℕ} {V : Fin d → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)] [∀ k, Fintype (V k)]
    (j : Fin d) (S T : (∀ k : Fin d, V k) →ₘₗ[ZMod 2] ZMod 2) :
    (sliceZeroFinset j S).card * (sliceZeroFinset j T).card ≤
      (∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) *
        (sliceZeroFinset j (S + T)).card := by
  classical
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (Fin.pos j).ne'
  have hdecouple : ∀ y : ∀ k : Fin d, V k,
      ∑ x : ∀ k : Fin d, V k, (-1 : ℤ) ^ (S x + T (x + y)).val ≤
        ∑ x : ∀ k : Fin d, V k, (-1 : ℤ) ^ ((S + T) x).val := fun y => by
    let L (I : Finset (Fin d)) (x : ∀ k : Fin d, V k) : ZMod 2 := T (I.piecewise x y)
    have hL_indep : ∀ I x₁ x₂, (∀ m ∈ I, x₁ m = x₂ m) → L I x₁ = L I x₂ := fun I _ _ h12 =>
      congrArg T (Finset.piecewise_congr I h12 fun _ _ => rfl)
    have hL_add : ∀ I (k : Fin d), k ∈ I → ∀ x (u v : V k),
        L I (Function.update x k (u + v)) =
          L I (Function.update x k u) + L I (Function.update x k v) := fun I k hk x u v => by
      dsimp only [L]
      simp only [← Finset.update_piecewise_of_mem I x y hk, T.map_update_add]
    have heq : ∀ x, S x + T (x + y) =
        (S + T) x + ∑ I ∈ Finset.univ.erase (Finset.univ : Finset (Fin d)), L I x := fun x => by
      rw [T.map_add_univ x y, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Finset.univ)]
      simp only [add_apply, Finset.piecewise_univ, L]
      ring
    simp_rw [heq]
    exact (le_abs_self _).trans (abs_sum_negOnePow_add_lower_le hd1 (S + T) L hL_indep hL_add)
  have hprod_int : (∑ x : ∀ k : Fin d, V k, (-1 : ℤ) ^ (S x).val) *
        (∑ z : ∀ k : Fin d, V k, (-1 : ℤ) ^ (T z).val) ≤
      ((∏ k : Fin d, Fintype.card (V k) : ℕ) : ℤ) *
        (∑ x : ∀ k : Fin d, V k, (-1 : ℤ) ^ ((S + T) x).val) := by
    calc (∑ x, (-1 : ℤ) ^ (S x).val) * (∑ z, (-1 : ℤ) ^ (T z).val)
        = ∑ x, ∑ z, (-1 : ℤ) ^ (S x + T z).val := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => (negOnePow_zmod_add _ _).symm
      _ = ∑ x, ∑ y, (-1 : ℤ) ^ (S x + T (x + y)).val :=
          Finset.sum_congr rfl fun x _ =>
            (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl).symm
      _ = ∑ y, ∑ x, (-1 : ℤ) ^ (S x + T (x + y)).val := Finset.sum_comm
      _ ≤ ∑ _y : ∀ k : Fin d, V k, ∑ x, (-1 : ℤ) ^ ((S + T) x).val :=
          Finset.sum_le_sum fun y _ => hdecouple y
      _ = ((∏ k : Fin d, Fintype.card (V k) : ℕ) : ℤ) * ∑ x, (-1 : ℤ) ^ ((S + T) x).val := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi]
  rw [sum_negOnePow_eq_card_sliceZeroFinset j S, sum_negOnePow_eq_card_sliceZeroFinset j T,
    sum_negOnePow_eq_card_sliceZeroFinset j (S + T),
    Fintype.prod_eq_mul_prod_subtype_ne (fun k => Fintype.card (V k)) j] at hprod_int
  suffices (((sliceZeroFinset j S).card * (sliceZeroFinset j T).card : ℕ) : ℤ) ≤
      (((∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) *
        (sliceZeroFinset j (S + T)).card : ℕ) : ℤ) by
    exact_mod_cast this
  refine le_of_mul_le_mul_left ?_
    (show (0 : ℤ) < (Fintype.card (V j) : ℤ) * (Fintype.card (V j) : ℤ) by positivity)
  push_cast at hprod_int ⊢
  linarith

end LovettSubadditivity

/-! ### Finite-field base change via `GaloisField 2 m` (private internal machinery) -/

section BaseChange

private lemma card_sliceZeroFinset_sum_ge_of_subadd {F ι : Type*} [Field F] [Fintype F]
    {d N : ℕ} (j : Fin d) {a : ℕ} (s : Finset ι)
    (T : ι → (Fin d → Fin N → F) →ₘₗ[F] F)
    (hark : ∀ i ∈ s,
      ∏ _k : {k : Fin d // k ≠ j}, Fintype.card F ^ N ≤
        Fintype.card F ^ a * (sliceZeroFinset j (T i)).card)
    (hsub : ∀ S₁ S₂ : (Fin d → Fin N → F) →ₘₗ[F] F,
      (sliceZeroFinset j S₁).card * (sliceZeroFinset j S₂).card ≤
        (∏ _k : {k : Fin d // k ≠ j}, Fintype.card F ^ N) *
          (sliceZeroFinset j (S₁ + S₂)).card) :
    ∏ _k : {k : Fin d // k ≠ j}, Fintype.card F ^ N ≤
      Fintype.card F ^ (s.card * a) * (sliceZeroFinset j (∑ i ∈ s, T i)).card := by
  classical
  set q := Fintype.card F
  set M := ∏ _k : {k : Fin d // k ≠ j}, q ^ N
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_mul, pow_zero, one_mul, Finset.sum_empty]
    have huniv : sliceZeroFinset j (0 : (Fin d → Fin N → F) →ₘₗ[F] F) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ _ => rfl
    rw [huniv, Finset.card_univ, Fintype.card_pi]
    simp only [M, q, Fintype.card_fun, Fintype.card_fin, le_rfl]
  | @insert i₀ s' hi₀ ih =>
    have h0 := hark i₀ (Finset.mem_insert_self i₀ s')
    have hs' := ih fun i hi => hark i (Finset.mem_insert_of_mem hi)
    have hMpos : 0 < M := Nat.pos_of_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun _ _ => (pow_pos (Fintype.card_pos (α := F)) N).ne')
    refine Nat.le_of_mul_le_mul_left ?_ hMpos
    rw [Finset.sum_insert hi₀, Finset.card_insert_of_notMem hi₀]
    calc M * M
        ≤ (q ^ a * (sliceZeroFinset j (T i₀)).card) *
            (q ^ (s'.card * a) * (sliceZeroFinset j (∑ i ∈ s', T i)).card) :=
          Nat.mul_le_mul h0 hs'
      _ = q ^ ((s'.card + 1) * a) *
            ((sliceZeroFinset j (T i₀)).card * (sliceZeroFinset j (∑ i ∈ s', T i)).card) := by
          rw [Nat.add_mul, one_mul, pow_add]
          ring
      _ ≤ q ^ ((s'.card + 1) * a) *
            (M * (sliceZeroFinset j (T i₀ + ∑ i ∈ s', T i)).card) :=
          Nat.mul_le_mul_left _ (hsub (T i₀) (∑ i ∈ s', T i))
      _ = M * (q ^ ((s'.card + 1) * a) *
            (sliceZeroFinset j (T i₀ + ∑ i ∈ s', T i)).card) := by ring

private noncomputable def basisVecEquiv {F E : Type*} [Field F] [Field E] [Algebra F E] {m : ℕ}
    (ω : Module.Basis (Fin m) F E) (N : ℕ) : (Fin (m * N) → F) ≃ₗ[F] (Fin N → E) where
  toFun v i := ∑ u : Fin m, v (finProdFinEquiv (u, i)) • ω u
  invFun v p := ω.repr (v (finProdFinEquiv.symm p).2) (finProdFinEquiv.symm p).1
  map_add' v₁ v₂ := funext fun i => by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := funext fun i => by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  left_inv v := funext fun p => by
    change ω.coord (finProdFinEquiv.symm p).1
      (∑ u : Fin m, v (finProdFinEquiv (u, (finProdFinEquiv.symm p).2)) • ω u) = v p
    rw [map_sum]
    simp only [LinearMap.map_smul, Module.Basis.coord_apply, ω.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv v := funext fun i => by
    simp only [Equiv.symm_apply_apply]
    exact ω.sum_repr (v i)

private noncomputable def liftedTraceForm {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d N m : ℕ} (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) : (Fin d → Fin (m * N) → F) →ₘₗ[F] F :=
  π.compMultilinearMap (((extendTensor (R := E) T).restrictScalars F).compLinearMap
    fun _ => (basisVecEquiv ω N).toLinearMap)

private lemma analyticRank_lift_card_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {d N m : ℕ} (ω : Module.Basis (Fin m) F E) (i₀ : Fin m) (hω1 : ω i₀ = 1)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (j : Fin d) :
    (sliceZeroFinset j (extendTensor (R := E) T)).card =
      (sliceZeroFinset j (liftedTraceForm ω (ω.coord i₀) T)).card := by
  classical
  have hπ1 : ω.coord i₀ 1 = 1 := by
    simp only [Module.Basis.coord_apply, ← hω1, ω.repr_self, Finsupp.single_eq_same]
  let eSlice : (∀ _ : {k : Fin d // k ≠ j}, Fin N → E) ≃
      (∀ _ : {k : Fin d // k ≠ j}, Fin (m * N) → F) :=
    Equiv.piCongrRight fun _ => (basisVecEquiv ω N).symm.toEquiv
  have harg : ∀ v y, (fun k => basisVecEquiv ω N
        ((Equiv.piSplitAt j (fun _ => Fin (m * N) → F)).symm (v, y) k)) =
      (Equiv.piSplitAt j (fun _ => Fin N → E)).symm (basisVecEquiv ω N v, eSlice.symm y) :=
    fun v y => funext fun k => by
      by_cases hk : k = j
      · subst hk
        simp only [Equiv.piSplitAt_symm_apply, ↓reduceDIte]
      · simp only [Equiv.piSplitAt_symm_apply, hk, ↓reduceDIte]
        rfl
  refine Finset.card_bij (fun y _ => eSlice y) (fun y hy => ?_)
    (fun _ _ _ _ h => eSlice.injective h) (fun y' hy' => ?_)
  · rw [mem_sliceZeroFinset_iff] at hy ⊢
    intro v'
    simp only [liftedTraceForm, LinearMap.compMultilinearMap_apply,
      MultilinearMap.compLinearMap_apply, MultilinearMap.coe_restrictScalars,
      LinearEquiv.coe_toLinearMap, harg, eSlice.symm_apply_apply, hy (basisVecEquiv ω N v'),
      map_zero]
  · refine ⟨eSlice.symm y', ?_, eSlice.apply_symm_apply y'⟩
    rw [mem_sliceZeroFinset_iff] at hy' ⊢
    intro v
    by_contra hne
    set γ : E := extendTensor (R := E) T
      ((Equiv.piSplitAt j (fun _ => Fin N → E)).symm (v, eSlice.symm y'))
    have hγ_inv : extendTensor (R := E) T
        ((Equiv.piSplitAt j (fun _ => Fin N → E)).symm (γ⁻¹ • v, eSlice.symm y')) = 1 := by
      rw [← piSplitAt_symm_update (V := fun _ => Fin N → E) j (eSlice.symm y') 0 (γ⁻¹ • v),
        (extendTensor (R := E) T).map_update_smul, piSplitAt_symm_update, RingHom.id_apply,
        smul_eq_mul]
      exact inv_mul_cancel₀ hne
    have h0 := hy' ((basisVecEquiv ω N).symm (γ⁻¹ • v))
    simp only [liftedTraceForm, LinearMap.compMultilinearMap_apply,
      MultilinearMap.compLinearMap_apply, MultilinearMap.coe_restrictScalars,
      LinearEquiv.coe_toLinearMap, harg, LinearEquiv.apply_symm_apply, hγ_inv, hπ1] at h0
    exact one_ne_zero h0

private noncomputable def liftProj {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d N m : ℕ} (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F) (j : Fin d)
    (α : {k : Fin d // k ≠ j} → Fin m) (k : Fin d) :
    (Fin (m * N) → F) →ₗ[F] (Fin N → F) :=
  if h : k = j then
    { toFun := fun w idx =>
        ∑ u : Fin m, π (ω u * ∏ k' : {k' : Fin d // k' ≠ j}, ω (α k')) *
          w (finProdFinEquiv (u, idx))
      map_add' := fun w₁ w₂ => funext fun idx => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => funext fun idx => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  else
    { toFun := fun w idx => w (finProdFinEquiv (α ⟨k, h⟩, idx))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def liftSummand {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d N m : ℕ} (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F) (j : Fin d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (α : {k : Fin d // k ≠ j} → Fin m) :
    (Fin d → Fin (m * N) → F) →ₘₗ[F] F :=
  T.compLinearMap (liftProj ω π j α)

private lemma liftProj_surjective_of_ne {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d N m : ℕ} (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F) (j : Fin d)
    (α : {k : Fin d // k ≠ j} → Fin m) {k : Fin d} (hk : k ≠ j) :
    Function.Surjective (liftProj (N := N) ω π j α k) := fun v => by
  classical
  refine ⟨fun p => if (finProdFinEquiv.symm p).1 = α ⟨k, hk⟩ then v (finProdFinEquiv.symm p).2
      else 0, funext fun idx => ?_⟩
  simp only [liftProj, hk, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    ↓reduceIte]

private lemma analyticRank_lift_coeff_expand {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d N m : ℕ} (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F) (j : Fin d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (X : Fin d → Fin (m * N) → F) (idx : Fin d → Fin N) :
    π (algebraMap F E (T fun k => Pi.single (idx k) 1) *
        ∏ k : Fin d, basisVecEquiv ω N (X k) (idx k)) =
      ∑ α : {k : Fin d // k ≠ j} → Fin m,
        (T fun k => Pi.single (idx k) 1) *
          ((∑ u : Fin m, π (ω u * ∏ k' : {k' : Fin d // k' ≠ j}, ω (α k')) *
            X j (finProdFinEquiv (u, idx j))) *
          ∏ k' : {k' : Fin d // k' ≠ j},
            X k'.val (finProdFinEquiv (α k', idx k'.val))) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun k => basisVecEquiv ω N (X k) (idx k)) j]
  change π (algebraMap F E (T fun k => Pi.single (idx k) 1) *
      ((∑ u : Fin m, X j (finProdFinEquiv (u, idx j)) • ω u) *
        ∏ k' : {k' : Fin d // k' ≠ j},
          ∑ u : Fin m, X k'.val (finProdFinEquiv (u, idx k'.val)) • ω u)) = _
  rw [Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hprod_smul : (∏ k' : {k' : Fin d // k' ≠ j},
        (X k'.val (finProdFinEquiv (α k', idx k'.val))) • ω (α k')) =
      (∏ k' : {k' : Fin d // k' ≠ j}, X k'.val (finProdFinEquiv (α k', idx k'.val))) •
        (∏ k' : {k' : Fin d // k' ≠ j}, ω (α k')) := by
    simp_rw [Algebra.smul_def]
    rw [Finset.prod_mul_distrib, map_prod]
  rw [hprod_smul, ← Algebra.smul_def, Algebra.smul_def (X j _), Algebra.smul_def (∏ k', _)]
  have hrearr : (T fun k => Pi.single (idx k) 1) •
      ((algebraMap F E (X j (finProdFinEquiv (u, idx j))) * ω u) *
        (algebraMap F E (∏ k', X k'.val (finProdFinEquiv (α k', idx k'.val))) *
          ∏ k', ω (α k'))) =
      ((T fun k => Pi.single (idx k) 1) * X j (finProdFinEquiv (u, idx j)) *
        ∏ k', X k'.val (finProdFinEquiv (α k', idx k'.val))) •
        (ω u * ∏ k', ω (α k')) := by
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [hrearr, LinearMap.map_smul, smul_eq_mul]
  ring

private lemma analyticRank_lift_eq_sum {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d N m : ℕ} (ω : Module.Basis (Fin m) F E) (π : E →ₗ[F] F) (j : Fin d)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) :
    liftedTraceForm ω π T = ∑ α : {k : Fin d // k ≠ j} → Fin m, liftSummand ω π j T α := by
  ext X
  simp only [liftedTraceForm, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.coe_restrictScalars,
    LinearEquiv.coe_toLinearMap, sum_apply, extendTensor_apply, map_sum]
  simp_rw [analyticRank_lift_coeff_expand ω π j T X]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  change _ = T (fun k => liftProj ω π j α k (X k))
  rw [← extendTensor_self T, extendTensor_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun idx _ => ?_
  congr 1
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun k => liftProj ω π j α k (X k) (idx k)) j]
  congr 1
  · simp only [liftProj, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
  · exact Finset.prod_congr rfl fun k _ => by
      simp only [liftProj, k.property, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]

private lemma analyticRank_lift_extension {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {d N a m : ℕ} (hd : 2 ≤ d) (ω : Module.Basis (Fin m) F E) (i₀ : Fin m)
    (hω1 : ω i₀ = 1) (hcardE : Fintype.card E = Fintype.card F ^ m)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (j : Fin d)
    (hark : Fintype.card F ^ a * (sliceZeroFinset j T).card ≥
      ∏ _k : {k : Fin d // k ≠ j}, Fintype.card F ^ N)
    (hsub : ∀ S₁ S₂ : (Fin d → Fin (m * N) → F) →ₘₗ[F] F,
      (sliceZeroFinset j S₁).card * (sliceZeroFinset j S₂).card ≤
        (∏ _k : {k : Fin d // k ≠ j}, Fintype.card F ^ (m * N)) *
          (sliceZeroFinset j (S₁ + S₂)).card) :
    Fintype.card E ^ (m ^ (d - 2) * a) *
      (sliceZeroFinset j (extendTensor (R := E) T)).card ≥
    ∏ _k : {k : Fin d // k ≠ j}, Fintype.card (Fin N → E) := by
  classical
  let π : E →ₗ[F] F := ω.coord i₀
  have hlov := card_sliceZeroFinset_sum_ge_of_subadd j
    (Finset.univ : Finset ({k : Fin d // k ≠ j} → Fin m)) (liftSummand ω π j T)
    (fun α _ => by
      simpa only [liftSummand, Fintype.card_fun, Fintype.card_fin] using
        prod_card_le_mul_card_sliceZeroFinset_compLinearMap j T (liftProj ω π j α)
          (fun _ hk => liftProj_surjective_of_ne ω π j α hk)
          (by simpa only [Fintype.card_fun, Fintype.card_fin] using hark))
    hsub
  have hcard_α : (Finset.univ : Finset ({k : Fin d // k ≠ j} → Fin m)).card = m ^ (d - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  rw [← analyticRank_lift_eq_sum ω π j T, ← analyticRank_lift_card_eq ω i₀ hω1 T j, hcard_α]
    at hlov
  change ∏ _k : {k : Fin d // k ≠ j}, Fintype.card (Fin N → E) ≤ _
  have hprod_eq : (∏ _k : {k : Fin d // k ≠ j}, Fintype.card (Fin N → E)) =
      ∏ _k : {k : Fin d // k ≠ j}, Fintype.card F ^ (m * N) :=
    Finset.prod_congr rfl fun _ _ => by rw [Fintype.card_fun, Fintype.card_fin, hcardE, ← pow_mul]
  rw [hprod_eq, hcardE, ← pow_mul, ← mul_assoc, ← pow_succ', show (d - 2) + 1 = d - 1 by omega]
  exact hlov

private lemma hasPartitionRank_descent_extension {F E : Type*} [Field F] [Field E] [Algebra F E]
    {d N m r : ℕ} (ω : Module.Basis (Fin m) F E) (i₀ : Fin m) (hω1 : ω i₀ = 1)
    (T : (Fin d → Fin N → F) →ₘₗ[F] F) (hprk : HasPartitionRank r (extendTensor (R := E) T)) :
    HasPartitionRank (m * r) T := by
  classical
  let π : E →ₗ[F] F := ω.coord i₀
  have hπ1 : π 1 = 1 := by
    simp only [π, Module.Basis.coord_apply, ← hω1, ω.repr_self, Finsupp.single_eq_same]
  have hπ_alg : ∀ c : F, π (algebraMap F E c) = c := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul, hπ1, smul_eq_mul, mul_one]
  let emb : (Fin N → F) →ₗ[F] (Fin N → E) :=
    { toFun := fun v i => algebraMap F E (v i)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun c v => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, Algebra.smul_def] }
  rcases hprk with ⟨k, hk, I, A, B, hI, heq⟩
  let e : Fin k × Fin m ≃ Fin (k * m) := finProdFinEquiv
  refine ⟨k * m, by rw [mul_comm k m]; exact Nat.mul_le_mul_left m hk,
    fun p => I (e.symm p).1,
    fun p => (ω.coord (e.symm p).2).compMultilinearMap
      (((A (e.symm p).1).restrictScalars F).compLinearMap fun _ => emb),
    fun p => (π.comp (LinearMap.mulLeft F (ω (e.symm p).2))).compMultilinearMap
      (((B (e.symm p).1).restrictScalars F).compLinearMap fun _ => emb),
    fun p => hI (e.symm p).1, fun x => ?_⟩
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Module.Basis.coord_apply]
  rw [← Fintype.sum_equiv e (fun q : Fin k × Fin m =>
      ω.repr (A q.1 (fun j => emb (x j.val))) q.2 *
        π (ω q.2 * B q.1 (fun j => emb (x j.val)))) _
      (fun q => by rw [Equiv.symm_apply_apply]),
    Fintype.sum_prod_type]
  have hinner : ∀ i : Fin k,
      ∑ u : Fin m, ω.repr (A i (fun j => emb (x j.val))) u *
          π (ω u * B i (fun j => emb (x j.val))) =
        π (A i (fun j => emb (x j.val)) * B i (fun j => emb (x j.val))) := fun i => by
    conv_rhs => rw [← ω.sum_repr (A i (fun j => emb (x j.val))), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]
  simp_rw [hinner]
  rw [← map_sum, ← heq (fun k => emb (x k))]
  change T x = π (extendTensor (R := E) T (fun k i => Algebra.ofId F E (x k i)))
  rw [← extendTensor_map T (Algebra.ofId F E) x, extendTensor_self, Algebra.ofId_apply, hπ_alg]

private lemma hasPartitionRank_zmod_two_of_ext {d a m : ℕ} (hd : 3 ≤ d) (hm : 1 ≤ m)
    (hq : prkFieldThreshold d (m ^ (d - 2) * a) ≤ 2 ^ m) {V : Fin d → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)] [∀ k, Fintype (V k)]
    (T : (∀ k : Fin d, V k) →ₘₗ[ZMod 2] ZMod 2) (j : Fin d)
    (hark : 2 ^ a * (sliceZeroFinset j T).card ≥
      ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) :
    HasPartitionRank ((2 ^ (d - 1) - 1) * a * m ^ (d - 1)) T := by
  classical
  obtain ⟨N, proj, incl, hri⟩ := exists_fin_surjective_section (F := ZMod 2) (V := V)
  let T' : (Fin d → Fin N → ZMod 2) →ₘₗ[ZMod 2] ZMod 2 := T.compLinearMap proj
  have hark' : Fintype.card (ZMod 2) ^ a * (sliceZeroFinset j T').card ≥
      ∏ _k : {k : Fin d // k ≠ j}, Fintype.card (ZMod 2) ^ N := by
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
      prod_card_le_mul_card_sliceZeroFinset_compLinearMap j T proj
        (fun k _ => (hri k).surjective) hark
  have : NeZero m := ⟨by omega⟩
  let E := GaloisField 2 m
  let _ : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = Fintype.card (ZMod 2) ^ m := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 m (by omega), ZMod.card]
  have hfinFE : Module.finrank (ZMod 2) E = m := GaloisField.finrank 2 (by omega)
  have hli : LinearIndepOn (ZMod 2) id ({(1 : E)} : Set E) := LinearIndepOn.singleton one_ne_zero
  let b0 := Module.Basis.extend hli
  let _ : Fintype ↥(hli.extend (Set.subset_univ _)) := Fintype.ofFinite _
  let eIdx : ↥(hli.extend (Set.subset_univ _)) ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis b0, hfinFE])
  let ω : Module.Basis (Fin m) (ZMod 2) E := b0.reindex eIdx
  have h1mem : (1 : E) ∈ hli.extend (Set.subset_univ _) :=
    hli.subset_extend (Set.subset_univ _) (Set.mem_singleton 1)
  have hω1 : ω (eIdx ⟨1, h1mem⟩) = 1 := by
    simp only [ω, Module.Basis.reindex_apply, Equiv.symm_apply_apply, b0,
      Module.Basis.extend_apply_self]
  have harkE := analyticRank_lift_extension (by omega : 2 ≤ d) ω (eIdx ⟨1, h1mem⟩) hω1 hcardE
    T' j hark' fun S₁ S₂ => by
      simpa only [Fintype.card_fun, Fintype.card_fin] using
        card_sliceZeroFinset_mul_le_zmod_two j S₁ S₂
  have hprkE := hasPartitionRank_of_large_field (by omega : 2 ≤ d)
    (by simpa only [hcardE, ZMod.card] using hq) (extendTensor (R := E) T') j harkE
  have hdesc := hasPartitionRank_descent_extension ω (eIdx ⟨1, h1mem⟩) hω1 T' hprkE
  have hr_eq : m * ((2 ^ (d - 1) - 1) * (m ^ (d - 2) * a)) =
      (2 ^ (d - 1) - 1) * a * m ^ (d - 1) := by
    rw [show m ^ (d - 1) = m * m ^ (d - 2) by
      rw [← pow_succ', show (d - 2) + 1 = d - 1 by omega]]
    ring
  rw [hr_eq] at hdesc
  have hcomp : T'.compLinearMap incl = T := by
    ext x
    simp only [T', MultilinearMap.compLinearMap_apply]
    exact congrArg T (funext fun k => hri k (x k))
  simpa only [hcomp] using hdesc.compLinearMap incl

end BaseChange

/-! ### Closed-form arithmetic threshold, monotonicity, and `ZMod 2` bound -/

section ArithmeticBoundsAndMain

private lemma poly_le_two_pow_three_mul (k : ℕ) :
    3 * k ^ 3 + 3 * k ^ 2 + 4 * k + 2 ≤ 2 ^ (3 * k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 3 * (k + 1) ^ 3 + 3 * (k + 1) ^ 2 + 4 * (k + 1) + 2 ≤
        8 * (3 * k ^ 3 + 3 * k ^ 2 + 4 * k + 2) := by nlinarith
    rw [show 3 * (k + 1) + 2 = 3 + (3 * k + 2) by omega, pow_add]
    nlinarith

private lemma geom_sum_le_two_mul_pow {A : ℕ} (hA : 1 ≤ A) :
    ∀ p : ℕ, ∑ j ∈ Finset.range (p + 1), (A + 1) ^ j ≤ 2 * (A + 1) ^ p
  | 0 => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    omega
  | p + 1 => by
    rw [Finset.sum_range_succ, pow_succ']
    have ih := geom_sum_le_two_mul_pow hA p
    have hmul := Nat.mul_le_mul_right ((A + 1) ^ p) (by omega : 2 ≤ A + 1)
    omega

private lemma extDeg_le_two_pow_s {d a : ℕ} (hd : 3 ≤ d) :
    let k := d - 2
    let L := Nat.log 2 a
    let s := Nat.log 2 (L + 1) + 3 * k + 2
    k * L + k ^ 2 * s + 2 * d - 2 ≤ 2 ^ s := by
  intro k L s
  set r := Nat.log 2 (L + 1)
  have hL_lt : L + 1 < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) (L + 1)
  have hL_le : L ≤ 2 * 2 ^ r := by
    rw [pow_succ'] at hL_lt
    omega
  have hr_le : r ≤ 2 ^ r := (Nat.lt_two_pow_self (n := r)).le
  have h1_le : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hm_eq : k * L + k ^ 2 * s + 2 * d - 2 =
      k * L + k ^ 2 * r + (3 * k ^ 3 + 2 * k ^ 2 + 2 * k + 2) := by
    have hsub : k * L + k ^ 2 * (r + 3 * k + 2) + 2 * d - 2 =
        k * L + k ^ 2 * (r + 3 * k + 2) + (2 * k + 2) := by omega
    dsimp only [s]
    rw [hsub]
    ring
  have hpoly := Nat.mul_le_mul_right (2 ^ r) (poly_le_two_pow_three_mul k)
  rw [show 2 ^ s = 2 ^ (3 * k + 2) * 2 ^ r by rw [← pow_add]; congr 1; dsimp only [s]; omega]
  have h1 := Nat.mul_le_mul_left k hL_le
  have h2 := Nat.mul_le_mul_left (k ^ 2) hr_le
  have h3 := Nat.mul_le_mul_left (3 * k ^ 3 + 2 * k ^ 2 + 2 * k + 2) h1_le
  linarith

private lemma prkFieldThreshold_le_two_pow {d a : ℕ} (hd : 3 ≤ d) (ha : 1 ≤ a) :
    let k := d - 2
    let L := Nat.log 2 a
    let s := Nat.log 2 (L + 1) + 3 * k + 2
    let m := k * L + k ^ 2 * s + 2 * d - 2
    1 ≤ m ∧ prkFieldThreshold d (m ^ k * a) ≤ 2 ^ m := by
  intro k L s m
  have hk1 : 1 ≤ k := by omega
  have hm_ge : 2 * k + 2 ≤ m := by
    dsimp only [m, k]
    omega
  refine ⟨by omega, ?_⟩
  simp only [prkFieldThreshold, show ¬ (d ≤ 2) by omega, ↓reduceIte]
  refine max_le ?_ ?_
  · exact (show 2 * d - 2 ≤ m by dsimp only [m, k]; omega).trans (Nat.lt_two_pow_self (n := m)).le
  · set A := m ^ k * a
    have hmk_ge : 2 ≤ m ^ k :=
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ m ^ 1 := Nat.pow_le_pow_left (by omega) 1
        _ ≤ m ^ k := Nat.pow_le_pow_right (by omega) hk1
    have hA1 : 1 ≤ A := by
      have := Nat.mul_le_mul hmk_ge ha
      omega
    have hmu : ∑ j ∈ Finset.range (d - 2), (A + 1) ^ j ≤ 2 * (A + 2) ^ (k - 1) := by
      rw [show d - 2 = (k - 1) + 1 by omega]
      exact (geom_sum_le_two_mul_pow hA1 (k - 1)).trans
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _))
    have h2delta : 2 * ((A + 2) * (∑ j ∈ Finset.range (d - 2), (A + 1) ^ j) - (d - 2)) ≤
        4 * (A + 2) ^ k := by
      have h1 := Nat.mul_le_mul_left (A + 2) hmu
      have h2 : (A + 2) * (2 * (A + 2) ^ (k - 1)) = 2 * (A + 2) ^ k := by
        rw [← mul_assoc, mul_comm (A + 2) 2, mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]
      omega
    have ha_lt : a < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
    have hA2 : A + 2 ≤ m ^ k * 2 ^ (L + 1) := by
      have h1 : a ≤ 2 ^ (L + 1) - 1 := by omega
      calc A + 2 = m ^ k * a + 2 := rfl
        _ ≤ m ^ k * (2 ^ (L + 1) - 1) + m ^ k := Nat.add_le_add (Nat.mul_le_mul_left _ h1) hmk_ge
        _ = m ^ k * 2 ^ (L + 1) := by
            have hpow : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
            conv_rhs => rw [show 2 ^ (L + 1) = (2 ^ (L + 1) - 1) + 1 by omega]
            ring
    have hpow_m : (m ^ k) ^ k ≤ 2 ^ (k ^ 2 * s) :=
      calc (m ^ k) ^ k = m ^ (k ^ 2) := by rw [← pow_mul, sq]
        _ ≤ (2 ^ s) ^ (k ^ 2) := Nat.pow_le_pow_left (extDeg_le_two_pow_s hd) _
        _ = 2 ^ (k ^ 2 * s) := by rw [← pow_mul, mul_comm]
    calc 2 * ((A + 2) * (∑ j ∈ Finset.range (d - 2), (A + 1) ^ j) - (d - 2))
        ≤ 2 ^ 2 * (A + 2) ^ k := h2delta
      _ ≤ 2 ^ 2 * (m ^ k * 2 ^ (L + 1)) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA2 k)
      _ = 2 ^ (k * L + k + 2) * (m ^ k) ^ k := by
          rw [mul_pow, ← pow_mul 2, ← mul_assoc, mul_right_comm (2 ^ 2), ← pow_add]
          congr 2
          ring
      _ ≤ 2 ^ (k * L + 2 * k + 2) * 2 ^ (k ^ 2 * s) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) hpow_m
      _ = 2 ^ m := by
          rw [← pow_add]
          congr 1
          dsimp only [m, k]
          omega

/-- Monotonicity of the `ZMod 2` polylogarithmic partition-rank bound `moshkovitzZhuBound d`. -/
theorem monotone_moshkovitzZhuBound (d : ℕ) : Monotone (moshkovitzZhuBound d) := by
  intro a₁ a₂ hle
  by_cases ha1 : a₁ = 0
  · subst ha1
    simp only [moshkovitzZhuBound, ↓reduceIte, Nat.zero_le]
  · have ha2 : a₂ ≠ 0 := by omega
    simp only [moshkovitzZhuBound, ha1, ha2, ↓reduceIte]
    split_ifs with hd2
    · exact hle
    · have hL : Nat.log 2 a₁ ≤ Nat.log 2 a₂ := Nat.log_mono_right hle
      have hlogL : Nat.log 2 (Nat.log 2 a₁ + 1) ≤ Nat.log 2 (Nat.log 2 a₂ + 1) :=
        Nat.log_mono_right (Nat.add_le_add_right hL 1)
      have hm : (d - 2) * Nat.log 2 a₁ +
            (d - 2) ^ 2 * (Nat.log 2 (Nat.log 2 a₁ + 1) + 3 * (d - 2) + 2) + 2 * d - 2 ≤
          (d - 2) * Nat.log 2 a₂ +
            (d - 2) ^ 2 * (Nat.log 2 (Nat.log 2 a₂ + 1) + 3 * (d - 2) + 2) + 2 * d - 2 := by
        apply Nat.sub_le_sub_right
        apply Nat.add_le_add_right
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hL)
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hlogL _) _))
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hle) (Nat.pow_le_pow_left hm _)

/-- Over `ZMod 2` (`𝔽₂`), any `d`-linear form `T : (∀ k : Fin d, V k) →ₘₗ[ZMod 2] ZMod 2`
(`d ≥ 2`) with analytic rank at most `a` (expressed via mode-`j` slice-zero density
`2 ^ a * (sliceZeroFinset j T).card ≥ ∏ k ≠ j, Fintype.card (V k.val)`) has partition rank at most
`moshkovitzZhuBound d a` (of order `O_d(a · (log₂ a) ^ (d - 1))`, proved after
[MoshkovitzZhu2022], arXiv:2211.05780v2, Remark 1.1 via base change from Theorem 1.6 and
[Lovett2019], Theorem 1.5; extending to all finite fields with the first-power `O_d(a · log a)`
bound of Theorem 2 is tracked in #15021). -/
theorem hasPartitionRank_moshkovitzZhuBound_zmod_two {d : ℕ} (hd : 2 ≤ d) {V : Fin d → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module (ZMod 2) (V k)] [∀ k, Fintype (V k)]
    {a : ℕ} (T : (∀ k : Fin d, V k) →ₘₗ[ZMod 2] ZMod 2) (j : Fin d)
    (hark : 2 ^ a * (sliceZeroFinset j T).card ≥
      ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) :
    HasPartitionRank (moshkovitzZhuBound d a) T := by
  by_cases ha : a = 0
  · subst ha
    simpa only [moshkovitzZhuBound, ↓reduceIte] using
      hasPartitionRank_zero_of_sliceZero_ge j (by simpa only [pow_zero, one_mul] using hark)
  · by_cases hd2 : d ≤ 2
    · have hdeq : d = 2 := by omega
      subst hdeq
      simp only [moshkovitzZhuBound, ha, le_rfl, ↓reduceIte]
      exact hasPartitionRank_two_of_sliceZero T j (by simpa only [ZMod.card] using hark)
    · have hd3 : 3 ≤ d := by omega
      obtain ⟨hm1, hq⟩ := prkFieldThreshold_le_two_pow hd3 (by omega : 1 ≤ a)
      simp only [moshkovitzZhuBound, ha, hd2, ↓reduceIte]
      exact hasPartitionRank_zmod_two_of_ext hd3 hm1 hq T j hark

end ArithmeticBoundsAndMain

-- Concrete non-vacuity witness: the nonzero rank-1 trilinear form over `ZMod 2` satisfies the
-- analytic-rank hypothesis of `hasPartitionRank_moshkovitzZhuBound_zmod_two` with `d = 3`, `a = 1`.
private example :
    let T : (Fin 3 → ZMod 2) →ₘₗ[ZMod 2] ZMod 2 := MultilinearMap.mkPiAlgebraFin (ZMod 2) 3 (ZMod 2)
    HasPartitionRank (moshkovitzZhuBound 3 1) T := by
  intro T
  refine hasPartitionRank_moshkovitzZhuBound_zmod_two (by decide : 2 ≤ 3) T 0 ?_
  have h0 : (fun _ : {k : Fin 3 // k ≠ 0} => (0 : ZMod 2)) ∈ sliceZeroFinset 0 T := by
    rw [mem_sliceZeroFinset_iff]
    intro v
    change (List.ofFn (Equiv.piSplitAt 0 (fun _ : Fin 3 => ZMod 2) |>.symm
      (v, fun _ => 0))).prod = 0
    simp [List.ofFn_succ]
  have h1 : (fun k : {k : Fin 3 // k ≠ 0} => if k.val = 1 then (1 : ZMod 2) else 0) ∈
      sliceZeroFinset 0 T := by
    rw [mem_sliceZeroFinset_iff]
    intro v
    change (List.ofFn (Equiv.piSplitAt 0 (fun _ : Fin 3 => ZMod 2) |>.symm
      (v, fun k => if k.val = 1 then 1 else 0))).prod = 0
    simp [List.ofFn_succ]
  have hne : (fun _ : {k : Fin 3 // k ≠ 0} => (0 : ZMod 2)) ≠
      (fun k : {k : Fin 3 // k ≠ 0} => if k.val = 1 then (1 : ZMod 2) else 0) := by
    intro h
    have := congr_fun h ⟨1, by decide⟩
    simp at this
  have hcard : 2 ≤ (sliceZeroFinset 0 T).card := by
    simpa [Finset.card_pair hne] using
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h1⟩)
  have hprod : ∏ _k : {k : Fin 3 // k ≠ 0}, Fintype.card (ZMod 2) = 4 := by decide
  rw [hprod]
  omega

end Cslib.Tensor

end
