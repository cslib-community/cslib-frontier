/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.SymplecticBasic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import CslibFrontier.Tactic.SumRing

/-!
# Darboux's Alternating-Matrix Normal Form

Congruence classification of alternating matrices over an arbitrary field `K` (including
characteristic `2`).

## Main results

* `IsAlternatingMat.congr`: congruence `Pᵀ * Ω * P` preserves the alternating property over any
  commutative ring.
* `darboux_alternating_normal_form`: every alternating `n × n` matrix over a field `K` is
  congruent to `darbouxNormalMat n r K` for some `2 * r ≤ n`.
* `isUnit_iff_congr_darbouxSympForm`: an alternating matrix over a field is invertible if and only
  if `n = 2 * m` and it is congruent to `darbouxSympForm m K`.
* `even_of_isUnit_isAlternatingMat`: every invertible alternating matrix over a field has even
  dimension.

## Implementation notes

The proof proceeds by strong induction on `n`: given a nonzero entry `Ω i₀ j₀`, a permutation and
diagonal scaling normalize the `(0, 1)` entry to `1`, a square-zero unipotent transformation
eliminates all cross-terms between `{0, 1}` and `{2, ..., n - 1}`, the inductive normal form on the
trailing `(n - 2) × (n - 2)` block is lifted back into `GL_n(K)`, and an explicit coordinate
permutation `darbouxReorderPerm` interleaves the leading hyperbolic plane into contiguous Darboux
coordinates.

## References

* G. Darboux, *Sur le problème de Pfaff*, Bull. Sci. Math. Astron. (1882).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.SymplecticPSLAndBruhat

open scoped BigOperators Matrix

universe u

section Congruence

variable {n : ℕ} {K : Type u} [CommRing K]

private lemma alternating_quad_eq_zero {Ω : Matrix (Fin n) (Fin n) K}
    (hΩ : IsAlternatingMat Ω) (v : Fin n → K) :
    ∑ i : Fin n, ∑ j : Fin n, v i * Ω i j * v j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    rw [Finset.sum_add_distrib]
    have hdiag : v 0 * Ω 0 0 * v 0 = 0 := by
      rw [hΩ.diag_zero 0, mul_zero, zero_mul]
    have hsub : IsAlternatingMat (Matrix.of fun i j : Fin n => Ω i.succ j.succ) :=
      ⟨fun i => hΩ.diag_zero i.succ, fun i j => hΩ.skew i.succ j.succ⟩
    have hrest : ∑ i : Fin n, ∑ j : Fin n, v i.succ * Ω i.succ j.succ * v j.succ = 0 :=
      ih hsub (fun i => v i.succ)
    have hcross : ∑ j : Fin n, v 0 * Ω 0 j.succ * v j.succ +
        ∑ i : Fin n, v i.succ * Ω i.succ 0 * v 0 = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hΩ.skew 0 i.succ]
      ring
    rw [hdiag, zero_add, hrest, add_zero, hcross]

/-- Congruence `Pᵀ * Ω * P` preserves the alternating matrix property over any commutative ring. -/
theorem IsAlternatingMat.congr {Ω : Matrix (Fin n) (Fin n) K} (hΩ : IsAlternatingMat Ω)
    (P : Matrix (Fin n) (Fin n) K) :
    IsAlternatingMat (P.transpose * Ω * P) where
  diag_zero i := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hrew : ∑ k : Fin n, (∑ l : Fin n, P l i * Ω l k) * P k i =
        ∑ l : Fin n, ∑ k : Fin n, P l i * Ω l k * P k i := by
      sum_ring
    rw [hrew]
    exact alternating_quad_eq_zero hΩ (fun l => P l i)
  skew i j := by
    have hΩt : Ω.transpose = -Ω := by
      ext a b
      exact hΩ.skew a b
    have ht : (P.transpose * Ω * P).transpose = -(P.transpose * Ω * P) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΩt,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    exact congrFun (congrFun ht i) j

end Congruence

section ReorderAndElimination

private def darbouxPermUnit {n : ℕ} (K : Type u) [CommRing K]
    (π : Equiv.Perm (Fin n)) : Matrix.GeneralLinearGroup (Fin n) K where
  val := Matrix.of fun i j => if i = π j then 1 else 0
  inv := Matrix.of fun i j => if i = π⁻¹ j then 1 else 0
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π⁻¹ i)]
    · have h1 : π (π⁻¹ i) = i := π.apply_symm_apply i
      have h2 : π⁻¹ i = π⁻¹ j ↔ i = j := π.symm.injective.eq_iff
      simp only [h1, h2, ↓reduceIte, one_mul]
    · intro k _ hk
      have hne : i ≠ π k := fun h => hk (by rw [h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π i)]
    · have h1 : π⁻¹ (π i) = i := π.symm_apply_apply i
      have h2 : π i = π j ↔ i = j := π.injective.eq_iff
      simp only [h1, h2, ↓reduceIte, one_mul]
    · intro k _ hk
      have hne : i ≠ π⁻¹ k := fun h => hk (by rw [h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

private lemma darbouxPermUnit_congr_apply {n : ℕ} {K : Type u} [CommRing K]
    (π : Equiv.Perm (Fin n)) (Ω : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    ((darbouxPermUnit K π).val.transpose * Ω * (darbouxPermUnit K π).val) a b =
      Ω (π a) (π b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, darbouxPermUnit, Matrix.of_apply]
  rw [Finset.sum_eq_single (π b)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (π a)]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma fin_sum_shift_two {n : ℕ} {M : Type*} [AddCommMonoid M] (hn : 2 ≤ n)
    (f : Fin n → M) (h0 : f ⟨0, by omega⟩ = 0) (h1 : f ⟨1, by omega⟩ = 0) :
    ∑ k : Fin n, f k = ∑ k : Fin (n - 2), f ⟨k.val + 2, by omega⟩ := by
  have heq : 2 + (n - 2) = n := by omega
  let e : Fin (2 + (n - 2)) ≃ Fin n := finCongr heq
  rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_two]
  have hf0 : f (e (Fin.castAdd (n - 2) 0)) = 0 := h0
  have hf1 : f (e (Fin.castAdd (n - 2) 1)) = 0 := h1
  rw [hf0, hf1, zero_add, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  apply Fin.ext
  simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, add_comm]

private def darbouxReorderTo (n r' : ℕ) (hr : 2 * (r' + 1) ≤ n) (a : Fin n) : Fin n :=
  if h0 : a.val = 0 then ⟨0, by omega⟩
  else if h1 : a.val < r' + 1 then ⟨a.val + 1, by omega⟩
  else if h2 : a.val = r' + 1 then ⟨1, by omega⟩
  else a

private def darbouxReorderInv (n r' : ℕ) (hr : 2 * (r' + 1) ≤ n) (b : Fin n) : Fin n :=
  if h0 : b.val = 0 then ⟨0, by omega⟩
  else if h1 : b.val = 1 then ⟨r' + 1, by omega⟩
  else if h2 : b.val < r' + 2 then ⟨b.val - 1, by omega⟩
  else b

private def darbouxReorderPerm (n r' : ℕ) (hr : 2 * (r' + 1) ≤ n) : Equiv.Perm (Fin n) where
  toFun := darbouxReorderTo n r' hr
  invFun := darbouxReorderInv n r' hr
  left_inv a := by
    apply Fin.ext
    by_cases h0 : a.val = 0
    · simp [darbouxReorderTo, darbouxReorderInv, h0]
    · by_cases h1 : a.val < r' + 1
      · have h12 : a.val + 1 < r' + 2 := by omega
        simp [darbouxReorderTo, darbouxReorderInv, h0, h1, h12]
      · by_cases h2 : a.val = r' + 1
        · simp [darbouxReorderTo, darbouxReorderInv, h2]
        · have h3 : a.val ≠ 1 := by omega
          have h4 : ¬ a.val < r' + 2 := by omega
          simp [darbouxReorderTo, darbouxReorderInv, h0, h1, h2, h3, h4]
  right_inv b := by
    apply Fin.ext
    by_cases h0 : b.val = 0
    · simp [darbouxReorderTo, darbouxReorderInv, h0]
    · by_cases h1 : b.val = 1
      · simp [darbouxReorderTo, darbouxReorderInv, h1]
      · by_cases h2 : b.val < r' + 2
        · have h20 : b.val - 1 ≠ 0 := by omega
          have h21 : b.val - 1 < r' + 1 := by omega
          simp only [darbouxReorderInv, h0, h1, h2, ↓reduceDIte, darbouxReorderTo, h20, h21]
          omega
        · have h3 : ¬ b.val < r' + 1 := by omega
          have h4 : b.val ≠ r' + 1 := by omega
          simp [darbouxReorderTo, darbouxReorderInv, h0, h1, h2, h3, h4]

private lemma darbouxReorderPerm_eq_zero_iff (n r' : ℕ) (hr : 2 * (r' + 1) ≤ n) (a : Fin n) :
    darbouxReorderPerm n r' hr a = ⟨0, by omega⟩ ↔ a.val = 0 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    dsimp only [darbouxReorderPerm, Equiv.coe_fn_mk, darbouxReorderTo] at hv
    split_ifs at hv <;> (try dsimp only at hv) <;> omega
  · intro h
    apply Fin.ext
    simp [darbouxReorderPerm, darbouxReorderTo, h]

private lemma darbouxReorderPerm_eq_one_iff (n r' : ℕ) (hr : 2 * (r' + 1) ≤ n) (a : Fin n) :
    darbouxReorderPerm n r' hr a = ⟨1, by omega⟩ ↔ a.val = r' + 1 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    dsimp only [darbouxReorderPerm, Equiv.coe_fn_mk, darbouxReorderTo] at hv
    split_ifs at hv <;> (try dsimp only at hv) <;> omega
  · intro h
    apply Fin.ext
    dsimp only [darbouxReorderPerm, Equiv.coe_fn_mk, darbouxReorderTo]
    split_ifs <;> (try dsimp only) <;> omega

private lemma darbouxReorderPerm_val_of_ne (n r' : ℕ) (hr : 2 * (r' + 1) ≤ n) {a : Fin n}
    (ha0 : a.val ≠ 0) (har : a.val ≠ r' + 1) :
    2 ≤ (darbouxReorderPerm n r' hr a).val ∧
      (darbouxReorderPerm n r' hr a).val - 2 =
        if a.val < r' + 1 then a.val - 1 else a.val - 2 := by
  dsimp only [darbouxReorderPerm, Equiv.coe_fn_mk, darbouxReorderTo]
  split_ifs <;> (try dsimp only) <;> exact ⟨by omega, by omega⟩

end ReorderAndElimination

section FieldNormalForm

variable {K : Type u} [Field K]

/-- Lift an `(n - 2) × (n - 2)` matrix to the trailing block of an `n × n` matrix, acting as the
identity on coordinates `{0, 1}`. -/
private def liftTrailingBlock {n : ℕ} (M : Matrix (Fin (n - 2)) (Fin (n - 2)) K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b =>
    if ha : 2 ≤ a.val then
      if hb : 2 ≤ b.val then M ⟨a.val - 2, by omega⟩ ⟨b.val - 2, by omega⟩ else 0
    else if a = b then 1 else 0

private lemma liftTrailingBlock_apply_add_two {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin (n - 2)) (Fin (n - 2)) K) (l : Fin (n - 2)) {a : Fin n} (ha : 2 ≤ a.val) :
    liftTrailingBlock (n := n) M ⟨l.val + 2, by omega⟩ a = M l ⟨a.val - 2, by omega⟩ := by
  have hl2 : 2 ≤ l.val + 2 := by omega
  simp only [liftTrailingBlock, Matrix.of_apply, hl2, ha, ↓reduceDIte, Nat.add_sub_cancel]

private lemma liftTrailingBlock_apply_low_col {n : ℕ}
    (M : Matrix (Fin (n - 2)) (Fin (n - 2)) K) {x : Fin n} (k : Fin n) (hx : ¬ 2 ≤ x.val) :
    liftTrailingBlock (n := n) M k x = if k = x then 1 else 0 := by
  simp only [liftTrailingBlock, Matrix.of_apply]
  by_cases hk : 2 ≤ k.val
  · have hne : k ≠ x := fun h => hx (h ▸ hk)
    simp [hk, hx, hne]
  · simp [hk]

private lemma liftTrailingBlock_apply_hi_col_low_row {n : ℕ}
    (M : Matrix (Fin (n - 2)) (Fin (n - 2)) K) {x k : Fin n}
    (hx : 2 ≤ x.val) (hk : ¬ 2 ≤ k.val) :
    liftTrailingBlock (n := n) M k x = 0 := by
  have hne : k ≠ x := fun h => hk (h ▸ hx)
  simp [liftTrailingBlock, hk, hne]

private lemma liftTrailingBlock_mul {n : ℕ} (hn : 2 ≤ n)
    (A B : Matrix (Fin (n - 2)) (Fin (n - 2)) K) :
    liftTrailingBlock (n := n) A * liftTrailingBlock (n := n) B =
      liftTrailingBlock (n := n) (A * B) := by
  ext a b
  simp only [liftTrailingBlock, Matrix.mul_apply, Matrix.of_apply]
  by_cases ha : 2 ≤ a.val
  · by_cases hb : 2 ≤ b.val
    · simp only [ha, hb, ↓reduceDIte]
      rw [fin_sum_shift_two hn]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hk : 2 ≤ k.val + 2 := by omega
        simp only [hk, ↓reduceDIte]
        have hksub : (⟨k.val + 2 - 2, by omega⟩ : Fin (n - 2)) = k :=
          Fin.ext (Nat.add_sub_cancel k.val 2)
        rw [hksub]
      · simp
      · simp
    · simp only [ha, hb, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs <;> simp
  · by_cases hb : 2 ≤ b.val
    · simp only [ha, hb, ↓reduceDIte]
      have hab : a ≠ b := fun h => ha (h ▸ hb)
      simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hak : a = k
      · subst hak
        simp [ha, hab]
      · simp [hak]
    · simp only [ha, hb, ↓reduceDIte]
      rw [Finset.sum_eq_single a]
      · simp [ha]
      · intro k _ hka
        simp [hka.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h

private lemma liftTrailingBlock_one {n : ℕ} :
    liftTrailingBlock (n := n) (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) K) = 1 := by
  ext a b
  simp only [liftTrailingBlock, Matrix.of_apply, Matrix.one_apply]
  by_cases ha : 2 ≤ a.val
  · by_cases hb : 2 ≤ b.val
    · simp only [ha, hb, ↓reduceDIte]
      have hiff : (⟨a.val - 2, by omega⟩ : Fin (n - 2)) = ⟨b.val - 2, by omega⟩ ↔ a = b := by
        constructor
        · intro h
          have hv : a.val - 2 = b.val - 2 := congrArg Fin.val h
          exact Fin.ext (by omega)
        · rintro rfl
          rfl
      simp [hiff]
    · have hab : a ≠ b := fun h => hb (h ▸ ha)
      simp [ha, hb, hab]
  · simp [ha]

/-- Given a nonzero alternating matrix, conjugate by a permutation and diagonal scaling so that
entry `(0, 1)` equals `1`. -/
private lemma exists_pivot_one {n : ℕ} {Ω : Matrix (Fin n) (Fin n) K} (hΩ : IsAlternatingMat Ω)
    {i₀ j₀ : Fin n} (hij₀ : Ω i₀ j₀ ≠ 0) :
    ∃ (hn2 : 2 ≤ n) (P₁ : Matrix.GeneralLinearGroup (Fin n) K),
      (P₁.val.transpose * Ω * P₁.val) ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
  have hne₀ : i₀ ≠ j₀ := fun h => hij₀ (h ▸ hΩ.diag_zero i₀)
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have : Subsingleton (Fin n) := ⟨fun a b => Fin.ext (by omega)⟩
    exact hne₀ (Subsingleton.elim i₀ j₀)
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := Fin.ne_of_val_ne Nat.zero_ne_one
  -- Move `(i₀, j₀)` to `(0, 1)` via two swaps.
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap idx0 i₀
  let j₁ : Fin n := σ₁ j₀
  have hj₁0 : j₁ ≠ idx0 := by
    intro h
    apply hne₀
    have : j₁ = σ₁ i₀ := by rw [h, Equiv.swap_apply_right]
    exact (σ₁.injective this).symm
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap idx1 j₁
  let π : Equiv.Perm (Fin n) := σ₁ * σ₂
  have hπ0 : π idx0 = i₀ := by
    change σ₁ (σ₂ idx0) = i₀
    rw [Equiv.swap_apply_of_ne_of_ne h01 hj₁0.symm, Equiv.swap_apply_left]
  have hπ1 : π idx1 = j₀ := by
    change σ₁ (σ₂ idx1) = j₀
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_self idx0 i₀ j₀
  -- Scale column `1` by `(Ω i₀ j₀)⁻¹`.
  let dFun : Fin n → K := fun k => if k = idx1 then (Ω i₀ j₀)⁻¹ else 1
  let dInv : Fin n → K := fun k => if k = idx1 then Ω i₀ j₀ else 1
  let D : Matrix.GeneralLinearGroup (Fin n) K :=
    { val := Matrix.diagonal dFun
      inv := Matrix.diagonal dInv
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        ext a b
        simp only [Matrix.diagonal_apply, Matrix.one_apply, dFun, dInv]
        split_ifs
        · exact inv_mul_cancel₀ hij₀
        · exact mul_one 1
        · rfl
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        ext a b
        simp only [Matrix.diagonal_apply, Matrix.one_apply, dFun, dInv]
        split_ifs
        · exact mul_inv_cancel₀ hij₀
        · exact mul_one 1
        · rfl }
  refine ⟨hn2, darbouxPermUnit K π * D, ?_⟩
  change ((darbouxPermUnit K π * D).val.transpose * Ω * (darbouxPermUnit K π * D).val)
    idx0 idx1 = 1
  have hassoc : (darbouxPermUnit K π * D).val.transpose * Ω * (darbouxPermUnit K π * D).val =
      D.val.transpose * ((darbouxPermUnit K π).val.transpose * Ω * (darbouxPermUnit K π).val) *
        D.val := by
    simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hassoc]
  simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    darbouxPermUnit_congr_apply, hπ0, hπ1, dFun]
  simp [h01, mul_inv_cancel₀ hij₀]

private lemma ne_fin_zero_of_two_le {n : ℕ} {hn : 0 < n} {x : Fin n} (hx : 2 ≤ x.val) :
    x ≠ ⟨0, hn⟩ :=
  Fin.ne_of_val_ne (show x.val ≠ 0 by omega)

private lemma ne_fin_one_of_two_le {n : ℕ} {hn : 1 < n} {x : Fin n} (hx : 2 ≤ x.val) :
    x ≠ ⟨1, hn⟩ :=
  Fin.ne_of_val_ne (show x.val ≠ 1 by omega)

/-- Given an alternating matrix `Ω₁` with `Ω₁ 0 1 = 1`, conjugate by a square-zero unipotent matrix
to decouple the leading hyperbolic plane `{0, 1}` from `{2, ..., n - 1}`. -/
private lemma exists_hyperbolic_split {n : ℕ} (hn2 : 2 ≤ n) {Ω₁ : Matrix (Fin n) (Fin n) K}
    (hΩ₁ : IsAlternatingMat Ω₁) (h01_eq : Ω₁ ⟨0, by omega⟩ ⟨1, by omega⟩ = 1) :
    ∃ E : Matrix.GeneralLinearGroup (Fin n) K,
      (∀ b : Fin n, (E.val.transpose * Ω₁ * E.val) ⟨0, by omega⟩ b =
        if b = ⟨1, by omega⟩ then 1 else 0) ∧
      (∀ b : Fin n, (E.val.transpose * Ω₁ * E.val) ⟨1, by omega⟩ b =
        if b = ⟨0, by omega⟩ then -1 else 0) := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := Fin.ne_of_val_ne Nat.zero_ne_one
  have h10_eq : Ω₁ idx1 idx0 = -1 := by
    rw [hΩ₁.skew idx0 idx1, h01_eq]
  -- Construct square-zero elimination matrix `Nmat` and unit `E = 1 + Nmat`.
  let Nmat : Matrix (Fin n) (Fin n) K := Matrix.of fun a b =>
    if a = idx0 ∧ 2 ≤ b.val then Ω₁ idx1 b
    else if a = idx1 ∧ 2 ≤ b.val then -Ω₁ idx0 b
    else 0
  have hNN : Nmat * Nmat = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.zero_apply, Nmat, Matrix.of_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : 2 ≤ k.val
    · simp [idx0, idx1, ne_fin_zero_of_two_le hk, ne_fin_one_of_two_le hk]
    · simp [hk]
  let E : Matrix.GeneralLinearGroup (Fin n) K :=
    { val := 1 + Nmat
      inv := 1 - Nmat
      val_inv := by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
          Matrix.mul_one, hNN, sub_zero, sub_add_cancel]
      inv_val := by
        rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
          Matrix.mul_one, hNN, add_zero, add_sub_cancel_right] }
  -- Compute `(Ω₁ * E.val) a b` by splitting off indices `0` and `1`.
  have hΩ₁E_apply : ∀ a b : Fin n, (Ω₁ * E.val) a b =
      if 2 ≤ b.val then Ω₁ a b + Ω₁ a idx0 * Ω₁ idx1 b - Ω₁ a idx1 * Ω₁ idx0 b
      else Ω₁ a b := by
    intro a b
    have hmulE : Ω₁ * E.val = Ω₁ + Ω₁ * Nmat := by
      change Ω₁ * (1 + Nmat) = Ω₁ + Ω₁ * Nmat
      rw [Matrix.mul_add, Matrix.mul_one]
    rw [hmulE]
    simp only [Matrix.add_apply, Matrix.mul_apply, Nmat, Matrix.of_apply]
    by_cases hb : 2 ≤ b.val
    · simp only [hb, and_true, ↓reduceIte]
      have hsum : ∑ k : Fin n, Ω₁ a k *
          (if k = idx0 then Ω₁ idx1 b else if k = idx1 then -Ω₁ idx0 b else 0) =
          Ω₁ a idx0 * Ω₁ idx1 b - Ω₁ a idx1 * Ω₁ idx0 b := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ idx1⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase idx0).erase idx1, Ω₁ a k *
            (if k = idx0 then Ω₁ idx1 b else if k = idx1 then -Ω₁ idx0 b else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk1 : k ≠ idx1 := (Finset.mem_erase.mp hk).left
          have hk0 : k ≠ idx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
          simp [hk0, hk1]
        rw [hrest, add_zero]
        simp [h01.symm, sub_eq_add_neg]
      rw [hsum]
      ring
    · simp [hb]
  -- Columns `0` and `1` of `E` are standard basis vectors, so rows `0` and `1` of `Eᵀ * Ω₁ * E`
  -- agree with those of `Ω₁ * E`.
  have hcol_std : ∀ x : Fin n, ¬ 2 ≤ x.val → ∀ k : Fin n,
      E.val k x = if k = x then 1 else 0 := by
    intro x hx k
    simp [E, Nmat, Matrix.one_apply, hx]
  have hrow_step : ∀ x : Fin n, ¬ 2 ≤ x.val → ∀ b : Fin n,
      (E.val.transpose * Ω₁ * E.val) x b = (Ω₁ * E.val) x b := by
    intro x hx b
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [hcol_std x hx]
    rw [Finset.sum_eq_single x]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨E, fun b => ?_, fun b => ?_⟩
  · change (E.val.transpose * Ω₁ * E.val) idx0 b = if b = idx1 then 1 else 0
    rw [hrow_step idx0 (Nat.not_le.mpr Nat.zero_lt_two), hΩ₁E_apply]
    by_cases hb : 2 ≤ b.val
    · simp [hb, ne_fin_one_of_two_le hb, hΩ₁.diag_zero idx0, h01_eq, idx0, idx1]
    · by_cases hb0 : b = idx0
      · subst hb0
        simp [hb, h01, hΩ₁.diag_zero idx0]
      · have hb1 : b = idx1 := Fin.ext (by
          have : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
          dsimp only [idx1]
          omega)
        subst hb1
        simp [hb, h01_eq, idx0, idx1]
  · change (E.val.transpose * Ω₁ * E.val) idx1 b = if b = idx0 then -1 else 0
    rw [hrow_step idx1 (Nat.not_le.mpr Nat.one_lt_two), hΩ₁E_apply]
    by_cases hb : 2 ≤ b.val
    · simp [hb, idx0, ne_fin_zero_of_two_le hb, hΩ₁.diag_zero idx1, h10_eq]
    · by_cases hb0 : b = idx0
      · subst hb0
        simp [hb, h10_eq]
      · have hb1 : b = idx1 := Fin.ext (by
          have : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
          dsimp only [idx1]
          omega)
        subst hb1
        simp [hb, hb0, hΩ₁.diag_zero idx1]

/-- Lifted congruence by `liftTrailingBlock Q'` preserves a decoupled leading hyperbolic plane
`{0, 1}` while transforming the trailing `(n - 2) × (n - 2)` block by `Q'`. -/
private lemma liftTrailingBlock_congr_hyperbolic_split {n : ℕ} (hn2 : 2 ≤ n)
    {Ω₂ : Matrix (Fin n) (Fin n) K} (hΩ₂_alt : IsAlternatingMat Ω₂)
    (hΩ₂_0_right : ∀ b : Fin n, Ω₂ ⟨0, by omega⟩ b = if b = ⟨1, by omega⟩ then 1 else 0)
    (hΩ₂_1_right : ∀ b : Fin n, Ω₂ ⟨1, by omega⟩ b = if b = ⟨0, by omega⟩ then -1 else 0)
    (Q' M : Matrix (Fin (n - 2)) (Fin (n - 2)) K)
    (hQ' : Q'.transpose *
      (Matrix.of fun a b : Fin (n - 2) => Ω₂ ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩) * Q' = M)
    (a b : Fin n) :
    ((liftTrailingBlock (n := n) Q').transpose * Ω₂ * liftTrailingBlock (n := n) Q') a b =
      if ha : 2 ≤ a.val then
        if hb : 2 ≤ b.val then M ⟨a.val - 2, by omega⟩ ⟨b.val - 2, by omega⟩ else 0
      else if a = ⟨0, by omega⟩ ∧ b = ⟨1, by omega⟩ then 1
      else if a = ⟨1, by omega⟩ ∧ b = ⟨0, by omega⟩ then -1
      else 0 := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := Fin.ne_of_val_ne Nat.zero_ne_one
  have h0_right : ∀ b : Fin n, Ω₂ idx0 b = if b = idx1 then 1 else 0 := hΩ₂_0_right
  have h1_right : ∀ b : Fin n, Ω₂ idx1 b = if b = idx0 then -1 else 0 := hΩ₂_1_right
  have hlow : ∀ x y : Fin n, ¬ 2 ≤ x.val →
      ((liftTrailingBlock (n := n) Q').transpose * Ω₂ * liftTrailingBlock (n := n) Q') x y =
        if x = idx0 ∧ y = idx1 then 1 else if x = idx1 ∧ y = idx0 then -1 else 0 := by
    intro x y hx
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hrow : ∀ k : Fin n,
        (∑ l : Fin n, liftTrailingBlock (n := n) Q' l x * Ω₂ l k) = Ω₂ x k := by
      intro k
      simp_rw [liftTrailingBlock_apply_low_col Q' _ hx]
      rw [Finset.sum_eq_single x]
      · simp
      · intro l _ hl
        simp [hl]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp_rw [hrow]
    by_cases hx0 : x = idx0
    · subst hx0
      simp only [h01, false_and, true_and, ↓reduceIte]
      simp_rw [h0_right]
      rw [Finset.sum_eq_single idx1]
      · simp only [↓reduceIte, one_mul]
        by_cases hy : 2 ≤ y.val
        · simp only [idx1, ne_fin_one_of_two_le hy, ↓reduceIte]
          exact liftTrailingBlock_apply_hi_col_low_row Q' hy (Nat.not_le.mpr Nat.one_lt_two)
        · rw [liftTrailingBlock_apply_low_col Q' idx1 hy]
          simp [eq_comm]
      · intro k _ hk
        simp [hk]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hx1 : x = idx1 := Fin.ext (by
        have : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
        dsimp only [idx1]
        omega)
      subst hx1
      simp only [h01.symm, false_and, true_and, ↓reduceIte]
      simp_rw [h1_right]
      rw [Finset.sum_eq_single idx0]
      · simp only [↓reduceIte, neg_one_mul]
        by_cases hy : 2 ≤ y.val
        · simp only [idx0, ne_fin_zero_of_two_le hy, ↓reduceIte]
          rw [liftTrailingBlock_apply_hi_col_low_row Q' hy (Nat.not_le.mpr Nat.zero_lt_two),
            neg_zero]
        · rw [liftTrailingBlock_apply_low_col Q' idx0 hy]
          by_cases h : y = idx0
          · simp [h]
          · simp [h, Ne.symm h]
      · intro k _ hk
        simp [hk]
      · intro h
        exact absurd (Finset.mem_univ _) h
  by_cases ha : 2 ≤ a.val
  · by_cases hb : 2 ≤ b.val
    · simp only [ha, hb, ↓reduceDIte]
      rw [← hQ']
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [fin_sum_shift_two hn2]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hmid : (∑ l : Fin n,
              liftTrailingBlock (n := n) Q' l a * Ω₂ l ⟨k.val + 2, by omega⟩) =
            ∑ l : Fin (n - 2), Q' l ⟨a.val - 2, by omega⟩ *
              Ω₂ ⟨l.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩ := by
          rw [fin_sum_shift_two hn2]
          · refine Finset.sum_congr rfl fun l _ => ?_
            rw [liftTrailingBlock_apply_add_two hn2 Q' l ha]
          · rw [liftTrailingBlock_apply_hi_col_low_row Q' ha (Nat.not_le.mpr Nat.zero_lt_two),
              zero_mul]
          · rw [liftTrailingBlock_apply_hi_col_low_row Q' ha (Nat.not_le.mpr Nat.one_lt_two),
              zero_mul]
        rw [hmid, liftTrailingBlock_apply_add_two hn2 Q' k hb]
        rfl
      · rw [liftTrailingBlock_apply_hi_col_low_row Q' hb (Nat.not_le.mpr Nat.zero_lt_two), mul_zero]
      · rw [liftTrailingBlock_apply_hi_col_low_row Q' hb (Nat.not_le.mpr Nat.one_lt_two), mul_zero]
    · simp only [ha, hb, ↓reduceDIte]
      rw [(hΩ₂_alt.congr (liftTrailingBlock (n := n) Q')).skew b a, hlow b a hb]
      simp [idx0, idx1, ne_fin_zero_of_two_le ha, ne_fin_one_of_two_le ha]
  · simp only [ha, ↓reduceDIte]
    exact hlow a b ha

/-- Reordering a hyperbolic-plane direct sum `J₂ ⊕ darbouxNormalMat (n - 2) r' K` via
`darbouxReorderPerm` produces `darbouxNormalMat n (r' + 1) K`. -/
private lemma darbouxReorderPerm_congr_block_sum {n r' : ℕ} (hr : 2 * (r' + 1) ≤ n)
    {Ω₃ : Matrix (Fin n) (Fin n) K}
    (hΩ₃ : ∀ a b : Fin n, Ω₃ a b =
      if ha : 2 ≤ a.val then
        if hb : 2 ≤ b.val then
          darbouxNormalMat (n - 2) r' K ⟨a.val - 2, by omega⟩ ⟨b.val - 2, by omega⟩
        else 0
      else if a = ⟨0, by omega⟩ ∧ b = ⟨1, by omega⟩ then 1
      else if a = ⟨1, by omega⟩ ∧ b = ⟨0, by omega⟩ then -1
      else 0) :
    (darbouxPermUnit K (darbouxReorderPerm n r' hr)).val.transpose * Ω₃ *
        (darbouxPermUnit K (darbouxReorderPerm n r' hr)).val =
      darbouxNormalMat n (r' + 1) K := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := Fin.ne_of_val_ne Nat.zero_ne_one
  have hΩ₃' : ∀ a b : Fin n, Ω₃ a b =
      if ha : 2 ≤ a.val then
        if hb : 2 ≤ b.val then
          darbouxNormalMat (n - 2) r' K ⟨a.val - 2, by omega⟩ ⟨b.val - 2, by omega⟩
        else 0
      else if a = idx0 ∧ b = idx1 then 1
      else if a = idx1 ∧ b = idx0 then -1
      else 0 := hΩ₃
  set ρ := darbouxReorderPerm n r' hr
  have hρ0 : ∀ x : Fin n, ρ x = idx0 ↔ x.val = 0 := darbouxReorderPerm_eq_zero_iff n r' hr
  have hρ1 : ∀ x : Fin n, ρ x = idx1 ↔ x.val = r' + 1 := darbouxReorderPerm_eq_one_iff n r' hr
  have hρ_not2 : ∀ x : Fin n, x.val = 0 ∨ x.val = r' + 1 → ¬ 2 ≤ (ρ x).val := by
    rintro x (hx | hx)
    · rw [(hρ0 x).mpr hx]
      exact Nat.not_le.mpr Nat.zero_lt_two
    · rw [(hρ1 x).mpr hx]
      exact Nat.not_le.mpr Nat.one_lt_two
  ext a b
  rw [darbouxPermUnit_congr_apply, hΩ₃']
  by_cases ha0 : a.val = 0
  · have hpa : ρ a = idx0 := (hρ0 a).mpr ha0
    rw [dite_eq_right_of_eq_false (eq_false (hρ_not2 a (Or.inl ha0)))]
    simp only [hpa, h01, true_and, false_and, ↓reduceIte, hρ1,
      darbouxNormalMat, darbouxSympForm, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  · by_cases har : a.val = r' + 1
    · have hpa : ρ a = idx1 := (hρ1 a).mpr har
      rw [dite_eq_right_of_eq_false (eq_false (hρ_not2 a (Or.inr har)))]
      simp only [hpa, h01.symm, true_and, false_and, ↓reduceIte, hρ0,
        darbouxNormalMat, darbouxSympForm, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
    · have ha2 : 2 ≤ (ρ a).val ∧
          (ρ a).val - 2 = if a.val < r' + 1 then a.val - 1 else a.val - 2 :=
        darbouxReorderPerm_val_of_ne n r' hr ha0 har
      rw [dite_eq_left_of_eq_true (eq_true ha2.left)]
      by_cases hb_low : b.val = 0 ∨ b.val = r' + 1
      · rw [dite_eq_right_of_eq_false (eq_false (hρ_not2 b hb_low))]
        simp only [darbouxNormalMat, darbouxSympForm, Matrix.of_apply]
        split_ifs <;> first | rfl | omega
      · push Not at hb_low
        have hb2 : 2 ≤ (ρ b).val ∧
            (ρ b).val - 2 = if b.val < r' + 1 then b.val - 1 else b.val - 2 :=
          darbouxReorderPerm_val_of_ne n r' hr hb_low.left hb_low.right
        rw [dite_eq_left_of_eq_true (eq_true hb2.left)]
        simp only [darbouxNormalMat, darbouxSympForm, Matrix.of_apply]
        have ha_eq := ha2.right
        have hb_eq := hb2.right
        by_cases hlt_in : (ρ a).val - 2 < 2 * r' ∧ (ρ b).val - 2 < 2 * r'
        · have hlt_out : a.val < 2 * (r' + 1) ∧ b.val < 2 * (r' + 1) := by
            split_ifs at ha_eq hb_eq <;> omega
          rw [dite_eq_left_of_eq_true (eq_true hlt_in), dite_eq_left_of_eq_true (eq_true hlt_out)]
          have hiff1 : (ρ a).val - 2 + r' = (ρ b).val - 2 ↔ a.val + (r' + 1) = b.val := by
            split_ifs at ha_eq hb_eq <;> omega
          have hiff2 : (ρ b).val - 2 + r' = (ρ a).val - 2 ↔ b.val + (r' + 1) = a.val := by
            split_ifs at ha_eq hb_eq <;> omega
          simp [hiff1, hiff2]
        · have hlt_out : ¬ (a.val < 2 * (r' + 1) ∧ b.val < 2 * (r' + 1)) := by
            split_ifs at ha_eq hb_eq <;> omega
          rw [dite_eq_right_of_eq_false (eq_false hlt_in),
            dite_eq_right_of_eq_false (eq_false hlt_out)]

/-- G. Darboux's alternating-matrix normal form (1882) over every field `K` (including `ZMod 2`):
every alternating matrix is congruent to `darbouxNormalMat n r K` for some `2 * r ≤ n`. -/
theorem darboux_alternating_normal_form {n : ℕ} {Ω : Matrix (Fin n) (Fin n) K}
    (hΩ : IsAlternatingMat Ω) :
    ∃ (r : ℕ) (P : Matrix.GeneralLinearGroup (Fin n) K),
      2 * r ≤ n ∧ P.val.transpose * Ω * P.val = darbouxNormalMat n r K := by
  revert Ω hΩ
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Ω hΩ
    -- Base case: zero matrix already equals `darbouxNormalMat n 0 K`.
    by_cases hzero : ∀ i j : Fin n, Ω i j = 0
    · refine ⟨0, 1, Nat.zero_le n, ?_⟩
      ext i j
      simp [hzero i j, darbouxNormalMat]
    · push Not at hzero
      obtain ⟨i₀, j₀, hij₀⟩ := hzero
      -- Phase 1: move a nonzero entry to `(0, 1)` and scale it to `1`.
      obtain ⟨hn2, P₁, hΩ₁_01⟩ := exists_pivot_one hΩ hij₀
      set Ω₁ : Matrix (Fin n) (Fin n) K := P₁.val.transpose * Ω * P₁.val
      have hΩ₁_alt : IsAlternatingMat Ω₁ := hΩ.congr P₁.val
      -- Phase 2: decouple `{0, 1}` from `{2, ..., n - 1}` via a unipotent congruence.
      obtain ⟨E, hΩ₂_0_right, hΩ₂_1_right⟩ := exists_hyperbolic_split hn2 hΩ₁_alt hΩ₁_01
      set Ω₂ : Matrix (Fin n) (Fin n) K := E.val.transpose * Ω₁ * E.val
      have hΩ₂_alt : IsAlternatingMat Ω₂ := hΩ₁_alt.congr E.val
      -- Phase 3: apply the induction hypothesis to the trailing `(n - 2) × (n - 2)` block.
      let Ω' : Matrix (Fin (n - 2)) (Fin (n - 2)) K :=
        Matrix.of fun a b => Ω₂ ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩
      have hΩ'_alt : IsAlternatingMat Ω' :=
        ⟨fun a => hΩ₂_alt.diag_zero ⟨a.val + 2, by omega⟩,
         fun a b => hΩ₂_alt.skew ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩⟩
      obtain ⟨r', Q', hr', hQ'⟩ := ih (n - 2) (by omega) hΩ'_alt
      let Q : Matrix.GeneralLinearGroup (Fin n) K :=
        { val := liftTrailingBlock (n := n) Q'.val
          inv := liftTrailingBlock (n := n) Q'.inv
          val_inv := by rw [liftTrailingBlock_mul hn2, Q'.val_inv, liftTrailingBlock_one]
          inv_val := by rw [liftTrailingBlock_mul hn2, Q'.inv_val, liftTrailingBlock_one] }
      let Ω₃ : Matrix (Fin n) (Fin n) K := Q.val.transpose * Ω₂ * Q.val
      have hΩ₃_apply := liftTrailingBlock_congr_hyperbolic_split hn2 hΩ₂_alt hΩ₂_0_right
        hΩ₂_1_right Q'.val (darbouxNormalMat (n - 2) r' K) hQ'
      -- Phase 4: reorder coordinates via `darbouxReorderPerm` into contiguous Darboux blocks.
      have hr : 2 * (r' + 1) ≤ n := by omega
      let Ptot : Matrix.GeneralLinearGroup (Fin n) K :=
        P₁ * E * Q * darbouxPermUnit K (darbouxReorderPerm n r' hr)
      refine ⟨r' + 1, Ptot, hr, ?_⟩
      have htot : Ptot.val.transpose * Ω * Ptot.val =
          (darbouxPermUnit K (darbouxReorderPerm n r' hr)).val.transpose * Ω₃ *
            (darbouxPermUnit K (darbouxReorderPerm n r' hr)).val := by
        simp only [Ptot, Ω₃, Ω₂, Ω₁, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [htot]
      exact darbouxReorderPerm_congr_block_sum hr hΩ₃_apply

/-- An alternating matrix over a field is invertible if and only if its dimension is even (`n = 2m`)
and it is congruent to the standard Darboux symplectic form `darbouxSympForm m K`. -/
theorem isUnit_iff_congr_darbouxSympForm {n : ℕ} {Ω : Matrix (Fin n) (Fin n) K}
    (hΩ : IsAlternatingMat Ω) :
    IsUnit Ω ↔
      ∃ (m : ℕ) (hm : n = 2 * m) (P : Matrix.GeneralLinearGroup (Fin n) K),
        P.val.transpose * Ω * P.val =
          (darbouxSympForm m K).submatrix (Fin.cast hm) (Fin.cast hm) := by
  obtain ⟨r, P, hr, hP⟩ := darboux_alternating_normal_form hΩ
  constructor
  · intro hu
    have hdet_ne : (darbouxNormalMat n r K).det ≠ 0 := by
      rw [← hP, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have hPdet : P.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit |>.ne_zero
      have hΩdet : Ω.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det Ω).mp hu |>.ne_zero
      exact mul_ne_zero (mul_ne_zero hPdet hΩdet) hPdet
    have hnr : n = 2 * r := by
      by_contra hne
      have hlt : 2 * r < n := lt_of_le_of_ne hr (Ne.symm hne)
      apply hdet_ne
      refine Matrix.det_eq_zero_of_row_eq_zero ⟨2 * r, hlt⟩ fun j => ?_
      simp [darbouxNormalMat]
    refine ⟨r, hnr, P, ?_⟩
    rw [hP]
    ext i j
    have hi : i.val < 2 * r := by omega
    have hj : j.val < 2 * r := by omega
    simp [darbouxNormalMat, darbouxSympForm, hi, hj]
  · rintro ⟨m, hm, Q, hQ⟩
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hΩ0
    have hdet0 : ((darbouxSympForm m K).submatrix (Fin.cast hm) (Fin.cast hm)).det = 0 := by
      rw [← hQ, Matrix.det_mul, Matrix.det_mul, hΩ0, mul_zero, zero_mul]
    have hdet1 : ((darbouxSympForm m K).submatrix (Fin.cast hm) (Fin.cast hm)).det = 1 := by
      change ((darbouxSympForm m K).submatrix (finCongr hm) (finCongr hm)).det = 1
      rw [Matrix.det_submatrix_equiv_self (finCongr hm), darbouxSympForm_det]
    exact zero_ne_one (hdet0.symm.trans hdet1)

/-- Every invertible alternating matrix over a field has even dimension. -/
theorem even_of_isUnit_isAlternatingMat {n : ℕ} {Ω : Matrix (Fin n) (Fin n) K}
    (hΩ : IsAlternatingMat Ω) (hu : IsUnit Ω) : Even n := by
  obtain ⟨m, hm, _, _⟩ := (isUnit_iff_congr_darbouxSympForm hΩ).mp hu
  exact ⟨m, by omega⟩

end FieldNormalForm

end Cslib.GroupTheory.SymplecticPSLAndBruhat
