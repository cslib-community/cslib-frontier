/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Pfaffian of alternating matrices and Cayley's identity)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Pfaffian.Wick
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Pfaffian of an alternating matrix and Cayley's identity

Defines the Pfaffian `Matrix.pfaffian` of a `(2 * m) × (2 * m)` matrix over any commutative ring
`R` via the Wick expansion `Cslib.Pfaffian.wick` along `List.finRange (2 * m)`, and proves:

1. **Cayley's identity (`Matrix.pfaffian_sq`)**: for every alternating matrix `A` (`Aᵀ = -A` and
   `∀ i, A i i = 0`) over every commutative ring `R` (including characteristic `2`),
   `A.pfaffian ^ 2 = A.det` [Cayley1849].
2. **Standard symplectic block matrix (`Matrix.stdSkew`)**: `Matrix.pfaffian_stdSkew` proves
   `(Matrix.stdSkew m).pfaffian = 1`.
3. **Congruence and functoriality**: `Matrix.pfaffian_map` and `Matrix.pfaffian_submatrix_perm`
   lift `Cslib.Pfaffian.map_wick` and `Cslib.Pfaffian.wick_ofFn_comp_perm` to matrices.

## Main definitions

* `Matrix.pfaffian`: the Pfaffian of a `(2 * m) × (2 * m)` matrix over any `[CommRing R]`,
  defined via `Cslib.Pfaffian.wick`.
* `Matrix.stdSkew`: block-diagonal `[[0, 1], [-1, 0]]` alternating matrix of order `2 * m`.

## Main results

* `Matrix.pfaffian_zero`: the Pfaffian of a `0 × 0` matrix is `1`.
* `Matrix.pfaffian_map`: `pfaffian` commutes with ring homomorphisms.
* `Matrix.pfaffian_submatrix_perm`: congruent permutation scales `pfaffian` by the permutation sign.
* `Matrix.pfaffian_stdSkew`: `(Matrix.stdSkew m).pfaffian = 1`.
* `Matrix.pfaffian_sq`: `A.pfaffian ^ 2 = A.det` for alternating matrices over every `CommRing`.

## References

* [A. Cayley, *Sur les déterminants gauches*][Cayley1849]
-/

public section

namespace Matrix

open Equiv Equiv.Perm Finset

/-! ### Definition and basic properties via `Cslib.Pfaffian.wick` -/

/-- The Pfaffian of a `(2 * m) × (2 * m)` matrix over any commutative ring `R`, defined as the
Wick expansion (`Cslib.Pfaffian.wick`) along `List.finRange (2 * m)`. -/
@[expose] def pfaffian {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) : R :=
  Cslib.Pfaffian.wick (fun i j => A i j) (List.finRange (2 * m))

/-- `Matrix.pfaffian` of the empty `0 × 0` matrix is `1`. -/
@[simp] theorem pfaffian_zero {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) R) : A.pfaffian = 1 :=
  Cslib.Pfaffian.wick_nil _

/-- `Matrix.pfaffian` commutes with every ring homomorphism. -/
theorem pfaffian_map {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (A.map f).pfaffian = f A.pfaffian :=
  (Cslib.Pfaffian.map_wick f (fun i j => A i j) (List.finRange (2 * m))).symm

/-- Congruent permutation of rows and columns scales the Pfaffian of a skew-symmetric matrix by
the sign of the permutation. -/
theorem pfaffian_submatrix_perm {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : Aᵀ = -A)
    (σ : Perm (Fin (2 * m))) :
    (A.submatrix σ σ).pfaffian = (Perm.sign σ : ℤ) * A.pfaffian := by
  have hskew : ∀ x y, A y x = -A x y := fun x y => by
    simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA x) y
  unfold pfaffian
  rw [show (fun x y => A.submatrix σ σ x y) = fun x y => A (σ x) (σ y) from rfl,
    ← Cslib.Pfaffian.wick_map (fun x y => A x y) σ, ← List.ofFn_id (n := 2 * m), List.map_ofFn]
  exact Cslib.Pfaffian.wick_ofFn_comp_perm hskew id σ

/-! ### Transvection invariance and block-diagonal expansion -/

private theorem transvection_transpose {R : Type*} [CommRing R] {n : Type*} [DecidableEq n]
    (i j : n) (c : R) : (transvection i j c)ᵀ = transvection j i c := by
  ext r s
  simp only [transvection, Matrix.add_apply, transpose_apply, single, Matrix.one_apply, of_apply]
  split_ifs <;> simp_all [eq_comm]

private theorem transvection_conj_apply {R : Type*} [CommRing R] {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n R) (i j : n) (c : R) (r s : n) :
    (transvection i j c * A * (transvection i j c)ᵀ) r s =
      A r s + (if r = i then c * A j s else 0) + (if s = i then c * A r j else 0) +
        (if r = i ∧ s = i then c * (c * A j j) else 0) := by
  rw [transvection_transpose]
  by_cases hr : r = i <;> by_cases hs : s = i
  · rw [hr, hs, mul_transvection_apply_same j i, transvection_mul_apply_same i j,
      transvection_mul_apply_same i j]
    simp only [↓reduceIte, and_self]
    ring
  · rw [hr, mul_transvection_apply_of_ne j i i s hs, transvection_mul_apply_same i j]
    simp [hs]
  · rw [hs, mul_transvection_apply_same j i, transvection_mul_apply_of_ne i j r i hr,
      transvection_mul_apply_of_ne i j r j hr]
    simp [hr]
  · rw [mul_transvection_apply_of_ne j i r s hs, transvection_mul_apply_of_ne i j r s hr]
    simp [hr, hs]

private theorem not_nodup_map_some_replace {α : Type*} {i j : α} {p q : List α}
    (hij : i ≠ j) (hj : j ∈ p ++ i :: q) :
    ¬ (p.map some ++ some j :: q.map some).Nodup := by
  intro hnd
  have ⟨_, hnd_jq, hdisj⟩ := List.nodup_append.1 hnd
  rcases List.mem_append.1 hj with hjp | hj_iq
  · exact hdisj (some j) (List.mem_map_of_mem hjp) (some j) List.mem_cons_self rfl
  · rcases List.mem_cons.1 hj_iq with hji | hjq
    · exact hij hji.symm
    · exact (List.nodup_cons.1 hnd_jq).1 (List.mem_map_of_mem hjq)

private theorem pfaffian_transvection {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : Aᵀ = -A) (hdiag : ∀ k, A k k = 0)
    {i j : Fin (2 * m)} (hij : i ≠ j) (c : R) :
    (transvection i j c * A * (transvection i j c)ᵀ).pfaffian = A.pfaffian := by
  have hskew : ∀ x y, A y x = -A x y := fun x y => by
    simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA x) y
  let k : Option (Fin (2 * m)) → Option (Fin (2 * m)) → R
    | some r, some s => A r s
    | none, some s => A i s + c * A j s
    | some r, none => A r i + c * A r j
    | none, none => 0
  have hk_skew : ∀ x y, k y x = -k x y := by
    rintro (_ | r) (_ | s)
    · simp [k]
    · simp only [k, hskew i s, hskew j s]
      ring
    · simp only [k, hskew r i, hskew r j]
      ring
    · exact hskew r s
  have hk_diag : ∀ x, k x x = 0 := by
    rintro (_ | r)
    · rfl
    · exact hdiag r
  have hk_lin : ∀ y,
      k none y = ∑ b ∈ (Finset.univ : Finset Bool),
        (if b then c else 1) * k (if b then some j else some i) y := by
    rintro (_ | s)
    · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, k, hdiag, hskew i j]
      ring
    · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, k]
      ring
  let f : Fin (2 * m) → Option (Fin (2 * m)) := fun r => if r = i then none else some r
  have hconj : (fun r s => (transvection i j c * A * (transvection i j c)ᵀ) r s) =
      fun r s => k (f r) (f s) := by
    funext r s
    rw [transvection_conj_apply]
    by_cases hr : r = i <;> by_cases hs : s = i
    · subst hr
      subst hs
      simp only [f, ↓reduceIte, and_self, k, hdiag, hskew s j]
      ring
    · subst hr
      simp [f, k, hs]
    · subst hs
      simp [f, k, hr]
    · simp [f, k, hr, hs]
  obtain ⟨p, q, hpq⟩ := List.append_of_mem (List.mem_finRange i)
  have ⟨_, hnd_iq, hdisj⟩ := List.nodup_append.1 (hpq ▸ List.nodup_finRange (2 * m))
  have hmap_p : p.map f = p.map some := List.map_congr_left fun r hr => by
    simp [f, show r ≠ i from fun h => hdisj i (h ▸ hr) i List.mem_cons_self rfl]
  have hmap_q : q.map f = q.map some := List.map_congr_left fun r hr => by
    simp [f, show r ≠ i from fun h => (List.nodup_cons.1 hnd_iq).1 (h ▸ hr)]
  have hnot_nd := not_nodup_map_some_replace hij (hpq ▸ List.mem_finRange j)
  unfold pfaffian
  rw [hconj, ← Cslib.Pfaffian.wick_map k f, hpq, List.map_append, List.map_cons,
    show f i = none from by simp [f], hmap_p, hmap_q,
    Cslib.Pfaffian.wick_linear hk_skew hk_lin, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul,
    Cslib.Pfaffian.wick_eq_zero_of_not_nodup hk_skew hk_diag hnot_nd, mul_zero, zero_add]
  rw [← List.map_cons, ← List.map_append, ← hpq, Cslib.Pfaffian.wick_map]

private def shiftTwo {m : ℕ} (k : Fin (2 * m)) : Fin (2 * (m + 1)) := ⟨k.val + 2, by omega⟩

private theorem finRange_two_mul_succ (m : ℕ) :
    List.finRange (2 * (m + 1)) =
      ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: (List.finRange (2 * m)).map shiftTwo := by
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 h2
    rcases idx with _ | _ | idx
    · simp
    · simp
    · simp [shiftTwo]

private theorem pfaffian_blockDiag {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R}
    (h0 : ∀ k : Fin (2 * m), A ⟨0, by omega⟩ (shiftTwo k) = 0) :
    A.pfaffian = A ⟨0, by omega⟩ ⟨1, by omega⟩ * (A.submatrix shiftTwo shiftTwo).pfaffian := by
  unfold pfaffian
  rw [finRange_two_mul_succ, Cslib.Pfaffian.wick_cons, Cslib.Pfaffian.contract_cons,
    Cslib.Pfaffian.contract_eq_zero _ _ fun y hy => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
      exact h0 k,
    sub_zero, Cslib.Pfaffian.wick_map]
  rfl

/-! ### Standard symplectic block matrix `stdSkew` -/

/-- The standard block-diagonal alternating matrix `J_{2m}` with `2 × 2` blocks
`[[0, 1], [-1, 0]]`. -/
@[expose] def stdSkew {R : Type*} [CommRing R] (m : ℕ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.of fun i j =>
    if i.val % 2 = 0 ∧ j.val = i.val + 1 then 1
    else if j.val % 2 = 0 ∧ i.val = j.val + 1 then -1
    else 0

theorem stdSkew_transpose {R : Type*} [CommRing R] (m : ℕ) :
    (stdSkew (R := R) m)ᵀ = -stdSkew m := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, stdSkew, of_apply]
  by_cases h1 : i.val % 2 = 0 ∧ j.val = i.val + 1 <;>
    by_cases h2 : j.val % 2 = 0 ∧ i.val = j.val + 1
  · exfalso; omega
  · rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, neg_neg]
  · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, neg_zero]

theorem stdSkew_diag {R : Type*} [CommRing R] (m : ℕ) (i : Fin (2 * m)) :
    stdSkew (R := R) m i i = 0 := by
  simp only [stdSkew, of_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The Pfaffian of the standard symplectic block matrix `stdSkew m` is `1`. -/
@[simp] theorem pfaffian_stdSkew {R : Type*} [CommRing R] (m : ℕ) :
    (stdSkew (R := R) m).pfaffian = 1 := by
  induction m with
  | zero => exact pfaffian_zero _
  | succ m ih =>
    have h0 : ∀ k : Fin (2 * m), stdSkew (R := R) (m + 1) ⟨0, by omega⟩ (shiftTwo k) = 0 := by
      intro k
      simp only [stdSkew, of_apply, shiftTwo]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [pfaffian_blockDiag h0]
    have h01 : stdSkew (R := R) (m + 1) ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
      simp only [stdSkew, of_apply]
      norm_num
    have hsub : (stdSkew (R := R) (m + 1)).submatrix shiftTwo shiftTwo = stdSkew m := by
      ext i j
      simp only [submatrix_apply, stdSkew, of_apply, shiftTwo]
      have hmod1 : (i.val + 2) % 2 = i.val % 2 := by omega
      have hmod2 : (j.val + 2) % 2 = j.val % 2 := by omega
      simp only [hmod1, hmod2]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [h01, one_mul, hsub, ih]

/-! ### Cayley's identity `A.pfaffian ^ 2 = A.det` -/

private theorem det_blockDiag_two {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R}
    (h00 : A ⟨0, by omega⟩ ⟨0, by omega⟩ = 0)
    (h11 : A ⟨1, by omega⟩ ⟨1, by omega⟩ = 0)
    (h10 : A ⟨1, by omega⟩ ⟨0, by omega⟩ = -A ⟨0, by omega⟩ ⟨1, by omega⟩)
    (h0 : ∀ k : Fin (2 * m), A ⟨0, by omega⟩ (shiftTwo k) = 0)
    (h1 : ∀ k : Fin (2 * m), A ⟨1, by omega⟩ (shiftTwo k) = 0) :
    A.det = A ⟨0, by omega⟩ ⟨1, by omega⟩ ^ 2 * (A.submatrix shiftTwo shiftTwo).det := by
  let e : Fin (2 * (m + 1)) ≃ Fin 2 ⊕ Fin (2 * m) :=
    (finCongr (by omega : 2 * (m + 1) = 2 + 2 * m)).trans finSumFinEquiv.symm
  have heL (i : Fin 2) : e.symm (Sum.inl i) = ⟨i.val, by omega⟩ := by
    ext; simp [e, finSumFinEquiv]
  have heR (j : Fin (2 * m)) : e.symm (Sum.inr j) = shiftTwo j := by
    ext; simp [e, finSumFinEquiv, shiftTwo]
  have hre : A.reindex e e =
      Matrix.fromBlocks
        (Matrix.of fun i j : Fin 2 => A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
        0
        (Matrix.of fun i j => A (shiftTwo i) ⟨j.val, by omega⟩)
        (A.submatrix shiftTwo shiftTwo) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₁₁, of_apply, heL]
    · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₁₂, heL, heR]
      fin_cases i
      · exact h0 j
      · exact h1 j
    · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₂₁, of_apply, heL, heR]
    · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₂₂, heR]
  rw [← Matrix.det_reindex_self e A, hre, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two]
  simp only [of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, h00, h11, h10]
  ring

private theorem transvection_conj_alternating {R : Type*} [CommRing R] {m : ℕ}
    {r u : Fin (2 * m)} (hru : r ≠ u) (c : R)
    {N : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hN_skew : Nᵀ = -N) (hN_diag : ∀ i, N i i = 0) :
    let N' := transvection r u c * N * (transvection r u c)ᵀ
    N'ᵀ = -N' ∧ (∀ i, N' i i = 0) ∧ N'.pfaffian = N.pfaffian ∧ N'.det = N.det ∧
    (∀ p q, p ≠ r → q ≠ r → N' p q = N p q) ∧
    (∀ p, p ≠ r → N' p r = N p r + c * N p u) := by
  refine ⟨?_, ?_, pfaffian_transvection hN_skew hN_diag hru c, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hN_skew, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · intro i
    rw [transvection_conj_apply, hN_diag, hN_diag]
    by_cases hi : i = r
    · subst hi
      have hskew_ur : N u i = -N i u := by
        simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hN_skew i) u
      simp only [↓reduceIte, and_self, hskew_ur]
      ring
    · simp [hi]
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_transvection_of_ne r u hru c, one_mul, mul_one]
  · intro p q hp hq; rw [transvection_conj_apply]; simp [hp, hq]
  · intro p hp; rw [transvection_conj_apply]; simp [hp]

private theorem exists_clear_first_two_rows {F : Type*} [Field F] {m : ℕ}
    (A₁ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) F)
    (hA₁_skew : A₁ᵀ = -A₁) (hA₁_diag : ∀ i, A₁ i i = 0)
    (ha : A₁ ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0) :
    ∀ t ≤ 2 * m,
      ∃ M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) F,
        Mᵀ = -M ∧ (∀ i, M i i = 0) ∧
        M ⟨0, by omega⟩ ⟨1, by omega⟩ = A₁ ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
        M.pfaffian = A₁.pfaffian ∧ M.det = A₁.det ∧
        (∀ k : Fin (2 * m), k.val < t →
          M ⟨0, by omega⟩ (shiftTwo k) = 0 ∧ M ⟨1, by omega⟩ (shiftTwo k) = 0) := by
  set a : F := A₁ ⟨0, by omega⟩ ⟨1, by omega⟩
  intro t ht
  induction t with
  | zero => exact ⟨A₁, hA₁_skew, hA₁_diag, rfl, rfl, rfl, fun k hk => by omega⟩
  | succ t ih =>
    obtain ⟨M, hM_skew, hM_diag, hMa, hMpf, hMdet, hMclr⟩ := ih (by omega)
    let r : Fin (2 * (m + 1)) := shiftTwo ⟨t, by omega⟩
    have hr0 : r ≠ ⟨0, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp [r, shiftTwo] at this
    have hr1 : r ≠ ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp [r, shiftTwo] at this
    let M₁ := transvection r ⟨1, by omega⟩ (-(M ⟨0, by omega⟩ r) / a) * M *
      (transvection r ⟨1, by omega⟩ (-(M ⟨0, by omega⟩ r) / a))ᵀ
    obtain ⟨hM₁_skew, hM₁_diag, hM₁_pf, hM₁_det, hM₁_eq, hM₁_col⟩ :
        M₁ᵀ = -M₁ ∧ (∀ i, M₁ i i = 0) ∧ M₁.pfaffian = M.pfaffian ∧ M₁.det = M.det ∧
        (∀ p q, p ≠ r → q ≠ r → M₁ p q = M p q) ∧
        (∀ p, p ≠ r → M₁ p r = M p r + (-(M ⟨0, by omega⟩ r) / a) * M p ⟨1, by omega⟩) :=
      transvection_conj_alternating hr1 (-(M ⟨0, by omega⟩ r) / a) hM_skew hM_diag
    have hM₁_a : M₁ ⟨0, by omega⟩ ⟨1, by omega⟩ = a := by
      rw [hM₁_eq _ _ hr0.symm hr1.symm, hMa]
    have hM₁_0r : M₁ ⟨0, by omega⟩ r = 0 := by
      rw [hM₁_col _ hr0.symm, hMa, div_mul_cancel₀ _ ha]; ring
    let M₂ := transvection r ⟨0, by omega⟩ (M₁ ⟨1, by omega⟩ r / a) * M₁ *
      (transvection r ⟨0, by omega⟩ (M₁ ⟨1, by omega⟩ r / a))ᵀ
    obtain ⟨hM₂_skew, hM₂_diag, hM₂_pf, hM₂_det, hM₂_eq, hM₂_col⟩ :
        M₂ᵀ = -M₂ ∧ (∀ i, M₂ i i = 0) ∧ M₂.pfaffian = M₁.pfaffian ∧ M₂.det = M₁.det ∧
        (∀ p q, p ≠ r → q ≠ r → M₂ p q = M₁ p q) ∧
        (∀ p, p ≠ r → M₂ p r = M₁ p r + (M₁ ⟨1, by omega⟩ r / a) * M₁ p ⟨0, by omega⟩) :=
      transvection_conj_alternating hr0 (M₁ ⟨1, by omega⟩ r / a) hM₁_skew hM₁_diag
    have hM₁_10 : M₁ ⟨1, by omega⟩ ⟨0, by omega⟩ = -a := by
      have := congrFun (congrFun hM₁_skew ⟨0, by omega⟩) ⟨1, by omega⟩
      rw [transpose_apply, Matrix.neg_apply] at this
      change M₁ ⟨1, by omega⟩ ⟨0, by omega⟩ = -M₁ ⟨0, by omega⟩ ⟨1, by omega⟩ at this
      rw [this, hM₁_a]
    refine ⟨M₂, hM₂_skew, hM₂_diag, by rw [hM₂_eq _ _ hr0.symm hr1.symm, hM₁_a],
      hM₂_pf.trans (hM₁_pf.trans hMpf), hM₂_det.trans (hM₁_det.trans hMdet), fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · have hjr : shiftTwo j ≠ r := fun h => by
        have := congrArg Fin.val h; simp only [r, shiftTwo] at this; omega
      rw [hM₂_eq _ _ hr0.symm hjr, hM₂_eq _ _ hr1.symm hjr,
        hM₁_eq _ _ hr0.symm hjr, hM₁_eq _ _ hr1.symm hjr]
      exact hMclr j hlt
    · rw [show shiftTwo j = r from Fin.ext (by simp [r, shiftTwo, heq])]
      refine ⟨by rw [hM₂_col _ hr0.symm, hM₁_0r, hM₁_diag ⟨0, by omega⟩, mul_zero, add_zero], ?_⟩
      rw [hM₂_col _ hr1.symm, hM₁_10, mul_neg, div_mul_cancel₀ _ ha]; ring

private theorem pfaffian_sq_of_field {F : Type*} [Field F] :
    ∀ {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F),
      Aᵀ = -A → (∀ i, A i i = 0) → A.pfaffian ^ 2 = A.det
  | 0, A, _, _ => by simp [pfaffian_zero]
  | m + 1, A, hA, hdiag => by
    by_cases hrow : ∀ j : Fin (2 * (m + 1)), A ⟨0, by omega⟩ j = 0
    · rw [pfaffian_blockDiag (fun k => hrow (shiftTwo k)), hrow ⟨1, by omega⟩, zero_mul,
        zero_pow two_ne_zero, Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ hrow]
    · push Not at hrow
      obtain ⟨j₀, hj₀⟩ := hrow
      have hj₀_ne0 : j₀ ≠ ⟨0, by omega⟩ := fun h => hj₀ (h ▸ hdiag _)
      have hswap_step : ∃ A₁ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) F,
          A₁ᵀ = -A₁ ∧ (∀ i, A₁ i i = 0) ∧ A₁ ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 ∧
          A₁.pfaffian ^ 2 = A.pfaffian ^ 2 ∧ A₁.det = A.det := by
        by_cases h1 : j₀ = ⟨1, by omega⟩
        · exact ⟨A, hA, hdiag, h1 ▸ hj₀, rfl, rfl⟩
        · let sw : Perm (Fin (2 * (m + 1))) := Equiv.swap ⟨1, by omega⟩ j₀
          refine ⟨A.submatrix sw sw, ?_, fun i => hdiag (sw i), ?_, ?_, ?_⟩
          · ext r s
            simpa only [transpose_apply, submatrix_apply, Matrix.neg_apply] using
              congrFun (congrFun hA (sw r)) (sw s)
          · have h0ne1 : (⟨0, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨1, by omega⟩ := fun h =>
              Nat.zero_ne_one (congrArg Fin.val h)
            have hsw0 : sw ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
              Equiv.swap_apply_of_ne_of_ne h0ne1 hj₀_ne0.symm
            simpa only [submatrix_apply, hsw0, Equiv.swap_apply_left, sw] using hj₀
          · rw [pfaffian_submatrix_perm hA sw, Perm.sign_swap (Ne.symm h1)]
            simp
          · exact Matrix.det_submatrix_equiv_self sw A
      obtain ⟨A₁, hA₁_skew, hA₁_diag, ha, hpf1, hdet1⟩ := hswap_step
      obtain ⟨M, hM_skew, hM_diag, _, hMpf, hMdet, hMclr⟩ :=
        exists_clear_first_two_rows A₁ hA₁_skew hA₁_diag ha (2 * m) le_rfl
      have hM0 : ∀ k : Fin (2 * m), M ⟨0, by omega⟩ (shiftTwo k) = 0 := fun k => (hMclr k k.isLt).1
      have hM1 : ∀ k : Fin (2 * m), M ⟨1, by omega⟩ (shiftTwo k) = 0 := fun k => (hMclr k k.isLt).2
      have hM10 : M ⟨1, by omega⟩ ⟨0, by omega⟩ = -M ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        simpa only [transpose_apply, Matrix.neg_apply] using
          congrFun (congrFun hM_skew ⟨0, by omega⟩) ⟨1, by omega⟩
      have hsub_skew : (M.submatrix shiftTwo shiftTwo)ᵀ = -(M.submatrix shiftTwo shiftTwo) := by
        ext r s
        simpa only [transpose_apply, submatrix_apply, Matrix.neg_apply] using
          congrFun (congrFun hM_skew (shiftTwo r)) (shiftTwo s)
      have hih := pfaffian_sq_of_field (M.submatrix shiftTwo shiftTwo) hsub_skew
        (fun i => hM_diag (shiftTwo i))
      rw [← hpf1, ← hdet1, ← hMpf, ← hMdet, pfaffian_blockDiag hM0,
        det_blockDiag_two (hM_diag _) (hM_diag _) hM10 hM0 hM1, mul_pow, hih]

/-- **Cayley's Pfaffian identity** [Cayley1849]: for every alternating `(2 * m) × (2 * m)` matrix
`A` (`Aᵀ = -A` and `∀ i, A i i = 0`) over any commutative ring `R` (including characteristic `2`),
`A.pfaffian ^ 2 = A.det`. -/
theorem pfaffian_sq {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : Aᵀ = -A) (hdiag : ∀ i, A i i = 0) :
    A.pfaffian ^ 2 = A.det := by
  let σ := Fin (2 * m) × Fin (2 * m)
  let G : Matrix (Fin (2 * m)) (Fin (2 * m)) (MvPolynomial σ ℤ) :=
    Matrix.of fun i j =>
      if i < j then MvPolynomial.X (i, j)
      else if j < i then -MvPolynomial.X (j, i)
      else 0
  have hG_skew : Gᵀ = -G := by
    ext i j
    simp only [transpose_apply, Matrix.neg_apply, G, of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.2 hij.le]
    · simp
    · simp [hji, not_lt.2 hji.le]
  have hG_diag : ∀ i, G i i = 0 := fun i => by simp [G]
  let K := FractionRing (MvPolynomial σ ℤ)
  let ι : MvPolynomial σ ℤ →+* K := algebraMap (MvPolynomial σ ℤ) K
  have hK : (G.map ι).pfaffian ^ 2 = (G.map ι).det := by
    refine pfaffian_sq_of_field (G.map ι) ?_ (fun i => by simp [hG_diag])
    ext i j
    simp only [transpose_apply, map_apply, Matrix.neg_apply, ← map_neg]
    simpa only [transpose_apply, Matrix.neg_apply] using
      congrArg ι (congrFun (congrFun hG_skew i) j)
  have hK' : ι (G.pfaffian ^ 2) = ι G.det := by
    rw [map_pow, ← pfaffian_map, RingHom.map_det]
    exact hK
  have hG_id : G.pfaffian ^ 2 = G.det := IsFractionRing.injective (MvPolynomial σ ℤ) K hK'
  let ev : MvPolynomial σ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun p => A p.1 p.2
  have hmapG : G.map ev = A := by
    ext i j
    simp only [map_apply, G, of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, ev]
    · simp [hdiag]
    · simp only [not_lt.2 hji.le, ↓reduceIte, hji, map_neg, ev, MvPolynomial.eval₂Hom_X']
      simpa only [transpose_apply, Matrix.neg_apply] using (congrFun (congrFun hA j) i).symm
  have hres := congrArg ev hG_id
  rw [map_pow, ← pfaffian_map, RingHom.map_det] at hres
  have hmapG' : ev.mapMatrix G = A := hmapG
  rwa [hmapG, hmapG'] at hres

end Matrix
