/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bruck–Ryser–Chowla, Schützenberger, `PG(2, F)` / Paley Designs, Fisher–Majumdar, & de Bruijn–Erdős

This module develops classical combinatorial design theory and extremal incidence geometry purely
over `ℕ`, `ℤ`, `ℚ`, and finite fields `F` (strictly without `Real`):

1. **Symmetric `(v, k, λ)` designs, Ryser duality, determinant, and Schützenberger (1949):**
   Ryser's duality theorem (`IsSymmetricDesign.mul_pred_and_dual`), the Gram determinant formula
   `(A * Aᵀ).det = k² (k - λ)^(v - 1)` (`IsSymmetricDesign.det_designIncMatrix_mul_transpose`),
   Schützenberger's even-`v` square criterion (`schutzenberger_isSquare_sub_of_even`), and explicit
   exclusions of `(22, 7, 2)`, `(34, 12, 4)`, and `(46, 10, 2)`.
2. **Constructive `ℚ`/`ℤ` Bruck–Ryser–Chowla (1949/1950) and projective plane nonexistence:**
   Lagrange four-square matrix elimination (`bruck_ryser_chowla_odd`), exclusions of `(29, 8, 2)`
   and `(43, 15, 5)`, Davenport–Cassels two-square descent (`exists_nat_sq_add_sq_of_int_sq_eq`),
   the Bruck–Ryser projective plane theorem (`bruck_ryser_projective_plane`), and exclusions of
   orders `n = 6, 14, 21, 22` and all `n ≡ 1, 2 (mod 4)` with odd power of prime `p ≡ 3 (mod 4)`.
3. **Desarguesian `PG(2, F)`, Reiman's `K_{2,2}`-free bound, and Paley Hadamard designs:**
   Quotient-free `pg2Inc F` over every finite field `F` (`isProjectivePlaneDesign_pg2Inc`),
   pure-`ℕ` Reiman inequality with exact projective-plane equality characterization
   (`reiman_sq_card_inc_le_and_eq_iff`), and Paley `(p, (p - 1)/2, (p - 3)/4)` symmetric designs
   and Type-I Hadamard matrices for all primes `p ≥ 7` with `p % 4 = 3`
   (`isSymmetricDesign_paleyDesignInc`).
4. **Fisher (1940), Majumdar (1953) nonuniform Fisher, and de Bruijn–Erdős (1948):**
   Majumdar's nonuniform Fisher inequality (`majumdar_card_le_of_card_inter_eq`), Fisher's BIBD
   parameter laws and `v ≤ b` (`IsBIBD.params_and_fisher_le`), and Conway's proof of the
   de Bruijn–Erdős linear space inequality with complete near-pencil / projective-plane equality
   characterization (`de_bruijn_erdos_le_and_eq_iff`).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Design

open scoped BigOperators Matrix

universe u

/-! ### 1. Symmetric `(v, k, λ)` designs, Ryser duality, determinant, & Schützenberger (1949) -/

/-- `{0, 1}` point–block incidence matrix over any commutative ring `R`. -/
@[expose] def designIncMatrix (R : Type*) [CommRing R] {P B : Type u}
    (inc : P → B → Bool) : Matrix P B R :=
  Matrix.of fun p b => if inc p b = true then 1 else 0

/-- A symmetric `(v, k, lam)` block design on finite types `P, B` (`|P| = |B| = v`, every block of
size `k`, every two distinct blocks meeting in `lam` points). -/
structure IsSymmetricDesign {P B : Type u} [Fintype P] [Fintype B]
    (inc : P → B → Bool) (v k lam : ℕ) : Prop where
  card_points : Fintype.card P = v
  card_blocks : Fintype.card B = v
  card_block : ∀ b : B, (Finset.univ.filter fun p : P => inc p b = true).card = k
  card_inter : ∀ b₁ b₂ : B, b₁ ≠ b₂ →
    (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card = lam

/-- A finite projective plane of order `n` (`n ≥ 2` for nondegenerate planes): a symmetric
`(n² + n + 1, n + 1, 1)` block design. -/
@[expose] def IsProjectivePlaneDesign {P B : Type u} [Fintype P] [Fintype B]
    (inc : P → B → Bool) (n : ℕ) : Prop :=
  IsSymmetricDesign inc (n ^ 2 + n + 1) (n + 1) 1

section MatrixHelpers

private def allOnes (ι : Type*) (R : Type*) [One R] : Matrix ι ι R :=
  Matrix.of fun _ _ => 1

private theorem allOnes_transpose (ι : Type*) (R : Type*) [One R] :
    (allOnes ι R).transpose = allOnes ι R := rfl

private theorem allOnes_mul_allOnes (ι : Type*) [Fintype ι] (R : Type*) [CommRing R] :
    allOnes ι R * allOnes ι R = (Fintype.card ι : R) • allOnes ι R := by
  ext i j
  simp [allOnes, Matrix.mul_apply]

private theorem designIncMatrix_transpose_mul {R : Type*} [CommRing R]
    {P B : Type u} [Fintype P] [Fintype B] [DecidableEq B]
    {inc : P → B → Bool} {v k lam : ℕ} (hD : IsSymmetricDesign inc v k lam) :
    (designIncMatrix R inc).transpose * designIncMatrix R inc =
      ((k : R) - (lam : R)) • (1 : Matrix B B R) + (lam : R) • allOnes B R := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, designIncMatrix, Matrix.of_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnes, smul_eq_mul]
  by_cases h : b₁ = b₂
  · subst h
    have hsum : (∑ p : P, (if inc p b₁ = true then (1 : R) else 0) *
        (if inc p b₁ = true then 1 else 0)) =
        ((Finset.univ.filter fun p : P => inc p b₁ = true).card : R) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      cases inc p b₁ <;> simp
    rw [hsum, hD.card_block b₁]
    simp
  · have hsum : (∑ p : P, (if inc p b₁ = true then (1 : R) else 0) *
        (if inc p b₂ = true then 1 else 0)) =
        ((Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card : R) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      cases inc p b₁ <;> cases inc p b₂ <;> simp
    rw [hsum, hD.card_inter b₁ b₂ h]
    simp [h]

private theorem allOnes_mul_designIncMatrix {R : Type*} [CommRing R]
    {P B : Type u} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v k lam : ℕ} (hD : IsSymmetricDesign inc v k lam) :
    allOnes P R * designIncMatrix R inc = (k : R) • Matrix.of (fun (_ : P) (_ : B) => (1 : R)) := by
  ext p b
  simp only [Matrix.mul_apply, allOnes, designIncMatrix, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, one_mul, mul_one]
  have hsum : (∑ x : P, if inc x b = true then (1 : R) else 0) =
      ((Finset.univ.filter fun x : P => inc x b = true).card : R) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases inc x b <;> simp
  rw [hsum, hD.card_block b]

private theorem det_smul_one_add_smul_allOnes_fin {R : Type*} [CommRing R]
    (m : ℕ) (a b : R) :
    (a • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) + b • allOnes (Fin (m + 1)) R).det =
      (a + ((m + 1 : ℕ) : R) * b) * a ^ m := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    a • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) + b • allOnes (Fin (m + 1)) R
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j =>
    if i = j then 1 else if j = 0 then -1 else 0
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j =>
    if i = j then 1 else if j = 0 then 1 else 0
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    have hne : i ≠ j := ne_of_lt hlt
    have hj0 : j ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero _ hlt
    simp [L, hne, hj0]
  have hU_tri : U.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    have hne : i ≠ j := ne_of_lt hlt
    have hj0 : j ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero _ hlt
    simp [U, hne, hj0]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_eq_one fun i _ => by simp [L]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_tri]
    exact Finset.prod_eq_one fun i _ => by simp [U]
  have hLM (i j : Fin (m + 1)) : (L * M) i j =
      if i = 0 then (if j = 0 then a + b else b)
      else if j = 0 then -a else if i = j then a else 0 := by
    simp only [Matrix.mul_apply, L, M, allOnes, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one]
    by_cases hi : i = 0
    · subst hi
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · by_cases hj : j = 0
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      · intro k _ hk; simp [hk, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase i,
          (if i = k then (1 : R) else if k = 0 then -1 else 0) *
            (a * (if k = j then 1 else 0) + b) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hki : k ≠ i := Finset.ne_of_mem_erase hk
          have hk0 : k ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp [Ne.symm hki, hk0]
      rw [hrest, add_zero]
      by_cases hj : j = 0
      · subst hj; simp [hi]
      · by_cases hij : i = j
        · subst hij; simp [hi, Ne.symm hj]
        · simp [hi, hj, hij, Ne.symm hj]
  have hLMU (i j : Fin (m + 1)) : (L * M * U) i j =
      if j = 0 then (if i = 0 then a + ((m + 1 : ℕ) : R) * b else 0)
      else if i = 0 then b else if i = j then a else 0 := by
    rw [Matrix.mul_apply]
    by_cases hj : j = 0
    · subst hj
      have hU0 : ∀ k : Fin (m + 1), U k 0 = 1 := fun k => by by_cases hk : k = 0 <;> simp [U, hk]
      simp_rw [hU0, mul_one, hLM]
      by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
        simp only [↓reduceIte]
        have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)),
            (if k = 0 then a + b else b) = (m : R) * b := by
          have hc : (Finset.univ.erase (0 : Fin (m + 1))).card = m := by simp
          calc ∑ k ∈ Finset.univ.erase (0 : Fin (m + 1)), (if k = 0 then a + b else b)
              = ∑ _k ∈ Finset.univ.erase (0 : Fin (m + 1)), b :=
                Finset.sum_congr rfl fun k hk => by
                  have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
                  simp [hk0]
            _ = (m : R) * b := by rw [Finset.sum_const, hc, nsmul_eq_mul]
        rw [hrest, Nat.cast_add, Nat.cast_one]; ring
      · simp only [hi, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase i,
            (if k = 0 then -a else if i = k then a else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hki : k ≠ i := Finset.ne_of_mem_erase hk
            have hk0 : k ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            simp [hk0, Ne.symm hki]
        rw [hrest, add_zero]; simp [hi]
    · rw [Finset.sum_eq_single j]
      · simp only [U, Matrix.of_apply, ↓reduceIte, mul_one, hLM, hj]
      · intro k _ hkj; simp [U, hkj, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hLMU_tri : (L * M * U).BlockTriangular id := by
    intro i j hij
    have hgt : j < i := hij
    have hi0 : i ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero _ hgt
    have hne : i ≠ j := ne_of_gt hgt
    rw [hLMU]
    by_cases hj0 : j = 0 <;> simp [hj0, hi0, hne]
  have hdet_eq : (L * M * U).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, hL_det, hU_det, one_mul, mul_one]
  rw [← hdet_eq, Matrix.det_of_isUpperTriangular hLMU_tri]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
  rw [hLMU 0 0]
  simp only [↓reduceIte]
  congr 1
  have hc : (Finset.univ.erase (0 : Fin (m + 1))).card = m := by simp
  calc ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (L * M * U) i i
      = ∏ _i ∈ Finset.univ.erase (0 : Fin (m + 1)), a :=
        Finset.prod_congr rfl fun i hi => by
          have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
          rw [hLMU i i]; simp [hi0]
    _ = a ^ m := by rw [Finset.prod_const, hc]

private theorem det_smul_one_add_smul_allOnes {ι : Type u} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] {v : ℕ} (hv : Fintype.card ι = v) (hv1 : 1 ≤ v) (a b : R) :
    (a • (1 : Matrix ι ι R) + b • allOnes ι R).det =
      (a + (v : R) * b) * a ^ (v - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hv1
  let e : ι ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hv
  have hsub : (a • (1 : Matrix ι ι R) + b • allOnes ι R) =
      (a • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) + b • allOnes (Fin (m + 1)) R).submatrix
        e e := by
    ext i j
    simp [allOnes, Matrix.one_apply, e.apply_eq_iff_eq]
  rw [hsub, Matrix.det_submatrix_equiv_self, det_smul_one_add_smul_allOnes_fin]
  simp

private theorem mul_inv_smul_one_add_smul_allOnes {ι : Type u} [Fintype ι] [DecidableEq ι]
    {v : ℕ} (hv : Fintype.card ι = v) {a b : ℚ} (ha : a ≠ 0) (hab : a + (v : ℚ) * b ≠ 0) :
    (a • (1 : Matrix ι ι ℚ) + b • allOnes ι ℚ) *
      (a⁻¹ • (1 : Matrix ι ι ℚ) - (b / (a * (a + (v : ℚ) * b))) • allOnes ι ℚ) = 1 := by
  set c : ℚ := b / (a * (a + (v : ℚ) * b))
  have hc_mul : c * (a * (a + (v : ℚ) * b)) = b := div_mul_cancel₀ b (mul_ne_zero ha hab)
  have ha1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hc_eq : a * c - b * a⁻¹ + (v : ℚ) * (b * c) = 0 := by
    have h1 : a * (a * c - b * a⁻¹ + (v : ℚ) * (b * c)) = 0 := by
      calc a * (a * c - b * a⁻¹ + (v : ℚ) * (b * c))
          = c * (a * (a + (v : ℚ) * b)) - b * (a * a⁻¹) := by ring
        _ = b - b * 1 := by rw [hc_mul, ha1]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h1).resolve_left ha
  rw [mul_sub, add_mul, add_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    allOnes_mul_allOnes, hv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnes,
    Matrix.of_apply, smul_eq_mul, mul_one]
  by_cases h : i = j
  · subst h; simp only [↓reduceIte, mul_one]
    linear_combination ha1 - hc_eq
  · simp only [h, ↓reduceIte, mul_zero, zero_add]
    linear_combination -hc_eq

end MatrixHelpers

/-- **Ryser's Duality & Parameter Law:** for `1 ≤ v`, `1 ≤ lam`, and `lam < k`, block regularity
plus constant block intersection force `k * (k - 1) = lam * (v - 1)`, `k < v`, and the full dual
symmetric design. -/
theorem IsSymmetricDesign.mul_pred_and_dual {P B : Type u} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v k lam : ℕ} (hD : IsSymmetricDesign inc v k lam)
    (hv : 1 ≤ v) (hlam : 1 ≤ lam) (hlt : lam < k) :
    k * (k - 1) = lam * (v - 1) ∧ k < v ∧
      IsSymmetricDesign (fun b p => inc p b) v k lam := by
  classical
  let e : P ≃ B := Fintype.equivOfCardEq (hD.card_points.trans hD.card_blocks.symm)
  let A : Matrix B B ℚ := (designIncMatrix ℚ inc).submatrix e.symm id
  let J : Matrix B B ℚ := allOnes B ℚ
  have ha_pos : (0 : ℚ) < (k : ℚ) - (lam : ℚ) := by
    have : (lam : ℚ) < (k : ℚ) := Nat.cast_lt.mpr hlt; linarith
  have ha_ne : (k : ℚ) - (lam : ℚ) ≠ 0 := ne_of_gt ha_pos
  have hab_pos : (0 : ℚ) < ((k : ℚ) - (lam : ℚ)) + (v : ℚ) * (lam : ℚ) := by
    have h1 : (1 : ℚ) ≤ (v : ℚ) := Nat.one_le_cast.mpr hv
    have h2 : (1 : ℚ) ≤ (lam : ℚ) := Nat.one_le_cast.mpr hlam
    nlinarith
  have hab_ne : ((k : ℚ) - (lam : ℚ)) + (v : ℚ) * (lam : ℚ) ≠ 0 := ne_of_gt hab_pos
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAtA : A.transpose * A = ((k : ℚ) - (lam : ℚ)) • (1 : Matrix B B ℚ) + (lam : ℚ) • J := by
    have h0 := designIncMatrix_transpose_mul (R := ℚ) hD
    ext b₁ b₂
    have heq := congrArg (fun M : Matrix B B ℚ => M b₁ b₂) h0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.submatrix_apply, id_eq] at heq ⊢
    rw [← Equiv.sum_comp e.symm] at heq
    exact heq
  have hJA : J * A = (k : ℚ) • J := by
    have h0 := allOnes_mul_designIncMatrix (R := ℚ) hD
    ext b₁ b₂
    have heq := congrArg (fun M : Matrix P B ℚ => M (e.symm b₁) b₂) h0
    simp only [Matrix.mul_apply, J, allOnes, A, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, one_mul, mul_one] at heq ⊢
    rw [← Equiv.sum_comp e.symm] at heq
    exact heq
  let a : ℚ := (k : ℚ) - (lam : ℚ)
  let c : ℚ := (lam : ℚ) / (a * (a + (v : ℚ) * (lam : ℚ)))
  let Minv : Matrix B B ℚ := a⁻¹ • (1 : Matrix B B ℚ) - c • J
  have hM_inv : (A.transpose * A) * Minv = 1 := by
    rw [hAtA]
    exact mul_inv_smul_one_add_smul_allOnes hD.card_blocks ha_ne hab_ne
  have hA_left : (Minv * A.transpose) * A = 1 := by
    have hcomm : Minv * (A.transpose * A) = 1 := mul_eq_one_comm.mp hM_inv
    rwa [Matrix.mul_assoc]
  have hA_right : A * (Minv * A.transpose) = 1 := mul_eq_one_comm.mp hA_left
  have hJMinv : J * Minv = (a + (v : ℚ) * (lam : ℚ))⁻¹ • J := by
    have hJM : J * (A.transpose * A) = (a + (v : ℚ) * (lam : ℚ)) • J := by
      rw [hAtA, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
        allOnes_mul_allOnes, hD.card_blocks, smul_smul, ← add_smul, mul_comm (lam : ℚ)]
    calc J * Minv
        = (a + (v : ℚ) * (lam : ℚ))⁻¹ • ((a + (v : ℚ) * (lam : ℚ)) • (J * Minv)) := by
          rw [smul_smul, inv_mul_cancel₀ hab_ne, one_smul]
      _ = (a + (v : ℚ) * (lam : ℚ))⁻¹ • ((J * (A.transpose * A)) * Minv) := by
          rw [hJM, Matrix.smul_mul]
      _ = (a + (v : ℚ) * (lam : ℚ))⁻¹ • J := by rw [Matrix.mul_assoc, hM_inv, Matrix.mul_one]
  have hJAt : (k : ℚ) • ((a + (v : ℚ) * (lam : ℚ))⁻¹ • (J * A.transpose)) = J := by
    calc (k : ℚ) • ((a + (v : ℚ) * (lam : ℚ))⁻¹ • (J * A.transpose))
        = (k : ℚ) • ((J * Minv) * A.transpose) := by rw [hJMinv, Matrix.smul_mul]
      _ = ((k : ℚ) • J) * (Minv * A.transpose) := by rw [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (J * A) * (Minv * A.transpose) := by rw [hJA]
      _ = J := by rw [Matrix.mul_assoc, hA_right, Matrix.mul_one]
  have hAJ : A * J = ((a + (v : ℚ) * (lam : ℚ)) / (k : ℚ)) • J := by
    have htr : (k : ℚ) • ((a + (v : ℚ) * (lam : ℚ))⁻¹ • (A * J)) = J := by
      have h0 := congrArg Matrix.transpose hJAt
      simpa only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
        J, allOnes_transpose] using h0
    calc A * J
        = ((a + (v : ℚ) * (lam : ℚ)) / (k : ℚ)) •
            ((k : ℚ) • ((a + (v : ℚ) * (lam : ℚ))⁻¹ • (A * J))) := by
          rw [smul_smul, smul_smul, div_mul_cancel₀ _ hk_ne, mul_inv_cancel₀ hab_ne, one_smul]
      _ = ((a + (v : ℚ) * (lam : ℚ)) / (k : ℚ)) • J := by rw [htr]
  have hparamQ : a + (v : ℚ) * (lam : ℚ) = (k : ℚ) ^ 2 := by
    have h1 : J * (A * J) = (((a + (v : ℚ) * (lam : ℚ)) / (k : ℚ)) * (v : ℚ)) • J := by
      rw [hAJ, Matrix.mul_smul, allOnes_mul_allOnes, hD.card_blocks, smul_smul]
    have h2 : (J * A) * J = ((k : ℚ) * (v : ℚ)) • J := by
      rw [hJA, Matrix.smul_mul, allOnes_mul_allOnes, hD.card_blocks, smul_smul]
    have hneB : Nonempty B := Fintype.card_pos_iff.mp (by rw [hD.card_blocks]; omega)
    obtain ⟨b₀⟩ := hneB
    have heq := congrArg (fun M : Matrix B B ℚ => M b₀ b₀)
      (h1.symm.trans ((Matrix.mul_assoc J A J).symm.trans h2))
    simp only [Matrix.smul_apply, J, allOnes, Matrix.of_apply, smul_eq_mul, mul_one] at heq
    have hq : (a + (v : ℚ) * (lam : ℚ)) / (k : ℚ) = (k : ℚ) := mul_right_cancel₀ hv_ne heq
    have := congrArg (· * (k : ℚ)) hq
    rw [div_mul_cancel₀ _ hk_ne, ← sq] at this
    exact this
  have hparam : k * (k - 1) = lam * (v - 1) := by
    have hZ : (k : ℚ) * ((k : ℚ) - 1) = (lam : ℚ) * ((v : ℚ) - 1) := by
      dsimp only [a] at hparamQ; linarith
    have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub (by omega)
    have hv1 : ((v - 1 : ℕ) : ℚ) = (v : ℚ) - 1 := Nat.cast_sub hv
    have hQ : ((k * (k - 1) : ℕ) : ℚ) = ((lam * (v - 1) : ℕ) : ℚ) := by
      push_cast; rw [hk1, hv1]; exact hZ
    exact Nat.cast_injective hQ
  have hkv : k < v := by
    have h1 : lam * (v - 1) < k * (v - 1) ∨ v = 1 := by
      rcases Nat.eq_or_lt_of_le hv with rfl | hv2
      · exact Or.inr rfl
      · exact Or.inl (Nat.mul_lt_mul_of_pos_right hlt (by omega))
    rcases h1 with hlt_mul | rfl
    · rw [← hparam] at hlt_mul
      have : k - 1 < v - 1 := Nat.lt_of_mul_lt_mul_left hlt_mul
      omega
    · rw [Nat.sub_self, mul_zero] at hparam
      have : 2 ≤ k := by omega
      have : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
      omega
  have hAJ_k : A * J = (k : ℚ) • J := by
    rw [hAJ, hparamQ, sq, mul_div_cancel_right₀ _ hk_ne]
  have hAAt : A * A.transpose = a • (1 : Matrix B B ℚ) + (lam : ℚ) • J := by
    have h1 : a⁻¹ • (A * A.transpose) - (c * (k : ℚ) ^ 2) • J = 1 := by
      have hJAt_k : J * A.transpose = (k : ℚ) • J := by
        have h0 := congrArg Matrix.transpose hAJ_k
        simpa only [Matrix.transpose_mul, Matrix.transpose_smul, J, allOnes_transpose] using h0
      calc a⁻¹ • (A * A.transpose) - (c * (k : ℚ) ^ 2) • J
          = A * (a⁻¹ • (1 : Matrix B B ℚ)) * A.transpose -
              A * (c • J) * A.transpose := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hAJ_k,
              Matrix.smul_mul, Matrix.smul_mul, hJAt_k, smul_smul, smul_smul, sq, mul_assoc]
        _ = A * (Minv * A.transpose) := by
            dsimp only [Minv]
            rw [sub_mul, mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = 1 := hA_right
    have hack : a * (c * (k : ℚ) ^ 2) = (lam : ℚ) := by
      dsimp only [c]; rw [hparamQ]
      calc a * ((lam : ℚ) / (a * (k : ℚ) ^ 2) * (k : ℚ) ^ 2)
          = (lam : ℚ) / (a * (k : ℚ) ^ 2) * (a * (k : ℚ) ^ 2) := by ring
        _ = (lam : ℚ) := div_mul_cancel₀ _ (mul_ne_zero ha_ne (pow_ne_zero 2 hk_ne))
    calc A * A.transpose
        = a • (a⁻¹ • (A * A.transpose)) := by rw [smul_smul, mul_inv_cancel₀ ha_ne, one_smul]
      _ = a • (1 + (c * (k : ℚ) ^ 2) • J) := by
          congr 1; exact eq_add_of_sub_eq h1
      _ = a • (1 : Matrix B B ℚ) + (lam : ℚ) • J := by
          rw [smul_add, smul_smul, hack]
  refine ⟨hparam, hkv, ⟨hD.card_blocks, hD.card_points, ?_, ?_⟩⟩
  · intro p
    have heq := congrArg (fun M : Matrix B B ℚ => M (e p) (e p)) hAAt
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.submatrix_apply, id_eq,
      Equiv.symm_apply_apply, designIncMatrix, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, J, allOnes, smul_eq_mul, mul_one,
      a, sub_add_cancel] at heq
    have hsum : (∑ b : B, (if inc p b = true then (1 : ℚ) else 0) *
        (if inc p b = true then 1 else 0)) =
        ((Finset.univ.filter fun b : B => inc p b = true).card : ℚ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      cases inc p b <;> simp
    rw [hsum] at heq
    exact Nat.cast_injective heq
  · intro p₁ p₂ hne
    have hne' : e p₁ ≠ e p₂ := fun h => hne (e.injective h)
    have heq := congrArg (fun M : Matrix B B ℚ => M (e p₁) (e p₂)) hAAt
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.submatrix_apply, id_eq,
      Equiv.symm_apply_apply, designIncMatrix, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, hne', ↓reduceIte, mul_zero, zero_add, J, allOnes,
      smul_eq_mul, mul_one] at heq
    have hsum : (∑ b : B, (if inc p₁ b = true then (1 : ℚ) else 0) *
        (if inc p₂ b = true then 1 else 0)) =
        ((Finset.univ.filter fun b : B => inc p₁ b = true ∧ inc p₂ b = true).card : ℚ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      cases inc p₁ b <;> cases inc p₂ b <;> simp
    rw [hsum] at heq
    exact Nat.cast_injective heq

/-- **Exact Gram Incidence Determinant Law:** `(A * Aᵀ).det = k² * (k - lam)^(v - 1)` for arbitrary
finite point and block index types `P, B`. -/
theorem IsSymmetricDesign.det_designIncMatrix_mul_transpose {P B : Type u} [Fintype P] [Fintype B]
    [DecidableEq P] {inc : P → B → Bool} {v k lam : ℕ}
    (hD : IsSymmetricDesign inc v k lam) (hv : 1 ≤ v) (hlam : 1 ≤ lam) (hlt : lam < k) :
    (designIncMatrix ℤ inc * (designIncMatrix ℤ inc).transpose).det =
      (k : ℤ) ^ 2 * ((k : ℤ) - (lam : ℤ)) ^ (v - 1) := by
  obtain ⟨hparam, _, hdual⟩ := hD.mul_pred_and_dual hv hlam hlt
  have hAAt : designIncMatrix ℤ inc * (designIncMatrix ℤ inc).transpose =
      ((k : ℤ) - (lam : ℤ)) • (1 : Matrix P P ℤ) + (lam : ℤ) • allOnes P ℤ := by
    have h0 := designIncMatrix_transpose_mul (R := ℤ) hdual
    have htr : (designIncMatrix ℤ (fun b p => inc p b)).transpose = designIncMatrix ℤ inc := rfl
    have htr' : designIncMatrix ℤ (fun b p => inc p b) = (designIncMatrix ℤ inc).transpose := rfl
    rwa [htr, htr'] at h0
  rw [hAAt, det_smul_one_add_smul_allOnes hD.card_points hv]
  congr 1
  have hZ : (k : ℤ) * ((k : ℤ) - 1) = (lam : ℤ) * ((v : ℤ) - 1) := by
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub (by omega)
    have hv1 : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := Nat.cast_sub hv
    have := congrArg (Nat.cast (R := ℤ)) hparam
    push_cast at this
    rwa [hk1, hv1] at this
  linarith

/-- **Square Incidence Determinant Law:** `(det A)² = k² * (k - lam)^(v - 1)` when `P = B`. -/
theorem IsSymmetricDesign.det_designIncMatrix_sq {P : Type u} [Fintype P] [DecidableEq P]
    {inc : P → P → Bool} {v k lam : ℕ}
    (hD : IsSymmetricDesign inc v k lam) (hv : 1 ≤ v) (hlam : 1 ≤ lam) (hlt : lam < k) :
    (designIncMatrix ℤ inc).det ^ 2 = (k : ℤ) ^ 2 * ((k : ℤ) - (lam : ℤ)) ^ (v - 1) := by
  have h := hD.det_designIncMatrix_mul_transpose hv hlam hlt
  rwa [Matrix.det_mul, Matrix.det_transpose, ← sq] at h

/-- **Schützenberger's (1949) Even-`v` Theorem:** if a symmetric `(v, k, lam)` design exists with
`Even v`, `1 ≤ lam`, and `k < v`, then `k - lam` is a perfect square. -/
theorem schutzenberger_isSquare_sub_of_even {P B : Type u} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v k lam : ℕ} (hD : IsSymmetricDesign inc v k lam)
    (hlam : 1 ≤ lam) (hkv : k < v) (heven : Even v) :
    IsSquare (k - lam) := by
  by_cases hlt : lam < k
  · classical
    have hv1 : 1 ≤ v := Nat.le_trans hlam (Nat.le_trans hlt.le hkv.le)
    let e : P ≃ B := Fintype.equivOfCardEq (hD.card_points.trans hD.card_blocks.symm)
    let inc' : P → P → Bool := fun p₁ p₂ => inc p₁ (e p₂)
    have hD' : IsSymmetricDesign inc' v k lam :=
      { card_points := hD.card_points
        card_blocks := hD.card_points
        card_block := fun p₂ => hD.card_block (e p₂)
        card_inter := fun p₁ p₂ hne => hD.card_inter (e p₁) (e p₂) (fun h => hne (e.injective h)) }
    have hdet := hD'.det_designIncMatrix_sq hv1 hlam hlt
    obtain ⟨m, hm⟩ := heven
    have hm1 : 1 ≤ m := by omega
    have hv_sub : v - 1 = 2 * (m - 1) + 1 := by omega
    rw [hv_sub] at hdet
    set n : ℕ := k - lam
    have hn_cast : (k : ℤ) - (lam : ℤ) = (n : ℤ) := (Int.ofNat_sub hlt.le).symm
    rw [hn_cast] at hdet
    have hdetQ : ((designIncMatrix ℤ inc').det : ℚ) ^ 2 =
        ((k : ℚ) * (n : ℚ) ^ (m - 1)) ^ 2 * (n : ℚ) := by
      have hQ : ((designIncMatrix ℤ inc').det : ℚ) ^ 2 =
          (k : ℚ) ^ 2 * (n : ℚ) ^ (2 * (m - 1) + 1) := by exact_mod_cast hdet
      rw [hQ, pow_succ (n : ℚ), mul_comm 2 (m - 1), pow_mul]; ring
    have hden_ne : (k : ℚ) * (n : ℚ) ^ (m - 1) ≠ 0 := by
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero hk0 (pow_ne_zero _ hn0)
    let q : ℚ := ((designIncMatrix ℤ inc').det : ℚ) / ((k : ℚ) * (n : ℚ) ^ (m - 1))
    have hq_sq : q ^ 2 = (n : ℚ) := by
      dsimp only [q]
      rw [div_pow, hdetQ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hden_ne)]
    have hnum_den : (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := by
      have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [hq_eq, div_pow, div_eq_iff (pow_ne_zero 2 hd_ne)] at hq_sq
      exact hq_sq
    have hnat : q.num.natAbs ^ 2 = n * q.den ^ 2 := by
      have hZ : (q.num : ℤ) ^ 2 = (n : ℤ) * (q.den : ℤ) ^ 2 := by
        exact_mod_cast hnum_den
      have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((n * q.den ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [sq_abs]; exact hZ
      exact Int.ofNat.inj h1
    have hd_dvd : q.den ∣ q.num.natAbs ^ 2 := ⟨n * q.den, by rw [hnat]; ring⟩
    have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := (q.reduced.symm).pow_right 2
    have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one ((hcop.dvd_of_dvd_mul_left (by
      rw [mul_one]; exact hd_dvd)))
    refine ⟨q.num.natAbs, ?_⟩
    rw [hden1, one_pow, mul_one, sq] at hnat
    exact hnat.symm
  · exact ⟨0, by omega⟩

/-- Explicit Schützenberger exclusions of admissible `(22, 7, 2)`, `(34, 12, 4)`, and `(46, 10, 2)`.
-/
theorem not_exists_isSymmetricDesign_schutzenberger_triples :
    (∀ (P B : Type u) [Fintype P] [Fintype B] (inc : P → B → Bool),
      ¬ IsSymmetricDesign inc 22 7 2) ∧
    (∀ (P B : Type u) [Fintype P] [Fintype B] (inc : P → B → Bool),
      ¬ IsSymmetricDesign inc 34 12 4) ∧
    (∀ (P B : Type u) [Fintype P] [Fintype B] (inc : P → B → Bool),
      ¬ IsSymmetricDesign inc 46 10 2) := by
  refine ⟨fun P B _ _ inc hD => ?_, fun P B _ _ inc hD => ?_, fun P B _ _ inc hD => ?_⟩
  · obtain ⟨r, hr⟩ := schutzenberger_isSquare_sub_of_even hD (by decide) (by decide) ⟨11, rfl⟩
    have hr3 : r < 3 := by nlinarith
    interval_cases r <;> omega
  · obtain ⟨r, hr⟩ := schutzenberger_isSquare_sub_of_even hD (by decide) (by decide) ⟨17, rfl⟩
    have hr3 : r < 3 := by nlinarith
    interval_cases r <;> omega
  · obtain ⟨r, hr⟩ := schutzenberger_isSquare_sub_of_even hD (by decide) (by decide) ⟨23, rfl⟩
    have hr3 : r < 3 := by nlinarith
    interval_cases r <;> omega

/-! ### 2. Pure-`ℚ`/`ℤ` Bruck–Ryser–Chowla (1949/1950) & Bruck–Ryser projective plane pincer -/

/-- Explicit `4 × 4` Lagrange quaternion similarity matrix `L * Lᵀ = (a²+b²+c²+d²) • 1`. -/
@[expose] def lagrangeFourSqMatrix {R : Type*} [CommRing R] (a b c d : R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

section BRCHelpers

private theorem lagrangeFourSqMatrix_mul_transpose {R : Type*} [CommRing R] (a b c d : R) :
    lagrangeFourSqMatrix a b c d * (lagrangeFourSqMatrix a b c d).transpose =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lagrangeFourSqMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem sum_sq_lagrange_mulVec {a b c d n : ℚ}
    (hn : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n) (hn0 : n ≠ 0) (y : Fin 4 → ℚ) :
    n * ∑ j : Fin 4, (n⁻¹ • ((lagrangeFourSqMatrix a b c d).transpose *ᵥ y)) j ^ 2 =
      ∑ j : Fin 4, y j ^ 2 := by
  let H := lagrangeFourSqMatrix a b c d
  have hHHt : H * H.transpose = n • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    rw [lagrangeFourSqMatrix_mul_transpose, hn]
  have hdot : ∀ w : Fin 4 → ℚ, ∑ j : Fin 4, w j ^ 2 = dotProduct w w := fun w => by
    simp [dotProduct, sq]
  rw [hdot, hdot]
  have h1 : dotProduct (n⁻¹ • (H.transpose *ᵥ y)) (n⁻¹ • (H.transpose *ᵥ y)) =
      (n⁻¹ * n⁻¹) * dotProduct (H.transpose *ᵥ y) (H.transpose *ᵥ y) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hHHt,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
  calc n * (n⁻¹ * n⁻¹ * (n * dotProduct y y))
      = (n * n⁻¹) * (n * n⁻¹) * dotProduct y y := by ring
    _ = dotProduct y y := by rw [mul_inv_cancel₀ hn0]; ring

/-- Linear elimination of `r` linear forms `C : Matrix (Fin r) (Fin (r + 1)) ℚ`: produces a vector
`y : Fin (r + 1) → ℚ` with last coordinate `y ⟨r, _⟩ = 1` and `(C *ᵥ y) i ^ 2 = (y i.castSucc) ^ 2`
for every `i : Fin r`. -/
private theorem exists_linear_sq_cancel :
    ∀ (r : ℕ) (C : Matrix (Fin r) (Fin (r + 1)) ℚ),
      ∃ y : Fin (r + 1) → ℚ, y (Fin.last r) = 1 ∧
        ∀ i : Fin r, (C *ᵥ y) i ^ 2 = (y i.castSucc) ^ 2
  | 0, _ => ⟨fun _ => 1, rfl, fun i => Fin.elim0 i⟩
  | r + 1, C => by
    -- Eliminate the first coordinate `y 0` using the first row `C 0`.
    let c₀ : ℚ := C 0 0
    let s : ℚ := if c₀ = 1 then -1 else 1
    have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
    have hden : s - c₀ ≠ 0 := by
      dsimp only [s]; split_ifs with hc
      · rw [hc]; norm_num
      · exact sub_ne_zero.mpr (Ne.symm hc)
    let coeff : Fin (r + 1) → ℚ := fun j => (s - c₀)⁻¹ * C 0 j.succ
    -- Substitute `y 0 = ∑ j, coeff j * z j` into the remaining `r` rows.
    let C' : Matrix (Fin r) (Fin (r + 1)) ℚ :=
      Matrix.of fun i j => C i.succ 0 * coeff j + C i.succ j.succ
    obtain ⟨z, hz_last, hz_eq⟩ := exists_linear_sq_cancel r C'
    let y : Fin (r + 2) → ℚ := Fin.cons (α := fun _ => ℚ) (∑ j : Fin (r + 1), coeff j * z j) z
    refine ⟨y, ?_, fun i => ?_⟩
    · change Fin.cons (α := fun _ => ℚ) (∑ j : Fin (r + 1), coeff j * z j) z (Fin.last r).succ = 1
      simpa only [Fin.cons_succ] using hz_last
    · refine Fin.cases ?_ ?_ i
      · have hrow0 : (C *ᵥ y) 0 = s * y 0 := by
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
          simp only [y, Fin.cons_zero, Fin.cons_succ]
          have hrest : ∑ j : Fin (r + 1), C 0 j.succ * z j =
              (s - c₀) * ∑ j : Fin (r + 1), coeff j * z j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [coeff]; field_simp [hden]
          rw [hrest]; dsimp only [c₀]; ring
        rw [hrow0, mul_pow, hs_sq, one_mul]; rfl
      · intro i'
        have hrow : (C *ᵥ y) i'.succ = (C' *ᵥ z) i' := by
          rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_succ]
          simp only [y, C', Fin.cons_zero, Fin.cons_succ, Matrix.of_apply, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrow, hz_eq i']
        rfl

private theorem clear_rat_triple {a b c : ℚ} (habc : (a, b, c) ≠ (0, 0, 0))
    {A B : ℤ} (heq : a ^ 2 = (A : ℚ) * b ^ 2 + (B : ℚ) * c ^ 2) :
    ∃ x y z : ℤ, (x, y, z) ≠ (0, 0, 0) ∧ Int.gcd x (Int.gcd y z : ℤ) = 1 ∧
      x ^ 2 = A * y ^ 2 + B * z ^ 2 := by
  let D : ℤ := (a.den * b.den * c.den : ℕ)
  have hD_pos : (0 : ℤ) < D := by
    dsimp only [D]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos a.pos b.pos) c.pos)
  have hD_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hD_pos)
  let x₀ : ℤ := a.num * (b.den * c.den : ℕ)
  let y₀ : ℤ := b.num * (a.den * c.den : ℕ)
  let z₀ : ℤ := c.num * (a.den * b.den : ℕ)
  have hx₀ : (x₀ : ℚ) = (D : ℚ) * a := by
    dsimp only [x₀, D]; push_cast
    have := Rat.mul_den_eq_num a
    have ha : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    calc (a.num : ℚ) * ((b.den : ℚ) * (c.den : ℚ))
        = (a * (a.den : ℚ)) * ((b.den : ℚ) * (c.den : ℚ)) := by rw [← Rat.mul_den_eq_num a]
      _ = (a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ) * a := by ring
  have hy₀ : (y₀ : ℚ) = (D : ℚ) * b := by
    dsimp only [y₀, D]; push_cast
    calc (b.num : ℚ) * ((a.den : ℚ) * (c.den : ℚ))
        = (b * (b.den : ℚ)) * ((a.den : ℚ) * (c.den : ℚ)) := by rw [← Rat.mul_den_eq_num b]
      _ = (a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ) * b := by ring
  have hz₀ : (z₀ : ℚ) = (D : ℚ) * c := by
    dsimp only [z₀, D]; push_cast
    calc (c.num : ℚ) * ((a.den : ℚ) * (b.den : ℚ))
        = (c * (c.den : ℚ)) * ((a.den : ℚ) * (b.den : ℚ)) := by rw [← Rat.mul_den_eq_num c]
      _ = (a.den : ℚ) * (b.den : ℚ) * (c.den : ℚ) * c := by ring
  have hZ0 : x₀ ^ 2 = A * y₀ ^ 2 + B * z₀ ^ 2 := by
    have hQ : (x₀ : ℚ) ^ 2 = (A : ℚ) * (y₀ : ℚ) ^ 2 + (B : ℚ) * (z₀ : ℚ) ^ 2 := by
      rw [hx₀, hy₀, hz₀]; linear_combination (D : ℚ) ^ 2 * heq
    exact_mod_cast hQ
  have hne0 : (x₀, y₀, z₀) ≠ (0, 0, 0) := by
    intro h0
    have hx : x₀ = 0 := congrArg Prod.fst h0
    have hy : y₀ = 0 := congrArg (fun t => t.snd.fst) h0
    have hz : z₀ = 0 := congrArg (fun t => t.snd.snd) h0
    have ha0 : a = 0 := mul_left_cancel₀ hD_ne (by rw [← hx₀, hx]; simp)
    have hb0 : b = 0 := mul_left_cancel₀ hD_ne (by rw [← hy₀, hy]; simp)
    have hc0 : c = 0 := mul_left_cancel₀ hD_ne (by rw [← hz₀, hz]; simp)
    exact habc (by simp [ha0, hb0, hc0])
  let g : ℕ := Int.gcd x₀ (Int.gcd y₀ z₀ : ℤ)
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := Nat.eq_zero_of_not_pos h0
    have hx0 : x₀ = 0 := (Int.gcd_eq_zero_iff.mp hg0).left
    have hyz0 : (Int.gcd y₀ z₀ : ℤ) = 0 := (Int.gcd_eq_zero_iff.mp hg0).right
    have hyz0' : Int.gcd y₀ z₀ = 0 := Int.ofNat.inj hyz0
    have hy0 : y₀ = 0 := (Int.gcd_eq_zero_iff.mp hyz0').left
    have hz0 : z₀ = 0 := (Int.gcd_eq_zero_iff.mp hyz0').right
    exact hne0 (by simp [hx0, hy0, hz0])
  have hg_dvd_x : (g : ℤ) ∣ x₀ := Int.gcd_dvd_left (a := x₀) (b := (Int.gcd y₀ z₀ : ℤ))
  have hg_dvd_yz : (g : ℤ) ∣ (Int.gcd y₀ z₀ : ℤ) :=
    Int.gcd_dvd_right (a := x₀) (b := (Int.gcd y₀ z₀ : ℤ))
  have hg_dvd_y : (g : ℤ) ∣ y₀ := hg_dvd_yz.trans (Int.gcd_dvd_left (a := y₀) (b := z₀))
  have hg_dvd_z : (g : ℤ) ∣ z₀ := hg_dvd_yz.trans (Int.gcd_dvd_right (a := y₀) (b := z₀))
  obtain ⟨x, hx⟩ := hg_dvd_x
  obtain ⟨y, hy⟩ := hg_dvd_y
  obtain ⟨z, hz⟩ := hg_dvd_z
  have hg_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
  refine ⟨x, y, z, ?_, ?_, ?_⟩
  · intro h0
    have hx1 : x = 0 := congrArg Prod.fst h0
    have hy1 : y = 0 := congrArg (fun t => t.snd.fst) h0
    have hz1 : z = 0 := congrArg (fun t => t.snd.snd) h0
    exact hne0 (by simp [hx, hy, hz, hx1, hy1, hz1])
  · have hmul : g * Int.gcd x (Int.gcd y z : ℤ) = g := by
      have hyz : Int.gcd y₀ z₀ = g * Int.gcd y z := by
        rw [hy, hz, Int.gcd_mul_left, Int.natAbs_natCast]
      have hxyz : Int.gcd x₀ (Int.gcd y₀ z₀ : ℤ) = g * Int.gcd x (Int.gcd y z : ℤ) := by
        rw [hx, hyz, Nat.cast_mul, Int.gcd_mul_left, Int.natAbs_natCast]
      exact hxyz.symm
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans (mul_one g).symm)
  · have hsq : (g : ℤ) ^ 2 * x ^ 2 = (g : ℤ) ^ 2 * (A * y ^ 2 + B * z ^ 2) := by
      calc (g : ℤ) ^ 2 * x ^ 2 = x₀ ^ 2 := by rw [hx]; ring
        _ = A * y₀ ^ 2 + B * z₀ ^ 2 := hZ0
        _ = (g : ℤ) ^ 2 * (A * y ^ 2 + B * z ^ 2) := by rw [hy, hz]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg_ne) hsq

end BRCHelpers

/-- **Bruck–Ryser–Chowla Theorem (Bruck–Ryser 1949; Chowla–Ryser 1950):** purely constructive
`ℚ`/`ℤ` theorem returning a primitive nontrivial integer solution `(x, y, z) ≠ (0, 0, 0)` to
`x² = (k - lam) y² + (-1)^((v - 1)/2) * lam * z²` whenever a symmetric `(v, k, lam)` design
exists with `Odd v`, `1 ≤ lam`, and `k < v`. -/
theorem bruck_ryser_chowla_odd {P B : Type u} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v k lam : ℕ} (hD : IsSymmetricDesign inc v k lam)
    (hlam : 1 ≤ lam) (hkv : k < v) (hodd : Odd v) :
    ∃ x y z : ℤ, (x, y, z) ≠ (0, 0, 0) ∧ Int.gcd x (Int.gcd y z : ℤ) = 1 ∧
      x ^ 2 = ((k - lam : ℕ) : ℤ) * y ^ 2 + (-1 : ℤ) ^ ((v - 1) / 2) * (lam : ℤ) * z ^ 2 := by
  by_cases hlt : lam < k
  · classical
    have hv1 : 1 ≤ v := Nat.le_trans hlam (Nat.le_trans hlt.le hkv.le)
    set n : ℕ := k - lam
    have hn_pos : 1 ≤ n := by omega
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨a₀, b₀, c₀, d₀, h4sq⟩ := Nat.sum_four_squares n
    have h4sqQ : (a₀ : ℚ) ^ 2 + (b₀ : ℚ) ^ 2 + (c₀ : ℚ) ^ 2 + (d₀ : ℚ) ^ 2 = (n : ℚ) := by
      exact_mod_cast h4sq
    let H : Matrix (Fin 4) (Fin 4) ℚ := lagrangeFourSqMatrix a₀ b₀ c₀ d₀
    let eP : P ≃ Fin v := Fintype.equivFinOfCardEq hD.card_points
    let eB : B ≃ Fin v := Fintype.equivFinOfCardEq hD.card_blocks
    let A : Matrix (Fin v) (Fin v) ℚ := (designIncMatrix ℚ inc).submatrix eP.symm eB.symm
    have hAtA : A.transpose * A = (n : ℚ) • (1 : Matrix (Fin v) (Fin v) ℚ) +
        (lam : ℚ) • allOnes (Fin v) ℚ := by
      have h0 := designIncMatrix_transpose_mul (R := ℚ) hD
      have hkn : (k : ℚ) - (lam : ℚ) = (n : ℚ) := (Nat.cast_sub hlt.le).symm
      rw [hkn] at h0
      ext i j
      have heq := congrArg (fun M : Matrix B B ℚ => M (eB.symm i) (eB.symm j)) h0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.submatrix_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnes, Matrix.of_apply,
        smul_eq_mul, mul_one, eB.symm.apply_eq_iff_eq] at heq ⊢
      rw [← Equiv.sum_comp eP.symm] at heq
      exact heq
    have hquad (x : Fin v → ℚ) :
        ∑ i : Fin v, (A *ᵥ x) i ^ 2 =
          (n : ℚ) * ∑ i : Fin v, x i ^ 2 + (lam : ℚ) * (∑ i : Fin v, x i) ^ 2 := by
      have hdot : ∀ w : Fin v → ℚ, ∑ i : Fin v, w i ^ 2 = dotProduct w w := fun w => by
        simp [dotProduct, sq]
      rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hAtA,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hdot]
      congr 1
      have hJx : ∀ i : Fin v, (allOnes (Fin v) ℚ *ᵥ x) i = ∑ j : Fin v, x j := fun i => by
        simp [Matrix.mulVec, dotProduct, allOnes]
      simp only [dotProduct, hJx, ← Finset.mul_sum, sq]
    obtain ⟨q, hq⟩ := hodd
    have hq_div : (v - 1) / 2 = q := by omega
    rcases Nat.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- Case 1: `v = 4 * m + 1`, `(-1)^q = 1`.
      have hv_eq : v = 4 * m + 1 := by omega
      have hsign : (-1 : ℤ) ^ ((v - 1) / 2) = 1 := by
        rw [hq_div, hm, ← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul]
      -- Block-diagonal `4`-square transform on the first `4 * m` coordinates, fixing `4 * m`.
      let xOf (y : Fin (4 * m + 1) → ℚ) : Fin v → ℚ := fun idx =>
        let j : Fin (4 * m + 1) := idx.cast hv_eq
        if hj : j.val < 4 * m then
          (n : ℚ)⁻¹ * ∑ t : Fin 4, H t ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ *
            y ⟨4 * (j.val / 4) + t.val, by omega⟩
        else y (Fin.last (4 * m))
      have hblock_sum (y : Fin (4 * m + 1) → ℚ) :
          (n : ℚ) * ∑ i : Fin v, (xOf y i) ^ 2 =
            ∑ i : Fin (4 * m), (y i.castSucc) ^ 2 + (n : ℚ) * (y (Fin.last (4 * m))) ^ 2 := by
        let e1 : Fin v ≃ Fin (4 * m + 1) := finCongr hv_eq
        rw [← Equiv.sum_comp e1.symm, Fin.sum_univ_castSucc, mul_add]
        have hlast : xOf y (e1.symm (Fin.last (4 * m))) = y (Fin.last (4 * m)) := by
          simp [xOf, e1]
        rw [hlast]
        congr 1
        let eBlk : Fin m × Fin 4 ≃ Fin (4 * m) :=
          { toFun := fun p => ⟨4 * p.fst.val + p.snd.val, by omega⟩
            invFun := fun i => (⟨i.val / 4, by omega⟩, ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩)
            left_inv := fun ⟨a, b⟩ => Prod.ext (Fin.ext (by dsimp; omega))
              (Fin.ext (by dsimp; omega))
            right_inv := fun i => Fin.ext (by dsimp; omega) }
        rw [← Equiv.sum_comp eBlk, ← Equiv.sum_comp eBlk, Fintype.sum_prod_type,
          Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        let yBlk : Fin 4 → ℚ := fun t => y ⟨4 * r.val + t.val, by omega⟩
        have hpt : ∀ t : Fin 4, xOf y (e1.symm (eBlk (r, t)).castSucc) =
            ((n : ℚ)⁻¹ • (H.transpose *ᵥ yBlk)) t := fun t => by
          have hlt4 : 4 * r.val + t.val < 4 * m := by omega
          have hdiv : (4 * r.val + t.val) / 4 = r.val := by omega
          have hmod : (4 * r.val + t.val) % 4 = t.val := by omega
          have hval : ((e1.symm (eBlk (r, t)).castSucc).cast hv_eq).val = 4 * r.val + t.val := rfl
          dsimp only [xOf, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, yBlk]
          rw [dite_eq_left (by omega : ((e1.symm (eBlk (r, t)).castSucc).cast hv_eq).val < 4 * m)]
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1
          · congr 1; exact Fin.ext (by dsimp only [Fin.val_mk]; rw [hval, hmod])
          · congr 1; exact Fin.ext (by dsimp only [Fin.val_mk]; rw [hval, hdiv])
        simp_rw [hpt]
        exact sum_sq_lagrange_mulVec h4sqQ hn_ne yBlk
      -- Express `(A *ᵥ xOf y) i` as `(C *ᵥ y) i` for `i < 4 * m`.
      let T : Matrix (Fin v) (Fin (4 * m + 1)) ℚ := Matrix.of fun idx k =>
        let j : Fin (4 * m + 1) := idx.cast hv_eq
        if hj : j.val < 4 * m then
          if hblk : k.val / 4 = j.val / 4 ∧ k.val < 4 * m then
            (n : ℚ)⁻¹ * H ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩
              ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
          else 0
        else if k = Fin.last (4 * m) then 1 else 0
      have hxOf_eq (y : Fin (4 * m + 1) → ℚ) : xOf y = T *ᵥ y := by
        ext idx
        simp only [xOf, Matrix.mulVec, dotProduct, T, Matrix.of_apply]
        by_cases hj : (idx.cast hv_eq).val < 4 * m
        · simp only [hj, ↓reduceDIte]
          let r := (idx.cast hv_eq).val / 4
          have hr : r < m := by omega
          rw [Finset.mul_sum]
          symm
          rw [← Finset.sum_subset (s₁ := Finset.univ.image fun t : Fin 4 =>
              (⟨4 * r + t.val, by omega⟩ : Fin (4 * m + 1))) (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun t₁ _ t₂ _ h => Fin.ext (by
                have := congrArg Fin.val h; dsimp at this; omega))]
            refine Finset.sum_congr rfl fun t _ => ?_
            have hlt' : 4 * r + t.val < 4 * m := by omega
            have hdiv' : (4 * r + t.val) / 4 = r := by omega
            have hmod' : (4 * r + t.val) % 4 = t.val := by omega
            rw [dite_eq_left ⟨hdiv', hlt'⟩]
            have hfin : (⟨(4 * r + t.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = t :=
              Fin.ext hmod'
            rw [hfin, mul_assoc]
          · intro k _ hk_not
            split_ifs with hblk
            · exfalso; apply hk_not
              refine Finset.mem_image.mpr ⟨⟨k.val % 4, Nat.mod_lt _ (by decide)⟩,
                Finset.mem_univ _, Fin.ext (by
                  have hlt_k : k.val < 4 * m := hblk.right
                  have hdiv_k : k.val / 4 = r := hblk.left
                  dsimp; omega)⟩
            · simp
        · simp only [hj, ↓reduceDIte]
          rw [Finset.sum_eq_single (Fin.last (4 * m))]
          · simp
          · intro k _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      let AT : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℚ :=
        (A * T).submatrix (finCongr hv_eq).symm id
      let C : Matrix (Fin (4 * m)) (Fin (4 * m + 1)) ℚ :=
        Matrix.of fun i j => AT i.castSucc j
      obtain ⟨y, hy_last, hy_cancel⟩ := exists_linear_sq_cancel (4 * m) C
      have hquad_y := hquad (xOf y)
      rw [hblock_sum y] at hquad_y
      have hlhs : ∑ i : Fin v, (A *ᵥ xOf y) i ^ 2 =
          ∑ i : Fin (4 * m), (C *ᵥ y) i ^ 2 + (AT *ᵥ y) (Fin.last (4 * m)) ^ 2 := by
        rw [hxOf_eq y, Matrix.mulVec_mulVec, ← Equiv.sum_comp (finCongr hv_eq).symm,
          Fin.sum_univ_castSucc]
        congr 1
      rw [hlhs] at hquad_y
      have hcancel_sum : ∑ i : Fin (4 * m), (C *ᵥ y) i ^ 2 =
          ∑ i : Fin (4 * m), (y i.castSucc) ^ 2 :=
        Finset.sum_congr rfl fun i _ => hy_cancel i
      rw [hcancel_sum] at hquad_y
      have hfinal : ((AT *ᵥ y) (Fin.last (4 * m))) ^ 2 =
          (n : ℚ) * (y (Fin.last (4 * m))) ^ 2 + (lam : ℚ) * (∑ i : Fin v, xOf y i) ^ 2 := by
        linarith
      refine clear_rat_triple (a := (AT *ᵥ y) (Fin.last (4 * m)))
        (b := y (Fin.last (4 * m))) (c := ∑ i : Fin v, xOf y i) ?_ ?_
      · intro h0
        have hb0 : y (Fin.last (4 * m)) = 0 := congrArg (fun t => t.snd.fst) h0
        rw [hy_last] at hb0; exact one_ne_zero hb0
      · exact_mod_cast hfinal
    · -- Case 2: `v = 4 * m + 3`, `(-1)^q = -1`.
      have hv_eq : v = 4 * m + 3 := by omega
      have hsign : (-1 : ℤ) ^ ((v - 1) / 2) = -1 := by
        rw [hq_div, hm, pow_add, pow_mul]; norm_num
      rw [hsign]
      -- Pad by one coordinate `x_v` to `4 * (m + 1)` variables and apply `H` to every block.
      let N4 : ℕ := 4 * (m + 1)
      have hv_lt : v + 1 = N4 := by omega
      let T : Matrix (Fin N4) (Fin N4) ℚ := Matrix.of fun j k =>
        if k.val / 4 = j.val / 4 then
          (n : ℚ)⁻¹ * H ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩
            ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
        else 0
      let xFull (y : Fin N4 → ℚ) : Fin N4 → ℚ := T *ᵥ y
      have hfull_sum (y : Fin N4 → ℚ) :
          (n : ℚ) * ∑ i : Fin N4, (xFull y i) ^ 2 = ∑ i : Fin N4, (y i) ^ 2 := by
        let eBlk : Fin (m + 1) × Fin 4 ≃ Fin N4 :=
          { toFun := fun p => ⟨4 * p.fst.val + p.snd.val, by dsimp [N4]; omega⟩
            invFun := fun i => (⟨i.val / 4, by dsimp [N4] at *; omega⟩,
              ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩)
            left_inv := fun ⟨a, b⟩ => Prod.ext (Fin.ext (by dsimp; omega))
              (Fin.ext (by dsimp; omega))
            right_inv := fun i => Fin.ext (by dsimp; omega) }
        rw [← Equiv.sum_comp eBlk, ← Equiv.sum_comp eBlk, Fintype.sum_prod_type,
          Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        let yBlk : Fin 4 → ℚ := fun t => y (eBlk (r, t))
        have hpt : ∀ t : Fin 4, xFull y (eBlk (r, t)) =
            ((n : ℚ)⁻¹ • (H.transpose *ᵥ yBlk)) t := fun t => by
          simp only [xFull, Matrix.mulVec, dotProduct, T, Matrix.of_apply, Pi.smul_apply,
            smul_eq_mul, Matrix.transpose_apply, yBlk]
          have hdiv : (eBlk (r, t)).val / 4 = r.val := by dsimp [eBlk]; omega
          have hmod : (eBlk (r, t)).val % 4 = t.val := by dsimp [eBlk]; omega
          rw [Finset.mul_sum]
          rw [← Finset.sum_subset (s₁ := Finset.univ.image fun s : Fin 4 => eBlk (r, s))
              (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun s₁ _ s₂ _ h => by
                have := eBlk.injective h; exact congrArg Prod.snd this)]
            refine Finset.sum_congr rfl fun s _ => ?_
            have hdiv' : (eBlk (r, s)).val / 4 = r.val := by dsimp [eBlk]; omega
            have hmod' : (eBlk (r, s)).val % 4 = s.val := by dsimp [eBlk]; omega
            simp only [hdiv, hdiv', ↓reduceIte, hmod, hmod', Fin.eta, mul_assoc]
          · intro k _ hk_not
            split_ifs with hblk
            · exfalso; apply hk_not
              refine Finset.mem_image.mpr ⟨⟨k.val % 4, Nat.mod_lt _ (by decide)⟩,
                Finset.mem_univ _, Fin.ext (by
                  have hkd : k.val / 4 = r.val := hblk.trans hdiv
                  dsimp [eBlk]; omega)⟩
            · simp
        simp_rw [hpt]
        exact sum_sq_lagrange_mulVec h4sqQ hn_ne yBlk
      let Ttop : Matrix (Fin v) (Fin N4) ℚ :=
        Matrix.of fun i k => T (i.castSucc.cast hv_lt) k
      let C : Matrix (Fin v) (Fin (v + 1)) ℚ :=
        (A * Ttop).submatrix id (finCongr hv_lt)
      obtain ⟨y', hy'_last, hy'_cancel⟩ := exists_linear_sq_cancel v C
      let y : Fin N4 → ℚ := fun k => y' (k.cast hv_lt.symm)
      let xV : Fin v → ℚ := fun i => xFull y (i.castSucc.cast hv_lt)
      have hxV_eq : xV = Ttop *ᵥ y := by
        ext i; simp [xV, xFull, Ttop, Matrix.mulVec, dotProduct]
      have hquad_y := hquad xV
      have hsum_split : ∑ i : Fin N4, (xFull y i) ^ 2 =
          (∑ i : Fin v, xV i ^ 2) + (xFull y (Fin.last v |>.cast hv_lt)) ^ 2 := by
        rw [← Equiv.sum_comp (finCongr hv_lt), Fin.sum_univ_castSucc]
        rfl
      have hy_sum_split : ∑ i : Fin N4, (y i) ^ 2 =
          (∑ i : Fin v, (y' i.castSucc) ^ 2) + (y' (Fin.last v)) ^ 2 := by
        rw [← Equiv.sum_comp (finCongr hv_lt), Fin.sum_univ_castSucc]
        rfl
      have hC_eq : ∀ i : Fin v, (A *ᵥ xV) i = (C *ᵥ y') i := fun i => by
        rw [hxV_eq, Matrix.mulVec_mulVec]
        simp only [C, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, y]
        rw [← Equiv.sum_comp (finCongr hv_lt)]
        rfl
      have hlhs : ∑ i : Fin v, (A *ᵥ xV) i ^ 2 = ∑ i : Fin v, (y' i.castSucc) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hC_eq i, hy'_cancel i]
      have hfull := hfull_sum y
      rw [hsum_split, mul_add, hy_sum_split] at hfull
      rw [hlhs] at hquad_y
      have hfinal : (y' (Fin.last v)) ^ 2 =
          (n : ℚ) * (xFull y ((Fin.last v).cast hv_lt)) ^ 2 +
            (-(lam : ℤ) : ℚ) * (∑ i : Fin v, xV i) ^ 2 := by
        push_cast; linarith
      obtain ⟨x, yz, z, hne, hgcd, heq⟩ :=
        clear_rat_triple (a := y' (Fin.last v)) (b := xFull y ((Fin.last v).cast hv_lt))
          (c := ∑ i : Fin v, xV i) (by
            intro h0
            have ha0 : y' (Fin.last v) = 0 := congrArg Prod.fst h0
            rw [hy'_last] at ha0; exact one_ne_zero ha0) hfinal
      refine ⟨x, yz, z, hne, hgcd, ?_⟩
      have hneg : (-1 : ℤ) * (lam : ℤ) = -(lam : ℤ) := by ring
      rw [hneg]; exact heq
  · refine ⟨0, 1, 0, by decide, by decide, ?_⟩
    have h0 : k - lam = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt)
    simp [h0]

/-- Non-projective (`lam > 1`) Bruck–Ryser–Chowla exclusions covering both `v ≡ 1 (mod 4)`
(`(29, 8, 2)`, `+` branch) and `v ≡ 3 (mod 4)` (`(43, 15, 5)`, `-` branch). -/
theorem not_exists_isSymmetricDesign_29_8_2_and_43_15_5 :
    (∀ (P B : Type u) [Fintype P] [Fintype B] (inc : P → B → Bool),
      ¬ IsSymmetricDesign inc 29 8 2) ∧
    (∀ (P B : Type u) [Fintype P] [Fintype B] (inc : P → B → Bool),
      ¬ IsSymmetricDesign inc 43 15 5) := by
  constructor
  · intro P B _ _ inc hD
    obtain ⟨x, y, z, _, hgcd, heq⟩ :=
      bruck_ryser_chowla_odd hD (by decide) (by decide) ⟨14, rfl⟩
    have h1 : x ^ 2 = 6 * y ^ 2 + 2 * z ^ 2 := by simpa using heq
    have hmod3 : (x % 3) ^ 2 % 3 = (2 * (z % 3) ^ 2) % 3 := by
      have hxsq : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := by
        rw [sq, sq, Int.mul_emod, ← Int.mul_emod]
      have hzsq : z ^ 2 % 3 = (z % 3) ^ 2 % 3 := by
        rw [sq, sq, Int.mul_emod, ← Int.mul_emod]
      have h6 : (6 * y ^ 2 + 2 * z ^ 2) % 3 = (2 * (z ^ 2 % 3)) % 3 := by
        rw [Int.add_emod, Int.mul_emod 6, show (6 : ℤ) % 3 = 0 by decide, zero_mul,
          Int.zero_emod, zero_add, Int.emod_emod, Int.mul_emod 2]
        simp
      rw [← hxsq, h1, h6, hzsq, Int.mul_emod 2, Int.emod_emod, ← Int.mul_emod 2]
    have hxz3 : 3 ∣ x ∧ 3 ∣ z := by
      have hrx := Int.emod_nonneg x (by decide : (3 : ℤ) ≠ 0)
      have hrx' := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 3)
      have hrz := Int.emod_nonneg z (by decide : (3 : ℤ) ≠ 0)
      have hrz' := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 3)
      interval_cases hxr : (x % 3) <;> interval_cases hzr : (z % 3) <;>
        first | exact ⟨Int.dvd_of_emod_eq_zero hxr, Int.dvd_of_emod_eq_zero hzr⟩ | omega
    obtain ⟨x', rfl⟩ := hxz3.left
    obtain ⟨z', rfl⟩ := hxz3.right
    have hy3 : 3 ∣ y := by
      have h9 : 3 ∣ y ^ 2 := ⟨y ^ 2 - x' ^ 2 + 2 * z' ^ 2, by linarith⟩
      have hry := Int.emod_nonneg y (by decide : (3 : ℤ) ≠ 0)
      have hry' := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 3)
      have hsq : (y % 3) ^ 2 % 3 = 0 := by
        obtain ⟨k, hk⟩ := h9
        have : (y % 3) ^ 2 % 3 = y ^ 2 % 3 := by
          rw [sq, sq, Int.mul_emod y, Int.mul_emod (y % 3), Int.emod_emod]
        rw [this, hk]; omega
      interval_cases hyr : (y % 3) <;> first | exact Int.dvd_of_emod_eq_zero hyr | omega
    have h3_dvd : 3 ∣ Int.gcd (3 * x') (Int.gcd y (3 * z') : ℤ) :=
      Int.dvd_gcd (dvd_mul_right 3 x') (Int.ofNat_dvd.mpr (Int.dvd_gcd hy3 (dvd_mul_right 3 z')))
    rw [hgcd] at h3_dvd
    omega
  · intro P B _ _ inc hD
    obtain ⟨x, y, z, _, hgcd, heq⟩ :=
      bruck_ryser_chowla_odd hD (by decide) (by decide) ⟨21, rfl⟩
    have h1 : x ^ 2 = 10 * y ^ 2 - 5 * z ^ 2 := by
      have hpow : (-1 : ℤ) ^ ((43 - 1) / 2) = -1 := by decide
      rw [hpow] at heq; norm_num at heq; linarith
    have hx5 : 5 ∣ x := by
      have hrx := Int.emod_nonneg x (by decide : (5 : ℤ) ≠ 0)
      have hrx' := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 5)
      have hsq : (x % 5) ^ 2 % 5 = 0 := by
        have h5 : 5 ∣ x ^ 2 := ⟨2 * y ^ 2 - z ^ 2, by linarith⟩
        obtain ⟨k, hk⟩ := h5
        have : (x % 5) ^ 2 % 5 = x ^ 2 % 5 := by
          rw [sq, sq, Int.mul_emod x, Int.mul_emod (x % 5), Int.emod_emod]
        rw [this, hk]; omega
      interval_cases hxr : (x % 5) <;> first | exact Int.dvd_of_emod_eq_zero hxr | omega
    obtain ⟨x', rfl⟩ := hx5
    have h2 : 5 * x' ^ 2 = 2 * y ^ 2 - z ^ 2 := by linarith
    have hyz5 : 5 ∣ y ∧ 5 ∣ z := by
      have hry := Int.emod_nonneg y (by decide : (5 : ℤ) ≠ 0)
      have hry' := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 5)
      have hrz := Int.emod_nonneg z (by decide : (5 : ℤ) ≠ 0)
      have hrz' := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 5)
      have hmod5 : (2 * (y % 5) ^ 2 - (z % 5) ^ 2) % 5 = 0 := by
        have hy_sq : (y % 5) ^ 2 % 5 = y ^ 2 % 5 := by
          rw [sq, sq, Int.mul_emod y, Int.mul_emod (y % 5), Int.emod_emod]
        have hz_sq : (z % 5) ^ 2 % 5 = z ^ 2 % 5 := by
          rw [sq, sq, Int.mul_emod z, Int.mul_emod (z % 5), Int.emod_emod]
        have hsub : (2 * (y % 5) ^ 2 - (z % 5) ^ 2) % 5 = (2 * y ^ 2 - z ^ 2) % 5 := by
          rw [Int.sub_emod, Int.sub_emod (2 * y ^ 2), Int.mul_emod 2 ((y % 5) ^ 2),
            Int.mul_emod 2 (y ^ 2), hy_sq, hz_sq]
        rw [hsub, ← h2]; omega
      interval_cases hyr : (y % 5) <;> interval_cases hzr : (z % 5) <;>
        first | exact ⟨Int.dvd_of_emod_eq_zero hyr, Int.dvd_of_emod_eq_zero hzr⟩ | omega
    have h5_dvd : 5 ∣ Int.gcd (5 * x') (Int.gcd y z : ℤ) :=
      Int.dvd_gcd (dvd_mul_right 5 x') (Int.ofNat_dvd.mpr (Int.dvd_gcd hyz5.left hyz5.right))
    rw [hgcd] at h5_dvd
    omega

/-- **Davenport–Cassels two-square descent:** `a² + b² = c² * n` (`c ≠ 0`) forces `n = u² + v²`
in `ℕ`. -/
theorem exists_nat_sq_add_sq_of_int_sq_eq {n : ℕ} {a b c : ℤ} (hc : c ≠ 0)
    (h : a ^ 2 + b ^ 2 = c ^ 2 * (n : ℤ)) :
    ∃ u v : ℕ, n = u ^ 2 + v ^ 2 := by
  induction hm : c.natAbs using Nat.strong_induction_on generalizing a b c with
  | ind m ih =>
    have hm_pos : 1 ≤ m := by
      have : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc
      omega
    -- Replace `c` by `|c| > 0`.
    let c₀ : ℤ := (m : ℤ)
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; omega
    have hc₀_sq : c ^ 2 = c₀ ^ 2 := by dsimp only [c₀]; rw [← hm, Int.natCast_natAbs, sq_abs]
    rw [hc₀_sq] at h
    rcases Nat.eq_or_lt_of_le hm_pos with rfl | hm2
    · refine ⟨a.natAbs, b.natAbs, ?_⟩
      have h1 : ((a.natAbs ^ 2 + b.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
        push_cast; rw [sq_abs, sq_abs]; simpa [c₀] using h
      exact (Int.ofNat.inj h1).symm
    · -- Nearest-integer quotients `q₁, q₂` with `2 * |a - c₀ * q₁| ≤ c₀`, `2 * |b - c₀ * q₂| ≤ c₀`.
      let q₁ : ℤ := (2 * a + c₀) / (2 * c₀)
      let q₂ : ℤ := (2 * b + c₀) / (2 * c₀)
      let u : ℤ := a - c₀ * q₁
      let v : ℤ := b - c₀ * q₂
      have hu_bd : -c₀ ≤ 2 * u ∧ 2 * u ≤ c₀ := by
        have hrem := Int.emod_add_mul_ediv (2 * a + c₀) (2 * c₀)
        have hlo := Int.emod_nonneg (2 * a + c₀) (by omega : 2 * c₀ ≠ 0)
        have hhi := Int.emod_lt_of_pos (2 * a + c₀) (by omega : 0 < 2 * c₀)
        have hassoc : 2 * c₀ * q₁ = 2 * (c₀ * q₁) := by ring
        dsimp only [u, q₁] at hassoc ⊢; omega
      have hv_bd : -c₀ ≤ 2 * v ∧ 2 * v ≤ c₀ := by
        have hrem := Int.emod_add_mul_ediv (2 * b + c₀) (2 * c₀)
        have hlo := Int.emod_nonneg (2 * b + c₀) (by omega : 2 * c₀ ≠ 0)
        have hhi := Int.emod_lt_of_pos (2 * b + c₀) (by omega : 0 < 2 * c₀)
        have hassoc : 2 * c₀ * q₂ = 2 * (c₀ * q₂) := by ring
        dsimp only [v, q₂] at hassoc ⊢; omega
      by_cases huv : u = 0 ∧ v = 0
      · have ha' : a = c₀ * q₁ := by have := huv.left; dsimp only [u] at this; linarith
        have hb' : b = c₀ * q₂ := by have := huv.right; dsimp only [v] at this; linarith
        rw [ha', hb'] at h
        have hq : q₁ ^ 2 + q₂ ^ 2 = (n : ℤ) :=
          mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hc₀_pos)) (by linarith)
        refine ⟨q₁.natAbs, q₂.natAbs, ?_⟩
        have h1 : ((q₁.natAbs ^ 2 + q₂.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
          push_cast; rw [sq_abs, sq_abs]; exact hq
        exact (Int.ofNat.inj h1).symm
      · let k₀ : ℤ := (n : ℤ) - q₁ ^ 2 - q₂ ^ 2
        let c' : ℤ := c₀ * k₀ - 2 * (q₁ * u + q₂ * v)
        have hcc' : c₀ * c' = u ^ 2 + v ^ 2 := by
          have ha_eq : a = c₀ * q₁ + u := by dsimp only [u]; ring
          have hb_eq : b = c₀ * q₂ + v := by dsimp only [v]; ring
          rw [ha_eq, hb_eq] at h
          dsimp only [c', k₀]; linarith
        have huv_pos : 0 < u ^ 2 + v ^ 2 := by
          by_contra hle
          have hu0 : u = 0 := by nlinarith
          have hv0 : v = 0 := by nlinarith
          exact huv ⟨hu0, hv0⟩
        have hc'_pos : 0 < c' := by nlinarith
        have h2c' : 2 * c' ≤ c₀ := by
          have h4u : 4 * u ^ 2 ≤ c₀ ^ 2 := by nlinarith [hu_bd.left, hu_bd.right]
          have h4v : 4 * v ^ 2 ≤ c₀ ^ 2 := by nlinarith [hv_bd.left, hv_bd.right]
          nlinarith
        have hc'_lt : c'.natAbs < m := by
          have h1 : (c'.natAbs : ℤ) = c' := Int.natAbs_of_nonneg (le_of_lt hc'_pos)
          dsimp only [c₀] at h2c'; omega
        let a' : ℤ := c' * q₁ - k₀ * u
        let b' : ℤ := c' * q₂ - k₀ * v
        have hnew : a' ^ 2 + b' ^ 2 = c' ^ 2 * (n : ℤ) := by
          have hlin : 2 * (q₁ * u + q₂ * v) = c₀ * k₀ - c' := by dsimp only [c']; ring
          have hqsq : q₁ ^ 2 + q₂ ^ 2 = (n : ℤ) - k₀ := by dsimp only [k₀]; ring
          calc a' ^ 2 + b' ^ 2
              = c' ^ 2 * (q₁ ^ 2 + q₂ ^ 2) - c' * k₀ * (2 * (q₁ * u + q₂ * v)) +
                  k₀ ^ 2 * (u ^ 2 + v ^ 2) := by dsimp only [a', b']; ring
            _ = c' ^ 2 * ((n : ℤ) - k₀) - c' * k₀ * (c₀ * k₀ - c') +
                  k₀ ^ 2 * (c₀ * c') := by rw [hqsq, hlin, hcc']
            _ = c' ^ 2 * (n : ℤ) := by ring
        exact ih c'.natAbs hc'_lt (ne_of_gt hc'_pos) hnew rfl

/-- **Bruck–Ryser (1949) Finite Projective Plane Theorem:** if a projective plane of order `n ≥ 2`
exists and `n % 4 = 1 ∨ n % 4 = 2`, then `n` is a sum of two squares in `ℕ`. -/
theorem bruck_ryser_projective_plane {P B : Type u} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {n : ℕ} (hn : 2 ≤ n) (hP : IsProjectivePlaneDesign inc n)
    (hmod : n % 4 = 1 ∨ n % 4 = 2) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  have hodd : Odd (n ^ 2 + n + 1) := by
    rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨2 * t ^ 2 + t, by subst ht; ring⟩
    · exact ⟨2 * t ^ 2 + 3 * t + 1, by subst ht; ring⟩
  have hkv : n + 1 < n ^ 2 + n + 1 := by nlinarith
  obtain ⟨x, y, z, hne, _, heq⟩ := bruck_ryser_chowla_odd hP le_rfl hkv hodd
  have hhalf_odd : Odd ((n ^ 2 + n + 1 - 1) / 2) := by
    have h1 : (n ^ 2 + n + 1 - 1) / 2 = n * (n + 1) / 2 := by
      congr 1; ring_nf; omega
    rw [h1]
    set t := n / 4
    have hdiv := Nat.div_add_mod n 4
    rcases hmod with h1 | h2
    · have hn_eq : n = 4 * t + 1 := by omega
      have hmul : n * (n + 1) = 2 * ((4 * t + 1) * (2 * t + 1)) := by rw [hn_eq]; ring
      rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
      exact ⟨4 * t ^ 2 + 3 * t, by ring⟩
    · have hn_eq : n = 4 * t + 2 := by omega
      have hmul : n * (n + 1) = 2 * ((2 * t + 1) * (4 * t + 3)) := by rw [hn_eq]; ring
      rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
      exact ⟨4 * t ^ 2 + 5 * t + 1, by ring⟩
  have hsign : (-1 : ℤ) ^ ((n ^ 2 + n + 1 - 1) / 2) = -1 := Odd.neg_one_pow hhalf_odd
  rw [hsign] at heq
  have hsq : x ^ 2 + z ^ 2 = y ^ 2 * (n : ℤ) := by
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub] at heq
    have : x ^ 2 = (n : ℤ) * y ^ 2 + -1 * (1 : ℤ) * z ^ 2 := by simpa using heq
    linarith
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0] at hsq
    have hx0 : x = 0 := by nlinarith
    have hz0 : z = 0 := by nlinarith
    exact hne (by simp [hx0, hy0, hz0])
  exact exists_nat_sq_add_sq_of_int_sq_eq hy_ne hsq

private theorem dvd_and_dvd_of_prime_three_mod_four_dvd_sq_add_sq {p a b : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) (hdvd : p ∣ a ^ 2 + b ^ 2) :
    p ∣ a ∧ p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  suffices h : p ∣ a → p ∣ b ∧ p ∣ a by
    by_cases ha : p ∣ a
    · exact ⟨ha, (h ha).left⟩
    · exfalso
      have ha_ne : (a : ZMod p) ≠ 0 := by
        intro h0; exact ha ((ZMod.natCast_eq_zero_iff a p).mp h0)
      have h0 : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
        have := (ZMod.natCast_eq_zero_iff (a ^ 2 + b ^ 2) p).mpr hdvd
        simpa using this
      let t : ZMod p := (b : ZMod p) * (a : ZMod p)⁻¹
      have ht_sq : t ^ 2 = -1 := by
        dsimp only [t]
        rw [mul_pow, inv_pow]
        have hb2 : (b : ZMod p) ^ 2 = -((a : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_right h0
        rw [hb2, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 ha_ne)]
      have ht_ne : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_pow (by decide)] at ht_sq
        have h10 : (1 : ZMod p) = 0 := by linear_combination ht_sq
        exact one_ne_zero h10
      have hflt : t ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ht_ne
      have hp_half : p - 1 = 2 * ((p - 1) / 2) := by omega
      have hhalf_odd : Odd ((p - 1) / 2) := ⟨p / 4, by omega⟩
      have hneg : t ^ (p - 1) = -1 := by
        rw [hp_half, pow_mul, ht_sq, Odd.neg_one_pow hhalf_odd]
      rw [hflt] at hneg
      have h20 : (2 : ZMod p) = 0 := by
        rw [← one_add_one_eq_two]; linear_combination hneg
      have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
      omega
  intro ha
  have hb2 : p ∣ b ^ 2 := by
    have ha2 : p ∣ a ^ 2 := dvd_pow ha (by decide)
    exact (Nat.dvd_add_right ha2).mp hdvd
  exact ⟨hp.dvd_of_dvd_pow hb2, ha⟩

/-- Infinite Bruck–Ryser nonexistence family: no projective plane of order `n ≥ 2` exists when
`n % 4 = 1 ∨ n % 4 = 2` and a prime `p ≡ 3 (mod 4)` divides `n` to an odd multiplicity `e`. -/
theorem not_isProjectivePlaneDesign_of_prime_three_mod_four {P B : Type u} [Fintype P] [Fintype B]
    (inc : P → B → Bool) {n p e : ℕ} (hn : 2 ≤ n) (hmod : n % 4 = 1 ∨ n % 4 = 2)
    (hp : p.Prime) (hp4 : p % 4 = 3) (he : Odd e) (hdvd : p ^ e ∣ n)
    (hndvd : ¬ p ^ (e + 1) ∣ n) :
    ¬ IsProjectivePlaneDesign inc n := by
  intro hP
  obtain ⟨a, b, hab⟩ := bruck_ryser_projective_plane hn hP hmod
  have haux : ∀ (m : ℕ) (n' a' b' : ℕ), n' = a' ^ 2 + b' ^ 2 →
      p ^ (2 * m + 1) ∣ n' → ¬ p ^ (2 * m + 2) ∣ n' → False := by
    intro m
    induction m with
    | zero =>
      intro n' a' b' hsq h1 h2
      rw [hsq] at h1 h2
      have hp1 : p ∣ a' ^ 2 + b' ^ 2 := by simpa using h1
      obtain ⟨ha, hb⟩ := dvd_and_dvd_of_prime_three_mod_four_dvd_sq_add_sq hp hp4 hp1
      obtain ⟨a₁, rfl⟩ := ha
      obtain ⟨b₁, rfl⟩ := hb
      exact h2 ⟨a₁ ^ 2 + b₁ ^ 2, by ring⟩
    | succ m ih =>
      intro n' a' b' hsq h1 h2
      have hp1 : p ∣ a' ^ 2 + b' ^ 2 :=
        (dvd_pow_self p (by omega : 2 * (m + 1) + 1 ≠ 0)).trans (hsq ▸ h1)
      obtain ⟨ha, hb⟩ := dvd_and_dvd_of_prime_three_mod_four_dvd_sq_add_sq hp hp4 hp1
      obtain ⟨a₁, rfl⟩ := ha
      obtain ⟨b₁, rfl⟩ := hb
      have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
      have h1' : p ^ (2 * m + 1) ∣ a₁ ^ 2 + b₁ ^ 2 := by
        obtain ⟨q, hq⟩ := h1
        rw [hsq] at hq
        refine ⟨q, Nat.eq_of_mul_eq_mul_left hp2_pos ?_⟩
        calc p ^ 2 * (a₁ ^ 2 + b₁ ^ 2) = (p * a₁) ^ 2 + (p * b₁) ^ 2 := by ring
          _ = p ^ (2 * (m + 1) + 1) * q := hq
          _ = p ^ 2 * (p ^ (2 * m + 1) * q) := by
              rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, pow_add, mul_assoc]
      have h2' : ¬ p ^ (2 * m + 2) ∣ a₁ ^ 2 + b₁ ^ 2 := by
        intro ⟨q, hq⟩
        apply h2
        refine ⟨q, ?_⟩
        calc n' = (p * a₁) ^ 2 + (p * b₁) ^ 2 := hsq
          _ = p ^ 2 * (a₁ ^ 2 + b₁ ^ 2) := by ring
          _ = p ^ 2 * (p ^ (2 * m + 2) * q) := by rw [hq]
          _ = (p ^ 2 * p ^ (2 * m + 2)) * q := (mul_assoc _ _ _).symm
          _ = p ^ (2 * (m + 1) + 2) * q := by
              rw [← pow_add, show 2 + (2 * m + 2) = 2 * (m + 1) + 2 by omega]
      exact ih (a₁ ^ 2 + b₁ ^ 2) a₁ b₁ rfl h1' h2'
  obtain ⟨m, rfl⟩ := he
  exact haux m n a b hab hdvd hndvd

/-- Explicit nonexistence of finite projective planes of orders `n = 6, 14, 21, 22`. -/
theorem not_isProjectivePlaneDesign_small_orders {P B : Type u} [Fintype P] [Fintype B]
    (inc : P → B → Bool) {n : ℕ} (hn : n = 6 ∨ n = 14 ∨ n = 21 ∨ n = 22) :
    ¬ IsProjectivePlaneDesign inc n := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact not_isProjectivePlaneDesign_of_prime_three_mod_four inc (p := 3) (e := 1)
      (by decide) (Or.inr rfl) (by decide) rfl ⟨0, rfl⟩ (by decide) (by decide)
  · exact not_isProjectivePlaneDesign_of_prime_three_mod_four inc (p := 7) (e := 1)
      (by decide) (Or.inr rfl) (by decide) rfl ⟨0, rfl⟩ (by decide) (by decide)
  · exact not_isProjectivePlaneDesign_of_prime_three_mod_four inc (p := 3) (e := 1)
      (by decide) (Or.inl rfl) (by decide) rfl ⟨0, rfl⟩ (by decide) (by decide)
  · exact not_isProjectivePlaneDesign_of_prime_three_mod_four inc (p := 11) (e := 1)
      (by decide) (Or.inr rfl) (by decide) rfl ⟨0, rfl⟩ (by decide) (by decide)

/-! ### 3. Desarguesian `PG(2, F)`, Reiman `K_{2,2}`-free `iff`, & Paley Hadamard designs -/

/-- Quotient-free canonical coordinate set `(F × F) ⊕ F ⊕ Unit` of cardinality `q² + q + 1`. -/
abbrev PG2Coord (F : Type u) : Type u := (F × F) ⊕ F ⊕ Unit

/-- Representative nonzero homogeneous vector in `Fin 3 → F` (`![1, x, y]`, `![0, 1, y]`,
`![0, 0, 1]`). -/
@[expose] def pg2Vec {F : Type u} [Zero F] [One F] : PG2Coord F → Fin 3 → F
  | Sum.inl p => ![1, p.fst, p.snd]
  | Sum.inr (Sum.inl y) => ![0, 1, y]
  | Sum.inr (Sum.inr _) => ![0, 0, 1]

/-- Point–line orthogonality incidence of Desarguesian `PG(2, F)`. -/
@[expose] def pg2Inc (F : Type u) [Field F] [DecidableEq F] (p l : PG2Coord F) : Bool :=
  decide (∑ i : Fin 3, pg2Vec p i * pg2Vec l i = 0)

section PG2AndReiman

private theorem pg2Vec_dot_eq {F : Type u} [Field F] (p l : PG2Coord F) :
    (∑ i : Fin 3, pg2Vec p i * pg2Vec l i) =
      pg2Vec p 0 * pg2Vec l 0 + pg2Vec p 1 * pg2Vec l 1 + pg2Vec p 2 * pg2Vec l 2 := by
  simp [Fin.sum_univ_three]

private def pg2Normalize {F : Type u} [Field F] [DecidableEq F] (v : Fin 3 → F) : PG2Coord F :=
  if v 0 ≠ 0 then Sum.inl (v 1 / v 0, v 2 / v 0)
  else if v 1 ≠ 0 then Sum.inr (Sum.inl (v 2 / v 1))
  else Sum.inr (Sum.inr ())

private theorem pg2Normalize_scale {F : Type u} [Field F] [DecidableEq F] {v : Fin 3 → F}
    (hv : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∀ i : Fin 3, pg2Vec (pg2Normalize v) i = c * v i := by
  dsimp only [pg2Normalize]
  by_cases h0 : v 0 ≠ 0
  · refine ⟨(v 0)⁻¹, inv_ne_zero h0, fun i => ?_⟩
    fin_cases i <;> simp [h0, pg2Vec, div_eq_inv_mul]
  · push Not at h0
    by_cases h1 : v 1 ≠ 0
    · refine ⟨(v 1)⁻¹, inv_ne_zero h1, fun i => ?_⟩
      fin_cases i <;> simp [h0, h1, pg2Vec, div_eq_inv_mul]
    · push Not at h1
      have h2 : v 2 ≠ 0 := by rcases hv with h | h | h <;> tauto
      refine ⟨(v 2)⁻¹, inv_ne_zero h2, fun i => ?_⟩
      fin_cases i <;> simp [h0, h1, pg2Vec, inv_mul_cancel₀ h2]

private theorem pg2Vec_eq_smul_iff {F : Type u} [Field F] {p q : PG2Coord F} :
    (∃ c : F, c ≠ 0 ∧ ∀ i : Fin 3, pg2Vec p i = c * pg2Vec q i) ↔ p = q := by
  constructor
  · rintro ⟨c, hc, h⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    cases p with
    | inl a =>
      cases q with
      | inl b =>
        simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
        have hc1 : c = 1 := by linear_combination -h0
        subst hc1
        exact congrArg Sum.inl (Prod.ext (by simpa using h1) (by simpa using h2))
      | inr q =>
        cases q <;> simp [pg2Vec] at h0
    | inr p =>
      cases p with
      | inl y =>
        cases q with
        | inl b => simp [pg2Vec] at h0; exact absurd h0.symm hc
        | inr q =>
          cases q with
          | inl z =>
            simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
            have hc1 : c = 1 := by linear_combination -h1
            subst hc1; exact congrArg (Sum.inr ∘ Sum.inl) (by simpa using h2)
          | inr _ => simp [pg2Vec] at h1
      | inr u =>
        cases u
        cases q with
        | inl b => simp [pg2Vec] at h0; exact absurd h0.symm hc
        | inr q =>
          cases q with
          | inl z => simp [pg2Vec] at h1; exact absurd h1.symm hc
          | inr u' => cases u'; rfl
  · rintro rfl; exact ⟨1, one_ne_zero, fun _ => (one_mul _).symm⟩

private theorem pg2Inc_card_block (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (l : PG2Coord F) :
    (Finset.univ.filter fun p : PG2Coord F => pg2Inc F p l = true).card = Fintype.card F + 1 := by
  have hmem (p : PG2Coord F) : p ∈ (Finset.univ.filter fun p => pg2Inc F p l = true) ↔
      pg2Vec p 0 * pg2Vec l 0 + pg2Vec p 1 * pg2Vec l 1 + pg2Vec p 2 * pg2Vec l 2 = 0 := by
    simp [pg2Inc, pg2Vec_dot_eq]
  cases l with
  | inl ab =>
    rcases ab with ⟨a, b⟩
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha
        -- `l = ![1, 0, 0]`: solutions are `Sum.inr _` (`F ⊕ Unit`, card `q + 1`).
        let f : F ⊕ Unit → PG2Coord F := Sum.inr
        have himg : Finset.univ.image f =
            Finset.univ.filter (fun p : PG2Coord F => pg2Inc F p (Sum.inl (0, 0)) = true) := by
          ext p; rw [Finset.mem_image, hmem]
          cases p with
          | inl x => simp [f, pg2Vec]
          | inr r =>
            cases r with
            | inl y => simp [f, pg2Vec]
            | inr u => cases u; simp [f, pg2Vec]
        rw [← himg, Finset.card_image_of_injective _ Sum.inr_injective]
        simp [Fintype.card_sum]
      · -- `l = ![1, a, 0]` (`a ≠ 0`): `p = inl (-a⁻¹, y)` (`y : F`) or `inr (inr ())`.
        let f : Option F → PG2Coord F
          | none => Sum.inr (Sum.inr ())
          | some y => Sum.inl (-a⁻¹, y)
        have hinj : Function.Injective f := by
          intro x₁ x₂ h
          cases x₁ <;> cases x₂ <;> simp only [f, Sum.inl.injEq, Prod.mk.injEq,
            reduceCtorEq] at h ⊢
          exact congrArg Option.some h.right
        have himg : Finset.univ.image f =
            Finset.univ.filter (fun p : PG2Coord F => pg2Inc F p (Sum.inl (a, 0)) = true) := by
          ext p; rw [Finset.mem_image, hmem]
          cases p with
          | inl xy =>
            rcases xy with ⟨x, y⟩
            simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              one_mul, mul_zero, add_zero]
            constructor
            · rintro ⟨o, _, ho⟩
              cases o with
              | none => simp [f] at ho
              | some y' =>
                simp only [f, Sum.inl.injEq, Prod.mk.injEq] at ho
                rw [← ho.left]; simp [inv_mul_cancel₀ ha]
            · intro hx
              refine ⟨some y, Finset.mem_univ _, ?_⟩
              have hx' : x = -a⁻¹ := by
                have h1 : x * a = -1 := by linear_combination hx
                calc x = x * a * a⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
                  _ = -a⁻¹ := by rw [h1]; ring
              simp [f, hx']
          | inr r =>
            cases r with
            | inl y =>
              simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                zero_mul, one_mul, zero_add, mul_zero, add_zero, ha, iff_false]
              rintro ⟨o, _, ho⟩; cases o <;> simp [f] at ho
            | inr u =>
              cases u
              simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                zero_mul, add_zero, one_mul, iff_true]
              exact ⟨none, Finset.mem_univ _, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ hinj]
        simp [Fintype.card_option]
    · -- `l = ![1, a, b]` (`b ≠ 0`): `p = inl (x, -(1 + x*a)/b)` (`x : F`) or `inr (inl (-a/b))`.
      let f : Option F → PG2Coord F
        | none => Sum.inr (Sum.inl (-a / b))
        | some x => Sum.inl (x, -(1 + x * a) / b)
      have hinj : Function.Injective f := by
        intro x₁ x₂ h
        cases x₁ <;> cases x₂ <;> simp only [f, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq] at h ⊢
        exact congrArg Option.some h.left
      have himg : Finset.univ.image f =
          Finset.univ.filter (fun p : PG2Coord F => pg2Inc F p (Sum.inl (a, b)) = true) := by
        ext p; rw [Finset.mem_image, hmem]
        cases p with
        | inl xy =>
          rcases xy with ⟨x, y⟩
          simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
          constructor
          · rintro ⟨o, _, ho⟩
            cases o with
            | none => simp [f] at ho
            | some x' =>
              simp only [f, Sum.inl.injEq, Prod.mk.injEq] at ho
              rw [← ho.left, ← ho.right, div_mul_cancel₀ _ hb]; ring
          · intro hxy
            refine ⟨some x, Finset.mem_univ _, ?_⟩
            have hy : y = -(1 + x * a) / b := by
              rw [eq_div_iff hb]; linear_combination hxy
            simp [f, hy]
        | inr r =>
          cases r with
          | inl y =>
            simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              zero_mul, one_mul, zero_add]
            constructor
            · rintro ⟨o, _, ho⟩
              cases o with
              | none =>
                simp only [f, Sum.inr.injEq, Sum.inl.injEq] at ho
                rw [← ho, div_mul_cancel₀ _ hb]; ring
              | some x' => simp [f] at ho
            · intro hy
              refine ⟨none, Finset.mem_univ _, ?_⟩
              have hy' : y = -a / b := by rw [eq_div_iff hb]; linear_combination hy
              simp [f, hy']
          | inr u =>
            cases u
            simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              zero_mul, add_zero, one_mul, zero_add, hb, iff_false]
            rintro ⟨o, _, ho⟩; cases o <;> simp [f] at ho
      rw [← himg, Finset.card_image_of_injective _ hinj]
      simp [Fintype.card_option]
  | inr r =>
    cases r with
    | inl b =>
      by_cases hb : b = 0
      · subst hb
        -- `l = ![0, 1, 0]`: `p = inl (0, y)` (`y : F`) or `inr (inr ())`.
        let f : Option F → PG2Coord F
          | none => Sum.inr (Sum.inr ())
          | some y => Sum.inl (0, y)
        have hinj : Function.Injective f := by
          intro x₁ x₂ h
          cases x₁ <;> cases x₂ <;> simp only [f, Sum.inl.injEq, Prod.mk.injEq,
            reduceCtorEq] at h ⊢
          exact congrArg Option.some h.right
        have himg : Finset.univ.image f =
            Finset.univ.filter (fun p : PG2Coord F =>
              pg2Inc F p (Sum.inr (Sum.inl 0)) = true) := by
          ext p; rw [Finset.mem_image, hmem]
          cases p with
          | inl xy =>
            rcases xy with ⟨x, y⟩
            simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              mul_zero, mul_one, zero_add, add_zero]
            constructor
            · rintro ⟨o, _, ho⟩; cases o with
              | none => simp [f] at ho
              | some y' => simp only [f, Sum.inl.injEq, Prod.mk.injEq] at ho; exact ho.left.symm
            · intro hx; exact ⟨some y, Finset.mem_univ _, by simp [f, hx]⟩
          | inr r =>
            cases r with
            | inl y =>
              simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                mul_zero, one_mul, zero_add, add_zero, one_ne_zero, iff_false]
              rintro ⟨o, _, ho⟩; cases o <;> simp [f] at ho
            | inr u =>
              cases u
              exact ⟨fun _ => by simp [pg2Vec], fun _ => ⟨none, Finset.mem_univ _, rfl⟩⟩
        rw [← himg, Finset.card_image_of_injective _ hinj]
        simp [Fintype.card_option]
      · -- `l = ![0, 1, b]` (`b ≠ 0`): `p = inl (x, -x / b)` (`x : F`) or `inr (inl (-b⁻¹))`.
        let f : Option F → PG2Coord F
          | none => Sum.inr (Sum.inl (-b⁻¹))
          | some x => Sum.inl (x, -x / b)
        have hinj : Function.Injective f := by
          intro x₁ x₂ h
          cases x₁ <;> cases x₂ <;> simp only [f, Sum.inl.injEq, Prod.mk.injEq,
            reduceCtorEq] at h ⊢
          exact congrArg Option.some h.left
        have himg : Finset.univ.image f =
            Finset.univ.filter (fun p : PG2Coord F =>
              pg2Inc F p (Sum.inr (Sum.inl b)) = true) := by
          ext p; rw [Finset.mem_image, hmem]
          cases p with
          | inl xy =>
            rcases xy with ⟨x, y⟩
            simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              mul_zero, mul_one, zero_add]
            constructor
            · rintro ⟨o, _, ho⟩; cases o with
              | none => simp [f] at ho
              | some x' =>
                simp only [f, Sum.inl.injEq, Prod.mk.injEq] at ho
                rw [← ho.left, ← ho.right, div_mul_cancel₀ _ hb]; ring
            · intro hxy
              refine ⟨some x, Finset.mem_univ _, ?_⟩
              have hy : y = -x / b := by rw [eq_div_iff hb]; linear_combination hxy
              simp [f, hy]
          | inr r =>
            cases r with
            | inl y =>
              simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                mul_zero, one_mul, zero_add]
              constructor
              · rintro ⟨o, _, ho⟩; cases o with
                | none =>
                  simp only [f, Sum.inr.injEq, Sum.inl.injEq] at ho
                  rw [← ho, neg_mul, inv_mul_cancel₀ hb]; ring
                | some x' => simp [f] at ho
              · intro hy
                refine ⟨none, Finset.mem_univ _, ?_⟩
                have hy' : y = -b⁻¹ := by
                  have h1 : y * b = -1 := by linear_combination hy
                  calc y = y * b * b⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]
                    _ = -b⁻¹ := by rw [h1]; ring
                simp [f, hy']
            | inr u =>
              cases u
              exact ⟨fun ⟨o, _, ho⟩ => by cases o <;> simp [f] at ho,
                fun h => by simp [pg2Vec, hb] at h⟩
        rw [← himg, Finset.card_image_of_injective _ hinj]
        simp [Fintype.card_option]
    | inr u =>
      cases u
      -- `l = ![0, 0, 1]`: `p = inl (x, 0)` (`x : F`) or `inr (inl 0)`.
      let f : Option F → PG2Coord F
        | none => Sum.inr (Sum.inl 0)
        | some x => Sum.inl (x, 0)
      have hinj : Function.Injective f := by
        intro x₁ x₂ h
        cases x₁ <;> cases x₂ <;> simp only [f, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq] at h ⊢
        exact congrArg Option.some h.left
      have himg : Finset.univ.image f =
          Finset.univ.filter (fun p : PG2Coord F =>
            pg2Inc F p (Sum.inr (Sum.inr ())) = true) := by
        ext p; rw [Finset.mem_image, hmem]
        cases p with
        | inl xy =>
          rcases xy with ⟨x, y⟩
          simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            mul_zero, mul_one, zero_add]
          constructor
          · rintro ⟨o, _, ho⟩; cases o with
            | none => simp [f] at ho
            | some x' => simp only [f, Sum.inl.injEq, Prod.mk.injEq] at ho; exact ho.right.symm
          · intro hy; exact ⟨some x, Finset.mem_univ _, by simp [f, hy]⟩
        | inr r =>
          cases r with
          | inl y =>
            simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              mul_zero, mul_one, zero_add]
            constructor
            · rintro ⟨o, _, ho⟩; cases o with
              | none => simp only [f, Sum.inr.injEq, Sum.inl.injEq] at ho; exact ho.symm
              | some x' => simp [f] at ho
            · intro hy; exact ⟨none, Finset.mem_univ _, by simp [f, hy]⟩
          | inr u' =>
            cases u'
            simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              mul_zero, zero_add, one_mul, one_ne_zero, iff_false]
            rintro ⟨o, _, ho⟩; cases o <;> simp [f] at ho
      rw [← himg, Finset.card_image_of_injective _ hinj]
      simp [Fintype.card_option]

private theorem pg2Inc_card_inter (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {l₁ l₂ : PG2Coord F} (hne : l₁ ≠ l₂) :
    (Finset.univ.filter fun p : PG2Coord F =>
      pg2Inc F p l₁ = true ∧ pg2Inc F p l₂ = true).card = 1 := by
  let u := pg2Vec l₁
  let v := pg2Vec l₂
  let w : Fin 3 → F := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  have hw_nz : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : u 1 * v 2 = u 2 * v 1 := sub_eq_zero.mp hall.left
    have h1 : u 2 * v 0 = u 0 * v 2 := sub_eq_zero.mp hall.right.left
    have h2 : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp hall.right.right
    have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      cases l₂ with
      | inl _ => exact Or.inl one_ne_zero
      | inr r => cases r with | inl _ => exact Or.inr (Or.inl one_ne_zero)
                               | inr _ => exact Or.inr (Or.inr one_ne_zero)
    have hu_nz : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
      cases l₁ with
      | inl _ => exact Or.inl one_ne_zero
      | inr r => cases r with | inl _ => exact Or.inr (Or.inl one_ne_zero)
                               | inr _ => exact Or.inr (Or.inr one_ne_zero)
    have hprop : ∃ c : F, c ≠ 0 ∧ ∀ i : Fin 3, u i = c * v i := by
      rcases hv_nz with hv0 | hv1 | hv2
      · refine ⟨u 0 / v 0, ?_, fun i => ?_⟩
        · intro hc0
          have hu0 : u 0 = 0 := (div_eq_zero_iff.mp hc0).resolve_right hv0
          have hu1 : u 1 = 0 := mul_right_cancel₀ hv0 (by rw [← h2, hu0, zero_mul, zero_mul])
          have hu2 : u 2 = 0 := mul_right_cancel₀ hv0 (by rw [h1, hu0, zero_mul, zero_mul])
          rcases hu_nz with h | h | h <;> tauto
        · fin_cases i
          · simp [div_mul_cancel₀ _ hv0]
          · field_simp [hv0]; exact h2.symm
          · field_simp [hv0]; exact h1
      · refine ⟨u 1 / v 1, ?_, fun i => ?_⟩
        · intro hc0
          have hu1 : u 1 = 0 := (div_eq_zero_iff.mp hc0).resolve_right hv1
          have hu0 : u 0 = 0 := mul_right_cancel₀ hv1 (by rw [h2, hu1, zero_mul, zero_mul])
          have hu2 : u 2 = 0 := mul_right_cancel₀ hv1 (by rw [← h0, hu1, zero_mul, zero_mul])
          rcases hu_nz with h | h | h <;> tauto
        · fin_cases i
          · field_simp [hv1]; exact h2
          · simp [div_mul_cancel₀ _ hv1]
          · field_simp [hv1]; exact h0.symm
      · refine ⟨u 2 / v 2, ?_, fun i => ?_⟩
        · intro hc0
          have hu2 : u 2 = 0 := (div_eq_zero_iff.mp hc0).resolve_right hv2
          have hu0 : u 0 = 0 := mul_right_cancel₀ hv2 (by rw [← h1, hu2, zero_mul, zero_mul])
          have hu1 : u 1 = 0 := mul_right_cancel₀ hv2 (by rw [h0, hu2, zero_mul, zero_mul])
          rcases hu_nz with h | h | h <;> tauto
        · fin_cases i
          · field_simp [hv2]; exact h1.symm
          · field_simp [hv2]; exact h0
          · simp [div_mul_cancel₀ _ hv2]
    exact hne (pg2Vec_eq_smul_iff.mp hprop)
  let p₀ : PG2Coord F := pg2Normalize w
  obtain ⟨c₀, hc₀, hp₀⟩ := pg2Normalize_scale hw_nz
  have hfilter : Finset.univ.filter (fun p : PG2Coord F =>
      pg2Inc F p l₁ = true ∧ pg2Inc F p l₂ = true) = {p₀} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, pg2Inc,
      decide_eq_true_eq, pg2Vec_dot_eq]
    constructor
    · rintro ⟨hd1, hd2⟩
      have hcr : ∀ i j : Fin 3, pg2Vec p i * w j = pg2Vec p j * w i := by
        have h01 : pg2Vec p 0 * w 1 = pg2Vec p 1 * w 0 := by
          dsimp only [w, u, v]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -pg2Vec l₂ 2 * hd1 + pg2Vec l₁ 2 * hd2
        have h02 : pg2Vec p 0 * w 2 = pg2Vec p 2 * w 0 := by
          dsimp only [w, u, v]; simp only [Matrix.cons_val_zero, Matrix.cons_val]
          linear_combination pg2Vec l₂ 1 * hd1 - pg2Vec l₁ 1 * hd2
        have h12 : pg2Vec p 1 * w 2 = pg2Vec p 2 * w 1 := by
          dsimp only [w, u, v]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination -pg2Vec l₂ 0 * hd1 + pg2Vec l₁ 0 * hd2
        intro i j
        fin_cases i <;> fin_cases j
        · rfl
        · exact h01
        · exact h02
        · exact h01.symm
        · rfl
        · exact h12
        · exact h02.symm
        · exact h12.symm
        · rfl
      -- Since `w` is nonzero at some `k`, `pg2Vec p` is a nonzero scalar multiple of `w`.
      have hp_nz : pg2Vec p 0 ≠ 0 ∨ pg2Vec p 1 ≠ 0 ∨ pg2Vec p 2 ≠ 0 := by
        cases p with
        | inl _ => exact Or.inl one_ne_zero
        | inr r => cases r with | inl _ => exact Or.inr (Or.inl one_ne_zero)
                                 | inr _ => exact Or.inr (Or.inr one_ne_zero)
      have hscale : ∃ c : F, c ≠ 0 ∧ ∀ i : Fin 3, pg2Vec p i = c * pg2Vec p₀ i := by
        have hstep (k : Fin 3) (hwk : w k ≠ 0) :
            ∃ c : F, c ≠ 0 ∧ ∀ i : Fin 3, pg2Vec p i = c * pg2Vec p₀ i := by
          have hpk : pg2Vec p k ≠ 0 := by
            intro h0
            have hall : ∀ i : Fin 3, pg2Vec p i = 0 := fun i =>
              mul_right_cancel₀ hwk (by rw [hcr i k, h0, zero_mul, zero_mul])
            rcases hp_nz with h | h | h
            · exact h (hall 0)
            · exact h (hall 1)
            · exact h (hall 2)
          refine ⟨pg2Vec p k / (c₀ * w k), div_ne_zero hpk (mul_ne_zero hc₀ hwk), fun i => ?_⟩
          rw [hp₀ i]
          have h1 := hcr i k
          field_simp [hc₀, hwk]
          linear_combination h1
        rcases hw_nz with h | h | h
        · exact hstep 0 h
        · exact hstep 1 h
        · exact hstep 2 h
      exact pg2Vec_eq_smul_iff.mp hscale
    · rintro rfl
      rw [hp₀ 0, hp₀ 1, hp₀ 2]
      dsimp only [w, u, v]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor <;> ring
  rw [hfilter, Finset.card_singleton]

private theorem sq_sum_le_card_mul_sum_sq {ι : Type u} [Fintype ι] (f : ι → ℕ) :
    (∑ i : ι, f i) ^ 2 ≤ Fintype.card ι * ∑ i : ι, f i ^ 2 := by
  have hZ : ((∑ i : ι, (f i : ℤ)) ^ 2) ≤ (Fintype.card ι : ℤ) * ∑ i : ι, (f i : ℤ) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ i : ι, ∑ j : ι, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : ι, ∑ j : ι, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        2 * ((Fintype.card ι : ℤ) * ∑ i : ι, (f i : ℤ) ^ 2 - (∑ i : ι, (f i : ℤ)) ^ 2) := by
      have h1 : ∀ i j : ι, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
          (f i : ℤ) ^ 2 + (f j : ℤ) ^ 2 - 2 * ((f i : ℤ) * (f j : ℤ)) := fun _ _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    linarith
  exact_mod_cast hZ

private theorem eq_of_sq_sum_eq_card_mul_sum_sq {ι : Type u} [Fintype ι] (f : ι → ℕ)
    (heq : (∑ i : ι, f i) ^ 2 = Fintype.card ι * ∑ i : ι, f i ^ 2) (i j : ι) :
    f i = f j := by
  have hZ : (∑ k : ι, (f k : ℤ)) ^ 2 = (Fintype.card ι : ℤ) * ∑ k : ι, (f k : ℤ) ^ 2 := by
    exact_mod_cast heq
  have hzero : ∑ a : ι, ∑ b : ι, ((f a : ℤ) - (f b : ℤ)) ^ 2 = 0 := by
    have hexp : ∑ a : ι, ∑ b : ι, ((f a : ℤ) - (f b : ℤ)) ^ 2 =
        2 * ((Fintype.card ι : ℤ) * ∑ k : ι, (f k : ℤ) ^ 2 - (∑ k : ι, (f k : ℤ)) ^ 2) := by
      have h1 : ∀ a b : ι, ((f a : ℤ) - (f b : ℤ)) ^ 2 =
          (f a : ℤ) ^ 2 + (f b : ℤ) ^ 2 - 2 * ((f a : ℤ) * (f b : ℤ)) := fun _ _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    linarith
  have hi : ∑ b : ι, ((f i : ℤ) - (f b : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hzero i (Finset.mem_univ i)
  have hij : ((f i : ℤ) - (f j : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
  have hdiff : (f i : ℤ) = (f j : ℤ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
  exact Int.ofNat.inj hdiff

end PG2AndReiman

/-- **Desarguesian `PG(2, F)`** over EVERY finite field `F`: exact `(q² + q + 1, q + 1, 1)`
projective plane achieving unit-exact Reiman `K_{2,2}`-free equality. -/
theorem isProjectivePlaneDesign_pg2Inc (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    let q := Fintype.card F
    let v := q ^ 2 + q + 1
    let E := (Finset.univ.filter fun pl : PG2Coord F × PG2Coord F =>
      pg2Inc F pl.fst pl.snd = true).card
    IsProjectivePlaneDesign (pg2Inc F) q ∧
      E = v * (q + 1) ∧
      E ^ 2 = v * (v * (v - 1) + E) := by
  intro q v E
  have hcard : Fintype.card (PG2Coord F) = v := by
    dsimp only [PG2Coord, v, q]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, sq]
    ring
  have hD : IsProjectivePlaneDesign (pg2Inc F) q :=
    { card_points := hcard
      card_blocks := hcard
      card_block := fun l => pg2Inc_card_block F l
      card_inter := fun _ _ hne => pg2Inc_card_inter F hne }
  have hE : E = v * (q + 1) := by
    dsimp only [E]
    have hprod : (Finset.univ.filter fun pl : PG2Coord F × PG2Coord F =>
        pg2Inc F pl.fst pl.snd = true).card =
        ∑ l : PG2Coord F, (Finset.univ.filter fun p : PG2Coord F => pg2Inc F p l = true).card := by
      simp_rw [Finset.card_filter]
      rw [Fintype.sum_prod_type_right]
    rw [hprod]
    simp_rw [hD.card_block, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
  refine ⟨hD, hE, ?_⟩
  have hvm1 : v - 1 = q * (q + 1) := by dsimp only [v]; ring_nf; omega
  rw [hE, hvm1]; ring

/-- **Pure-`ℕ` Reiman (1958) `K_{2,2}`-free bound & projective-plane equality `iff`.** -/
theorem reiman_sq_card_inc_le_and_eq_iff {P B : Type u} [Fintype P] [Fintype B]
    (inc : P → B → Bool) {v : ℕ} (hP : Fintype.card P = v) (hB : Fintype.card B = v)
    (hK22 : ∀ b₁ b₂ : B, b₁ ≠ b₂ →
      (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card ≤ 1) :
    let E := (Finset.univ.filter fun pb : P × B => inc pb.fst pb.snd = true).card
    E ^ 2 ≤ v * (v * (v - 1) + E) ∧
      ((4 ≤ v ∧ 1 ≤ E) →
        (E ^ 2 = v * (v * (v - 1) + E) ↔ ∃ q : ℕ, 2 ≤ q ∧ v = q ^ 2 + q + 1 ∧
          IsProjectivePlaneDesign inc q)) := by
  classical
  intro E
  let r : P → ℕ := fun p => (Finset.univ.filter fun b : B => inc p b = true).card
  have hE_sum : E = ∑ p : P, r p := by
    dsimp only [E, r]
    simp_rw [Finset.card_filter]
    exact Fintype.sum_prod_type _
  have hpair_eq : ∑ p : P, r p * (r p - 1) =
      ∑ b₁ : B, ∑ b₂ ∈ Finset.univ.erase b₁,
        (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card := by
    have hL : ∀ p : P, r p * (r p - 1) =
        ∑ b₁ : B, ∑ b₂ ∈ Finset.univ.erase b₁,
          if inc p b₁ = true ∧ inc p b₂ = true then 1 else 0 := fun p => by
      let S := Finset.univ.filter fun b : B => inc p b = true
      have hcard : S.card = r p := rfl
      have h1 : ∑ b₁ ∈ S, (S.erase b₁).card = r p * (r p - 1) := by
        calc ∑ b₁ ∈ S, (S.erase b₁).card
            = ∑ _b₁ ∈ S, (r p - 1) := Finset.sum_congr rfl fun b₁ hb₁ => by
                rw [Finset.card_erase_of_mem hb₁, hcard]
          _ = r p * (r p - 1) := by rw [Finset.sum_const, hcard, smul_eq_mul]
      rw [← h1]
      have h2 : ∑ b₁ ∈ S, (S.erase b₁).card =
          ∑ b₁ : B, if inc p b₁ = true then (S.erase b₁).card else 0 := by
        rw [← Finset.sum_filter]
      rw [h2]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      by_cases hb₁ : inc p b₁ = true
      · simp only [hb₁, true_and, ↓reduceIte]
        rw [Finset.card_eq_sum_ones]
        have hsub : S.erase b₁ = (Finset.univ.erase b₁).filter (fun b₂ => inc p b₂ = true) := by
          ext b₂; simp [S, and_comm]
        rw [hsub, Finset.sum_filter]
      · simp [hb₁]
    simp_rw [hL, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
  have hpair_le : ∑ p : P, r p * (r p - 1) ≤ v * (v - 1) := by
    rw [hpair_eq]
    calc ∑ b₁ : B, ∑ b₂ ∈ Finset.univ.erase b₁,
            (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card
        ≤ ∑ b₁ : B, ∑ _b₂ ∈ Finset.univ.erase b₁, 1 :=
          Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ hb₂ =>
            hK22 b₁ b₂ (Finset.ne_of_mem_erase hb₂).symm
      _ = ∑ _b₁ : B, (v - 1) := Finset.sum_congr rfl fun b₁ _ => by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b₁),
              Finset.card_univ, hB, smul_eq_mul, mul_one]
      _ = v * (v - 1) := by rw [Finset.sum_const, Finset.card_univ, hB, smul_eq_mul]
  have hsum_sq_le : ∑ p : P, r p ^ 2 ≤ v * (v - 1) + E := by
    have hsplit : ∑ p : P, r p ^ 2 = ∑ p : P, r p * (r p - 1) + ∑ p : P, r p := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases Nat.eq_zero_or_pos (r p) with h0 | hpos
      · simp [h0]
      · have : r p * (r p - 1) + r p = r p * (r p - 1 + 1) := by ring
        rw [this, Nat.sub_add_cancel hpos, sq]
    rw [hsplit, ← hE_sum]
    exact Nat.add_le_add_right hpair_le E
  have hcs : E ^ 2 ≤ v * ∑ p : P, r p ^ 2 := by
    rw [hE_sum, ← hP]; exact sq_sum_le_card_mul_sum_sq r
  have hreiman : E ^ 2 ≤ v * (v * (v - 1) + E) :=
    hcs.trans (Nat.mul_le_mul_left v hsum_sq_le)
  refine ⟨hreiman, fun ⟨hv4, hE1⟩ => ⟨fun heq => ?_, ?_⟩⟩
  · -- Equality implies `r` constant and every pair of distinct blocks meets in exactly `1` point.
    have hv_pos : 0 < v := by omega
    have hcs_eq : E ^ 2 = v * ∑ p : P, r p ^ 2 := by
      have := Nat.mul_le_mul_left v hsum_sq_le; omega
    have hsum_sq_eq : ∑ p : P, r p ^ 2 = v * (v - 1) + E :=
      Nat.eq_of_mul_eq_mul_left hv_pos (hcs_eq.symm.trans heq)
    have hpair_eq_v : ∑ p : P, r p * (r p - 1) = v * (v - 1) := by
      have hsplit : ∑ p : P, r p ^ 2 = ∑ p : P, r p * (r p - 1) + E := by
        rw [hE_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rcases Nat.eq_zero_or_pos (r p) with h0 | hpos
        · simp [h0]
        · have : r p * (r p - 1) + r p = r p * (r p - 1 + 1) := by ring
          rw [this, Nat.sub_add_cancel hpos, sq]
      omega
    have hr_const : ∀ p₁ p₂ : P, r p₁ = r p₂ := by
      intro p₁ p₂
      exact eq_of_sq_sum_eq_card_mul_sum_sq r (by rw [← hE_sum, hP]; exact hcs_eq) p₁ p₂
    have hneP : Nonempty P := Fintype.card_pos_iff.mp (by rw [hP]; omega)
    obtain ⟨p₀⟩ := hneP
    set r₀ : ℕ := r p₀
    have hE_vr : E = v * r₀ := by
      rw [hE_sum]
      calc ∑ p : P, r p = ∑ _p : P, r₀ := Finset.sum_congr rfl fun p _ => hr_const p p₀
        _ = v * r₀ := by rw [Finset.sum_const, Finset.card_univ, hP, smul_eq_mul]
    have hr₀_pos : 1 ≤ r₀ := by
      by_contra h0; have : r₀ = 0 := by omega
      rw [this, mul_zero] at hE_vr; omega
    have hv_quad : r₀ * (r₀ - 1) = v - 1 := by
      have h1 : v * (r₀ * (r₀ - 1)) = v * (v - 1) := by
        rw [← hpair_eq_v]
        calc v * (r₀ * (r₀ - 1)) = ∑ _p : P, r₀ * (r₀ - 1) := by
              rw [Finset.sum_const, Finset.card_univ, hP, smul_eq_mul]
          _ = ∑ p : P, r p * (r p - 1) :=
              Finset.sum_congr rfl fun p _ => by rw [hr_const p p₀]
      exact Nat.eq_of_mul_eq_mul_left hv_pos h1
    set q : ℕ := r₀ - 1
    have hr₀_eq : r₀ = q + 1 := by omega
    have hv_q : v = q ^ 2 + q + 1 := by
      have hmul : (q + 1) * q = v - 1 := by rwa [hr₀_eq] at hv_quad
      have h1 : v = (v - 1) + 1 := by omega
      rw [h1, ← hmul]; ring
    have hq2 : 2 ≤ q := by
      by_contra hlt
      have hq1 : q ≤ 1 := by omega
      interval_cases q <;> omega
    -- Every two distinct blocks meet in exactly `1` point.
    have hinter_one : ∀ b₁ b₂ : B, b₁ ≠ b₂ →
        (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card = 1 := by
      intro b₁ b₂ hne
      by_contra hne1
      have hlt1 : (Finset.univ.filter fun p : P =>
          inc p b₁ = true ∧ inc p b₂ = true).card < 1 :=
        lt_of_le_of_ne (hK22 b₁ b₂ hne) hne1
      have hlt_inner : ∑ b₂' ∈ Finset.univ.erase b₁,
          (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂' = true).card <
          ∑ _b₂' ∈ Finset.univ.erase b₁, 1 := by
        refine Finset.sum_lt_sum (fun b₂' hb₂' => hK22 b₁ b₂' (Finset.ne_of_mem_erase hb₂').symm)
          ⟨b₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b₂⟩, hlt1⟩
      have hlt_all : ∑ b₁' : B, ∑ b₂' ∈ Finset.univ.erase b₁',
          (Finset.univ.filter fun p : P => inc p b₁' = true ∧ inc p b₂' = true).card <
          ∑ b₁' : B, ∑ _b₂' ∈ Finset.univ.erase b₁', 1 :=
        Finset.sum_lt_sum
          (fun b₁' _ => Finset.sum_le_sum fun b₂' hb₂' =>
            hK22 b₁' b₂' (Finset.ne_of_mem_erase hb₂').symm)
          ⟨b₁, Finset.mem_univ b₁, hlt_inner⟩
      have hrhs : ∑ b₁' : B, ∑ _b₂' ∈ Finset.univ.erase b₁', (1 : ℕ) = v * (v - 1) := by
        calc ∑ b₁' : B, ∑ _b₂' ∈ Finset.univ.erase b₁', (1 : ℕ)
            = ∑ _b₁' : B, (v - 1) := Finset.sum_congr rfl fun b₁' _ => by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b₁'),
                  Finset.card_univ, hB, smul_eq_mul, mul_one]
          _ = v * (v - 1) := by rw [Finset.sum_const, Finset.card_univ, hB, smul_eq_mul]
      omega
    -- Double-count `(p, b')` with `inc p b = true`, `b' ≠ b`, `inc p b' = true` for `k_b = q + 1`.
    have hblk_card : ∀ b : B,
        (Finset.univ.filter fun p : P => inc p b = true).card = q + 1 := by
      intro b
      let S := Finset.univ.filter fun p : P => inc p b = true
      have hL : ∑ p ∈ S, (r p - 1) = S.card * q := by
        calc ∑ p ∈ S, (r p - 1)
            = ∑ _p ∈ S, q := Finset.sum_congr rfl fun p _ => by
                rw [hr_const p p₀]
          _ = S.card * q := by rw [Finset.sum_const, smul_eq_mul]
      have hR : ∑ p ∈ S, (r p - 1) = ∑ b' ∈ Finset.univ.erase b,
          (Finset.univ.filter fun p : P => inc p b = true ∧ inc p b' = true).card := by
        have hstep : ∀ p ∈ S, r p - 1 = ∑ b' ∈ Finset.univ.erase b,
            if inc p b' = true then 1 else 0 := fun p hp => by
          have hpb : inc p b = true := (Finset.mem_filter.mp hp).right
          have hmem : b ∈ Finset.univ.filter (fun b' : B => inc p b' = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpb⟩
          have her : (Finset.univ.filter fun b' : B => inc p b' = true).erase b =
              (Finset.univ.erase b).filter fun b' : B => inc p b' = true := by
            ext b'; simp [and_comm]
          rw [← Finset.card_filter, ← her, Finset.card_erase_of_mem hmem]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.card_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : inc p b = true
        · by_cases h2 : inc p b' = true <;> simp [h1, h2]
        · simp [h1]
      have hR_val : ∑ b' ∈ Finset.univ.erase b,
          (Finset.univ.filter fun p : P => inc p b = true ∧ inc p b' = true).card =
          (q + 1) * q := by
        calc ∑ b' ∈ Finset.univ.erase b,
                (Finset.univ.filter fun p : P => inc p b = true ∧ inc p b' = true).card
            = ∑ _b' ∈ Finset.univ.erase b, 1 := Finset.sum_congr rfl fun b' hb' =>
                hinter_one b b' (Finset.ne_of_mem_erase hb').symm
          _ = v - 1 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b),
                  Finset.card_univ, hB, smul_eq_mul, mul_one]
          _ = (q + 1) * q := by rw [hv_q]; ring_nf; omega
      have hmul : S.card * q = (q + 1) * q := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) hmul
    exact ⟨q, hq2, hv_q, ⟨by rw [hP, hv_q], by rw [hB, hv_q], hblk_card, hinter_one⟩⟩
  · rintro ⟨q, _, hv_q, hD⟩
    have hE_eq : E = v * (q + 1) := by
      dsimp only [E]
      have hprod : (Finset.univ.filter fun pb : P × B => inc pb.fst pb.snd = true).card =
          ∑ b : B, (Finset.univ.filter fun p : P => inc p b = true).card := by
        simp_rw [Finset.card_filter]; exact Fintype.sum_prod_type_right _
      rw [hprod]
      simp_rw [hD.card_block, Finset.sum_const, Finset.card_univ, hB, smul_eq_mul]
    have hvm1 : v - 1 = q * (q + 1) := by rw [hv_q]; ring_nf; omega
    rw [hE_eq, hvm1]; ring

/-- Quadratic-residue difference-set incidence on `ZMod p`. -/
@[expose] def paleyDesignInc (p : ℕ) [NeZero p] (x b : ZMod p) : Bool :=
  decide (x ≠ b ∧ ∃ y : ZMod p, x - b = y * y)

/-- Bordered `(p + 1) × (p + 1)` Paley Type-I `{-1, +1}` Hadamard matrix over `ℤ`. -/
@[expose] def paleyHadamardMatrix (p : ℕ) [NeZero p] :
    Matrix (Option (ZMod p)) (Option (ZMod p)) ℤ :=
  Matrix.of fun r c =>
    match r, c with
    | none, none => 1
    | none, some _ => -1
    | some _, none => 1
    | some x, some y => if x = y then 1 else if paleyDesignInc p x y = true then 1 else -1

section PaleyHelpers

private theorem neg_one_not_sq_zmod {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    ¬ ∃ y : ZMod p, (-1 : ZMod p) = y * y := by
  rintro ⟨y, hy⟩
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hy
    have h10 : (1 : ZMod p) = 0 := by linear_combination -hy
    exact one_ne_zero h10
  have hflt : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy_ne
  have hsq : y ^ 2 = -1 := by rw [sq, ← hy]
  have hp_half : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hhalf_odd : Odd ((p - 1) / 2) := ⟨p / 4, by omega⟩
  have hneg : y ^ (p - 1) = -1 := by rw [hp_half, pow_mul, hsq, Odd.neg_one_pow hhalf_odd]
  rw [hflt] at hneg
  have h20 : (2 : ZMod p) = 0 := by linear_combination hneg
  have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
  have : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
  omega

private theorem card_nonzero_squares_zmod {p : ℕ} [Fact p.Prime] (hp_odd : p % 2 = 1) :
    (Finset.univ.filter fun x : ZMod p => x ≠ 0 ∧ ∃ y : ZMod p, x = y * y).card = (p - 1) / 2 := by
  have hp2_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  let Q := Finset.univ.filter fun x : ZMod p => x ≠ 0 ∧ ∃ y : ZMod p, x = y * y
  let NZ := Finset.univ.filter fun y : ZMod p => y ≠ 0
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    omega
  have hfiber : ∀ x ∈ Q, (NZ.filter fun y => y * y = x).card = 2 := by
    intro x hx
    obtain ⟨hx0, y₀, hy₀⟩ := (Finset.mem_filter.mp hx).right
    have hy0_ne : y₀ ≠ 0 := by intro h; rw [h, mul_zero] at hy₀; exact hx0 hy₀
    have hne_neg : y₀ ≠ -y₀ := by
      intro h
      have h2y : (2 : ZMod p) * y₀ = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h
      exact (mul_eq_zero.mp h2y).elim h2_ne hy0_ne
    have hset : NZ.filter (fun y => y * y = x) = {y₀, -y₀} := by
      ext y
      simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hy⟩
        have hdiff : (y - y₀) * (y + y₀) = 0 := by linear_combination hy + hy₀
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      · rintro (rfl | rfl)
        · exact ⟨hy0_ne, hy₀.symm⟩
        · exact ⟨neg_ne_zero.mpr hy0_ne, by rw [neg_mul_neg, ← hy₀]⟩
    rw [hset, Finset.card_pair hne_neg]
  have hmaps : ∀ y ∈ NZ, y * y ∈ Q := fun y hy => by
    have hy0 : y ≠ 0 := (Finset.mem_filter.mp hy).right
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero hy0 hy0, y, rfl⟩
  have hcount : NZ.card = ∑ x ∈ Q, (NZ.filter fun y => y * y = x).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hNZ_card : NZ.card = p - 1 := by
    have h1 : NZ = Finset.univ.erase (0 : ZMod p) := by ext y; simp [NZ]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hsum : ∑ x ∈ Q, (NZ.filter fun y => y * y = x).card = Q.card * 2 := by
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  rw [hNZ_card, hsum] at hcount
  change Q.card = (p - 1) / 2
  omega

private theorem sq_or_neg_sq_zmod {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {a : ZMod p} (ha : a ≠ 0) :
    (∃ y : ZMod p, a = y * y) ↔ ¬ (∃ y : ZMod p, -a = y * y) := by
  let Q := Finset.univ.filter fun x : ZMod p => x ≠ 0 ∧ ∃ y : ZMod p, x = y * y
  let NQ := Q.image fun x => -x
  have hdisj : Disjoint Q NQ := by
    refine Finset.disjoint_left.mpr fun x hx hnx => ?_
    obtain ⟨hx0, y₁, hy₁⟩ := (Finset.mem_filter.mp hx).right
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hnx
    obtain ⟨hz0, y₂, hy₂⟩ := (Finset.mem_filter.mp hz).right
    have hy2_ne : y₂ ≠ 0 := by intro h; rw [h, mul_zero] at hy₂; exact hz0 hy₂
    apply neg_one_not_sq_zmod hp4
    refine ⟨y₁ * y₂⁻¹, ?_⟩
    have h1 : -z = y₁ * y₁ := hy₁
    have h2 : z = y₂ * y₂ := hy₂
    have h3 : -(y₂ * y₂) = y₁ * y₁ := by rw [← h2, h1]
    calc (-1 : ZMod p) = (-(y₂ * y₂)) * (y₂⁻¹ * y₂⁻¹) := by field_simp [hy2_ne]
      _ = (y₁ * y₁) * (y₂⁻¹ * y₂⁻¹) := by rw [h3]
      _ = (y₁ * y₂⁻¹) * (y₁ * y₂⁻¹) := by ring
  have hQ_card : Q.card = (p - 1) / 2 := card_nonzero_squares_zmod (by omega)
  have hNQ_card : NQ.card = (p - 1) / 2 := by
    rw [Finset.card_image_of_injective _ neg_injective, hQ_card]
  have hunion : Q ∪ NQ = Finset.univ.erase (0 : ZMod p) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_union.mp hx with hq | hnq
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hq).right.left, Finset.mem_univ _⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hnq
        exact Finset.mem_erase.mpr
          ⟨neg_ne_zero.mpr (Finset.mem_filter.mp hz).right.left, Finset.mem_univ _⟩
    · rw [Finset.card_union_of_disjoint hdisj, hQ_card, hNQ_card,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      omega
  constructor
  · intro ⟨y, hy⟩ ⟨y', hy'⟩
    have h1 : a ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, y, hy⟩
    have h2 : a ∈ NQ := Finset.mem_image.mpr
      ⟨-a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr ha, y', hy'⟩, neg_neg a⟩
    exact Finset.disjoint_left.mp hdisj h1 h2
  · intro hnot
    have ha_mem : a ∈ Q ∪ NQ := by rw [hunion]; exact Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
    rcases Finset.mem_union.mp ha_mem with hq | hnq
    · exact (Finset.mem_filter.mp hq).right.right
    · obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp hnq
      have hz_eq : z = -a := by linear_combination -hza
      rw [hz_eq] at hz
      exact absurd (Finset.mem_filter.mp hz).right.right hnot

private theorem card_sq_and_sub_one_sq_zmod {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3) :
    (Finset.univ.filter fun w : ZMod p =>
      (w ≠ 0 ∧ ∃ u : ZMod p, w = u * u) ∧ (w - 1 ≠ 0 ∧ ∃ v : ZMod p, w - 1 = v * v)).card =
      (p - 3) / 4 := by
  let S := Finset.univ.filter fun w : ZMod p =>
    (w ≠ 0 ∧ ∃ u : ZMod p, w = u * u) ∧ (w - 1 ≠ 0 ∧ ∃ v : ZMod p, w - 1 = v * v)
  let T := Finset.univ.filter fun t : ZMod p => t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    omega
  let f : ZMod p → ZMod p := fun t => ((t + t⁻¹) / 2) * ((t + t⁻¹) / 2)
  have hmaps : ∀ t ∈ T, f t ∈ S := by
    intro t ht
    obtain ⟨ht0, ht1, htm1⟩ := (Finset.mem_filter.mp ht).right
    have hft_sub : f t - 1 = ((t - t⁻¹) / 2) * ((t - t⁻¹) / 2) := by
      dsimp only [f]; field_simp [ht0, h2_ne]; ring
    have hu_ne : (t + t⁻¹) / 2 ≠ 0 := by
      intro h0
      have hsum : t + t⁻¹ = 0 := (div_eq_zero_iff.mp h0).resolve_right h2_ne
      have hsq : (-1 : ZMod p) = t * t := by
        have h1 : t * (t + t⁻¹) = 0 := by rw [hsum, mul_zero]
        rw [mul_add, mul_inv_cancel₀ ht0] at h1
        linear_combination -h1
      exact neg_one_not_sq_zmod hp4 ⟨t, hsq⟩
    have hv_ne : (t - t⁻¹) / 2 ≠ 0 := by
      intro h0
      have hsub : t - t⁻¹ = 0 := (div_eq_zero_iff.mp h0).resolve_right h2_ne
      have h1 : t * t = 1 := by
        have := congrArg (t * ·) hsub
        rw [mul_sub, mul_inv_cancel₀ ht0, mul_zero] at this
        exact sub_eq_zero.mp this
      have hfac : (t - 1) * (t + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hfac with h | h
      · exact ht1 (sub_eq_zero.mp h)
      · exact htm1 (eq_neg_of_add_eq_zero_left h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨mul_ne_zero hu_ne hu_ne, _, rfl⟩,
      ⟨?_, _, hft_sub⟩⟩
    rw [hft_sub]; exact mul_ne_zero hv_ne hv_ne
  have hfiber : ∀ w ∈ S, (T.filter fun t => f t = w).card = 4 := by
    intro w hw
    obtain ⟨⟨hw0, u, hu⟩, ⟨hw1, v, hv⟩⟩ := (Finset.mem_filter.mp hw).right
    have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hu; exact hw0 hu
    have hv0 : v ≠ 0 := by intro h; rw [h, mul_zero] at hv; exact hw1 hv
    have huv : (u + v) * (u - v) = 1 := by linear_combination -hu + hv
    have huv_ne : u + v ≠ 0 := fun h => by rw [h, zero_mul] at huv; exact zero_ne_one huv
    have humv_ne : u - v ≠ 0 := fun h => by rw [h, mul_zero] at huv; exact zero_ne_one huv
    have hinv_p : (u + v)⁻¹ = u - v := inv_eq_of_mul_eq_one_right huv
    have hinv_m : (u - v)⁻¹ = u + v := inv_eq_of_mul_eq_one_left huv
    have hset : T.filter (fun t => f t = w) = {u + v, u - v, -(u + v), -(u - v)} := by
      ext t
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨ht0, _, _⟩, hft⟩
        have hsq_u : ((t + t⁻¹) / 2) ^ 2 = u ^ 2 := by rw [sq, sq, ← hu]; exact hft
        have hsq_v : ((t - t⁻¹) / 2) ^ 2 = v ^ 2 := by
          have h1 : f t - 1 = ((t - t⁻¹) / 2) * ((t - t⁻¹) / 2) := by
            dsimp only [f]; field_simp; ring
          rw [sq, sq, ← hv, ← hft]; exact h1.symm
        have hsum_t : (t + t⁻¹) / 2 + (t - t⁻¹) / 2 = t := by field_simp; ring
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_u with hu' | hu' <;>
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_v with hv' | hv'
        · left; rw [← hsum_t, hu', hv']
        · right; left; rw [← hsum_t, hu', hv']; ring
        · right; right; right; rw [← hsum_t, hu', hv']; ring
        · right; right; left; rw [← hsum_t, hu', hv']; ring
      · have hcheck (a b : ZMod p) (ha : a = u ∨ a = -u) (hb : b = v ∨ b = -v) :
            let t := a + b
            (t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧ f t = w := by
          intro t
          have ha2 : a * a = w := by rcases ha with rfl | rfl <;> simp [hu]
          have hb2 : b * b = w - 1 := by rcases hb with rfl | rfl <;> simp [hv]
          have hab : (a + b) * (a - b) = 1 := by linear_combination ha2 - hb2
          have ht0 : t ≠ 0 := fun h => by rw [show a + b = 0 from h, zero_mul] at hab
                                          exact zero_ne_one hab
          have ht_inv : t⁻¹ = a - b := inv_eq_of_mul_eq_one_right hab
          have ha_ne : a ≠ 0 := ha.elim (fun h => h ▸ hu0) (fun h => h ▸ neg_ne_zero.mpr hu0)
          have hb_ne : b ≠ 0 := hb.elim (fun h => h ▸ hv0) (fun h => h ▸ neg_ne_zero.mpr hv0)
          have ht1 : t ≠ 1 := by
            intro h1
            have h2 : a - b = 1 := by rw [← ht_inv, h1, inv_one]
            have h2b : (2 : ZMod p) * b = 0 := by rw [two_mul]; linear_combination h1 - h2
            exact (mul_eq_zero.mp h2b).elim h2_ne hb_ne
          have htm1 : t ≠ -1 := by
            intro h1
            have h2 : a - b = -1 := by rw [← ht_inv, h1, inv_neg, inv_one]
            have h2b : (2 : ZMod p) * b = 0 := by rw [two_mul]; linear_combination h1 - h2
            exact (mul_eq_zero.mp h2b).elim h2_ne hb_ne
          refine ⟨⟨ht0, ht1, htm1⟩, ?_⟩
          dsimp only [f]
          rw [ht_inv]
          have havg : (a + b + (a - b)) / 2 = a := by
            rw [show a + b + (a - b) = 2 * a by ring, mul_div_cancel_left₀ a h2_ne]
          rw [havg, ha2]
        rintro (rfl | rfl | rfl | rfl)
        · exact hcheck u v (Or.inl rfl) (Or.inl rfl)
        · rw [sub_eq_add_neg]; exact hcheck u (-v) (Or.inl rfl) (Or.inr rfl)
        · rw [neg_add]; exact hcheck (-u) (-v) (Or.inr rfl) (Or.inr rfl)
        · rw [show -(u - v) = -u + v by ring]; exact hcheck (-u) v (Or.inr rfl) (Or.inl rfl)
    have h4 : ({u + v, u - v, -(u + v), -(u - v)} : Finset (ZMod p)).card = 4 := by
      have hne1 : u + v ≠ u - v := fun h => by
        have h2v : (2 : ZMod p) * v = 0 := by rw [two_mul]; linear_combination h
        exact (mul_eq_zero.mp h2v).elim h2_ne hv0
      have hne2 : u + v ≠ -(u + v) := fun h => by
        have : (2 : ZMod p) * (u + v) = 0 := by rw [two_mul]; linear_combination h
        exact (mul_eq_zero.mp this).elim h2_ne huv_ne
      have hne3 : u + v ≠ -(u - v) := fun h => by
        have h2u : (2 : ZMod p) * u = 0 := by rw [two_mul]; linear_combination h
        exact (mul_eq_zero.mp h2u).elim h2_ne hu0
      have hne4 : u - v ≠ -(u + v) := fun h => by
        have h2u : (2 : ZMod p) * u = 0 := by rw [two_mul]; linear_combination h
        exact (mul_eq_zero.mp h2u).elim h2_ne hu0
      have hne5 : u - v ≠ -(u - v) := fun h => by
        have : (2 : ZMod p) * (u - v) = 0 := by rw [two_mul]; linear_combination h
        exact (mul_eq_zero.mp this).elim h2_ne humv_ne
      have hne6 : -(u + v) ≠ -(u - v) := fun h => hne1 (neg_injective h)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact hne6
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne4, hne5⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne1, hne2, hne3⟩
    rw [hset, h4]
  have hcount : T.card = ∑ w ∈ S, (T.filter fun t => f t = w).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hT_card : T.card = p - 3 := by
    have h1_ne_0 : (1 : ZMod p) ≠ 0 := one_ne_zero
    have hm1_ne_0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hm1_ne_1 : (-1 : ZMod p) ≠ 1 := fun h => by
      have : (2 : ZMod p) = 0 := by rw [← one_add_one_eq_two]; linear_combination -h
      exact h2_ne this
    have hT_eq : T = Finset.univ \ {0, 1, -1} := by
      ext t; simp [T]
    have h3 : ({(0 : ZMod p), 1, -1} : Finset (ZMod p)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact hm1_ne_1.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h1_ne_0.symm, hm1_ne_0.symm⟩
    rw [hT_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, h3]
  have hsum : ∑ w ∈ S, (T.filter fun t => f t = w).card = S.card * 4 := by
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  rw [hT_card, hsum] at hcount
  change S.card = (p - 3) / 4
  omega

end PaleyHelpers

/-- **Paley (1933) `(p, (p - 1) / 2, (p - 3) / 4)` Hadamard Symmetric Design & Type-I Hadamard
Orthogonality** for every prime `p ≥ 7` with `p % 4 = 3`. -/
theorem isSymmetricDesign_paleyDesignInc {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3) :
    IsSymmetricDesign (paleyDesignInc p) p ((p - 1) / 2) ((p - 3) / 4) ∧
      paleyHadamardMatrix p * (paleyHadamardMatrix p).transpose = ((p + 1 : ℕ) : ℤ) • 1 := by
  have hQ_card : ∀ b : ZMod p,
      (Finset.univ.filter fun x : ZMod p => paleyDesignInc p x b = true).card = (p - 1) / 2 := by
    intro b
    let e : ZMod p ≃ ZMod p := Equiv.subRight b
    have hbij : (Finset.univ.filter fun x : ZMod p => paleyDesignInc p x b = true).card =
        (Finset.univ.filter fun d : ZMod p => d ≠ 0 ∧ ∃ y : ZMod p, d = y * y).card := by
      refine Finset.card_bij (fun x _ => x - b) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, paleyDesignInc,
          decide_eq_true_eq] at hx ⊢
        exact ⟨sub_ne_zero.mpr hx.left, hx.right⟩
      · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        refine ⟨d + b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right d b⟩
        simp only [paleyDesignInc, decide_eq_true_eq, add_sub_cancel_right]
        exact ⟨fun h => hd.left (by linear_combination h), hd.right⟩
    rw [hbij]
    exact card_nonzero_squares_zmod (by omega)
  have hInter : ∀ b₁ b₂ : ZMod p, b₁ ≠ b₂ →
      (Finset.univ.filter fun x : ZMod p =>
        paleyDesignInc p x b₁ = true ∧ paleyDesignInc p x b₂ = true).card = (p - 3) / 4 := by
    have hbase : ∀ a : ZMod p, a ≠ 0 → (∃ y : ZMod p, a = y * y) →
        (Finset.univ.filter fun x : ZMod p =>
          paleyDesignInc p x a = true ∧ paleyDesignInc p x 0 = true).card = (p - 3) / 4 := by
      intro a ha ⟨r, hr⟩
      have hr0 : r ≠ 0 := fun h => by rw [h, mul_zero] at hr; exact ha hr
      have hbij : (Finset.univ.filter fun x : ZMod p =>
          paleyDesignInc p x a = true ∧ paleyDesignInc p x 0 = true).card =
          (Finset.univ.filter fun w : ZMod p =>
            (w ≠ 0 ∧ ∃ u : ZMod p, w = u * u) ∧
            (w - 1 ≠ 0 ∧ ∃ v : ZMod p, w - 1 = v * v)).card := by
        refine Finset.card_bij (fun x _ => x / a) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, paleyDesignInc,
            decide_eq_true_eq, sub_zero] at hx ⊢
          obtain ⟨⟨hxa, y₁, hy₁⟩, ⟨hx0, y₂, hy₂⟩⟩ := hx
          refine ⟨⟨div_ne_zero hx0 ha, y₂ / r, ?_⟩,
            ⟨by rw [div_sub_one ha]; exact div_ne_zero (sub_ne_zero.mpr hxa) ha, y₁ / r, ?_⟩⟩
          · rw [hy₂, hr]; field_simp [hr0]
          · rw [div_sub_one ha, hy₁, hr]; field_simp [hr0]
        · intro x₁ _ x₂ _ h; exact (div_left_inj₀ ha).mp h
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          obtain ⟨⟨hw0, u, hu⟩, ⟨hw1, v, hv⟩⟩ := hw
          refine ⟨w * a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_div_cancel_right₀ w ha⟩
          simp only [paleyDesignInc, decide_eq_true_eq, sub_zero]
          refine ⟨⟨fun h => hw1 (sub_eq_zero.mpr (mul_right_cancel₀ ha (by simpa using h))),
            v * r, ?_⟩, ⟨mul_ne_zero hw0 ha, u * r, ?_⟩⟩
          · calc w * a - a = (w - 1) * a := by ring
              _ = (v * v) * (r * r) := by rw [hv, hr]
              _ = (v * r) * (v * r) := by ring
          · calc w * a = (u * u) * (r * r) := by rw [hu, hr]
              _ = (u * r) * (u * r) := by ring
      rw [hbij]
      exact card_sq_and_sub_one_sq_zmod hp7 hp4
    intro b₁ b₂ hne
    have hshift : ∀ d₁ d₂ : ZMod p,
        (Finset.univ.filter fun x : ZMod p =>
          paleyDesignInc p x d₁ = true ∧ paleyDesignInc p x d₂ = true).card =
        (Finset.univ.filter fun x : ZMod p =>
          paleyDesignInc p x (d₁ - d₂) = true ∧ paleyDesignInc p x 0 = true).card := by
      intro d₁ d₂
      refine Finset.card_bij (fun x _ => x - d₂) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, paleyDesignInc,
          decide_eq_true_eq, sub_zero] at hx ⊢
        refine ⟨⟨fun h => hx.left.left (by linear_combination h), ?_⟩,
          ⟨sub_ne_zero.mpr hx.right.left, hx.right.right⟩⟩
        rw [show x - d₂ - (d₁ - d₂) = x - d₁ by ring]; exact hx.left.right
      · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, paleyDesignInc,
          decide_eq_true_eq, sub_zero] at hy
        refine ⟨y + d₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right y d₂⟩
        simp only [paleyDesignInc, decide_eq_true_eq, add_sub_cancel_right]
        refine ⟨⟨fun h => hy.left.left (by linear_combination h), ?_⟩,
          ⟨fun h => hy.right.left (by linear_combination h), hy.right.right⟩⟩
        rw [show y + d₂ - d₁ = y - (d₁ - d₂) by ring]; exact hy.left.right
    have hne_sub : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne
    by_cases hsq : ∃ y : ZMod p, b₁ - b₂ = y * y
    · rw [hshift b₁ b₂]; exact hbase (b₁ - b₂) hne_sub hsq
    · have hsq_neg : ∃ y : ZMod p, b₂ - b₁ = y * y := by
        rw [show b₂ - b₁ = -(b₁ - b₂) by ring]
        by_contra hnot
        exact hsq ((sq_or_neg_sq_zmod hp4 hne_sub).mpr hnot)
      have hcomm : (Finset.univ.filter fun x : ZMod p =>
          paleyDesignInc p x b₁ = true ∧ paleyDesignInc p x b₂ = true) =
          (Finset.univ.filter fun x : ZMod p =>
          paleyDesignInc p x b₂ = true ∧ paleyDesignInc p x b₁ = true) := by
        ext x; simp [and_comm]
      rw [hcomm, hshift b₂ b₁]
      exact hbase (b₂ - b₁) (sub_ne_zero.mpr hne.symm) hsq_neg
  have hD : IsSymmetricDesign (paleyDesignInc p) p ((p - 1) / 2) ((p - 3) / 4) :=
    { card_points := ZMod.card p
      card_blocks := ZMod.card p
      card_block := hQ_card
      card_inter := hInter }
  have hanti : ∀ x y : ZMod p, x ≠ y →
      (paleyDesignInc p x y = true ↔ paleyDesignInc p y x = false) := by
    intro x y hne
    simp only [paleyDesignInc, decide_eq_true_eq, decide_eq_false_iff_not, hne, hne.symm,
      ne_eq, not_false_eq_true, true_and]
    rw [show y - x = -(x - y) by ring]
    exact sq_or_neg_sq_zmod hp4 (sub_ne_zero.mpr hne)
  have hrow_card : ∀ x : ZMod p,
      (Finset.univ.filter fun y : ZMod p => paleyDesignInc p x y = true).card = (p - 1) / 2 := by
    have hlam_pos : 1 ≤ (p - 3) / 4 := by omega
    have hlt : (p - 3) / 4 < (p - 1) / 2 := by omega
    exact (hD.mul_pred_and_dual (by omega) hlam_pos hlt).right.right.card_block
  have hrow_inter : ∀ x₁ x₂ : ZMod p, x₁ ≠ x₂ →
      (Finset.univ.filter fun y : ZMod p =>
        paleyDesignInc p x₁ y = true ∧ paleyDesignInc p x₂ y = true).card = (p - 3) / 4 := by
    have hlam_pos : 1 ≤ (p - 3) / 4 := by omega
    have hlt : (p - 3) / 4 < (p - 1) / 2 := by omega
    exact (hD.mul_pred_and_dual (by omega) hlam_pos hlt).right.right.card_inter
  have hrow_sum (u : ZMod p) :
      (∑ z : ZMod p,
        (if u = z then (1 : ℤ) else if paleyDesignInc p u z = true then 1 else -1)) = 1 := by
    have hpart : ∀ z : ZMod p,
        (if u = z then (1 : ℤ) else if paleyDesignInc p u z = true then 1 else -1) =
          2 * (if u = z then (1 : ℤ) else 0) +
            2 * (if paleyDesignInc p u z = true then (1 : ℤ) else 0) - 1 := fun z => by
      by_cases huz : u = z
      · subst huz; simp [paleyDesignInc]
      · cases paleyDesignInc p u z <;> simp [huz]
    simp_rw [hpart, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ z : ZMod p, if u = z then (1 : ℤ) else 0) = 1 := by simp
    have h2 : (∑ z : ZMod p, if paleyDesignInc p u z = true then (1 : ℤ) else 0) =
        ((p - 1) / 2 : ℕ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hrow_card u]
    rw [h1, h2, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    omega
  refine ⟨hD, ?_⟩
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fintype.sum_option]
  cases r with
  | none =>
    cases c with
    | none =>
      simp [paleyHadamardMatrix, ZMod.card]; ring
    | some y =>
      simp only [paleyHadamardMatrix, Matrix.of_apply, reduceCtorEq, ↓reduceIte, mul_zero,
        one_mul, neg_mul]
      rw [Finset.sum_neg_distrib, hrow_sum y]; ring
  | some x =>
    cases c with
    | none =>
      simp only [paleyHadamardMatrix, Matrix.of_apply, reduceCtorEq, ↓reduceIte, mul_zero,
        mul_neg, mul_one]
      rw [Finset.sum_neg_distrib, hrow_sum x]; ring
    | some y =>
      by_cases hxy : x = y
      · subst hxy
        simp only [paleyHadamardMatrix, Matrix.of_apply, ↓reduceIte, mul_one]
        have h1 : ∀ z : ZMod p,
            (if x = z then (1 : ℤ) else if paleyDesignInc p x z = true then 1 else -1) *
            (if x = z then 1 else if paleyDesignInc p x z = true then 1 else -1) = 1 := fun z => by
          by_cases hxz : x = z
          · simp [hxz]
          · cases paleyDesignInc p x z <;> simp [hxz]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
        push_cast; ring
      · simp only [paleyHadamardMatrix, Matrix.of_apply, Option.some.injEq, hxy, ↓reduceIte,
          mul_zero, mul_one]
        -- Expand `s_x(z) * s_y(z)` via `s_x(z) = 2 * I_{x=z} + 2 * I_{P(x,z)} - 1`.
        let fx (z : ZMod p) : ℤ :=
          if x = z then 1 else if paleyDesignInc p x z = true then 1 else -1
        let fy (z : ZMod p) : ℤ :=
          if y = z then 1 else if paleyDesignInc p y z = true then 1 else -1
        have hfx (z : ZMod p) : fx z =
            2 * (if x = z then (1 : ℤ) else 0) +
              2 * (if paleyDesignInc p x z = true then (1 : ℤ) else 0) - 1 := by
          dsimp only [fx]
          by_cases h : x = z
          · subst h; simp [paleyDesignInc]
          · cases paleyDesignInc p x z <;> simp [h]
        have hfy (z : ZMod p) : fy z =
            2 * (if y = z then (1 : ℤ) else 0) +
              2 * (if paleyDesignInc p y z = true then (1 : ℤ) else 0) - 1 := by
          dsimp only [fy]
          by_cases h : y = z
          · subst h; simp [paleyDesignInc]
          · cases paleyDesignInc p y z <;> simp [h]
        have hprod (z : ZMod p) : fx z * fy z =
            4 * ((if x = z then (1 : ℤ) else 0) * (if y = z then 1 else 0)) +
            4 * ((if x = z then (1 : ℤ) else 0) * (if paleyDesignInc p y z = true then 1 else 0)) +
            4 * ((if paleyDesignInc p x z = true then (1 : ℤ) else 0) * (if y = z then 1 else 0)) +
            4 * ((if paleyDesignInc p x z = true then (1 : ℤ) else 0) *
              (if paleyDesignInc p y z = true then 1 else 0)) -
            2 * (if x = z then (1 : ℤ) else 0) - 2 * (if y = z then (1 : ℤ) else 0) -
            2 * (if paleyDesignInc p x z = true then (1 : ℤ) else 0) -
            2 * (if paleyDesignInc p y z = true then (1 : ℤ) else 0) + 1 := by
          rw [hfx z, hfy z]; ring
        change 1 + ∑ z : ZMod p, fx z * fy z = 0
        simp only [hprod, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hs0 : (∑ z : ZMod p,
            (if x = z then (1 : ℤ) else 0) * (if y = z then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun z _ => by
            by_cases hx : x = z
            · subst hx; simp [Ne.symm hxy]
            · simp [hx]
        have hs1 : (∑ z : ZMod p, (if x = z then (1 : ℤ) else 0) *
            (if paleyDesignInc p y z = true then 1 else 0)) =
            if paleyDesignInc p y x = true then 1 else 0 := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro z _ hzx; simp [Ne.symm hzx]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs2 : (∑ z : ZMod p, (if paleyDesignInc p x z = true then (1 : ℤ) else 0) *
            (if y = z then 1 else 0)) =
            if paleyDesignInc p x y = true then 1 else 0 := by
          rw [Finset.sum_eq_single y]
          · simp
          · intro z _ hzy; simp [Ne.symm hzy]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs12 : (if paleyDesignInc p y x = true then (1 : ℤ) else 0) +
            (if paleyDesignInc p x y = true then (1 : ℤ) else 0) = 1 := by
          cases hpxy : paleyDesignInc p x y
          · have hpyx : paleyDesignInc p y x = true := by
              by_contra h
              have hf : paleyDesignInc p y x = false := Bool.eq_false_iff.mpr h
              have := (hanti x y hxy).mpr hf
              rw [hpxy] at this; exact Bool.noConfusion this
            simp [hpyx]
          · have hpyx : paleyDesignInc p y x = false := (hanti x y hxy).mp hpxy
            simp [hpyx]
        have hs3 : (∑ z : ZMod p, (if paleyDesignInc p x z = true then (1 : ℤ) else 0) *
            (if paleyDesignInc p y z = true then 1 else 0)) = ((p - 3) / 4 : ℕ) := by
          have hrew : ∀ z : ZMod p, (if paleyDesignInc p x z = true then (1 : ℤ) else 0) *
              (if paleyDesignInc p y z = true then 1 else 0) =
              if paleyDesignInc p x z = true ∧ paleyDesignInc p y z = true then 1 else 0 :=
            fun z => by cases paleyDesignInc p x z <;> cases paleyDesignInc p y z <;> simp
          simp_rw [hrew]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hrow_inter x y hxy]
        have hrx : (∑ z : ZMod p, if paleyDesignInc p x z = true then (1 : ℤ) else 0) =
            ((p - 1) / 2 : ℕ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hrow_card x]
        have hry : (∑ z : ZMod p, if paleyDesignInc p y z = true then (1 : ℤ) else 0) =
            ((p - 1) / 2 : ℕ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hrow_card y]
        have hpx : (∑ z : ZMod p, if x = z then (1 : ℤ) else 0) = 1 := by simp
        have hpy : (∑ z : ZMod p, if y = z then (1 : ℤ) else 0) = 1 := by simp
        rw [hs0, hs1, hs2, hs3, hrx, hry, hpx, hpy, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one]
        omega

/-! ### 4. Fisher (1940), Majumdar (1953) nonuniform Fisher, & de Bruijn–Erdős (1948) `iff` -/

/-- General `(v, b, r, k, lam)` balanced incomplete block design (`BIBD`). -/
structure IsBIBD {P B : Type u} [Fintype P] [Fintype B]
    (inc : P → B → Bool) (v b r k lam : ℕ) : Prop where
  card_points : Fintype.card P = v
  card_blocks : Fintype.card B = b
  card_block : ∀ bl : B, (Finset.univ.filter fun p : P => inc p bl = true).card = k
  card_point : ∀ p : P, (Finset.univ.filter fun bl : B => inc p bl = true).card = r
  card_pair : ∀ p₁ p₂ : P, p₁ ≠ p₂ →
    (Finset.univ.filter fun bl : B => inc p₁ bl = true ∧ inc p₂ bl = true).card = lam

/-- **Majumdar's (1953) Nonuniform Fisher Theorem:** any injective family of nonempty subsets of
`κ` whose distinct members pairwise meet in `lam ≥ 1` points has size `|ι| ≤ |κ|`. -/
theorem majumdar_card_le_of_card_inter_eq {ι κ : Type u} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Finset κ) {lam : ℕ} (hlam : 1 ≤ lam) (hInj : Function.Injective A)
    (hNe : ∀ i : ι, (A i).Nonempty) (hInter : ∀ i j : ι, i ≠ j → (A i ∩ A j).card = lam) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  by_cases hle1 : Fintype.card ι ≤ 1
  · rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · omega
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
      have hκ : 1 ≤ Fintype.card κ :=
        Fintype.card_pos_iff.mpr ⟨(hNe i₀).choose⟩
      omega
  · -- `|ι| ≥ 2`, so every `(A i).card ≥ lam`.
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hge_lam : ∀ i : ι, lam ≤ (A i).card := by
      intro i
      obtain ⟨j, hij⟩ := exists_ne i
      calc lam = (A i ∩ A j).card := (hInter i j hij.symm).symm
        _ ≤ (A i).card := Finset.card_le_card Finset.inter_subset_left
    by_cases hex : ∃ i₀ : ι, (A i₀).card = lam
    · -- Case 1: some set `A i₀` has size `lam`; every other `A i` strictly contains `A i₀` with
      -- pairwise disjoint nonempty complements `A i \ A i₀ ⊆ univ \ A i₀`.
      obtain ⟨i₀, hi₀⟩ := hex
      have hsub : ∀ i : ι, A i₀ ⊆ A i := by
        intro i
        by_cases h : i = i₀
        · subst h; exact Finset.Subset.rfl
        · have hsub_inter : A i ∩ A i₀ ⊆ A i₀ := Finset.inter_subset_right
          have hcard_eq : (A i ∩ A i₀).card = (A i₀).card := by rw [hInter i i₀ h, hi₀]
          have heq : A i ∩ A i₀ = A i₀ := Finset.eq_of_subset_of_card_le hsub_inter hcard_eq.ge
          exact heq ▸ Finset.inter_subset_left
      have hne_sdiff : ∀ i : ι, i ≠ i₀ → (A i \ A i₀).Nonempty := by
        intro i hne
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hne (hInj (Finset.Subset.antisymm hemp (hsub i)))
      have hdisj : ∀ i j : ι, i ≠ j → i ≠ i₀ → j ≠ i₀ → Disjoint (A i \ A i₀) (A j \ A i₀) := by
        intro i j hij _ _
        refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
        have hxi' := Finset.mem_sdiff.mp hxi
        have hxj' := Finset.mem_sdiff.mp hxj
        have hsub_ij : A i₀ ⊆ A i ∩ A j := Finset.subset_inter (hsub i) (hsub j)
        have hcard_eq : (A i ∩ A j).card = (A i₀).card := by rw [hInter i j hij, hi₀]
        have heq : A i₀ = A i ∩ A j := Finset.eq_of_subset_of_card_le hsub_ij hcard_eq.le
        have hx_in : x ∈ A i₀ := heq ▸ Finset.mem_inter.mpr ⟨hxi'.left, hxj'.left⟩
        exact hxi'.right hx_in
      -- Pick one witness `f i ∈ A i \ A i₀` for each `i ∈ univ.erase i₀`.
      let S := Finset.univ.erase i₀
      have hpick : ∀ i ∈ S, ∃ x ∈ Finset.univ \ A i₀, x ∈ A i \ A i₀ := fun i hi => by
        obtain ⟨x, hx⟩ := hne_sdiff i (Finset.ne_of_mem_erase hi)
        exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).right⟩, hx⟩
      choose f hf_mem hf_in using hpick
      have hinj_f : Set.InjOn (fun i => if hi : i ∈ S then f i hi else (hNe i₀).choose) ↑S := by
        intro i hi j hj heq
        have hi' : i ∈ S := hi
        have hj' : j ∈ S := hj
        simp only [hi', hj', ↓reduceDIte] at heq
        by_contra hne
        have hdj := hdisj i j hne (Finset.ne_of_mem_erase hi') (Finset.ne_of_mem_erase hj')
        exact Finset.disjoint_left.mp hdj (hf_in i hi') (heq ▸ hf_in j hj')
      have hcard_le : S.card ≤ (Finset.univ \ A i₀).card := by
        refine Finset.card_le_card_of_injOn
          (fun i => if hi : i ∈ S then f i hi else (hNe i₀).choose) ?_ hinj_f
        intro i hi
        have hi' : i ∈ S := hi
        simp only [Finset.mem_coe, hi', ↓reduceDIte]
        exact hf_mem i hi'
      have hS_card : S.card = Fintype.card ι - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hU_card : (Finset.univ \ A i₀).card = Fintype.card κ - lam := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hi₀]
      omega
    · -- Case 2: `lam < (A i).card` for every `i`; incidence matrix `Mᵀ` is injective over `ℚ`.
      push Not at hex
      have hgt : ∀ i : ι, lam < (A i).card := fun i => lt_of_le_of_ne (hge_lam i) (Ne.symm (hex i))
      let M : Matrix ι κ ℚ := Matrix.of fun i x => if x ∈ A i then 1 else 0
      have hMMt : M * M.transpose = Matrix.of fun i j =>
          if i = j then ((A i).card : ℚ) else (lam : ℚ) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply]
        by_cases h : i = j
        · subst h
          have hsum : (∑ x : κ, (if x ∈ A i then (1 : ℚ) else 0) *
              (if x ∈ A i then 1 else 0)) = ((A i).card : ℚ) := by
            have h1 : ∀ x : κ, (if x ∈ A i then (1 : ℚ) else 0) * (if x ∈ A i then 1 else 0) =
                if x ∈ A i then 1 else 0 := fun x => by by_cases hx : x ∈ A i <;> simp [hx]
            simp_rw [h1]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1; congr 1; ext x; simp
          rw [hsum]; simp
        · have hsum : (∑ x : κ, (if x ∈ A i then (1 : ℚ) else 0) *
              (if x ∈ A j then 1 else 0)) = ((A i ∩ A j).card : ℚ) := by
            have h1 : ∀ x : κ, (if x ∈ A i then (1 : ℚ) else 0) * (if x ∈ A j then 1 else 0) =
                if x ∈ A i ∩ A j then 1 else 0 := fun x => by
              by_cases h1 : x ∈ A i <;> by_cases h2 : x ∈ A j <;> simp [h1, h2]
            simp_rw [h1]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1; congr 1; ext x; simp
          rw [hsum, hInter i j h]; simp [h]
      have hinj_lin : Function.Injective (Matrix.mulVecLin M.transpose) := by
        refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
        have hdot0 : dotProduct (M.transpose *ᵥ v) (M.transpose *ᵥ v) = 0 := by
          change M.transpose *ᵥ v = 0 at hv; rw [hv, dotProduct_zero]
        have hquad : dotProduct (M.transpose *ᵥ v) (M.transpose *ᵥ v) =
            (∑ i : ι, (((A i).card : ℚ) - (lam : ℚ)) * v i ^ 2) +
              (lam : ℚ) * (∑ i : ι, v i) ^ 2 := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
            Matrix.mulVec_mulVec, hMMt, dotProduct_comm]
          have h1 : ∀ i : ι, ((Matrix.of fun a b =>
              if a = b then ((A a).card : ℚ) else (lam : ℚ)) *ᵥ v) i =
              (((A i).card : ℚ) - (lam : ℚ)) * v i + (lam : ℚ) * ∑ j : ι, v j := fun i => by
            simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
            have hsplit : ∀ j : ι, (if i = j then ((A i).card : ℚ) else (lam : ℚ)) * v j =
                (if i = j then (((A i).card : ℚ) - (lam : ℚ)) * v j else 0) + (lam : ℚ) * v j :=
              fun j => by by_cases hij : i = j <;> simp [hij]; ring
            simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte, ← Finset.mul_sum]
          simp only [dotProduct, h1]
          have h2 : ∀ i : ι, v i * ((((A i).card : ℚ) - (lam : ℚ)) * v i +
              (lam : ℚ) * ∑ j : ι, v j) =
              (((A i).card : ℚ) - (lam : ℚ)) * v i ^ 2 +
              v i * ((lam : ℚ) * ∑ j : ι, v j) := fun i => by ring
          simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, sq]
          ring
        rw [hdot0] at hquad
        have hlam_nn : (0 : ℚ) ≤ (lam : ℚ) * (∑ i : ι, v i) ^ 2 :=
          mul_nonneg (Nat.cast_nonneg lam) (sq_nonneg _)
        have hterm_nn : ∀ i : ι, (0 : ℚ) ≤ (((A i).card : ℚ) - (lam : ℚ)) * v i ^ 2 := fun i =>
          mul_nonneg (by have : (lam : ℚ) < ((A i).card : ℚ) := Nat.cast_lt.mpr (hgt i); linarith)
            (sq_nonneg _)
        have hsum_zero : ∑ i : ι, (((A i).card : ℚ) - (lam : ℚ)) * v i ^ 2 = 0 := by
          have hnn : (0 : ℚ) ≤ ∑ i : ι, (((A i).card : ℚ) - (lam : ℚ)) * v i ^ 2 :=
            Finset.sum_nonneg fun i _ => hterm_nn i
          linarith
        ext i
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp hsum_zero i
          (Finset.mem_univ i)
        have hpos : (0 : ℚ) < ((A i).card : ℚ) - (lam : ℚ) := by
          have : (lam : ℚ) < ((A i).card : ℚ) := Nat.cast_lt.mpr (hgt i); linarith
        have hv2 : v i ^ 2 = 0 := (mul_eq_zero.mp hi0).resolve_left (ne_of_gt hpos)
        exact sq_eq_zero_iff.mp hv2
      have hfin := LinearMap.finrank_le_finrank_of_injective hinj_lin
      simpa only [Module.finrank_pi] using hfin

/-- **Fisher's (1940) BIBD Parameter Laws & Inequality `v ≤ b`.** -/
theorem IsBIBD.params_and_fisher_le {P B : Type u} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v b r k lam : ℕ} (hD : IsBIBD inc v b r k lam)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) (hkv : k < v) :
    v * r = b * k ∧ r * (k - 1) = lam * (v - 1) ∧ v ≤ b := by
  classical
  -- 1. `v * r = b * k` by double counting `(p, bl)`.
  have hvr : v * r = b * k := by
    have hL : ∑ p : P, (Finset.univ.filter fun bl : B => inc p bl = true).card = v * r := by
      simp_rw [hD.card_point, Finset.sum_const, Finset.card_univ, hD.card_points, smul_eq_mul]
    have hR : ∑ bl : B, (Finset.univ.filter fun p : P => inc p bl = true).card = b * k := by
      simp_rw [hD.card_block, Finset.sum_const, Finset.card_univ, hD.card_blocks, smul_eq_mul]
    rw [← hL, ← hR]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  -- 2. `r * (k - 1) = lam * (v - 1)` by double counting `(p, bl)` with `p ≠ p₀` on blocks of `p₀`.
  have hrk : r * (k - 1) = lam * (v - 1) := by
    obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp (by rw [hD.card_points]; omega : 0 < Fintype.card P)
    let Bp₀ := Finset.univ.filter fun bl : B => inc p₀ bl = true
    have hL : ∑ bl ∈ Bp₀, ((Finset.univ.filter fun p : P => inc p bl = true).erase p₀).card =
        r * (k - 1) := by
      calc ∑ bl ∈ Bp₀, ((Finset.univ.filter fun p : P => inc p bl = true).erase p₀).card
          = ∑ _bl ∈ Bp₀, (k - 1) := Finset.sum_congr rfl fun bl hbl => by
              have hmem : p₀ ∈ Finset.univ.filter fun p : P => inc p bl = true :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, (Finset.mem_filter.mp hbl).right⟩
              rw [Finset.card_erase_of_mem hmem, hD.card_block bl]
        _ = r * (k - 1) := by rw [Finset.sum_const, hD.card_point p₀, smul_eq_mul]
    have hR : ∑ p ∈ Finset.univ.erase p₀,
        (Finset.univ.filter fun bl : B => inc p₀ bl = true ∧ inc p bl = true).card =
        lam * (v - 1) := by
      calc ∑ p ∈ Finset.univ.erase p₀,
              (Finset.univ.filter fun bl : B => inc p₀ bl = true ∧ inc p bl = true).card
          = ∑ _p ∈ Finset.univ.erase p₀, lam := Finset.sum_congr rfl fun p hp =>
              hD.card_pair p₀ p (Finset.ne_of_mem_erase hp).symm
        _ = (v - 1) * lam := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p₀),
                Finset.card_univ, hD.card_points, smul_eq_mul]
        _ = lam * (v - 1) := mul_comm _ _
    rw [← hL, ← hR]
    have hstepL : ∀ bl ∈ Bp₀,
        ((Finset.univ.filter fun p : P => inc p bl = true).erase p₀).card =
        ∑ p ∈ Finset.univ.erase p₀, if inc p bl = true then 1 else 0 := fun bl _ => by
      have heq : (Finset.univ.filter fun p : P => inc p bl = true).erase p₀ =
          (Finset.univ.erase p₀).filter fun p : P => inc p bl = true := by
        ext p; simp [and_comm]
      rw [heq, Finset.card_filter]
    rw [Finset.sum_congr rfl hstepL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun bl _ => ?_
    by_cases h1 : inc p₀ bl = true
    · by_cases h2 : inc p bl = true <;> simp [h1, h2]
    · simp [h1]
  -- 3. `v ≤ b` by Majumdar's theorem on point-pencils `A p := {bl | inc p bl = true}`.
  have hr_pos : 1 ≤ r := by
    by_contra h0; have : r = 0 := by omega
    rw [this, zero_mul] at hrk
    have : 0 < lam * (v - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hvb : v ≤ b := by
    let A : P → Finset B := fun p => Finset.univ.filter fun bl : B => inc p bl = true
    have hNe : ∀ p : P, (A p).Nonempty := fun p =>
      Finset.card_pos.mp (by rw [hD.card_point p]; omega)
    have hInter : ∀ p₁ p₂ : P, p₁ ≠ p₂ → (A p₁ ∩ A p₂).card = lam := fun p₁ p₂ hne => by
      have heq : A p₁ ∩ A p₂ =
          Finset.univ.filter fun bl : B => inc p₁ bl = true ∧ inc p₂ bl = true := by
        ext bl; simp [A]
      rw [heq]; exact hD.card_pair p₁ p₂ hne
    have hInj : Function.Injective A := by
      intro p₁ p₂ heq
      by_contra hne
      have hrlam : r = lam := by
        calc r = (A p₁).card := (hD.card_point p₁).symm
          _ = (A p₁ ∩ A p₂).card := by rw [heq, Finset.inter_self]
          _ = lam := hInter p₁ p₂ hne
      rw [hrlam] at hrk
      have hkv_eq : k - 1 = v - 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < lam) hrk
      have hk1 : 1 ≤ k := by
        by_contra hk0; have : k = 0 := by omega
        rw [this, mul_zero] at hvr
        have : 0 < v * r := Nat.mul_pos (by omega) (by omega)
        omega
      omega
    have hmaj := majumdar_card_le_of_card_inter_eq A hlam hInj hNe hInter
    rwa [hD.card_points, hD.card_blocks] at hmaj
  exact ⟨hvr, hrk, hvb⟩

/-- Nondegenerate finite linear space on `P`: every line has `2 ≤ |ℓ| < |P|`, and every two
distinct points lie on a unique line in `L`. -/
structure IsFiniteLinearSpace {P : Type u} [Fintype P] [DecidableEq P]
    (L : Finset (Finset P)) : Prop where
  two_le_card : ∀ ℓ ∈ L, 2 ≤ ℓ.card
  card_lt_univ : ∀ ℓ ∈ L, ℓ.card < Fintype.card P
  existsUnique_line : ∀ p q : P, p ≠ q → ∃! ℓ : Finset P, ℓ ∈ L ∧ p ∈ ℓ ∧ q ∈ ℓ

/-- A near-pencil on `P` (`|P| ≥ 3`): one line `univ \ {p₀}` of size `|P| - 1` together with the
`|P| - 1` two-point lines `{p₀, q}` (`q ≠ p₀`). -/
@[expose] def IsNearPencil {P : Type u} [Fintype P] [DecidableEq P]
    (L : Finset (Finset P)) : Prop :=
  3 ≤ Fintype.card P ∧ ∃ p₀ : P,
    L = insert (Finset.univ.erase p₀)
      ((Finset.univ.erase p₀).image fun q => ({p₀, q} : Finset P))

/-- A nondegenerate projective-plane linear space of order `n ≥ 2` on `P`. -/
@[expose] def IsProjectivePlaneSpace {P : Type u} [Fintype P] [DecidableEq P]
    (L : Finset (Finset P)) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ Fintype.card P = n ^ 2 + n + 1 ∧ L.card = n ^ 2 + n + 1 ∧
    (∀ ℓ ∈ L, ℓ.card = n + 1) ∧
    ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → (ℓ₁ ∩ ℓ₂).card = 1

section LinearSpaceHelpers

private theorem card_inter_le_one_of_linearSpace {P : Type u} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hL : IsFiniteLinearSpace L)
    {ℓ₁ ℓ₂ : Finset P} (h1 : ℓ₁ ∈ L) (h2 : ℓ₂ ∈ L) (hne : ℓ₁ ≠ ℓ₂) :
    (ℓ₁ ∩ ℓ₂).card ≤ 1 := by
  by_contra hgt
  have h2card : 1 < (ℓ₁ ∩ ℓ₂).card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2card
  obtain ⟨hp1, hp2⟩ := Finset.mem_inter.mp hp
  obtain ⟨hq1, hq2⟩ := Finset.mem_inter.mp hq
  obtain ⟨_, _, huniq⟩ := hL.existsUnique_line p q hpq
  exact hne ((huniq ℓ₁ ⟨h1, hp1, hq1⟩).trans (huniq ℓ₂ ⟨h2, hp2, hq2⟩).symm)

private theorem line_card_le_pointDeg {P : Type u} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hL : IsFiniteLinearSpace L)
    {p : P} {ℓ : Finset P} (hℓ : ℓ ∈ L) (hp : p ∉ ℓ) :
    ℓ.card ≤ (L.filter fun ℓ' => p ∈ ℓ').card := by
  classical
  have hline : ∀ q ∈ ℓ, ∃ ℓ' ∈ L.filter (fun ℓ' => p ∈ ℓ'), q ∈ ℓ' := fun q hq => by
    have hpq : p ≠ q := fun h => hp (h ▸ hq)
    obtain ⟨ℓ', ⟨hℓ'L, hp', hq'⟩, _⟩ := hL.existsUnique_line p q hpq
    exact ⟨ℓ', Finset.mem_filter.mpr ⟨hℓ'L, hp'⟩, hq'⟩
  choose f hf_mem hf_q using hline
  refine Finset.card_le_card_of_injOn (fun q => if hq : q ∈ ℓ then f q hq else ℓ) ?_ ?_
  · intro q hq
    have hq' : q ∈ ℓ := hq
    simp only [Finset.mem_coe, hq', ↓reduceDIte]
    exact hf_mem q hq'
  · intro q₁ hq₁ q₂ hq₂ heq
    have h1 : q₁ ∈ ℓ := hq₁
    have h2 : q₂ ∈ ℓ := hq₂
    simp only [h1, h2, ↓reduceDIte] at heq
    by_contra hne
    have hℓ'L : f q₁ h1 ∈ L := (Finset.mem_filter.mp (hf_mem q₁ h1)).left
    have hp' : p ∈ f q₁ h1 := (Finset.mem_filter.mp (hf_mem q₁ h1)).right
    have hq2' : q₂ ∈ f q₁ h1 := heq ▸ hf_q q₂ h2
    obtain ⟨_, _, huniq⟩ := hL.existsUnique_line q₁ q₂ hne
    have hfeq : f q₁ h1 = ℓ := (huniq _ ⟨hℓ'L, hf_q q₁ h1, hq2'⟩).trans
      (huniq _ ⟨hℓ, h1, h2⟩).symm
    exact hp (hfeq ▸ hp')

private theorem exists_line_notMem {P : Type u} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hP : 2 ≤ Fintype.card P) (hL : IsFiniteLinearSpace L) (p : P) :
    ∃ ℓ ∈ L, p ∉ ℓ := by
  have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q, hqp⟩ := exists_ne p
  obtain ⟨ℓ₁, ⟨hℓ₁L, hp1, hq1⟩, _⟩ := hL.existsUnique_line p q hqp.symm
  have hlt : ℓ₁.card < (Finset.univ : Finset P).card := by
    rw [Finset.card_univ]; exact hL.card_lt_univ ℓ₁ hℓ₁L
  obtain ⟨r, _, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hqr : q ≠ r := fun h => hr_not (h ▸ hq1)
  obtain ⟨ℓ₂, ⟨hℓ₂L, hq2, hr2⟩, huniq⟩ := hL.existsUnique_line q r hqr
  refine ⟨ℓ₂, hℓ₂L, fun hp2 => ?_⟩
  obtain ⟨_, _, huniq_pq⟩ := hL.existsUnique_line p q hqp.symm
  have h12 : ℓ₂ = ℓ₁ := (huniq_pq ℓ₂ ⟨hℓ₂L, hp2, hq2⟩).trans (huniq_pq ℓ₁ ⟨hℓ₁L, hp1, hq1⟩).symm
  exact hr_not (h12 ▸ hr2)

private theorem sum_card_sub_one_eq_card_sub_one {P : Type u} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hL : IsFiniteLinearSpace L) (p : P) :
    ∑ ℓ ∈ L.filter (fun ℓ => p ∈ ℓ), (ℓ.card - 1) = Fintype.card P - 1 := by
  have hdisj : Set.PairwiseDisjoint (↑(L.filter fun ℓ => p ∈ ℓ) : Set (Finset P))
      (fun ℓ => ℓ.erase p) := by
    intro ℓ₁ h1 ℓ₂ h2 hne
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq1
    obtain ⟨_, _, huniq⟩ := hL.existsUnique_line p q hqp.symm
    exact hne ((huniq ℓ₁ ⟨h1'.left, h1'.right, Finset.mem_of_mem_erase hq1⟩).trans
      (huniq ℓ₂ ⟨h2'.left, h2'.right, Finset.mem_of_mem_erase hq2⟩).symm)
  have hbiUnion : (L.filter fun ℓ => p ∈ ℓ).biUnion (fun ℓ => ℓ.erase p) = Finset.univ.erase p := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨_, _, hqp, _⟩; exact hqp
    · intro hqp
      obtain ⟨ℓ, ⟨hℓL, hpℓ, hqℓ⟩, _⟩ := hL.existsUnique_line p q hqp.symm
      exact ⟨ℓ, ⟨hℓL, hpℓ⟩, hqp, hqℓ⟩
  have hcard := Finset.card_biUnion hdisj
  rw [hbiUnion, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hℓ).right]

end LinearSpaceHelpers

/-- **de Bruijn–Erdős (1948) Finite Linear Space Theorem with Complete Equality `iff`:**
every finite linear space on `|P| ≥ 2` satisfies `|P| ≤ |L|`, with equality `|L| = |P|` iff `L`
is either a near-pencil or a nondegenerate finite projective plane (mutually exclusive). -/
theorem de_bruijn_erdos_le_and_eq_iff {P : Type u} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hP : 2 ≤ Fintype.card P) (hL : IsFiniteLinearSpace L) :
    Fintype.card P ≤ L.card ∧
      ¬ (IsNearPencil L ∧ IsProjectivePlaneSpace L) ∧
      (L.card = Fintype.card P ↔ IsNearPencil L ∨ IsProjectivePlaneSpace L) := by
  classical
  -- 1. Inequality `|P| ≤ |L|` via Majumdar on point-pencils `A p := L.filter (p ∈ ·)` (`lam = 1`).
  have hle : Fintype.card P ≤ L.card := by
    let A : P → Finset (Finset P) := fun p => (L.filter fun ℓ => p ∈ ℓ)
    -- Embed into `Subtype (· ∈ L)` so `Fintype.card κ = L.card`.
    let A' : P → Finset {ℓ : Finset P // ℓ ∈ L} := fun p =>
      Finset.univ.filter fun ℓ => p ∈ ℓ.val
    have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hNe : ∀ p : P, (A' p).Nonempty := fun p => by
      obtain ⟨q, hqp⟩ := exists_ne p
      obtain ⟨ℓ, ⟨hℓL, hp, _⟩, _⟩ := hL.existsUnique_line p q hqp.symm
      exact ⟨⟨ℓ, hℓL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    have hInter : ∀ p q : P, p ≠ q → (A' p ∩ A' q).card = 1 := fun p q hpq => by
      obtain ⟨ℓ₀, ⟨hℓ₀L, hp₀, hq₀⟩, huniq⟩ := hL.existsUnique_line p q hpq
      have hset : A' p ∩ A' q = {⟨ℓ₀, hℓ₀L⟩} := by
        ext ⟨ℓ, hℓL⟩
        simp only [A', Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Subtype.mk.injEq]
        exact ⟨fun ⟨hp, hq⟩ => huniq ℓ ⟨hℓL, hp, hq⟩, fun h => h ▸ ⟨hp₀, hq₀⟩⟩
      rw [hset, Finset.card_singleton]
    have hInj : Function.Injective A' := by
      intro p q heq
      by_contra hpq
      obtain ⟨ℓ₀, ⟨hℓ₀L, hp₀, hq₀⟩, _⟩ := hL.existsUnique_line p q hpq
      -- Every line through `p` also passes through `q`, so `ℓ₀` is the ONLY line through `p`,
      -- forcing every `r ≠ p` to lie on `ℓ₀`, contradicting `ℓ₀.card < |P|`.
      have hall : ∀ r : P, r ∈ ℓ₀ := by
        intro r
        by_cases hrp : r = p
        · exact hrp ▸ hp₀
        · obtain ⟨ℓ, ⟨hℓL, hpℓ, hrℓ⟩, _⟩ := hL.existsUnique_line p r (Ne.symm hrp)
          have hmem_p : (⟨ℓ, hℓL⟩ : {ℓ // ℓ ∈ L}) ∈ A' p :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpℓ⟩
          have hmem_q : (⟨ℓ, hℓL⟩ : {ℓ // ℓ ∈ L}) ∈ A' q := heq ▸ hmem_p
          have hqℓ : q ∈ ℓ := (Finset.mem_filter.mp hmem_q).right
          obtain ⟨_, _, huniq⟩ := hL.existsUnique_line p q hpq
          have hℓ_eq : ℓ = ℓ₀ := (huniq ℓ ⟨hℓL, hpℓ, hqℓ⟩).trans
            (huniq ℓ₀ ⟨hℓ₀L, hp₀, hq₀⟩).symm
          exact hℓ_eq ▸ hrℓ
      have hcard_eq : ℓ₀.card = Fintype.card P := by
        have : ℓ₀ = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ]
      exact (lt_irrefl _) (hcard_eq ▸ hL.card_lt_univ ℓ₀ hℓ₀L)
    have hmaj := majumdar_card_le_of_card_inter_eq A' le_rfl hInj hNe hInter
    simpa only [Fintype.card_coe] using hmaj
  -- 2. Mutual exclusivity of `IsNearPencil L` and `IsProjectivePlaneSpace L`.
  have hexcl : ¬ (IsNearPencil L ∧ IsProjectivePlaneSpace L) := by
    rintro ⟨⟨hP3, p₀, hNP⟩, ⟨n, hn2, _, _, hcard_n, _⟩⟩
    have hne : (Finset.univ.erase p₀).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ]; omega)
    obtain ⟨q, hq⟩ := hne
    have hqp : q ≠ p₀ := Finset.ne_of_mem_erase hq
    have hmem2 : ({p₀, q} : Finset P) ∈ L := by
      rw [hNP]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    have h2 : ({p₀, q} : Finset P).card = 2 := Finset.card_pair hqp.symm
    have h3 := hcard_n {p₀, q} hmem2
    omega
  -- 3. Equality characterization `L.card = |P| ↔ IsNearPencil L ∨ IsProjectivePlaneSpace L`.
  refine ⟨hle, hexcl, ⟨fun hEq => ?_, ?_⟩⟩
  · -- Conway's proof of equality.
    set v : ℕ := Fintype.card P
    let r : P → ℕ := fun p => (L.filter fun ℓ => p ∈ ℓ).card
    have hr_lt : ∀ p : P, r p < v := fun p => by
      obtain ⟨ℓ, hℓL, hp_not⟩ := exists_line_notMem hP hL p
      have hsub : L.filter (fun ℓ' => p ∈ ℓ') ⊆ L.erase ℓ := fun ℓ' hℓ' => by
        have h1 := Finset.mem_filter.mp hℓ'
        exact Finset.mem_erase.mpr ⟨fun h => hp_not (h ▸ h1.right), h1.left⟩
      calc r p ≤ (L.erase ℓ).card := Finset.card_le_card hsub
        _ = L.card - 1 := Finset.card_erase_of_mem hℓL
        _ < v := by omega
    -- Non-incident pairs `NI := {(p, ℓ) ∈ univ ×ˢ L | p ∉ ℓ}` satisfy `(v - |ℓ|)⁻¹ ≤ (v - r p)⁻¹`.
    have hconway_eq : ∀ p : P, ∀ ℓ ∈ L, p ∉ ℓ → ℓ.card = r p := by
      let NI := (Finset.univ ×ˢ L).filter fun x : P × Finset P => x.fst ∉ x.snd
      have hle_term : ∀ x ∈ NI,
          ((v - x.snd.card : ℕ) : ℚ)⁻¹ ≤ ((v - r x.fst : ℕ) : ℚ)⁻¹ := fun x hx => by
        have hx' := Finset.mem_filter.mp hx
        have hℓL : x.snd ∈ L := (Finset.mem_product.mp hx'.left).right
        have hnot : x.fst ∉ x.snd := hx'.right
        have hle_deg : x.snd.card ≤ r x.fst := line_card_le_pointDeg hL hℓL hnot
        have hpos_r : (0 : ℚ) < ((v - r x.fst : ℕ) : ℚ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hr_lt x.fst))
        have hle_sub : ((v - r x.fst : ℕ) : ℚ) ≤ ((v - x.snd.card : ℕ) : ℚ) :=
          Nat.cast_le.mpr (Nat.sub_le_sub_left hle_deg v)
        exact inv_anti₀ hpos_r hle_sub
      have hsumL : ∑ x ∈ NI, ((v - x.snd.card : ℕ) : ℚ)⁻¹ = (v : ℚ) := by
        have hsplit : ∑ x ∈ NI, ((v - x.snd.card : ℕ) : ℚ)⁻¹ =
            ∑ ℓ ∈ L, ∑ _p ∈ Finset.univ \ ℓ, ((v - ℓ.card : ℕ) : ℚ)⁻¹ := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun x _ => ⟨x.snd, x.fst⟩) ?_ ?_ ?_ ?_
          · intro x hx
            have hx' := Finset.mem_filter.mp hx
            have hℓL := (Finset.mem_product.mp hx'.left).right
            exact Finset.mem_sigma.mpr ⟨hℓL, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx'.right⟩⟩
          · intro x₁ _ x₂ _ h
            exact Prod.ext (by simpa using congrArg Sigma.snd h) (congrArg Sigma.fst h)
          · intro ⟨ℓ, p⟩ h
            obtain ⟨hℓL, hp⟩ := Finset.mem_sigma.mp h
            exact ⟨(p, ℓ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hℓL⟩,
              (Finset.mem_sdiff.mp hp).right⟩, rfl⟩
          · intro _ _; rfl
        rw [hsplit]
        calc ∑ ℓ ∈ L, ∑ _p ∈ Finset.univ \ ℓ, ((v - ℓ.card : ℕ) : ℚ)⁻¹
            = ∑ _ℓ ∈ L, (1 : ℚ) := Finset.sum_congr rfl fun ℓ hℓ => by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff, Finset.inter_univ,
                  Finset.card_univ]
                have hne : ((v - ℓ.card : ℕ) : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (hL.card_lt_univ ℓ hℓ))
                exact mul_inv_cancel₀ hne
          _ = (v : ℚ) := by rw [Finset.sum_const, hEq, nsmul_eq_mul, mul_one]
      have hsumR : ∑ x ∈ NI, ((v - r x.fst : ℕ) : ℚ)⁻¹ = (v : ℚ) := by
        have hsplit : ∑ x ∈ NI, ((v - r x.fst : ℕ) : ℚ)⁻¹ =
            ∑ p : P, ∑ _ℓ ∈ L.filter (fun ℓ => p ∉ ℓ), ((v - r p : ℕ) : ℚ)⁻¹ := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun x _ => ⟨x.fst, x.snd⟩) ?_ ?_ ?_ ?_
          · intro x hx
            have hx' := Finset.mem_filter.mp hx
            have hℓL := (Finset.mem_product.mp hx'.left).right
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨hℓL, hx'.right⟩⟩
          · intro x₁ _ x₂ _ h
            exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
          · intro ⟨p, ℓ⟩ h
            obtain ⟨_, hℓ⟩ := Finset.mem_sigma.mp h
            obtain ⟨hℓL, hp⟩ := Finset.mem_filter.mp hℓ
            exact ⟨(p, ℓ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hℓL⟩,
              hp⟩, rfl⟩
          · intro _ _; rfl
        rw [hsplit]
        calc ∑ p : P, ∑ _ℓ ∈ L.filter (fun ℓ => p ∉ ℓ), ((v - r p : ℕ) : ℚ)⁻¹
            = ∑ _p : P, (1 : ℚ) := Finset.sum_congr rfl fun p _ => by
                have hc : (L.filter fun ℓ => p ∉ ℓ).card = v - r p := by
                  have hpart := Finset.card_filter_add_card_filter_not
                    (s := L) (p := fun ℓ => p ∈ ℓ)
                  dsimp only [r]; omega
                rw [Finset.sum_const, nsmul_eq_mul, hc]
                have hne : ((v - r p : ℕ) : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (hr_lt p))
                exact mul_inv_cancel₀ hne
          _ = (v : ℚ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hdiff_zero : ∑ x ∈ NI,
          (((v - r x.fst : ℕ) : ℚ)⁻¹ - ((v - x.snd.card : ℕ) : ℚ)⁻¹) = 0 := by
        rw [Finset.sum_sub_distrib, hsumR, hsumL, sub_self]
      intro p ℓ hℓL hp_not
      have hx_mem : (p, ℓ) ∈ NI :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ p, hℓL⟩, hp_not⟩
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
        sub_nonneg.mpr (hle_term x hx)).mp hdiff_zero (p, ℓ) hx_mem
      have hinv_eq : ((v - r p : ℕ) : ℚ)⁻¹ = ((v - ℓ.card : ℕ) : ℚ)⁻¹ := sub_eq_zero.mp hx0
      have hsub_eq : v - r p = v - ℓ.card := Nat.cast_injective (inv_injective hinv_eq)
      have h1 := hr_lt p
      have h2 := hL.card_lt_univ ℓ hℓL
      omega
    -- Pick a line `ℓ_max ∈ L` of maximum size `k_max`.
    have hL_ne : L.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨ℓ_max, hℓ_maxL, hmax⟩ := L.exists_max_image Finset.card hL_ne
    set k_max : ℕ := ℓ_max.card
    by_cases hunif : ∀ ℓ ∈ L, ℓ.card = k_max
    · -- Uniform branch: every line has size `k_max`, every point has degree `r p = k_max`.
      have hr_all : ∀ p : P, r p = k_max := fun p => by
        obtain ⟨ℓ, hℓL, hp_not⟩ := exists_line_notMem hP hL p
        exact (hconway_eq p ℓ hℓL hp_not).symm.trans (hunif ℓ hℓL)
      obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card P)
      have hsum_deg := sum_card_sub_one_eq_card_sub_one hL p₀
      have hv_eq_quad : v - 1 = k_max * (k_max - 1) := by
        have h1 : ∑ ℓ ∈ L.filter (fun ℓ => p₀ ∈ ℓ), (ℓ.card - 1) = k_max * (k_max - 1) := by
          calc ∑ ℓ ∈ L.filter (fun ℓ => p₀ ∈ ℓ), (ℓ.card - 1)
              = ∑ _ℓ ∈ L.filter (fun ℓ => p₀ ∈ ℓ), (k_max - 1) :=
                Finset.sum_congr rfl fun ℓ hℓ => by rw [hunif ℓ (Finset.mem_filter.mp hℓ).left]
            _ = r p₀ * (k_max - 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ = k_max * (k_max - 1) := by rw [hr_all p₀]
        exact hsum_deg.symm.trans h1
      have hk2 : 2 ≤ k_max := hL.two_le_card ℓ_max hℓ_maxL
      set n : ℕ := k_max - 1
      have hk_eq : k_max = n + 1 := by omega
      have hv_n : v = n ^ 2 + n + 1 := by
        have hmul : v - 1 = (n + 1) * n := by rwa [hk_eq] at hv_eq_quad
        have hv1 : v = (v - 1) + 1 := by omega
        rw [hv1, hmul]; ring
      rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ n) with hn1 | hn2
      · -- `n = 1`, `v = 3`, `k_max = 2`: triangle is a near-pencil!
        left
        have hv3 : Fintype.card P = 3 := by
          change v = 3; rw [hv_n, ← hn1]; decide
        have hk2' : k_max = 2 := by omega
        refine ⟨by omega, p₀, ?_⟩
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro ℓ hℓL
          have hℓ2 : ℓ.card = 2 := (hunif ℓ hℓL).trans hk2'
          by_cases hp0 : p₀ ∈ ℓ
          · apply Finset.mem_insert_of_mem
            have her : (ℓ.erase p₀).card = 1 := by rw [Finset.card_erase_of_mem hp0, hℓ2]
            obtain ⟨q, hq⟩ := Finset.card_eq_one.mp her
            have hq_mem : q ∈ ℓ.erase p₀ := hq ▸ Finset.mem_singleton_self q
            have hqp : q ≠ p₀ := Finset.ne_of_mem_erase hq_mem
            refine Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩, ?_⟩
            ext x
            have : x ∈ ℓ ↔ x = p₀ ∨ x ∈ ℓ.erase p₀ := by
              by_cases hx : x = p₀ <;> simp [hx, hp0]
            rw [this, hq]; simp
          · have hsub : ℓ ⊆ Finset.univ.erase p₀ := fun x hx =>
              Finset.mem_erase.mpr ⟨fun h => hp0 (h ▸ hx), Finset.mem_univ x⟩
            have hce : (Finset.univ.erase p₀).card = 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, hv3]
            have heq_l : ℓ = Finset.univ.erase p₀ :=
              Finset.eq_of_subset_of_card_le hsub (by rw [hce, hℓ2])
            rw [heq_l]; exact Finset.mem_insert_self _ _
        · have hnot : Finset.univ.erase p₀ ∉
              (Finset.univ.erase p₀).image fun q => ({p₀, q} : Finset P) := by
            intro hm
            obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hm
            have : p₀ ∈ Finset.univ.erase p₀ := hq ▸ Finset.mem_insert_self p₀ {q}
            exact (Finset.mem_erase.mp this).left rfl
          have hinj_img : Set.InjOn (fun q => ({p₀, q} : Finset P)) ↑(Finset.univ.erase p₀) := by
            intro q₁ hq₁ q₂ _ heq
            dsimp only at heq
            have h1 : q₁ ≠ p₀ := Finset.ne_of_mem_erase hq₁
            have hmem : q₁ ∈ ({p₀, q₂} : Finset P) := heq ▸ Finset.mem_insert_of_mem
              (Finset.mem_singleton_self q₁)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            exact hmem.resolve_left h1
          rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj_img,
            Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, hEq]
          omega
      · -- `n ≥ 2`: every two distinct lines intersect in `1` point → `IsProjectivePlaneSpace L`.
        right
        refine ⟨n, by omega, hv_n, by rw [hEq, hv_n], fun ℓ hℓ => (hunif ℓ hℓ).trans hk_eq, ?_⟩
        intro ℓ₁ h1 ℓ₂ h2 hne
        have hle1 := card_inter_le_one_of_linearSpace hL h1 h2 hne
        have hge1 : 1 ≤ (ℓ₁ ∩ ℓ₂).card := by
          by_contra h0
          have hemp : ℓ₁ ∩ ℓ₂ = ∅ := Finset.card_eq_zero.mp (by omega)
          have hℓ1_pos : 0 < ℓ₁.card := by have := hL.two_le_card ℓ₁ h1; omega
          obtain ⟨p, hp1⟩ := Finset.card_pos.mp hℓ1_pos
          have hp2 : p ∉ ℓ₂ := fun hp2 => by
            have : p ∈ ℓ₁ ∩ ℓ₂ := Finset.mem_inter.mpr ⟨hp1, hp2⟩
            rw [hemp] at this; exact Finset.notMem_empty p this
          -- `ℓ₁` plus the `k_max` distinct lines from `p` to `ℓ₂` give `r p ≥ k_max + 1`.
          have hlines : ∀ q ∈ ℓ₂, ∃ ℓ' ∈ (L.filter fun ℓ => p ∈ ℓ).erase ℓ₁, q ∈ ℓ' := by
            intro q hq2
            have hpq : p ≠ q := fun h => hp2 (h ▸ hq2)
            obtain ⟨ℓ', ⟨hℓ'L, hp', hq'⟩, _⟩ := hL.existsUnique_line p q hpq
            have hne1 : ℓ' ≠ ℓ₁ := fun h => by
              have : q ∈ ℓ₁ ∩ ℓ₂ := Finset.mem_inter.mpr ⟨h ▸ hq', hq2⟩
              rw [hemp] at this; exact Finset.notMem_empty q this
            exact ⟨ℓ', Finset.mem_erase.mpr ⟨hne1, Finset.mem_filter.mpr ⟨hℓ'L, hp'⟩⟩, hq'⟩
          choose f hf_mem hf_q using hlines
          have hcard_le : ℓ₂.card ≤ ((L.filter fun ℓ => p ∈ ℓ).erase ℓ₁).card := by
            refine Finset.card_le_card_of_injOn (fun q => if hq : q ∈ ℓ₂ then f q hq else ℓ₂) ?_ ?_
            · intro q hq; have hq' : q ∈ ℓ₂ := hq
              simp only [Finset.mem_coe, hq', ↓reduceDIte]; exact hf_mem q hq'
            · intro q₁ hq₁ q₂ hq₂ heq
              have h1' : q₁ ∈ ℓ₂ := hq₁; have h2' : q₂ ∈ ℓ₂ := hq₂
              simp only [h1', h2', ↓reduceDIte] at heq
              by_contra hqne
              have hℓ'L : f q₁ h1' ∈ L :=
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hf_mem q₁ h1'))).left
              have hp' : p ∈ f q₁ h1' :=
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hf_mem q₁ h1'))).right
              obtain ⟨_, _, huniq⟩ := hL.existsUnique_line q₁ q₂ hqne
              have hfeq : f q₁ h1' = ℓ₂ :=
                (huniq _ ⟨hℓ'L, hf_q q₁ h1', heq ▸ hf_q q₂ h2'⟩).trans (huniq _ ⟨h2, h1', h2'⟩).symm
              exact hp2 (hfeq ▸ hp')
          have hmem1 : ℓ₁ ∈ L.filter (fun ℓ => p ∈ ℓ) := Finset.mem_filter.mpr ⟨h1, hp1⟩
          rw [Finset.card_erase_of_mem hmem1, hunif ℓ₂ h2] at hcard_le
          have hrp := hr_all p
          dsimp only [r] at hrp
          omega
        omega
    · -- Non-uniform branch: `∃ ℓ' ∈ L, ℓ'.card < k_max` forces `|P \ ℓ_max| = 1`.
      push Not at hunif
      obtain ⟨ℓ', hℓ'L, hne_k⟩ := hunif
      have hlt_k : ℓ'.card < k_max := lt_of_le_of_ne (hmax ℓ' hℓ'L) hne_k
      have hk3 : 3 ≤ k_max := by have := hL.two_le_card ℓ' hℓ'L; omega
      have hcard_sdiff : (Finset.univ \ ℓ_max).card = 1 := by
        have hpos : 1 ≤ (Finset.univ \ ℓ_max).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          have := hL.card_lt_univ ℓ_max hℓ_maxL; omega
        by_contra hne1
        have hge2 : 1 < (Finset.univ \ ℓ_max).card := by omega
        obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp hge2
        have hp1_not : p₁ ∉ ℓ_max := (Finset.mem_sdiff.mp hp₁).right
        have hp2_not : p₂ ∉ ℓ_max := (Finset.mem_sdiff.mp hp₂).right
        have hr1 : r p₁ = k_max := (hconway_eq p₁ ℓ_max hℓ_maxL hp1_not).symm
        have hr2 : r p₂ = k_max := (hconway_eq p₂ ℓ_max hℓ_maxL hp2_not).symm
        have hp1_in' : p₁ ∈ ℓ' := by
          by_contra hnot; have := hconway_eq p₁ ℓ' hℓ'L hnot; omega
        have hp2_in' : p₂ ∈ ℓ' := by
          by_contra hnot; have := hconway_eq p₂ ℓ' hℓ'L hnot; omega
        -- Every line through `p₁` meets `ℓ_max` (since `r p₁ = ℓ_max.card`); so `ℓ'` meets `ℓ_max`.
        have hinter_ne : (ℓ_max ∩ ℓ').Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hlines : ∀ q ∈ ℓ_max, ∃ ℓ ∈ (L.filter fun ℓ => p₁ ∈ ℓ).erase ℓ', q ∈ ℓ := by
            intro q hq
            have hpq : p₁ ≠ q := fun h => hp1_not (h ▸ hq)
            obtain ⟨ℓ, ⟨hℓL, hpℓ, hqℓ⟩, _⟩ := hL.existsUnique_line p₁ q hpq
            have hne' : ℓ ≠ ℓ' := fun h => by
              have : q ∈ ℓ_max ∩ ℓ' := Finset.mem_inter.mpr ⟨hq, h ▸ hqℓ⟩
              rw [hemp] at this; exact Finset.notMem_empty q this
            exact ⟨ℓ, Finset.mem_erase.mpr ⟨hne', Finset.mem_filter.mpr ⟨hℓL, hpℓ⟩⟩, hqℓ⟩
          choose f hf_mem hf_q using hlines
          have hcard_le : ℓ_max.card ≤ ((L.filter fun ℓ => p₁ ∈ ℓ).erase ℓ').card := by
            refine Finset.card_le_card_of_injOn
              (fun q => if hq : q ∈ ℓ_max then f q hq else ℓ_max) ?_ ?_
            · intro q hq; have hq' : q ∈ ℓ_max := hq
              simp only [Finset.mem_coe, hq', ↓reduceDIte]; exact hf_mem q hq'
            · intro q₁ hq₁ q₂ hq₂ heq
              have h1' : q₁ ∈ ℓ_max := hq₁; have h2' : q₂ ∈ ℓ_max := hq₂
              simp only [h1', h2', ↓reduceDIte] at heq
              by_contra hqne
              have hℓL : f q₁ h1' ∈ L :=
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hf_mem q₁ h1'))).left
              have hpℓ : p₁ ∈ f q₁ h1' :=
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hf_mem q₁ h1'))).right
              obtain ⟨_, _, huniq⟩ := hL.existsUnique_line q₁ q₂ hqne
              have hfeq : f q₁ h1' = ℓ_max :=
                (huniq _ ⟨hℓL, hf_q q₁ h1', heq ▸ hf_q q₂ h2'⟩).trans
                  (huniq _ ⟨hℓ_maxL, h1', h2'⟩).symm
              exact hp1_not (hfeq ▸ hpℓ)
          have hmem' : ℓ' ∈ L.filter (fun ℓ => p₁ ∈ ℓ) := Finset.mem_filter.mpr ⟨hℓ'L, hp1_in'⟩
          rw [Finset.card_erase_of_mem hmem'] at hcard_le
          dsimp only [r, k_max] at hr1 ⊢; omega
        obtain ⟨q₀, hq₀⟩ := hinter_ne
        have hq0_max : q₀ ∈ ℓ_max := (Finset.mem_inter.mp hq₀).left
        have hq0_in' : q₀ ∈ ℓ' := (Finset.mem_inter.mp hq₀).right
        have hne_max' : ℓ_max ≠ ℓ' := fun h => hp1_not (h ▸ hp1_in')
        have hle1 : (ℓ_max ∩ ℓ').card ≤ 1 :=
          card_inter_le_one_of_linearSpace hL hℓ_maxL hℓ'L hne_max'
        have hrest_ge2 : 1 < (ℓ_max.erase q₀).card := by
          rw [Finset.card_erase_of_mem hq0_max]; omega
        obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp hrest_ge2
        have hq1_max : q₁ ∈ ℓ_max := Finset.mem_of_mem_erase hq₁
        have hq2_max : q₂ ∈ ℓ_max := Finset.mem_of_mem_erase hq₂
        have hq1_not' : q₁ ∉ ℓ' := fun h => by
          have hsub : ({q₀, q₁} : Finset P) ⊆ ℓ_max ∩ ℓ' := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact hq₀
            · rw [Finset.mem_singleton.mp hx1]; exact Finset.mem_inter.mpr ⟨hq1_max, h⟩
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_pair (Finset.ne_of_mem_erase hq₁).symm] at h2; omega
        have hq2_not' : q₂ ∉ ℓ' := fun h => by
          have hsub : ({q₀, q₂} : Finset P) ⊆ ℓ_max ∩ ℓ' := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact hq₀
            · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_inter.mpr ⟨hq2_max, h⟩
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_pair (Finset.ne_of_mem_erase hq₂).symm] at h2; omega
        -- Line `ℓ₁` through `p₂, q₁` misses `p₁` (`ℓ₁ ≠ ℓ'`), so `ℓ₁.card = r p₁ = k_max`,
        -- and misses `q₂` (else `ℓ₁ = ℓ_max`), forcing `r q₂ = k_max` vs `r q₂ = ℓ'.card < k_max`!
        have hp2q1 : p₂ ≠ q₁ := fun h => hp2_not (h ▸ hq1_max)
        obtain ⟨ℓ₁, ⟨hℓ₁L, hp2_1, hq1_1⟩, _⟩ := hL.existsUnique_line p₂ q₁ hp2q1
        have hp1_not1 : p₁ ∉ ℓ₁ := fun hp1_1 => by
          obtain ⟨_, _, huniq⟩ := hL.existsUnique_line p₁ p₂ hp12
          have heq1' : ℓ₁ = ℓ' :=
            (huniq ℓ₁ ⟨hℓ₁L, hp1_1, hp2_1⟩).trans (huniq ℓ' ⟨hℓ'L, hp1_in', hp2_in'⟩).symm
          exact hq1_not' (heq1' ▸ hq1_1)
        have hℓ₁_card : ℓ₁.card = k_max := (hconway_eq p₁ ℓ₁ hℓ₁L hp1_not1).trans hr1
        have hq2_not1 : q₂ ∉ ℓ₁ := fun hq2_1 => by
          obtain ⟨_, _, huniq⟩ := hL.existsUnique_line q₁ q₂ hq12
          have heq1m : ℓ₁ = ℓ_max :=
            (huniq ℓ₁ ⟨hℓ₁L, hq1_1, hq2_1⟩).trans (huniq ℓ_max ⟨hℓ_maxL, hq1_max, hq2_max⟩).symm
          exact hp2_not (heq1m ▸ hp2_1)
        have hrq2_a : r q₂ = k_max := (hconway_eq q₂ ℓ₁ hℓ₁L hq2_not1).symm.trans hℓ₁_card
        have hrq2_b : r q₂ = ℓ'.card := (hconway_eq q₂ ℓ' hℓ'L hq2_not').symm
        omega
      -- `Finset.univ \ ℓ_max = {p₀}`, so `ℓ_max = Finset.univ.erase p₀`, giving `IsNearPencil L`!
      obtain ⟨p₀, hp₀_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hℓ_max_eq : ℓ_max = Finset.univ.erase p₀ := by
        ext x
        have hmem : x ∈ Finset.univ \ ℓ_max ↔ x = p₀ := by rw [hp₀_eq, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true] at hmem ⊢
        tauto
      have hv_ge3 : 3 ≤ Fintype.card P := by
        have := hL.card_lt_univ ℓ_max hℓ_maxL; omega
      left
      refine ⟨hv_ge3, p₀, ?_⟩
      ext ℓ
      constructor
      · intro hℓL
        by_cases h : ℓ = ℓ_max
        · rw [h, hℓ_max_eq]; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          have hle1 := card_inter_le_one_of_linearSpace hL hℓL hℓ_maxL h
          have hp0_in : p₀ ∈ ℓ := by
            by_contra hnot
            have hsub : ℓ ⊆ ℓ_max := fun x hx => by
              rw [hℓ_max_eq]
              exact Finset.mem_erase.mpr ⟨fun hx0 => hnot (hx0 ▸ hx), Finset.mem_univ x⟩
            have h2 := hL.two_le_card ℓ hℓL
            have hle_m : ℓ.card ≤ (ℓ ∩ ℓ_max).card := by
              rw [Finset.inter_eq_left.mpr hsub]
            omega
          have hsub_er : ℓ.erase p₀ ⊆ ℓ_max := fun x hx => by
            rw [hℓ_max_eq]
            exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩
          have hcard_er_le : (ℓ.erase p₀).card ≤ 1 := by
            calc (ℓ.erase p₀).card = (ℓ.erase p₀ ∩ ℓ_max).card := by
                  rw [Finset.inter_eq_left.mpr hsub_er]
              _ ≤ (ℓ ∩ ℓ_max).card := Finset.card_le_card
                  (Finset.inter_subset_inter_right (Finset.erase_subset p₀ ℓ))
              _ ≤ 1 := hle1
          have hcard_er_ge : 1 ≤ (ℓ.erase p₀).card := by
            rw [Finset.card_erase_of_mem hp0_in]; have := hL.two_le_card ℓ hℓL; omega
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (le_antisymm hcard_er_le hcard_er_ge)
          have hq_mem : q ∈ ℓ.erase p₀ := hq ▸ Finset.mem_singleton_self q
          have hqp : q ≠ p₀ := Finset.ne_of_mem_erase hq_mem
          refine Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩, ?_⟩
          ext x
          have : x ∈ ℓ ↔ x = p₀ ∨ x ∈ ℓ.erase p₀ := by by_cases hx : x = p₀ <;> simp [hx, hp0_in]
          rw [this, hq]; simp
      · intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | himg
        · exact hℓ_max_eq ▸ hℓ_maxL
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp himg
          have hqp : q ≠ p₀ := Finset.ne_of_mem_erase hq
          obtain ⟨ℓ', ⟨hℓ'L, hp0', hq'⟩, _⟩ := hL.existsUnique_line p₀ q hqp.symm
          have hne_m : ℓ' ≠ ℓ_max := fun h => by
            have : p₀ ∈ ℓ_max := h ▸ hp0'
            rw [hℓ_max_eq] at this; exact (Finset.mem_erase.mp this).left rfl
          have hle1 := card_inter_le_one_of_linearSpace hL hℓ'L hℓ_maxL hne_m
          have hq_max : q ∈ ℓ_max := by rw [hℓ_max_eq]; exact hq
          have heq_l : ℓ' = {p₀, q} := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx
              by_cases hxp : x = p₀
              · exact Or.inl hxp
              · right
                have hx_max : x ∈ ℓ_max := by
                  rw [hℓ_max_eq]; exact Finset.mem_erase.mpr ⟨hxp, Finset.mem_univ x⟩
                by_contra hxq
                have hsub : ({x, q} : Finset P) ⊆ ℓ' ∩ ℓ_max := by
                  intro y hy
                  rcases Finset.mem_insert.mp hy with rfl | hyq
                  · exact Finset.mem_inter.mpr ⟨hx, hx_max⟩
                  · rw [Finset.mem_singleton.mp hyq]; exact Finset.mem_inter.mpr ⟨hq', hq_max⟩
                have h2 := Finset.card_le_card hsub
                rw [Finset.card_pair hxq] at h2; omega
            · rintro (rfl | rfl) <;> assumption
          exact heq_l ▸ hℓ'L
  · -- Converse: both `IsNearPencil L` and `IsProjectivePlaneSpace L` satisfy `L.card = |P|`.
    rintro (⟨hP3, p₀, hNP⟩ | ⟨n, _, hcardP, hcardL, _, _⟩)
    · rw [hNP]
      have hnot : Finset.univ.erase p₀ ∉
          (Finset.univ.erase p₀).image fun q => ({p₀, q} : Finset P) := by
        intro hm
        obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hm
        have : p₀ ∈ Finset.univ.erase p₀ := hq ▸ Finset.mem_insert_self p₀ {q}
        exact (Finset.mem_erase.mp this).left rfl
      have hinj : Set.InjOn (fun q => ({p₀, q} : Finset P)) ↑(Finset.univ.erase p₀) := by
        intro q₁ hq₁ q₂ _ heq
        dsimp only at heq
        have h1 : q₁ ≠ p₀ := Finset.ne_of_mem_erase hq₁
        have hm : q₁ ∈ ({p₀, q₂} : Finset P) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.resolve_left h1
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj,
        Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ]
      omega
    · rw [hcardL, hcardP]

end Cslib.Combinatorics.Design
