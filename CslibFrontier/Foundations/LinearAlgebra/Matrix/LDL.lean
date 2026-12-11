/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/LinearAlgebra/Matrix/LDL.lean`)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
import CslibFrontier.Tactic.SumRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Zero-`Real` symmetric `LDLᵀ` factorization and weighted Hilbert–Schmidt positivity

This module provides a strictly zero-`Real`, zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) symmetric `LDLᵀ` factorization over arbitrary fields with a
preorder/partial order (such as `ℚ`), together with invertibility of positive-definite matrices and
nonnegativity/definiteness of the weighted Hilbert–Schmidt trace form `Tr(A * H⁻¹ * Aᵀ * H)`.

`CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDef` imports this module and wraps
`Matrix.exists_LDL_of_symm_nonneg` into `Matrix.exists_LDL_of_posSemidef` and
`Matrix.exists_LDL_of_posDef` for Mathlib's `Matrix.PosSemidef` / `Matrix.PosDef` predicates.

## Main results

* `Matrix.isUnit_of_isLowerTriangular`: a unit lower-triangular matrix is a unit.
* `Matrix.mul_diagonal_mul_transpose_apply`: entry `(i, j)` of `L * diagonal d * Lᵀ`.
* `Matrix.exists_LDL_of_symm_nonneg`: symmetric Gaussian elimination without pivoting factors any
  symmetric matrix `M` whose quadratic form is nonnegative with zero-form vectors in `ker M` as
  `M = L * diagonal d * Lᵀ` with `L` unit lower triangular and `d ≥ 0`.
* `Matrix.exists_LDL_of_symm_pos`: for symmetric strictly positive-definite `M`, `d > 0`.
* `Matrix.exists_inv_of_posDef`: every positive-definite matrix over a field admits a two-sided
  inverse.
* `Matrix.weightedHS_nonneg_and_eq_zero_iff`: for symmetric positive-definite `H` over a linearly
  ordered field with `Hinv * H = 1`, `0 ≤ (A * Hinv * Aᵀ * H).trace` with equality iff `A = 0`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Matrix

/-- A unit lower-triangular matrix is a unit: its determinant is the product of its diagonal. -/
theorem isUnit_of_isLowerTriangular {n R : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    [CommRing R] {L : Matrix n n R} (hL : L.IsLowerTriangular) (h1 : ∀ i, L i i = 1) :
    IsUnit L :=
  (isUnit_iff_isUnit_det L).2 <| by simp [det_of_isLowerTriangular L hL, h1]

/-- Entry `(i, j)` of `L * diagonal d * Lᵀ` is `∑ k, L i k * d k * L j k`. -/
theorem mul_diagonal_mul_transpose_apply {m R : Type*} [Fintype m] [DecidableEq m]
    [NonUnitalNonAssocSemiring R] (L : Matrix m m R) (d : m → R) (i j : m) :
    (L * diagonal d * Lᵀ) i j = ∑ k, L i k * d k * L j k := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]

/-- **Zero-`Real` symmetric `LDLᵀ` factorization for semidefinite quadratic forms.** Over any field
`K` with a preorder, every symmetric matrix `M` whose quadratic form is nonnegative and vanishes
only on `ker M` factors as `M = L * diagonal d * Lᵀ` with `L` unit lower triangular and
`∀ i, 0 ≤ d i`, by symmetric Gaussian elimination without pivoting. -/
theorem exists_LDL_of_symm_nonneg {K : Type*} [Field K] [Preorder K] :
    ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) K}, Mᵀ = M →
      (∀ x : Fin n → K, 0 ≤ dotProduct x (M *ᵥ x)) →
      (∀ x : Fin n → K, dotProduct x (M *ᵥ x) = 0 → M *ᵥ x = 0) →
      ∃ (L : Matrix (Fin n) (Fin n) K) (d : Fin n → K), L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
        (∀ i, 0 ≤ d i) ∧ M = L * diagonal d * Lᵀ
  | 0, _, _, _, _ => ⟨1, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      by ext i; exact i.elim0⟩
  | n + 1, M, hM, hnn, hker => by
    have hsymm : ∀ i j, M j i = M i j := fun i j => congrFun (congrFun hM i) j
    set a := M 0 0
    have ha_nn : 0 ≤ a := by
      simpa only [dotProduct, mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hnn (Pi.single 0 1)
    set l : Fin n → K := fun j => a⁻¹ * M j.succ 0
    have hb : ∀ j, M j.succ 0 = a * l j := by
      intro j
      by_cases ha : a = 0
      · have h0 : M *ᵥ Pi.single 0 1 = 0 := hker (Pi.single 0 1) (by
          simpa only [dotProduct, mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using ha)
        simpa [ha, l] using congrFun h0 j.succ
      · simp [l, ha]
    set S : Matrix (Fin n) (Fin n) K := of fun i j => M i.succ j.succ - a * l i * l j
    have hS_symm : Sᵀ = S := by
      ext i j
      simp only [S, transpose_apply, of_apply, hsymm]
      ring
    have hS_quad : ∀ y : Fin n → K,
        dotProduct y (S *ᵥ y) = dotProduct (Fin.cons (-(l ⬝ᵥ y)) y) (M *ᵥ Fin.cons (-(l ⬝ᵥ y)) y) :=
      fun y => by
        set t := l ⬝ᵥ y
        simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, S, of_apply]
        have h0 (x : Fin n) : M 0 x.succ = a * l x := (hsymm 0 x.succ).symm.trans (hb x)
        sum_ring [h0, hb, t, dotProduct]
    have hS_nn : ∀ y : Fin n → K, 0 ≤ dotProduct y (S *ᵥ y) := fun y =>
      (hS_quad y).symm ▸ hnn (Fin.cons (-(l ⬝ᵥ y)) y)
    have hS_ker : ∀ y : Fin n → K, dotProduct y (S *ᵥ y) = 0 → S *ᵥ y = 0 := fun y hy => by
      have hx := hker (Fin.cons (-(l ⬝ᵥ y)) y) ((hS_quad y).symm.trans hy)
      ext i
      have hxi := congrFun hx i.succ
      simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Pi.zero_apply, S, of_apply] at hxi ⊢
      rw [← hxi]
      sum_ring [hb]
    obtain ⟨L', d', hL', h1', hd', hS'⟩ := exists_LDL_of_symm_nonneg hS_symm hS_nn hS_ker
    have hSij (i j : Fin n) : M i.succ j.succ = ∑ k, L' i k * d' k * L' j k + a * l i * l j :=
      sub_eq_iff_eq_add.mp (by
        simpa only [S, of_apply, mul_diagonal_mul_transpose_apply] using
          congrFun (congrFun hS' i) j)
    set L : Matrix (Fin (n + 1)) (Fin (n + 1)) K := of fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases (l i') (fun j' => L' i' j') j) i
    refine ⟨L, Fin.cons a d', fun i j hij => ?_, Fin.cases rfl h1', Fin.cases ha_nn hd', ?_⟩
    · cases i using Fin.cases <;> cases j using Fin.cases
      · exact absurd hij (lt_irrefl _)
      · rfl
      · exact absurd hij (Fin.succ_pos _).not_gt
      · exact hL' (Fin.succ_lt_succ_iff.1 hij)
    · ext i j
      rw [mul_diagonal_mul_transpose_apply]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [L, of_apply, Fin.cases_zero, Fin.cases_succ, hSij, hb, ← hsymm 0 (Fin.succ _),
          mul_zero, zero_mul, mul_one, one_mul, add_zero, Finset.sum_const_zero] <;> ring

/-- **Zero-`Real` symmetric `LDLᵀ` factorization for positive-definite quadratic forms:** every
symmetric matrix `M` with `∀ x ≠ 0, 0 < dotProduct x (M *ᵥ x)` factors as `M = L * diagonal d * Lᵀ`
with `L` unit lower triangular and every `d i > 0`. -/
theorem exists_LDL_of_symm_pos {K : Type*} [Field K] [PartialOrder K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hM : Mᵀ = M)
    (hpd : ∀ x : Fin n → K, x ≠ 0 → 0 < dotProduct x (M *ᵥ x)) :
    ∃ (L : Matrix (Fin n) (Fin n) K) (d : Fin n → K), L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
      (∀ i, 0 < d i) ∧ M = L * diagonal d * Lᵀ := by
  have hnn : ∀ x : Fin n → K, 0 ≤ dotProduct x (M *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · subst hx; simp only [mulVec_zero, dotProduct_zero, le_refl]
    · exact (hpd x hx).le
  have hker : ∀ x : Fin n → K, dotProduct x (M *ᵥ x) = 0 → M *ᵥ x = 0 := fun x hx => by
    by_cases h0 : x = 0
    · subst h0; exact mulVec_zero M
    · exact absurd hx (ne_of_gt (hpd x h0))
  obtain ⟨L, d, hL, h1, -, rfl⟩ := exists_LDL_of_symm_nonneg hM hnn hker
  obtain ⟨u, hu⟩ := isUnit_of_isLowerTriangular hL h1
  refine ⟨L, d, hL, h1, fun i => ?_, rfl⟩
  let v : Fin n → K := (↑u⁻¹ : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ Pi.single i 1
  have hLv : Lᵀ *ᵥ v = Pi.single i 1 := by
    rw [mulVec_mulVec, ← transpose_mul, ← hu, Units.inv_mul, transpose_one, one_mulVec]
  have hv : v ≠ 0 := fun h0 => by
    have h1i := congrFun hLv i
    rw [h0, mulVec_zero, Pi.zero_apply, Pi.single_eq_same] at h1i
    exact zero_ne_one h1i
  have hq : dotProduct v ((L * diagonal d * Lᵀ) *ᵥ v) = d i := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hLv]
    simp only [mulVec_diagonal, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hq ▸ hpd v hv

/-- Every positive-definite matrix over a field with a preorder admits a two-sided inverse. -/
theorem exists_inv_of_posDef {K : Type*} {n : Type*} [Fintype n] [DecidableEq n]
    [Field K] [Preorder K] {H : Matrix n n K}
    (hpd : ∀ v : n → K, v ≠ 0 → 0 < dotProduct v (H *ᵥ v)) :
    ∃ Hinv : Matrix n n K, Hinv * H = 1 ∧ H * Hinv = 1 := by
  obtain ⟨u, hu⟩ := Matrix.mulVec_injective_iff_isUnit.mp fun v₁ v₂ h => by
    by_contra hne
    have hpos := hpd (v₁ - v₂) (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, h, sub_self, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨(↑u⁻¹ : Matrix n n K), by rw [← hu]; exact u.inv_mul, by rw [← hu]; exact u.mul_inv⟩

/-- **Nonnegativity and definiteness of the weighted Hilbert–Schmidt trace form** over every
linearly ordered field `K` (e.g. `ℚ`, zero `Real`): if `H` is symmetric positive-definite with
`Hinv * H = 1`, then `0 ≤ (A * Hinv * Aᵀ * H).trace`, with equality iff `A = 0`. -/
theorem weightedHS_nonneg_and_eq_zero_iff {K : Type*} {d : ℕ} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {H Hinv : Matrix (Fin d) (Fin d) K}
    (hsym : Hᵀ = H) (hpd : ∀ v : Fin d → K, v ≠ 0 → 0 < dotProduct v (H *ᵥ v))
    (hinvL : Hinv * H = 1) (A : Matrix (Fin d) (Fin d) K) :
    0 ≤ (A * Hinv * Aᵀ * H).trace ∧ ((A * Hinv * Aᵀ * H).trace = 0 ↔ A = 0) := by
  obtain ⟨L, c, hL, h1, hc, hH⟩ := exists_LDL_of_symm_pos hsym hpd
  obtain ⟨u, hu⟩ := isUnit_of_isLowerTriangular hL h1
  let Linv : Matrix (Fin d) (Fin d) K := ↑u⁻¹
  have hLinvL : Linv * L = 1 := by rw [← hu]; exact u.inv_mul
  have hLLinv : L * Linv = 1 := by rw [← hu]; exact u.mul_inv
  have hLtLinvt : Lᵀ * Linvᵀ = 1 := by rw [← transpose_mul, hLinvL, transpose_one]
  have hLinvtLt : Linvᵀ * Lᵀ = 1 := by rw [← transpose_mul, hLLinv, transpose_one]
  have hDinv : diagonal c * diagonal (fun i => (c i)⁻¹) = 1 := by
    ext i j
    simp only [diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact mul_inv_cancel₀ (ne_of_gt (hc i))
    · rfl
  have hHinv : Hinv = Linvᵀ * diagonal (fun i => (c i)⁻¹) * Linv := by
    have hHR : H * (Linvᵀ * diagonal (fun i => (c i)⁻¹) * Linv) = 1 := by
      rw [hH]
      calc L * diagonal c * Lᵀ * (Linvᵀ * diagonal (fun i => (c i)⁻¹) * Linv)
          = L * (diagonal c * ((Lᵀ * Linvᵀ) * diagonal (fun i => (c i)⁻¹))) * Linv := by
              simp only [Matrix.mul_assoc]
        _ = L * (diagonal c * diagonal (fun i => (c i)⁻¹)) * Linv := by
              rw [hLtLinvt, Matrix.one_mul]
        _ = 1 := by rw [hDinv, Matrix.mul_one, hLLinv]
    rw [← Matrix.mul_one Hinv, ← hHR, ← Matrix.mul_assoc, hinvL, Matrix.one_mul]
  let B : Matrix (Fin d) (Fin d) K := Lᵀ * A * Linvᵀ
  have htrace : (A * Hinv * Aᵀ * H).trace =
      ∑ i : Fin d, ∑ j : Fin d, c i * (c j)⁻¹ * (B i j) ^ 2 := by
    have hprod : (A * Hinv * Aᵀ * H).trace =
        (B * diagonal (fun j => (c j)⁻¹) * Bᵀ * diagonal c).trace := by
      rw [hHinv, hH]
      have hrot : (A * (Linvᵀ * diagonal (fun j => (c j)⁻¹) * Linv) * Aᵀ *
            (L * diagonal c * Lᵀ)).trace =
          (Lᵀ * (A * (Linvᵀ * diagonal (fun j => (c j)⁻¹) * Linv) * Aᵀ *
            (L * diagonal c))).trace := by
        rw [← Matrix.mul_assoc (A * _ * _), Matrix.trace_mul_comm]
      rw [hrot]
      congr 1
      simp only [B, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hprod]
    conv_lhs =>
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, diagonal_apply,
        transpose_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [htrace]
  have hnn : ∀ i j, 0 ≤ c i * (c j)⁻¹ * (B i j) ^ 2 := fun i j =>
    mul_nonneg (mul_nonneg (hc i).le (inv_nonneg.mpr (hc j).le)) (sq_nonneg _)
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j, ⟨fun h0 => ?_, ?_⟩⟩
  · have hB0 : B = 0 := by
      ext i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        Finset.sum_nonneg fun s _ => hnn r s).mp h0 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hnn i s).mp hi j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_left
        (ne_of_gt (mul_pos (hc i) (inv_pos.mpr (hc j)))))
    calc A = Linvᵀ * B * Lᵀ := by
          simp only [B, Matrix.mul_assoc, hLinvtLt, Matrix.mul_one]
          rw [← Matrix.mul_assoc Linvᵀ, hLinvtLt, Matrix.one_mul]
      _ = 0 := by rw [hB0, Matrix.mul_zero, Matrix.zero_mul]
  · rintro rfl
    simp only [B, Matrix.zero_mul, Matrix.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero]

end Matrix
