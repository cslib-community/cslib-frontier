/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtremalPSDSubspace

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtremalPSDKkt
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Lattice Basis, Hadamard Determinant, and Cramer Bounds for `ExtremalPSDData`

Implements the integer lattice-geometry infrastructure for the weight-ratio balance bound on
`ExtremalPSDData`: spectral integer eigenvalue lower bounds, Hadamard determinant inequalities,
greedy minimum-norm integer basis construction, Gram determinant lower bound, and Cramer bounds in
`xNormSq`.

## Main results

* `Cslib.Matrix.sq_le_trace_smul_of_posSemidef`, `Cslib.Matrix.posSemidef_le_pow_sq_of_int`
* `Cslib.Matrix.xNormSq`, `Cslib.Matrix.xNormSq_nonneg`, `Cslib.Matrix.xNormSq_pos`
* `Cslib.Matrix.sum_xNormSq_col_eq`, `Cslib.Matrix.gsetOf`, `Cslib.Matrix.gset_span_eq`
* `Cslib.Matrix.exists_greedy_prefix`, `Cslib.Matrix.sum_log_xNormSq_nonneg`,
  `Cslib.Matrix.cramer_xNormSq_le`
-/

public section

namespace Cslib.Matrix

open _root_.Matrix Finset
open scoped BigOperators Matrix

section EigenAndHadamard

private theorem posSemidef_lin_comb_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (a b : ℝ)
    (hab : ∀ i : Fin n, 0 ≤ a * hA.eigenvalues i ^ 2 + b * hA.eigenvalues i) :
    (a • (A * A) + b • A).PosSemidef := by
  obtain ⟨h1, h2, _⟩ := hermitian_spectral_sq hA
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hconj := (posSemidef_diagonal_iff.mpr hab).mul_mul_conjTranspose_same U
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hconj
  have hsum : a • (A * A) + b • A =
      a • (U * diagonal (fun i => hA.eigenvalues i ^ 2) * Uᵀ) +
      b • (U * diagonal hA.eigenvalues * Uᵀ) := congrArg₂ (fun X Y => a • X + b • Y) h2 h1
  have heq : a • (A * A) + b • A =
      U * diagonal (fun i => a * hA.eigenvalues i ^ 2 + b * hA.eigenvalues i) * Uᵀ := by
    rw [hsum]; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  exact heq ▸ by simpa [Matrix.mul_assoc] using hconj

/-- A symmetric PSD matrix satisfies `A ^ 2 ⪯ Tr(A) • A`. -/
theorem sq_le_trace_smul_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : (A.trace • A - A * A).PosSemidef := by
  obtain ⟨_, _, htr_eq⟩ := hermitian_spectral_sq hA.1
  rw [show A.trace • A - A * A = (-1 : ℝ) • (A * A) + A.trace • A by
    rw [neg_one_smul, sub_eq_add_neg, add_comm]]
  refine posSemidef_lin_comb_sq hA.1 (-1) A.trace fun i => ?_
  have hμ := hA.eigenvalues_nonneg i
  have hle : hA.1.eigenvalues i ≤ A.trace :=
    htr_eq ▸ Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (mem_univ i)
  nlinarith

private theorem charpoly_pos_eig_prod_ge_one {d : ℕ}
    {B₀ : Matrix (Fin d) (Fin d) ℤ} (hPSD : (B₀.map (Int.cast : ℤ → ℝ)).PosSemidef) :
    let P := Finset.univ.filter fun i : Fin d => 0 < hPSD.1.eigenvalues i
    (1 : ℝ) ≤ ∏ i ∈ P, hPSD.1.eigenvalues i := by
  intro P
  let B : Matrix (Fin d) (Fin d) ℝ := B₀.map (Int.cast : ℤ → ℝ)
  let μ := hPSD.1.eigenvalues
  let Z : Finset (Fin d) := Finset.univ.filter fun i => μ i = 0
  have hdisj : Disjoint Z P := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
  have huniv : Finset.univ = Z ∪ P := by
    ext i; simp only [Z, P, μ, mem_univ, mem_union, mem_filter, true_and, true_iff]
    exact (lt_or_eq_of_le (hPSD.eigenvalues_nonneg i)).symm.imp Eq.symm id
  have hchar : B.charpoly =
      Polynomial.X ^ Z.card * ∏ i ∈ P, (Polynomial.X - Polynomial.C (μ i)) := by
    rw [hPSD.1.charpoly_eq]
    have hsplit : (∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i))) =
        (∏ i ∈ Z, (Polynomial.X - Polynomial.C (μ i))) *
        (∏ i ∈ P, (Polynomial.X - Polynomial.C (μ i))) := by
      rw [← Finset.prod_union hdisj, ← huniv]
    change (∏ i : Fin d, (Polynomial.X - Polynomial.C (μ i))) = _ at hsplit ⊢
    rw [hsplit]; congr 1
    exact (Finset.prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2, map_zero, sub_zero]).trans
      (Finset.prod_const _)
  have hcoeff : B.charpoly.coeff Z.card = (-1 : ℝ) ^ P.card * ∏ i ∈ P, μ i := by
    have hc := Polynomial.coeff_X_pow_mul (∏ i ∈ P, (Polynomial.X - Polynomial.C (μ i))) Z.card 0
    rw [zero_add] at hc
    rw [hchar, hc, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    rw [Finset.prod_neg]
  have hcmap : B.charpoly = B₀.charpoly.map (Int.castRingHom ℝ) := by
    change (B₀.map (Int.castRingHom ℝ)).charpoly = _; rw [← Matrix.charpoly_map]
  have hprod_pos : 0 < ∏ i ∈ P, μ i := Finset.prod_pos fun i hi => (mem_filter.mp hi).2
  have habs : |B.charpoly.coeff Z.card| = ∏ i ∈ P, μ i := by
    rw [hcoeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hprod_pos]
  have hiz : B₀.charpoly.coeff Z.card ≠ 0 := fun h0 => by
    have hrc : B.charpoly.coeff Z.card = 0 := by
      rw [hcmap, Polynomial.coeff_map, eq_intCast, h0, Int.cast_zero]
    rw [hrc, abs_zero] at habs; linarith
  have h1 : (1 : ℝ) ≤ |((B₀.charpoly.coeff Z.card : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hiz
  rw [← eq_intCast (Int.castRingHom ℝ), ← Polynomial.coeff_map, ← hcmap] at h1
  exact habs ▸ h1

private theorem charpoly_nonzero_eig_prod_ge_one {d K₁ : ℕ}
    {B₀ : Matrix (Fin d) (Fin d) ℤ} (hPSD : (B₀.map (Int.cast : ℤ → ℝ)).PosSemidef)
    (hNe : B₀ ≠ 0) (hK : ∀ i j, |B₀ i j| ≤ K₁) :
    ∀ i : Fin d, 0 < hPSD.1.eigenvalues i →
      1 ≤ hPSD.1.eigenvalues i * (d * K₁ : ℝ) ^ (d - 1) := by
  have ⟨i₀, j₀, hij⟩ : ∃ i j : Fin d, B₀ i j ≠ 0 := by
    by_contra h0; push Not at h0; exact hNe (Matrix.ext h0)
  have hd : 1 ≤ d := Nat.pos_of_ne_zero fun hd0 => by subst hd0; exact Fin.elim0 i₀
  have hK₁ : 1 ≤ K₁ := by have h1 := Int.one_le_abs hij; have h2 := hK i₀ j₀; omega
  let B : Matrix (Fin d) (Fin d) ℝ := B₀.map (Int.cast : ℤ → ℝ)
  let μ := hPSD.1.eigenvalues
  let P : Finset (Fin d) := Finset.univ.filter fun i => 0 < μ i
  have hint_pos : (1 : ℝ) ≤ ∏ i ∈ P, μ i := charpoly_pos_eig_prod_ge_one hPSD
  obtain ⟨_, _, htr_eigs⟩ := hermitian_spectral_sq hPSD.1
  have hBtr : B.trace ≤ (d * K₁ : ℝ) := by
    have hBii (i : Fin d) : B i i ≤ K₁ :=
      (abs_le.mp (by simpa [B] using (Int.cast_le (R := ℝ)).mpr (hK i i))).2
    exact (Finset.sum_le_sum fun i _ => hBii i).trans_eq (by simp)
  have hμ_le (i : Fin d) : μ i ≤ (d * K₁ : ℝ) :=
    (Finset.single_le_sum (fun j _ => hPSD.eigenvalues_nonneg j) (mem_univ i)).trans
      (htr_eigs ▸ hBtr)
  intro i hi
  have hiP : i ∈ P := mem_filter.mpr ⟨mem_univ i, hi⟩
  have hrest : ∏ j ∈ P.erase i, μ j ≤ (d * K₁ : ℝ) ^ (d - 1) := by
    calc ∏ j ∈ P.erase i, μ j
        ≤ ∏ _j ∈ P.erase i, (d * K₁ : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ => hPSD.eigenvalues_nonneg j) fun j _ => hμ_le j
      _ ≤ (d * K₁ : ℝ) ^ (d - 1) := by
          rw [Finset.prod_const]
          refine pow_le_pow_right₀ (by
            have : (1 : ℝ) ≤ d := by exact_mod_cast hd
            have : (1 : ℝ) ≤ K₁ := by exact_mod_cast hK₁
            nlinarith) ?_
          have hc : P.card ≤ d := (Finset.card_le_univ P).trans_eq (Fintype.card_fin d)
          have hci : (P.erase i).card = P.card - 1 := Finset.card_erase_of_mem hiP; omega
  exact hint_pos.trans ((Finset.mul_prod_erase P μ hiP) ▸
    mul_le_mul_of_nonneg_left hrest (hPSD.eigenvalues_nonneg i))

/-- Integer PSD matrix satisfies `B₀ ⪯ (d K₁)^{d - 1} B₀^2`. -/
theorem posSemidef_le_pow_sq_of_int {d K₁ : ℕ}
    {B₀ : Matrix (Fin d) (Fin d) ℤ} (hPSD : (B₀.map (Int.cast : ℤ → ℝ)).PosSemidef)
    (hK : ∀ i j, |B₀ i j| ≤ K₁) :
    (((d * K₁ : ℝ) ^ (d - 1)) • ((B₀.map Int.cast) * (B₀.map Int.cast)) -
      B₀.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  by_cases hNe : B₀ = 0
  · subst hNe
    have hz : ((0 : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)) = 0 := by ext; simp
    simpa [hz] using Matrix.PosSemidef.zero
  let B : Matrix (Fin d) (Fin d) ℝ := B₀.map (Int.cast : ℤ → ℝ)
  rw [show (d * K₁ : ℝ) ^ (d - 1) • (B₀.map Int.cast * B₀.map Int.cast) -
      B₀.map (Int.cast : ℤ → ℝ) = (d * K₁ : ℝ) ^ (d - 1) • (B * B) + (-1 : ℝ) • B by
    rw [neg_one_smul, sub_eq_add_neg]]
  refine posSemidef_lin_comb_sq hPSD.1 ((d * K₁ : ℝ) ^ (d - 1)) (-1) fun i => ?_
  by_cases hi : hPSD.1.eigenvalues i = 0
  · simp [hi]
  · have hpos := lt_of_le_of_ne (hPSD.eigenvalues_nonneg i) (Ne.symm hi)
    nlinarith [charpoly_nonzero_eig_prod_ge_one hPSD hNe hK i hpos, hpos]

private theorem hadamard_det_le_prod_diag_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) : M.det ≤ ∏ i : Fin n, M i i := by
  obtain ⟨L, d, hL, h1, hd, rfl⟩ := Matrix.exists_LDL_of_posDef hM
  have hdet : (L * diagonal d * Lᵀ).det = ∏ i : Fin n, d i := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_of_isLowerTriangular L hL,
      Finset.prod_eq_one (fun i _ => h1 i), one_mul, mul_one, det_diagonal]
  have hdiag (i : Fin n) : d i ≤ (L * diagonal d * Lᵀ) i i := by
    rw [mul_diagonal_mul_transpose_apply]
    have hnn (k : Fin n) : 0 ≤ L i k * d k * L i k := by
      have : L i k * d k * L i k = d k * (L i k) ^ 2 := by ring
      rw [this]; exact mul_nonneg (hd k).le (sq_nonneg _)
    have hsi : L i i * d i * L i i = d i := by rw [h1 i, one_mul, mul_one]
    exact hsi ▸ Finset.single_le_sum (fun k _ => hnn k) (mem_univ i)
  rw [hdet]
  exact Finset.prod_le_prod₀ (fun i _ => (hd i).le) fun i _ => hdiag i

end EigenAndHadamard

section WeightLattice

/-- Squared `X*`-norm `‖Qᵀ w‖_{X*}^2` on `ℝ^d`. -/
@[expose] noncomputable def xNormSq {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) (w : Fin d → ℝ) : ℝ :=
  (E.Qᵀ *ᵥ w) ⬝ᵥ (E.Xstar *ᵥ (E.Qᵀ *ᵥ w))

theorem xNormSq_nonneg {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) (w : Fin d → ℝ) : 0 ≤ xNormSq E w := by
  simpa [xNormSq] using E.Xstar_posDef.posSemidef.dotProduct_mulVec_nonneg (E.Qᵀ *ᵥ w)

theorem xNormSq_pos {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) {w : Fin d → ℝ} (hwW : w ∈ psdRangeSub B E.S) (hw0 : w ≠ 0) :
    0 < xNormSq E w := by
  refine E.Xstar_posDef.dotProduct_mulVec_pos fun h => hw0 ?_
  have hq := congrArg (E.Q *ᵥ ·) h; rw [← E.Q_proj_eq w hwW]
  exact hq.trans (Matrix.mulVec_zero _)

private theorem xNormSq_bilinear_cs {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) (u v : Fin d → ℝ) :
    ((E.Qᵀ *ᵥ u) ⬝ᵥ (E.Xstar *ᵥ (E.Qᵀ *ᵥ v))) ^ 2 ≤ xNormSq E u * xNormSq E v := by
  let a := xNormSq E u; let b := (E.Qᵀ *ᵥ u) ⬝ᵥ (E.Xstar *ᵥ (E.Qᵀ *ᵥ v)); let c := xNormSq E v
  have ha : 0 ≤ a := xNormSq_nonneg E u
  have hXt : E.Xstarᵀ = E.Xstar := E.Xstar_posDef.1.eq
  have hsymm : (E.Qᵀ *ᵥ v) ⬝ᵥ (E.Xstar *ᵥ (E.Qᵀ *ᵥ u)) = b := by
    calc (E.Qᵀ *ᵥ v) ⬝ᵥ (E.Xstar *ᵥ (E.Qᵀ *ᵥ u))
        = ((E.Qᵀ *ᵥ v) ᵥ* E.Xstar) ⬝ᵥ (E.Qᵀ *ᵥ u) := dotProduct_mulVec _ _ _
      _ = (E.Xstar *ᵥ (E.Qᵀ *ᵥ v)) ⬝ᵥ (E.Qᵀ *ᵥ u) := by
          rw [← vecMul_transpose E.Xstar (E.Qᵀ *ᵥ v), hXt]
      _ = b := dotProduct_comm _ _
  have hq (t : ℝ) : 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    have h0 := E.Xstar_posDef.posSemidef.dotProduct_mulVec_nonneg (t • (E.Qᵀ *ᵥ u) + (E.Qᵀ *ᵥ v))
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm] at h0
    change 0 ≤ t * (t * a + b) + (t * b + c) at h0; linarith
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · have hq' (t : ℝ) : 0 ≤ 2 * b * t + c := by
      have := hq t; rw [← ha0, zero_mul, zero_add] at this; exact this
    by_cases hb : b = 0
    · change b ^ 2 ≤ a * c; rw [hb, ← ha0, zero_pow two_ne_zero, zero_mul]
    · have := hq' (-(c + 1) / (2 * b))
      have hmul : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by field_simp [hb]
      linarith
  · have := mul_le_mul_of_nonneg_left (hq (-b / a)) hapos.le
    have hne : a ≠ 0 := hapos.ne'; field_simp [hne] at this; linarith

theorem sum_xNormSq_col_eq {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) {e : Fin m} (he : e ∈ E.S) :
    (∑ k : Fin d, xNormSq E ((B e).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1)) =
      (E.Xstar * (E.B' e * E.B' e)).trace := by
  let B_R := (B e).map (Int.cast : ℤ → ℝ)
  have hcol (k : Fin d) : xNormSq E (B_R *ᵥ Pi.single k 1) =
      (E.Qᵀ *ᵥ Pi.single k 1) ⬝ᵥ ((E.B' e * E.Xstar * E.B' e) *ᵥ (E.Qᵀ *ᵥ Pi.single k 1)) := by
    let z := E.Qᵀ *ᵥ Pi.single k (1 : ℝ)
    have hQ : E.Qᵀ *ᵥ (B_R *ᵥ Pi.single k 1) = E.B' e *ᵥ z := by
      calc E.Qᵀ *ᵥ (B_R *ᵥ Pi.single k 1)
          = (E.Qᵀ * (E.Q * E.B' e * E.Qᵀ)) *ᵥ Pi.single k 1 := by
            rw [Matrix.mulVec_mulVec]; congr 1; exact congrArg (E.Qᵀ * ·) (E.B_eq_conj e he)
        _ = ((E.Qᵀ * E.Q) * E.B' e * E.Qᵀ) *ᵥ Pi.single k 1 := by simp only [Matrix.mul_assoc]
        _ = E.B' e *ᵥ z := by rw [E.Q_ortho, Matrix.one_mul, ← Matrix.mulVec_mulVec]
    have hBt : (E.B' e)ᵀ = E.B' e := (E.B'_posSemidef e).1.eq
    have hz (v : Fin E.d' → ℝ) : (E.B' e *ᵥ z) ⬝ᵥ v = z ⬝ᵥ (E.B' e *ᵥ v) := by
      have h1 := (Matrix.vecMul_transpose (E.B' e) z).symm; rw [hBt] at h1
      rw [h1, ← dotProduct_mulVec]
    calc xNormSq E (B_R *ᵥ Pi.single k 1)
        = (E.B' e *ᵥ z) ⬝ᵥ (E.Xstar *ᵥ (E.B' e *ᵥ z)) := by rw [xNormSq, hQ]
      _ = z ⬝ᵥ (E.B' e *ᵥ (E.Xstar *ᵥ (E.B' e *ᵥ z))) := hz _
      _ = z ⬝ᵥ ((E.B' e * E.Xstar * E.B' e) *ᵥ z) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hsum : ∑ k : Fin d, (E.Qᵀ *ᵥ Pi.single k 1) ⬝ᵥ
      ((E.B' e * E.Xstar * E.B' e) *ᵥ (E.Qᵀ *ᵥ Pi.single k 1)) =
      (E.B' e * E.Xstar * E.B' e).trace := by
    have hterm (k : Fin d) : (E.Qᵀ *ᵥ Pi.single k 1) ⬝ᵥ
        ((E.B' e * E.Xstar * E.B' e) *ᵥ (E.Qᵀ *ᵥ Pi.single k 1)) =
        ∑ i : Fin E.d', ∑ j : Fin E.d',
          E.Q k i * ((E.B' e * E.Xstar * E.B' e) i j * E.Q k j) := by
      have hvec : E.Qᵀ *ᵥ Pi.single k 1 = fun j => E.Q k j := by
        ext j; rw [Matrix.mulVec_single_one]; rfl
      rw [hvec]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_comm]
    calc ∑ i : Fin E.d', ∑ k : Fin d, ∑ j : Fin E.d',
            E.Q k i * ((E.B' e * E.Xstar * E.B' e) i j * E.Q k j)
        = ∑ i : Fin E.d', ∑ j : Fin E.d',
            (E.B' e * E.Xstar * E.B' e) i j * ∑ k : Fin d, E.Qᵀ i k * E.Q k j := by
          refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply]; ring
      _ = (E.B' e * E.Xstar * E.B' e).trace := by
          simp_rw [← Matrix.mul_apply, E.Q_ortho, Matrix.one_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, mem_univ, ite_true]; rfl
  calc _ = (E.B' e * E.Xstar * E.B' e).trace := (Finset.sum_congr rfl fun k _ => hcol k).trans hsum
    _ = (E.Xstar * (E.B' e * E.B' e)).trace := by
          rw [Matrix.trace_mul_comm (E.B' e * E.Xstar) (E.B' e), ← Matrix.mul_assoc,
            Matrix.trace_mul_comm (E.B' e * E.B' e) E.Xstar]

open Classical in
/-- Finite generating set of nonzero integer columns of `B e` for `e ∈ E.S`. -/
@[expose] def gsetOf {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) : Finset (Fin d → ℤ) :=
  ((E.S.product Finset.univ).image fun p : Fin m × Fin d => fun i => B p.1 i p.2).filter (· ≠ 0)

theorem gset_span_eq {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) :
    (∀ g ∈ gsetOf E, (fun i => (g i : ℝ)) ∈ psdRangeSub B E.S) ∧
    Submodule.span ℝ {w : Fin d → ℝ | ∃ g ∈ gsetOf E, w = fun i => (g i : ℝ)} =
      psdRangeSub B E.S := by
  classical
  have hGmem : ∀ g ∈ gsetOf E, (fun i => (g i : ℝ)) ∈ psdRangeSub B E.S := fun g hg => by
    obtain ⟨p, hp, hpeq⟩ := mem_image.mp (mem_filter.mp hg).1
    have hvec : (fun i => (g i : ℝ)) = (B p.1).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single p.2 1 := by
      ext i; rw [← hpeq, Matrix.mulVec_single_one]; simp [Matrix.map_apply]
    exact hvec ▸ Submodule.mem_iSup_of_mem p.1
      (Submodule.mem_iSup_of_mem (mem_product.mp hp).1 ⟨Pi.single p.2 1, rfl⟩)
  refine ⟨hGmem, le_antisymm (Submodule.span_le.mpr fun w ⟨g, hg, hw⟩ => hw ▸ hGmem g hg)
    (iSup₂_le fun e he y ⟨x, hx⟩ => ?_)⟩
  have hxsum : x = ∑ k : Fin d, x k • Pi.single k (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [← hx, hxsum, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul]; refine Submodule.smul_mem _ _ ?_
  let colZ : Fin d → ℤ := fun i => B e i k
  have hcol : ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin (Pi.single k 1) = fun i => (colZ i : ℝ) := by
    ext i; rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; simp [colZ, Matrix.map_apply]
  rw [hcol]; by_cases hc : colZ = 0
  · rw [hc]; simp only [Pi.zero_apply, Int.cast_zero]
    exact Submodule.zero_mem
      (Submodule.span ℝ {w : Fin d → ℝ | ∃ g ∈ gsetOf E, w = fun i => (g i : ℝ)})
  · exact Submodule.subset_span ⟨colZ, mem_filter.mpr
      ⟨mem_image.mpr ⟨(e, k), mem_product.mpr ⟨he, mem_univ k⟩, rfl⟩, hc⟩, rfl⟩

private theorem greedy_snoc_li {d k : ℕ} {f : Fin k → (Fin d → ℤ)}
    (hfLI : LinearIndependent ℝ (fun j : Fin k => (fun i => (f j i : ℝ)))) {w : Fin d → ℤ}
    (hwU : (fun i => (w i : ℝ)) ∉ Submodule.span ℝ (Set.range fun t : Fin k =>
      (fun i => (f t i : ℝ)))) :
    LinearIndependent ℝ (fun j : Fin (k + 1) =>
      (fun i => (Fin.snoc (α := fun _ => Fin d → ℤ) f w j i : ℝ))) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  rw [Fin.sum_univ_castSucc] at hc
  have hcl : c (Fin.last k) = 0 := by
    by_contra hc0; apply hwU
    have h1 : c (Fin.last k) • (fun i => (w i : ℝ)) =
        - ∑ t : Fin k, c t.castSucc • (fun i => (f t i : ℝ)) :=
      eq_neg_of_add_eq_zero_right (by simpa [Fin.snoc_last] using hc)
    have h2 : (fun i => (w i : ℝ)) = (-((c (Fin.last k))⁻¹)) •
        ∑ t : Fin k, c t.castSucc • (fun i => (f t i : ℝ)) := by
      ext i; have hi := congrArg ((c (Fin.last k))⁻¹ * ·) (congrFun h1 i)
      simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Finset.sum_apply] at hi ⊢
      rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul, mul_neg] at hi
      exact hi.trans (by simp [neg_mul])
    rw [h2]; exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩))
  rw [hcl, zero_smul, add_zero] at hc
  intro j; cases j using Fin.lastCases with
  | last => exact hcl
  | cast t =>
    exact Fintype.linearIndependent_iff.mp hfLI _ (by simpa [Fin.snoc_castSucc] using hc) t

private theorem greedy_extend_step {d m k : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) (hk : k + 1 ≤ E.d') (f : Fin k → (Fin d → ℤ))
    (hfG : ∀ j, f j ∈ gsetOf E)
    (hfLI : LinearIndependent ℝ (fun j : Fin k => (fun i => (f j i : ℝ))))
    (hfMono : Monotone fun j => xNormSq E fun i => (f j i : ℝ))
    (hfMin : ∀ (j : Fin k) (w : Fin d → ℤ), w ∈ gsetOf E →
      (fun i => (w i : ℝ)) ∉ Submodule.span ℝ (Set.range fun t : Fin j.val =>
        (fun i => (f ⟨t.val, t.isLt.trans j.isLt⟩ i : ℝ))) →
      xNormSq E (fun i => (f j i : ℝ)) ≤ xNormSq E (fun i => (w i : ℝ))) :
    ∃ g : Fin (k + 1) → (Fin d → ℤ), (∀ j, g j ∈ gsetOf E) ∧
      LinearIndependent ℝ (fun j : Fin (k + 1) => (fun i => (g j i : ℝ))) ∧
      (Monotone fun j => xNormSq E fun i => (g j i : ℝ)) ∧
      ∀ (j : Fin (k + 1)) (w : Fin d → ℤ), w ∈ gsetOf E →
        (fun i => (w i : ℝ)) ∉ Submodule.span ℝ (Set.range fun t : Fin j.val =>
          (fun i => (g ⟨t.val, t.isLt.trans j.isLt⟩ i : ℝ))) →
        xNormSq E (fun i => (g j i : ℝ)) ≤ xNormSq E (fun i => (w i : ℝ)) := by
  classical
  let U := Submodule.span ℝ (Set.range fun t : Fin k => (fun i => (f t i : ℝ)))
  let C := (gsetOf E).filter fun w => (fun i => (w i : ℝ)) ∉ U
  have hCne : C.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hsub : psdRangeSub B E.S ≤ U := (gset_span_eq E).2 ▸ Submodule.span_le.mpr
      fun _ ⟨w, hw, hwEq⟩ => by_contra fun hn =>
        absurd (mem_filter.mpr ⟨hw, hwEq ▸ hn⟩) (h0 ▸ Finset.notMem_empty w)
    have hUle : Module.finrank ℝ U ≤ k :=
      (finrank_range_le_card (R := ℝ) (b := fun t : Fin k => (fun i => (f t i : ℝ)))).trans_eq
        (Fintype.card_fin k)
    linarith [Submodule.finrank_mono hsub, E.d'_eq]
  obtain ⟨w, hwC, hwMin⟩ := C.exists_min_image (fun u => xNormSq E fun i => (u i : ℝ)) hCne
  obtain ⟨hwG, hwU⟩ := mem_filter.mp hwC
  let g : Fin (k + 1) → (Fin d → ℤ) := Fin.snoc (α := fun _ => Fin d → ℤ) f w
  refine ⟨g, fun j => ?_, greedy_snoc_li hfLI hwU, fun i j hij => ?_, fun j u huG huN => ?_⟩
  · cases j using Fin.lastCases with
    | last => simpa [g] using hwG
    | cast t => simpa [g] using hfG t
  · cases j using Fin.lastCases with
    | last => cases i using Fin.lastCases with
      | last => exact le_rfl
      | cast i' =>
        have hsub : Submodule.span ℝ (Set.range fun t : Fin i'.val =>
            (fun a => (f ⟨t.val, t.isLt.trans i'.isLt⟩ a : ℝ))) ≤ U :=
          Submodule.span_le.mpr (Set.range_subset_iff.mpr fun t =>
            Submodule.subset_span ⟨⟨t.val, Nat.lt_trans t.isLt i'.isLt⟩, rfl⟩)
        simpa [g, Fin.snoc_castSucc, Fin.snoc_last] using hfMin i' w hwG fun hm => hwU (hsub hm)
    | cast j' => cases i using Fin.lastCases with
      | last => exact absurd hij (not_le_of_gt (Fin.castSucc_lt_last j'))
      | cast i' => simpa [g, Fin.snoc_castSucc] using hfMono (Fin.castSucc_le_castSucc_iff.mp hij)
  · cases j using Fin.lastCases with
    | last =>
      have hEq : (fun t : Fin (Fin.last k).val => fun i =>
          (g ⟨t.val, t.isLt.trans (Fin.last k).isLt⟩ i : ℝ)) =
          fun t : Fin k => fun i => (f t i : ℝ) := by
        ext t i; dsimp only [g, Fin.snoc]; rw [dite_eq_left (by simp)]; rfl
      simp only [g, Fin.snoc_last]; rw [hEq] at huN; exact hwMin u (mem_filter.mpr ⟨huG, huN⟩)
    | cast j' =>
      have hEq : (fun t : Fin j'.castSucc.val => fun i =>
          (g ⟨t.val, t.isLt.trans j'.castSucc.isLt⟩ i : ℝ)) =
          fun t : Fin j'.val => fun i => (f ⟨t.val, t.isLt.trans j'.isLt⟩ i : ℝ) := by
        ext t i; dsimp only [g, Fin.snoc]; rw [dite_eq_left (Nat.lt_trans t.isLt j'.isLt)]; rfl
      simp only [g, Fin.snoc_castSucc]; rw [hEq] at huN; exact hfMin j' u huG huN

/-- Greedy minimum-`xNormSq` linearly independent prefix of integer generators. -/
theorem exists_greedy_prefix {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) :
    ∀ k : ℕ, k ≤ E.d' → ∃ g : Fin k → (Fin d → ℤ),
      (∀ j, g j ∈ gsetOf E) ∧
      LinearIndependent ℝ (fun j : Fin k => (fun i => (g j i : ℝ))) ∧
      (Monotone fun j => xNormSq E fun i => (g j i : ℝ)) ∧
      ∀ (j : Fin k) (w : Fin d → ℤ), w ∈ gsetOf E →
        (fun i => (w i : ℝ)) ∉ Submodule.span ℝ (Set.range fun t : Fin j.val =>
          (fun i => (g ⟨t.val, t.isLt.trans j.isLt⟩ i : ℝ))) →
        xNormSq E (fun i => (g j i : ℝ)) ≤ xNormSq E (fun i => (w i : ℝ)) := by
  intro k hk; induction k with
  | zero => exact ⟨Fin.elim0, fun j => Fin.elim0 j, linearIndependent_empty_type,
      fun a => Fin.elim0 a, fun j => Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨f, hfG, hfLI, hfMono, hfMin⟩ := ih (Nat.le_of_succ_le hk)
    exact greedy_extend_step E hk f hfG hfLI hfMono hfMin

private theorem hadamard_det_sq_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) :
    A.det ^ 2 ≤ (n : ℝ) ^ n * C ^ (2 * n) := by
  by_cases hdet : A.det = 0
  · rw [hdet, zero_pow two_ne_zero]; positivity
  have hM : (Aᵀ * A).PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]) fun v hv => by
    have hAv : A *ᵥ v ≠ 0 := fun h0 => hv <| by
      rw [← one_mulVec v, ← nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet),
        ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have hdot : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simpa [star_trivial, hdot] using lt_of_le_of_ne (dotProduct_self_star_nonneg (A *ᵥ v))
      (Ne.symm fun h0 => hAv (dotProduct_self_eq_zero.mp h0))
  have hdiag (j : Fin n) : (Aᵀ * A) j j ≤ (n : ℝ) * C ^ 2 := by
    rw [Matrix.mul_apply]
    calc ∑ i : Fin n, Aᵀ j i * A i j = ∑ i : Fin n, A i j ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, sq]
      _ ≤ ∑ _i : Fin n, C ^ 2 := Finset.sum_le_sum fun i _ =>
          sq_le_sq' (by linarith [abs_le.mp (hA i j)]) (abs_le.mp (hA i j)).2
      _ = (n : ℝ) * C ^ 2 := by simp
  have hhad := hadamard_det_le_prod_diag_of_posDef hM
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at hhad
  refine hhad.trans ((Finset.prod_le_prod₀ (fun j _ => (hM.diag_pos).le)
    fun j _ => hdiag j).trans_eq ?_)
  rw [Finset.prod_const, card_univ, Fintype.card_fin, mul_pow, ← pow_mul]

private theorem gtg_posDef_det_ge_one {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) (g : Fin E.d' → (Fin d → ℤ))
    (hgW : ∀ j, (fun i => (g j i : ℝ)) ∈ psdRangeSub B E.S)
    (hgLI : LinearIndependent ℝ (fun j : Fin E.d' => (fun i => (g j i : ℝ)))) :
    let G := E.Qᵀ * (Matrix.of fun i j => (g j i : ℝ))
    (∀ v, G *ᵥ v = 0 → v = 0) ∧ (1 : ℝ) ≤ (Gᵀ * G).det := by
  intro G
  let G_int : Matrix (Fin d) (Fin E.d') ℤ := Matrix.of fun i j => g j i
  let G_hat : Matrix (Fin d) (Fin E.d') ℝ := G_int.map Int.cast
  have hGeq : G = E.Qᵀ * G_hat := rfl
  have hQG : E.Q * G = G_hat := by
    ext i j; simpa [hGeq, G_hat, G_int, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Finset.mul_sum] using congrFun (E.Q_proj_eq _ (hgW j)) i
  have hGtG : Gᵀ * G = (G_intᵀ * G_int).map Int.cast := by
    have h1 : Gᵀ * G = G_hatᵀ * G_hat := by
      calc Gᵀ * G = G_hatᵀ * (E.Q * G) := by
            rw [hGeq, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = G_hatᵀ * G_hat := by rw [hQG]
    rw [h1]; ext i j; simp [G_hat, Matrix.mul_apply]
  have hGmul {v : Fin E.d' → ℝ} (hv : G *ᵥ v = 0) : v = 0 := by
    have h0 : G_hat *ᵥ v = 0 := by rw [← hQG, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    exact funext (Fintype.linearIndependent_iff.mp hgLI v <| by
      ext i; simpa [G_hat, G_int, Matrix.mulVec, dotProduct, mul_comm] using congrFun h0 i)
  have hGtG_pd : (Gᵀ * G).PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]) fun v hv => by
    have hGv : G *ᵥ v ≠ 0 := fun h => hv (hGmul h)
    have hd : v ⬝ᵥ ((Gᵀ * G) *ᵥ v) = (G *ᵥ v) ⬝ᵥ (G *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simpa [star_trivial, hd] using lt_of_le_of_ne (dotProduct_self_star_nonneg (G *ᵥ v))
      (Ne.symm fun h => hGv (dotProduct_self_eq_zero.mp h))
  have hmap : ((G_intᵀ * G_int).map Int.cast).det = ((G_intᵀ * G_int).det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) (G_intᵀ * G_int)).symm
  have hpos : (0 : ℤ) < (G_intᵀ * G_int).det := by
    have h := hGtG_pd.det_pos; rw [hGtG, hmap] at h; exact Int.cast_pos.mp h
  have h1 : (1 : ℝ) ≤ ((G_intᵀ * G_int).det : ℝ) := by
    exact_mod_cast (by omega : (1 : ℤ) ≤ (G_intᵀ * G_int).det)
  exact ⟨fun _ => hGmul, by rwa [← hmap, ← hGtG] at h1⟩

/-- Sum of `log ‖g_j‖_{X*}^2` is nonnegative for any integer basis of `psdRangeSub B E.S`. -/
theorem sum_log_xNormSq_nonneg {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) (g : Fin E.d' → (Fin d → ℤ))
    (hgW : ∀ j, (fun i => (g j i : ℝ)) ∈ psdRangeSub B E.S)
    (hgLI : LinearIndependent ℝ (fun j : Fin E.d' => (fun i => (g j i : ℝ)))) :
    0 ≤ ∑ j : Fin E.d', Real.log (xNormSq E fun i => (g j i : ℝ)) := by
  let G_hat : Matrix (Fin d) (Fin E.d') ℝ := Matrix.of fun i j => (g j i : ℝ)
  let G : Matrix (Fin E.d') (Fin E.d') ℝ := E.Qᵀ * G_hat
  obtain ⟨hGmul, hdet_ge1⟩ := gtg_posDef_det_ge_one E g hgW hgLI
  have hXt : E.Xstarᵀ = E.Xstar := E.Xstar_posDef.1.eq
  have hsymm : (Gᵀ * E.Xstar * G)ᵀ = Gᵀ * E.Xstar * G := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hXt, Matrix.mul_assoc]
  have hM : (Gᵀ * E.Xstar * G).PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsymm)
    fun v hv => by
      have hd : v ⬝ᵥ ((Gᵀ * E.Xstar * G) *ᵥ v) = (G *ᵥ v) ⬝ᵥ (E.Xstar *ᵥ (G *ᵥ v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
          vecMul_transpose]
      simpa [star_trivial, hd] using E.Xstar_posDef.dotProduct_mulVec_pos fun h => hv (hGmul v h)
  have hdiag (j : Fin E.d') : (Gᵀ * E.Xstar * G) j j = xNormSq E (fun i => (g j i : ℝ)) := by
    have hGj : G *ᵥ Pi.single j 1 = E.Qᵀ *ᵥ (fun i => (g j i : ℝ)) := by
      dsimp only [G]; rw [← Matrix.mulVec_mulVec]; congr 1
      ext i; rw [Matrix.mulVec_single_one]; simp [G_hat]
    have he1 : (Gᵀ * E.Xstar * G) j j =
        Pi.single j (1 : ℝ) ⬝ᵥ ((Gᵀ * E.Xstar * G) *ᵥ Pi.single j 1) := by
      rw [Matrix.mulVec_single_one, single_dotProduct, one_mul, col_apply]
    rw [he1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, hGj, xNormSq]
  have hdetM : (Gᵀ * E.Xstar * G).det = (Gᵀ * G).det := by
    rw [Matrix.det_mul, Matrix.det_mul, E.Xstar_det, mul_one, ← Matrix.det_mul]
  have hprod : 1 ≤ ∏ j : Fin E.d', xNormSq E (fun i => (g j i : ℝ)) := hdet_ge1.trans
    (hdetM ▸ (hadamard_det_le_prod_diag_of_posDef hM).trans_eq
      (Finset.prod_congr rfl fun j _ => hdiag j))
  have hlog := Real.log_prod (s := Finset.univ)
    (f := fun j : Fin E.d' => xNormSq E fun i => (g j i : ℝ))
    fun j _ => (xNormSq_pos E (hgW j) (fun h0 => hgLI.ne_zero j (by simpa using h0))).ne'
  exact hlog ▸ Real.log_nonneg hprod

private theorem xNormSq_sum_le {d m n : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) (α : Fin n → ℝ) (u : Fin n → (Fin d → ℝ)) :
    xNormSq E (∑ j : Fin n, α j • u j) ≤
      (n : ℝ) * ∑ j : Fin n, α j ^ 2 * xNormSq E (u j) := by
  have hcs (i j : Fin n) :
      |(E.Qᵀ *ᵥ u i) ⬝ᵥ (E.Xstar *ᵥ (E.Qᵀ *ᵥ u j))| ≤
        Real.sqrt (xNormSq E (u i)) * Real.sqrt (xNormSq E (u j)) :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by
      rw [mul_pow, Real.sq_sqrt (xNormSq_nonneg E (u i)), Real.sq_sqrt (xNormSq_nonneg E (u j))]
      exact xNormSq_bilinear_cs E (u i) (u j)) (by positivity))
  have hexp : xNormSq E (∑ j : Fin n, α j • u j) =
      ∑ i : Fin n, ∑ j : Fin n, α i * α j * ((E.Qᵀ *ᵥ u i) ⬝ᵥ (E.Xstar *ᵥ (E.Qᵀ *ᵥ u j))) := by
    simp only [xNormSq, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, sum_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 : xNormSq E (∑ j : Fin n, α j • u j) ≤
      (∑ j : Fin n, |α j| * Real.sqrt (xNormSq E (u j))) ^ 2 := by
    rw [hexp, sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    calc |α i| * |α j| * |(E.Qᵀ *ᵥ u i) ⬝ᵥ (E.Xstar *ᵥ (E.Qᵀ *ᵥ u j))|
        ≤ (|α i| * |α j|) * (Real.sqrt (xNormSq E (u i)) * Real.sqrt (xNormSq E (u j))) :=
            mul_le_mul_of_nonneg_left (hcs i j) (by positivity)
      _ = _ := by ring
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ))
    (fun j => |α j| * Real.sqrt (xNormSq E (u j)))
  simp only [one_mul, one_pow, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, mul_pow, sq_abs] at h2
  refine h1.trans (h2.trans_eq (by
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [Real.sq_sqrt (xNormSq_nonneg E (u j))]))

private theorem exists_full_rank_int_submatrix {d d' : ℕ} (g : Fin d' → (Fin d → ℤ))
    (hgLI : LinearIndependent ℝ (fun j : Fin d' => (fun i => (g j i : ℝ)))) :
    ∃ r₀ : Fin d' → Fin d, ((Matrix.of fun i j => g j i).submatrix r₀ id).det ≠ 0 := by
  let G_int : Matrix (Fin d) (Fin d') ℤ := Matrix.of fun i j => g j i
  let G_hat : Matrix (Fin d) (Fin d') ℝ := G_int.map Int.cast
  have hrank : G_hat.rank = d' := by
    rw [← Matrix.finrank_span_range_col]
    have hli : LinearIndependent ℝ G_hat.col := by convert hgLI using 1; ext j i; rfl
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  obtain ⟨r, c, hr, hc, hdet⟩ := Matrix.exists_submatrix_det_ne_zero G_hat
  let e : Fin d' ≃ Fin G_hat.rank := finCongr hrank.symm
  let ec : Fin d' ≃ Fin d' := Equiv.ofBijective (c ∘ e)
    ((Fintype.bijective_iff_injective_and_card (c ∘ e)).mpr ⟨hc.comp e.injective, rfl⟩)
  let A_int : Matrix (Fin d') (Fin d') ℤ := G_int.submatrix (r ∘ e) id
  have hAdet : (A_int.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    have hsub : G_hat.submatrix (r ∘ e) (c ∘ e) = (A_int.map Int.cast).submatrix id ec := rfl
    have hnz : (G_hat.submatrix (r ∘ e) (c ∘ e)).det ≠ 0 := by
      have heq := Matrix.det_submatrix_equiv_self e (fun i j => (G_hat.submatrix r c) i j)
      simpa [Matrix.submatrix_apply] using heq ▸ hdet
    rw [hsub, ← Matrix.det_transpose,
      show ((A_int.map (Int.cast : ℤ → ℝ)).submatrix id ec)ᵀ =
        (A_int.map Int.cast)ᵀ.submatrix ec id by rfl,
      Matrix.det_permute ec _, Matrix.det_transpose] at hnz
    exact right_ne_zero_of_mul hnz
  refine ⟨r ∘ e, fun h0 => hAdet ?_⟩
  change ((Int.castRingHom ℝ).mapMatrix A_int).det = 0
  rw [← RingHom.map_det, h0, map_zero]

/-- Cramer + Hadamard norm bound for any `w ∈ gsetOf E` in the greedy basis. -/
theorem cramer_xNormSq_le {d m K₁ : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) {g : Fin E.d' → (Fin d → ℤ)} (hgG : ∀ j, g j ∈ gsetOf E)
    (hgLI : LinearIndependent ℝ (fun j : Fin E.d' => (fun i => (g j i : ℝ))))
    (hgMono : Monotone fun j => xNormSq E fun i => (g j i : ℝ))
    {w : Fin d → ℤ} (hwG : w ∈ gsetOf E) (hKB : ∀ u ∈ gsetOf E, ∀ i, |u i| ≤ K₁) :
    xNormSq E (fun i => (w i : ℝ)) ≤
      (E.d' : ℝ) ^ 2 * ((E.d' : ℝ) * (K₁ : ℝ) ^ 2) ^ E.d' *
        xNormSq E (fun i => (g ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩ i : ℝ)) := by
  classical
  obtain ⟨r₀, hAdet⟩ := exists_full_rank_int_submatrix g hgLI
  let G_int : Matrix (Fin d) (Fin E.d') ℤ := Matrix.of fun i j => g j i
  let A_int : Matrix (Fin E.d') (Fin E.d') ℤ := G_int.submatrix r₀ id
  have hw_span : (fun i => (w i : ℝ)) ∈
      Submodule.span ℝ (Set.range fun j : Fin E.d' => (fun i => (g j i : ℝ))) := by
    have hS : Submodule.span ℝ (Set.range fun j : Fin E.d' => (fun i => (g j i : ℝ))) =
        psdRangeSub B E.S := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => (gset_span_eq E).1 (g j) (hgG j)))
      (by rw [finrank_span_eq_card hgLI, Fintype.card_fin, E.d'_eq])
    exact hS ▸ (gset_span_eq E).1 w hwG
  obtain ⟨α, hα⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hw_span
  let b_int : Fin E.d' → ℤ := fun t => w (r₀ t)
  have hsys : (A_int.map (Int.cast : ℤ → ℝ)) *ᵥ α = fun t => (b_int t : ℝ) := by
    ext t; simpa [A_int, G_int, b_int, Matrix.mulVec, dotProduct, mul_comm] using
      congrFun hα (r₀ t)
  have hcramer := Matrix.map_cramer_eq_det_smul (Int.castRingHom ℝ) hsys
  have hAdet_ge : (1 : ℝ) ≤ |((A_int.det : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hAdet
  have hα_sq (j : Fin E.d') : α j ^ 2 ≤ ((E.d' : ℝ) * (K₁ : ℝ) ^ 2) ^ E.d' := by
    have heq : (A_int.det : ℝ) * α j = (Matrix.cramer A_int b_int j : ℝ) := by
      simpa using (congrFun hcramer j).symm
    have hcb : ∀ u v : Fin E.d',
        |((A_int.updateCol j b_int).map (Int.cast : ℤ → ℝ)) u v| ≤ K₁ := fun u v => by
      rw [Matrix.map_apply, Matrix.updateCol_apply]; split_ifs
      · exact_mod_cast hKB w hwG (r₀ u)
      · exact_mod_cast hKB (g v) (hgG v) (r₀ u)
    have hhad := hadamard_det_sq_le ((A_int.updateCol j b_int).map (Int.cast : ℤ → ℝ))
      (Nat.cast_nonneg _) hcb
    change (((Int.castRingHom ℝ).mapMatrix (A_int.updateCol j b_int)).det) ^ 2 ≤ _ at hhad
    rw [← RingHom.map_det, ← Matrix.cramer_apply, pow_mul, ← mul_pow, Int.coe_castRingHom] at hhad
    have hsq1 : (1 : ℝ) ≤ (A_int.det : ℝ) ^ 2 := by nlinarith [sq_abs (A_int.det : ℝ), hAdet_ge]
    have h1 : α j ^ 2 ≤ ((A_int.cramer b_int j : ℤ) : ℝ) ^ 2 := by
      have hmul : (A_int.det : ℝ) ^ 2 * α j ^ 2 = ((A_int.cramer b_int j : ℤ) : ℝ) ^ 2 := by
        rw [← mul_pow, heq]
      nlinarith [sq_nonneg (α j)]
    exact h1.trans hhad
  have hx := xNormSq_sum_le E α (fun j i => (g j i : ℝ))
  rw [show (∑ j : Fin E.d', α j • (fun i => (g j i : ℝ))) = (fun i => (w i : ℝ)) from
    funext fun i => congrFun hα i] at hx
  let lastJ : Fin E.d' := ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩
  have hsum : ∑ j : Fin E.d', α j ^ 2 * xNormSq E (fun i => (g j i : ℝ)) ≤
      ∑ _j : Fin E.d', ((E.d' : ℝ) * (K₁ : ℝ) ^ 2) ^ E.d' *
        xNormSq E (fun i => (g lastJ i : ℝ)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul (hα_sq j)
      (hgMono (Fin.mk_le_mk.mpr (by have := j.isLt; omega) : j ≤ lastJ))
      (xNormSq_nonneg E _) (by positivity)
  refine hx.trans ((mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans_eq ?_)
  simp [lastJ, Finset.sum_const, card_univ, Fintype.card_fin, sq]; ring

end WeightLattice

end Cslib.Matrix
