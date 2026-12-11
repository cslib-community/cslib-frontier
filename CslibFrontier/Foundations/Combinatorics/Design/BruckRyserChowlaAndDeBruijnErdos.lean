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
import Mathlib.Algebra.Order.Chebyshev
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
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bruck–Ryser–Chowla, Schützenberger, `PG(2, F)` / Paley Designs, Fisher–Majumdar, & de Bruijn–Erdős

This module develops classical combinatorial design theory and extremal incidence geometry purely
over `ℕ`, `ℤ`, `ℚ`, and finite fields `F` (strictly without `Real`, enforced by
`assert_not_exists Real`):

1. **Symmetric `(v, k, λ)` designs, Ryser duality, determinant, and Schützenberger (1949):**
   Ryser's duality theorem (`IsSymmetricDesign.mul_pred_and_dual`), the Gram determinant formula
   `(A * Aᵀ).det = k² (k - λ)^(v - 1)` (`IsSymmetricDesign.det_designIncMatrix_mul_transpose`),
   Schützenberger's even-`v` square criterion (`schutzenberger_isSquare_sub_of_even`), and explicit
   exclusions of `(22, 7, 2)`, `(34, 12, 4)`, and `(46, 10, 2)`.
2. **Elementary `ℚ`/`ℤ` Bruck–Ryser–Chowla (1949/1950) and projective plane nonexistence:**
   Lagrange four-square matrix elimination (`bruck_ryser_chowla_odd`, without `Real` or
   Hasse–Minkowski), exclusions of `(29, 8, 2)` and `(43, 15, 5)`, Davenport–Cassels two-square
   descent (`exists_nat_sq_add_sq_of_int_sq_eq`), the Bruck–Ryser projective plane theorem
   (`bruck_ryser_projective_plane`), and exclusions of orders `n = 6, 14, 21, 22` and all
   `n ≡ 1, 2 (mod 4)` with odd multiplicity of a prime `p ≡ 3 (mod 4)`.
3. **Desarguesian `PG(2, F)`, Reiman's `K_{2,2}`-free bound, and Paley Hadamard designs:**
   Quotient-free `pg2Inc F` over every finite field `F` (`isProjectivePlaneDesign_pg2Inc`),
   pure-`ℕ` Reiman inequality with exact projective-plane equality characterization
   (`reiman_sq_card_inc_le_and_eq_iff`), and Paley `(p, (p - 1)/2, (p - 3)/4)` symmetric designs
   and Type-I Hadamard matrices for all primes `p` with `p % 4 = 3`
   (`isSymmetricDesign_paleyDesignInc`).
4. **Fisher (1940), Majumdar (1953) nonuniform Fisher, and de Bruijn–Erdős (1948):**
   Majumdar's nonuniform Fisher inequality (`majumdar_card_le_of_card_inter_eq`), Fisher's BIBD
   parameter laws and `v ≤ b` (`IsBIBD.params_and_fisher_le`), and Conway's proof of the
   de Bruijn–Erdős linear space inequality with complete near-pencil / projective-plane equality
   characterization (`de_bruijn_erdos_le_and_eq_iff`).

This module complements `CslibFrontier.Foundations.Combinatorics.SetFamily.Oddtown` (which proves
the uniform Fisher inequality via `CslibFrontier.Foundations.LinearAlgebra.Matrix.UniformGram`) by
establishing the nonuniform Fisher theorem of Majumdar (1953) and full symmetric-design and
linear-space structure, and is distinct from Nisan–Wigderson bounded-intersection designs in
`CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon` and sign-orthogonal matrices in
`CslibFrontier.Foundations.Combinatorics.Design.OrthogonalSignDesign`.

## Main definitions

* `Cslib.Combinatorics.Design.designIncMatrix`: `{0, 1}` point–block incidence matrix over a
  commutative ring.
* `Cslib.Combinatorics.Design.IsSymmetricDesign`: symmetric `(v, k, λ)` block design.
* `Cslib.Combinatorics.Design.IsProjectivePlaneDesign`: finite projective plane of order `n`,
  defined as a symmetric `(n² + n + 1, n + 1, 1)` design.
* `Cslib.Combinatorics.Design.PG2Coord`, `Cslib.Combinatorics.Design.pg2Vec`,
  `Cslib.Combinatorics.Design.pg2Inc`: quotient-free Desarguesian projective plane `PG(2, F)`.
* `Cslib.Combinatorics.Design.paleyDesignInc`, `Cslib.Combinatorics.Design.paleyHadamardMatrix`:
  Paley quadratic-residue symmetric design and bordered Type-I Hadamard matrix.
* `Cslib.Combinatorics.Design.IsBIBD`: general `(v, b, r, k, λ)` balanced incomplete block design.
* `Cslib.Combinatorics.Design.IsFiniteLinearSpace`, `Cslib.Combinatorics.Design.IsNearPencil`,
  `Cslib.Combinatorics.Design.IsProjectivePlaneSpace`: finite linear spaces and the two extremal
  equality families of de Bruijn–Erdős.

## Main results

* `Cslib.Combinatorics.Design.IsSymmetricDesign.mul_pred_and_dual`: Ryser's duality and parameter
  law `k (k - 1) = λ (v - 1)`.
* `Cslib.Combinatorics.Design.IsSymmetricDesign.det_designIncMatrix_mul_transpose`,
  `Cslib.Combinatorics.Design.IsSymmetricDesign.det_designIncMatrix_sq`: exact Gram and square
  determinant formulas for symmetric design incidence matrices.
* `Cslib.Combinatorics.Design.schutzenberger_isSquare_sub_of_even`,
  `Cslib.Combinatorics.Design.not_exists_isSymmetricDesign_schutzenberger_triples`: Schützenberger's
  even-`v` theorem and explicit exclusions.
* `Cslib.Combinatorics.Design.bruck_ryser_chowla_odd`,
  `Cslib.Combinatorics.Design.not_exists_isSymmetricDesign_29_8_2_and_43_15_5`: elementary `ℚ`/`ℤ`
  Bruck–Ryser–Chowla theorem for odd `v` and non-projective exclusions.
* `Cslib.Combinatorics.Design.exists_nat_sq_add_sq_of_int_sq_eq`,
  `Cslib.Combinatorics.Design.bruck_ryser_projective_plane`,
  `Cslib.Combinatorics.Design.not_isProjectivePlaneDesign_of_prime_three_mod_four`,
  `Cslib.Combinatorics.Design.not_isProjectivePlaneDesign_small_orders`: Davenport–Cassels descent,
  the Bruck–Ryser projective plane theorem, and infinite and concrete nonexistence families.
* `Cslib.Combinatorics.Design.isProjectivePlaneDesign_pg2Inc`: Desarguesian `PG(2, F)` realizes
  a projective plane of order `|F|` and exact Reiman equality.
* `Cslib.Combinatorics.Design.reiman_sq_card_inc_le_and_eq_iff`: pure-`ℕ` Reiman `K_{2,2}`-free
  bound with projective-plane equality characterization.
* `Cslib.Combinatorics.Design.isSymmetricDesign_paleyDesignInc`: Paley symmetric design and
  Type-I Hadamard orthogonality for all primes `p ≡ 3 (mod 4)`.
* `Cslib.Combinatorics.Design.majumdar_card_le_of_card_inter_eq`: Majumdar's nonuniform Fisher
  inequality.
* `Cslib.Combinatorics.Design.IsBIBD.params_and_fisher_le`: Fisher's BIBD parameter laws and
  `v ≤ b`.
* `Cslib.Combinatorics.Design.IsNearPencil.card`,
  `Cslib.Combinatorics.Design.de_bruijn_erdos_le_and_eq_iff`: de Bruijn–Erdős linear space
  inequality and complete equality characterization.

## References

* R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. 12 (1933), 311–320.
* R. A. Fisher, *An examination of the different possible solutions of a problem in incomplete
  blocks*, Ann. Eugenics 10 (1940), 52–75.
* N. G. de Bruijn and P. Erdős, *On a combinatorial problem*, Indag. Math. 10 (1948), 421–423.
* R. H. Bruck and H. J. Ryser, *The nonexistence of certain finite projective planes*,
  Canad. J. Math. 1 (1949), 88–93.
* M.-P. Schützenberger, *A non-existence theorem for an infinite family of symmetrical block
  designs*, Ann. Eugenics 14 (1949), 286–287.
* S. Chowla and H. J. Ryser, *Combinatorial problems*, Canad. J. Math. 2 (1950), 93–99.
* K. N. Majumdar, *On some theorems in combinatorics relating to incomplete block designs*,
  Ann. Math. Statist. 24 (1953), 377–389.
* [I. Reiman, *Über ein Problem von K. Zarankiewicz*][Reiman1958].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Design

open scoped BigOperators Matrix

/-! ### 1. Symmetric `(v, k, λ)` designs, Ryser duality, determinant, & Schützenberger (1949) -/

/-- `{0, 1}` point–block incidence matrix over any commutative ring `R`. -/
@[expose] def designIncMatrix (R : Type*) [CommRing R] {P : Type*} {B : Type*}
    (inc : P → B → Bool) : Matrix P B R :=
  Matrix.of fun p b => if inc p b = true then 1 else 0

/-- A symmetric `(v, k, lam)` block design on finite types `P, B` (`|P| = |B| = v`, every block of
size `k`, every two distinct blocks meeting in `lam` points). -/
structure IsSymmetricDesign {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    (inc : P → B → Bool) (v k lam : ℕ) : Prop where
  card_points : Fintype.card P = v
  card_blocks : Fintype.card B = v
  card_block : ∀ b : B, (Finset.univ.filter fun p : P => inc p b = true).card = k
  card_inter : ∀ b₁ b₂ : B, b₁ ≠ b₂ →
    (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card = lam

/-- A finite projective plane of order `n` (`n ≥ 2` for nondegenerate planes): a symmetric
`(n² + n + 1, n + 1, 1)` block design. -/
@[expose] def IsProjectivePlaneDesign {P : Type*} {B : Type*} [Fintype P] [Fintype B]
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
    {P : Type*} {B : Type*} [Fintype P] [Fintype B] [DecidableEq B]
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
    {P : Type*} {B : Type*} [Fintype P] [Fintype B]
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
  have htri {c : R} :
      (Matrix.of fun i j : Fin (m + 1) =>
        if i = j then (1 : R) else if j = 0 then c else 0).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    simp [ne_of_lt hlt, Fin.ne_zero_of_lt hlt]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L htri]
    exact Finset.prod_eq_one fun i _ => by simp [L]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U htri]
    exact Finset.prod_eq_one fun i _ => by simp [U]
  have hLM (i j : Fin (m + 1)) : (L * M) i j =
      if i = 0 then M 0 j else M i j - M 0 j := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    by_cases hi : i = 0
    · subst hi
      simp [L, (Fin.succ_ne_zero _).symm]
    · have hsum : ∑ k : Fin m, L i k.succ * M k.succ j = M i j := by
        obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi
        rw [Finset.sum_eq_single i']
        · simp [L]
        · intro k _ hki
          simp [L, Fin.succ_inj.ne.mpr hki.symm]
        · intro h
          exact absurd (Finset.mem_univ _) h
      simp only [hi, ↓reduceIte, hsum]
      simp [L, hi, sub_eq_add_neg, add_comm]
  have hLMU (i j : Fin (m + 1)) : (L * M * U) i j =
      if j = 0 then (if i = 0 then a + ((m + 1 : ℕ) : R) * b else 0)
      else if i = 0 then b else if i = j then a else 0 := by
    rw [Matrix.mul_apply]
    by_cases hj : j = 0
    · subst hj
      have hU0 : ∀ k : Fin (m + 1), U k 0 = 1 := fun k => by
        by_cases hk : k = 0 <;> simp [U, hk]
      simp_rw [hU0, mul_one, hLM]
      rw [Fin.sum_univ_succ]
      by_cases hi : i = 0
      · subst hi
        simp [M, allOnes, (Fin.succ_ne_zero _).symm, Nat.cast_add]
        ring
      · obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi
        have htail : ∑ k : Fin m, (M i'.succ k.succ - M 0 k.succ) = a := by
          rw [Finset.sum_eq_single i']
          · simp [M, allOnes, (Fin.succ_ne_zero _).symm]
          · intro k _ hki
            simp [M, allOnes, Fin.succ_inj.ne.mpr hki.symm, (Fin.succ_ne_zero _).symm]
          · intro h
            exact absurd (Finset.mem_univ _) h
        simp only [Fin.succ_ne_zero, ↓reduceIte, htail]
        simp [M, allOnes]
    · rw [Finset.sum_eq_single j]
      · simp only [U, Matrix.of_apply, ↓reduceIte, mul_one, hj]
        rw [hLM]
        simp only [M, allOnes, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul, mul_one, Ne.symm hj, ↓reduceIte, mul_zero, zero_add]
        by_cases hi : i = 0
        · simp [hi]
        · by_cases hij : i = j <;> simp [hi, hij]
      · intro k _ hkj
        simp [U, hkj, hj]
      · intro h
        exact absurd (Finset.mem_univ _) h
  have hLMU_tri : (L * M * U).BlockTriangular id := by
    intro i j hij
    have hgt : j < i := hij
    rw [hLMU]
    by_cases hj0 : j = 0 <;> simp [hj0, Fin.ne_zero_of_lt hgt, ne_of_gt hgt]
  have hdet_eq : (L * M * U).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, hL_det, hU_det, one_mul, mul_one]
  rw [← hdet_eq, Matrix.det_of_isUpperTriangular hLMU_tri, Fin.prod_univ_succ, hLMU 0 0]
  simp only [↓reduceIte]
  congr 1
  calc ∏ i : Fin m, (L * M * U) i.succ i.succ
      = ∏ _i : Fin m, a := Finset.prod_congr rfl fun i _ => by rw [hLMU]; simp
    _ = a ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem det_smul_one_add_smul_allOnes {ι : Type*} [Fintype ι] [DecidableEq ι]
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

private theorem mul_inv_smul_one_add_smul_allOnes {ι : Type*} [Fintype ι] [DecidableEq ι]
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
  · subst h
    simp only [↓reduceIte, mul_one]
    linear_combination ha1 - hc_eq
  · simp only [h, ↓reduceIte, mul_zero, zero_add]
    linear_combination -hc_eq

private theorem eq_one_and_mul_transpose_of_lam_zero {P : Type*} {B : Type*}
    [Fintype P] [Fintype B] [DecidableEq P] {inc : P → B → Bool} {v k : ℕ}
    (hD : IsSymmetricDesign inc v k 0) (hv : 1 ≤ v) (hk : 0 < k) :
    k = 1 ∧ designIncMatrix ℤ inc * (designIncMatrix ℤ inc).transpose = 1 := by
  let blk : B → Finset P := fun b => Finset.univ.filter fun p => inc p b = true
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset B) : Set B) blk := by
    intro b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    have hmem : p ∈ Finset.univ.filter (fun p : P => inc p b₁ = true ∧ inc p b₂ = true) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp₁).right, (Finset.mem_filter.mp hp₂).right⟩
    have h0 := hD.card_inter b₁ b₂ hne
    exact absurd (Finset.card_pos.mpr ⟨p, hmem⟩) (by omega)
  have hbiU_card : (Finset.univ.biUnion blk).card = v * k := by
    rw [Finset.card_biUnion hdisj]
    simp_rw [blk, hD.card_block, Finset.sum_const, Finset.card_univ, hD.card_blocks, smul_eq_mul]
  have hle : v * k ≤ v := by
    calc v * k = (Finset.univ.biUnion blk).card := hbiU_card.symm
      _ ≤ (Finset.univ : Finset P).card := Finset.card_le_card (Finset.subset_univ _)
      _ = v := by rw [Finset.card_univ, hD.card_points]
  have hk1 : k = 1 := by nlinarith
  have hbiU_univ : Finset.univ.biUnion blk = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, hD.card_points, hbiU_card, hk1, mul_one]
  refine ⟨hk1, ?_⟩
  ext p₁ p₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, designIncMatrix, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hp : p₁ = p₂
  · subst hp
    have hmem : p₁ ∈ Finset.univ.biUnion blk := hbiU_univ ▸ Finset.mem_univ p₁
    obtain ⟨b₀, _, hb₀⟩ := Finset.mem_biUnion.mp hmem
    have hb₀_true : inc p₁ b₀ = true := (Finset.mem_filter.mp hb₀).right
    rw [Finset.sum_eq_single b₀]
    · simp [hb₀_true]
    · intro b _ hne
      have hnot : inc p₁ b ≠ true := fun h =>
        Finset.disjoint_left.mp (hdisj (Finset.mem_univ b) (Finset.mem_univ b₀) hne)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, h⟩) hb₀
      simp [hnot]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : inc p₁ b = true
    · have h2 : inc p₂ b ≠ true := fun h2 => by
        have hsub : ({p₁, p₂} : Finset P) ⊆ blk b := by
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          · rw [Finset.mem_singleton.mp hq2]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        have h2le := Finset.card_le_card hsub
        rw [Finset.card_pair hp, show (blk b).card = k from hD.card_block b, hk1] at h2le
        omega
      simp [h1, h2]
    · simp [h1]

end MatrixHelpers

/-- **Ryser's Duality & Parameter Law:** for `1 ≤ v`, `1 ≤ lam`, and `lam < k`, block regularity
plus constant block intersection force `k * (k - 1) = lam * (v - 1)`, `k < v`, and the full dual
symmetric design. -/
theorem IsSymmetricDesign.mul_pred_and_dual {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v k lam : ℕ} (hD : IsSymmetricDesign inc v k lam)
    (hv : 1 ≤ v) (hlam : 1 ≤ lam) (hlt : lam < k) :
    k * (k - 1) = lam * (v - 1) ∧ k < v ∧
      IsSymmetricDesign (fun b p => inc p b) v k lam := by
  classical
  let e : P ≃ B := Fintype.equivOfCardEq (hD.card_points.trans hD.card_blocks.symm)
  let A : Matrix B B ℚ := (designIncMatrix ℚ inc).submatrix e.symm id
  let J : Matrix B B ℚ := allOnes B ℚ
  have ha_pos : (0 : ℚ) < (k : ℚ) - (lam : ℚ) := by
    have : (lam : ℚ) < (k : ℚ) := Nat.cast_lt.mpr hlt
    linarith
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
    obtain ⟨b₀⟩ := Fintype.card_pos_iff.mp (by rw [hD.card_blocks]; omega : 0 < Fintype.card B)
    have heq := congrArg (fun M : Matrix B B ℚ => M b₀ b₀)
      (h1.symm.trans ((Matrix.mul_assoc J A J).symm.trans h2))
    simp only [Matrix.smul_apply, J, allOnes, Matrix.of_apply, smul_eq_mul, mul_one] at heq
    have hq : (a + (v : ℚ) * (lam : ℚ)) / (k : ℚ) = (k : ℚ) := mul_right_cancel₀ hv_ne heq
    have := congrArg (· * (k : ℚ)) hq
    rw [div_mul_cancel₀ _ hk_ne, ← sq] at this
    exact this
  have hparam : k * (k - 1) = lam * (v - 1) := by
    have hZ : (k : ℚ) * ((k : ℚ) - 1) = (lam : ℚ) * ((v : ℚ) - 1) := by
      dsimp only [a] at hparamQ
      linarith
    have hk1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub (by omega)
    have hv1 : ((v - 1 : ℕ) : ℚ) = (v : ℚ) - 1 := Nat.cast_sub hv
    have hQ : ((k * (k - 1) : ℕ) : ℚ) = ((lam * (v - 1) : ℕ) : ℚ) := by
      push_cast
      rw [hk1, hv1]
      exact hZ
    exact Nat.cast_injective hQ
  have hkv : k < v := by
    rcases Nat.eq_or_lt_of_le hv with rfl | hv2
    · rw [Nat.sub_self, mul_zero] at hparam
      have : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    · have hlt_mul : lam * (v - 1) < k * (v - 1) :=
        Nat.mul_lt_mul_of_pos_right hlt (by omega)
      rw [← hparam] at hlt_mul
      have : k - 1 < v - 1 := Nat.lt_of_mul_lt_mul_left hlt_mul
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
      dsimp only [c]
      rw [hparamQ]
      calc a * ((lam : ℚ) / (a * (k : ℚ) ^ 2) * (k : ℚ) ^ 2)
          = (lam : ℚ) / (a * (k : ℚ) ^ 2) * (a * (k : ℚ) ^ 2) := by ring
        _ = (lam : ℚ) := div_mul_cancel₀ _ (mul_ne_zero ha_ne (pow_ne_zero 2 hk_ne))
    calc A * A.transpose
        = a • (a⁻¹ • (A * A.transpose)) := by rw [smul_smul, mul_inv_cancel₀ ha_ne, one_smul]
      _ = a • (1 + (c * (k : ℚ) ^ 2) • J) := by
          congr 1
          exact eq_add_of_sub_eq h1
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
finite point and block index types `P, B` whenever `1 ≤ v` and `lam < k`. -/
theorem IsSymmetricDesign.det_designIncMatrix_mul_transpose {P : Type*} {B : Type*}
    [Fintype P] [Fintype B] [DecidableEq P] {inc : P → B → Bool} {v k lam : ℕ}
    (hD : IsSymmetricDesign inc v k lam) (hv : 1 ≤ v) (hlt : lam < k) :
    (designIncMatrix ℤ inc * (designIncMatrix ℤ inc).transpose).det =
      (k : ℤ) ^ 2 * ((k : ℤ) - (lam : ℤ)) ^ (v - 1) := by
  rcases Nat.eq_zero_or_pos lam with rfl | hlam
  · obtain ⟨hk1, hAAt⟩ := eq_one_and_mul_transpose_of_lam_zero hD hv hlt
    subst hk1
    simp [hAAt]
  · obtain ⟨hparam, _, hdual⟩ := hD.mul_pred_and_dual hv hlam hlt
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
theorem IsSymmetricDesign.det_designIncMatrix_sq {P : Type*} [Fintype P] [DecidableEq P]
    {inc : P → P → Bool} {v k lam : ℕ}
    (hD : IsSymmetricDesign inc v k lam) (hv : 1 ≤ v) (hlt : lam < k) :
    (designIncMatrix ℤ inc).det ^ 2 = (k : ℤ) ^ 2 * ((k : ℤ) - (lam : ℤ)) ^ (v - 1) := by
  have h := hD.det_designIncMatrix_mul_transpose hv hlt
  rwa [Matrix.det_mul, Matrix.det_transpose, ← sq] at h

/-- **Schützenberger's (1949) Even-`v` Theorem:** if a symmetric `(v, k, lam)` design exists with
`Even v` and `k < v`, then `k - lam` is a perfect square. -/
theorem schutzenberger_isSquare_sub_of_even {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v k lam : ℕ} (hD : IsSymmetricDesign inc v k lam)
    (hkv : k < v) (heven : Even v) :
    IsSquare (k - lam) := by
  by_cases hlt : lam < k
  · classical
    have hv1 : 1 ≤ v := by omega
    let e : P ≃ B := Fintype.equivOfCardEq (hD.card_points.trans hD.card_blocks.symm)
    let inc' : P → P → Bool := fun p₁ p₂ => inc p₁ (e p₂)
    have hD' : IsSymmetricDesign inc' v k lam :=
      { card_points := hD.card_points
        card_blocks := hD.card_points
        card_block := fun p₂ => hD.card_block (e p₂)
        card_inter := fun p₁ p₂ hne => hD.card_inter (e p₁) (e p₂) (fun h => hne (e.injective h)) }
    have hdet := hD'.det_designIncMatrix_sq hv1 hlt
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
      rw [hQ, pow_succ (n : ℚ), mul_comm 2 (m - 1), pow_mul]
      ring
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
        push_cast
        rw [sq_abs]
        exact hZ
      exact Int.ofNat.inj h1
    have hd_dvd : q.den ∣ q.num.natAbs ^ 2 := ⟨n * q.den, by rw [hnat]; ring⟩
    have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := (q.reduced.symm).pow_right 2
    have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one ((hcop.dvd_of_dvd_mul_left (by
      rw [mul_one]
      exact hd_dvd)))
    refine ⟨q.num.natAbs, ?_⟩
    rw [hden1, one_pow, mul_one, sq] at hnat
    exact hnat.symm
  · exact ⟨0, by omega⟩

/-- Explicit Schützenberger exclusions of admissible `(22, 7, 2)`, `(34, 12, 4)`, and `(46, 10, 2)`.
-/
theorem not_exists_isSymmetricDesign_schutzenberger_triples.{u, v} :
    (∀ (P : Type u) (B : Type v) [Fintype P] [Fintype B] (inc : P → B → Bool),
      ¬ IsSymmetricDesign inc 22 7 2) ∧
    (∀ (P : Type u) (B : Type v) [Fintype P] [Fintype B] (inc : P → B → Bool),
      ¬ IsSymmetricDesign inc 34 12 4) ∧
    (∀ (P : Type u) (B : Type v) [Fintype P] [Fintype B] (inc : P → B → Bool),
      ¬ IsSymmetricDesign inc 46 10 2) := by
  refine ⟨fun P B _ _ inc hD => ?_, fun P B _ _ inc hD => ?_, fun P B _ _ inc hD => ?_⟩
  · obtain ⟨r, hr⟩ := schutzenberger_isSquare_sub_of_even hD (by decide) ⟨11, rfl⟩
    have hr3 : r < 3 := by nlinarith
    interval_cases r <;> omega
  · obtain ⟨r, hr⟩ := schutzenberger_isSquare_sub_of_even hD (by decide) ⟨17, rfl⟩
    have hr3 : r < 3 := by nlinarith
    interval_cases r <;> omega
  · obtain ⟨r, hr⟩ := schutzenberger_isSquare_sub_of_even hD (by decide) ⟨23, rfl⟩
    have hr3 : r < 3 := by nlinarith
    interval_cases r <;> omega

/-! ### 2. Elementary `ℚ`/`ℤ` Bruck–Ryser–Chowla (1949/1950) & projective planes -/

section BRCHelpers

/-- Explicit `4 × 4` Lagrange quaternion similarity matrix `L * Lᵀ = (a²+b²+c²+d²) • 1`. -/
private def lagrangeFourSqMatrix {R : Type*} [CommRing R] (a b c d : R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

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
    _ = dotProduct y y := by
        rw [mul_inv_cancel₀ hn0]
        ring

private def lagrangeBlockDiag (H : Matrix (Fin 4) (Fin 4) ℚ) (n : ℚ) (m : ℕ) :
    Matrix (Fin (4 * m)) (Fin (4 * m)) ℚ :=
  Matrix.of fun j k =>
    if k.val / 4 = j.val / 4 then
      n⁻¹ * H ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
    else 0

private theorem sum_sq_lagrangeBlockDiag {a b c d n : ℚ}
    (hn : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n) (hn0 : n ≠ 0) (m : ℕ) (y : Fin (4 * m) → ℚ) :
    n * ∑ i : Fin (4 * m), (lagrangeBlockDiag (lagrangeFourSqMatrix a b c d) n m *ᵥ y) i ^ 2 =
      ∑ i : Fin (4 * m), y i ^ 2 := by
  let H := lagrangeFourSqMatrix a b c d
  let eBlk : Fin m × Fin 4 ≃ Fin (4 * m) :=
    { toFun := fun p => ⟨4 * p.fst.val + p.snd.val, by omega⟩
      invFun := fun i => (⟨i.val / 4, by omega⟩, ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨p, q⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp eBlk, ← Equiv.sum_comp eBlk, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  let yBlk : Fin 4 → ℚ := fun t => y (eBlk (r, t))
  have hpt : ∀ t : Fin 4,
      (lagrangeBlockDiag H n m *ᵥ y) (eBlk (r, t)) = (n⁻¹ • (H.transpose *ᵥ yBlk)) t := fun t => by
    simp only [Matrix.mulVec, dotProduct, lagrangeBlockDiag, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.transpose_apply, yBlk]
    have hdiv : (eBlk (r, t)).val / 4 = r.val := by
      dsimp [eBlk]
      omega
    have hmod : (eBlk (r, t)).val % 4 = t.val := by
      dsimp [eBlk]
      omega
    rw [Finset.mul_sum]
    rw [← Finset.sum_subset (s₁ := Finset.univ.image fun s : Fin 4 => eBlk (r, s))
        (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun s₁ _ s₂ _ h => congrArg Prod.snd (eBlk.injective h))]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hdiv' : (eBlk (r, s)).val / 4 = r.val := by
        dsimp [eBlk]
        omega
      have hmod' : (eBlk (r, s)).val % 4 = s.val := by
        dsimp [eBlk]
        omega
      simp only [hdiv, hdiv', ↓reduceIte, hmod, hmod', Fin.eta, mul_assoc]
    · intro k _ hk_not
      split_ifs with hblk
      · exfalso
        apply hk_not
        refine Finset.mem_image.mpr ⟨⟨k.val % 4, Nat.mod_lt _ (by decide)⟩,
          Finset.mem_univ _, Fin.ext ?_⟩
        have hkd : k.val / 4 = r.val := hblk.trans hdiv
        dsimp [eBlk]
        omega
      · simp
  change n * ∑ t : Fin 4, (lagrangeBlockDiag H n m *ᵥ y) (eBlk (r, t)) ^ 2 = ∑ t : Fin 4, yBlk t ^ 2
  simp_rw [hpt]
  exact sum_sq_lagrange_mulVec hn hn0 yBlk

/-- Linear elimination of `r` linear forms `C : Matrix (Fin r) (Fin (r + 1)) ℚ`: produces a vector
`y : Fin (r + 1) → ℚ` with last coordinate `y ⟨r, _⟩ = 1` and `(C *ᵥ y) i ^ 2 = (y i.castSucc) ^ 2`
for every `i : Fin r`. -/
private theorem exists_linear_sq_cancel :
    ∀ (r : ℕ) (C : Matrix (Fin r) (Fin (r + 1)) ℚ),
      ∃ y : Fin (r + 1) → ℚ, y (Fin.last r) = 1 ∧
        ∀ i : Fin r, (C *ᵥ y) i ^ 2 = (y i.castSucc) ^ 2
  | 0, _ => ⟨fun _ => 1, rfl, fun i => Fin.elim0 i⟩
  | r + 1, C => by
    let c₀ : ℚ := C 0 0
    let s : ℚ := if c₀ = 1 then -1 else 1
    have hs_sq : s ^ 2 = 1 := by
      dsimp only [s]
      split_ifs <;> norm_num
    have hden : s - c₀ ≠ 0 := by
      dsimp only [s]
      split_ifs with hc
      · rw [hc]
        norm_num
      · exact sub_ne_zero.mpr (Ne.symm hc)
    let coeff : Fin (r + 1) → ℚ := fun j => (s - c₀)⁻¹ * C 0 j.succ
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
            dsimp only [coeff]
            field_simp [hden]
          rw [hrest]
          dsimp only [c₀]
          ring
        rw [hrow0, mul_pow, hs_sq, one_mul]
        rfl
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
  have hclear (r : ℚ) (m : ℕ) :
      ((r.num * (m : ℤ) : ℤ) : ℚ) = (r.den : ℚ) * (m : ℚ) * r := by
    push_cast
    rw [← Rat.mul_den_eq_num r]
    ring
  let x₀ : ℤ := a.num * (b.den * c.den : ℕ)
  let y₀ : ℤ := b.num * (a.den * c.den : ℕ)
  let z₀ : ℤ := c.num * (a.den * b.den : ℕ)
  have hx₀ : (x₀ : ℚ) = (D : ℚ) * a := by
    rw [show x₀ = a.num * ((b.den * c.den : ℕ) : ℤ) from rfl, hclear a (b.den * c.den)]
    dsimp only [D]
    push_cast
    ring
  have hy₀ : (y₀ : ℚ) = (D : ℚ) * b := by
    rw [show y₀ = b.num * ((a.den * c.den : ℕ) : ℤ) from rfl, hclear b (a.den * c.den)]
    dsimp only [D]
    push_cast
    ring
  have hz₀ : (z₀ : ℚ) = (D : ℚ) * c := by
    rw [show z₀ = c.num * ((a.den * b.den : ℕ) : ℤ) from rfl, hclear c (a.den * b.den)]
    dsimp only [D]
    push_cast
    ring
  have hZ0 : x₀ ^ 2 = A * y₀ ^ 2 + B * z₀ ^ 2 := by
    have hQ : (x₀ : ℚ) ^ 2 = (A : ℚ) * (y₀ : ℚ) ^ 2 + (B : ℚ) * (z₀ : ℚ) ^ 2 := by
      rw [hx₀, hy₀, hz₀]
      linear_combination (D : ℚ) ^ 2 * heq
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
    have hyz0 : Int.gcd y₀ z₀ = 0 := Int.ofNat.inj (Int.gcd_eq_zero_iff.mp hg0).right
    have hy0 : y₀ = 0 := (Int.gcd_eq_zero_iff.mp hyz0).left
    have hz0 : z₀ = 0 := (Int.gcd_eq_zero_iff.mp hyz0).right
    exact hne0 (by simp [hx0, hy0, hz0])
  have hg_dvd_x : (g : ℤ) ∣ x₀ := Int.gcd_dvd_left (a := x₀) (b := (Int.gcd y₀ z₀ : ℤ))
  have hg_dvd_yz : (g : ℤ) ∣ (Int.gcd y₀ z₀ : ℤ) :=
    Int.gcd_dvd_right (a := x₀) (b := (Int.gcd y₀ z₀ : ℤ))
  obtain ⟨x, hx⟩ := hg_dvd_x
  obtain ⟨y, hy⟩ := hg_dvd_yz.trans (Int.gcd_dvd_left (a := y₀) (b := z₀))
  obtain ⟨z, hz⟩ := hg_dvd_yz.trans (Int.gcd_dvd_right (a := y₀) (b := z₀))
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

/-- **Bruck–Ryser–Chowla Theorem (Bruck–Ryser 1949; Chowla–Ryser 1950):** elementary `ℚ`/`ℤ`
theorem (without `Real` or Hasse–Minkowski) returning a primitive nontrivial integer solution
`(x, y, z) ≠ (0, 0, 0)` to `x² = (k - lam) * y² + (-1)^((v - 1)/2) * lam * z²` whenever a
symmetric `(v, k, lam)` design exists with `lam < k` and `Odd v`. -/
theorem bruck_ryser_chowla_odd {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v k lam : ℕ} (hD : IsSymmetricDesign inc v k lam)
    (hlt : lam < k) (hodd : Odd v) :
    ∃ x y z : ℤ, (x, y, z) ≠ (0, 0, 0) ∧ Int.gcd x (Int.gcd y z : ℤ) = 1 ∧
      x ^ 2 = ((k : ℤ) - (lam : ℤ)) * y ^ 2 + (-1 : ℤ) ^ ((v - 1) / 2) * (lam : ℤ) * z ^ 2 := by
  classical
  have hv1 : 1 ≤ v := by
    obtain ⟨q, rfl⟩ := hodd
    omega
  rcases Nat.eq_zero_or_pos lam with rfl | hlam
  · obtain ⟨hk1, _⟩ := eq_one_and_mul_transpose_of_lam_zero hD hv1 hlt
    subst hk1
    exact ⟨1, 1, 0, by decide, by decide, by simp⟩
  · set n : ℕ := k - lam
    have hn_cast : ((k : ℤ) - (lam : ℤ)) = (n : ℤ) := (Int.ofNat_sub hlt.le).symm
    rw [hn_cast]
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨a₀, b₀, c₀, d₀, h4sq⟩ := Nat.sum_four_squares n
    have h4sqQ : (a₀ : ℚ) ^ 2 + (b₀ : ℚ) ^ 2 + (c₀ : ℚ) ^ 2 + (d₀ : ℚ) ^ 2 = (n : ℚ) := by
      exact_mod_cast h4sq
    let H : Matrix (Fin 4) (Fin 4) ℚ := lagrangeFourSqMatrix a₀ b₀ c₀ d₀
    have hquad_of {w : ℕ} (hvw : v = w) :
        ∃ A : Matrix (Fin w) (Fin w) ℚ, ∀ x : Fin w → ℚ,
          ∑ i : Fin w, (A *ᵥ x) i ^ 2 =
            (n : ℚ) * ∑ i : Fin w, x i ^ 2 + (lam : ℚ) * (∑ i : Fin w, x i) ^ 2 := by
      subst hvw
      let eP : P ≃ Fin v := Fintype.equivFinOfCardEq hD.card_points
      let eB : B ≃ Fin v := Fintype.equivFinOfCardEq hD.card_blocks
      let A : Matrix (Fin v) (Fin v) ℚ := (designIncMatrix ℚ inc).submatrix eP.symm eB.symm
      refine ⟨A, fun x => ?_⟩
      have hAtA : A.transpose * A = (n : ℚ) • (1 : Matrix (Fin v) (Fin v) ℚ) +
          (lam : ℚ) • allOnes (Fin v) ℚ := by
        have h0 := designIncMatrix_transpose_mul (R := ℚ) hD
        rw [(Nat.cast_sub hlt.le).symm] at h0
        ext i j
        have heq := congrArg (fun M : Matrix B B ℚ => M (eB.symm i) (eB.symm j)) h0
        simp only [Matrix.mul_apply, Matrix.transpose_apply, A, Matrix.submatrix_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnes, Matrix.of_apply,
          smul_eq_mul, mul_one, eB.symm.apply_eq_iff_eq] at heq ⊢
        rw [← Equiv.sum_comp eP.symm] at heq
        exact heq
      have hdot : ∀ u : Fin v → ℚ, ∑ i : Fin v, u i ^ 2 = dotProduct u u := fun u => by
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
      have hsign : (-1 : ℤ) ^ ((v - 1) / 2) = 1 := by
        rw [hq_div, hm, ← two_mul, pow_mul]
        norm_num
      rw [hsign, one_mul]
      obtain ⟨A, hquad⟩ := hquad_of (show v = 4 * m + 1 by omega)
      let Tblk := lagrangeBlockDiag H (n : ℚ) m
      let T : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℚ :=
        Matrix.of fun j k =>
          Fin.lastCases
            (Fin.lastCases 1 (fun _ => 0) k)
            (fun j' => Fin.lastCases 0 (fun k' => Tblk j' k') k)
            j
      let AT : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℚ := A * T
      let C : Matrix (Fin (4 * m)) (Fin (4 * m + 1)) ℚ := Matrix.of fun i j => AT i.castSucc j
      obtain ⟨y, hy_last, hy_cancel⟩ := exists_linear_sq_cancel (4 * m) C
      have hT_last : (T *ᵥ y) (Fin.last (4 * m)) = y (Fin.last (4 * m)) := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        simp [T]
      have hT_cast (i : Fin (4 * m)) :
          (T *ᵥ y) i.castSucc = (Tblk *ᵥ fun k => y k.castSucc) i := by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_castSucc]
        simp [T]
      have hblock_sum : (n : ℚ) * ∑ i : Fin (4 * m + 1), (T *ᵥ y) i ^ 2 =
          ∑ i : Fin (4 * m), y i.castSucc ^ 2 + (n : ℚ) * y (Fin.last (4 * m)) ^ 2 := by
        rw [Fin.sum_univ_castSucc, mul_add, hT_last]
        congr 1
        simp_rw [hT_cast]
        exact sum_sq_lagrangeBlockDiag h4sqQ hn_ne m (fun k => y k.castSucc)
      have hquad_y := hquad (T *ᵥ y)
      rw [hblock_sum, Matrix.mulVec_mulVec, Fin.sum_univ_castSucc] at hquad_y
      have hcancel_sum : ∑ i : Fin (4 * m), (AT *ᵥ y) i.castSucc ^ 2 =
          ∑ i : Fin (4 * m), y i.castSucc ^ 2 :=
        Finset.sum_congr rfl fun i _ => hy_cancel i
      rw [hcancel_sum] at hquad_y
      have hfinal : (AT *ᵥ y) (Fin.last (4 * m)) ^ 2 =
          (n : ℚ) * y (Fin.last (4 * m)) ^ 2 +
            (lam : ℚ) * (∑ i : Fin (4 * m + 1), (T *ᵥ y) i) ^ 2 := by
        linarith
      refine clear_rat_triple (a := (AT *ᵥ y) (Fin.last (4 * m)))
        (b := y (Fin.last (4 * m))) (c := ∑ i : Fin (4 * m + 1), (T *ᵥ y) i) ?_ ?_
      · intro h0
        have hb0 : y (Fin.last (4 * m)) = 0 := congrArg (fun t => t.snd.fst) h0
        rw [hy_last] at hb0
        exact one_ne_zero hb0
      · exact_mod_cast hfinal
    · -- Case 2: `v = 4 * m + 3`, `(-1)^q = -1`.
      have hsign : (-1 : ℤ) ^ ((v - 1) / 2) = -1 := by
        rw [hq_div, hm, pow_add, pow_mul]
        norm_num
      rw [hsign]
      obtain ⟨A, hquad⟩ := hquad_of (show v = 4 * m + 3 by omega)
      let N4 : ℕ := 4 * (m + 1)
      have hv_lt : (4 * m + 3) + 1 = N4 := by omega
      let T : Matrix (Fin N4) (Fin N4) ℚ := lagrangeBlockDiag H (n : ℚ) (m + 1)
      let Ttop : Matrix (Fin (4 * m + 3)) (Fin N4) ℚ :=
        Matrix.of fun i k => T (i.castSucc.cast hv_lt) k
      let C : Matrix (Fin (4 * m + 3)) (Fin ((4 * m + 3) + 1)) ℚ :=
        (A * Ttop).submatrix id (finCongr hv_lt)
      obtain ⟨y', hy'_last, hy'_cancel⟩ := exists_linear_sq_cancel (4 * m + 3) C
      let y : Fin N4 → ℚ := fun k => y' (k.cast hv_lt.symm)
      let xV : Fin (4 * m + 3) → ℚ := fun i => (T *ᵥ y) (i.castSucc.cast hv_lt)
      have hxV_eq : xV = Ttop *ᵥ y := by
        ext i
        simp [xV, Ttop, Matrix.mulVec, dotProduct]
      have hC_eq : ∀ i : Fin (4 * m + 3), (A *ᵥ xV) i = (C *ᵥ y') i := fun i => by
        rw [hxV_eq, Matrix.mulVec_mulVec]
        simp only [C, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, y]
        rw [← Equiv.sum_comp (finCongr hv_lt)]
        rfl
      have hquad_y := hquad xV
      have hlhs : ∑ i : Fin (4 * m + 3), (A *ᵥ xV) i ^ 2 =
          ∑ i : Fin (4 * m + 3), y' i.castSucc ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [hC_eq i, hy'_cancel i]
      have hfull := sum_sq_lagrangeBlockDiag h4sqQ hn_ne (m + 1) y
      have hsum_split : ∑ i : Fin N4, (T *ᵥ y) i ^ 2 =
          (∑ i : Fin (4 * m + 3), xV i ^ 2) + (T *ᵥ y) ((Fin.last (4 * m + 3)).cast hv_lt) ^ 2 := by
        rw [← Equiv.sum_comp (finCongr hv_lt), Fin.sum_univ_castSucc]
        rfl
      have hy_split : ∑ i : Fin N4, y i ^ 2 =
          (∑ i : Fin (4 * m + 3), y' i.castSucc ^ 2) + y' (Fin.last (4 * m + 3)) ^ 2 := by
        rw [← Equiv.sum_comp (finCongr hv_lt), Fin.sum_univ_castSucc]
        rfl
      rw [hsum_split, mul_add, hy_split] at hfull
      rw [hlhs] at hquad_y
      have hfinal : y' (Fin.last (4 * m + 3)) ^ 2 =
          (n : ℚ) * (T *ᵥ y) ((Fin.last (4 * m + 3)).cast hv_lt) ^ 2 +
            (-(lam : ℤ) : ℚ) * (∑ i : Fin (4 * m + 3), xV i) ^ 2 := by
        push_cast
        linarith
      obtain ⟨x, yz, z, hne, hgcd, heq⟩ :=
        clear_rat_triple (a := y' (Fin.last (4 * m + 3)))
          (b := (T *ᵥ y) ((Fin.last (4 * m + 3)).cast hv_lt))
          (c := ∑ i : Fin (4 * m + 3), xV i) (by
            intro h0
            have ha0 : y' (Fin.last (4 * m + 3)) = 0 := congrArg Prod.fst h0
            rw [hy'_last] at ha0
            exact one_ne_zero ha0) hfinal
      refine ⟨x, yz, z, hne, hgcd, ?_⟩
      have hneg : (-1 : ℤ) * (lam : ℤ) = -(lam : ℤ) := by ring
      rw [hneg]
      exact heq

/-- Non-projective (`lam > 1`) Bruck–Ryser–Chowla exclusions covering both `v ≡ 1 (mod 4)`
(`(29, 8, 2)`, `+` branch) and `v ≡ 3 (mod 4)` (`(43, 15, 5)`, `-` branch). -/
theorem not_exists_isSymmetricDesign_29_8_2_and_43_15_5.{u, v} :
    (∀ (P : Type u) (B : Type v) [Fintype P] [Fintype B] (inc : P → B → Bool),
      ¬ IsSymmetricDesign inc 29 8 2) ∧
    (∀ (P : Type u) (B : Type v) [Fintype P] [Fintype B] (inc : P → B → Bool),
      ¬ IsSymmetricDesign inc 43 15 5) := by
  have hsq_mod (t m : ℤ) : (t % m) ^ 2 % m = t ^ 2 % m := by
    rw [sq, sq, Int.mul_emod t, Int.mul_emod (t % m), Int.emod_emod]
  constructor
  · intro P B _ _ inc hD
    obtain ⟨x, y, z, _, hgcd, heq⟩ := bruck_ryser_chowla_odd hD (by decide) ⟨14, rfl⟩
    have h1 : x ^ 2 = 6 * y ^ 2 + 2 * z ^ 2 := by simpa using heq
    have hmod3 : (x % 3) ^ 2 % 3 = (2 * (z % 3) ^ 2) % 3 := by
      have h6 : (6 * y ^ 2 + 2 * z ^ 2) % 3 = (2 * (z ^ 2 % 3)) % 3 := by
        rw [Int.add_emod, Int.mul_emod 6, show (6 : ℤ) % 3 = 0 by decide, zero_mul,
          Int.zero_emod, zero_add, Int.emod_emod, Int.mul_emod 2]
        simp
      rw [hsq_mod x 3, h1, h6, ← hsq_mod z 3, Int.mul_emod 2, Int.emod_emod, ← Int.mul_emod 2]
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
        rw [hsq_mod y 3, hk]
        omega
      interval_cases hyr : (y % 3) <;> first | exact Int.dvd_of_emod_eq_zero hyr | omega
    have h3_dvd : 3 ∣ Int.gcd (3 * x') (Int.gcd y (3 * z') : ℤ) :=
      Int.dvd_gcd (dvd_mul_right 3 x') (Int.ofNat_dvd.mpr (Int.dvd_gcd hy3 (dvd_mul_right 3 z')))
    rw [hgcd] at h3_dvd
    omega
  · intro P B _ _ inc hD
    obtain ⟨x, y, z, _, hgcd, heq⟩ := bruck_ryser_chowla_odd hD (by decide) ⟨21, rfl⟩
    have h1 : x ^ 2 = 10 * y ^ 2 - 5 * z ^ 2 := by
      have hpow : (-1 : ℤ) ^ ((43 - 1) / 2) = -1 := by decide
      rw [hpow] at heq
      norm_num at heq
      linarith
    have hx5 : 5 ∣ x := by
      have hrx := Int.emod_nonneg x (by decide : (5 : ℤ) ≠ 0)
      have hrx' := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 5)
      have hsq : (x % 5) ^ 2 % 5 = 0 := by
        have h5 : 5 ∣ x ^ 2 := ⟨2 * y ^ 2 - z ^ 2, by linarith⟩
        obtain ⟨k, hk⟩ := h5
        rw [hsq_mod x 5, hk]
        omega
      interval_cases hxr : (x % 5) <;> first | exact Int.dvd_of_emod_eq_zero hxr | omega
    obtain ⟨x', rfl⟩ := hx5
    have h2 : 5 * x' ^ 2 = 2 * y ^ 2 - z ^ 2 := by linarith
    have hyz5 : 5 ∣ y ∧ 5 ∣ z := by
      have hry := Int.emod_nonneg y (by decide : (5 : ℤ) ≠ 0)
      have hry' := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 5)
      have hrz := Int.emod_nonneg z (by decide : (5 : ℤ) ≠ 0)
      have hrz' := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 5)
      have hmod5 : (2 * (y % 5) ^ 2 - (z % 5) ^ 2) % 5 = 0 := by
        have hsub : (2 * (y % 5) ^ 2 - (z % 5) ^ 2) % 5 = (2 * y ^ 2 - z ^ 2) % 5 := by
          rw [Int.sub_emod, Int.sub_emod (2 * y ^ 2), Int.mul_emod 2 ((y % 5) ^ 2),
            Int.mul_emod 2 (y ^ 2), hsq_mod y 5, hsq_mod z 5]
        rw [hsub, ← h2]
        omega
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
    let c₀ : ℤ := (m : ℤ)
    have hc₀_pos : 0 < c₀ := by
      dsimp only [c₀]
      omega
    have hc₀_sq : c ^ 2 = c₀ ^ 2 := by
      dsimp only [c₀]
      rw [← hm, Int.natCast_natAbs, sq_abs]
    rw [hc₀_sq] at h
    rcases Nat.eq_or_lt_of_le hm_pos with rfl | hm2
    · refine ⟨a.natAbs, b.natAbs, ?_⟩
      have h1 : ((a.natAbs ^ 2 + b.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
        push_cast
        rw [sq_abs, sq_abs]
        simpa [c₀] using h
      exact (Int.ofNat.inj h1).symm
    · have hnear (t : ℤ) :
          -c₀ ≤ 2 * (t - c₀ * ((2 * t + c₀) / (2 * c₀))) ∧
            2 * (t - c₀ * ((2 * t + c₀) / (2 * c₀))) ≤ c₀ := by
        have hrem := Int.emod_add_mul_ediv (2 * t + c₀) (2 * c₀)
        have hlo := Int.emod_nonneg (2 * t + c₀) (by omega : 2 * c₀ ≠ 0)
        have hhi := Int.emod_lt_of_pos (2 * t + c₀) (by omega : 0 < 2 * c₀)
        have hassoc : 2 * c₀ * ((2 * t + c₀) / (2 * c₀)) =
            2 * (c₀ * ((2 * t + c₀) / (2 * c₀))) := by ring
        omega
      let q₁ : ℤ := (2 * a + c₀) / (2 * c₀)
      let q₂ : ℤ := (2 * b + c₀) / (2 * c₀)
      let u : ℤ := a - c₀ * q₁
      let v : ℤ := b - c₀ * q₂
      have hu_bd : -c₀ ≤ 2 * u ∧ 2 * u ≤ c₀ := hnear a
      have hv_bd : -c₀ ≤ 2 * v ∧ 2 * v ≤ c₀ := hnear b
      by_cases huv : u = 0 ∧ v = 0
      · have ha' : a = c₀ * q₁ := by
          have := huv.left
          dsimp only [u] at this
          linarith
        have hb' : b = c₀ * q₂ := by
          have := huv.right
          dsimp only [v] at this
          linarith
        rw [ha', hb'] at h
        have hq : q₁ ^ 2 + q₂ ^ 2 = (n : ℤ) :=
          mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hc₀_pos)) (by linarith)
        refine ⟨q₁.natAbs, q₂.natAbs, ?_⟩
        have h1 : ((q₁.natAbs ^ 2 + q₂.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
          push_cast
          rw [sq_abs, sq_abs]
          exact hq
        exact (Int.ofNat.inj h1).symm
      · let k₀ : ℤ := (n : ℤ) - q₁ ^ 2 - q₂ ^ 2
        let c' : ℤ := c₀ * k₀ - 2 * (q₁ * u + q₂ * v)
        have hcc' : c₀ * c' = u ^ 2 + v ^ 2 := by
          have ha_eq : a = c₀ * q₁ + u := by
            dsimp only [u]
            ring
          have hb_eq : b = c₀ * q₂ + v := by
            dsimp only [v]
            ring
          rw [ha_eq, hb_eq] at h
          dsimp only [c', k₀]
          linarith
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
          dsimp only [c₀] at h2c'
          omega
        let a' : ℤ := c' * q₁ - k₀ * u
        let b' : ℤ := c' * q₂ - k₀ * v
        have hnew : a' ^ 2 + b' ^ 2 = c' ^ 2 * (n : ℤ) := by
          have hlin : 2 * (q₁ * u + q₂ * v) = c₀ * k₀ - c' := by
            dsimp only [c']
            ring
          have hqsq : q₁ ^ 2 + q₂ ^ 2 = (n : ℤ) - k₀ := by
            dsimp only [k₀]
            ring
          calc a' ^ 2 + b' ^ 2
              = c' ^ 2 * (q₁ ^ 2 + q₂ ^ 2) - c' * k₀ * (2 * (q₁ * u + q₂ * v)) +
                  k₀ ^ 2 * (u ^ 2 + v ^ 2) := by
                dsimp only [a', b']
                ring
            _ = c' ^ 2 * ((n : ℤ) - k₀) - c' * k₀ * (c₀ * k₀ - c') +
                  k₀ ^ 2 * (c₀ * c') := by rw [hqsq, hlin, hcc']
            _ = c' ^ 2 * (n : ℤ) := by ring
        exact ih c'.natAbs hc'_lt (ne_of_gt hc'_pos) hnew rfl

/-- **Bruck–Ryser (1949) Finite Projective Plane Theorem:** if a projective plane of order `n`
exists and `n % 4 = 1 ∨ n % 4 = 2`, then `n` is a sum of two squares in `ℕ`. -/
theorem bruck_ryser_projective_plane {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {n : ℕ} (hP : IsProjectivePlaneDesign inc n)
    (hmod : n % 4 = 1 ∨ n % 4 = 2) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  have hodd : Odd (n ^ 2 + n + 1) := by
    rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨2 * t ^ 2 + t, by subst ht; ring⟩
    · exact ⟨2 * t ^ 2 + 3 * t + 1, by subst ht; ring⟩
  obtain ⟨x, y, z, hne, _, heq⟩ := bruck_ryser_chowla_odd hP (by omega) hodd
  have hhalf_odd : Odd ((n ^ 2 + n + 1 - 1) / 2) := by
    have h1 : (n ^ 2 + n + 1 - 1) / 2 = n * (n + 1) / 2 := by
      congr 1
      ring_nf
      omega
    rw [h1]
    set t := n / 4
    have hdiv := Nat.div_add_mod n 4
    rcases hmod with h1 | h2
    · have hn_eq : n = 4 * t + 1 := by omega
      have hmul : n * (n + 1) = 2 * ((4 * t + 1) * (2 * t + 1)) := by
        rw [hn_eq]
        ring
      rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
      exact ⟨4 * t ^ 2 + 3 * t, by ring⟩
    · have hn_eq : n = 4 * t + 2 := by omega
      have hmul : n * (n + 1) = 2 * ((2 * t + 1) * (4 * t + 3)) := by
        rw [hn_eq]
        ring
      rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
      exact ⟨4 * t ^ 2 + 5 * t + 1, by ring⟩
  have hsign : (-1 : ℤ) ^ ((n ^ 2 + n + 1 - 1) / 2) = -1 := Odd.neg_one_pow hhalf_odd
  rw [hsign] at heq
  have hsq : x ^ 2 + z ^ 2 = y ^ 2 * (n : ℤ) := by
    have : x ^ 2 = (n : ℤ) * y ^ 2 + -1 * (1 : ℤ) * z ^ 2 := by
      push_cast at heq
      linarith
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
      have ha_ne : (a : ZMod p) ≠ 0 := fun h0 => ha ((ZMod.natCast_eq_zero_iff a p).mp h0)
      have h0 : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
        simpa using (ZMod.natCast_eq_zero_iff (a ^ 2 + b ^ 2) p).mpr hdvd
      have hsq : IsSquare (-1 : ZMod p) := by
        refine ⟨(b : ZMod p) * (a : ZMod p)⁻¹, ?_⟩
        have hb2 : (b : ZMod p) ^ 2 = -((a : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_right h0
        calc (-1 : ZMod p)
            = -((a : ZMod p) ^ 2) * ((a : ZMod p) ^ 2)⁻¹ := by
              rw [neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 ha_ne)]
          _ = (b : ZMod p) ^ 2 * ((a : ZMod p) ^ 2)⁻¹ := by rw [hb2]
          _ = ((b : ZMod p) * (a : ZMod p)⁻¹) * ((b : ZMod p) * (a : ZMod p)⁻¹) := by
              rw [← inv_pow]
              ring
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  intro ha
  have hb2 : p ∣ b ^ 2 := (Nat.dvd_add_right (dvd_pow ha (by decide))).mp hdvd
  exact ⟨hp.dvd_of_dvd_pow hb2, ha⟩

/-- Infinite Bruck–Ryser nonexistence family: no projective plane of order `n` exists when
`n % 4 = 1 ∨ n % 4 = 2` and a prime `p ≡ 3 (mod 4)` divides `n` to an odd multiplicity `e`. -/
theorem not_isProjectivePlaneDesign_of_prime_three_mod_four {P : Type*} {B : Type*}
    [Fintype P] [Fintype B] (inc : P → B → Bool) {n p e : ℕ}
    (hmod : n % 4 = 1 ∨ n % 4 = 2) (hp : p.Prime) (hp4 : p % 4 = 3) (he : Odd e)
    (hdvd : p ^ e ∣ n) (hndvd : ¬ p ^ (e + 1) ∣ n) :
    ¬ IsProjectivePlaneDesign inc n := by
  intro hP
  obtain ⟨a, b, hab⟩ := bruck_ryser_projective_plane hP hmod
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
theorem not_isProjectivePlaneDesign_small_orders {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    (inc : P → B → Bool) {n : ℕ} (hn : n = 6 ∨ n = 14 ∨ n = 21 ∨ n = 22) :
    ¬ IsProjectivePlaneDesign inc n := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact not_isProjectivePlaneDesign_of_prime_three_mod_four inc (p := 3) (e := 1)
      (Or.inr rfl) (by decide) rfl ⟨0, rfl⟩ (by decide) (by decide)
  · exact not_isProjectivePlaneDesign_of_prime_three_mod_four inc (p := 7) (e := 1)
      (Or.inr rfl) (by decide) rfl ⟨0, rfl⟩ (by decide) (by decide)
  · exact not_isProjectivePlaneDesign_of_prime_three_mod_four inc (p := 3) (e := 1)
      (Or.inl rfl) (by decide) rfl ⟨0, rfl⟩ (by decide) (by decide)
  · exact not_isProjectivePlaneDesign_of_prime_three_mod_four inc (p := 11) (e := 1)
      (Or.inr rfl) (by decide) rfl ⟨0, rfl⟩ (by decide) (by decide)

/-! ### 3. Desarguesian `PG(2, F)`, Reiman `K_{2,2}`-free `iff`, & Paley Hadamard designs -/

/-- Quotient-free canonical coordinate set `(F × F) ⊕ F ⊕ Unit` of cardinality `q² + q + 1`. -/
abbrev PG2Coord (F : Type*) := (F × F) ⊕ F ⊕ Unit

/-- Representative nonzero homogeneous vector in `Fin 3 → F` (`![1, x, y]`, `![0, 1, y]`,
`![0, 0, 1]`). -/
@[expose] def pg2Vec {F : Type*} [Zero F] [One F] : PG2Coord F → Fin 3 → F
  | Sum.inl p => ![1, p.fst, p.snd]
  | Sum.inr (Sum.inl y) => ![0, 1, y]
  | Sum.inr (Sum.inr _) => ![0, 0, 1]

/-- Point–line orthogonality incidence of Desarguesian `PG(2, F)`. -/
@[expose] def pg2Inc (F : Type*) [Field F] [DecidableEq F] (p l : PG2Coord F) : Bool :=
  decide (∑ i : Fin 3, pg2Vec p i * pg2Vec l i = 0)

section PG2AndReiman

private theorem pg2Vec_dot_eq {F : Type*} [Field F] (p l : PG2Coord F) :
    (∑ i : Fin 3, pg2Vec p i * pg2Vec l i) =
      pg2Vec p 0 * pg2Vec l 0 + pg2Vec p 1 * pg2Vec l 1 + pg2Vec p 2 * pg2Vec l 2 := by
  simp [Fin.sum_univ_three]

private theorem pg2Vec_ne_zero {F : Type*} [Field F] (p : PG2Coord F) :
    ∃ k : Fin 3, pg2Vec p k ≠ 0 := by
  cases p with
  | inl _ => exact ⟨0, one_ne_zero⟩
  | inr r =>
    cases r with
    | inl _ => exact ⟨1, one_ne_zero⟩
    | inr _ => exact ⟨2, one_ne_zero⟩

private def pg2Normalize {F : Type*} [Field F] [DecidableEq F] (v : Fin 3 → F) : PG2Coord F :=
  if v 0 ≠ 0 then Sum.inl (v 1 / v 0, v 2 / v 0)
  else if v 1 ≠ 0 then Sum.inr (Sum.inl (v 2 / v 1))
  else Sum.inr (Sum.inr ())

private theorem pg2Normalize_scale {F : Type*} [Field F] [DecidableEq F] {v : Fin 3 → F}
    (hv : ∃ k : Fin 3, v k ≠ 0) :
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
      have h2 : v 2 ≠ 0 := by
        obtain ⟨k, hk⟩ := hv
        fin_cases k
        · exact absurd h0 hk
        · exact absurd h1 hk
        · exact hk
      refine ⟨(v 2)⁻¹, inv_ne_zero h2, fun i => ?_⟩
      fin_cases i <;> simp [h0, h1, pg2Vec, inv_mul_cancel₀ h2]

private theorem pg2Vec_eq_smul_iff {F : Type*} [Field F] {p q : PG2Coord F} :
    (∃ c : F, c ≠ 0 ∧ ∀ i : Fin 3, pg2Vec p i = c * pg2Vec q i) ↔ p = q := by
  constructor
  · rintro ⟨c, hc, h⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    cases p with
    | inl a =>
      cases q with
      | inl b =>
        simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
        have hc1 : c = 1 := by linear_combination -h0
        subst hc1
        exact congrArg Sum.inl (Prod.ext (by simpa using h1) (by simpa using h2))
      | inr q => cases q <;> simp [pg2Vec] at h0
    | inr p =>
      cases p with
      | inl y =>
        cases q with
        | inl b =>
          simp only [pg2Vec, Matrix.cons_val_zero, mul_one] at h0
          exact absurd h0.symm hc
        | inr q =>
          cases q with
          | inl z =>
            simp only [pg2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
            have hc1 : c = 1 := by linear_combination -h1
            subst hc1
            exact congrArg (Sum.inr ∘ Sum.inl) (by simpa using h2)
          | inr _ => simp [pg2Vec] at h1
      | inr u =>
        cases u
        cases q with
        | inl b =>
          simp only [pg2Vec, Matrix.cons_val_zero, mul_one] at h0
          exact absurd h0.symm hc
        | inr q =>
          cases q with
          | inl z =>
            simp only [pg2Vec, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one] at h1
            exact absurd h1.symm hc
          | inr u' =>
            cases u'
            rfl
  · rintro rfl
    exact ⟨1, one_ne_zero, fun _ => (one_mul _).symm⟩

private theorem exists_smul_of_cross_eq_zero {F : Type*} [Field F] {u v : Fin 3 → F}
    (hu : ∃ k : Fin 3, u k ≠ 0) (hv : ∃ k : Fin 3, v k ≠ 0)
    (hcr : ∀ i j : Fin 3, u i * v j = u j * v i) :
    ∃ c : F, c ≠ 0 ∧ ∀ i : Fin 3, u i = c * v i := by
  obtain ⟨k, hvk⟩ := hv
  have huk : u k ≠ 0 := by
    intro h0
    obtain ⟨j, huj⟩ := hu
    have hmul : u j * v k = 0 := by
      rw [hcr j k, h0, zero_mul]
    exact (mul_eq_zero.mp hmul).elim huj hvk
  refine ⟨u k / v k, div_ne_zero huk hvk, fun i => ?_⟩
  have h1 := hcr i k
  field_simp [hvk]
  linear_combination h1

private theorem pg2Inc_card_block (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (l : PG2Coord F) :
    (Finset.univ.filter fun p : PG2Coord F => pg2Inc F p l = true).card = Fintype.card F + 1 := by
  set q := Fintype.card F
  let v := pg2Vec l
  let K := Finset.univ.filter fun x : Fin 3 → F => ∑ i : Fin 3, x i * v i = 0
  let L0 := K.erase 0
  obtain ⟨k, hvk⟩ := pg2Vec_ne_zero l
  have hK_card : K.card = q ^ 2 := by
    let φ : ({i : Fin 3 // i ≠ k} → F) → (Fin 3 → F) := fun g i =>
      if h : i = k then -(∑ j : {i : Fin 3 // i ≠ k}, g j * v j.val) / v k else g ⟨i, h⟩
    have hbij : (Finset.univ : Finset ({i : Fin 3 // i ≠ k} → F)).card = K.card := by
      refine Finset.card_bij (fun g _ => φ g) ?_ ?_ ?_
      · intro g _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have htail : ∑ i ∈ Finset.univ.erase k, φ g i * v i =
            ∑ j : {i : Fin 3 // i ≠ k}, g j * v j.val := by
          rw [Finset.sum_subtype (Finset.univ.erase k) (p := fun i => i ≠ k) (fun i => by simp)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [φ, j.property]
        rw [htail]
        simp only [φ, ↓reduceDIte]
        rw [div_mul_cancel₀ _ hvk, neg_add_cancel]
      · intro g₁ _ g₂ _ heq
        ext ⟨i, hi⟩
        have := congrFun heq i
        simpa [φ, hi] using this
      · intro x hx
        have hsum : ∑ i : Fin 3, x i * v i = 0 := (Finset.mem_filter.mp hx).right
        refine ⟨fun j => x j.val, Finset.mem_univ _, ?_⟩
        ext i
        by_cases hi : i = k
        · subst hi
          simp only [φ, ↓reduceDIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
          have htail : ∑ j : {j : Fin 3 // j ≠ i}, x j.val * v j.val =
              ∑ j ∈ Finset.univ.erase i, x j * v j :=
            (Finset.sum_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (fun j => by simp)
              (fun j => x j * v j)).symm
          rw [htail, div_eq_iff hvk]
          linear_combination -hsum
        · simp [φ, hi]
    rw [← hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin]
  have hL0_card : L0.card = q ^ 2 - 1 := by
    have h0 : (0 : Fin 3 → F) ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    rw [Finset.card_erase_of_mem h0, hK_card]
  let blk := Finset.univ.filter fun p : PG2Coord F => pg2Inc F p l = true
  have hprod : ((Finset.univ.erase (0 : F)) ×ˢ blk).card = L0.card := by
    refine Finset.card_bij (fun cp _ i => cp.fst * pg2Vec cp.snd i) ?_ ?_ ?_
    · intro ⟨c, p⟩ hcp
      have hc : c ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_product.mp hcp).left
      have hp : ∑ i : Fin 3, pg2Vec p i * v i = 0 := by
        simpa [blk, pg2Inc, v] using (Finset.mem_filter.mp (Finset.mem_product.mp hcp).right).right
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · intro h0
        obtain ⟨j, hj⟩ := pg2Vec_ne_zero p
        have := congrFun h0 j
        exact (mul_eq_zero.mp this).elim hc hj
      · calc ∑ i : Fin 3, c * pg2Vec p i * v i
            = c * ∑ i : Fin 3, pg2Vec p i * v i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hp, mul_zero]
    · intro ⟨c₁, p₁⟩ h1 ⟨c₂, p₂⟩ h2 heq
      have hc₁ : c₁ ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_product.mp h1).left
      have hc₂ : c₂ ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_product.mp h2).left
      have hp_eq : p₁ = p₂ := pg2Vec_eq_smul_iff.mp ⟨c₁⁻¹ * c₂, mul_ne_zero (inv_ne_zero hc₁) hc₂,
        fun i => by
          have hi : c₁ * pg2Vec p₁ i = c₂ * pg2Vec p₂ i := congrFun heq i
          calc pg2Vec p₁ i = c₁⁻¹ * (c₁ * pg2Vec p₁ i) := by
                rw [← mul_assoc, inv_mul_cancel₀ hc₁, one_mul]
            _ = c₁⁻¹ * c₂ * pg2Vec p₂ i := by rw [hi, mul_assoc]⟩
      subst hp_eq
      obtain ⟨j, hj⟩ := pg2Vec_ne_zero p₁
      have hc_eq : c₁ = c₂ := mul_right_cancel₀ hj (congrFun heq j)
      exact Prod.ext hc_eq rfl
    · intro x hx
      have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
      have hdot : ∑ i : Fin 3, x i * v i = 0 :=
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).right
      have hx_nz : ∃ j : Fin 3, x j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx0 (funext hall)
      obtain ⟨c, hc, hscale⟩ := pg2Normalize_scale hx_nz
      refine ⟨(c⁻¹, pg2Normalize x), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr
        ⟨inv_ne_zero hc, Finset.mem_univ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
      · simp only [pg2Inc, decide_eq_true_eq]
        calc ∑ i : Fin 3, pg2Vec (pg2Normalize x) i * v i
            = c * ∑ i : Fin 3, x i * v i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by
                rw [hscale i]
                ring
          _ = 0 := by rw [hdot, mul_zero]
      · ext i
        rw [hscale i, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    hL0_card] at hprod
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hmul : (q - 1) * blk.card = (q - 1) * (q + 1) := by
    have hfac : (q - 1) * (q + 1) = q ^ 2 - 1 := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
      ring
    rw [hprod, hfac]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) hmul

private theorem pg2Inc_card_inter (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {l₁ l₂ : PG2Coord F} (hne : l₁ ≠ l₂) :
    (Finset.univ.filter fun p : PG2Coord F =>
      pg2Inc F p l₁ = true ∧ pg2Inc F p l₂ = true).card = 1 := by
  let u := pg2Vec l₁
  let v := pg2Vec l₂
  let w : Fin 3 → F := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  have hw_nz : ∃ k : Fin 3, w k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : u 1 * v 2 = u 2 * v 1 := sub_eq_zero.mp (hall 0)
    have h1 : u 2 * v 0 = u 0 * v 2 := sub_eq_zero.mp (hall 1)
    have h2 : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp (hall 2)
    have hcr : ∀ i j : Fin 3, u i * v j = u j * v i := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact h0
        | exact h0.symm
        | exact h1
        | exact h1.symm
        | exact h2
        | exact h2.symm
    exact hne (pg2Vec_eq_smul_iff.mp
      (exists_smul_of_cross_eq_zero (pg2Vec_ne_zero l₁) (pg2Vec_ne_zero l₂) hcr))
  let p₀ : PG2Coord F := pg2Normalize w
  obtain ⟨c₀, hc₀, hp₀⟩ := pg2Normalize_scale hw_nz
  have hfilter : Finset.univ.filter (fun p : PG2Coord F =>
      pg2Inc F p l₁ = true ∧ pg2Inc F p l₂ = true) = {p₀} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, pg2Inc,
      decide_eq_true_eq, pg2Vec_dot_eq]
    constructor
    · rintro ⟨hd1, hd2⟩
      have h01 : pg2Vec p 0 * w 1 = pg2Vec p 1 * w 0 := by
        dsimp only [w, u, v]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -pg2Vec l₂ 2 * hd1 + pg2Vec l₁ 2 * hd2
      have h02 : pg2Vec p 0 * w 2 = pg2Vec p 2 * w 0 := by
        dsimp only [w, u, v]
        simp only [Matrix.cons_val_zero, Matrix.cons_val]
        linear_combination pg2Vec l₂ 1 * hd1 - pg2Vec l₁ 1 * hd2
      have h12 : pg2Vec p 1 * w 2 = pg2Vec p 2 * w 1 := by
        dsimp only [w, u, v]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -pg2Vec l₂ 0 * hd1 + pg2Vec l₁ 0 * hd2
      have hcr : ∀ i j : Fin 3, pg2Vec p i * w j = pg2Vec p j * w i := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          first
          | rfl
          | exact h01
          | exact h01.symm
          | exact h02
          | exact h02.symm
          | exact h12
          | exact h12.symm
      obtain ⟨c, hc, hcw⟩ := exists_smul_of_cross_eq_zero (pg2Vec_ne_zero p) hw_nz hcr
      exact pg2Vec_eq_smul_iff.mp ⟨c / c₀, div_ne_zero hc hc₀, fun i => by
        rw [hp₀ i, hcw i]
        field_simp [hc₀]⟩
    · rintro rfl
      rw [hp₀ 0, hp₀ 1, hp₀ 2]
      dsimp only [w, u, v]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor <;> ring
  rw [hfilter, Finset.card_singleton]

private theorem eq_of_sq_sum_eq_card_mul_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℕ)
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
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hzero i (Finset.mem_univ i)
  have hij : ((f i : ℤ) - (f j : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
  exact Int.ofNat.inj (sub_eq_zero.mp (sq_eq_zero_iff.mp hij))

end PG2AndReiman

/-- **Desarguesian `PG(2, F)`** over EVERY finite field `F`: exact `(q² + q + 1, q + 1, 1)`
projective plane achieving unit-exact Reiman `K_{2,2}`-free equality. -/
theorem isProjectivePlaneDesign_pg2Inc (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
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
  have hvm1 : v - 1 = q * (q + 1) := by
    dsimp only [v]
    ring_nf
    omega
  rw [hE, hvm1]
  ring

/-- **Pure-`ℕ` Reiman (1958) `K_{2,2}`-free bound & projective-plane equality `iff`**
[Reiman1958]. -/
theorem reiman_sq_card_inc_le_and_eq_iff {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    (inc : P → B → Bool) {v : ℕ} (hP : Fintype.card P = v) (hB : Fintype.card B = v)
    (hK22 : ∀ b₁ b₂ : B, b₁ ≠ b₂ →
      (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card ≤ 1) :
    let E := (Finset.univ.filter fun pb : P × B => inc pb.fst pb.snd = true).card
    E ^ 2 ≤ v * (v * (v - 1) + E) ∧
      (4 ≤ v →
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
      have h1 : ∑ b₁ ∈ S, (S.erase b₁).card = r p * (r p - 1) := by
        rw [Finset.sum_congr rfl fun b₁ hb₁ => Finset.card_erase_of_mem hb₁,
          Finset.sum_const, smul_eq_mul]
      rw [← h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      by_cases hb₁ : inc p b₁ = true
      · simp only [hb₁, true_and, ↓reduceIte]
        rw [Finset.card_eq_sum_ones,
          show S.erase b₁ = (Finset.univ.erase b₁).filter (fun b₂ => inc p b₂ = true) by
            ext b₂
            simp [S, and_comm],
          Finset.sum_filter]
      · simp [hb₁]
    simp_rw [hL, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
  have hpair_rhs : ∑ b₁ : B, ∑ _b₂ ∈ Finset.univ.erase b₁, (1 : ℕ) = v * (v - 1) := by
    calc ∑ b₁ : B, ∑ _b₂ ∈ Finset.univ.erase b₁, (1 : ℕ)
        = ∑ _b₁ : B, (v - 1) := Finset.sum_congr rfl fun b₁ _ => by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b₁),
              Finset.card_univ, hB, smul_eq_mul, mul_one]
      _ = v * (v - 1) := by rw [Finset.sum_const, Finset.card_univ, hB, smul_eq_mul]
  have hpair_le : ∑ p : P, r p * (r p - 1) ≤ v * (v - 1) := by
    rw [hpair_eq, ← hpair_rhs]
    exact Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ hb₂ =>
      hK22 b₁ b₂ (Finset.ne_of_mem_erase hb₂).symm
  have hsplit : ∑ p : P, r p ^ 2 = ∑ p : P, r p * (r p - 1) + E := by
    rw [hE_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases Nat.eq_zero_or_pos (r p) with h0 | hpos
    · simp [h0]
    · have : r p * (r p - 1) + r p = r p * (r p - 1 + 1) := by ring
      rw [this, Nat.sub_add_cancel hpos, sq]
  have hsum_sq_le : ∑ p : P, r p ^ 2 ≤ v * (v - 1) + E := by
    rw [hsplit]
    exact Nat.add_le_add_right hpair_le E
  have hcs : E ^ 2 ≤ v * ∑ p : P, r p ^ 2 := by
    rw [hE_sum, ← hP]
    simpa only [Finset.card_univ, Nat.cast_id] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := r))
  have hreiman : E ^ 2 ≤ v * (v * (v - 1) + E) :=
    hcs.trans (Nat.mul_le_mul_left v hsum_sq_le)
  refine ⟨hreiman, fun hv4 => ⟨fun heq => ?_, ?_⟩⟩
  · have hv_pos : 0 < v := by omega
    have hE1 : 1 ≤ E := by
      by_contra h0
      have hE0 : E = 0 := by omega
      rw [hE0] at heq
      have : 0 < v * (v * (v - 1) + 0) := Nat.mul_pos hv_pos (Nat.mul_pos hv_pos (by omega))
      omega
    have hcs_eq : E ^ 2 = v * ∑ p : P, r p ^ 2 := by
      have := Nat.mul_le_mul_left v hsum_sq_le
      omega
    have hsum_sq_eq : ∑ p : P, r p ^ 2 = v * (v - 1) + E :=
      Nat.eq_of_mul_eq_mul_left hv_pos (hcs_eq.symm.trans heq)
    have hpair_eq_v : ∑ p : P, r p * (r p - 1) = v * (v - 1) := by omega
    have hr_const : ∀ p₁ p₂ : P, r p₁ = r p₂ :=
      eq_of_sq_sum_eq_card_mul_sum_sq r (by rw [← hE_sum, hP]; exact hcs_eq)
    obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp (by rw [hP]; omega : 0 < Fintype.card P)
    set r₀ : ℕ := r p₀
    have hE_vr : E = v * r₀ := by
      rw [hE_sum, Finset.sum_congr rfl fun p _ => hr_const p p₀, Finset.sum_const,
        Finset.card_univ, hP, smul_eq_mul]
    have hr₀_pos : 1 ≤ r₀ := by
      by_contra h0
      have : r₀ = 0 := by omega
      rw [this, mul_zero] at hE_vr
      omega
    have hv_quad : r₀ * (r₀ - 1) = v - 1 := by
      refine Nat.eq_of_mul_eq_mul_left hv_pos ?_
      rw [← hpair_eq_v, Finset.sum_congr rfl fun p _ => by rw [hr_const p p₀],
        Finset.sum_const, Finset.card_univ, hP, smul_eq_mul]
    set q : ℕ := r₀ - 1
    have hr₀_eq : r₀ = q + 1 := by omega
    have hv_q : v = q ^ 2 + q + 1 := by
      have hmul : (q + 1) * q = v - 1 := by rwa [hr₀_eq] at hv_quad
      calc v = (v - 1) + 1 := by omega
        _ = (q + 1) * q + 1 := by rw [← hmul]
        _ = q ^ 2 + q + 1 := by ring
    have hq2 : 2 ≤ q := by
      by_contra hlt
      have hq1 : q ≤ 1 := by omega
      interval_cases q <;> omega
    have hinter_one : ∀ b₁ b₂ : B, b₁ ≠ b₂ →
        (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card = 1 := by
      intro b₁ b₂ hne
      by_contra hne1
      have hlt_inner : ∑ b₂' ∈ Finset.univ.erase b₁,
          (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂' = true).card <
          ∑ _b₂' ∈ Finset.univ.erase b₁, 1 :=
        Finset.sum_lt_sum (fun b₂' hb₂' => hK22 b₁ b₂' (Finset.ne_of_mem_erase hb₂').symm)
          ⟨b₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b₂⟩,
            lt_of_le_of_ne (hK22 b₁ b₂ hne) hne1⟩
      have hlt_all : ∑ b₁' : B, ∑ b₂' ∈ Finset.univ.erase b₁',
          (Finset.univ.filter fun p : P => inc p b₁' = true ∧ inc p b₂' = true).card <
          ∑ b₁' : B, ∑ _b₂' ∈ Finset.univ.erase b₁', 1 :=
        Finset.sum_lt_sum
          (fun b₁' _ => Finset.sum_le_sum fun b₂' hb₂' =>
            hK22 b₁' b₂' (Finset.ne_of_mem_erase hb₂').symm)
          ⟨b₁, Finset.mem_univ b₁, hlt_inner⟩
      omega
    have hblk_card : ∀ b : B,
        (Finset.univ.filter fun p : P => inc p b = true).card = q + 1 := by
      intro b
      let S := Finset.univ.filter fun p : P => inc p b = true
      have hL : ∑ p ∈ S, (r p - 1) = S.card * q := by
        rw [Finset.sum_congr rfl fun p _ => by rw [hr_const p p₀], Finset.sum_const, smul_eq_mul]
      have hR : ∑ p ∈ S, (r p - 1) = ∑ b' ∈ Finset.univ.erase b,
          (Finset.univ.filter fun p : P => inc p b = true ∧ inc p b' = true).card := by
        have hstep : ∀ p ∈ S, r p - 1 = ∑ b' ∈ Finset.univ.erase b,
            if inc p b' = true then 1 else 0 := fun p hp => by
          have hmem : b ∈ Finset.univ.filter (fun b' : B => inc p b' = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hp).right⟩
          rw [← Finset.card_filter,
            show (Finset.univ.erase b).filter (fun b' : B => inc p b' = true) =
              (Finset.univ.filter fun b' : B => inc p b' = true).erase b by
              ext b'
              simp [and_comm],
            Finset.card_erase_of_mem hmem]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.card_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : inc p b = true <;> simp [h1]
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
          _ = (q + 1) * q := by
                rw [hv_q]
                ring_nf
                omega
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (by omega : S.card * q = (q + 1) * q)
    exact ⟨q, hq2, hv_q, ⟨by rw [hP, hv_q], by rw [hB, hv_q], hblk_card, hinter_one⟩⟩
  · rintro ⟨q, _, hv_q, hD⟩
    have hE_eq : E = v * (q + 1) := by
      dsimp only [E]
      have hprod : (Finset.univ.filter fun pb : P × B => inc pb.fst pb.snd = true).card =
          ∑ b : B, (Finset.univ.filter fun p : P => inc p b = true).card := by
        simp_rw [Finset.card_filter]
        exact Fintype.sum_prod_type_right _
      rw [hprod]
      simp_rw [hD.card_block, Finset.sum_const, Finset.card_univ, hB, smul_eq_mul]
    have hvm1 : v - 1 = q * (q + 1) := by
      rw [hv_q]
      ring_nf
      omega
    rw [hE_eq, hvm1]
    ring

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

private theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp_odd : p % 2 = 1) :
    (2 : ZMod p) ≠ 0 := by
  intro h0
  have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
  have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

private theorem card_nonzero_squares_zmod {p : ℕ} [Fact p.Prime] (hp_odd : p % 2 = 1) :
    (Finset.univ.filter fun x : ZMod p => x ≠ 0 ∧ ∃ y : ZMod p, x = y * y).card = (p - 1) / 2 := by
  have hp2_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  let Q := Finset.univ.filter fun x : ZMod p => x ≠ 0 ∧ ∃ y : ZMod p, x = y * y
  let NZ := Finset.univ.filter fun y : ZMod p => y ≠ 0
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp_odd
  have hfiber : ∀ x ∈ Q, (NZ.filter fun y => y * y = x).card = 2 := by
    intro x hx
    obtain ⟨hx0, y₀, hy₀⟩ := (Finset.mem_filter.mp hx).right
    have hy0_ne : y₀ ≠ 0 := by
      intro h
      rw [h, mul_zero] at hy₀
      exact hx0 hy₀
    have hne_neg : y₀ ≠ -y₀ := by
      intro h
      have h2y : (2 : ZMod p) * y₀ = 0 := by
        rw [two_mul]
        exact add_eq_zero_iff_eq_neg.mpr h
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
    have h1 : NZ = Finset.univ.erase (0 : ZMod p) := by
      ext y
      simp [NZ]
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
    obtain ⟨_, y₁, hy₁⟩ := (Finset.mem_filter.mp hx).right
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hnx
    obtain ⟨hz0, y₂, hy₂⟩ := (Finset.mem_filter.mp hz).right
    have hy2_ne : y₂ ≠ 0 := by
      intro h
      rw [h, mul_zero] at hy₂
      exact hz0 hy₂
    refine (ZMod.exists_sq_eq_neg_one_iff.mp ⟨y₁ * y₂⁻¹, ?_⟩) hp4
    have h3 : -(y₂ * y₂) = y₁ * y₁ := by rw [← hy₂, hy₁]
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
    have ha_mem : a ∈ Q ∪ NQ := by
      rw [hunion]
      exact Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
    rcases Finset.mem_union.mp ha_mem with hq | hnq
    · exact (Finset.mem_filter.mp hq).right.right
    · obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp hnq
      have hz_eq : z = -a := by linear_combination -hza
      rw [hz_eq] at hz
      exact absurd (Finset.mem_filter.mp hz).right.right hnot

private theorem card_sq_and_sub_one_sq_zmod {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    (Finset.univ.filter fun w : ZMod p =>
      (w ≠ 0 ∧ ∃ u : ZMod p, w = u * u) ∧ (w - 1 ≠ 0 ∧ ∃ v : ZMod p, w - 1 = v * v)).card =
      (p - 3) / 4 := by
  let S := Finset.univ.filter fun w : ZMod p =>
    (w ≠ 0 ∧ ∃ u : ZMod p, w = u * u) ∧ (w - 1 ≠ 0 ∧ ∃ v : ZMod p, w - 1 = v * v)
  let T := Finset.univ.filter fun t : ZMod p => t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  have hne_neg {z : ZMod p} (hz : z ≠ 0) : z ≠ -z := fun h => by
    have : (2 : ZMod p) * z = 0 := by
      rw [two_mul]
      linear_combination h
    exact (mul_eq_zero.mp this).elim h2_ne hz
  let f : ZMod p → ZMod p := fun t => ((t + t⁻¹) / 2) * ((t + t⁻¹) / 2)
  have hmaps : ∀ t ∈ T, f t ∈ S := by
    intro t ht
    obtain ⟨ht0, ht1, htm1⟩ := (Finset.mem_filter.mp ht).right
    have hft_sub : f t - 1 = ((t - t⁻¹) / 2) * ((t - t⁻¹) / 2) := by
      dsimp only [f]
      field_simp [ht0, h2_ne]
      ring
    have hu_ne : (t + t⁻¹) / 2 ≠ 0 := by
      intro h0
      have hsum : t + t⁻¹ = 0 := (div_eq_zero_iff.mp h0).resolve_right h2_ne
      have hsq : (-1 : ZMod p) = t * t := by
        have h1 : t * (t + t⁻¹) = 0 := by rw [hsum, mul_zero]
        rw [mul_add, mul_inv_cancel₀ ht0] at h1
        linear_combination -h1
      exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨t, hsq⟩) hp4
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
    rw [hft_sub]
    exact mul_ne_zero hv_ne hv_ne
  have hfiber : ∀ w ∈ S, (T.filter fun t => f t = w).card = 4 := by
    intro w hw
    obtain ⟨⟨hw0, u, hu⟩, ⟨hw1, v, hv⟩⟩ := (Finset.mem_filter.mp hw).right
    have hu0 : u ≠ 0 := fun h => by
      rw [h, mul_zero] at hu
      exact hw0 hu
    have hv0 : v ≠ 0 := fun h => by
      rw [h, mul_zero] at hv
      exact hw1 hv
    have huv : (u + v) * (u - v) = 1 := by linear_combination -hu + hv
    have huv_ne : u + v ≠ 0 := fun h => by
      rw [h, zero_mul] at huv
      exact zero_ne_one huv
    have humv_ne : u - v ≠ 0 := fun h => by
      rw [h, mul_zero] at huv
      exact zero_ne_one huv
    have hset : T.filter (fun t => f t = w) = {u + v, u - v, -(u + v), -(u - v)} := by
      ext t
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨ht0, _, _⟩, hft⟩
        have hsq_u : ((t + t⁻¹) / 2) ^ 2 = u ^ 2 := by
          rw [sq, sq, ← hu]
          exact hft
        have hsq_v : ((t - t⁻¹) / 2) ^ 2 = v ^ 2 := by
          have h1 : f t - 1 = ((t - t⁻¹) / 2) * ((t - t⁻¹) / 2) := by
            dsimp only [f]
            field_simp [ht0, h2_ne]
            ring
          rw [sq, sq, ← hv, ← hft]
          exact h1.symm
        have hsum_t : (t + t⁻¹) / 2 + (t - t⁻¹) / 2 = t := by
          field_simp [h2_ne]
          ring
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_u with hu' | hu' <;>
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_v with hv' | hv'
        · exact Or.inl (by rw [← hsum_t, hu', hv'])
        · exact Or.inr (Or.inl (by rw [← hsum_t, hu', hv']; ring))
        · exact Or.inr (Or.inr (Or.inr (by rw [← hsum_t, hu', hv']; ring)))
        · exact Or.inr (Or.inr (Or.inl (by rw [← hsum_t, hu', hv']; ring)))
      · have hcheck (a b : ZMod p) (ha : a = u ∨ a = -u) (hb : b = v ∨ b = -v) :
            let t := a + b
            (t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧ f t = w := by
          intro t
          have ha2 : a * a = w := by rcases ha with rfl | rfl <;> simp [hu]
          have hb2 : b * b = w - 1 := by rcases hb with rfl | rfl <;> simp [hv]
          have hab : (a + b) * (a - b) = 1 := by linear_combination ha2 - hb2
          have ht0 : t ≠ 0 := fun h => by
            rw [show a + b = 0 from h, zero_mul] at hab
            exact zero_ne_one hab
          have ht_inv : t⁻¹ = a - b := inv_eq_of_mul_eq_one_right hab
          have hb_ne : b ≠ 0 := hb.elim (fun h => h ▸ hv0) (fun h => h ▸ neg_ne_zero.mpr hv0)
          have hsign_ne {s : ZMod p} (hs : s⁻¹ = s) : t ≠ s := fun h1 => by
            have h2 : a - b = s := by rw [← ht_inv, h1, hs]
            have h2b : (2 : ZMod p) * b = 0 := by
              rw [two_mul]
              linear_combination h1 - h2
            exact (mul_eq_zero.mp h2b).elim h2_ne hb_ne
          refine ⟨⟨ht0, hsign_ne inv_one, hsign_ne (by rw [inv_neg, inv_one])⟩, ?_⟩
          dsimp only [f]
          rw [ht_inv]
          have havg : (a + b + (a - b)) / 2 = a := by
            rw [show a + b + (a - b) = 2 * a by ring, mul_div_cancel_left₀ a h2_ne]
          rw [havg, ha2]
        rintro (rfl | rfl | rfl | rfl)
        · exact hcheck u v (Or.inl rfl) (Or.inl rfl)
        · rw [sub_eq_add_neg]
          exact hcheck u (-v) (Or.inl rfl) (Or.inr rfl)
        · rw [neg_add]
          exact hcheck (-u) (-v) (Or.inr rfl) (Or.inr rfl)
        · rw [show -(u - v) = -u + v by ring]
          exact hcheck (-u) v (Or.inr rfl) (Or.inl rfl)
    have h4 : ({u + v, u - v, -(u + v), -(u - v)} : Finset (ZMod p)).card = 4 := by
      have hne1 : u + v ≠ u - v := fun h => hne_neg hv0 (by linear_combination h)
      have hne3 : u + v ≠ -(u - v) := fun h => hne_neg hu0 (by linear_combination h)
      have hne4 : u - v ≠ -(u + v) := fun h => hne_neg hu0 (by linear_combination h)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        exact fun h => hne1 (neg_injective h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne4, hne_neg humv_ne⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne1, hne_neg huv_ne, hne3⟩
    rw [hset, h4]
  have hcount : T.card = ∑ w ∈ S, (T.filter fun t => f t = w).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hT_card : T.card = p - 3 := by
    have hT_eq : T = Finset.univ \ {0, 1, -1} := by
      ext t
      simp [T]
    have h3 : ({(0 : ZMod p), 1, -1} : Finset (ZMod p)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        exact hne_neg one_ne_zero
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨one_ne_zero.symm, (neg_ne_zero.mpr one_ne_zero).symm⟩
    rw [hT_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, h3]
  have hsum : ∑ w ∈ S, (T.filter fun t => f t = w).card = S.card * 4 := by
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  rw [hT_card, hsum] at hcount
  change S.card = (p - 3) / 4
  omega

end PaleyHelpers

/-- **Paley (1933) `(p, (p - 1) / 2, (p - 3) / 4)` Hadamard Symmetric Design & Type-I Hadamard
Orthogonality** for every prime `p` with `p % 4 = 3`. -/
theorem isSymmetricDesign_paleyDesignInc {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    IsSymmetricDesign (paleyDesignInc p) p ((p - 1) / 2) ((p - 3) / 4) ∧
      paleyHadamardMatrix p * (paleyHadamardMatrix p).transpose = ((p + 1 : ℕ) : ℤ) • 1 := by
  have hneg_symm (x b : ZMod p) : paleyDesignInc p x b = paleyDesignInc p (-b) (-x) := by
    simp only [paleyDesignInc, show -b - -x = x - b by ring, ne_eq, neg_inj, eq_comm]
  have hQ_card : ∀ b : ZMod p,
      (Finset.univ.filter fun x : ZMod p => paleyDesignInc p x b = true).card = (p - 1) / 2 := by
    intro b
    rw [← card_nonzero_squares_zmod (p := p) (by omega)]
    exact Finset.card_equiv (Equiv.subRight b) fun x => by
      simp [paleyDesignInc, sub_ne_zero]
  have hInter : ∀ b₁ b₂ : ZMod p, b₁ ≠ b₂ →
      (Finset.univ.filter fun x : ZMod p =>
        paleyDesignInc p x b₁ = true ∧ paleyDesignInc p x b₂ = true).card = (p - 3) / 4 := by
    have hbase : ∀ a : ZMod p, a ≠ 0 → (∃ y : ZMod p, a = y * y) →
        (Finset.univ.filter fun x : ZMod p =>
          paleyDesignInc p x a = true ∧ paleyDesignInc p x 0 = true).card = (p - 3) / 4 := by
      intro a ha ⟨r, hr⟩
      have hr0 : r ≠ 0 := fun h => ha (by simpa [h] using hr)
      rw [← card_sq_and_sub_one_sq_zmod hp4]
      refine Finset.card_equiv (Equiv.mulRight₀ a⁻¹ (inv_ne_zero ha)) fun x => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, paleyDesignInc,
        decide_eq_true_eq, sub_zero, Equiv.mulRight₀_apply]
      constructor
      · rintro ⟨⟨hxa, y₁, hy₁⟩, ⟨hx0, y₂, hy₂⟩⟩
        have hsub : x * a⁻¹ - 1 = (x - a) * a⁻¹ := by field_simp [ha]
        refine ⟨⟨mul_ne_zero hx0 (inv_ne_zero ha), y₂ / r, ?_⟩,
          ⟨hsub ▸ mul_ne_zero (sub_ne_zero.mpr hxa) (inv_ne_zero ha), y₁ / r, ?_⟩⟩
        · rw [hy₂, hr]
          field_simp [hr0]
        · rw [hsub, hy₁, hr]
          field_simp [hr0]
      · rintro ⟨⟨hw0, u, hu⟩, ⟨hw1, v, hv⟩⟩
        have hx : x = (x * a⁻¹) * a := by field_simp [ha]
        refine ⟨⟨fun h => hw1 (by simp [h, ha]), v * r, ?_⟩,
          ⟨fun h => hw0 (by simp [h]), u * r, ?_⟩⟩
        · rw [show x - a = (x * a⁻¹ - 1) * a by field_simp [ha], hv, hr]
          ring
        · rw [hx, hu, hr]
          ring
    have hshift (d₁ d₂ : ZMod p) :
        (Finset.univ.filter fun x : ZMod p =>
          paleyDesignInc p x d₁ = true ∧ paleyDesignInc p x d₂ = true).card =
        (Finset.univ.filter fun x : ZMod p =>
          paleyDesignInc p x (d₁ - d₂) = true ∧ paleyDesignInc p x 0 = true).card :=
      Finset.card_equiv (Equiv.subRight d₂) fun x => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, paleyDesignInc,
          decide_eq_true_eq, sub_zero, Equiv.subRight_apply, sub_sub_sub_cancel_right]
        exact and_congr (and_congr (not_congr sub_left_inj.symm) Iff.rfl)
          (and_congr sub_ne_zero.symm Iff.rfl)
    intro b₁ b₂ hne
    have hne_sub : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne
    by_cases hsq : ∃ y : ZMod p, b₁ - b₂ = y * y
    · rw [hshift b₁ b₂]
      exact hbase (b₁ - b₂) hne_sub hsq
    · have hsq_neg : ∃ y : ZMod p, b₂ - b₁ = y * y := by
        rw [show b₂ - b₁ = -(b₁ - b₂) by ring]
        by_contra hnot
        exact hsq ((sq_or_neg_sq_zmod hp4 hne_sub).mpr hnot)
      have hcomm : (Finset.univ.filter fun x : ZMod p =>
          paleyDesignInc p x b₁ = true ∧ paleyDesignInc p x b₂ = true) =
          (Finset.univ.filter fun x : ZMod p =>
          paleyDesignInc p x b₂ = true ∧ paleyDesignInc p x b₁ = true) := by
        ext x
        simp [and_comm]
      rw [hcomm, hshift b₂ b₁]
      exact hbase (b₂ - b₁) (sub_ne_zero.mpr hne.symm) hsq_neg
  have hD : IsSymmetricDesign (paleyDesignInc p) p ((p - 1) / 2) ((p - 3) / 4) :=
    { card_points := ZMod.card p
      card_blocks := ZMod.card p
      card_block := hQ_card
      card_inter := hInter }
  have hanti : ∀ x y : ZMod p, x ≠ y →
      (paleyDesignInc p x y = true ↔ paleyDesignInc p y x = false) := fun x y hne => by
    simp only [paleyDesignInc, decide_eq_true_eq, decide_eq_false_iff_not, hne, hne.symm,
      ne_eq, not_false_eq_true, true_and]
    rw [show y - x = -(x - y) by ring]
    exact sq_or_neg_sq_zmod hp4 (sub_ne_zero.mpr hne)
  have hrow_card (x : ZMod p) :
      (Finset.univ.filter fun y : ZMod p => paleyDesignInc p x y = true).card = (p - 1) / 2 := by
    rw [← hQ_card (-x)]
    exact Finset.card_equiv (Equiv.neg (ZMod p)) fun y => by
      simp [hneg_symm x y]
  have hrow_inter (x₁ x₂ : ZMod p) (hne : x₁ ≠ x₂) :
      (Finset.univ.filter fun y : ZMod p =>
        paleyDesignInc p x₁ y = true ∧ paleyDesignInc p x₂ y = true).card = (p - 3) / 4 := by
    rw [← hInter (-x₁) (-x₂) (fun h => hne (neg_injective h))]
    exact Finset.card_equiv (Equiv.neg (ZMod p)) fun y => by
      simp [hneg_symm x₁ y, hneg_symm x₂ y]
  let δ (u z : ZMod p) : ℤ := if u = z then 1 else 0
  let I (u z : ZMod p) : ℤ := if paleyDesignInc p u z = true then 1 else 0
  let sgn (u z : ZMod p) : ℤ :=
    if u = z then 1 else if paleyDesignInc p u z = true then 1 else -1
  have hsgn_eq (u z : ZMod p) : sgn u z = 2 * δ u z + 2 * I u z - 1 := by
    dsimp only [sgn, δ, I]
    by_cases huz : u = z
    · subst huz
      simp [paleyDesignInc]
    · cases paleyDesignInc p u z <;> simp [huz]
  have hsum_inc (u : ZMod p) : ∑ z : ZMod p, I u z = ((p - 1) / 2 : ℕ) := by
    dsimp only [I]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hrow_card u]
  have hrow_sum (u : ZMod p) : ∑ z : ZMod p, sgn u z = 1 := by
    simp_rw [hsgn_eq u, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_inc u]
    have h1 : ∑ z : ZMod p, δ u z = 1 := by simp [δ]
    rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    omega
  refine ⟨hD, ?_⟩
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fintype.sum_option]
  cases r with
  | none =>
    cases c with
    | none =>
      simp [paleyHadamardMatrix, ZMod.card]
      ring
    | some y =>
      simp only [paleyHadamardMatrix, Matrix.of_apply, reduceCtorEq, ↓reduceIte, mul_zero,
        one_mul, neg_mul]
      change 1 + ∑ z : ZMod p, -sgn y z = 0
      rw [Finset.sum_neg_distrib, hrow_sum y]
      ring
  | some x =>
    cases c with
    | none =>
      simp only [paleyHadamardMatrix, Matrix.of_apply, reduceCtorEq, ↓reduceIte, mul_zero,
        mul_neg, mul_one]
      change 1 + ∑ z : ZMod p, -sgn x z = 0
      rw [Finset.sum_neg_distrib, hrow_sum x]
      ring
    | some y =>
      by_cases hxy : x = y
      · subst hxy
        simp only [paleyHadamardMatrix, Matrix.of_apply, ↓reduceIte, mul_one]
        have h1 : ∀ z : ZMod p, sgn x z * sgn x z = 1 := fun z => by
          dsimp only [sgn]
          by_cases hxz : x = z
          · simp [hxz]
          · cases paleyDesignInc p x z <;> simp [hxz]
        change 1 + ∑ z : ZMod p, sgn x z * sgn x z = ((p + 1 : ℕ) : ℤ)
        simp_rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
        push_cast
        ring
      · simp only [paleyHadamardMatrix, Matrix.of_apply, Option.some.injEq, hxy, ↓reduceIte,
          mul_zero, mul_one]
        change 1 + ∑ z : ZMod p, sgn x z * sgn y z = 0
        have hprod (z : ZMod p) : sgn x z * sgn y z =
            4 * (δ x z * δ y z) + 4 * (δ x z * I y z) + 4 * (I x z * δ y z) + 4 * (I x z * I y z) -
            2 * δ x z - 2 * δ y z - 2 * I x z - 2 * I y z + 1 := by
          rw [hsgn_eq x z, hsgn_eq y z]
          ring
        simp only [hprod, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hsum_inc]
        have hs0 : ∑ z : ZMod p, δ x z * δ y z = 0 := by simp [δ, hxy]
        have hs1 : ∑ z : ZMod p, δ x z * I y z = I y x := by simp [δ]
        have hs2 : ∑ z : ZMod p, I x z * δ y z = I x y := by simp [δ]
        have hs12 : I y x + I x y = 1 := by
          dsimp only [I]
          cases hpxy : paleyDesignInc p x y
          · have hpyx : paleyDesignInc p y x = true := by
              by_contra h
              exact Bool.noConfusion (hpxy ▸ (hanti x y hxy).mpr (Bool.eq_false_iff.mpr h))
            simp [hpyx]
          · simp [(hanti x y hxy).mp hpxy]
        have hs3 : ∑ z : ZMod p, I x z * I y z = ((p - 3) / 4 : ℕ) := by
          have hrew (z : ZMod p) : I x z * I y z =
              if paleyDesignInc p x z = true ∧ paleyDesignInc p y z = true then 1 else 0 := by
            dsimp only [I]
            cases paleyDesignInc p x z <;> cases paleyDesignInc p y z <;> simp
          simp_rw [hrew]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hrow_inter x y hxy]
        have hpx : ∑ z : ZMod p, δ x z = 1 := by simp [δ]
        have hpy : ∑ z : ZMod p, δ y z = 1 := by simp [δ]
        rw [hs0, hs1, hs2, hs3, hpx, hpy, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one]
        omega

/-! ### 4. Fisher (1940), Majumdar (1953) nonuniform Fisher, & de Bruijn–Erdős (1948) `iff` -/

/-- General `(v, b, r, k, lam)` balanced incomplete block design (`BIBD`). -/
structure IsBIBD {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    (inc : P → B → Bool) (v b r k lam : ℕ) : Prop where
  card_points : Fintype.card P = v
  card_blocks : Fintype.card B = b
  card_block : ∀ bl : B, (Finset.univ.filter fun p : P => inc p bl = true).card = k
  card_point : ∀ p : P, (Finset.univ.filter fun bl : B => inc p bl = true).card = r
  card_pair : ∀ p₁ p₂ : P, p₁ ≠ p₂ →
    (Finset.univ.filter fun bl : B => inc p₁ bl = true ∧ inc p₂ bl = true).card = lam

/-- **Majumdar's (1953) Nonuniform Fisher Theorem:** any injective family of nonempty subsets of
`κ` whose distinct members pairwise meet in `lam` points has size `|ι| ≤ |κ|`. -/
theorem majumdar_card_le_of_card_inter_eq {ι : Type*} {κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (A : ι → Finset κ) {lam : ℕ}
    (hInj : Function.Injective A) (hNe : ∀ i : ι, (A i).Nonempty)
    (hInter : ∀ i j : ι, i ≠ j → (A i ∩ A j).card = lam) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  by_cases hle1 : Fintype.card ι ≤ 1
  · rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · omega
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
      have hκ : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨(hNe i₀).choose⟩
      omega
  · have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hge_lam : ∀ i : ι, lam ≤ (A i).card := fun i => by
      obtain ⟨j, hij⟩ := exists_ne i
      calc lam = (A i ∩ A j).card := (hInter i j hij.symm).symm
        _ ≤ (A i).card := Finset.card_le_card Finset.inter_subset_left
    by_cases hex : ∃ i₀ : ι, (A i₀).card = lam
    · -- Case 1: some set `A i₀` has size `lam`; complements `A i \ A i₀` are pairwise disjoint.
      obtain ⟨i₀, hi₀⟩ := hex
      have hlam_pos : 1 ≤ lam := hi₀ ▸ Finset.card_pos.mpr (hNe i₀)
      have hsub : ∀ i : ι, A i₀ ⊆ A i := fun i => by
        by_cases h : i = i₀
        · subst h
          exact Finset.Subset.rfl
        · have hcard_eq : (A i ∩ A i₀).card = (A i₀).card := by rw [hInter i i₀ h, hi₀]
          have heq : A i ∩ A i₀ = A i₀ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard_eq.ge
          exact heq ▸ Finset.inter_subset_left
      have hne_sdiff : ∀ i : ι, i ≠ i₀ → (A i \ A i₀).Nonempty := fun i hne => by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hne (hInj (Finset.Subset.antisymm hemp (hsub i)))
      have hdisj : ∀ i j : ι, i ≠ j → i ≠ i₀ → j ≠ i₀ → Disjoint (A i \ A i₀) (A j \ A i₀) :=
        fun i j hij _ _ => Finset.disjoint_left.mpr fun x hxi hxj => by
          have hxi' := Finset.mem_sdiff.mp hxi
          have hxj' := Finset.mem_sdiff.mp hxj
          have hcard_eq : (A i ∩ A j).card = (A i₀).card := by rw [hInter i j hij, hi₀]
          have heq : A i₀ = A i ∩ A j :=
            Finset.eq_of_subset_of_card_le (Finset.subset_inter (hsub i) (hsub j)) hcard_eq.le
          exact hxi'.right (heq ▸ Finset.mem_inter.mpr ⟨hxi'.left, hxj'.left⟩)
      let S := Finset.univ.erase i₀
      have hpick : ∀ i ∈ S, ∃ x ∈ Finset.univ \ A i₀, x ∈ A i \ A i₀ := fun i hi => by
        obtain ⟨x, hx⟩ := hne_sdiff i (Finset.ne_of_mem_erase hi)
        exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).right⟩, hx⟩
      choose f hf_mem hf_in using hpick
      have hcard_le : S.card ≤ (Finset.univ \ A i₀).card := by
        refine Finset.card_le_card_of_injOn
          (fun i => if hi : i ∈ S then f i hi else (hNe i₀).choose) ?_ ?_
        · intro i hi
          have hi' : i ∈ S := hi
          simp only [Finset.mem_coe, hi', ↓reduceDIte]
          exact hf_mem i hi'
        · intro i hi j hj heq
          have hi' : i ∈ S := hi
          have hj' : j ∈ S := hj
          simp only [hi', hj', ↓reduceDIte] at heq
          by_contra hne
          have hdj := hdisj i j hne (Finset.ne_of_mem_erase hi') (Finset.ne_of_mem_erase hj')
          exact Finset.disjoint_left.mp hdj (hf_in i hi') (heq ▸ hf_in j hj')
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
        have hsum : (∑ x : κ, (if x ∈ A i then (1 : ℚ) else 0) * (if x ∈ A j then 1 else 0)) =
            ((A i ∩ A j).card : ℚ) := by
          have h1 : ∀ x : κ, (if x ∈ A i then (1 : ℚ) else 0) * (if x ∈ A j then 1 else 0) =
              if x ∈ A i ∩ A j then 1 else 0 := fun x => by
            by_cases h1 : x ∈ A i <;> by_cases h2 : x ∈ A j <;> simp [h1, h2]
          simp_rw [h1]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          congr 1
          ext x
          simp
        rw [hsum]
        by_cases h : i = j
        · subst h
          simp
        · rw [hInter i j h]
          simp [h]
      have hinj_lin : Function.Injective (Matrix.mulVecLin M.transpose) := by
        refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
        have hdot0 : dotProduct (M.transpose *ᵥ v) (M.transpose *ᵥ v) = 0 := by
          change M.transpose *ᵥ v = 0 at hv
          rw [hv, dotProduct_zero]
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
              fun j => by
                by_cases hij : i = j
                · simp [hij]
                  ring
                · simp [hij]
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
          have : (lam : ℚ) < ((A i).card : ℚ) := Nat.cast_lt.mpr (hgt i)
          linarith
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi0).resolve_left (ne_of_gt hpos))
      simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj_lin

/-- **Fisher's (1940) BIBD Parameter Laws & Inequality `v ≤ b`.** -/
theorem IsBIBD.params_and_fisher_le {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v b r k lam : ℕ} (hD : IsBIBD inc v b r k lam)
    (hv : 2 ≤ v) (hlam : 1 ≤ lam) (hkv : k < v) :
    v * r = b * k ∧ r * (k - 1) = lam * (v - 1) ∧ v ≤ b := by
  classical
  have hvr : v * r = b * k := by
    have hL : ∑ p : P, (Finset.univ.filter fun bl : B => inc p bl = true).card = v * r := by
      simp_rw [hD.card_point, Finset.sum_const, Finset.card_univ, hD.card_points, smul_eq_mul]
    have hR : ∑ bl : B, (Finset.univ.filter fun p : P => inc p bl = true).card = b * k := by
      simp_rw [hD.card_block, Finset.sum_const, Finset.card_univ, hD.card_blocks, smul_eq_mul]
    rw [← hL, ← hR]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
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
        ext p
        simp [and_comm]
      rw [heq, Finset.card_filter]
    rw [Finset.sum_congr rfl hstepL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun bl _ => ?_
    by_cases h1 : inc p₀ bl = true
    · by_cases h2 : inc p bl = true <;> simp [h1, h2]
    · simp [h1]
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have : r = 0 := by omega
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
        ext bl
        simp [A]
      rw [heq]
      exact hD.card_pair p₁ p₂ hne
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
        by_contra hk0
        have : k = 0 := by omega
        rw [this, mul_zero] at hvr
        have : 0 < v * r := Nat.mul_pos (by omega) (by omega)
        omega
      omega
    have hmaj := majumdar_card_le_of_card_inter_eq A hInj hNe hInter
    rwa [hD.card_points, hD.card_blocks] at hmaj
  exact ⟨hvr, hrk, hvb⟩

/-- Nondegenerate finite linear space on `P`: every line has `2 ≤ |ℓ| < |P|`, and every two
distinct points lie on a unique line in `L`. -/
structure IsFiniteLinearSpace {P : Type*} [Fintype P] [DecidableEq P]
    (L : Finset (Finset P)) : Prop where
  two_le_card : ∀ ℓ ∈ L, 2 ≤ ℓ.card
  card_lt_univ : ∀ ℓ ∈ L, ℓ.card < Fintype.card P
  existsUnique_line : ∀ p q : P, p ≠ q → ∃! ℓ : Finset P, ℓ ∈ L ∧ p ∈ ℓ ∧ q ∈ ℓ

/-- A near-pencil on `P` (`|P| ≥ 3`): one line `univ \ {p₀}` of size `|P| - 1` together with the
`|P| - 1` two-point lines `{p₀, q}` (`q ≠ p₀`). -/
@[expose] def IsNearPencil {P : Type*} [Fintype P] [DecidableEq P]
    (L : Finset (Finset P)) : Prop :=
  3 ≤ Fintype.card P ∧ ∃ p₀ : P,
    L = insert (Finset.univ.erase p₀)
      ((Finset.univ.erase p₀).image fun q => ({p₀, q} : Finset P))

/-- Every near-pencil on `P` has exactly `|P|` lines. -/
theorem IsNearPencil.card {P : Type*} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hNP : IsNearPencil L) :
    L.card = Fintype.card P := by
  obtain ⟨hP3, p₀, rfl⟩ := hNP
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

/-- A nondegenerate projective-plane linear space of order `n ≥ 2` on `P`. -/
@[expose] def IsProjectivePlaneSpace {P : Type*} [Fintype P] [DecidableEq P]
    (L : Finset (Finset P)) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ Fintype.card P = n ^ 2 + n + 1 ∧ L.card = n ^ 2 + n + 1 ∧
    (∀ ℓ ∈ L, ℓ.card = n + 1) ∧
    ∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → (ℓ₁ ∩ ℓ₂).card = 1

section LinearSpaceHelpers

private theorem card_inter_le_one_of_linearSpace {P : Type*} [Fintype P] [DecidableEq P]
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

private theorem line_card_le_pointDeg {P : Type*} [Fintype P] [DecidableEq P]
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

private theorem line_card_lt_pointDeg_of_disjoint {P : Type*} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hL : IsFiniteLinearSpace L)
    {p : P} {ℓ₁ ℓ₂ : Finset P} (h1 : ℓ₁ ∈ L) (h2 : ℓ₂ ∈ L)
    (hp1 : p ∈ ℓ₁) (hdisj : ℓ₁ ∩ ℓ₂ = ∅) :
    ℓ₂.card < (L.filter fun ℓ => p ∈ ℓ).card := by
  classical
  have hp2 : p ∉ ℓ₂ := fun hp2 => by
    have : p ∈ ℓ₁ ∩ ℓ₂ := Finset.mem_inter.mpr ⟨hp1, hp2⟩
    rw [hdisj] at this
    exact Finset.notMem_empty p this
  have hlines : ∀ q ∈ ℓ₂, ∃ ℓ' ∈ (L.filter fun ℓ => p ∈ ℓ).erase ℓ₁, q ∈ ℓ' := fun q hq2 => by
    have hpq : p ≠ q := fun h => hp2 (h ▸ hq2)
    obtain ⟨ℓ', ⟨hℓ'L, hp', hq'⟩, _⟩ := hL.existsUnique_line p q hpq
    have hne1 : ℓ' ≠ ℓ₁ := fun h => by
      have : q ∈ ℓ₁ ∩ ℓ₂ := Finset.mem_inter.mpr ⟨h ▸ hq', hq2⟩
      rw [hdisj] at this
      exact Finset.notMem_empty q this
    exact ⟨ℓ', Finset.mem_erase.mpr ⟨hne1, Finset.mem_filter.mpr ⟨hℓ'L, hp'⟩⟩, hq'⟩
  choose f hf_mem hf_q using hlines
  have hcard_le : ℓ₂.card ≤ ((L.filter fun ℓ => p ∈ ℓ).erase ℓ₁).card := by
    refine Finset.card_le_card_of_injOn (fun q => if hq : q ∈ ℓ₂ then f q hq else ℓ₂) ?_ ?_
    · intro q hq
      have hq' : q ∈ ℓ₂ := hq
      simp only [Finset.mem_coe, hq', ↓reduceDIte]
      exact hf_mem q hq'
    · intro q₁ hq₁ q₂ hq₂ heq
      have h1' : q₁ ∈ ℓ₂ := hq₁
      have h2' : q₂ ∈ ℓ₂ := hq₂
      simp only [h1', h2', ↓reduceDIte] at heq
      by_contra hqne
      have hf' := Finset.mem_filter.mp (Finset.mem_of_mem_erase (hf_mem q₁ h1'))
      obtain ⟨_, _, huniq⟩ := hL.existsUnique_line q₁ q₂ hqne
      have hfeq : f q₁ h1' = ℓ₂ :=
        (huniq _ ⟨hf'.left, hf_q q₁ h1', heq ▸ hf_q q₂ h2'⟩).trans (huniq _ ⟨h2, h1', h2'⟩).symm
      exact hp2 (hfeq ▸ hf'.right)
  have hmem1 : ℓ₁ ∈ L.filter (fun ℓ => p ∈ ℓ) := Finset.mem_filter.mpr ⟨h1, hp1⟩
  have hpos : 0 < (L.filter fun ℓ => p ∈ ℓ).card := Finset.card_pos.mpr ⟨ℓ₁, hmem1⟩
  rw [Finset.card_erase_of_mem hmem1] at hcard_le
  omega

private theorem exists_line_notMem {P : Type*} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hP : 2 ≤ Fintype.card P) (hL : IsFiniteLinearSpace L) (p : P) :
    ∃ ℓ ∈ L, p ∉ ℓ := by
  have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q, hqp⟩ := exists_ne p
  obtain ⟨ℓ₁, ⟨hℓ₁L, hp1, hq1⟩, _⟩ := hL.existsUnique_line p q hqp.symm
  have hlt : ℓ₁.card < (Finset.univ : Finset P).card := by
    rw [Finset.card_univ]
    exact hL.card_lt_univ ℓ₁ hℓ₁L
  obtain ⟨r, _, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hqr : q ≠ r := fun h => hr_not (h ▸ hq1)
  obtain ⟨ℓ₂, ⟨hℓ₂L, hq2, hr2⟩, _⟩ := hL.existsUnique_line q r hqr
  refine ⟨ℓ₂, hℓ₂L, fun hp2 => ?_⟩
  obtain ⟨_, _, huniq_pq⟩ := hL.existsUnique_line p q hqp.symm
  have h12 : ℓ₂ = ℓ₁ := (huniq_pq ℓ₂ ⟨hℓ₂L, hp2, hq2⟩).trans (huniq_pq ℓ₁ ⟨hℓ₁L, hp1, hq1⟩).symm
  exact hr_not (h12 ▸ hr2)

private theorem sum_card_sub_one_eq_card_sub_one {P : Type*} [Fintype P] [DecidableEq P]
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
    · rintro ⟨_, _, hqp, _⟩
      exact hqp
    · intro hqp
      obtain ⟨ℓ, ⟨hℓL, hpℓ, hqℓ⟩, _⟩ := hL.existsUnique_line p q hqp.symm
      exact ⟨ℓ, ⟨hℓL, hpℓ⟩, hqp, hqℓ⟩
  have hcard := Finset.card_biUnion hdisj
  rw [hbiUnion, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hℓ).right]

private theorem isNearPencil_of_card_sdiff_eq_one {P : Type*} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hL : IsFiniteLinearSpace L) (hEq : L.card = Fintype.card P)
    {ℓ₀ : Finset P} (hℓ₀L : ℓ₀ ∈ L) (hdiff : (Finset.univ \ ℓ₀).card = 1) :
    IsNearPencil L := by
  obtain ⟨p₀, hp₀_eq⟩ := Finset.card_eq_one.mp hdiff
  have hℓ₀_eq : ℓ₀ = Finset.univ.erase p₀ := by
    ext x
    have hmem : x ∈ Finset.univ \ ℓ₀ ↔ x = p₀ := by rw [hp₀_eq, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, and_true] at hmem ⊢
    tauto
  have hv_ge3 : 3 ≤ Fintype.card P := by
    have h1 := hL.two_le_card ℓ₀ hℓ₀L
    have h2 := hL.card_lt_univ ℓ₀ hℓ₀L
    omega
  let NP := insert (Finset.univ.erase p₀)
    ((Finset.univ.erase p₀).image fun q => ({p₀, q} : Finset P))
  have hNP_card : NP.card = Fintype.card P := IsNearPencil.card ⟨hv_ge3, p₀, rfl⟩
  refine ⟨hv_ge3, p₀, Finset.eq_of_subset_of_card_le ?_ (by rw [hNP_card, hEq])⟩
  intro ℓ hℓL
  by_cases h : ℓ = ℓ₀
  · rw [h, hℓ₀_eq]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    have hle1 := card_inter_le_one_of_linearSpace hL hℓL hℓ₀L h
    have hp0_in : p₀ ∈ ℓ := by
      by_contra hnot
      have hsub : ℓ ⊆ ℓ₀ := fun x hx => by
        rw [hℓ₀_eq]
        exact Finset.mem_erase.mpr ⟨fun hx0 => hnot (hx0 ▸ hx), Finset.mem_univ x⟩
      have h2 := hL.two_le_card ℓ hℓL
      rw [← Finset.inter_eq_left.mpr hsub] at h2
      omega
    have hsub_er : ℓ.erase p₀ ⊆ ℓ₀ := fun x hx => by
      rw [hℓ₀_eq]
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩
    have hcard_er_le : (ℓ.erase p₀).card ≤ 1 := by
      calc (ℓ.erase p₀).card = (ℓ.erase p₀ ∩ ℓ₀).card := by rw [Finset.inter_eq_left.mpr hsub_er]
        _ ≤ (ℓ ∩ ℓ₀).card :=
            Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset p₀ ℓ))
        _ ≤ 1 := hle1
    have hcard_er_ge : 1 ≤ (ℓ.erase p₀).card := by
      rw [Finset.card_erase_of_mem hp0_in]
      have := hL.two_le_card ℓ hℓL
      omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (le_antisymm hcard_er_le hcard_er_ge)
    have hqp : q ≠ p₀ := Finset.ne_of_mem_erase (hq ▸ Finset.mem_singleton_self q)
    refine Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩, ?_⟩
    ext x
    have : x ∈ ℓ ↔ x = p₀ ∨ x ∈ ℓ.erase p₀ := by by_cases hx : x = p₀ <;> simp [hx, hp0_in]
    rw [this, hq]
    simp

end LinearSpaceHelpers

/-- **de Bruijn–Erdős (1948) Finite Linear Space Theorem with Complete Equality `iff`:**
every finite linear space on `|P| ≥ 2` satisfies `|P| ≤ |L|`, with equality `|L| = |P|` iff `L`
is either a near-pencil or a nondegenerate finite projective plane (mutually exclusive). -/
theorem de_bruijn_erdos_le_and_eq_iff {P : Type*} [Fintype P] [DecidableEq P]
    {L : Finset (Finset P)} (hP : 2 ≤ Fintype.card P) (hL : IsFiniteLinearSpace L) :
    Fintype.card P ≤ L.card ∧
      ¬ (IsNearPencil L ∧ IsProjectivePlaneSpace L) ∧
      (L.card = Fintype.card P ↔ IsNearPencil L ∨ IsProjectivePlaneSpace L) := by
  classical
  -- 1. Inequality `|P| ≤ |L|` via Majumdar on point-pencils (`lam = 1`).
  have hle : Fintype.card P ≤ L.card := by
    let A' : P → Finset {ℓ : Finset P // ℓ ∈ L} := fun p => Finset.univ.filter fun ℓ => p ∈ ℓ.val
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
    have hInj : Function.Injective A' := fun p q heq => by
      by_contra hpq
      obtain ⟨ℓ₀, ⟨hℓ₀L, hp₀, hq₀⟩, huniq⟩ := hL.existsUnique_line p q hpq
      have hall : ∀ r : P, r ∈ ℓ₀ := fun r => by
        by_cases hrp : r = p
        · exact hrp ▸ hp₀
        · obtain ⟨ℓ, ⟨hℓL, hpℓ, hrℓ⟩, _⟩ := hL.existsUnique_line p r (Ne.symm hrp)
          have hmem_q : (⟨ℓ, hℓL⟩ : {ℓ // ℓ ∈ L}) ∈ A' q :=
            heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpℓ⟩
          exact huniq ℓ ⟨hℓL, hpℓ, (Finset.mem_filter.mp hmem_q).right⟩ ▸ hrℓ
      have hcard_eq : ℓ₀.card = Fintype.card P := by
        rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ]
      exact (lt_irrefl _) (hcard_eq ▸ hL.card_lt_univ ℓ₀ hℓ₀L)
    simpa only [Fintype.card_coe] using majumdar_card_le_of_card_inter_eq A' hInj hNe hInter
  -- 2. Mutual exclusivity of `IsNearPencil L` and `IsProjectivePlaneSpace L`.
  have hexcl : ¬ (IsNearPencil L ∧ IsProjectivePlaneSpace L) := by
    rintro ⟨⟨hP3, p₀, hNP⟩, ⟨n, hn2, _, _, hcard_n, _⟩⟩
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ]
      omega : 0 < (Finset.univ.erase p₀).card)
    have h2 : ({p₀, q} : Finset P).card = 2 := Finset.card_pair (Finset.ne_of_mem_erase hq).symm
    have h3 := hcard_n {p₀, q} (hNP ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hq, rfl⟩))
    omega
  -- 3. Equality characterization `L.card = |P| ↔ IsNearPencil L ∨ IsProjectivePlaneSpace L`.
  refine ⟨hle, hexcl, ⟨fun hEq => ?_, ?_⟩⟩
  · -- Conway's proof of equality.
    set v : ℕ := Fintype.card P
    let r : P → ℕ := fun p => (L.filter fun ℓ => p ∈ ℓ).card
    have hr_lt : ∀ p : P, r p < v := fun p => by
      obtain ⟨ℓ, hℓL, hp_not⟩ := exists_line_notMem hP hL p
      have hsub : L.filter (fun ℓ' => p ∈ ℓ') ⊆ L.erase ℓ := fun ℓ' hℓ' => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hℓ'
        exact Finset.mem_erase.mpr ⟨fun h => hp_not (h ▸ h2), h1⟩
      have hle' : r p ≤ L.card - 1 :=
        (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hℓL)
      omega
    have hconway_eq : ∀ p : P, ∀ ℓ ∈ L, p ∉ ℓ → ℓ.card = r p := by
      let NI := (Finset.univ ×ˢ L).filter fun x : P × Finset P => x.fst ∉ x.snd
      have hle_term : ∀ x ∈ NI,
          ((v - x.snd.card : ℕ) : ℚ)⁻¹ ≤ ((v - r x.fst : ℕ) : ℚ)⁻¹ := fun x hx => by
        have hx' := Finset.mem_filter.mp hx
        exact inv_anti₀ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hr_lt x.fst)))
          (Nat.cast_le.mpr (Nat.sub_le_sub_left
            (line_card_le_pointDeg hL (Finset.mem_product.mp hx'.left).right hx'.right) v))
      have hsumL : ∑ x ∈ NI, ((v - x.snd.card : ℕ) : ℚ)⁻¹ = (v : ℚ) := by
        rw [Finset.sum_filter, Finset.sum_product_right]
        calc ∑ ℓ ∈ L, ∑ p : P, (if p ∉ ℓ then ((v - ℓ.card : ℕ) : ℚ)⁻¹ else 0)
            = ∑ _ℓ ∈ L, (1 : ℚ) := Finset.sum_congr rfl fun ℓ hℓ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                  show (Finset.univ.filter fun p : P => p ∉ ℓ) = Finset.univ \ ℓ by
                    ext p
                    simp,
                  Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
                exact mul_inv_cancel₀
                  (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (hL.card_lt_univ ℓ hℓ)))
          _ = (v : ℚ) := by rw [Finset.sum_const, hEq, nsmul_eq_mul, mul_one]
      have hsumR : ∑ x ∈ NI, ((v - r x.fst : ℕ) : ℚ)⁻¹ = (v : ℚ) := by
        rw [Finset.sum_filter, Finset.sum_product]
        calc ∑ p : P, ∑ ℓ ∈ L, (if p ∉ ℓ then ((v - r p : ℕ) : ℚ)⁻¹ else 0)
            = ∑ _p : P, (1 : ℚ) := Finset.sum_congr rfl fun p _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                have hc : (L.filter fun ℓ => p ∉ ℓ).card = v - r p := by
                  have := Finset.card_filter_add_card_filter_not (s := L) (p := fun ℓ => p ∈ ℓ)
                  dsimp only [r]
                  omega
                rw [hc]
                exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (hr_lt p)))
          _ = (v : ℚ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hdiff_zero : ∑ x ∈ NI,
          (((v - r x.fst : ℕ) : ℚ)⁻¹ - ((v - x.snd.card : ℕ) : ℚ)⁻¹) = 0 := by
        rw [Finset.sum_sub_distrib, hsumR, hsumL, sub_self]
      intro p ℓ hℓL hp_not
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
        sub_nonneg.mpr (hle_term x hx)).mp hdiff_zero (p, ℓ)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ p, hℓL⟩, hp_not⟩)
      have hsub_eq : v - r p = v - ℓ.card := Nat.cast_injective (inv_injective (sub_eq_zero.mp hx0))
      have h1 := hr_lt p
      have h2 := hL.card_lt_univ ℓ hℓL
      omega
    obtain ⟨ℓ_max, hℓ_maxL, hmax⟩ := L.exists_max_image Finset.card (Finset.card_pos.mp (by omega))
    set k_max : ℕ := ℓ_max.card
    by_cases hunif : ∀ ℓ ∈ L, ℓ.card = k_max
    · -- Uniform branch: either `n = 1` (triangle, a near-pencil) or `n ≥ 2` (projective plane).
      have hr_all : ∀ p : P, r p = k_max := fun p => by
        obtain ⟨ℓ, hℓL, hp_not⟩ := exists_line_notMem hP hL p
        exact (hconway_eq p ℓ hℓL hp_not).symm.trans (hunif ℓ hℓL)
      obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card P)
      have hv_eq_quad : v - 1 = k_max * (k_max - 1) := by
        rw [← sum_card_sub_one_eq_card_sub_one hL p₀,
          Finset.sum_congr rfl fun ℓ hℓ => by rw [hunif ℓ (Finset.mem_filter.mp hℓ).left],
          Finset.sum_const, smul_eq_mul]
        exact congrArg (· * (k_max - 1)) (hr_all p₀)
      have hk2 : 2 ≤ k_max := hL.two_le_card ℓ_max hℓ_maxL
      set n : ℕ := k_max - 1
      have hk_eq : k_max = n + 1 := by omega
      have hv_n : v = n ^ 2 + n + 1 := by
        calc v = (v - 1) + 1 := by omega
          _ = (n + 1) * n + 1 := by rw [hv_eq_quad, hk_eq]
          _ = n ^ 2 + n + 1 := by ring
      rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ n) with hn1 | hn2
      · refine Or.inl (isNearPencil_of_card_sdiff_eq_one hL hEq hℓ_maxL ?_)
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        change v - k_max = 1
        rw [hv_n, hk_eq, ← hn1]
        decide
      · refine Or.inr ⟨n, by omega, hv_n, by rw [hEq, hv_n],
          fun ℓ hℓ => (hunif ℓ hℓ).trans hk_eq, fun ℓ₁ h1 ℓ₂ h2 hne => ?_⟩
        have hle1 := card_inter_le_one_of_linearSpace hL h1 h2 hne
        have hge1 : 1 ≤ (ℓ₁ ∩ ℓ₂).card := by
          by_contra h0
          obtain ⟨p, hp1⟩ := Finset.card_pos.mp (show 0 < ℓ₁.card by
            have := hL.two_le_card ℓ₁ h1
            omega)
          have hlt := line_card_lt_pointDeg_of_disjoint hL h1 h2 hp1
            (Finset.card_eq_zero.mp (by omega))
          have hrp := hr_all p
          have h2c := hunif ℓ₂ h2
          dsimp only [r] at hrp
          omega
        omega
    · -- Non-uniform branch: `∃ ℓ' ∈ L, ℓ'.card < k_max` forces `|P \ ℓ_max| = 1`.
      push Not at hunif
      obtain ⟨ℓ', hℓ'L, hne_k⟩ := hunif
      have hlt_k : ℓ'.card < k_max := lt_of_le_of_ne (hmax ℓ' hℓ'L) hne_k
      have hk3 : 3 ≤ k_max := by
        have := hL.two_le_card ℓ' hℓ'L
        omega
      have hcard_sdiff : (Finset.univ \ ℓ_max).card = 1 := by
        have hpos : 1 ≤ (Finset.univ \ ℓ_max).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          have := hL.card_lt_univ ℓ_max hℓ_maxL
          omega
        by_contra hne1
        obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ ℓ_max).card)
        have hp1_not : p₁ ∉ ℓ_max := (Finset.mem_sdiff.mp hp₁).right
        have hp2_not : p₂ ∉ ℓ_max := (Finset.mem_sdiff.mp hp₂).right
        have hr1 : r p₁ = k_max := (hconway_eq p₁ ℓ_max hℓ_maxL hp1_not).symm
        have hmem' (p : P) (hp : p ∉ ℓ_max) : p ∈ ℓ' := by
          by_contra hnot
          have := hconway_eq p ℓ' hℓ'L hnot
          have := hconway_eq p ℓ_max hℓ_maxL hp
          omega
        have hp1_in' : p₁ ∈ ℓ' := hmem' p₁ hp1_not
        have hp2_in' : p₂ ∈ ℓ' := hmem' p₂ hp2_not
        have hinter_ne : (ℓ_max ∩ ℓ').Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.inter_comm] at hemp
          have hlt := line_card_lt_pointDeg_of_disjoint hL hℓ'L hℓ_maxL hp1_in' hemp
          dsimp only [r, k_max] at hr1 ⊢
          omega
        obtain ⟨q₀, hq₀⟩ := hinter_ne
        have hle1 : (ℓ_max ∩ ℓ').card ≤ 1 :=
          card_inter_le_one_of_linearSpace hL hℓ_maxL hℓ'L (fun h => hp1_not (h ▸ hp1_in'))
        have hq_not' (q : P) (hq : q ∈ ℓ_max.erase q₀) : q ∉ ℓ' := fun h => by
          have h2 := Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨hq₀, Finset.singleton_subset_iff.mpr
              (Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hq, h⟩)⟩)
          rw [Finset.card_pair (Finset.ne_of_mem_erase hq).symm] at h2
          omega
        have hrest_ge2 : 1 < (ℓ_max.erase q₀).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hq₀).left]
          omega
        obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp hrest_ge2
        have hq1_max : q₁ ∈ ℓ_max := Finset.mem_of_mem_erase hq₁
        obtain ⟨ℓ₁, ⟨hℓ₁L, hp2_1, hq1_1⟩, _⟩ :=
          hL.existsUnique_line p₂ q₁ (fun h => hp2_not (h ▸ hq1_max))
        have hp1_not1 : p₁ ∉ ℓ₁ := fun hp1_1 => by
          obtain ⟨_, _, huniq⟩ := hL.existsUnique_line p₁ p₂ hp12
          have heq1' := (huniq ℓ₁ ⟨hℓ₁L, hp1_1, hp2_1⟩).trans
            (huniq ℓ' ⟨hℓ'L, hp1_in', hp2_in'⟩).symm
          exact hq_not' q₁ hq₁ (heq1' ▸ hq1_1)
        have hq2_not1 : q₂ ∉ ℓ₁ := fun hq2_1 => by
          obtain ⟨_, _, huniq⟩ := hL.existsUnique_line q₁ q₂ hq12
          have heq1m := (huniq ℓ₁ ⟨hℓ₁L, hq1_1, hq2_1⟩).trans
            (huniq ℓ_max ⟨hℓ_maxL, hq1_max, Finset.mem_of_mem_erase hq₂⟩).symm
          exact hp2_not (heq1m ▸ hp2_1)
        have := hconway_eq p₁ ℓ₁ hℓ₁L hp1_not1
        have := hconway_eq q₂ ℓ₁ hℓ₁L hq2_not1
        have := hconway_eq q₂ ℓ' hℓ'L (hq_not' q₂ hq₂)
        omega
      exact Or.inl (isNearPencil_of_card_sdiff_eq_one hL hEq hℓ_maxL hcard_sdiff)
  · rintro (hNP | ⟨_, _, hcardP, hcardL, _, _⟩)
    · exact hNP.card
    · rw [hcardL, hcardP]

end Cslib.Combinatorics.Design
