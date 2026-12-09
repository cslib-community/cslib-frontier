/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Smith Normal Form, Frobenius Rational Canonical Form, Gerstenhaber, and Schur–Jacobson

Purely algebraic foundational mathematical infrastructure (without `Real`, `Complex`,
algebraic geometry, or a `CslibFrontierResults/` claim entry) covering three linked pillars of
canonical matrix theory:

1. **H. J. S. Smith's (1861) normal form** over every `EuclideanDomain`, determinantal-divisor
   ideal identity and associate uniqueness, linear Diophantine solvability (`iff`), primitive
   column extension to `GL_n(R)` and `SL_n(R)`, and exact `ℤ`-lattice cokernel cardinality.
2. **G. Frobenius's (1878/1879) rational canonical form** over every field `F`, similarity `iff`,
   Noether–Deuring field-extension similarity descent (`iff`), exact centralizer dimension formula,
   and nonderogatory characterization (`iff`).
3. **M. Gerstenhaber's (1961) two-commuting-matrices theorem** (`dim F[A, B] ≤ n`, via A. R.
   Wadsworth's 1990 Frobenius–Cayley–Hamilton spanning family) and **I. Schur (1905) / N.
   Jacobson's (1944) sharp commutative subalgebra theorem** (`dim 𝒜 ≤ ⌊n² / 4⌋ + 1`, via W. H.
   Gustafson's 1976 Nakayama injection) over every field `F` (including finite fields and
   characteristic `2`), together with exact attainment on `schurExtremalSubalgebra F n` and a
   `4`-matrix `4 × 4` witness of dimension `5 > 4`.

For comparison with related modules: `CslibFrontier/Foundations/LinearAlgebra/Matrix/CauchyBinet`
proves Cauchy–Binet via exterior powers, `.../IntegerSolution` treats integer linear systems,
`Mathlib.Algebra.Module.PID` develops module structure theory over PIDs, and
`Mathlib.LinearAlgebra.FreeModule.PID` gives abstract basis-level submodule Smith normal form
(`Submodule.smithNormalForm`), whereas this module gives explicit rectangular unimodular matrix
factorization `P * A * Q = smithDiagMat m n d`, determinantal-divisor ideals, Diophantine
solvability `iff`, and `GL_n`/`SL_n` column completion.

## Main definitions

* `smithDiagMat`: rectangular `m × n` diagonal matrix with entries `d : Fin (min m n) → R`.
* `subminorDet`, `detDivisorIdeal`: order-embedded `k × k` minor determinants and `k`-th
  determinantal-divisor ideal.
* `companionMat`, `companionBlockDiag`: Frobenius companion matrices and their block-diagonal
  direct sums.
* `IsMatrixSimilar`, `IsRCFList`, `invariantFactors`: matrix similarity, rational canonical form
  invariant-factor predicate, and canonical invariant-factor list.
* `matrixCentralizer`: centralizer `F`-subalgebra `{B | A * B = B * A}`.
* `schurExtremalSubalgebra` (with `@[simp]` carrier spec `mem_schurExtremalSubalgebra_iff`):
  explicit commutative `F`-subalgebra attaining `⌊n² / 4⌋ + 1`.

## Main results

* `exists_smithNormalForm`, `detDivisorIdeal_eq_span_prod`, `smithNormalForm_associated_unique`:
  existence over any `EuclideanDomain`, determinantal-divisor ideal identity, and uniqueness up to
  associates.
* `exists_mulVec_eq_iff_dvd`, `span_range_eq_top_iff_exists_gl_col`,
  `span_range_eq_top_iff_exists_sl_col`, `natCard_int_quotient_colSpan`: Diophantine solvability,
  unimodular column completion in `GL_n` and `SL_n`, and `ℤ`-lattice cokernel order.
* `charpoly_and_minpoly_companionMat`, `existsUnique_rcfList`, `invariantFactors_spec`,
  `isMatrixSimilar_iff_invariantFactors_eq`, `isMatrixSimilar_map_iff`: Frobenius RCF existence and
  uniqueness, similarity classification, and field-extension similarity descent.
* `finrank_matrixCentralizer`, `minpoly_eq_charpoly_iff`: exact centralizer dimension formula and
  three-way nonderogatory characterization.
* `gerstenhaber_commuting_finrank_le`: Gerstenhaber's bound `finrank F F[A, B] ≤ n` over arbitrary
  fields.
* `schur_jacobson_commutative_finrank_le`, `schurExtremalSubalgebra_comm_and_finrank`,
  `exists_four_commuting_matrices_finrank_five`: Schur–Jacobson's sharp `⌊n² / 4⌋ + 1` bound across
  all characteristics, exact attainment, and a four-generator `4 × 4` counterexample to the
  `n`-bound.

## References

* H. J. S. Smith, *On systems of linear indeterminate equations and congruences*, Philos. Trans.
  Roy. Soc. London 151 (1861), 293–326.
* G. Frobenius, *Ueber lineare Substitutionen und bilineare Formen*, J. Reine Angew. Math. 84
  (1878), 1–63; *Theorie der linearen Formen mit ganzen Coefficienten*, J. Reine Angew. Math. 86
  (1879), 146–208.
* I. Schur, *Zur Theorie der vertauschbaren Matrizen*, J. Reine Angew. Math. 130 (1905), 66–76.
* N. Jacobson, *Schur's theorems on commutative matrices*, Bull. Amer. Math. Soc. 50 (1944),
  431–436.
* M. Gerstenhaber, *On dominance and varieties of commuting matrices*, Ann. of Math. (2) 73 (1961),
  324–348.
* W. H. Gustafson, *On maximal commutative algebras of linear transformations*, J. Algebra 42
  (1976), 557–563.
* A. R. Wadsworth, *The algebra generated by two commuting matrices*, Linear and Multilinear
  Algebra 27 (1990), 159–162.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Matrix.SmithFrobeniusGerstenhaber

open scoped BigOperators

universe u v

/-! ### 1. H. J. S. Smith's (1861) normal form, Cauchy–Binet uniqueness, & lattice consequences -/

/-- Rectangular `m × n` diagonal matrix with main-diagonal entries `d : Fin (min m n) → R`. -/
@[expose] def smithDiagMat {R : Type u} [Zero R] (m n : ℕ) (d : Fin (min m n) → R) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j =>
    if h : i.val = j.val then d ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, h ▸ j.isLt⟩⟩ else 0

private lemma isUnit_det_mul {R : Type u} [CommRing R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    IsUnit (A * B).det := by
  rw [Matrix.det_mul]
  exact hA.mul hB

private lemma exists_inv_of_isUnit_det {R : Type u} [CommRing R] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) R} (hP : IsUnit P.det) :
    ∃ P' : Matrix (Fin n) (Fin n) R, IsUnit P'.det ∧ P' * P = 1 ∧ P * P' = 1 := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr hP
  refine ⟨(u⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ),
    (Matrix.isUnit_iff_isUnit_det _).mp u⁻¹.isUnit, ?_, ?_⟩
  · rw [← hu]; exact u.inv_mul
  · rw [← hu]; exact u.mul_inv

private lemma det_permMatrix_isUnit {R : Type u} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    IsUnit ((1 : Matrix (Fin n) (Fin n) R).submatrix σ id).det := by
  rw [Matrix.det_permute, Matrix.det_one, mul_one]
  exact ((Equiv.Perm.sign σ).map (Int.castRingHom R).toMonoidHom).isUnit

private lemma permMatrix_mul_apply {R : Type u} [CommRing R] {m n : ℕ}
    (σ : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    ((1 : Matrix (Fin m) (Fin m) R).submatrix σ id * A) i j = A (σ i) j := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp only [↓reduceIte, one_mul]
  · intro b _ hb
    simp only [Ne.symm hb, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mul_permMatrix_apply {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (τ : Equiv.Perm (Fin n)) (i : Fin m) (j : Fin n) :
    (A * (1 : Matrix (Fin n) (Fin n) R).submatrix id τ) i j = A i (τ j) := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (τ j)]
  · simp only [↓reduceIte, mul_one]
  · intro b _ hb
    simp only [hb, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma det_permMatrix'_isUnit {R : Type u} [CommRing R] {n : ℕ}
    (τ : Equiv.Perm (Fin n)) :
    IsUnit ((1 : Matrix (Fin n) (Fin n) R).submatrix id τ).det := by
  rw [Matrix.det_permute', Matrix.det_one, mul_one]
  exact ((Equiv.Perm.sign τ).map (Int.castRingHom R).toMonoidHom).isUnit

private def liftBlock1 {R : Type u} [CommRing R] {k : ℕ} (M : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  let e : Fin (k + 1) ≃ Fin 1 ⊕ Fin k :=
    (finCongr (Nat.add_comm k 1)).trans (finSumFinEquiv (m := 1) (n := k)).symm
  (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 M).submatrix e e

private lemma liftBlock1_equiv_zero {k : ℕ} :
    ((finCongr (Nat.add_comm k 1)).trans (finSumFinEquiv (m := 1) (n := k)).symm) 0 =
      Sum.inl 0 := by
  apply (finSumFinEquiv (m := 1) (n := k)).injective
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  ext
  simp only [finSumFinEquiv_apply_left, finCongr_apply, Fin.val_castAdd, Fin.val_cast,
    Fin.val_zero]

private lemma liftBlock1_equiv_succ {k : ℕ} (i : Fin k) :
    ((finCongr (Nat.add_comm k 1)).trans (finSumFinEquiv (m := 1) (n := k)).symm) i.succ =
      Sum.inr i := by
  apply (finSumFinEquiv (m := 1) (n := k)).injective
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  ext
  simp only [finSumFinEquiv_apply_right, finCongr_apply, Fin.val_natAdd, Fin.val_cast,
    Fin.val_succ, Nat.add_comm]

private lemma det_liftBlock1 {R : Type u} [CommRing R] {k : ℕ} (M : Matrix (Fin k) (Fin k) R) :
    (liftBlock1 M).det = M.det := by
  unfold liftBlock1
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private lemma liftBlock1_apply_zero_zero {R : Type u} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) :
    liftBlock1 M 0 0 = 1 := by
  simp only [liftBlock1, Matrix.submatrix_apply, liftBlock1_equiv_zero, Matrix.fromBlocks_apply₁₁,
    Matrix.one_apply_eq]

private lemma liftBlock1_apply_zero_succ {R : Type u} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (j : Fin k) :
    liftBlock1 M 0 j.succ = 0 := by
  simp only [liftBlock1, Matrix.submatrix_apply, liftBlock1_equiv_zero, liftBlock1_equiv_succ,
    Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

private lemma liftBlock1_apply_succ_zero {R : Type u} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (i : Fin k) :
    liftBlock1 M i.succ 0 = 0 := by
  simp only [liftBlock1, Matrix.submatrix_apply, liftBlock1_equiv_succ, liftBlock1_equiv_zero,
    Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

private lemma liftBlock1_apply_succ_succ {R : Type u} [CommRing R] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (i j : Fin k) :
    liftBlock1 M i.succ j.succ = M i j := by
  simp only [liftBlock1, Matrix.submatrix_apply, liftBlock1_equiv_succ, Matrix.fromBlocks_apply₂₂]

private lemma smithNormalForm_step {R : Type u} [EuclideanDomain R]
    {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin (n + 1)) R) (hA : ∃ i j, A i j ≠ 0) :
    ∃ (U : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (V : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
      (p : R) (C : Matrix (Fin m) (Fin n) R),
      IsUnit U.det ∧ IsUnit V.det ∧
      (U * A * V) 0 0 = p ∧
      (∀ i : Fin m, (U * A * V) i.succ 0 = 0) ∧
      (∀ j : Fin n, (U * A * V) 0 j.succ = 0) ∧
      (∀ (i : Fin m) (j : Fin n), (U * A * V) i.succ j.succ = C i j ∧ p ∣ C i j) := by
  classical
  let S : Set R :=
    {x | x ≠ 0 ∧ ∃ (U : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
      (V : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (m + 1)) (j : Fin (n + 1)),
      IsUnit U.det ∧ IsUnit V.det ∧ (U * A * V) i j = x}
  have hS : S.Nonempty := by
    rcases hA with ⟨i, j, hij⟩
    exact ⟨A i j, hij, 1, 1, i, j, by simp only [Matrix.det_one, isUnit_one],
      by simp only [Matrix.det_one, isUnit_one], by simp only [Matrix.one_mul, Matrix.mul_one]⟩
  obtain ⟨p, hpS, hpmin⟩ := EuclideanDomain.r_wellFounded.has_min S hS
  rcases hpS with ⟨hp_ne, U₀, V₀, i₀, j₀, hU₀, hV₀, hB₀⟩
  let E_r : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R).submatrix (Equiv.swap 0 i₀) id
  let E_c : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R).submatrix id (Equiv.swap 0 j₀)
  let U₁ := E_r * U₀
  let V₁ := V₀ * E_c
  have hU₁ : IsUnit U₁.det := isUnit_det_mul (det_permMatrix_isUnit _) hU₀
  have hV₁ : IsUnit V₁.det := isUnit_det_mul hV₀ (det_permMatrix'_isUnit _)
  let B := U₁ * A * V₁
  have hB_eq : B = E_r * (U₀ * A * V₀) * E_c := by
    simp only [B, U₁, V₁, Matrix.mul_assoc]
  have hB00 : B 0 0 = p := by
    rw [hB_eq, mul_permMatrix_apply, permMatrix_mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_left, hB₀]
  have hmin : ∀ (U' : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
      (V' : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (m + 1)) (j : Fin (n + 1)),
      IsUnit U'.det → IsUnit V'.det → (U' * B * V') i j ≠ 0 →
      ¬ EuclideanDomain.r ((U' * B * V') i j) p := by
    intro U' V' i j hU' hV' hne
    apply hpmin ((U' * B * V') i j)
    refine ⟨hne, U' * U₁, V₁ * V', i, j, isUnit_det_mul hU' hU₁, isUnit_det_mul hV₁ hV', ?_⟩
    simp only [B, Matrix.mul_assoc]
  have hdvd_col : ∀ i : Fin (m + 1), p ∣ B i 0 := by
    intro i
    by_cases hi : i = 0
    · rw [hi, hB00]
    · set q := B i 0 / p
      set rem := B i 0 % p
      have hdiv : B i 0 + -q * p = rem := by
        have h : p * q + rem = B i 0 := EuclideanDomain.div_add_mod (B i 0) p
        calc B i 0 + -q * p = (p * q + rem) + -q * p := by rw [h]
          _ = rem := by ring
      by_cases hrem : rem = 0
      · exact ⟨q, by
          have h : p * q + rem = B i 0 := EuclideanDomain.div_add_mod (B i 0) p
          rw [hrem, add_zero] at h
          exact h.symm⟩
      · exfalso
        have htr : IsUnit (Matrix.transvection i 0 (-q)).det := by
          rw [Matrix.det_transvection_of_ne i 0 hi (-q)]
          exact isUnit_one
        have hent :
            (Matrix.transvection i 0 (-q) * B * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) i 0 =
              rem := by
          rw [Matrix.mul_one, Matrix.transvection_mul_apply_same, hB00, hdiv]
        have hne :
            (Matrix.transvection i 0 (-q) * B * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) i 0 ≠
              0 := by
          rw [hent]; exact hrem
        have hnot := hmin (Matrix.transvection i 0 (-q)) 1 i 0 htr
          (by simp only [Matrix.det_one, isUnit_one]) hne
        rw [hent] at hnot
        exact hnot (EuclideanDomain.mod_lt (B i 0) hp_ne)
  have hdvd_row : ∀ j : Fin (n + 1), p ∣ B 0 j := by
    intro j
    by_cases hj : j = 0
    · rw [hj, hB00]
    · set q := B 0 j / p
      set rem := B 0 j % p
      have hdiv : B 0 j + -q * p = rem := by
        have h : p * q + rem = B 0 j := EuclideanDomain.div_add_mod (B 0 j) p
        calc B 0 j + -q * p = (p * q + rem) + -q * p := by rw [h]
          _ = rem := by ring
      by_cases hrem : rem = 0
      · exact ⟨q, by
          have h : p * q + rem = B 0 j := EuclideanDomain.div_add_mod (B 0 j) p
          rw [hrem, add_zero] at h
          exact h.symm⟩
      · exfalso
        have htr : IsUnit (Matrix.transvection (0 : Fin (n + 1)) j (-q)).det := by
          rw [Matrix.det_transvection_of_ne 0 j (Ne.symm hj) (-q)]
          exact isUnit_one
        have hent :
            ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * B *
              Matrix.transvection (0 : Fin (n + 1)) j (-q)) 0 j = rem := by
          rw [Matrix.one_mul, Matrix.mul_transvection_apply_same, hB00, hdiv]
        have hne :
            ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) * B *
              Matrix.transvection (0 : Fin (n + 1)) j (-q)) 0 j ≠ 0 := by
          rw [hent]; exact hrem
        have hnot := hmin 1 (Matrix.transvection (0 : Fin (n + 1)) j (-q)) 0 j
          (by simp only [Matrix.det_one, isUnit_one]) htr hne
        rw [hent] at hnot
        exact hnot (EuclideanDomain.mod_lt (B 0 j) hp_ne)
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun i k => if i = k then 1 else if k = 0 then -(B i 0 / p) else 0
  let Rmat : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun k j => if k = j then 1 else if k = 0 then -(B 0 j / p) else 0
  have hL_tri : L.IsLowerTriangular := by
    intro i k hik
    have hne : i ≠ k := ne_of_lt hik
    have hk0 : k ≠ 0 := by intro hk; subst hk; exact not_lt_of_ge (Fin.zero_le i) hik
    simp only [L, Matrix.of_apply, hne, hk0, ↓reduceIte]
  have hL_det : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    have hdiag : ∀ i : Fin (m + 1), L i i = 1 := fun i => by
      simp only [L, Matrix.of_apply, ↓reduceIte]
    simp only [hdiag, Finset.prod_const_one, isUnit_one]
  have hR_tri : Rmat.IsUpperTriangular := by
    intro k j hjk
    have hne : k ≠ j := ne_of_gt hjk
    have hk0 : k ≠ 0 := by intro hk; subst hk; exact not_lt_of_ge (Fin.zero_le j) hjk
    simp only [Rmat, Matrix.of_apply, hne, hk0, ↓reduceIte]
  have hR_det : IsUnit Rmat.det := by
    rw [Matrix.det_of_isUpperTriangular hR_tri]
    have hdiag : ∀ j : Fin (n + 1), Rmat j j = 1 := fun j => by
      simp only [Rmat, Matrix.of_apply, ↓reduceIte]
    simp only [hdiag, Finset.prod_const_one, isUnit_one]
  let B' := L * B * Rmat
  have hLB_0 : ∀ j : Fin (n + 1), (L * B) 0 j = B 0 j := by
    intro j
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [L, Matrix.of_apply, ↓reduceIte, one_mul]
    · intro k _ hk
      simp only [L, Matrix.of_apply, Ne.symm hk, hk, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hLB_succ : ∀ (i : Fin m) (j : Fin (n + 1)),
      (L * B) i.succ j = B i.succ j - (B i.succ 0 / p) * B 0 j := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have h0 : L i.succ 0 = -(B i.succ 0 / p) := by
      simp only [L, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]
    rw [h0, Finset.sum_eq_single i]
    · simp only [L, Matrix.of_apply, ↓reduceIte, one_mul]
      ring
    · intro k _ hki
      have hne : i.succ ≠ k.succ := fun h => hki (Fin.succ_inj.mp h).symm
      simp only [L, Matrix.of_apply, hne, Fin.succ_ne_zero, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hLB_col0 : ∀ i : Fin m, (L * B) i.succ 0 = 0 := by
    intro i
    rw [hLB_succ, hB00]
    have hd := hdvd_col i.succ
    have hmod : B i.succ 0 % p = 0 := EuclideanDomain.mod_eq_zero.mpr hd
    have hdiv := EuclideanDomain.div_add_mod (B i.succ 0) p
    rw [hmod, add_zero] at hdiv
    calc B i.succ 0 - B i.succ 0 / p * p = p * (B i.succ 0 / p) - B i.succ 0 / p * p := by
          rw [hdiv]
      _ = 0 := by ring
  have hB'_col0 : ∀ i : Fin (m + 1), B' i 0 = (L * B) i 0 := by
    intro i
    simp only [B', Matrix.mul_apply]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp only [Rmat, Matrix.of_apply, ↓reduceIte, mul_one]
    · intro k _ hk
      simp only [Rmat, Matrix.of_apply, hk, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB'00 : B' 0 0 = p := by
    rw [hB'_col0, hLB_0, hB00]
  have hB'_succ0 : ∀ i : Fin m, B' i.succ 0 = 0 := by
    intro i
    rw [hB'_col0, hLB_col0]
  have hB'_0succ : ∀ j : Fin n, B' 0 j.succ = 0 := by
    intro j
    simp only [B', Matrix.mul_apply, Fin.sum_univ_succ, hLB_0]
    have hR0 : Rmat 0 j.succ = -(B 0 j.succ / p) := by
      simp only [Rmat, Matrix.of_apply, (Fin.succ_ne_zero j).symm, ↓reduceIte]
    rw [hR0, hB00, Finset.sum_eq_single j]
    · simp only [Rmat, Matrix.of_apply, ↓reduceIte, mul_one]
      have hd := hdvd_row j.succ
      have hmod : B 0 j.succ % p = 0 := EuclideanDomain.mod_eq_zero.mpr hd
      have hdiv := EuclideanDomain.div_add_mod (B 0 j.succ) p
      rw [hmod, add_zero] at hdiv
      calc p * -(B 0 j.succ / p) + B 0 j.succ =
          p * -(B 0 j.succ / p) + p * (B 0 j.succ / p) := by rw [hdiv]
        _ = 0 := by ring
    · intro k _ hkj
      have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_inj.mp h)
      simp only [Rmat, Matrix.of_apply, hne, Fin.succ_ne_zero, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdvd_C : ∀ (i : Fin m) (j : Fin n), p ∣ B' i.succ j.succ := by
    intro i j
    set c := B' i.succ j.succ
    set q := c / p
    set rem := c % p
    by_cases hrem : rem = 0
    · exact ⟨q, by
        have h : p * q + rem = c := EuclideanDomain.div_add_mod c p
        rw [hrem, add_zero] at h
        exact h.symm⟩
    · exfalso
      let T_r : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.transvection 0 i.succ 1
      let T_c : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.transvection 0 j.succ (-q)
      have hTr : IsUnit T_r.det := by
        rw [Matrix.det_transvection_of_ne 0 i.succ (Fin.succ_ne_zero i).symm 1]
        exact isUnit_one
      have hTc : IsUnit T_c.det := by
        rw [Matrix.det_transvection_of_ne 0 j.succ (Fin.succ_ne_zero j).symm (-q)]
        exact isUnit_one
      have hent : ((T_r * L) * B * (Rmat * T_c)) 0 j.succ = rem := by
        have hassoc : (T_r * L) * B * (Rmat * T_c) = (T_r * B') * T_c := by
          simp only [B', Matrix.mul_assoc]
        rw [hassoc, Matrix.mul_transvection_apply_same, Matrix.transvection_mul_apply_same,
          Matrix.transvection_mul_apply_same, hB'_0succ, hB'00, hB'_succ0, zero_add, one_mul,
          mul_zero, add_zero]
        have h := EuclideanDomain.div_add_mod c p
        calc c + -q * p = (p * q + rem) + -q * p := by rw [h]
          _ = rem := by ring
      have hne : ((T_r * L) * B * (Rmat * T_c)) 0 j.succ ≠ 0 := by rw [hent]; exact hrem
      have hnot := hmin (T_r * L) (Rmat * T_c) 0 j.succ (isUnit_det_mul hTr hL_det)
        (isUnit_det_mul hR_det hTc) hne
      rw [hent] at hnot
      exact hnot (EuclideanDomain.mod_lt c hp_ne)
  refine ⟨L * U₁, V₁ * Rmat, p, Matrix.of fun i j => B' i.succ j.succ,
    isUnit_det_mul hL_det hU₁, isUnit_det_mul hV₁ hR_det, ?_, ?_, ?_, ?_⟩
  · have : (L * U₁) * A * (V₁ * Rmat) = B' := by simp only [B', B, Matrix.mul_assoc]
    rw [this, hB'00]
  · intro i
    have : (L * U₁) * A * (V₁ * Rmat) = B' := by simp only [B', B, Matrix.mul_assoc]
    rw [this, hB'_succ0]
  · intro j
    have : (L * U₁) * A * (V₁ * Rmat) = B' := by simp only [B', B, Matrix.mul_assoc]
    rw [this, hB'_0succ]
  · intro i j
    have : (L * U₁) * A * (V₁ * Rmat) = B' := by simp only [B', B, Matrix.mul_assoc]
    rw [this]
    exact ⟨rfl, hdvd_C i j⟩

/-- H. J. S. Smith's (1861) normal form existence over every Euclidean domain `R` (valid for all
`m, n : ℕ`, including `m = 0`, `n = 0`, rectangular, and rank-deficient matrices). -/
theorem exists_smithNormalForm {R : Type u} [EuclideanDomain R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    ∃ (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin n) (Fin n) R) (d : Fin (min m n) → R),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * A * Q = smithDiagMat m n d ∧
      ∀ i j : Fin (min m n), i ≤ j → d i ∣ d j := by
  induction m generalizing n with
  | zero =>
    refine ⟨1, 1, finZeroElim, by simp only [Matrix.det_one, isUnit_one],
      by simp only [Matrix.det_one, isUnit_one], ?_, fun i => Fin.elim0 i⟩
    ext i j
    exact Fin.elim0 i
  | succ m ih =>
    cases n with
    | zero =>
      refine ⟨1, 1, finZeroElim, by simp only [Matrix.det_one, isUnit_one],
        by simp only [Matrix.det_one, isUnit_one], ?_, fun i => Fin.elim0 i⟩
      ext i j
      exact Fin.elim0 j
    | succ n =>
      by_cases hA : ∃ i j, A i j ≠ 0
      · obtain ⟨U, V, p, C, hU, hV, h00, hcol, hrow, hC⟩ := smithNormalForm_step A hA
        obtain ⟨P', Q', d', hP', hQ', hCeq, hdvd'⟩ := ih C
        let P := liftBlock1 P' * U
        let Q := V * liftBlock1 Q'
        let d : Fin (min (m + 1) (n + 1)) → R := fun k =>
          if hk : k.val = 0 then p
          else d' ⟨k.val - 1, by
            have := k.isLt
            omega⟩
        have hPAQ : P * A * Q = smithDiagMat (m + 1) (n + 1) d := by
          set W := U * A * V
          have hassoc : P * A * Q = liftBlock1 P' * W * liftBlock1 Q' := by
            simp only [P, Q, W, Matrix.mul_assoc]
          rw [hassoc]
          ext i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [Matrix.mul_apply, Fin.sum_univ_succ, liftBlock1_apply_zero_zero,
              liftBlock1_apply_zero_succ, liftBlock1_apply_succ_zero, one_mul, zero_mul,
              Finset.sum_const_zero, add_zero, mul_one, mul_zero, h00]
            simp only [smithDiagMat, Matrix.of_apply, ↓reduceDIte, d, Fin.val_zero]
          · simp only [Matrix.mul_apply, Fin.sum_univ_succ, liftBlock1_apply_zero_zero,
              liftBlock1_apply_zero_succ, liftBlock1_apply_succ_succ, one_mul, zero_mul,
              Finset.sum_const_zero, add_zero, mul_zero, hrow]
            simp only [smithDiagMat, Matrix.of_apply, Fin.val_zero, Fin.val_succ,
              Nat.zero_ne_add_one, ↓reduceDIte]
          · simp only [Matrix.mul_apply, Fin.sum_univ_succ, liftBlock1_apply_zero_zero,
              liftBlock1_apply_succ_zero, liftBlock1_apply_succ_succ, zero_mul,
              Finset.sum_const_zero, add_zero, mul_zero, mul_one, hcol]
            simp only [smithDiagMat, Matrix.of_apply, Fin.val_zero, Fin.val_succ,
              Nat.add_one_ne_zero, ↓reduceDIte]
          · have hmul : (liftBlock1 P' * W * liftBlock1 Q') i'.succ j'.succ =
                (P' * C * Q') i' j' := by
              simp only [Matrix.mul_apply, Fin.sum_univ_succ, liftBlock1_apply_succ_zero,
                liftBlock1_apply_succ_succ, liftBlock1_apply_zero_succ, zero_mul, zero_add,
                mul_zero]
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [(hC l k).left]
            rw [hmul, hCeq]
            simp only [smithDiagMat, Matrix.of_apply, Fin.val_succ, Nat.add_right_cancel_iff]
            split_ifs with hij
            · simp only [d, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
            · rfl
        have hdvd_p : ∀ k : Fin (min m n), p ∣ d' k := by
          intro k
          have hk1 : k.val < m := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left m n)
          have hk2 : k.val < n := Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right m n)
          have hent : (P' * C * Q') ⟨k.val, hk1⟩ ⟨k.val, hk2⟩ = d' k := by
            rw [hCeq]
            simp only [smithDiagMat, Matrix.of_apply, ↓reduceDIte, Fin.eta]
          rw [← hent]
          simp only [Matrix.mul_apply]
          refine Finset.dvd_sum fun s _ => dvd_mul_of_dvd_left ?_ _
          refine Finset.dvd_sum fun r _ => dvd_mul_of_dvd_right (hC r s).right _
        refine ⟨P, Q, d, ?_, ?_, hPAQ, ?_⟩
        · exact isUnit_det_mul (by rw [det_liftBlock1]; exact hP') hU
        · exact isUnit_det_mul hV (by rw [det_liftBlock1]; exact hQ')
        · intro i j hij
          by_cases hi : i.val = 0
          · by_cases hj : j.val = 0
            · simp only [d, hi, hj, ↓reduceDIte, dvd_refl]
            · simp only [d, hi, hj, ↓reduceDIte]
              exact hdvd_p _
          · have hj : j.val ≠ 0 := by omega
            simp only [d, hi, hj, ↓reduceDIte]
            apply hdvd'
            change i.val - 1 ≤ j.val - 1
            omega
      · push Not at hA
        refine ⟨1, 1, fun _ => 0, by simp only [Matrix.det_one, isUnit_one],
          by simp only [Matrix.det_one, isUnit_one], ?_, fun _ _ _ => dvd_refl 0⟩
        ext i j
        simp only [Matrix.one_mul, Matrix.mul_one, hA i j, smithDiagMat, Matrix.of_apply,
          dite_eq_ite, ite_self]

/-- Order-embedded `k × k` minor determinant of an `m × n` matrix. -/
@[expose] def subminorDet {R : Type u} [CommRing R] {m n k : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (f : Fin k ↪o Fin m) (g : Fin k ↪o Fin n) : R :=
  (Matrix.of fun r c : Fin k => A (f r) (g c)).det

/-- `k`-th determinantal-divisor ideal generated by all `k × k` minors of `A`. -/
@[expose] noncomputable def detDivisorIdeal {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (k : ℕ) : Ideal R :=
  Ideal.span {x : R | ∃ (f : Fin k ↪o Fin m) (g : Fin k ↪o Fin n), x = subminorDet A f g}

private lemma detDivisorIdeal_transpose {R : Type u} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (k : ℕ) :
    detDivisorIdeal A.transpose k = detDivisorIdeal A k := by
  unfold detDivisorIdeal
  congr 1
  ext x
  constructor <;> rintro ⟨f, g, rfl⟩
  · refine ⟨g, f, ?_⟩
    unfold subminorDet
    rw [← Matrix.det_transpose]
    rfl
  · refine ⟨g, f, ?_⟩
    unfold subminorDet
    rw [← Matrix.det_transpose]
    rfl

private lemma detDivisorIdeal_mul_le_left {R : Type u} [CommRing R] {m p n : ℕ}
    (X : Matrix (Fin m) (Fin p) R) (Y : Matrix (Fin p) (Fin n) R) (k : ℕ) :
    detDivisorIdeal (X * Y) k ≤ detDivisorIdeal X k := by
  unfold detDivisorIdeal
  rw [Ideal.span_le]
  rintro _ ⟨f, g, rfl⟩
  have hexp : subminorDet (X * Y) f g =
      ∑ h : Fin k → Fin p,
        (∏ c : Fin k, Y (h c) (g c)) * (Matrix.of fun r c : Fin k => X (f r) (h c)).det := by
    simp only [subminorDet, Matrix.det_apply, Matrix.of_apply, Matrix.mul_apply]
    have hinner : ∀ σ : Equiv.Perm (Fin k),
        ∏ c : Fin k, ∑ t : Fin p, X (f (σ c)) t * Y t (g c) =
          ∑ h : Fin k → Fin p, (∏ c : Fin k, Y (h c) (g c)) * ∏ c : Fin k, X (f (σ c)) (h c) := by
      intro σ
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c _ => mul_comm _ _
    simp_rw [hinner, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    ring
  rw [SetLike.mem_coe, hexp]
  refine Ideal.sum_mem _ fun h _ => Ideal.mul_mem_left _ _ ?_
  by_cases hh : Function.Injective h
  · let S : Finset (Fin p) := Finset.univ.image h
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective Finset.univ hh, Finset.card_fin]
    let e : Fin k ↪o Fin p := S.orderEmbOfFin hScard
    let hbij : Fin k ≃ S := Equiv.ofBijective
      (fun c => ⟨h c, Finset.mem_image_of_mem h (Finset.mem_univ c)⟩)
      ⟨fun c₁ c₂ heq => hh (congrArg Subtype.val heq), by
        rintro ⟨y, hy⟩
        rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
        exact ⟨c, rfl⟩⟩
    let τ : Equiv.Perm (Fin k) := hbij.trans (S.orderIsoOfFin hScard).toEquiv.symm
    have hcomp : ∀ c : Fin k, h c = e (τ c) := by
      intro c
      have h1 : (S.orderIsoOfFin hScard (τ c) : Fin p) = h c := by
        change ((S.orderIsoOfFin hScard).toEquiv
          ((S.orderIsoOfFin hScard).toEquiv.symm (hbij c))).val = h c
        rw [Equiv.apply_symm_apply]
        rfl
      rw [← h1, Finset.coe_orderIsoOfFin_apply]
    have hmat : (Matrix.of fun r c : Fin k => X (f r) (h c)) =
        (Matrix.of fun r c : Fin k => X (f r) (e c)).submatrix id τ := by
      ext r c
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, hcomp]
    rw [hmat, Matrix.det_permute']
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, e, rfl⟩)
  · rw [Function.Injective] at hh
    push Not at hh
    rcases hh with ⟨c₁, c₂, hceq, hcne⟩
    have hzero : (Matrix.of fun r c : Fin k => X (f r) (h c)).det = 0 :=
      Matrix.det_zero_of_column_eq hcne fun r => by simp only [Matrix.of_apply, hceq]
    rw [hzero]
    exact Ideal.zero_mem _

private lemma detDivisorIdeal_mul_le_right {R : Type u} [CommRing R] {m p n : ℕ}
    (X : Matrix (Fin m) (Fin p) R) (Y : Matrix (Fin p) (Fin n) R) (k : ℕ) :
    detDivisorIdeal (X * Y) k ≤ detDivisorIdeal Y k := by
  rw [← detDivisorIdeal_transpose (X * Y), Matrix.transpose_mul, ← detDivisorIdeal_transpose Y]
  exact detDivisorIdeal_mul_le_left Y.transpose X.transpose k

private lemma strictMono_fin_val_le {k m : ℕ} (f : Fin k ↪o Fin m) (r : Fin k) :
    r.val ≤ (f r).val := by
  rcases r with ⟨r, hr⟩
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have hlt : (f ⟨r, Nat.lt_of_succ_lt hr⟩).val < (f ⟨r + 1, hr⟩).val :=
      f.strictMono (show (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin k) < ⟨r + 1, hr⟩ from Nat.lt_succ_self r)
    have hle : r ≤ (f ⟨r, Nat.lt_of_succ_lt hr⟩).val := ih (Nat.lt_of_succ_lt hr)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hle hlt)

private lemma perm_eq_one_of_strictMono {k : ℕ} (σ : Equiv.Perm (Fin k))
    (hσ : StrictMono σ) : σ = 1 := by
  ext r
  have h1 : r.val ≤ (σ r).val := strictMono_fin_val_le (OrderEmbedding.ofStrictMono σ hσ) r
  have hσinv : StrictMono σ.symm := by
    intro a b hab
    by_contra hle
    have hge : σ.symm b ≤ σ.symm a := not_lt.mp hle
    have hba : b ≤ a := by
      have := hσ.monotone hge
      simpa only [Equiv.apply_symm_apply] using this
    exact not_lt_of_ge hba hab
  have h2 : (σ r).val ≤ r.val := by
    have hle := strictMono_fin_val_le (OrderEmbedding.ofStrictMono σ.symm hσinv) (σ r)
    have hval : ((OrderEmbedding.ofStrictMono σ.symm hσinv) (σ r)).val = r.val := by
      change (σ.symm (σ r)).val = r.val
      rw [Equiv.symm_apply_apply]
    omega
  exact le_antisymm h2 h1

/-- Cauchy–Binet determinantal-divisor ideal identity: for every `k ≤ min m n` (including `k = 0`,
where `Ideal.span {1} = ⊤`), `detDivisorIdeal A k` equals the principal ideal generated by
`d 0 * d 1 * ⋯ * d (k - 1)`. -/
theorem detDivisorIdeal_eq_span_prod {R : Type u} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {P : Matrix (Fin m) (Fin m) R}
    {Q : Matrix (Fin n) (Fin n) R} {d : Fin (min m n) → R}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (hPAQ : P * A * Q = smithDiagMat m n d)
    (hdvd : ∀ i j : Fin (min m n), i ≤ j → d i ∣ d j) {k : ℕ} (hk : k ≤ min m n) :
    detDivisorIdeal A k =
      Ideal.span ({∏ r : Fin k, d ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩} : Set R) := by
  obtain ⟨P', _, hP'P, _⟩ := exists_inv_of_isUnit_det hP
  obtain ⟨Q', _, _, hQQ'⟩ := exists_inv_of_isUnit_det hQ
  have hD_eq : detDivisorIdeal A k = detDivisorIdeal (smithDiagMat m n d) k := by
    apply le_antisymm
    · have hAeq : A = P' * smithDiagMat m n d * Q' := by
        rw [← hPAQ]
        calc A = (P' * P) * A * (Q * Q') := by
              rw [hP'P, hQQ', Matrix.one_mul, Matrix.mul_one]
          _ = P' * (P * A * Q) * Q' := by simp only [Matrix.mul_assoc]
      rw [hAeq]
      exact (detDivisorIdeal_mul_le_left _ _ k).trans (detDivisorIdeal_mul_le_right _ _ k)
    · rw [← hPAQ]
      exact (detDivisorIdeal_mul_le_left _ _ k).trans (detDivisorIdeal_mul_le_right _ _ k)
  rw [hD_eq]
  apply le_antisymm
  · unfold detDivisorIdeal
    rw [Ideal.span_le]
    rintro _ ⟨f, g, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    by_cases hfg : ∀ r : Fin k, (f r).val = (g r).val
    · have hsub : (Matrix.of fun r c : Fin k => smithDiagMat m n d (f r) (g c)) =
          Matrix.diagonal fun r : Fin k =>
            d ⟨(f r).val, Nat.lt_min.mpr ⟨(f r).isLt, (hfg r) ▸ (g r).isLt⟩⟩ := by
        ext r c
        by_cases hrc : r = c
        · subst hrc
          simp only [Matrix.of_apply, smithDiagMat, hfg r, ↓reduceDIte, Matrix.diagonal_apply_eq]
        · have hne : (f r).val ≠ (g c).val := by
            rw [← hfg c]
            exact fun h => hrc (f.injective (Fin.ext h))
          simp only [Matrix.of_apply, smithDiagMat, hne, ↓reduceDIte,
            Matrix.diagonal_apply_ne _ hrc]
      rw [subminorDet, hsub, Matrix.det_diagonal]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun r _ => hdvd _ _ ?_
      change r.val ≤ (f r).val
      exact strictMono_fin_val_le f r
    · have hzero : subminorDet (smithDiagMat m n d) f g = 0 := by
        rw [subminorDet, Matrix.det_apply]
        refine Finset.sum_eq_zero fun σ _ => ?_
        by_cases hmatch : ∀ r : Fin k, (f (σ r)).val = (g r).val
        · exfalso
          have hσmono : StrictMono σ := by
            intro a b hab
            have hlt : (f (σ a)).val < (f (σ b)).val := by
              rw [hmatch a, hmatch b]
              exact g.strictMono hab
            exact f.strictMono.lt_iff_lt.mp hlt
          have hσ1 : σ = 1 := perm_eq_one_of_strictMono σ hσmono
          subst hσ1
          exact hfg fun r => by simpa only [Equiv.Perm.coe_one, id_eq] using hmatch r
        · push Not at hmatch
          rcases hmatch with ⟨r, hr⟩
          have hprod : ∏ c : Fin k, smithDiagMat m n d (f (σ c)) (g c) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r) (by
              simp only [smithDiagMat, Matrix.of_apply, hr, ↓reduceDIte])
          simp only [Matrix.of_apply, hprod, smul_zero]
      rw [hzero]
      exact dvd_zero _
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    let f₀ : Fin k ↪o Fin m :=
      OrderEmbedding.ofStrictMono
        (fun r : Fin k => ⟨r.val, Nat.lt_of_lt_of_le r.isLt (hk.trans (Nat.min_le_left m n))⟩)
        (fun _ _ h => h)
    let g₀ : Fin k ↪o Fin n :=
      OrderEmbedding.ofStrictMono
        (fun c : Fin k => ⟨c.val, Nat.lt_of_lt_of_le c.isLt (hk.trans (Nat.min_le_right m n))⟩)
        (fun _ _ h => h)
    have hmin_eq : subminorDet (smithDiagMat m n d) f₀ g₀ =
        ∏ r : Fin k, d ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩ := by
      have hsub : (Matrix.of fun r c : Fin k => smithDiagMat m n d (f₀ r) (g₀ c)) =
          Matrix.diagonal fun r : Fin k => d ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩ := by
        ext r c
        have hf₀ : (f₀ r).val = r.val := rfl
        have hg₀ : (g₀ c).val = c.val := rfl
        by_cases hrc : r = c
        · subst hrc
          simp only [Matrix.of_apply, smithDiagMat, hf₀, hg₀, ↓reduceDIte, Matrix.diagonal_apply_eq]
        · have hne : r.val ≠ c.val := fun h => hrc (Fin.ext h)
          simp only [Matrix.of_apply, smithDiagMat, hf₀, hg₀, hne, ↓reduceDIte,
            Matrix.diagonal_apply_ne _ hrc]
      rw [subminorDet, hsub, Matrix.det_diagonal]
    rw [← hmin_eq]
    exact Ideal.subset_span ⟨f₀, g₀, rfl⟩

/-- Uniqueness of Smith invariant factors up to unit associates over every integral domain `R`
(handling both nonzero invariant factors and trailing zeros). -/
theorem smithNormalForm_associated_unique {R : Type u} [CommRing R] [IsDomain R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R}
    {P₁ P₂ : Matrix (Fin m) (Fin m) R} {Q₁ Q₂ : Matrix (Fin n) (Fin n) R}
    {d₁ d₂ : Fin (min m n) → R}
    (hP₁ : IsUnit P₁.det) (hQ₁ : IsUnit Q₁.det) (h₁ : P₁ * A * Q₁ = smithDiagMat m n d₁)
    (hdvd₁ : ∀ i j : Fin (min m n), i ≤ j → d₁ i ∣ d₁ j)
    (hP₂ : IsUnit P₂.det) (hQ₂ : IsUnit Q₂.det) (h₂ : P₂ * A * Q₂ = smithDiagMat m n d₂)
    (hdvd₂ : ∀ i j : Fin (min m n), i ≤ j → d₂ i ∣ d₂ j) :
    ∀ i : Fin (min m n), Associated (d₁ i) (d₂ i) := by
  intro i
  have hΔ : ∀ (k : ℕ) (hk : k ≤ min m n),
      Associated (∏ r : Fin k, d₁ ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩)
        (∏ r : Fin k, d₂ ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩) := by
    intro k hk
    rw [← Ideal.span_singleton_eq_span_singleton,
      ← detDivisorIdeal_eq_span_prod hP₁ hQ₁ h₁ hdvd₁ hk,
      ← detDivisorIdeal_eq_span_prod hP₂ hQ₂ h₂ hdvd₂ hk]
  have hprev := hΔ i.val (Nat.le_of_lt i.isLt)
  have hnext := hΔ (i.val + 1) i.isLt
  set Δ₁ := ∏ r : Fin i.val, d₁ ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩
  set Δ₂ := ∏ r : Fin i.val, d₂ ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩
  have hstep₁ : (∏ r : Fin (i.val + 1), d₁ ⟨r.val, Nat.lt_of_lt_of_le r.isLt i.isLt⟩) =
      Δ₁ * d₁ i := by
    rw [Fin.prod_univ_castSucc]
    rfl
  have hstep₂ : (∏ r : Fin (i.val + 1), d₂ ⟨r.val, Nat.lt_of_lt_of_le r.isLt i.isLt⟩) =
      Δ₂ * d₂ i := by
    rw [Fin.prod_univ_castSucc]
    rfl
  rw [hstep₁, hstep₂] at hnext
  by_cases hΔ1 : Δ₁ = 0
  · have hd1z : d₁ i = 0 := by
      rcases Finset.prod_eq_zero_iff.mp hΔ1 with ⟨r, _, hr⟩
      have h0 : (0 : R) ∣ d₁ i := hr ▸ hdvd₁ ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ i
        (Nat.le_of_lt r.isLt)
      exact zero_dvd_iff.mp h0
    have hΔ2 : Δ₂ = 0 := by
      rw [hΔ1] at hprev
      exact (associated_zero_iff_eq_zero Δ₂).mp hprev.symm
    have hd2z : d₂ i = 0 := by
      rcases Finset.prod_eq_zero_iff.mp hΔ2 with ⟨r, _, hr⟩
      have h0 : (0 : R) ∣ d₂ i := hr ▸ hdvd₂ ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ i
        (Nat.le_of_lt r.isLt)
      exact zero_dvd_iff.mp h0
    rw [hd1z, hd2z]
  · rcases hprev with ⟨u, hu⟩
    rcases hnext with ⟨v, hv⟩
    have heq : Δ₁ * (d₁ i * (v : R)) = Δ₁ * ((u : R) * d₂ i) := by
      calc Δ₁ * (d₁ i * (v : R)) = Δ₁ * d₁ i * (v : R) := by ring
        _ = Δ₂ * d₂ i := hv
        _ = (Δ₁ * (u : R)) * d₂ i := by rw [← hu]
        _ = Δ₁ * ((u : R) * d₂ i) := by ring
    have hcancel := mul_left_cancel₀ hΔ1 heq
    refine ⟨v * u⁻¹, ?_⟩
    calc d₁ i * ((v * u⁻¹ : Rˣ) : R) = (d₁ i * (v : R)) * (u⁻¹ : Rˣ) := by
          simp only [Units.val_mul]; ring
      _ = ((u : R) * d₂ i) * (u⁻¹ : Rˣ) := by rw [hcancel]
      _ = d₂ i * ((u : R) * (u⁻¹ : Rˣ)) := by ring
      _ = d₂ i := by simp only [Units.mul_inv, mul_one]

/-- Complete linear Diophantine solvability criterion (`iff`) via Smith normal form. -/
theorem exists_mulVec_eq_iff_dvd {R : Type u} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) R} {P : Matrix (Fin m) (Fin m) R}
    {Q : Matrix (Fin n) (Fin n) R} {d : Fin (min m n) → R}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (hPAQ : P * A * Q = smithDiagMat m n d)
    (b : Fin m → R) :
    (∃ x : Fin n → R, A.mulVec x = b) ↔
      (∀ i : Fin (min m n),
        d i ∣ (P.mulVec b) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left m n)⟩) ∧
      (∀ i : Fin m, min m n ≤ i.val → (P.mulVec b) i = 0) := by
  obtain ⟨P', _, hP'P, _⟩ := exists_inv_of_isUnit_det hP
  obtain ⟨Q', _, _, hQQ'⟩ := exists_inv_of_isUnit_det hQ
  have hdiag_mv : ∀ (y : Fin n → R) (i : Fin m),
      (smithDiagMat m n d).mulVec y i =
        if hi : i.val < min m n then
          d ⟨i.val, hi⟩ * y ⟨i.val, Nat.lt_of_lt_of_le hi (Nat.min_le_right m n)⟩
        else 0 := by
    intro y i
    simp only [Matrix.mulVec, dotProduct, smithDiagMat, Matrix.of_apply]
    split_ifs with hi
    · let j₀ : Fin n := ⟨i.val, Nat.lt_of_lt_of_le hi (Nat.min_le_right m n)⟩
      rw [Finset.sum_eq_single j₀]
      · simp only [j₀, ↓reduceDIte]
      · intro j _ hj
        have hne : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp only [hne, ↓reduceDIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hne : i.val ≠ j.val := by
        intro h
        exact hi (Nat.lt_min.mpr ⟨i.isLt, h ▸ j.isLt⟩)
      simp only [hne, ↓reduceDIte, zero_mul]
  constructor
  · rintro ⟨x, rfl⟩
    let y := Q'.mulVec x
    have hy : (smithDiagMat m n d).mulVec y = P.mulVec (A.mulVec x) := by
      calc (smithDiagMat m n d).mulVec y = (P * A * Q).mulVec (Q'.mulVec x) := by rw [← hPAQ]
        _ = ((P * A * Q) * Q').mulVec x := by rw [Matrix.mulVec_mulVec]
        _ = (P * A * (Q * Q')).mulVec x := by rw [Matrix.mul_assoc]
        _ = (P * A).mulVec x := by rw [hQQ', Matrix.mul_one]
        _ = P.mulVec (A.mulVec x) := by rw [← Matrix.mulVec_mulVec]
    constructor
    · intro i
      have hrow := congrFun hy ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left m n)⟩
      rw [hdiag_mv] at hrow
      simp only [i.isLt, ↓reduceDIte, Fin.eta] at hrow
      exact ⟨y ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right m n)⟩, hrow.symm⟩
    · intro i hi
      have hrow := congrFun hy i
      rw [hdiag_mv] at hrow
      have hnot : ¬ i.val < min m n := not_lt.mpr hi
      simp only [hnot, ↓reduceDIte] at hrow
      exact hrow.symm
  · rintro ⟨hdvd, hzero⟩
    choose c hc using hdvd
    let y : Fin n → R := fun j =>
      if hj : j.val < min m n then c ⟨j.val, hj⟩ else 0
    refine ⟨Q.mulVec y, ?_⟩
    have hPb : P.mulVec (A.mulVec (Q.mulVec y)) = P.mulVec b := by
      calc P.mulVec (A.mulVec (Q.mulVec y)) = (P * A * Q).mulVec y := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (smithDiagMat m n d).mulVec y := by rw [hPAQ]
        _ = P.mulVec b := by
            ext i
            rw [hdiag_mv]
            split_ifs with hi
            · simp only [y, hi, ↓reduceDIte]
              exact (hc ⟨i.val, hi⟩).symm
            · exact (hzero i (not_lt.mp hi)).symm
    calc A.mulVec (Q.mulVec y) = (P' * P).mulVec (A.mulVec (Q.mulVec y)) := by
          rw [hP'P, Matrix.one_mulVec]
      _ = P'.mulVec (P.mulVec (A.mulVec (Q.mulVec y))) := by rw [← Matrix.mulVec_mulVec]
      _ = P'.mulVec (P.mulVec b) := by rw [hPb]
      _ = (P' * P).mulVec b := by rw [Matrix.mulVec_mulVec]
      _ = b := by rw [hP'P, Matrix.one_mulVec]

/-- Primitive vector extension to `GL_n(R)` (`1 ≤ n`) over every Euclidean domain `R`. -/
theorem span_range_eq_top_iff_exists_gl_col {R : Type u} [EuclideanDomain R]
    {n : ℕ} (hn : 1 ≤ n) (v : Fin n → R) :
    Ideal.span (Set.range v) = ⊤ ↔
      ∃ M : Matrix (Fin n) (Fin n) R, IsUnit M.det ∧ ∀ i : Fin n, M i ⟨0, hn⟩ = v i := by
  constructor
  · intro htop
    let A : Matrix (Fin n) (Fin 1) R := Matrix.of fun i _ => v i
    obtain ⟨P, Q, d, hP, hQ, hPAQ, hdvd⟩ := exists_smithNormalForm A
    have h0min : 0 < min n 1 := by omega
    have hdet1 : detDivisorIdeal A 1 = Ideal.span (Set.range v) := by
      unfold detDivisorIdeal
      congr 1
      ext x
      constructor
      · rintro ⟨f, g, rfl⟩
        refine ⟨f 0, ?_⟩
        simp only [subminorDet, Matrix.det_fin_one, Matrix.of_apply, A]
      · rintro ⟨i, rfl⟩
        let f : Fin 1 ↪o Fin n :=
          OrderEmbedding.ofStrictMono (fun _ => i) (fun a b hab => by
            have := Subsingleton.elim a b
            exact absurd this (ne_of_lt hab))
        refine ⟨f, RelEmbedding.refl (· ≤ ·), ?_⟩
        have hf0 : f 0 = i := rfl
        simp only [subminorDet, Matrix.det_fin_one, Matrix.of_apply, A, hf0]
    have hspan_d : Ideal.span ({d ⟨0, h0min⟩} : Set R) = ⊤ := by
      have h := detDivisorIdeal_eq_span_prod hP hQ hPAQ hdvd (k := 1) (by omega)
      rw [hdet1, htop] at h
      have hprod : (∏ r : Fin 1, d ⟨r.val, Nat.lt_of_lt_of_le r.isLt (by omega)⟩) =
          d ⟨0, h0min⟩ := by
        rw [Fin.prod_univ_one]
        rfl
      rw [hprod] at h
      exact h.symm
    have hd0_unit : IsUnit (d ⟨0, h0min⟩) := Ideal.span_singleton_eq_top.mp hspan_d
    obtain ⟨P', hP', hP'P, _⟩ := exists_inv_of_isUnit_det hP
    obtain ⟨Q', hQ', _, hQQ'⟩ := exists_inv_of_isUnit_det hQ
    have hQ'00 : IsUnit (Q' 0 0) := by
      simpa only [Matrix.det_fin_one] using hQ'
    let u : R := d ⟨0, h0min⟩ * Q' 0 0
    have hu : IsUnit u := hd0_unit.mul hQ'00
    let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun j : Fin n => if j.val = 0 then u else 1
    have hD_det : IsUnit D.det := by
      rw [Matrix.det_diagonal]
      have hprod : (∏ j : Fin n, if j.val = 0 then u else 1) = u := by
        rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
        · simp only [↓reduceIte]
        · intro b _ hb
          have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
          simp only [hb0, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hprod]
      exact hu
    refine ⟨P' * D, isUnit_det_mul hP' hD_det, ?_⟩
    intro i
    have hPA : P * A = smithDiagMat n 1 d * Q' := by
      calc P * A = (P * A) * (Q * Q') := by rw [hQQ', Matrix.mul_one]
        _ = (P * A * Q) * Q' := by simp only [Matrix.mul_assoc]
        _ = smithDiagMat n 1 d * Q' := by rw [hPAQ]
    have hA_eq : A = P' * (smithDiagMat n 1 d * Q') := by
      rw [← hPA, ← Matrix.mul_assoc, hP'P, Matrix.one_mul]
    have hPD : (P' * D) i ⟨0, hn⟩ = P' i ⟨0, hn⟩ * u := by
      simp only [D, Matrix.mul_diagonal, ↓reduceIte]
    have hcolA : (P' * (smithDiagMat n 1 d * Q')) i 0 = P' i ⟨0, hn⟩ * u := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp only [Matrix.mul_apply, Fin.sum_univ_one, smithDiagMat, Matrix.of_apply,
          Fin.val_zero, ↓reduceDIte, u]
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        simp only [Matrix.mul_apply, Fin.sum_univ_one, smithDiagMat, Matrix.of_apply,
          Fin.val_zero, hk0, ↓reduceDIte, zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hPD, ← hcolA, ← hA_eq]
    rfl
  · rintro ⟨M, hM, hcol⟩
    obtain ⟨M', _, hM'M, _⟩ := exists_inv_of_isUnit_det hM
    rw [Ideal.eq_top_iff_one]
    have hsum : ∑ i : Fin n, M' ⟨0, hn⟩ i * v i = 1 := by
      have h00 := congrFun (congrFun hM'M ⟨0, hn⟩) ⟨0, hn⟩
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h00
      simpa only [hcol] using h00
    rw [← hsum]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- Primitive vector extension to `SL_n(R)` (`2 ≤ n`) over every Euclidean domain `R`. -/
theorem span_range_eq_top_iff_exists_sl_col {R : Type u} [EuclideanDomain R]
    {n : ℕ} (hn : 2 ≤ n) (v : Fin n → R) :
    Ideal.span (Set.range v) = ⊤ ↔
      ∃ M : Matrix (Fin n) (Fin n) R,
        M.det = 1 ∧ ∀ i : Fin n, M i ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = v i := by
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  rw [span_range_eq_top_iff_exists_gl_col hn1 v]
  constructor
  · rintro ⟨M₀, hM₀, hcol⟩
    obtain ⟨u, hu⟩ := hM₀
    let D : Matrix (Fin n) (Fin n) R :=
      Matrix.diagonal fun j : Fin n => if j.val = 1 then (u⁻¹ : Rˣ) else 1
    have hD_det : D.det = (u⁻¹ : Rˣ) := by
      rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨1, hn⟩ : Fin n)]
      · simp only [↓reduceIte]
      · intro b _ hb
        have hb1 : b.val ≠ 1 := fun h => hb (Fin.ext h)
        simp only [hb1, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨M₀ * D, ?_, ?_⟩
    · rw [Matrix.det_mul, ← hu, hD_det, Units.mul_inv]
    · intro i
      simp only [D, Matrix.mul_diagonal, Nat.zero_ne_one, ↓reduceIte, mul_one]
      exact hcol i
  · rintro ⟨M, hdet, hcol⟩
    exact ⟨M, hdet.symm ▸ isUnit_one, hcol⟩

/-- Exact finite `ℤ`-lattice cokernel cardinality `|ℤ^m / A(ℤ^n)| = |∏ i, d i|` (for `m ≤ n` with
all invariant factors nonzero, including `m = 0` and square `m = n` where `|∏ d i| = |A.det|`). -/
theorem natCard_int_quotient_colSpan {m n : ℕ} (hm : m ≤ n) {A : Matrix (Fin m) (Fin n) ℤ}
    {P : Matrix (Fin m) (Fin m) ℤ} {Q : Matrix (Fin n) (Fin n) ℤ} {d : Fin (min m n) → ℤ}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (hPAQ : P * A * Q = smithDiagMat m n d)
    (hnez : ∀ i : Fin (min m n), d i ≠ 0) :
    Nat.card ((Fin m → ℤ) ⧸ Submodule.span ℤ (Set.range A.transpose)) =
      (∏ i : Fin (min m n), d i).natAbs := by
  have hmin : min m n = m := Nat.min_eq_left hm
  let d' : Fin m → ℤ := fun i => d ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, Nat.lt_of_lt_of_le i.isLt hm⟩⟩
  have hnez' : ∀ i : Fin m, NeZero (d' i).natAbs := fun i =>
    ⟨Int.natAbs_ne_zero.mpr (hnez ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, Nat.lt_of_lt_of_le i.isLt hm⟩⟩)⟩
  let _ : ∀ i : Fin m, NeZero (d' i).natAbs := hnez'
  let ψ : (Fin m → ℤ) →+ ∀ i : Fin m, ZMod (d' i).natAbs :=
    { toFun := fun x i => ((P.mulVec x i : ℤ) : ZMod (d' i).natAbs)
      map_zero' := by
        ext i
        simp only [Matrix.mulVec_zero, Pi.zero_apply, Int.cast_zero]
      map_add' := fun x y => by
        ext i
        simp only [Matrix.mulVec_add, Pi.add_apply, Int.cast_add] }
  obtain ⟨P', _, hP'P, hPP'⟩ := exists_inv_of_isUnit_det hP
  have hsurj : Function.Surjective ψ := by
    intro z
    have hlift : ∀ i : Fin m, ∃ t : ℤ, (t : ZMod (d' i).natAbs) = z i :=
      fun i => ZMod.intCast_surjective (z i)
    choose t ht using hlift
    refine ⟨P'.mulVec t, ?_⟩
    ext i
    simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec_mulVec, hPP',
      Matrix.one_mulVec, ht]
  have hspan_eq_range :
      ∀ x : Fin m → ℤ, x ∈ Submodule.span ℤ (Set.range A.transpose) ↔
        ∃ y : Fin n → ℤ, A.mulVec y = x := by
    intro x
    have hrange : Submodule.span ℤ (Set.range A.transpose) = LinearMap.range A.mulVecLin := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        refine ⟨Pi.single j 1, ?_⟩
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Matrix.transpose_apply]
      · rintro _ ⟨y, rfl⟩
        have hdecomp : A.mulVecLin y = ∑ j : Fin n, y j • A.transpose j := by
          ext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, mul_comm]
        rw [hdecomp]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [hrange]
    rfl
  have hker : ψ.ker = (Submodule.span ℤ (Set.range A.transpose)).toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, hspan_eq_range,
      exists_mulVec_eq_iff_dvd hP hQ hPAQ]
    constructor
    · intro hψ
      refine ⟨fun i => ?_, fun i hi => by omega⟩
      have hi0 := congrFun hψ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left m n)⟩
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
        ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd, d', Fin.eta] at hi0
      exact hi0
    · rintro ⟨hdvd, _⟩
      ext i
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
        ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd, d']
      exact hdvd ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, Nat.lt_of_lt_of_le i.isLt hm⟩⟩
  have hequiv : ((Fin m → ℤ) ⧸ Submodule.span ℤ (Set.range A.transpose)) ≃+
      (∀ i : Fin m, ZMod (d' i).natAbs) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)
  rw [Nat.card_congr hequiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [ZMod.card]
  have hprod_eq : (∏ i : Fin m, (d' i).natAbs) = (∏ i : Fin (min m n), (d i).natAbs) := by
    refine Fintype.prod_equiv (finCongr hmin.symm) _ _ fun i => ?_
    rfl
  rw [hprod_eq]
  have hnatAbs_prod : ∀ s : Finset (Fin (min m n)),
      (∏ i ∈ s, d i).natAbs = ∏ i ∈ s, (d i).natAbs := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.prod_empty, Int.natAbs_one]
    | cons a s ha ih =>
      simp only [Finset.prod_cons, Int.natAbs_mul, ih]
  exact (hnatAbs_prod Finset.univ).symm

/-! ### 2. G. Frobenius's (1878/1879) rational canonical form, descent, & centralizer dimension -/

/-- Frobenius companion matrix of a polynomial `f` of size `d × d`, with subdiagonal `1`s and last
column `-f.coeff i`. -/
@[expose] noncomputable def companionMat {F : Type u} [CommRing F] (d : ℕ)
    (f : Polynomial F) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun i j =>
    (if j.val + 1 = i.val then (1 : F) else 0) +
    (if j.val = d - 1 then -f.coeff i.val else 0)

private lemma companionMat_mulVec_single_lt {F : Type u} [CommRing F] {d : ℕ}
    (f : Polynomial F) (k : ℕ) (hk : k + 1 < d) :
    (companionMat d f).mulVec (Pi.single (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin d) (1 : F)) =
      Pi.single (⟨k + 1, hk⟩ : Fin d) (1 : F) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, companionMat, Matrix.of_apply]
  have hne : k ≠ d - 1 := by omega
  simp only [hne, ↓reduceIte, add_zero]
  by_cases hi : k + 1 = i.val
  · have heq : i = ⟨k + 1, hk⟩ := Fin.ext hi.symm
    subst heq
    simp only [↓reduceIte]
  · have hneq : i ≠ ⟨k + 1, hk⟩ := fun h => hi (congrArg Fin.val h).symm
    simp only [hi, hneq, ↓reduceIte]

private lemma companionMat_pow_mulVec_zero {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) (k : ℕ) (hk : k < d) :
    ((companionMat d f) ^ k).mulVec (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) =
      Pi.single (⟨k, hk⟩ : Fin d) (1 : F) := by
  induction k with
  | zero => simp only [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (Nat.lt_of_succ_lt hk)]
    exact companionMat_mulVec_single_lt f k hk

private lemma companionMat_mulVec_last {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) :
    (companionMat d f).mulVec (Pi.single (⟨d - 1, by omega⟩ : Fin d) (1 : F)) =
      fun i : Fin d => -f.coeff i.val := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, companionMat, Matrix.of_apply]
  have hne : d - 1 + 1 ≠ i.val := by omega
  simp only [hne, ↓reduceIte, zero_add]

private lemma companionMat_pow_d_mulVec_zero {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) :
    ((companionMat d f) ^ d).mulVec (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) =
      fun i : Fin d => -f.coeff i.val := by
  have hpow : (companionMat d f) ^ d = companionMat d f * (companionMat d f) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [hpow, ← Matrix.mulVec_mulVec, companionMat_pow_mulVec_zero hd f (d - 1) (by omega)]
  exact companionMat_mulVec_last hd f

private lemma monic_eq_X_pow_add_sum {F : Type u} [CommRing F] {d : ℕ}
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    f = Polynomial.X ^ d + ∑ k ∈ Finset.range d, Polynomial.C (f.coeff k) * Polynomial.X ^ k := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hkd : k < d
  · have hne : k ≠ d := ne_of_lt hkd
    simp only [hkd, hne, ↓reduceIte, zero_add]
  · by_cases heq : k = d
    · subst heq
      simp only [lt_irrefl, ↓reduceIte, add_zero]
      rw [← hdeg]
      exact hf.leadingCoeff
    · have hgt : f.natDegree < k := by omega
      simp only [hkd, heq, ↓reduceIte, add_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt

private lemma eq_of_associated_of_monic {F : Type u} [Field F] {p q : Polynomial F}
    (hass : Associated p q) (hp : p.Monic) (hq : q.Monic) : p = q := by
  rcases hass with ⟨u, hu⟩
  have hlc := congrArg Polynomial.leadingCoeff hu
  rw [Polynomial.leadingCoeff_mul, hp.leadingCoeff, one_mul, hq.leadingCoeff] at hlc
  have huc : (u : Polynomial F) = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero hlc (Polynomial.natDegree_eq_zero_of_isUnit u.isUnit)
  rw [← hu, huc, mul_one]

private lemma aeval_companionMat_mulVec_zero_of_lt {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f g : Polynomial F) (hg : ∀ k : ℕ, d ≤ k → g.coeff k = 0) :
    (Polynomial.aeval (companionMat d f) g).mulVec (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) =
      fun i : Fin d => g.coeff i.val := by
  have hsum : g = ∑ k ∈ Finset.range d, Polynomial.C (g.coeff k) * Polynomial.X ^ k := by
    ext k
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact hg k (not_lt.mp hk)
  conv_lhs => rw [hsum]
  rw [map_sum]
  ext i
  simp only [Matrix.sum_mulVec, Finset.sum_apply, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i.val]
  · rw [companionMat_pow_mulVec_zero hd f i.val i.isLt, Pi.single_eq_same, mul_one]
  · intro k hk hki
    have hkd : k < d := Finset.mem_range.mp hk
    rw [companionMat_pow_mulVec_zero hd f k hkd,
      Pi.single_eq_of_ne (fun h => hki (congrArg Fin.val h).symm), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr i.isLt) h

private lemma aeval_companionMat_eq_zero_of_mulVec_zero {F : Type u} [CommRing F] {d : ℕ}
    (hd : 1 ≤ d) (f g : Polynomial F)
    (hkill0 : (Polynomial.aeval (companionMat d f) g).mulVec
      (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) = 0) :
    Polynomial.aeval (companionMat d f) g = 0 := by
  set C := companionMat d f
  have hcomm : ∀ k : ℕ, Polynomial.aeval C g * C ^ k = C ^ k * Polynomial.aeval C g := by
    intro k
    have hX : Polynomial.aeval C ((Polynomial.X : Polynomial F) ^ k) = C ^ k := by
      rw [map_pow, Polynomial.aeval_X]
    rw [← hX, ← map_mul, mul_comm, map_mul]
  ext i j
  have hj := congrFun (by
    calc (Polynomial.aeval C g).mulVec (Pi.single j (1 : F))
        = (Polynomial.aeval C g).mulVec ((C ^ j.val).mulVec (Pi.single (⟨0, hd⟩ : Fin d) 1)) := by
            rw [companionMat_pow_mulVec_zero hd f j.val j.isLt]
      _ = (Polynomial.aeval C g * C ^ j.val).mulVec (Pi.single (⟨0, hd⟩ : Fin d) 1) := by
            rw [Matrix.mulVec_mulVec]
      _ = (C ^ j.val * Polynomial.aeval C g).mulVec (Pi.single (⟨0, hd⟩ : Fin d) 1) := by
            rw [hcomm j.val]
      _ = (C ^ j.val).mulVec ((Polynomial.aeval C g).mulVec (Pi.single (⟨0, hd⟩ : Fin d) 1)) := by
            rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hkill0, Matrix.mulVec_zero]) i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hj
  exact hj

private lemma aeval_companionMat_self {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    Polynomial.aeval (companionMat d f) f = 0 := by
  apply aeval_companionMat_eq_zero_of_mulVec_zero hd f f
  set C := companionMat d f
  let g : Polynomial F := ∑ k ∈ Finset.range d, Polynomial.C (f.coeff k) * Polynomial.X ^ k
  have hg : ∀ k : ℕ, d ≤ k → g.coeff k = 0 := by
    intro k hk
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, not_lt.mpr hk, ↓reduceIte]
  have hgc : ∀ i : Fin d, g.coeff i.val = f.coeff i.val := by
    intro i
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, i.isLt, ↓reduceIte]
  have hfg : f = Polynomial.X ^ d + g := monic_eq_X_pow_add_sum hf hdeg
  conv_lhs => rw [hfg]
  rw [map_add, map_pow, Polynomial.aeval_X, Matrix.add_mulVec,
    companionMat_pow_d_mulVec_zero hd f, aeval_companionMat_mulVec_zero_of_lt hd f g hg]
  ext i
  simp only [Pi.add_apply, Pi.zero_apply, hgc, neg_add_cancel]

/-- Exact characteristic polynomial and minimal polynomial of a Frobenius companion matrix. -/
theorem charpoly_and_minpoly_companionMat {F : Type u} [Field F] {d : ℕ} (hd : 1 ≤ d)
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    (companionMat d f).charpoly = f ∧ minpoly F (companionMat d f) = f := by
  have hmin : minpoly F (companionMat d f) = f := by
    symm
    apply minpoly.unique' F (companionMat d f) hf (aeval_companionMat_self hd hf hdeg)
    intro q hq
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · right
      intro haeval
      have hqlt : q.natDegree < d := by
        rw [← hdeg]
        have hlt : q.degree < (f.natDegree : WithBot ℕ) := by
          rwa [← Polynomial.degree_eq_natDegree hf.ne_zero]
        exact (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hlt
      have hcoef : ∀ k : ℕ, d ≤ k → q.coeff k = 0 :=
        fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hqlt hk)
      have hv := aeval_companionMat_mulVec_zero_of_lt hd f q hcoef
      rw [haeval, Matrix.zero_mulVec] at hv
      apply hq0
      ext k
      by_cases hkd : k < d
      · exact (congrFun hv ⟨k, hkd⟩).symm
      · exact hcoef k (not_lt.mp hkd)
  refine ⟨?_, hmin⟩
  have hdvd : f ∣ (companionMat d f).charpoly := by
    have h := Matrix.minpoly_dvd_charpoly (companionMat d f)
    rwa [hmin] at h
  have hcp_monic : (companionMat d f).charpoly.Monic := Matrix.charpoly_monic _
  have hcp_deg : (companionMat d f).charpoly.natDegree = f.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hdeg]
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hcp_monic.ne_zero hq
  have hqdeg : q.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hq
    rw [hf.natDegree_mul' hq0, hcp_deg] at h1
    omega
  have hqmonic : q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hcp_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hf.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqmonic hqdeg
  rw [hq, hq1, mul_one]

/-- Block-diagonal direct sum of Frobenius companion matrices for a list `fs` of polynomials,
where each `f ∈ fs` contributes an `f.natDegree × f.natDegree` companion block. -/
@[expose] noncomputable def companionBlockDiag {F : Type u} [CommRing F] :
    (fs : List (Polynomial F)) →
      Matrix (Fin (fs.map Polynomial.natDegree).sum) (Fin (fs.map Polynomial.natDegree).sum) F
  | [] => 0
  | f :: rest =>
    let top := companionMat f.natDegree f
    let bot := companionBlockDiag rest
    Matrix.of fun i j =>
      if hi : i.val < f.natDegree then
        if hj : j.val < f.natDegree then top ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < f.natDegree then 0
        else bot
          ⟨i.val - f.natDegree, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩
          ⟨j.val - f.natDegree, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hj) j.isLt⟩

/-- Matrix similarity over a commutative ring `F`. -/
@[expose] def IsMatrixSimilar {F : Type u} [CommRing F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P.det ∧ P * A = B * P

/-- Predicate that `fs` is a valid Frobenius rational-canonical-form invariant-factor list for `A`
(monic, positive-degree, divisibility-chained `f₀ ∣ f₁ ∣ ⋯`, degree sum `n`, similar to `A`). -/
@[expose] def IsRCFList {F : Type u} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (fs : List (Polynomial F)) : Prop :=
  (∀ f ∈ fs, f.Monic) ∧
  (∀ f ∈ fs, 1 ≤ f.natDegree) ∧
  ∃ hsum : (fs.map Polynomial.natDegree).sum = n,
    fs.IsChain (· ∣ ·) ∧
    IsMatrixSimilar A
      ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm))

private lemma isMatrixSimilar_symm {F : Type u} [CommRing F] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) F} (h : IsMatrixSimilar A B) : IsMatrixSimilar B A := by
  rcases h with ⟨P, hP, hPA⟩
  obtain ⟨P', hP', hP'P, hPP'⟩ := exists_inv_of_isUnit_det hP
  refine ⟨P', hP', ?_⟩
  calc P' * B = P' * B * (P * P') := by rw [hPP', Matrix.mul_one]
    _ = P' * (B * P) * P' := by simp only [Matrix.mul_assoc]
    _ = P' * (P * A) * P' := by rw [hPA]
    _ = (P' * P) * (A * P') := by simp only [Matrix.mul_assoc]
    _ = A * P' := by rw [hP'P, Matrix.one_mul]

private lemma isMatrixSimilar_trans {F : Type u} [CommRing F] {n : ℕ}
    {A B C : Matrix (Fin n) (Fin n) F}
    (h₁ : IsMatrixSimilar A B) (h₂ : IsMatrixSimilar B C) : IsMatrixSimilar A C := by
  rcases h₁ with ⟨P₁, hP₁, h1⟩
  rcases h₂ with ⟨P₂, hP₂, h2⟩
  refine ⟨P₂ * P₁, isUnit_det_mul hP₂ hP₁, ?_⟩
  calc (P₂ * P₁) * A = P₂ * (P₁ * A) := by rw [Matrix.mul_assoc]
    _ = P₂ * (B * P₁) := by rw [h1]
    _ = (P₂ * B) * P₁ := by rw [← Matrix.mul_assoc]
    _ = (C * P₂) * P₁ := by rw [h2]
    _ = C * (P₂ * P₁) := by rw [Matrix.mul_assoc]

private lemma poly_left_div_linear {S : Type*} [Ring S] (b : S) (f : Polynomial S) :
    ∃ (u : Polynomial S) (r : S), f = (Polynomial.X - Polynomial.C b) * u + Polynomial.C r := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨u₁, r₁, hp⟩
    rcases hq with ⟨u₂, r₂, hq⟩
    refine ⟨u₁ + u₂, r₁ + r₂, ?_⟩
    rw [hp, hq, mul_add, map_add]
    abel
  | monomial n a =>
    induction n generalizing a with
    | zero =>
      refine ⟨0, a, ?_⟩
      simp only [Polynomial.monomial_zero_left, mul_zero, zero_add]
    | succ n ih =>
      rcases ih (b * a) with ⟨u, r, hu⟩
      refine ⟨Polynomial.monomial n a + u, r, ?_⟩
      have hX : Polynomial.X * Polynomial.monomial n a = Polynomial.monomial (n + 1) a := by
        rw [Polynomial.X_mul_monomial]
      have hC : Polynomial.C b * Polynomial.monomial n a = Polynomial.monomial n (b * a) := by
        rw [Polynomial.C_mul_monomial]
      calc Polynomial.monomial (n + 1) a
          = Polynomial.X * Polynomial.monomial n a := hX.symm
        _ = (Polynomial.X - Polynomial.C b) * Polynomial.monomial n a +
              Polynomial.monomial n (b * a) := by
            rw [sub_mul, hC, sub_add_cancel]
        _ = (Polynomial.X - Polynomial.C b) * (Polynomial.monomial n a + u) + Polynomial.C r := by
            rw [hu, mul_add, add_assoc]

private lemma poly_left_div_linear_unique {S : Type*} [Ring S] (b : S)
    (w : Polynomial S) (r : S) (h : (Polynomial.X - Polynomial.C b) * w + Polynomial.C r = 0) :
    w = 0 ∧ r = 0 := by
  have hw : w = 0 := by
    by_contra hw0
    set d := w.natDegree
    have hcoeff := congrArg (fun p : Polynomial S => p.coeff (d + 1)) h
    simp only [Polynomial.coeff_add, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C, Nat.add_one_ne_zero, ↓reduceIte,
      Polynomial.coeff_zero, add_zero] at hcoeff
    have hwd1 : w.coeff (d + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d)
    rw [hwd1, mul_zero, sub_zero] at hcoeff
    exact Polynomial.leadingCoeff_ne_zero.mpr hw0 hcoeff
  rw [hw, mul_zero, zero_add] at h
  have hr : r = 0 := by
    have h0 := congrArg (fun p : Polynomial S => p.coeff 0) h
    simpa only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] using h0
  exact ⟨hw, hr⟩

private lemma isMatrixSimilar_iff_charmatrix_equiv {F : Type u} [CommRing F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) :
    IsMatrixSimilar A B ↔
      ∃ (P Q : Matrix (Fin n) (Fin n) (Polynomial F)),
        IsUnit P.det ∧ IsUnit Q.det ∧ P * Matrix.charmatrix A * Q = Matrix.charmatrix B := by
  constructor
  · rintro ⟨P₀, hP₀, hPA⟩
    obtain ⟨P₀', hP₀', _, hPP₀'⟩ := exists_inv_of_isUnit_det hP₀
    refine ⟨P₀.map Polynomial.C, P₀'.map Polynomial.C, ?_, ?_, ?_⟩
    · have hd : (P₀.map Polynomial.C).det = Polynomial.C P₀.det :=
        (RingHom.map_det Polynomial.C P₀).symm
      rw [hd]; exact hP₀.map Polynomial.C
    · have hd : (P₀'.map Polynomial.C).det = Polynomial.C P₀'.det :=
        (RingHom.map_det Polynomial.C P₀').symm
      rw [hd]; exact hP₀'.map Polynomial.C
    · have h1 : P₀.map Polynomial.C * Matrix.charmatrix A =
          Matrix.charmatrix B * P₀.map Polynomial.C :=
        (Matrix.charmatrix_mul_map_C_of_mul_eq_mul hPA.symm).symm
      rw [h1, Matrix.mul_assoc, ← Matrix.map_mul, hPP₀', Matrix.map_one Polynomial.C
        (map_zero _) (map_one _), Matrix.mul_one]
  · rintro ⟨P, Q, hP, hQ, hPAQ⟩
    obtain ⟨P', _, hP'P, hPP'⟩ := exists_inv_of_isUnit_det hP
    obtain ⟨Q', _, _, hQQ'⟩ := exists_inv_of_isUnit_det hQ
    have h1 : P * Matrix.charmatrix A = Matrix.charmatrix B * Q' := by
      calc P * Matrix.charmatrix A = (P * Matrix.charmatrix A * Q) * Q' := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hQQ', Matrix.mul_one]
        _ = Matrix.charmatrix B * Q' := by rw [hPAQ]
    have h2 : P' * Matrix.charmatrix B = Matrix.charmatrix A * Q := by
      calc P' * Matrix.charmatrix B = P' * (P * Matrix.charmatrix A * Q) := by rw [hPAQ]
        _ = (P' * P) * (Matrix.charmatrix A * Q) := by simp only [Matrix.mul_assoc]
        _ = Matrix.charmatrix A * Q := by rw [hP'P, Matrix.one_mul]
    set p := matPolyEquiv P
    set p' := matPolyEquiv P'
    set q := matPolyEquiv Q
    set q' := matPolyEquiv Q'
    have hm1 : p * (Polynomial.X - Polynomial.C A) = (Polynomial.X - Polynomial.C B) * q' := by
      have := congrArg matPolyEquiv h1
      simpa only [map_mul, Matrix.matPolyEquiv_charmatrix] using this
    have hm2 : p' * (Polynomial.X - Polynomial.C B) = (Polynomial.X - Polynomial.C A) * q := by
      have := congrArg matPolyEquiv h2
      simpa only [map_mul, Matrix.matPolyEquiv_charmatrix] using this
    have hpp' : p * p' = 1 := by
      have := congrArg matPolyEquiv hPP'
      simpa only [map_mul, map_one] using this
    obtain ⟨u, P₀, hp⟩ := poly_left_div_linear B p
    obtain ⟨v, R₀, hp'⟩ := poly_left_div_linear A p'
    have hcomm_CP₀ : Polynomial.C P₀ * (Polynomial.X - Polynomial.C A) =
        (Polynomial.X - Polynomial.C B) * Polynomial.C P₀ + Polynomial.C (B * P₀ - P₀ * A) := by
      have hX : Polynomial.C P₀ * Polynomial.X = Polynomial.X * Polynomial.C P₀ :=
        (Polynomial.commute_X (Polynomial.C P₀)).symm
      rw [mul_sub, sub_mul, hX, ← map_mul, ← map_mul, map_sub]
      abel
    have hsim_eq : (Polynomial.X - Polynomial.C B) *
        (u * (Polynomial.X - Polynomial.C A) + Polynomial.C P₀ - q') +
        Polynomial.C (B * P₀ - P₀ * A) = 0 := by
      have hcalc : (Polynomial.X - Polynomial.C B) *
          (u * (Polynomial.X - Polynomial.C A) + Polynomial.C P₀ - q') +
          Polynomial.C (B * P₀ - P₀ * A) =
          p * (Polynomial.X - Polynomial.C A) - (Polynomial.X - Polynomial.C B) * q' := by
        rw [hp, add_mul, hcomm_CP₀, mul_sub, mul_add, mul_assoc]
        abel
      rw [hcalc, hm1, sub_self]
    have hPA : P₀ * A = B * P₀ := by
      have h0 := (poly_left_div_linear_unique B _ _ hsim_eq).right
      exact (sub_eq_zero.mp h0).symm
    have hinv_eq : (Polynomial.X - Polynomial.C B) * (q' * v + u * Polynomial.C R₀) +
        Polynomial.C (P₀ * R₀ - 1) = 0 := by
      have hcalc : (Polynomial.X - Polynomial.C B) * (q' * v + u * Polynomial.C R₀) +
          Polynomial.C (P₀ * R₀ - 1) = p * p' - 1 := by
        calc (Polynomial.X - Polynomial.C B) * (q' * v + u * Polynomial.C R₀) +
              Polynomial.C (P₀ * R₀ - 1)
            = (Polynomial.X - Polynomial.C B) * q' * v +
                (Polynomial.X - Polynomial.C B) * u * Polynomial.C R₀ +
                Polynomial.C P₀ * Polynomial.C R₀ - 1 := by
              rw [mul_add, ← mul_assoc, ← mul_assoc, map_sub, map_mul, map_one]
              abel
          _ = p * ((Polynomial.X - Polynomial.C A) * v) +
                ((Polynomial.X - Polynomial.C B) * u + Polynomial.C P₀) * Polynomial.C R₀ - 1 := by
              rw [← hm1, mul_assoc, add_mul]
              abel
          _ = p * ((Polynomial.X - Polynomial.C A) * v + Polynomial.C R₀) - 1 := by
              rw [← hp, mul_add]
          _ = p * p' - 1 := by rw [← hp']
      rw [hcalc, hpp', sub_self]
    have hP₀R₀ : P₀ * R₀ = 1 := sub_eq_zero.mp (poly_left_div_linear_unique B _ _ hinv_eq).right
    exact ⟨P₀, Matrix.isUnit_det_of_right_inverse hP₀R₀, hPA⟩

private lemma associated_prod_snf_det {R : Type u} [CommRing R] {d : ℕ}
    {M P Q : Matrix (Fin d) (Fin d) R} {s : Fin (min d d) → R}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (hPMQ : P * M * Q = smithDiagMat d d s) :
    Associated (∏ i : Fin d, s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩) M.det := by
  let s' : Fin d → R := fun i => s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
  have h1 := congrArg Matrix.det hPMQ
  rw [Matrix.det_mul, Matrix.det_mul] at h1
  have hdiag_eq : smithDiagMat d d s = Matrix.diagonal s' := by
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [smithDiagMat, Matrix.of_apply, ↓reduceDIte, Matrix.diagonal_apply_eq, s']
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [smithDiagMat, Matrix.of_apply, hne, ↓reduceDIte, Matrix.diagonal_apply_ne _ hij]
  rw [hdiag_eq, Matrix.det_diagonal] at h1
  obtain ⟨u, hu⟩ := hP.mul hQ
  refine ⟨u⁻¹, ?_⟩
  calc (∏ i : Fin d, s' i) * (u⁻¹ : Rˣ)
      = (P.det * M.det * Q.det) * (u⁻¹ : Rˣ) := by rw [← h1]
    _ = M.det * ((P.det * Q.det) * (u⁻¹ : Rˣ)) := by ring
    _ = M.det * ((u : R) * (u⁻¹ : Rˣ)) := by rw [hu]
    _ = M.det := by simp only [Units.mul_inv, mul_one]

private lemma charmatrix_companionMat_snf {F : Type u} [Field F] {d : ℕ} (hd : 1 ≤ d)
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    ∃ (P Q : Matrix (Fin d) (Fin d) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix (companionMat d f) * Q =
        Matrix.diagonal fun i : Fin d => if i.val = d - 1 then f else 1 := by
  set M := Matrix.charmatrix (companionMat d f)
  obtain ⟨P, Q, s, hP, hQ, hPMQ, hdvd⟩ := exists_smithNormalForm M
  let s' : Fin d → Polynomial F := fun i => s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
  have hprod_unit : IsUnit (∏ r : Fin (d - 1), s ⟨r.val, by omega⟩) := by
    let f_emb : Fin (d - 1) ↪o Fin d :=
      OrderEmbedding.ofStrictMono (fun r => ⟨r.val + 1, by omega⟩)
        (fun _ _ h => Nat.add_lt_add_right h 1)
    let g_emb : Fin (d - 1) ↪o Fin d :=
      OrderEmbedding.ofStrictMono (fun c => ⟨c.val, by omega⟩) (fun _ _ h => h)
    let N : Matrix (Fin (d - 1)) (Fin (d - 1)) (Polynomial F) :=
      Matrix.of fun r c => M (f_emb r) (g_emb c)
    have hN_tri : N.IsUpperTriangular := by
      intro r c hcr
      have hne1 : (f_emb r) ≠ (g_emb c) := by
        intro h
        have hv : r.val + 1 = c.val := congrArg Fin.val h
        have hlt : c.val < r.val := hcr
        omega
      have hne2 : (g_emb c).val + 1 ≠ (f_emb r).val := by
        change c.val + 1 ≠ r.val + 1
        have hlt : c.val < r.val := hcr
        omega
      have hne3 : (g_emb c).val ≠ d - 1 := by
        change c.val ≠ d - 1
        omega
      simp only [N, Matrix.of_apply, M, Matrix.charmatrix_apply_ne _ _ _ hne1, companionMat,
        hne2, hne3, ↓reduceIte, add_zero, map_zero, neg_zero]
    have hN_diag : ∀ r : Fin (d - 1), N r r = -1 := by
      intro r
      have hne1 : (f_emb r) ≠ (g_emb r) := by
        intro h
        have hv : r.val + 1 = r.val := congrArg Fin.val h
        omega
      have heq2 : (g_emb r).val + 1 = (f_emb r).val := rfl
      have hne3 : (g_emb r).val ≠ d - 1 := by
        change r.val ≠ d - 1
        omega
      simp only [N, Matrix.of_apply, M, Matrix.charmatrix_apply_ne _ _ _ hne1, companionMat,
        heq2, hne3, ↓reduceIte, add_zero, map_one]
    have hN_det : N.det = (-1 : Polynomial F) ^ (d - 1) := by
      rw [Matrix.det_of_isUpperTriangular hN_tri]
      simp only [hN_diag, Finset.prod_const, Finset.card_fin]
    have hN_unit : IsUnit N.det := by
      rw [hN_det]
      exact (isUnit_one.neg).pow (d - 1)
    have hmem : N.det ∈ detDivisorIdeal M (d - 1) := Ideal.subset_span ⟨f_emb, g_emb, rfl⟩
    rw [detDivisorIdeal_eq_span_prod hP hQ hPMQ hdvd (k := d - 1) (by omega),
      Ideal.mem_span_singleton] at hmem
    exact isUnit_of_dvd_unit hmem hN_unit
  have hs_unit : ∀ i : Fin d, i.val < d - 1 → IsUnit (s' i) := by
    intro i hi
    have hdvd_prod : s' i ∣ ∏ r : Fin (d - 1), s ⟨r.val, by omega⟩ :=
      Finset.dvd_prod_of_mem (fun r : Fin (d - 1) => s ⟨r.val, by omega⟩)
        (Finset.mem_univ ⟨i.val, hi⟩)
    exact isUnit_of_dvd_unit hdvd_prod hprod_unit
  have hdet_assoc : Associated (∏ i : Fin d, s' i) f := by
    have hMdet : M.det = f := (charpoly_and_minpoly_companionMat hd hf hdeg).left
    rw [← hMdet]
    exact associated_prod_snf_det hP hQ hPMQ
  have hlast_assoc : Associated (s' ⟨d - 1, by omega⟩) f := by
    have hsplit : (∏ i : Fin d, s' i) =
        (∏ r : Fin (d - 1), s ⟨r.val, by omega⟩) * s' ⟨d - 1, by omega⟩ := by
      have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
      rw [← Fintype.prod_equiv (finCongr hd1).symm
        (fun j : Fin ((d - 1) + 1) => s' ⟨j.val, by omega⟩)
        (fun i : Fin d => s' i)
        (fun j => by congr 1)]
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hsplit] at hdet_assoc
    obtain ⟨u, hu⟩ := hprod_unit
    have hcancel : Associated (s' ⟨d - 1, by omega⟩)
        ((u : Polynomial F) * s' ⟨d - 1, by omega⟩) :=
      ⟨u, by ring⟩
    exact hcancel.trans (hu ▸ hdet_assoc)
  have hscale : ∀ i : Fin d, ∃ u : (Polynomial F)ˣ,
      (u : Polynomial F) * s' i = if i.val = d - 1 then f else 1 := by
    intro i
    by_cases hi : i.val = d - 1
    · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext hi
      rcases hlast_assoc with ⟨u, hu⟩
      exact ⟨u, by simp only [hi, ↓reduceIte]; rw [hi_eq, mul_comm, hu]⟩
    · have hlt : i.val < d - 1 := by omega
      obtain ⟨u, hu⟩ := hs_unit i hlt
      exact ⟨u⁻¹, by simp only [hi, ↓reduceIte, ← hu, Units.inv_mul]⟩
  choose u hu using hscale
  let D : Matrix (Fin d) (Fin d) (Polynomial F) := Matrix.diagonal fun i => (u i : Polynomial F)
  have hD : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_exists_inv.mpr ⟨∏ i : Fin d, (((u i)⁻¹ : (Polynomial F)ˣ) : Polynomial F), by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => Units.mul_inv (u i)⟩
  refine ⟨D * P, Q, isUnit_det_mul hD hP, hQ, ?_⟩
  have hassoc : (D * P) * M * Q = D * (P * M * Q) := by simp only [Matrix.mul_assoc]
  rw [hassoc, hPMQ]
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij
    simp only [D, Matrix.diagonal_mul, smithDiagMat, Matrix.of_apply, ↓reduceDIte,
      Matrix.diagonal_apply_eq]
    exact hu i
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [D, Matrix.diagonal_mul, smithDiagMat, Matrix.of_apply, hne, ↓reduceDIte,
      mul_zero, Matrix.diagonal_apply_ne _ hij]

private def cyclicShiftPerm {N : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < N) :
    Equiv.Perm (Fin N) where
  toFun i :=
    if h1 : i.val < a then i
    else if h2 : i.val < b then ⟨i.val + 1, by omega⟩
    else if h3 : i.val = b then ⟨a, by omega⟩
    else i
  invFun i :=
    if h1 : i.val < a then i
    else if h2 : i.val = a then ⟨b, hb⟩
    else if h3 : i.val ≤ b then ⟨i.val - 1, by omega⟩
    else i
  left_inv i := by
    ext
    dsimp only
    by_cases h1 : i.val < a
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.val < b
      · have hne1 : ¬ i.val + 1 < a := by omega
        have hne2 : i.val + 1 ≠ a := by omega
        have hle3 : i.val + 1 ≤ b := by omega
        simp only [h1, h2, hne1, hne2, hle3, ↓reduceDIte]
        omega
      · by_cases h3 : i.val = b
        · have hne1 : ¬ a < a := lt_irrefl a
          simp only [h1, h2, ↓reduceDIte]
          simp only [h3, ↓reduceDIte, hne1]
        · have hne2 : i.val ≠ a := by omega
          have hne3 : ¬ i.val ≤ b := by omega
          simp only [h1, h2, h3, hne2, hne3, ↓reduceDIte]
  right_inv i := by
    ext
    dsimp only
    by_cases h1 : i.val < a
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.val = a
      · have hne1 : ¬ b < a := by omega
        have hne2 : ¬ b < b := lt_irrefl b
        simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceDIte, hne1, hne2]
      · by_cases h3 : i.val ≤ b
        · have hne1 : ¬ i.val - 1 < a := by omega
          have hlt2 : i.val - 1 < b := by omega
          simp only [h1, h2, h3, hne1, hlt2, ↓reduceDIte]
          omega
        · have hne2 : ¬ i.val < b := by omega
          have hne3 : i.val ≠ b := by omega
          simp only [h1, h2, h3, hne2, hne3, ↓reduceDIte]

private lemma companionBlockDiag_cons_eq_fromBlocks {F : Type u} [CommRing F]
    (f : Polynomial F) (rest : List (Polynomial F)) :
    companionBlockDiag (f :: rest) =
      (Matrix.fromBlocks (companionMat f.natDegree f) 0 0
        (companionBlockDiag rest)).submatrix
        (finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)).symm
        (finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)).symm := by
  let e : Fin f.natDegree ⊕ Fin (rest.map Polynomial.natDegree).sum ≃
      Fin ((f :: rest).map Polynomial.natDegree).sum :=
    finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)
  have hinl : ∀ (i : Fin ((f :: rest).map Polynomial.natDegree).sum)
      (hi : i.val < f.natDegree), e.symm i = Sum.inl ⟨i.val, hi⟩ := by
    intro i hi
    apply e.injective
    rw [e.apply_symm_apply]
    ext
    exact (finSumFinEquiv_apply_left (⟨i.val, hi⟩ : Fin f.natDegree)
      (n := (rest.map Polynomial.natDegree).sum) |> congrArg Fin.val).symm
  have hinr : ∀ (i : Fin ((f :: rest).map Polynomial.natDegree).sum)
      (hi : ¬ i.val < f.natDegree),
      e.symm i = Sum.inr ⟨i.val - f.natDegree,
        Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩ := by
    intro i hi
    apply e.injective
    rw [e.apply_symm_apply]
    ext
    have hval : (finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)
        (Sum.inr ⟨i.val - f.natDegree,
          Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩)).val =
        f.natDegree + (i.val - f.natDegree) := by
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
    change i.val = (finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)
      (Sum.inr ⟨i.val - f.natDegree,
        Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩)).val
    rw [hval]
    omega
  ext i j
  simp only [companionBlockDiag, Matrix.of_apply]
  change (if hi : i.val < f.natDegree then
      if hj : j.val < f.natDegree then
        companionMat f.natDegree f ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if hj : j.val < f.natDegree then 0
    else companionBlockDiag rest
      ⟨i.val - f.natDegree, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩
      ⟨j.val - f.natDegree, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hj) j.isLt⟩) =
    Matrix.fromBlocks (companionMat f.natDegree f) 0 0
      (companionBlockDiag rest)
      (e.symm i) (e.symm j)
  by_cases hi : i.val < f.natDegree
  · by_cases hj : j.val < f.natDegree
    · simp only [hi, hj, ↓reduceDIte, hinl i hi, hinl j hj, Matrix.fromBlocks_apply₁₁]
    · simp only [hi, hj, ↓reduceDIte, hinl i hi, hinr j hj, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
  · by_cases hj : j.val < f.natDegree
    · simp only [hi, hj, ↓reduceDIte, hinr i hi, hinl j hj, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
    · simp only [hi, hj, ↓reduceDIte, hinr i hi, hinr j hj, Matrix.fromBlocks_apply₂₂]

private lemma length_le_sum_natDegree {F : Type u} [CommRing F]
    (fs : List (Polynomial F)) (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) :
    fs.length ≤ (fs.map Polynomial.natDegree).sum := by
  induction fs with
  | nil => simp only [List.length_nil, List.map_nil, List.sum_nil, le_refl]
  | cons f rest ih =>
    have hf := hdeg f (List.mem_cons_self ..)
    have hrest := ih (fun g hg => hdeg g (List.mem_cons_of_mem f hg))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private lemma charmatrix_companionBlockDiag_snf {F : Type u} [Field F]
    (fs : List (Polynomial F)) (hmonic : ∀ f ∈ fs, f.Monic)
    (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) :
    ∃ (P Q : Matrix (Fin (fs.map Polynomial.natDegree).sum)
        (Fin (fs.map Polynomial.natDegree).sum) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix (companionBlockDiag fs) * Q =
        Matrix.diagonal fun i : Fin (fs.map Polynomial.natDegree).sum =>
          if h : i.val < (fs.map Polynomial.natDegree).sum - fs.length then (1 : Polynomial F)
          else fs[i.val - ((fs.map Polynomial.natDegree).sum - fs.length)]'(by
            have hle := length_le_sum_natDegree fs hdeg
            omega) := by
  induction fs with
  | nil =>
    refine ⟨1, 1, by simp only [Matrix.det_one, isUnit_one],
      by simp only [Matrix.det_one, isUnit_one], ?_⟩
    ext i j
    exact Fin.elim0 i
  | cons f rest ih =>
    have hf_monic : f.Monic := hmonic f (List.mem_cons_self ..)
    have hf_deg : 1 ≤ f.natDegree := hdeg f (List.mem_cons_self ..)
    have hrest_monic : ∀ g ∈ rest, g.Monic := fun g hg => hmonic g (List.mem_cons_of_mem f hg)
    have hrest_deg : ∀ g ∈ rest, 1 ≤ g.natDegree := fun g hg => hdeg g (List.mem_cons_of_mem f hg)
    obtain ⟨P₁, Q₁, hP₁, hQ₁, hSNF₁⟩ := charmatrix_companionMat_snf hf_deg hf_monic rfl
    obtain ⟨P₂, Q₂, hP₂, hQ₂, hSNF₂⟩ := ih hrest_monic hrest_deg
    let d := f.natDegree
    let M := (rest.map Polynomial.natDegree).sum
    let r := rest.length
    have hrM : r ≤ M := length_le_sum_natDegree rest hrest_deg
    let e : Fin d ⊕ Fin M ≃ Fin ((f :: rest).map Polynomial.natDegree).sum :=
      finSumFinEquiv (m := d) (n := M)
    let P_blk : Matrix (Fin ((f :: rest).map Polynomial.natDegree).sum)
        (Fin ((f :: rest).map Polynomial.natDegree).sum) (Polynomial F) :=
      (Matrix.fromBlocks P₁ 0 0 P₂).submatrix e.symm e.symm
    let Q_blk : Matrix (Fin ((f :: rest).map Polynomial.natDegree).sum)
        (Fin ((f :: rest).map Polynomial.natDegree).sum) (Polynomial F) :=
      (Matrix.fromBlocks Q₁ 0 0 Q₂).submatrix e.symm e.symm
    have hP_blk : IsUnit P_blk.det := by
      have hdet : P_blk.det = P₁.det * P₂.det := by
        simp only [P_blk, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]
      rw [hdet]
      exact hP₁.mul hP₂
    have hQ_blk : IsUnit Q_blk.det := by
      have hdet : Q_blk.det = Q₁.det * Q₂.det := by
        simp only [Q_blk, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]
      rw [hdet]
      exact hQ₁.mul hQ₂
    let w : Fin ((f :: rest).map Polynomial.natDegree).sum → Polynomial F := fun i =>
      if hi : i.val < d then
        if i.val = d - 1 then f else 1
      else
        if h2 : i.val - d < M - r then 1
        else rest[i.val - d - (M - r)]'(by
          have hlt : i.val < d + M := i.isLt
          omega)
    have hblk_eq : P_blk * Matrix.charmatrix (companionBlockDiag (f :: rest)) * Q_blk =
        Matrix.diagonal w := by
      have hcb := companionBlockDiag_cons_eq_fromBlocks f rest
      have hcm : Matrix.charmatrix (companionBlockDiag (f :: rest)) =
          (Matrix.fromBlocks (Matrix.charmatrix (companionMat f.natDegree f)) 0 0
            (Matrix.charmatrix (companionBlockDiag rest))).submatrix e.symm e.symm := by
        rw [hcb]
        have hreindex := Matrix.charmatrix_reindex
          (M := Matrix.fromBlocks (companionMat f.natDegree f) 0 0 (companionBlockDiag rest)) e
        rw [Matrix.charmatrix_fromBlocks, Matrix.map_zero Polynomial.C (map_zero _), neg_zero,
          Matrix.map_zero Polynomial.C (map_zero _), neg_zero] at hreindex
        exact hreindex
      rw [hcm]
      have hprod : P_blk *
          (Matrix.fromBlocks (Matrix.charmatrix (companionMat f.natDegree f)) 0 0
            (Matrix.charmatrix (companionBlockDiag rest))).submatrix e.symm e.symm *
          Q_blk =
          (Matrix.fromBlocks
            (P₁ * Matrix.charmatrix (companionMat f.natDegree f) * Q₁) 0 0
            (P₂ * Matrix.charmatrix (companionBlockDiag rest) * Q₂)).submatrix
            e.symm e.symm := by
        dsimp only [P_blk, Q_blk]
        rw [← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective,
          ← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective,
          Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [hprod, hSNF₁, hSNF₂]
      refine Matrix.ext fun i j => ?_
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq]
        by_cases hi : i.val < d
        · have his : e.symm i = Sum.inl ⟨i.val, hi⟩ := by
            apply e.injective
            rw [e.apply_symm_apply]
            ext
            exact (finSumFinEquiv_apply_left (⟨i.val, hi⟩ : Fin d) (n := M) |>
              congrArg Fin.val).symm
          simp only [his, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq, w, hi, ↓reduceDIte]
          rfl
        · have his : e.symm i = Sum.inr ⟨i.val - d, by
              have hlt : i.val < d + M := i.isLt
              omega⟩ := by
            apply e.injective
            rw [e.apply_symm_apply]
            ext
            have hval : (finSumFinEquiv (m := d) (n := M)
                (Sum.inr ⟨i.val - d, by have hlt : i.val < d + M := i.isLt; omega⟩)).val =
                d + (i.val - d) := by
              simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
            change i.val = (finSumFinEquiv (m := d) (n := M)
              (Sum.inr ⟨i.val - d, by have hlt : i.val < d + M := i.isLt; omega⟩)).val
            rw [hval]
            omega
          simp only [his, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq, w, hi, ↓reduceDIte]
          rfl
      · simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ hij]
        have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
        cases h1 : e.symm i with
        | inl a =>
          cases h2 : e.symm j with
          | inl b =>
            have hab : a ≠ b := fun h => hne (by rw [h1, h2, h])
            simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_ne _ hab]
          | inr b => simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        | inr a =>
          cases h2 : e.symm j with
          | inl b => simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          | inr b =>
            have hab : a ≠ b := fun h => hne (by rw [h1, h2, h])
            simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_ne _ hab]
    let σ : Equiv.Perm (Fin ((f :: rest).map Polynomial.natDegree).sum) :=
      cyclicShiftPerm (d - 1) (d - 1 + (M - r)) (by omega) (by
        change d - 1 + (M - r) < d + M; omega)
    let E_l : Matrix (Fin ((f :: rest).map Polynomial.natDegree).sum)
        (Fin ((f :: rest).map Polynomial.natDegree).sum) (Polynomial F) :=
      (1 : Matrix _ _ (Polynomial F)).submatrix σ id
    let E_r : Matrix (Fin ((f :: rest).map Polynomial.natDegree).sum)
        (Fin ((f :: rest).map Polynomial.natDegree).sum) (Polynomial F) :=
      (1 : Matrix _ _ (Polynomial F)).submatrix id σ
    refine ⟨E_l * P_blk, Q_blk * E_r, isUnit_det_mul (det_permMatrix_isUnit σ) hP_blk,
      isUnit_det_mul hQ_blk (det_permMatrix'_isUnit σ), ?_⟩
    have hassoc : (E_l * P_blk) * Matrix.charmatrix (companionBlockDiag (f :: rest)) *
        (Q_blk * E_r) = E_l * Matrix.diagonal w * E_r := by
      rw [← hblk_eq]
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    refine Matrix.ext fun i j => ?_
    rw [mul_permMatrix_apply, permMatrix_mul_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      have hlen : ((f :: rest).map Polynomial.natDegree).sum - (f :: rest).length =
          d - 1 + (M - r) := by
        simp only [List.map_cons, List.sum_cons, List.length_cons, d, M, r]
        omega
      have hilt : i.val < d + M := i.isLt
      by_cases h1 : i.val < d - 1
      · have hσ : (σ i).val = i.val := by
          change (if _ : i.val < d - 1 then i else _).val = i.val
          simp only [h1, ↓reduceDIte]
        have hlt_len : i.val < ((f :: rest).map Polynomial.natDegree).sum - (f :: rest).length := by
          omega
        have hlt_d : (σ i).val < d := by omega
        have hne_d : (σ i).val ≠ d - 1 := by omega
        simp only [w, hlt_d, hne_d, hlt_len, ↓reduceDIte, ↓reduceIte]
      · by_cases h2 : i.val < d - 1 + (M - r)
        · have hσ : (σ i).val = i.val + 1 := by
            change (if _ : i.val < d - 1 then i else if _ : i.val < d - 1 + (M - r) then
              ⟨i.val + 1, _⟩ else _).val = i.val + 1
            simp only [h1, h2, ↓reduceDIte]
          have hlt_len : i.val < ((f :: rest).map Polynomial.natDegree).sum - (f :: rest).length :=
            by omega
          have hge_d : ¬ (σ i).val < d := by omega
          have hlt_mr : (σ i).val - d < M - r := by omega
          simp only [w, hge_d, hlt_mr, hlt_len, ↓reduceDIte]
        · by_cases h3 : i.val = d - 1 + (M - r)
          · have hσ : (σ i).val = d - 1 := by
              change (if _ : i.val < d - 1 then i else if _ : i.val < d - 1 + (M - r) then
                ⟨i.val + 1, _⟩ else if _ : i.val = d - 1 + (M - r) then ⟨d - 1, _⟩ else i).val =
                d - 1
              simp only [h1, h2, ↓reduceDIte]
              simp only [h3, ↓reduceDIte]
            have hge_len : ¬ i.val <
                ((f :: rest).map Polynomial.natDegree).sum - (f :: rest).length := by omega
            have hlt_d : d - 1 < d := by omega
            have hzero : i.val - (((f :: rest).map Polynomial.natDegree).sum - (f :: rest).length) =
                0 := by omega
            simp only [w, hσ, hlt_d, hge_len, hzero, ↓reduceDIte, ↓reduceIte,
              List.getElem_cons_zero]
          · have hσ : (σ i).val = i.val := by
              change (if _ : i.val < d - 1 then i else if _ : i.val < d - 1 + (M - r) then
                ⟨i.val + 1, _⟩ else if _ : i.val = d - 1 + (M - r) then ⟨d - 1, _⟩ else i).val =
                i.val
              simp only [h1, h2, h3, ↓reduceDIte]
            have hge_len : ¬ i.val <
                ((f :: rest).map Polynomial.natDegree).sum - (f :: rest).length := by omega
            have hge_d : ¬ (σ i).val < d := by omega
            have hge_mr : ¬ (σ i).val - d < M - r := by omega
            have hpos : i.val - (((f :: rest).map Polynomial.natDegree).sum - (f :: rest).length) =
                ((σ i).val - d - (M - r)) + 1 := by omega
            simp only [w, hge_d, hge_mr, hge_len, hpos, ↓reduceDIte, List.getElem_cons_succ]
    · have hσne : σ i ≠ σ j := fun h => hij (σ.injective h)
      simp only [Matrix.diagonal_apply_ne _ hσne, Matrix.diagonal_apply_ne _ hij]

private lemma isChain_dvd_getElem {R : Type*} [CommRing R] {fs : List R}
    (hchain : fs.IsChain (· ∣ ·)) {i j : ℕ} (hij : i ≤ j) (hj : j < fs.length) :
    fs[i]'(Nat.lt_of_le_of_lt hij hj) ∣ fs[j]'hj := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.le_zero.mp hij
    subst hi
    exact dvd_refl _
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst heq
      exact dvd_refl _
    · have hle : i ≤ j := by omega
      have h1 := ih hle (Nat.lt_of_succ_lt hj)
      have h2 : fs[j]'(Nat.lt_of_succ_lt hj) ∣ fs[j + 1]'hj :=
        (List.isChain_iff_getElem.mp hchain) j hj
      exact dvd_trans h1 h2

private lemma charmatrix_companionBlockDiag_submatrix_snf {F : Type u} [Field F] {n : ℕ}
    (fs : List (Polynomial F)) (hmonic : ∀ f ∈ fs, f.Monic)
    (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) (hsum : (fs.map Polynomial.natDegree).sum = n) :
    ∃ (P Q : Matrix (Fin n) (Fin n) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix
        ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm)) * Q =
        Matrix.diagonal fun i : Fin n =>
          if h : i.val < n - fs.length then (1 : Polynomial F)
          else fs[i.val - (n - fs.length)]'(by
            have hle := length_le_sum_natDegree fs hdeg
            have := i.isLt
            omega) := by
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hSNF₁⟩ := charmatrix_companionBlockDiag_snf fs hmonic hdeg
  let e : Fin (fs.map Polynomial.natDegree).sum ≃ Fin n := finCongr hsum
  let P₁' := P₁.submatrix e.symm e.symm
  let Q₁' := Q₁.submatrix e.symm e.symm
  refine ⟨P₁', Q₁', by rw [Matrix.det_submatrix_equiv_self]; exact hP₁,
    by rw [Matrix.det_submatrix_equiv_self]; exact hQ₁, ?_⟩
  have hcm_sub : Matrix.charmatrix
      ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm)) =
      (Matrix.charmatrix (companionBlockDiag fs)).submatrix e.symm e.symm := by
    have h := Matrix.charmatrix_reindex e (M := companionBlockDiag fs)
    simpa only [Matrix.reindex_apply, e, finCongr_symm] using h
  rw [hcm_sub]
  have hmul : P₁' * (Matrix.charmatrix (companionBlockDiag fs)).submatrix e.symm e.symm *
      Q₁' = (P₁ * Matrix.charmatrix (companionBlockDiag fs) * Q₁).submatrix
        e.symm e.symm := by
    simp only [P₁', Q₁', ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm]
  rw [hmul, hSNF₁]
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq]
    have hval : (e.symm i).val = i.val := rfl
    simp only [hval, hsum]
  · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ hne,
      Matrix.diagonal_apply_ne _ hij]

private lemma isRCFList_charmatrix_snf {F : Type u} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} {fs : List (Polynomial F)} (hrcf : IsRCFList A fs) :
    ∃ (P Q : Matrix (Fin n) (Fin n) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix A * Q = smithDiagMat n n (fun i : Fin (min n n) =>
        if h : i.val < n - fs.length then (1 : Polynomial F)
        else fs[i.val - (n - fs.length)]'(by
          rcases hrcf with ⟨_, hdeg, hsum, _, _⟩
          have hle := length_le_sum_natDegree fs hdeg
          have := i.isLt
          omega)) ∧
      ∀ i j : Fin (min n n), i ≤ j →
        (if h : i.val < n - fs.length then (1 : Polynomial F)
        else fs[i.val - (n - fs.length)]'(by
          rcases hrcf with ⟨_, hdeg, hsum, _, _⟩
          have hle := length_le_sum_natDegree fs hdeg
          have := i.isLt
          omega)) ∣
        (if h : j.val < n - fs.length then (1 : Polynomial F)
        else fs[j.val - (n - fs.length)]'(by
          rcases hrcf with ⟨_, hdeg, hsum, _, _⟩
          have hle := length_le_sum_natDegree fs hdeg
          have := j.isLt
          omega)) := by
  rcases hrcf with ⟨hmonic, hdeg, hsum, hchain, hsim⟩
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hPAQ₀⟩ := (isMatrixSimilar_iff_charmatrix_equiv _ _).mp hsim
  obtain ⟨P₁', Q₁', hP₁', hQ₁', hSNF₁'⟩ :=
    charmatrix_companionBlockDiag_submatrix_snf fs hmonic hdeg hsum
  refine ⟨P₁' * P₀, Q₀ * Q₁', isUnit_det_mul hP₁' hP₀, isUnit_det_mul hQ₀ hQ₁', ?_, ?_⟩
  · have hassoc : (P₁' * P₀) * Matrix.charmatrix A * (Q₀ * Q₁') =
        P₁' * (P₀ * Matrix.charmatrix A * Q₀) * Q₁' := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hPAQ₀, hSNF₁']
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, smithDiagMat, Matrix.of_apply, ↓reduceDIte]
    · have hvne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [Matrix.diagonal_apply_ne _ hij, smithDiagMat, Matrix.of_apply, hvne, ↓reduceDIte]
  · intro i j hij
    by_cases hi : i.val < n - fs.length
    · simp only [hi, ↓reduceDIte, one_dvd]
    · have hj : ¬ j.val < n - fs.length := by
        have : i.val ≤ j.val := hij
        omega
      simp only [hi, hj, ↓reduceDIte]
      apply isChain_dvd_getElem hchain
      have : i.val ≤ j.val := hij
      omega

/-- G. Frobenius's (1878/1879) existence and uniqueness of the rational canonical form over every
field `F` (including `n = 0` with unique `fs = []`). -/
theorem existsUnique_rcfList (F : Type u) [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    ∃! fs : List (Polynomial F), IsRCFList A fs := by
  obtain ⟨P, Q, s, hP, hQ, hPAQ, hdvd⟩ := exists_smithNormalForm (Matrix.charmatrix A)
  let s' : Fin n → Polynomial F := fun i => s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
  have hprod_assoc : Associated (∏ i : Fin n, s' i) A.charpoly :=
    associated_prod_snf_det hP hQ hPAQ
  have hs_ne : ∀ i : Fin n, s' i ≠ 0 := by
    intro i hi
    have h0 : (∏ j : Fin n, s' j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [h0] at hprod_assoc
    exact (Matrix.charpoly_monic A).ne_zero ((associated_zero_iff_eq_zero _).mp hprod_assoc.symm)
  let d' : Fin n → Polynomial F := fun i => Polynomial.C (s' i).leadingCoeff⁻¹ * s' i
  have hd'_monic : ∀ i : Fin n, (d' i).Monic := by
    intro i
    have hlc : (s' i).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hs_ne i)
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hd'_assoc : ∀ i : Fin n, Associated (s' i) (d' i) := by
    intro i
    have hlc : (s' i).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hs_ne i)
    have hu : IsUnit (Polynomial.C (s' i).leadingCoeff⁻¹) :=
      Polynomial.isUnit_C.mpr (inv_ne_zero hlc).isUnit
    obtain ⟨u, hu'⟩ := hu
    exact ⟨u, by rw [hu', mul_comm]⟩
  have hd'_dvd : ∀ i j : Fin n, i ≤ j → d' i ∣ d' j := by
    intro i j hij
    have h1 := hdvd ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
      ⟨j.val, Nat.lt_min.mpr ⟨j.isLt, j.isLt⟩⟩ hij
    exact (hd'_assoc i).symm.dvd.trans (h1.trans (hd'_assoc j).dvd)
  have hprod_d' : (∏ i : Fin n, d' i) = A.charpoly := by
    have hmon : (∏ i : Fin n, d' i).Monic := Polynomial.monic_prod_of_monic _ _ fun i _ =>
      hd'_monic i
    have hass_prod : ∀ s : Finset (Fin n), Associated (∏ i ∈ s, d' i) (∏ i ∈ s, s' i) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp only [Finset.prod_empty, Associated.refl]
      | cons a s ha ih =>
        simp only [Finset.prod_cons]
        exact (hd'_assoc a).symm.mul_mul ih
    have hass : Associated (∏ i : Fin n, d' i) A.charpoly :=
      (hass_prod Finset.univ).trans hprod_assoc
    exact eq_of_associated_of_monic hass hmon (Matrix.charpoly_monic A)
  have hsum_d' : ∑ i : Fin n, (d' i).natDegree = n := by
    have h := congrArg Polynomial.natDegree hprod_d'
    rw [Polynomial.natDegree_prod _ _ (fun i _ => (hd'_monic i).ne_zero),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
    exact h
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (d' i).natDegree = 0
  set k₀ := S₀.card
  have hk₀_le : k₀ ≤ n := by
    calc k₀ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := Finset.card_fin n
  have hS₀_down : ∀ {i j : Fin n}, i ≤ j → j ∈ S₀ → i ∈ S₀ := by
    intro i j hij hj
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hj1 : d' j = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hd'_monic j) hj
    have hd1 : d' i ∣ 1 := hj1 ▸ hd'_dvd i j hij
    exact Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd1)
  have hS₀_iff : ∀ i : Fin n, i ∈ S₀ ↔ i.val < k₀ := by
    let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k₀
    have hT_card : T.card = k₀ := by
      let emb : Fin k₀ → Fin n := fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk₀_le⟩
      have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (congrArg (Fin.val (n := n)) h)
      have hbij : T = Finset.univ.image emb := by
        ext i
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
        · rintro ⟨j, hj⟩; rw [← hj]; exact j.isLt
      rw [hbij, Finset.card_image_of_injective Finset.univ hemb_inj, Finset.card_fin]
    have hsub : S₀ ⊆ T := by
      intro i hi
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      push Not at hge
      let L : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.val ≤ i.val
      have hL_sub : L ⊆ S₀ := fun j hj => hS₀_down
        (Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hj).right) hi
      have hL_card : L.card = i.val + 1 := by
        let emb : Fin (i.val + 1) → Fin n := fun j => ⟨j.val, by omega⟩
        have hemb_inj : Function.Injective emb := fun a b h =>
          Fin.ext (congrArg (Fin.val (n := n)) h)
        have hbij : L = Finset.univ.image emb := by
          ext j
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
          constructor
          · intro hj; exact ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, rfl⟩
          · rintro ⟨a, ha⟩; rw [← ha]; exact Nat.le_of_lt_succ a.isLt
        rw [hbij, Finset.card_image_of_injective Finset.univ hemb_inj, Finset.card_fin]
      have hle := Finset.card_le_card hL_sub
      rw [hL_card] at hle
      omega
    have heq : S₀ = T := Finset.eq_of_subset_of_card_le hsub (by rw [hT_card])
    intro i
    rw [heq]
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  let fs : List (Polynomial F) := List.ofFn fun j : Fin (n - k₀) => d' ⟨k₀ + j.val, by omega⟩
  have hfs_len : fs.length = n - k₀ := List.length_ofFn
  have hfs_monic : ∀ f ∈ fs, f.Monic := by
    intro f hf
    rw [List.mem_ofFn] at hf
    rcases hf with ⟨j, rfl⟩
    exact hd'_monic _
  have hfs_deg : ∀ f ∈ fs, 1 ≤ f.natDegree := by
    intro f hf
    rw [List.mem_ofFn] at hf
    rcases hf with ⟨j, rfl⟩
    by_contra h0
    have hdeg0 : (d' ⟨k₀ + j.val, by omega⟩).natDegree = 0 := by omega
    have hmem : (⟨k₀ + j.val, by omega⟩ : Fin n) ∈ S₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg0⟩
    have hlt := (hS₀_iff _).mp hmem
    dsimp only at hlt
    omega
  have hfs_sum : (fs.map Polynomial.natDegree).sum = n := by
    rw [← hsum_d']
    have hmap : fs.map Polynomial.natDegree =
        List.ofFn fun j : Fin (n - k₀) => (d' ⟨k₀ + j.val, by omega⟩).natDegree := by
      simp only [fs, List.map_ofFn, Function.comp_def]
    rw [hmap, List.sum_ofFn]
    have hpart : ∑ i : Fin n, (d' i).natDegree =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k₀ ≤ i.val), (d' i).natDegree := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have hlt : i.val < k₀ := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        exact hi
      exact (Finset.mem_filter.mp ((hS₀_iff i).mpr hlt)).right
    rw [hpart]
    refine Finset.sum_bij (fun (j : Fin (n - k₀)) _ => (⟨k₀ + j.val, by omega⟩ : Fin n))
      ?_ ?_ ?_ ?_
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by have := congrArg (Fin.val (n := n)) h; dsimp only at this; omega)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val - k₀, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro j _; rfl
  have hfs_chain : fs.IsChain (· ∣ ·) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [fs, List.getElem_ofFn]
    apply hd'_dvd
    change k₀ + i ≤ k₀ + (i + 1)
    omega
  have hPAQ_d' : ∃ (P₁ : Matrix (Fin n) (Fin n) (Polynomial F)),
      IsUnit P₁.det ∧ P₁ * Matrix.charmatrix A * Q = Matrix.diagonal d' := by
    let D : Matrix (Fin n) (Fin n) (Polynomial F) :=
      Matrix.diagonal fun i => Polynomial.C (s' i).leadingCoeff⁻¹
    have hD : IsUnit D.det := by
      rw [Matrix.det_diagonal]
      refine isUnit_iff_exists_inv.mpr ⟨∏ i : Fin n, Polynomial.C (s' i).leadingCoeff, ?_⟩
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (hs_ne i)), map_one]
    refine ⟨D * P, isUnit_det_mul hD hP, ?_⟩
    have hassoc : (D * P) * Matrix.charmatrix A * Q = D * (P * Matrix.charmatrix A * Q) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hPAQ]
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.diagonal_mul, smithDiagMat, Matrix.of_apply, ↓reduceDIte,
        Matrix.diagonal_apply_eq, d', s']
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [D, Matrix.diagonal_mul, smithDiagMat, Matrix.of_apply, hne, ↓reduceDIte,
        mul_zero, Matrix.diagonal_apply_ne _ hij]
  have hsim : IsMatrixSimilar A
      ((companionBlockDiag fs).submatrix (finCongr hfs_sum.symm)
        (finCongr hfs_sum.symm)) := by
    rw [isMatrixSimilar_iff_charmatrix_equiv]
    obtain ⟨P₁, hP₁, h1⟩ := hPAQ_d'
    obtain ⟨P₂', Q₂', hP₂', hQ₂', h2⟩ :=
      charmatrix_companionBlockDiag_submatrix_snf fs hfs_monic hfs_deg hfs_sum
    have h2' : P₂' * Matrix.charmatrix
        ((companionBlockDiag fs).submatrix (finCongr hfs_sum.symm)
          (finCongr hfs_sum.symm)) * Q₂' = Matrix.diagonal d' := by
      rw [h2]
      refine Matrix.ext fun i j => ?_
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        have hsub : n - fs.length = k₀ := by omega
        simp only [hsub]
        split_ifs with hi
        · exact (Polynomial.eq_one_of_monic_natDegree_zero (hd'_monic i)
            (Finset.mem_filter.mp ((hS₀_iff i).mpr hi)).right).symm
        · have hget : fs[i.val - k₀]'(by omega) = d' ⟨k₀ + (i.val - k₀), by omega⟩ := by
            simp only [fs, List.getElem_ofFn]
          rw [hget]
          congr 1
          exact Fin.ext (by change k₀ + (i.val - k₀) = i.val; omega)
      · simp only [Matrix.diagonal_apply_ne _ hij]
    obtain ⟨P₂i, hP₂i, hP₂iL, _⟩ := exists_inv_of_isUnit_det hP₂'
    obtain ⟨Q₂i, hQ₂i, _, hQ₂iR⟩ := exists_inv_of_isUnit_det hQ₂'
    refine ⟨P₂i * P₁, Q * Q₂i, isUnit_det_mul hP₂i hP₁, isUnit_det_mul hQ hQ₂i, ?_⟩
    calc (P₂i * P₁) * Matrix.charmatrix A * (Q * Q₂i)
        = P₂i * (P₁ * Matrix.charmatrix A * Q) * Q₂i := by simp only [Matrix.mul_assoc]
      _ = P₂i * Matrix.diagonal d' * Q₂i := by rw [h1]
      _ = P₂i * (P₂' * Matrix.charmatrix ((companionBlockDiag fs).submatrix
            (finCongr hfs_sum.symm) (finCongr hfs_sum.symm)) * Q₂') * Q₂i := by rw [h2']
      _ = (P₂i * P₂') * Matrix.charmatrix ((companionBlockDiag fs).submatrix
            (finCongr hfs_sum.symm) (finCongr hfs_sum.symm)) * (Q₂' * Q₂i) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.charmatrix ((companionBlockDiag fs).submatrix
            (finCongr hfs_sum.symm) (finCongr hfs_sum.symm)) := by
          rw [hP₂iL, hQ₂iR, Matrix.one_mul, Matrix.mul_one]
  refine ⟨fs, ⟨hfs_monic, hfs_deg, hfs_sum, hfs_chain, hsim⟩, ?_⟩
  intro gs hgs
  obtain ⟨Pa, Qa, hPa, hQa, hSNFa, hdvda⟩ := isRCFList_charmatrix_snf hgs
  obtain ⟨Pb, Qb, hPb, hQb, hSNFb, hdvdb⟩ :=
    isRCFList_charmatrix_snf ⟨hfs_monic, hfs_deg, hfs_sum, hfs_chain, hsim⟩
  have hassoc := smithNormalForm_associated_unique hPa hQa hSNFa hdvda hPb hQb hSNFb hdvdb
  rcases hgs with ⟨hgs_monic, hgs_deg, hgs_sum, _, _⟩
  have hlen_le_g : gs.length ≤ n := by
    have := length_le_sum_natDegree gs hgs_deg; omega
  have hlen_le_f : fs.length ≤ n := by
    have := length_le_sum_natDegree fs hfs_deg; omega
  have hdiag_eq : ∀ i : Fin n,
      (if h : i.val < n - gs.length then (1 : Polynomial F)
       else gs[i.val - (n - gs.length)]'(by have := i.isLt; omega)) =
      (if h : i.val < n - fs.length then (1 : Polynomial F)
       else fs[i.val - (n - fs.length)]'(by have := i.isLt; omega)) := by
    intro i
    have hi := hassoc ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
    have hm1 : (if h : i.val < n - gs.length then (1 : Polynomial F)
        else gs[i.val - (n - gs.length)]'(by have := i.isLt; omega)).Monic := by
      split_ifs with h
      · exact Polynomial.monic_one
      · exact hgs_monic _ (List.getElem_mem _)
    have hm2 : (if h : i.val < n - fs.length then (1 : Polynomial F)
        else fs[i.val - (n - fs.length)]'(by have := i.isLt; omega)).Monic := by
      split_ifs with h
      · exact Polynomial.monic_one
      · exact hfs_monic _ (List.getElem_mem _)
    exact eq_of_associated_of_monic hi hm1 hm2
  have hlen_eq : gs.length = fs.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi : n - fs.length < n := by omega
      have h := hdiag_eq ⟨n - fs.length, hi⟩
      have h1 : n - fs.length < n - gs.length := by omega
      have h2 : ¬ n - fs.length < n - fs.length := lt_irrefl _
      simp only [h1, h2, ↓reduceDIte] at h
      have hdeg1 := hfs_deg _ (List.getElem_mem
        (by omega : n - fs.length - (n - fs.length) < fs.length))
      rw [← h, Polynomial.natDegree_one] at hdeg1
      omega
    · have hi : n - gs.length < n := by omega
      have h := hdiag_eq ⟨n - gs.length, hi⟩
      have h1 : ¬ n - gs.length < n - gs.length := lt_irrefl _
      have h2 : n - gs.length < n - fs.length := by omega
      simp only [h1, h2, ↓reduceDIte] at h
      have hdeg1 := hgs_deg _ (List.getElem_mem
        (by omega : n - gs.length - (n - gs.length) < gs.length))
      rw [h, Polynomial.natDegree_one] at hdeg1
      omega
  refine List.ext_getElem hlen_eq fun k hkg hkf => ?_
  have hi : n - gs.length + k < n := by omega
  have h := hdiag_eq ⟨n - gs.length + k, hi⟩
  have h1 : ¬ n - gs.length + k < n - gs.length := by omega
  have h2 : ¬ n - gs.length + k < n - fs.length := by omega
  simp only [h1, h2, ↓reduceDIte] at h
  convert h using 2 <;> omega

/-- Canonical list of non-unit monic Frobenius invariant factors of `A` over `F`. -/
@[expose] noncomputable def invariantFactors (F : Type u) [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : List (Polynomial F) :=
  (existsUnique_rcfList F A).choose

private def blockEquiv {F : Type u} [CommRing F] :
    (fs : List (Polynomial F)) →
      ((k : Fin fs.length) × Fin (fs[k.val]'(k.isLt)).natDegree) ≃
        Fin (fs.map Polynomial.natDegree).sum
  | [] =>
    { toFun := fun p => Fin.elim0 p.fst
      invFun := fun i => Fin.elim0 i
      left_inv := fun p => Fin.elim0 p.fst
      right_inv := fun i => Fin.elim0 i }
  | f :: rest =>
    let e : Fin f.natDegree ⊕ Fin (rest.map Polynomial.natDegree).sum ≃
        Fin ((f :: rest).map Polynomial.natDegree).sum :=
      finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)
    let toF : ((k : Fin (f :: rest).length) × Fin ((f :: rest)[k.val]'(k.isLt)).natDegree) →
        Fin ((f :: rest).map Polynomial.natDegree).sum := fun ⟨k, i⟩ =>
      Fin.cases
        (motive := fun x : Fin (f :: rest).length =>
          Fin ((f :: rest)[x.val]'(x.isLt)).natDegree →
            Fin ((f :: rest).map Polynomial.natDegree).sum)
        (fun i => e (Sum.inl i))
        (fun k' i => e (Sum.inr (blockEquiv rest ⟨k', i⟩)))
        k i
    { toFun := toF
      invFun := fun idx =>
        match e.symm idx with
        | Sum.inl i => ⟨0, i⟩
        | Sum.inr j =>
          let p := (blockEquiv rest).symm j
          ⟨p.fst.succ, p.snd⟩
      left_inv := fun ⟨k, i⟩ => by
        cases k using Fin.cases with
        | zero =>
          change (match e.symm (e (Sum.inl i)) with
            | Sum.inl i => (⟨0, i⟩ : (k : Fin (f :: rest).length) ×
                Fin ((f :: rest)[k.val]'(k.isLt)).natDegree)
            | Sum.inr j => ⟨((blockEquiv rest).symm j).fst.succ,
                ((blockEquiv rest).symm j).snd⟩) = ⟨0, i⟩
          rw [e.symm_apply_apply]
        | succ k' =>
          change (match e.symm (e (Sum.inr (blockEquiv rest ⟨k', i⟩))) with
            | Sum.inl i => (⟨0, i⟩ : (k : Fin (f :: rest).length) ×
                Fin ((f :: rest)[k.val]'(k.isLt)).natDegree)
            | Sum.inr j => ⟨((blockEquiv rest).symm j).fst.succ,
                ((blockEquiv rest).symm j).snd⟩) = ⟨k'.succ, i⟩
          rw [e.symm_apply_apply]
          exact congrArg
            (fun p : (m : Fin rest.length) × Fin (rest[m.val]'(m.isLt)).natDegree =>
              (⟨p.fst.succ, p.snd⟩ : (k : Fin (f :: rest).length) ×
                Fin ((f :: rest)[k.val]'(k.isLt)).natDegree))
            ((blockEquiv rest).symm_apply_apply ⟨k', i⟩)
      right_inv := fun idx => by
        dsimp only
        cases h : e.symm idx with
        | inl i =>
          change e (Sum.inl i) = idx
          rw [← h, e.apply_symm_apply]
        | inr j =>
          change e (Sum.inr (blockEquiv rest ⟨((blockEquiv rest).symm j).fst,
            ((blockEquiv rest).symm j).snd⟩)) = idx
          have hinv : blockEquiv rest ⟨((blockEquiv rest).symm j).fst,
              ((blockEquiv rest).symm j).snd⟩ = j := (blockEquiv rest).apply_symm_apply j
          rw [hinv, ← h, e.apply_symm_apply] }

private lemma companionBlockDiag_apply_blockEquiv {F : Type u} [CommRing F]
    (fs : List (Polynomial F))
    (k₁ k₂ : Fin fs.length) (i : Fin (fs[k₁.val]'(k₁.isLt)).natDegree)
    (j : Fin (fs[k₂.val]'(k₂.isLt)).natDegree) :
    companionBlockDiag fs (blockEquiv fs ⟨k₁, i⟩) (blockEquiv fs ⟨k₂, j⟩) =
      if h : k₁ = k₂ then
        companionMat (fs[k₁.val]'(k₁.isLt)).natDegree (fs[k₁.val]'(k₁.isLt)) i (h ▸ j)
      else 0 := by
  induction fs with
  | nil => exact Fin.elim0 k₁
  | cons f rest ih =>
    rw [companionBlockDiag_cons_eq_fromBlocks]
    let e : Fin f.natDegree ⊕ Fin (rest.map Polynomial.natDegree).sum ≃
        Fin ((f :: rest).map Polynomial.natDegree).sum :=
      finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)
    cases k₁ using Fin.cases with
    | zero =>
      cases k₂ using Fin.cases with
      | zero =>
        change Matrix.fromBlocks _ 0 0 _ (e.symm (e (Sum.inl i))) (e.symm (e (Sum.inl j))) = _
        rw [e.symm_apply_apply, e.symm_apply_apply]
        simp only [↓reduceDIte]
        rfl
      | succ k₂' =>
        change Matrix.fromBlocks _ 0 0 _ (e.symm (e (Sum.inl i)))
          (e.symm (e (Sum.inr (blockEquiv rest ⟨k₂', j⟩)))) = _
        rw [e.symm_apply_apply, e.symm_apply_apply]
        have hne : (0 : Fin (rest.length + 1)) ≠ k₂'.succ := (Fin.succ_ne_zero k₂').symm
        simp only [hne, ↓reduceDIte]
        rfl
    | succ k₁' =>
      cases k₂ using Fin.cases with
      | zero =>
        change Matrix.fromBlocks _ 0 0 _
          (e.symm (e (Sum.inr (blockEquiv rest ⟨k₁', i⟩)))) (e.symm (e (Sum.inl j))) = _
        rw [e.symm_apply_apply, e.symm_apply_apply]
        have hne : k₁'.succ ≠ (0 : Fin (rest.length + 1)) := Fin.succ_ne_zero k₁'
        simp only [hne, ↓reduceDIte]
        rfl
      | succ k₂' =>
        change Matrix.fromBlocks _ 0 0 _
          (e.symm (e (Sum.inr (blockEquiv rest ⟨k₁', i⟩))))
          (e.symm (e (Sum.inr (blockEquiv rest ⟨k₂', j⟩)))) = _
        rw [e.symm_apply_apply, e.symm_apply_apply]
        rw [Matrix.fromBlocks_apply₂₂, ih k₁' k₂' i j]
        by_cases hk : k₁' = k₂'
        · subst hk
          simp only [↓reduceDIte]
          rfl
        · have hne : k₁'.succ ≠ k₂'.succ := fun h => hk (Fin.succ_inj.mp h)
          simp only [hk, hne, ↓reduceDIte]

private def blockVec {F : Type u} [CommRing F] (fs : List (Polynomial F))
    (k : Fin fs.length) (v : Fin (fs[k.val]'(k.isLt)).natDegree → F) :
    Fin (fs.map Polynomial.natDegree).sum → F := fun idx =>
  let p := (blockEquiv fs).symm idx
  if h : p.fst = k then v (h ▸ p.snd) else 0

private lemma blockVec_blockEquiv {F : Type u} [CommRing F] (fs : List (Polynomial F))
    (k l : Fin fs.length) (v : Fin (fs[k.val]'(k.isLt)).natDegree → F)
    (i : Fin (fs[l.val]'(l.isLt)).natDegree) :
    blockVec fs k v (blockEquiv fs ⟨l, i⟩) = if h : l = k then v (h ▸ i) else 0 :=
  congrArg (fun p : (m : Fin fs.length) × Fin (fs[m.val]'(m.isLt)).natDegree =>
    if h : p.fst = k then v (h ▸ p.snd) else 0) ((blockEquiv fs).symm_apply_apply ⟨l, i⟩)

private lemma companionBlockDiag_mulVec_blockVec {F : Type u} [CommRing F]
    (fs : List (Polynomial F))
    (k : Fin fs.length) (v : Fin (fs[k.val]'(k.isLt)).natDegree → F) :
    (companionBlockDiag fs).mulVec (blockVec fs k v) =
      blockVec fs k ((companionMat (fs[k.val]'(k.isLt)).natDegree
        (fs[k.val]'(k.isLt))).mulVec v) := by
  refine funext fun idx => ?_
  obtain ⟨⟨l, i⟩, rfl⟩ := (blockEquiv fs).surjective idx
  rw [blockVec_blockEquiv, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (blockEquiv fs)]
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · by_cases hlk : l = k
    · subst hlk
      simp only [↓reduceDIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [companionBlockDiag_apply_blockEquiv, blockVec_blockEquiv]
      simp only [↓reduceDIte]
    · simp only [hlk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [companionBlockDiag_apply_blockEquiv]
      simp only [hlk, ↓reduceDIte, zero_mul]
  · intro m _ hmk
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [blockVec_blockEquiv]
    simp only [hmk, ↓reduceDIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma aeval_companionBlockDiag_mulVec_blockVec {F : Type u} [CommRing F]
    (fs : List (Polynomial F))
    (p : Polynomial F) (k : Fin fs.length) (v : Fin (fs[k.val]'(k.isLt)).natDegree → F) :
    (Polynomial.aeval (companionBlockDiag fs) p).mulVec (blockVec fs k v) =
      blockVec fs k ((Polynomial.aeval
        (companionMat (fs[k.val]'(k.isLt)).natDegree (fs[k.val]'(k.isLt))) p).mulVec v) := by
  have hpow : ∀ m : ℕ, ((companionBlockDiag fs) ^ m).mulVec (blockVec fs k v) =
      blockVec fs k (((companionMat (fs[k.val]'(k.isLt)).natDegree
        (fs[k.val]'(k.isLt))) ^ m).mulVec v) := by
    intro m
    induction m with
    | zero => simp only [pow_zero, Matrix.one_mulVec]
    | succ m ih =>
      rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih,
        companionBlockDiag_mulVec_blockVec]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Matrix.add_mulVec, Matrix.add_mulVec, hp, hq]
    ext idx
    simp only [Pi.add_apply, blockVec]
    split_ifs
    · rfl
    · simp only [add_zero]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.one_mul, Matrix.smul_mulVec, Matrix.smul_mulVec, hpow m]
    ext idx
    simp only [Pi.smul_apply, blockVec]
    split_ifs
    · rfl
    · simp only [smul_zero]

private lemma charpoly_companionBlockDiag {F : Type u} [Field F]
    (fs : List (Polynomial F)) (hmonic : ∀ f ∈ fs, f.Monic)
    (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) :
    (companionBlockDiag fs).charpoly = fs.prod := by
  induction fs with
  | nil =>
    rw [List.prod_nil]
    exact @Matrix.charpoly_isEmpty _ _ _ _ _ Fin.isEmpty _
  | cons f rest ih =>
    let blk := Matrix.fromBlocks (companionMat f.natDegree f) 0 0 (companionBlockDiag rest)
    let e : Fin f.natDegree ⊕ Fin (rest.map Polynomial.natDegree).sum ≃
        Fin ((f :: rest).map Polynomial.natDegree).sum :=
      finSumFinEquiv (m := f.natDegree) (n := (rest.map Polynomial.natDegree).sum)
    have hcb : companionBlockDiag (f :: rest) = blk.submatrix e.symm e.symm :=
      companionBlockDiag_cons_eq_fromBlocks f rest
    have hcm : (blk.submatrix e.symm e.symm).charmatrix = blk.charmatrix.submatrix e.symm e.symm :=
      by simpa only [Matrix.reindex_apply] using Matrix.charmatrix_reindex e (M := blk)
    rw [hcb]
    change (blk.submatrix e.symm e.symm).charmatrix.det = (f :: rest).prod
    rw [hcm, Matrix.det_submatrix_equiv_self, Matrix.charmatrix_fromBlocks,
      Matrix.map_zero Polynomial.C (map_zero _), neg_zero,
      Matrix.map_zero Polynomial.C (map_zero _), neg_zero,
      Matrix.det_fromBlocks_zero₁₂, List.prod_cons]
    have h1 : (Matrix.charmatrix (companionMat f.natDegree f)).det = f :=
      (charpoly_and_minpoly_companionMat (hdeg f (List.mem_cons_self ..))
        (hmonic f (List.mem_cons_self ..)) rfl).left
    have h2 : (Matrix.charmatrix (companionBlockDiag rest)).det = rest.prod :=
      ih (fun g hg => hmonic g (List.mem_cons_of_mem f hg))
        (fun g hg => hdeg g (List.mem_cons_of_mem f hg))
    rw [h1, h2]

private lemma charpoly_eq_of_isMatrixSimilar {F : Type u} [CommRing F] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) F} (h : IsMatrixSimilar A B) :
    A.charpoly = B.charpoly := by
  rcases h with ⟨P, hP, hPA⟩
  obtain ⟨P', _, _, hPP'⟩ := exists_inv_of_isUnit_det hP
  have hcm : P.map Polynomial.C * Matrix.charmatrix A * P'.map Polynomial.C =
      Matrix.charmatrix B := by
    have h1 := (Matrix.charmatrix_mul_map_C_of_mul_eq_mul hPA.symm).symm
    rw [h1, Matrix.mul_assoc, ← Matrix.map_mul, hPP',
      Matrix.map_one Polynomial.C (map_zero _) (map_one _), Matrix.mul_one]
  have hdet := congrArg Matrix.det hcm
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Matrix.map_mul,
    hPP', Matrix.map_one Polynomial.C (map_zero _) (map_one _), Matrix.det_one, one_mul] at hdet
  exact hdet

private def conjAlgEquiv {F : Type u} [CommRing F] {n : ℕ}
    (P P' : Matrix (Fin n) (Fin n) F) (hP'P : P' * P = 1) (hPP' : P * P' = 1) :
    Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix (Fin n) (Fin n) F where
  toFun X := P * X * P'
  invFun Y := P' * Y * P
  left_inv X := by
    calc P' * (P * X * P') * P = (P' * P) * X * (P' * P) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hP'P, Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    calc P * (P' * Y * P) * P' = (P * P') * Y * (P * P') := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hPP', Matrix.one_mul, Matrix.mul_one]
  map_mul' X Y := by
    calc P * (X * Y) * P' = P * X * (P' * P) * Y * P' := by
          rw [hP'P, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (P * X * P') * (P * Y * P') := by simp only [Matrix.mul_assoc]
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by simp only [Matrix.mul_smul, Matrix.smul_mul]

private lemma minpoly_eq_of_isMatrixSimilar {F : Type u} [Field F] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) F} (h : IsMatrixSimilar A B) :
    minpoly F A = minpoly F B := by
  rcases h with ⟨P, hP, hPA⟩
  obtain ⟨P', _, hP'P, hPP'⟩ := exists_inv_of_isUnit_det hP
  let φ := conjAlgEquiv P P' hP'P hPP'
  have hφA : φ A = B := by
    change P * A * P' = B
    rw [hPA, Matrix.mul_assoc, hPP', Matrix.mul_one]
  rw [← hφA]
  exact (minpoly.algEquiv_eq φ A).symm

/-- Complete specification of `invariantFactors F A`: RCF validity, product `= A.charpoly`, and
last invariant factor `= minpoly F A` (for `1 ≤ n`). -/
theorem invariantFactors_spec (F : Type u) [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    IsRCFList A (invariantFactors F A) ∧
    (invariantFactors F A).prod = A.charpoly ∧
    (1 ≤ n → (invariantFactors F A).getLast? = some (minpoly F A)) := by
  have hrcf : IsRCFList A (invariantFactors F A) := (existsUnique_rcfList F A).choose_spec.left
  set fs := invariantFactors F A
  rcases hrcf with ⟨hmonic, hdeg, hsum, hchain, hsim⟩
  have hcp : fs.prod = A.charpoly := by
    rw [charpoly_eq_of_isMatrixSimilar hsim, ← charpoly_companionBlockDiag fs hmonic hdeg]
    have hcm : Matrix.charmatrix
        ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm)) =
        (Matrix.charmatrix (companionBlockDiag fs)).submatrix
          (finCongr hsum).symm (finCongr hsum).symm := by
      have h := Matrix.charmatrix_reindex (finCongr hsum) (M := companionBlockDiag fs)
      simpa only [Matrix.reindex_apply, finCongr_symm] using h
    change (Matrix.charmatrix _).det = (Matrix.charmatrix _).det
    rw [hcm, Matrix.det_submatrix_equiv_self]
  refine ⟨⟨hmonic, hdeg, hsum, hchain, hsim⟩, hcp, fun hn => ?_⟩
  have hne : fs ≠ [] := by
    intro h0
    rw [h0, List.map_nil, List.sum_nil] at hsum
    omega
  rw [List.getLast?_eq_some_getLast hne]
  congr 1
  symm
  set g := fs.getLast hne
  have hg_mem : g ∈ fs := List.getLast_mem hne
  have hg_monic : g.Monic := hmonic g hg_mem
  have hC_min : minpoly F (companionBlockDiag fs) = g := by
    symm
    apply minpoly.unique' F (companionBlockDiag fs) hg_monic
    · ext r c
      obtain ⟨⟨k, i⟩, rfl⟩ := (blockEquiv fs).surjective c
      have hv : (Polynomial.aeval (companionBlockDiag fs) g).mulVec
          (blockVec fs k (Pi.single i 1)) = 0 := by
        rw [aeval_companionBlockDiag_mulVec_blockVec]
        have hdvd : fs[k.val]'(k.isLt) ∣ g := by
          have hg_eq : g = fs[fs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
              Nat.zero_lt_one) := List.getLast_eq_getElem hne
          rw [hg_eq]
          exact isChain_dvd_getElem hchain (by omega) _
        rcases hdvd with ⟨q, hq⟩
        rw [hq, map_mul, aeval_companionMat_self (hdeg _ (List.getElem_mem k.isLt))
          (hmonic _ (List.getElem_mem k.isLt)) rfl, zero_mul, Matrix.zero_mulVec]
        ext idx
        simp only [blockVec, Pi.zero_apply, dite_eq_ite, ite_self]
      have hcol := congrFun hv r
      have hbv : blockVec fs k (Pi.single i (1 : F)) = Pi.single (blockEquiv fs ⟨k, i⟩) 1 := by
        ext idx
        obtain ⟨⟨l, j⟩, rfl⟩ := (blockEquiv fs).surjective idx
        rw [blockVec_blockEquiv]
        by_cases hlk : l = k
        · subst hlk
          simp only [↓reduceDIte, Pi.single_apply, (blockEquiv fs).injective.eq_iff,
            Sigma.mk.inj_iff, true_and, heq_eq_eq]
        · have hne' : blockEquiv fs ⟨l, j⟩ ≠ blockEquiv fs ⟨k, i⟩ := fun h =>
            hlk (congrArg Sigma.fst ((blockEquiv fs).injective h))
          simp only [hlk, ↓reduceDIte, Pi.single_apply, hne', ↓reduceIte]
      rw [hbv] at hcol
      simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, Matrix.zero_apply] using
        hcol
    · intro q hq
      by_cases hq0 : q = 0
      · exact Or.inl hq0
      · right
        intro haeval
        have hlast : fs.length - 1 < fs.length :=
          Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
        let k₀ : Fin fs.length := ⟨fs.length - 1, hlast⟩
        have hgk : fs[k₀.val]'(k₀.isLt) = g := (List.getLast_eq_getElem hne).symm
        have haeval_k : Polynomial.aeval
            (companionMat (fs[k₀.val]'(k₀.isLt)).natDegree (fs[k₀.val]'(k₀.isLt))) q = 0 := by
          ext i j
          have hv := aeval_companionBlockDiag_mulVec_blockVec fs q k₀ (Pi.single j 1)
          rw [haeval, Matrix.zero_mulVec] at hv
          have hi := congrFun hv (blockEquiv fs ⟨k₀, i⟩)
          rw [blockVec_blockEquiv] at hi
          simp only [↓reduceDIte, Pi.zero_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
          exact hi.symm
        have hdvd : minpoly F (companionMat (fs[k₀.val]'(k₀.isLt)).natDegree
            (fs[k₀.val]'(k₀.isLt))) ∣ q := minpoly.dvd F _ haeval_k
        rw [(charpoly_and_minpoly_companionMat (hdeg _ (List.getElem_mem k₀.isLt))
          (hmonic _ (List.getElem_mem k₀.isLt)) rfl).right, hgk] at hdvd
        have hle := Polynomial.degree_le_of_dvd hdvd hq0
        exact not_lt_of_ge hle hq
  rw [minpoly_eq_of_isMatrixSimilar hsim, ← hC_min]
  have hre : (companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm) =
      Matrix.reindexAlgEquiv F F (finCongr hsum) (companionBlockDiag fs) := rfl
  rw [hre]
  exact minpoly.algEquiv_eq (Matrix.reindexAlgEquiv F F (finCongr hsum)) _

/-- Frobenius matrix-similarity classification (`iff`): two matrices over `F` are similar iff they
have identical invariant-factor lists. -/
theorem isMatrixSimilar_iff_invariantFactors_eq (F : Type u) [Field F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) :
    IsMatrixSimilar A B ↔ invariantFactors F A = invariantFactors F B := by
  have hA := (invariantFactors_spec F A).left
  have hB := (invariantFactors_spec F B).left
  constructor
  · intro hsim
    rcases hA with ⟨hmonic, hdeg, hsum, hchain, hAsim⟩
    have hBrcf : IsRCFList B (invariantFactors F A) :=
      ⟨hmonic, hdeg, hsum, hchain, isMatrixSimilar_trans (isMatrixSimilar_symm hsim) hAsim⟩
    exact ((existsUnique_rcfList F B).unique hB hBrcf).symm
  · intro heq
    rcases hA with ⟨_, _, hsumA, _, hAsim⟩
    rcases hB with ⟨_, _, hsumB, _, hBsim⟩
    have hmat : ∀ (fs₁ fs₂ : List (Polynomial F))
        (hs₁ : (fs₁.map Polynomial.natDegree).sum = n)
        (hs₂ : (fs₂.map Polynomial.natDegree).sum = n),
        fs₁ = fs₂ →
        (companionBlockDiag fs₁).submatrix (finCongr hs₁.symm) (finCongr hs₁.symm) =
        (companionBlockDiag fs₂).submatrix (finCongr hs₂.symm) (finCongr hs₂.symm) := by
      rintro fs₁ _ hs₁ hs₂ rfl
      rfl
    rw [hmat _ _ hsumA hsumB heq] at hAsim
    exact isMatrixSimilar_trans hAsim (isMatrixSimilar_symm hBsim)

private lemma isMatrixSimilar_map {F : Type u} {K : Type v} [CommRing F] [CommRing K]
    (φ : F →+* K) {n : ℕ} {A B : Matrix (Fin n) (Fin n) F} (h : IsMatrixSimilar A B) :
    IsMatrixSimilar (A.map φ) (B.map φ) := by
  rcases h with ⟨P, hP, hPA⟩
  refine ⟨P.map φ, ?_, ?_⟩
  · have hd : (P.map φ).det = φ P.det := (RingHom.map_det φ P).symm
    rw [hd]; exact hP.map φ
  · rw [← Matrix.map_mul, ← Matrix.map_mul, hPA]

private lemma companionBlockDiag_map {F : Type u} {K : Type v} [Field F] [Field K]
    (φ : F →+* K) (fs : List (Polynomial F))
    (hsum : ((fs.map (Polynomial.map φ)).map Polynomial.natDegree).sum =
      (fs.map Polynomial.natDegree).sum) :
    (companionBlockDiag (fs.map (Polynomial.map φ))).submatrix
        (finCongr hsum.symm) (finCongr hsum.symm) =
      (companionBlockDiag fs).map φ := by
  induction fs with
  | nil =>
    ext i j
    exact Fin.elim0 i
  | cons f rest ih =>
    have hf_deg : (f.map φ).natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective φ.injective f
    have hrest_sum : ((rest.map (Polynomial.map φ)).map Polynomial.natDegree).sum =
        (rest.map Polynomial.natDegree).sum := by
      simp only [List.map_cons, List.sum_cons, hf_deg] at hsum
      omega
    ext i j
    have hcons : companionBlockDiag ((f :: rest).map (Polynomial.map φ)) =
        companionBlockDiag (f.map φ :: rest.map (Polynomial.map φ)) := rfl
    simp only [Matrix.submatrix_apply, Matrix.map_apply, hcons, companionBlockDiag,
      Matrix.of_apply, finCongr_apply]
    have hival : (Fin.cast hsum.symm i).val = i.val := rfl
    have hjval : (Fin.cast hsum.symm j).val = j.val := rfl
    by_cases hi : i.val < f.natDegree
    · have hi' : (Fin.cast hsum.symm i).val < (f.map φ).natDegree := by rw [hival, hf_deg]; exact hi
      by_cases hj : j.val < f.natDegree
      · have hj' : (Fin.cast hsum.symm j).val < (f.map φ).natDegree := by
          rw [hjval, hf_deg]; exact hj
        simp only [hi, hj, hi', hj', ↓reduceDIte]
        simp only [companionMat, Matrix.of_apply, hival, hjval, hf_deg, map_add, apply_ite φ,
          map_one, map_zero, map_neg, Polynomial.coeff_map]
      · have hj' : ¬ (Fin.cast hsum.symm j).val < (f.map φ).natDegree := by
          rw [hjval, hf_deg]; exact hj
        simp only [hi, hj, hi', hj', ↓reduceDIte, map_zero]
    · have hi' : ¬ (Fin.cast hsum.symm i).val < (f.map φ).natDegree := by
        rw [hival, hf_deg]; exact hi
      by_cases hj : j.val < f.natDegree
      · have hj' : (Fin.cast hsum.symm j).val < (f.map φ).natDegree := by
          rw [hjval, hf_deg]; exact hj
        simp only [hi, hj, hi', hj', ↓reduceDIte, map_zero]
      · have hj' : ¬ (Fin.cast hsum.symm j).val < (f.map φ).natDegree := by
          rw [hjval, hf_deg]; exact hj
        simp only [hi, hj, hi', hj', ↓reduceDIte]
        have hrec := congrFun (congrFun (ih hrest_sum)
          ⟨i.val - f.natDegree, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩)
          ⟨j.val - f.natDegree, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hj) j.isLt⟩
        simp only [Matrix.submatrix_apply, Matrix.map_apply, finCongr_apply] at hrec
        rw [← hrec]
        congr 1
        · exact Fin.ext (show (Fin.cast hsum.symm i).val - (f.map φ).natDegree =
            i.val - f.natDegree by rw [hival, hf_deg])
        · exact Fin.ext (show (Fin.cast hsum.symm j).val - (f.map φ).natDegree =
            j.val - f.natDegree by rw [hjval, hf_deg])

/-- Noether–Deuring / Frobenius field-extension descent (`iff`): for every field extension `K / F`
(finite or infinite, separable or inseparable), `A` and `B` are similar over `K` iff they are
similar over `F`. -/
theorem isMatrixSimilar_map_iff (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K]
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    IsMatrixSimilar (A.map (algebraMap F K)) (B.map (algebraMap F K)) ↔ IsMatrixSimilar A B := by
  let φ : F →+* K := algebraMap F K
  have hinv_map : ∀ M : Matrix (Fin n) (Fin n) F,
      invariantFactors K (M.map φ) = (invariantFactors F M).map (Polynomial.map φ) := by
    intro M
    have hM := (invariantFactors_spec F M).left
    rcases hM with ⟨hmonic, hdeg, hsum, hchain, hsim⟩
    set fs := invariantFactors F M
    have hmonic' : ∀ g ∈ fs.map (Polynomial.map φ), g.Monic := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
      exact (hmonic f hf).map φ
    have hdeg' : ∀ g ∈ fs.map (Polynomial.map φ), 1 ≤ g.natDegree := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
      rw [Polynomial.natDegree_map_eq_of_injective φ.injective]
      exact hdeg f hf
    have hsum' : ((fs.map (Polynomial.map φ)).map Polynomial.natDegree).sum = n := by
      rw [List.map_map]
      have hcongr : fs.map (Polynomial.natDegree ∘ Polynomial.map φ) =
          fs.map Polynomial.natDegree :=
        List.map_congr_left fun f _ => by
          change (f.map φ).natDegree = f.natDegree
          exact Polynomial.natDegree_map_eq_of_injective φ.injective f
      rw [hcongr, hsum]
    have hchain' : (fs.map (Polynomial.map φ)).IsChain (· ∣ ·) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact Polynomial.map_dvd φ ((List.isChain_iff_getElem.mp hchain) i hi)
    have hsim' : IsMatrixSimilar (M.map φ)
        ((companionBlockDiag (fs.map (Polynomial.map φ))).submatrix
          (finCongr hsum'.symm) (finCongr hsum'.symm)) := by
      have h1 := isMatrixSimilar_map φ hsim
      have hcb := companionBlockDiag_map φ fs (hsum'.trans hsum.symm)
      have hsub : ((companionBlockDiag fs).submatrix (finCongr hsum.symm)
          (finCongr hsum.symm)).map φ =
          (companionBlockDiag (fs.map (Polynomial.map φ))).submatrix
            (finCongr hsum'.symm) (finCongr hsum'.symm) := by
        ext i j
        have hcb_ij := congrFun (congrFun hcb (finCongr hsum.symm i)) (finCongr hsum.symm j)
        simp only [Matrix.map_apply, Matrix.submatrix_apply, finCongr_apply] at hcb_ij ⊢
        rw [← hcb_ij]
        rfl
      rw [hsub] at h1
      exact h1
    exact (existsUnique_rcfList K (M.map φ)).unique
      (invariantFactors_spec K (M.map φ)).left ⟨hmonic', hdeg', hsum', hchain', hsim'⟩
  rw [isMatrixSimilar_iff_invariantFactors_eq K, isMatrixSimilar_iff_invariantFactors_eq F,
    hinv_map A, hinv_map B]
  exact List.map_injective_iff.mpr (Polynomial.map_injective φ φ.injective) |>.eq_iff

/-- Centralizer `F`-subalgebra `{B | A * B = B * A}` of a matrix `A`. -/
@[expose] noncomputable def matrixCentralizer (F : Type u) [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : Subalgebra F (Matrix (Fin n) (Fin n) F) :=
  Subalgebra.centralizer F ({A} : Set (Matrix (Fin n) (Fin n) F))

private def intertwinerSubmodule {F : Type u} [Field F] {d₁ d₂ : ℕ}
    (C₁ : Matrix (Fin d₁) (Fin d₁) F) (C₂ : Matrix (Fin d₂) (Fin d₂) F) :
    Submodule F (Matrix (Fin d₁) (Fin d₂) F) where
  carrier := {Y | C₁ * Y = Y * C₂}
  add_mem' := fun {X Y} hX hY => by
    change C₁ * (X + Y) = (X + Y) * C₂
    rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  zero_mem' := by change C₁ * 0 = 0 * C₂; rw [Matrix.mul_zero, Matrix.zero_mul]
  smul_mem' := fun c {X} hX => by
    change C₁ * (c • X) = (c • X) * C₂
    rw [Matrix.mul_smul, Matrix.smul_mul, hX]

private lemma poly_eq_sum_C_mul_X_pow_of_coeff_zero {F : Type u} [CommRing F] {d : ℕ}
    (p : Polynomial F) (hp : ∀ k : ℕ, d ≤ k → p.coeff k = 0) :
    ∑ j : Fin d, Polynomial.C (p.coeff j.val) * Polynomial.X ^ j.val = p := by
  ext k
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin d)]
    · simp only [↓reduceIte]
    · intro j _ hjk
      have hne : k ≠ j.val := fun h => hjk (Fin.ext h.symm)
      simp only [hne, ↓reduceIte]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · symm
    rw [hp k (not_lt.mp hk)]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : k ≠ j.val := by omega
    simp only [hne, ↓reduceIte]

private lemma natDegree_sum_C_mul_X_pow_lt {F : Type u} [Field F] {d : ℕ} (hd : 0 < d)
    (a : Fin d → F) :
    (∑ j : Fin d, Polynomial.C (a j) * Polynomial.X ^ j.val).natDegree < d := by
  have hle : ∀ s : Finset (Fin d),
      (∑ j ∈ s, Polynomial.C (a j) * Polynomial.X ^ j.val).natDegree < d := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty, Polynomial.natDegree_zero]; exact hd
    | cons b s hb ih =>
      rw [Finset.sum_cons]
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
        (max_lt (lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (a b) b.val) b.isLt) ih)
  exact hle Finset.univ

private lemma finrank_intertwiner_companionMat {F : Type u} [Field F] {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) {f₁ f₂ : Polynomial F}
    (hf₁ : f₁.Monic) (hf₂ : f₂.Monic) (hdeg₁ : f₁.natDegree = d₁) (hdeg₂ : f₂.natDegree = d₂)
    (hdvd : f₁ ∣ f₂ ∨ f₂ ∣ f₁) :
    Module.finrank F (intertwinerSubmodule (companionMat d₁ f₁) (companionMat d₂ f₂)) =
      min d₁ d₂ := by
  set C₁ := companionMat d₁ f₁
  set C₂ := companionMat d₂ f₂
  let L := intertwinerSubmodule C₁ C₂
  let K : Submodule F (Fin d₁ → F) := LinearMap.ker (Polynomial.aeval C₁ f₂).mulVecLin
  have hcol_rec : ∀ (Y : Matrix (Fin d₁) (Fin d₂) F), C₁ * Y = Y * C₂ →
      ∀ (j : Fin d₂), Y.mulVec (Pi.single j 1) =
        (C₁ ^ j.val).mulVec (Y.mulVec (Pi.single ⟨0, hd₂⟩ 1)) := by
    intro Y hY j
    rcases j with ⟨j, hj⟩
    induction j with
    | zero => simp only [pow_zero, Matrix.one_mulVec]
    | succ j ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih (Nat.lt_of_succ_lt hj), Matrix.mulVec_mulVec,
        hY, ← Matrix.mulVec_mulVec, companionMat_mulVec_single_lt f₂ j hj]
  let φ : L ≃ₗ[F] K :=
    { toFun := fun Y => ⟨Y.val.mulVec (Pi.single ⟨0, hd₂⟩ 1), by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hY : C₁ * Y.val = Y.val * C₂ := Y.property
        have hlast : (C₁ ^ d₂).mulVec (Y.val.mulVec (Pi.single ⟨0, hd₂⟩ 1)) =
            Y.val.mulVec (fun j : Fin d₂ => -f₂.coeff j.val) := by
          have hpow : C₁ ^ d₂ = C₁ * C₁ ^ (d₂ - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hd₂]
          rw [hpow, ← Matrix.mulVec_mulVec, ← hcol_rec Y.val hY ⟨d₂ - 1, by omega⟩,
            Matrix.mulVec_mulVec, hY, ← Matrix.mulVec_mulVec, companionMat_mulVec_last hd₂ f₂]
        have hsum_vec : (∑ k ∈ Finset.range d₂, Polynomial.aeval C₁
            (Polynomial.C (f₂.coeff k) * Polynomial.X ^ k)).mulVec
              (Y.val.mulVec (Pi.single ⟨0, hd₂⟩ 1)) =
            Y.val.mulVec (fun j : Fin d₂ => f₂.coeff j.val) := by
          rw [Matrix.sum_mulVec]
          have hfin : ∑ k ∈ Finset.range d₂, (Polynomial.aeval C₁
              (Polynomial.C (f₂.coeff k) * Polynomial.X ^ k)).mulVec
                (Y.val.mulVec (Pi.single ⟨0, hd₂⟩ 1)) =
              ∑ j : Fin d₂, f₂.coeff j.val • Y.val.mulVec (Pi.single j 1) := by
            rw [← Fin.sum_univ_eq_sum_range (fun k =>
              (Polynomial.aeval C₁ (Polynomial.C (f₂.coeff k) * Polynomial.X ^ k)).mulVec
                (Y.val.mulVec (Pi.single ⟨0, hd₂⟩ 1)))]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
              Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
            rw [← hcol_rec Y.val hY j]
          rw [hfin]
          ext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
            Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        conv_lhs => rw [monic_eq_X_pow_add_sum hf₂ hdeg₂]
        rw [map_add, map_pow, Polynomial.aeval_X, map_sum,
          Matrix.add_mulVec, hlast, hsum_vec, ← Matrix.mulVec_add]
        have hzero : (fun j : Fin d₂ => -f₂.coeff j.val) + (fun j : Fin d₂ => f₂.coeff j.val) =
            0 := by ext j; simp only [Pi.add_apply, Pi.zero_apply, neg_add_cancel]
        rw [hzero, Matrix.mulVec_zero]⟩
      invFun := fun v => ⟨Matrix.of fun i j => ((C₁ ^ j.val).mulVec v.val) i, by
        change C₁ * _ = _ * C₂
        let Y : Matrix (Fin d₁) (Fin d₂) F := Matrix.of fun i j => ((C₁ ^ j.val).mulVec v.val) i
        change C₁ * Y = Y * C₂
        ext i j
        have hcol_v : ∀ c : Fin d₂, Y.mulVec (Pi.single c 1) = (C₁ ^ c.val).mulVec v.val := by
          intro c
          ext r
          simp only [Y, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hmul_c : ∀ M : Matrix (Fin d₁) (Fin d₂) F, M i j = (M.mulVec (Pi.single j 1)) i := by
          intro M
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hmul_c (C₁ * Y), hmul_c (Y * C₂), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hcol_v j]
        by_cases hj : j.val + 1 < d₂
        · rw [companionMat_mulVec_single_lt f₂ j.val hj, hcol_v ⟨j.val + 1, hj⟩,
            Matrix.mulVec_mulVec, ← pow_succ']
        · have hj_eq : j = ⟨d₂ - 1, by omega⟩ :=
            Fin.ext (show j.val = d₂ - 1 by have := j.isLt; omega)
          rw [hj_eq, companionMat_mulVec_last hd₂ f₂, Matrix.mulVec_mulVec, ← pow_succ',
            Nat.sub_add_cancel hd₂]
          have hv : (Polynomial.aeval C₁ f₂).mulVec v.val = 0 := v.property
          rw [monic_eq_X_pow_add_sum hf₂ hdeg₂, map_add, map_pow, Polynomial.aeval_X, map_sum,
            Matrix.add_mulVec, Matrix.sum_mulVec] at hv
          have hvi := congrFun hv i
          simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
            Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hvi
          rw [← Fin.sum_univ_eq_sum_range] at hvi
          have hrhs : Y.mulVec (fun c : Fin d₂ => -f₂.coeff c.val) i =
              -(∑ c : Fin d₂, f₂.coeff c.val * ((C₁ ^ c.val).mulVec v.val) i) := by
            simp only [Y, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_neg,
              Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun c _ => mul_comm _ _
          rw [hrhs]
          exact eq_neg_of_add_eq_zero_left hvi⟩
      map_add' := fun X Y => by
        ext i; simp only [Submodule.coe_add, Matrix.add_mulVec, Pi.add_apply]
      map_smul' := fun c X => by
        ext i; simp only [Submodule.coe_smul, Matrix.smul_mulVec, RingHom.id_apply, Pi.smul_apply]
      left_inv := fun Y => by
        ext i j
        have hY : C₁ * Y.val = Y.val * C₂ := Y.property
        have h := congrFun (hcol_rec Y.val hY j) i
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
        change ((C₁ ^ j.val).mulVec (Y.val.mulVec (Pi.single ⟨0, hd₂⟩ 1))) i = Y.val i j
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact h.symm
      right_inv := fun v => by
        ext i
        dsimp only
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pow_zero,
          Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq] }
  change Module.finrank F L = min d₁ d₂
  rw [LinearEquiv.finrank_eq φ]
  rcases hdvd with hd12 | hd21
  · have hle : d₁ ≤ d₂ := by
      rw [← hdeg₁, ← hdeg₂]
      exact Polynomial.natDegree_le_of_dvd hd12 hf₂.ne_zero
    rw [Nat.min_eq_left hle]
    rcases hd12 with ⟨q, hq⟩
    have hzero : Polynomial.aeval C₁ f₂ = 0 := by
      rw [hq, map_mul, aeval_companionMat_self hd₁ hf₁ hdeg₁, zero_mul]
    have htop : K = ⊤ := by
      ext v
      simp only [K, LinearMap.mem_ker, Matrix.mulVecLin_apply, hzero, Matrix.zero_mulVec,
        Submodule.mem_top]
    rw [htop, finrank_top, Module.finrank_fin_fun]
  · have hle : d₂ ≤ d₁ := by
      rw [← hdeg₁, ← hdeg₂]
      exact Polynomial.natDegree_le_of_dvd hd21 hf₁.ne_zero
    rw [Nat.min_eq_right hle]
    rcases hd21 with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq; exact hf₁.ne_zero hq
    have hq_deg : q.natDegree = d₁ - d₂ := by
      have h := congrArg Polynomial.natDegree hq
      rw [hf₂.natDegree_mul' hq_ne, hdeg₁, hdeg₂] at h
      omega
    let ψ : (Fin d₂ → F) →ₗ[F] K :=
      { toFun := fun a =>
          let h : Polynomial F := ∑ j : Fin d₂, Polynomial.C (a j) * Polynomial.X ^ j.val
          ⟨(Polynomial.aeval C₁ (q * h)).mulVec (Pi.single ⟨0, hd₁⟩ 1), by
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul,
              ← mul_assoc, ← hq, map_mul, aeval_companionMat_self hd₁ hf₁ hdeg₁, zero_mul,
              Matrix.zero_mulVec]⟩
        map_add' := fun a b => by
          ext i
          have hsum : (∑ j : Fin d₂, Polynomial.C ((a + b) j) * Polynomial.X ^ j.val) =
              (∑ j : Fin d₂, Polynomial.C (a j) * Polynomial.X ^ j.val) +
              (∑ j : Fin d₂, Polynomial.C (b j) * Polynomial.X ^ j.val) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by
              simp only [Pi.add_apply, map_add, add_mul]
          change ((Polynomial.aeval C₁ (q * ∑ j : Fin d₂, Polynomial.C ((a + b) j) *
            Polynomial.X ^ j.val)).mulVec (Pi.single ⟨0, hd₁⟩ 1)) i =
            ((Polynomial.aeval C₁ (q * ∑ j : Fin d₂, Polynomial.C (a j) *
              Polynomial.X ^ j.val)).mulVec (Pi.single ⟨0, hd₁⟩ 1)) i +
            ((Polynomial.aeval C₁ (q * ∑ j : Fin d₂, Polynomial.C (b j) *
              Polynomial.X ^ j.val)).mulVec (Pi.single ⟨0, hd₁⟩ 1)) i
          rw [hsum, mul_add, map_add, Matrix.add_mulVec, Pi.add_apply]
        map_smul' := fun c a => by
          ext i
          have hsmul : (∑ j : Fin d₂, Polynomial.C ((c • a) j) * Polynomial.X ^ j.val) =
              Polynomial.C c * (∑ j : Fin d₂, Polynomial.C (a j) * Polynomial.X ^ j.val) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by
              simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
          change ((Polynomial.aeval C₁ (q * ∑ j : Fin d₂, Polynomial.C ((c • a) j) *
            Polynomial.X ^ j.val)).mulVec (Pi.single ⟨0, hd₁⟩ 1)) i =
            c • ((Polynomial.aeval C₁ (q * ∑ j : Fin d₂, Polynomial.C (a j) *
              Polynomial.X ^ j.val)).mulVec (Pi.single ⟨0, hd₁⟩ 1)) i
          rw [hsmul, ← mul_assoc, mul_comm q (Polynomial.C c), mul_assoc, map_mul,
            Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
            Matrix.smul_mulVec, Pi.smul_apply] }
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro a b hab
        have hsub : ψ (a - b) = 0 := by rw [map_sub, hab, sub_self]
        let h : Polynomial F := ∑ j : Fin d₂, Polynomial.C ((a - b) j) * Polynomial.X ^ j.val
        have hcoef_lt : ∀ k : ℕ, d₁ ≤ k → (q * h).coeff k = 0 := by
          intro k hk
          by_cases hh0 : h = 0
          · rw [hh0, mul_zero, Polynomial.coeff_zero]
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have hh_deg : h.natDegree < d₂ :=
              natDegree_sum_C_mul_X_pow_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd₂) (a - b)
            have hmul_deg := Polynomial.natDegree_mul_le (p := q) (q := h)
            omega
        have hqh0 : q * h = 0 := by
          have hv := congrArg Subtype.val hsub
          dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk] at hv
          rw [aeval_companionMat_mulVec_zero_of_lt hd₁ f₁ (q * h) hcoef_lt] at hv
          ext k
          by_cases hk : k < d₁
          · exact congrFun hv ⟨k, hk⟩
          · exact hcoef_lt k (not_lt.mp hk)
        have hh0 : h = 0 := (mul_eq_zero.mp hqh0).resolve_left hq_ne
        ext j
        have hj := congrArg (fun p : Polynomial F => p.coeff j.val) hh0
        simp only [h, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Polynomial.coeff_zero, Pi.sub_apply] at hj
        exact sub_eq_zero.mp hj
      · rintro ⟨v, hv⟩
        let g : Polynomial F := ∑ i : Fin d₁, Polynomial.C (v i) * Polynomial.X ^ i.val
        have hg_lt : ∀ k : ℕ, d₁ ≤ k → g.coeff k = 0 := by
          intro k hk
          simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            mul_ite, mul_one, mul_zero]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : k ≠ i.val := by omega
          simp only [hne, ↓reduceIte]
        have hgv : (Polynomial.aeval C₁ g).mulVec (Pi.single ⟨0, hd₁⟩ 1) = v := by
          rw [aeval_companionMat_mulVec_zero_of_lt hd₁ f₁ g hg_lt]
          ext i
          simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            mul_ite, mul_one, mul_zero, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
        have hf2g_kill : Polynomial.aeval C₁ (f₂ * g) = 0 :=
          aeval_companionMat_eq_zero_of_mulVec_zero hd₁ f₁ (f₂ * g) (by
            rw [map_mul, ← Matrix.mulVec_mulVec, hgv]
            exact hv)
        have hf1_dvd : f₁ ∣ f₂ * g := by
          have hd := minpoly.dvd F C₁ hf2g_kill
          rwa [(charpoly_and_minpoly_companionMat hd₁ hf₁ hdeg₁).right] at hd
        have hq_dvd : q ∣ g := by
          rcases hf1_dvd with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          apply mul_left_cancel₀ hf₂.ne_zero
          rw [← mul_assoc, ← hq, hr]
        rcases hq_dvd with ⟨h, hh⟩
        have hh_lt : ∀ k : ℕ, d₂ ≤ k → h.coeff k = 0 := by
          intro k hk
          by_cases hh0 : h = 0
          · rw [hh0, Polynomial.coeff_zero]
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have hg_deg : g.natDegree < d₁ :=
              natDegree_sum_C_mul_X_pow_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd₁) v
            have hqh : q.natDegree + h.natDegree = g.natDegree := by
              rw [hh, Polynomial.natDegree_mul hq_ne hh0]
            omega
        have hh_eq : ∑ j : Fin d₂, Polynomial.C (h.coeff j.val) * Polynomial.X ^ j.val = h :=
          poly_eq_sum_C_mul_X_pow_of_coeff_zero h hh_lt
        refine ⟨fun j => h.coeff j.val, ?_⟩
        ext i
        dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hh_eq, ← hh, hgv]
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective ψ hψ_bij), Module.finrank_fin_fun]

/-- G. Frobenius's (1878) exact centralizer dimension formula in terms of the degrees of the
invariant factors of `A` (valid for all `n ≥ 0`). -/
theorem finrank_matrixCentralizer (F : Type u) [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    let fs := invariantFactors F A
    Module.finrank F (matrixCentralizer F A) =
      ∑ k : Fin fs.length, (2 * (fs.length - 1 - k.val) + 1) * (fs[k.val]'(k.isLt)).natDegree := by
  dsimp only
  set fs := invariantFactors F A
  have hspec := (invariantFactors_spec F A).left
  rcases hspec with ⟨hmonic, hdeg, hsum, hchain, hsim⟩
  set C := companionBlockDiag fs
  have hcent_sim : ∀ {X Y : Matrix (Fin n) (Fin n) F}, IsMatrixSimilar X Y →
      Module.finrank F (matrixCentralizer F X) = Module.finrank F (matrixCentralizer F Y) := by
    intro X Y ⟨P, hP, hPX⟩
    obtain ⟨P', _, hP'P, hPP'⟩ := exists_inv_of_isUnit_det hP
    let ψ := conjAlgEquiv P P' hP'P hPP'
    have hψX : ψ X = Y := by
      change P * X * P' = Y
      rw [hPX, Matrix.mul_assoc, hPP', Matrix.mul_one]
    have hψ_symmY : ψ.symm Y = X := by
      rw [← hψX, ψ.symm_apply_apply]
    let φ : matrixCentralizer F X ≃ₗ[F] matrixCentralizer F Y :=
      { toFun := fun Z => ⟨ψ Z.val, by
          rw [matrixCentralizer, Subalgebra.mem_centralizer_iff]
          rintro _ rfl
          have hZ : X * Z.val = Z.val * X :=
            (Subalgebra.mem_centralizer_iff (R := F)).mp Z.property X rfl
          rw [← hψX, ← map_mul, ← map_mul, hZ]⟩
        invFun := fun W => ⟨ψ.symm W.val, by
          rw [matrixCentralizer, Subalgebra.mem_centralizer_iff]
          rintro _ rfl
          have hW : Y * W.val = W.val * Y :=
            (Subalgebra.mem_centralizer_iff (R := F)).mp W.property Y rfl
          rw [← hψ_symmY, ← map_mul, ← map_mul, hW]⟩
        map_add' := fun Z₁ Z₂ => Subtype.ext (map_add ψ Z₁.val Z₂.val)
        map_smul' := fun c Z => Subtype.ext (map_smul ψ c Z.val)
        left_inv := fun Z => Subtype.ext (ψ.symm_apply_apply Z.val)
        right_inv := fun W => Subtype.ext (ψ.apply_symm_apply W.val) }
    exact LinearEquiv.finrank_eq φ
  rw [hcent_sim hsim]
  have hcent_reindex : Module.finrank F
      (matrixCentralizer F (C.submatrix (finCongr hsum.symm) (finCongr hsum.symm))) =
      Module.finrank F (matrixCentralizer F C) := by
    let e := finCongr hsum
    let ψ : matrixCentralizer F (C.submatrix e.symm e.symm) ≃ₗ[F] matrixCentralizer F C :=
      { toFun := fun Z => ⟨Z.val.submatrix e e, by
          rw [matrixCentralizer, Subalgebra.mem_centralizer_iff]
          rintro _ rfl
          have hZ : C.submatrix e.symm e.symm * Z.val = Z.val * C.submatrix e.symm e.symm :=
            (Subalgebra.mem_centralizer_iff (R := F)).mp Z.property _ rfl
          have h := congrArg (fun M => M.submatrix e e) hZ
          simpa only [← Matrix.submatrix_mul_equiv _ _ e e e, Matrix.submatrix_submatrix,
            Equiv.symm_comp_self, Matrix.submatrix_id_id] using h⟩
        invFun := fun W => ⟨W.val.submatrix e.symm e.symm, by
          rw [matrixCentralizer, Subalgebra.mem_centralizer_iff]
          rintro _ rfl
          have hW : C * W.val = W.val * C :=
            (Subalgebra.mem_centralizer_iff (R := F)).mp W.property _ rfl
          have h := congrArg (fun M => M.submatrix e.symm e.symm) hW
          simpa only [← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm] using h⟩
        map_add' := fun _ _ => by ext i j; rfl
        map_smul' := fun _ _ => by ext i j; rfl
        left_inv := fun Z => by
          ext i j; simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
        right_inv := fun W => by
          ext i j; simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] }
    exact LinearEquiv.finrank_eq ψ
  rw [hcent_reindex]
  let d : Fin fs.length → ℕ := fun k => (fs[k.val]'(k.isLt)).natDegree
  let Cblk : ∀ k : Fin fs.length, Matrix (Fin (d k)) (Fin (d k)) F := fun k =>
    companionMat (fs[k.val]'(k.isLt)).natDegree (fs[k.val]'(k.isLt))
  let Φ : matrixCentralizer F C ≃ₗ[F]
      (i : Fin fs.length) → (j : Fin fs.length) → intertwinerSubmodule (Cblk i) (Cblk j) :=
    { toFun := fun Z i j =>
        ⟨Matrix.of fun r c => Z.val (blockEquiv fs ⟨i, r⟩) (blockEquiv fs ⟨j, c⟩),
        by
          have hZ : C * Z.val = Z.val * C :=
            (Subalgebra.mem_centralizer_iff (R := F)).mp Z.property C rfl
          ext r c
          have hEntry := congrFun (congrFun hZ (blockEquiv fs ⟨i, r⟩)) (blockEquiv fs ⟨j, c⟩)
          simp only [Matrix.mul_apply] at hEntry ⊢
          rw [← Equiv.sum_comp (blockEquiv fs), Fintype.sum_sigma,
            ← Equiv.sum_comp (blockEquiv fs), Fintype.sum_sigma] at hEntry
          have hL : ∑ x : Fin fs.length, ∑ y : Fin (d x),
              C (blockEquiv fs ⟨i, r⟩) (blockEquiv fs ⟨x, y⟩) *
                Z.val (blockEquiv fs ⟨x, y⟩) (blockEquiv fs ⟨j, c⟩) =
              ∑ y : Fin (d i),
                Cblk i r y * Z.val (blockEquiv fs ⟨i, y⟩) (blockEquiv fs ⟨j, c⟩) := by
            rw [Finset.sum_eq_single i]
            · refine Finset.sum_congr rfl fun y _ => ?_
              simp only [C, companionBlockDiag_apply_blockEquiv, ↓reduceDIte, Cblk]
            · intro x _ hxi
              refine Finset.sum_eq_zero fun y _ => ?_
              simp only [C, companionBlockDiag_apply_blockEquiv, Ne.symm hxi, ↓reduceDIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hR : ∑ x : Fin fs.length, ∑ y : Fin (d x),
              Z.val (blockEquiv fs ⟨i, r⟩) (blockEquiv fs ⟨x, y⟩) *
                C (blockEquiv fs ⟨x, y⟩) (blockEquiv fs ⟨j, c⟩) =
              ∑ y : Fin (d j),
                Z.val (blockEquiv fs ⟨i, r⟩) (blockEquiv fs ⟨j, y⟩) * Cblk j y c := by
            rw [Finset.sum_eq_single j]
            · refine Finset.sum_congr rfl fun y _ => ?_
              simp only [C, companionBlockDiag_apply_blockEquiv, ↓reduceDIte, Cblk]
            · intro x _ hxj
              refine Finset.sum_eq_zero fun y _ => ?_
              simp only [C, companionBlockDiag_apply_blockEquiv, hxj, ↓reduceDIte, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hL, hR] at hEntry
          simpa only [Matrix.of_apply] using hEntry⟩
      invFun := fun B =>
        ⟨Matrix.of fun a b =>
          let pa := (blockEquiv fs).symm a
          let pb := (blockEquiv fs).symm b
          (B pa.fst pb.fst).val pa.snd pb.snd, by
          rw [matrixCentralizer, Subalgebra.mem_centralizer_iff]
          intro g hg
          rw [Set.mem_singleton_iff] at hg
          rw [hg]
          ext a b
          obtain ⟨⟨i, r⟩, rfl⟩ := (blockEquiv fs).surjective a
          obtain ⟨⟨j, c⟩, rfl⟩ := (blockEquiv fs).surjective b
          have hmat_ev : ∀ (k₁ k₂ : Fin fs.length) (r₁ : Fin (d k₁)) (c₂ : Fin (d k₂)),
              (Matrix.of fun a b =>
                (B ((blockEquiv fs).symm a).fst ((blockEquiv fs).symm b).fst).val
                  ((blockEquiv fs).symm a).snd ((blockEquiv fs).symm b).snd)
              (blockEquiv fs ⟨k₁, r₁⟩) (blockEquiv fs ⟨k₂, c₂⟩) = (B k₁ k₂).val r₁ c₂ := by
            intro k₁ k₂ r₁ c₂
            simp only [Matrix.of_apply]
            have h1 := congrArg (fun p : (m : Fin fs.length) × Fin (fs[m.val]'(m.isLt)).natDegree =>
              (B p.fst ((blockEquiv fs).symm (blockEquiv fs ⟨k₂, c₂⟩)).fst).val p.snd
                ((blockEquiv fs).symm (blockEquiv fs ⟨k₂, c₂⟩)).snd)
              ((blockEquiv fs).symm_apply_apply ⟨k₁, r₁⟩)
            have h2 := congrArg (fun q : (m : Fin fs.length) × Fin (fs[m.val]'(m.isLt)).natDegree =>
              (B k₁ q.fst).val r₁ q.snd)
              ((blockEquiv fs).symm_apply_apply ⟨k₂, c₂⟩)
            exact h1.trans h2
          simp only [Matrix.mul_apply]
          rw [← Equiv.sum_comp (blockEquiv fs), Fintype.sum_sigma,
            ← Equiv.sum_comp (blockEquiv fs), Fintype.sum_sigma]
          rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
          · have hBij := congrFun (congrFun (B i j).property r) c
            simp only [Matrix.mul_apply] at hBij
            have hL' : ∑ y : Fin (d i), C (blockEquiv fs ⟨i, r⟩) (blockEquiv fs ⟨i, y⟩) *
                (Matrix.of fun a b =>
                  (B ((blockEquiv fs).symm a).fst ((blockEquiv fs).symm b).fst).val
                    ((blockEquiv fs).symm a).snd ((blockEquiv fs).symm b).snd)
                (blockEquiv fs ⟨i, y⟩) (blockEquiv fs ⟨j, c⟩) =
                ∑ y : Fin (d i), Cblk i r y * (B i j).val y c := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [hmat_ev]
              simp only [C, companionBlockDiag_apply_blockEquiv, ↓reduceDIte, Cblk]
            have hR' : ∑ y : Fin (d j),
                (Matrix.of fun a b =>
                  (B ((blockEquiv fs).symm a).fst ((blockEquiv fs).symm b).fst).val
                    ((blockEquiv fs).symm a).snd ((blockEquiv fs).symm b).snd)
                (blockEquiv fs ⟨i, r⟩) (blockEquiv fs ⟨j, y⟩) *
                C (blockEquiv fs ⟨j, y⟩) (blockEquiv fs ⟨j, c⟩) =
                ∑ y : Fin (d j), (B i j).val r y * Cblk j y c := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [hmat_ev]
              simp only [C, companionBlockDiag_apply_blockEquiv, ↓reduceDIte, Cblk]
            exact hL'.trans (hBij.trans hR'.symm)
          · intro x _ hxj
            refine Finset.sum_eq_zero fun y _ => ?_
            simp only [C, companionBlockDiag_apply_blockEquiv, hxj, ↓reduceDIte, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro x _ hxi
            refine Finset.sum_eq_zero fun y _ => ?_
            simp only [C, companionBlockDiag_apply_blockEquiv, Ne.symm hxi, ↓reduceDIte, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun Z => by
        ext a b
        obtain ⟨⟨i, r⟩, rfl⟩ := (blockEquiv fs).surjective a
        obtain ⟨⟨j, c⟩, rfl⟩ := (blockEquiv fs).surjective b
        simp only [Matrix.of_apply]
        have h1 := congrArg (fun p : (m : Fin fs.length) × Fin (fs[m.val]'(m.isLt)).natDegree =>
          Z.val (blockEquiv fs p) (blockEquiv fs ((blockEquiv fs).symm (blockEquiv fs ⟨j, c⟩))))
          ((blockEquiv fs).symm_apply_apply ⟨i, r⟩)
        have h2 := congrArg (fun q : (m : Fin fs.length) × Fin (fs[m.val]'(m.isLt)).natDegree =>
          Z.val (blockEquiv fs ⟨i, r⟩) (blockEquiv fs q))
          ((blockEquiv fs).symm_apply_apply ⟨j, c⟩)
        exact h1.trans h2
      right_inv := fun B => by
        ext i j r c
        simp only [Matrix.of_apply]
        have h1 := congrArg (fun p : (m : Fin fs.length) × Fin (fs[m.val]'(m.isLt)).natDegree =>
          (B p.fst ((blockEquiv fs).symm (blockEquiv fs ⟨j, c⟩)).fst).val p.snd
            ((blockEquiv fs).symm (blockEquiv fs ⟨j, c⟩)).snd)
          ((blockEquiv fs).symm_apply_apply ⟨i, r⟩)
        have h2 := congrArg (fun q : (m : Fin fs.length) × Fin (fs[m.val]'(m.isLt)).natDegree =>
          (B i q.fst).val r q.snd)
          ((blockEquiv fs).symm_apply_apply ⟨j, c⟩)
        exact h1.trans h2 }
  rw [LinearEquiv.finrank_eq Φ, Module.finrank_pi_fintype]
  have hinner : ∀ i : Fin fs.length,
      Module.finrank F ((j : Fin fs.length) → intertwinerSubmodule (Cblk i) (Cblk j)) =
        ∑ j : Fin fs.length, min (d i) (d j) := by
    intro i
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    apply finrank_intertwiner_companionMat (hdeg _ (List.getElem_mem i.isLt))
      (hdeg _ (List.getElem_mem j.isLt)) (hmonic _ (List.getElem_mem i.isLt))
      (hmonic _ (List.getElem_mem j.isLt)) rfl rfl
    rcases le_total i.val j.val with hij | hji
    · exact Or.inl (isChain_dvd_getElem hchain hij j.isLt)
    · exact Or.inr (isChain_dvd_getElem hchain hji i.isLt)
  simp_rw [hinner]
  have hd_mono : ∀ i j : Fin fs.length, i ≤ j → d i ≤ d j := by
    intro i j hij
    exact Polynomial.natDegree_le_of_dvd (isChain_dvd_getElem hchain hij j.isLt)
      (hmonic _ (List.getElem_mem j.isLt)).ne_zero
  have hmin_eq : ∀ i j : Fin fs.length, min (d i) (d j) = d (min i j) := by
    intro i j
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij, min_eq_left (hd_mono i j hij)]
    · rw [min_eq_right hji, min_eq_right (hd_mono j i hji)]
  simp_rw [hmin_eq]
  rw [← Finset.sum_product']
  have hfiber : ∀ k : Fin fs.length,
      (Finset.univ.filter fun p : Fin fs.length × Fin fs.length => min p.fst p.snd = k).card =
        2 * (fs.length - 1 - k.val) + 1 := by
    intro k
    let S_right : Finset (Fin fs.length × Fin fs.length) :=
      (Finset.univ.filter fun j : Fin fs.length => k.val < j.val).image fun j => (k, j)
    let S_left : Finset (Fin fs.length × Fin fs.length) :=
      (Finset.univ.filter fun i : Fin fs.length => k.val < i.val).image fun i => (i, k)
    have hsplit : Finset.univ.filter
        (fun p : Fin fs.length × Fin fs.length => min p.fst p.snd = k) =
        insert (k, k) (S_right ∪ S_left) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union,
        S_right, S_left, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro hmink
        rcases lt_trichotomy i k with hik | hik | hki
        · have : min i j ≤ i := min_le_left i j
          rw [hmink] at this
          exact absurd this (not_le_of_gt hik)
        · rcases lt_trichotomy j k with hjk | hjk | hkj
          · have : min i j ≤ j := min_le_right i j
            rw [hmink] at this
            exact absurd this (not_le_of_gt hjk)
          · exact Or.inl ⟨hik, hjk⟩
          · exact Or.inr (Or.inl ⟨j, hkj, hik.symm, rfl⟩)
        · rcases lt_trichotomy j k with hjk | hjk | hkj
          · have : min i j ≤ j := min_le_right i j
            rw [hmink] at this
            exact absurd this (not_le_of_gt hjk)
          · exact Or.inr (Or.inr ⟨i, hki, rfl, hjk.symm⟩)
          · have : k < min i j := lt_min hki hkj
            rw [hmink] at this
            exact absurd this (lt_irrefl k)
      · rintro (⟨hi, hj⟩ | ⟨j', hkj, hi, hj⟩ | ⟨i', hki, hi, hj⟩)
        · rw [hi, hj]; exact min_self k
        · rw [← hi, ← hj]; exact min_eq_left (le_of_lt hkj)
        · rw [← hi, ← hj]; exact min_eq_right (le_of_lt hki)
    have hnotmem : (k, k) ∉ S_right ∪ S_left := by
      simp only [Finset.mem_union, S_right, S_left, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.mk.injEq]
      rintro (⟨j, hkj, _, rfl⟩ | ⟨i, hki, rfl, _⟩)
      · exact lt_irrefl _ hkj
      · exact lt_irrefl _ hki
    have hdisj : Disjoint S_right S_left := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S_right, S_left, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp1 hp2
      rcases hp1 with ⟨j, hkj, rfl⟩
      rcases hp2 with ⟨i, hki, h⟩
      rcases Prod.mk.inj h with ⟨hik, _⟩
      exact lt_irrefl k.val (by rw [hik] at hki; exact hki)
    have hcard_gt : (Finset.univ.filter fun j : Fin fs.length => k.val < j.val).card =
        fs.length - 1 - k.val := by
      let emb : Fin (fs.length - 1 - k.val) → Fin fs.length :=
        fun t => ⟨k.val + 1 + t.val, by omega⟩
      have hemb_inj : Function.Injective emb := fun a b h =>
        Fin.ext (by have := congrArg (Fin.val (n := fs.length)) h; dsimp only [emb] at this; omega)
      have hbij : Finset.univ.filter (fun j : Fin fs.length => k.val < j.val) =
          Finset.univ.image emb := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
        constructor
        · intro hj
          exact ⟨⟨j.val - (k.val + 1), by omega⟩, Fin.ext (by dsimp only; omega)⟩
        · rintro ⟨t, ht⟩; rw [← ht]; dsimp only; omega
      rw [hbij, Finset.card_image_of_injective Finset.univ hemb_inj, Finset.card_fin]
    have hcard_r : S_right.card =
        (Finset.univ.filter fun j : Fin fs.length => k.val < j.val).card :=
      Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).right
    have hcard_l : S_left.card = (Finset.univ.filter fun i : Fin fs.length => k.val < i.val).card :=
      Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).left
    rw [hsplit, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
      hcard_r, hcard_l, hcard_gt]
    omega
  rw [Finset.univ_product_univ, ← Finset.sum_fiberwise_of_maps_to
    (g := fun p : Fin fs.length × Fin fs.length => min p.fst p.snd) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∑ p ∈ Finset.univ.filter
      (fun p : Fin fs.length × Fin fs.length => min p.fst p.snd = k), d (min p.fst p.snd) =
      ∑ _p ∈ Finset.univ.filter
        (fun p : Fin fs.length × Fin fs.length => min p.fst p.snd = k), d k :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).right]
  rw [hconst, Finset.sum_const, smul_eq_mul, hfiber k]

private lemma finrank_adjoin_singleton_eq_natDegree_minpoly {F : Type u} [Field F] {n : ℕ}
    (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) F) :
    Module.finrank F (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))) =
      (minpoly F A).natDegree := by
  set m := minpoly F A
  set d := m.natDegree
  have hm_monic : m.Monic := minpoly.monic (Matrix.isIntegral A)
  have _ : Nontrivial (Matrix (Fin n) (Fin n) F) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h0 := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h0
    exact zero_ne_one h0
  let φ : (Fin d → F) →ₗ[F] Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F)) :=
    { toFun := fun c =>
        ⟨Polynomial.aeval A (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ i.val), by
          rw [Algebra.adjoin_singleton_eq_range_aeval]
          exact ⟨_, rfl⟩⟩
      map_add' := fun a b => by
        ext r s
        have hsum : (∑ i : Fin d, Polynomial.C ((a + b) i) * Polynomial.X ^ i.val) =
            (∑ i : Fin d, Polynomial.C (a i) * Polynomial.X ^ i.val) +
            (∑ i : Fin d, Polynomial.C (b i) * Polynomial.X ^ i.val) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, map_add, add_mul]
        simp only [hsum, map_add, Subalgebra.coe_add, Matrix.add_apply]
      map_smul' := fun t a => by
        ext r s
        have hsmul : (∑ i : Fin d, Polynomial.C ((t • a) i) * Polynomial.X ^ i.val) =
            Polynomial.C t * (∑ i : Fin d, Polynomial.C (a i) * Polynomial.X ^ i.val) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by
            simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
        simp only [hsmul, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, Matrix.one_mul, RingHom.id_apply, Subalgebra.coe_smul,
          Matrix.smul_apply] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      have hsub : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
      let p : Polynomial F := ∑ i : Fin d, Polynomial.C ((a - b) i) * Polynomial.X ^ i.val
      have hp_aeval : Polynomial.aeval A p = 0 := congrArg Subtype.val hsub
      have hp0 : p = 0 := by
        by_contra hne
        have hdvd : m ∣ p := minpoly.dvd F A hp_aeval
        have hle : d ≤ p.natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
        have hd_pos : 0 < d := by
          by_contra hd0
          have h0 : d = 0 := by omega
          have hm1 : m = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm_monic h0
          have h10 : (1 : Matrix (Fin n) (Fin n) F) = 0 := by
            have haev : Polynomial.aeval A m = 0 := minpoly.aeval F A
            rw [hm1, map_one] at haev
            exact haev
          exact one_ne_zero h10
        have hlt : p.natDegree < d := natDegree_sum_C_mul_X_pow_lt hd_pos (a - b)
        omega
      ext i
      have hi := congrArg (fun q : Polynomial F => q.coeff i.val) hp0
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Polynomial.coeff_zero, Pi.sub_apply] at hi
      exact sub_eq_zero.mp hi
    · rintro ⟨B, hB⟩
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hB
      rcases hB with ⟨p, rfl⟩
      let r := p %ₘ m
      have hr_eval : Polynomial.aeval A r = Polynomial.aeval A p := by
        have hdiv := Polynomial.modByMonic_add_div p m
        have h := congrArg (Polynomial.aeval A) hdiv
        have haev : Polynomial.aeval A m = 0 := minpoly.aeval F A
        rw [map_add, map_mul, haev, zero_mul, add_zero] at h
        exact h
      have hr_lt : ∀ k : ℕ, d ≤ k → r.coeff k = 0 := by
        intro k hk
        by_cases hr0 : r = 0
        · rw [hr0, Polynomial.coeff_zero]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hdeg_lt : r.degree < (d : WithBot ℕ) := by
            have := Polynomial.degree_modByMonic_lt p hm_monic
            rwa [Polynomial.degree_eq_natDegree hm_monic.ne_zero] at this
          exact lt_of_lt_of_le ((Polynomial.natDegree_lt_iff_degree_lt hr0).mpr hdeg_lt) hk
      have hr_sum : ∑ i : Fin d, Polynomial.C (r.coeff i.val) * Polynomial.X ^ i.val = r :=
        poly_eq_sum_C_mul_X_pow_of_coeff_zero r hr_lt
      refine ⟨fun i => r.coeff i.val, ?_⟩
      ext a b
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hr_sum, hr_eval]
      rfl
  rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hbij), Module.finrank_fin_fun]

/-- Complete nonderogatory (cyclic) matrix characterization (`1 ≤ n`): `minpoly = charpoly` iff
`finrank Z(A) = n` iff every matrix commuting with `A` is a polynomial in `A`. -/
theorem minpoly_eq_charpoly_iff (F : Type u) [Field F] {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) F) :
    (minpoly F A = A.charpoly ↔ Module.finrank F (matrixCentralizer F A) = n) ∧
    (minpoly F A = A.charpoly ↔
      ∀ B : Matrix (Fin n) (Fin n) F,
        A * B = B * A → B ∈ Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))) := by
  have hspec := invariantFactors_spec F A
  set fs := invariantFactors F A
  rcases hspec with ⟨⟨hmonic, hdeg, hsum, _, _⟩, hprod, hlast⟩
  have hne : fs ≠ [] := by
    intro h0
    rw [h0, List.map_nil, List.sum_nil] at hsum
    omega
  have hlen_pos : 1 ≤ fs.length := List.length_pos_of_ne_nil hne
  have hmin_last : minpoly F A = fs[fs.length - 1]'(by omega) := by
    have h1 := hlast hn
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne] at h1
    exact (Option.some.inj h1).symm
  have hsum_fin : ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree = n := by
    rw [← hsum]
    have hmap : fs.map Polynomial.natDegree =
        List.ofFn fun k : Fin fs.length => (fs[k.val]'(k.isLt)).natDegree := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_ofFn]) fun i h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_ofFn]
    rw [hmap, List.sum_ofFn]
  have hcent := finrank_matrixCentralizer F A
  dsimp only at hcent
  have hge_n : n ≤ Module.finrank F (matrixCentralizer F A) := by
    rw [hcent]
    calc n = ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree := hsum_fin.symm
      _ ≤ ∑ k : Fin fs.length,
            (2 * (fs.length - 1 - k.val) + 1) * (fs[k.val]'(k.isLt)).natDegree :=
          Finset.sum_le_sum fun k _ => Nat.le_mul_of_pos_left _ (by omega)
  have hlen1_iff_min : minpoly F A = A.charpoly ↔ fs.length = 1 := by
    constructor
    · intro hmc
      have hdeg_min : (fs[fs.length - 1]'(by omega)).natDegree = n := by
        rw [← hmin_last, hmc, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      by_contra hlen
      have hlen2 : 2 ≤ fs.length := by omega
      have h0_lt : 0 < fs.length := by omega
      have h0_ne : (⟨0, h0_lt⟩ : Fin fs.length) ≠ ⟨fs.length - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have htwo : (fs[0]'h0_lt).natDegree + (fs[fs.length - 1]'(by omega)).natDegree ≤
          ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree := by
        have hpair : ({⟨0, h0_lt⟩, ⟨fs.length - 1, by omega⟩} : Finset (Fin fs.length)) ⊆
            Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset
          (f := fun k : Fin fs.length => (fs[k.val]'(k.isLt)).natDegree) hpair
        rw [Finset.sum_pair h0_ne] at hsum_le
        exact hsum_le
      have hdeg0 := hdeg _ (List.getElem_mem h0_lt)
      omega
    · intro hlen1
      rw [← hprod, hmin_last]
      obtain ⟨f, hfs_eq⟩ := List.length_eq_one_iff.mp hlen1
      simp only [hfs_eq, List.length_cons, List.length_nil, Nat.add_sub_cancel,
        List.getElem_cons_zero, List.prod_cons, List.prod_nil, mul_one]
  have hlen1_iff_cent : Module.finrank F (matrixCentralizer F A) = n ↔ fs.length = 1 := by
    constructor
    · intro hdim
      by_contra hlen
      have hlen2 : 2 ≤ fs.length := by omega
      have h0_lt : 0 < fs.length := by omega
      have hsum_gt : n + 2 ≤ Module.finrank F (matrixCentralizer F A) := by
        rw [hcent]
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun k : Fin fs.length =>
            (2 * (fs.length - 1 - k.val) + 1) * (fs[k.val]'(k.isLt)).natDegree)
          (Finset.mem_univ (⟨0, h0_lt⟩ : Fin fs.length))
        have hsplit' := Finset.add_sum_erase Finset.univ
          (fun k : Fin fs.length => (fs[k.val]'(k.isLt)).natDegree)
          (Finset.mem_univ (⟨0, h0_lt⟩ : Fin fs.length))
        change (2 * (fs.length - 1 - 0) + 1) * (fs[0]'h0_lt).natDegree +
            ∑ k ∈ Finset.univ.erase (⟨0, h0_lt⟩ : Fin fs.length),
              (2 * (fs.length - 1 - k.val) + 1) * (fs[k.val]'(k.isLt)).natDegree =
            ∑ k : Fin fs.length,
              (2 * (fs.length - 1 - k.val) + 1) * (fs[k.val]'(k.isLt)).natDegree at hsplit
        change (fs[0]'h0_lt).natDegree +
            ∑ k ∈ Finset.univ.erase (⟨0, h0_lt⟩ : Fin fs.length),
              (fs[k.val]'(k.isLt)).natDegree =
            ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree at hsplit'
        rw [hsum_fin] at hsplit'
        have hrest_le : ∑ k ∈ Finset.univ.erase (⟨0, h0_lt⟩ : Fin fs.length),
              (fs[k.val]'(k.isLt)).natDegree ≤
            ∑ k ∈ Finset.univ.erase (⟨0, h0_lt⟩ : Fin fs.length),
              (2 * (fs.length - 1 - k.val) + 1) * (fs[k.val]'(k.isLt)).natDegree :=
          Finset.sum_le_sum fun k _ => Nat.le_mul_of_pos_left _ (by omega)
        have hdeg0 := hdeg _ (List.getElem_mem h0_lt)
        have hterm0 : (fs[0]'h0_lt).natDegree + 2 ≤
            (2 * (fs.length - 1 - 0) + 1) * (fs[0]'h0_lt).natDegree := by
          have h3 : 3 ≤ 2 * (fs.length - 1 - 0) + 1 := by omega
          have hmul : 3 * (fs[0]'h0_lt).natDegree ≤
              (2 * (fs.length - 1 - 0) + 1) * (fs[0]'h0_lt).natDegree :=
            Nat.mul_le_mul_right _ h3
          omega
        linarith
      omega
    · intro hlen1
      rw [hcent]
      calc ∑ k : Fin fs.length,
            (2 * (fs.length - 1 - k.val) + 1) * (fs[k.val]'(k.isLt)).natDegree
          = ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk0 : fs.length - 1 - k.val = 0 := by omega
            rw [hk0]
            simp only [mul_zero, zero_add, one_mul]
        _ = n := hsum_fin
  have hfirst : minpoly F A = A.charpoly ↔ Module.finrank F (matrixCentralizer F A) = n :=
    hlen1_iff_min.trans hlen1_iff_cent.symm
  refine ⟨hfirst, ?_⟩
  have hle_alg : Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F)) ≤
      matrixCentralizer F A := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    rw [SetLike.mem_coe, matrixCentralizer, Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    rfl
  constructor
  · intro hmc B hAB
    have hdim_adj : Module.finrank F (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))) =
        Module.finrank F (matrixCentralizer F A) := by
      rw [finrank_adjoin_singleton_eq_natDegree_minpoly hn A, hmc,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hfirst.mp hmc]
    have hsub_eq : (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))).toSubmodule =
        (matrixCentralizer F A).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hle_alg hdim_adj
    have hBmem : B ∈ (matrixCentralizer F A).toSubmodule := by
      rw [Subalgebra.mem_toSubmodule, matrixCentralizer, Subalgebra.mem_centralizer_iff]
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      exact hAB
    rw [← hsub_eq] at hBmem
    exact hBmem
  · intro hall
    have hle_rev : (matrixCentralizer F A).toSubmodule ≤
        (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))).toSubmodule := by
      intro B hB
      exact hall B ((Subalgebra.mem_centralizer_iff (R := F)).mp hB A rfl)
    have hfin_le : Module.finrank F (matrixCentralizer F A) ≤
        Module.finrank F (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))) :=
      Submodule.finrank_mono hle_rev
    rw [finrank_adjoin_singleton_eq_natDegree_minpoly hn A] at hfin_le
    have hmin_le : (minpoly F A).natDegree ≤ n := by
      have h := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
        (Matrix.charpoly_monic A).ne_zero
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
      exact h
    exact hfirst.mpr (le_antisymm (le_trans hfin_le hmin_le) hge_n)

/-! ### 3. Gerstenhaber's (1961) commuting theorem & Schur–Jacobson's (1905/1944) sharp bound -/

private lemma finrank_le_card_of_surjective_fin {F : Type u} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] {ι : Type*} [Fintype ι]
    (f : (ι → F) →ₗ[F] V) (hsurj : Function.Surjective f) :
    Module.finrank F V ≤ Fintype.card ι := by
  have htop : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hle : Module.finrank F (LinearMap.range f) ≤ Module.finrank F (ι → F) :=
    LinearMap.finrank_range_le f
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hle
  exact hle

private lemma adjoin_comm_of_comm {F : Type u} [Field F] {n : ℕ}
    {s : Set (Matrix (Fin n) (Fin n) F)} (hcomm : ∀ X ∈ s, ∀ Y ∈ s, X * Y = Y * X) :
    ∀ X ∈ Algebra.adjoin F s, ∀ Y ∈ Algebra.adjoin F s, X * Y = Y * X := by
  have h1 : ∀ X ∈ s, ∀ Y ∈ Algebra.adjoin F s, X * Y = Y * X := by
    intro X hX Y hY
    refine Algebra.adjoin_induction
      (p := fun Y _ => X * Y = Y * X)
      (fun Z hZ => hcomm X hX Z hZ)
      (fun r => by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul])
      (fun Y₁ Y₂ _ _ h₁ h₂ => by rw [Matrix.mul_add, Matrix.add_mul, h₁, h₂])
      (fun Y₁ Y₂ _ _ h₁ h₂ => by
        rw [← Matrix.mul_assoc, h₁, Matrix.mul_assoc, h₂, ← Matrix.mul_assoc])
      hY
  intro X hX Y hY
  refine Algebra.adjoin_induction
    (p := fun X _ => X * Y = Y * X)
    (fun Z hZ => h1 Z hZ Y hY)
    (fun r => by
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul])
    (fun X₁ X₂ _ _ h₁ h₂ => by rw [Matrix.add_mul, Matrix.mul_add, h₁, h₂])
    (fun X₁ X₂ _ _ h₁ h₂ => by
      rw [Matrix.mul_assoc, h₂, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc])
    hX

private lemma finrank_adjoin_pair_of_algEquiv {F : Type u} [Field F] {n m : ℕ}
    (φ : Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix (Fin m) (Fin m) F)
    (A B : Matrix (Fin n) (Fin n) F) :
    Module.finrank F (Algebra.adjoin F ({A, B} : Set (Matrix (Fin n) (Fin n) F))) =
      Module.finrank F (Algebra.adjoin F ({φ A, φ B} : Set (Matrix (Fin m) (Fin m) F))) := by
  have himg : φ '' ({A, B} : Set (Matrix (Fin n) (Fin n) F)) = {φ A, φ B} := by
    ext X
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Y, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨A, Or.inl rfl, rfl⟩
      · exact ⟨B, Or.inr rfl, rfl⟩
  have hmap : Subalgebra.map φ.toAlgHom
      (Algebra.adjoin F ({A, B} : Set (Matrix (Fin n) (Fin n) F))) =
      Algebra.adjoin F ({φ A, φ B} : Set (Matrix (Fin m) (Fin m) F)) := by
    rw [AlgHom.map_adjoin, AlgEquiv.coe_toAlgHom, himg]
  let e : Algebra.adjoin F ({A, B} : Set (Matrix (Fin n) (Fin n) F)) ≃ₗ[F]
      Algebra.adjoin F ({φ A, φ B} : Set (Matrix (Fin m) (Fin m) F)) :=
    { toFun := fun X => ⟨φ X.val, by
        rw [← hmap]
        exact ⟨X.val, X.property, rfl⟩⟩
      invFun := fun Y => ⟨φ.symm Y.val, by
        set M := Y.val
        have hY : M ∈ Algebra.adjoin F ({φ A, φ B} : Set (Matrix (Fin m) (Fin m) F)) := Y.property
        rw [← hmap] at hY
        rcases hY with ⟨X, hX, hXY⟩
        have : φ.symm M = X := by rw [← hXY]; exact φ.symm_apply_apply X
        rw [this]
        exact hX⟩
      map_add' := fun X Y => by ext i j; exact congrFun (congrFun (map_add φ X.val Y.val) i) j
      map_smul' := fun c X => by ext i j; exact congrFun (congrFun (map_smul φ c X.val) i) j
      left_inv := fun X => by ext i j; exact congrFun (congrFun (φ.symm_apply_apply X.val) i) j
      right_inv := fun Y => by ext i j; exact congrFun (congrFun (φ.apply_symm_apply Y.val) i) j }
  exact LinearEquiv.finrank_eq e

private lemma gerstenhaber_companionBlockDiag {F : Type u} [Field F]
    (fs : List (Polynomial F)) (hmonic : ∀ f ∈ fs, f.Monic)
    (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) (hchain : fs.IsChain (· ∣ ·))
    (B : Matrix (Fin (fs.map Polynomial.natDegree).sum)
      (Fin (fs.map Polynomial.natDegree).sum) F)
    (hcomm : companionBlockDiag fs * B = B * companionBlockDiag fs) :
    Module.finrank F (Algebra.adjoin F
      ({companionBlockDiag fs, B} : Set (Matrix (Fin (fs.map Polynomial.natDegree).sum)
        (Fin (fs.map Polynomial.natDegree).sum) F))) ≤
      (fs.map Polynomial.natDegree).sum := by
  let N := (fs.map Polynomial.natDegree).sum
  let A := companionBlockDiag fs
  by_cases hN : N = 0
  · have hsub : Subsingleton (Matrix (Fin N) (Fin N) F) := by
      have _ : IsEmpty (Fin N) := hN ▸ Fin.isEmpty
      infer_instance
    have _ : Subsingleton (Algebra.adjoin F ({A, B} : Set (Matrix (Fin N) (Fin N) F))) :=
      inferInstance
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le N
  have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN
  have _ : Nontrivial (Matrix (Fin N) (Fin N) F) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h0 := congrFun (congrFun h ⟨0, hN_pos⟩) ⟨0, hN_pos⟩
    simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h0
    exact zero_ne_one h0
  let s := fs.length
  let revIdx : Fin s → Fin s := fun k => ⟨s - 1 - k.val, by omega⟩
  let g : Fin s → Polynomial F := fun k => fs[(revIdx k).val]'((revIdx k).isLt)
  have hg_monic : ∀ k : Fin s, (g k).Monic := fun k => hmonic _ (List.getElem_mem _)
  have hg_deg : ∀ k : Fin s, 1 ≤ (g k).natDegree := fun k => hdeg _ (List.getElem_mem _)
  have hg_dvd : ∀ k₁ k₂ : Fin s, k₁ ≤ k₂ → g k₂ ∣ g k₁ := by
    intro k₁ k₂ hle
    apply isChain_dvd_getElem hchain
    change s - 1 - k₂.val ≤ s - 1 - k₁.val
    have : k₁.val ≤ k₂.val := hle
    omega
  let v : Fin s → (Fin N → F) := fun k =>
    blockVec fs (revIdx k) (Pi.single ⟨0, hg_deg k⟩ (1 : F))
  have hv_ann : ∀ (k : Fin s), (Polynomial.aeval A (g k)).mulVec (v k) = 0 := by
    intro k
    rw [aeval_companionBlockDiag_mulVec_blockVec]
    have hself : Polynomial.aeval (companionMat (g k).natDegree (g k)) (g k) = 0 :=
      aeval_companionMat_self (hg_deg k) (hg_monic k) rfl
    rw [hself, Matrix.zero_mulVec]
    ext idx
    simp only [blockVec, Pi.zero_apply, dite_eq_ite, ite_self]
  have hv_gen : ∀ u : Fin N → F, ∃ p : Fin s → Polynomial F,
      u = ∑ k : Fin s, (Polynomial.aeval A (p k)).mulVec (v k) := by
    intro u
    let p : Fin s → Polynomial F := fun k =>
      ∑ j : Fin (g k).natDegree,
        Polynomial.C (u (blockEquiv fs ⟨revIdx k, j⟩)) * Polynomial.X ^ j.val
    refine ⟨p, ?_⟩
    ext idx
    obtain ⟨⟨l, i⟩, rfl⟩ := (blockEquiv fs).surjective idx
    let k₀ : Fin s := ⟨s - 1 - l.val, by omega⟩
    have hrev_k₀ : revIdx k₀ = l := Fin.ext (by change s - 1 - (s - 1 - l.val) = l.val; omega)
    rw [Finset.sum_apply, Finset.sum_eq_single k₀]
    · rw [aeval_companionBlockDiag_mulVec_blockVec, blockVec_blockEquiv]
      have hlp : ∀ r : ℕ, (g k₀).natDegree ≤ r → (p k₀).coeff r = 0 := by
        intro r hr
        simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : r ≠ j.val := by omega
        simp only [hne, ↓reduceIte]
      rw [aeval_companionMat_mulVec_zero_of_lt _ _ _ hlp]
      have hl_eq : l = revIdx k₀ := hrev_k₀.symm
      simp only [hl_eq, ↓reduceDIte]
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hpair_eq : ∀ (l₁ l₂ : Fin s) (hl : l₁ = l₂)
          (j : Fin (fs[l₁.val]'(l₁.isLt)).natDegree),
          (⟨l₂, hl ▸ j⟩ : (m : Fin s) × Fin (fs[m.val]'(m.isLt)).natDegree) = ⟨l₁, j⟩ := by
        rintro l₁ _ rfl j
        rfl
      rw [hpair_eq l (revIdx k₀) hl_eq i]
    · intro k _ hkk₀
      rw [aeval_companionBlockDiag_mulVec_blockVec, blockVec_blockEquiv]
      have hne : l ≠ revIdx k := by
        intro h
        apply hkk₀
        apply Fin.ext
        have hv : l.val = s - 1 - k.val := congrArg Fin.val h
        change k.val = s - 1 - l.val
        omega
      simp only [hne, ↓reduceDIte]
    · intro h; exact absurd (Finset.mem_univ _) h
  let R := Algebra.adjoin F ({A} : Set (Matrix (Fin N) (Fin N) F))
  let S := Algebra.adjoin F ({A, B} : Set (Matrix (Fin N) (Fin N) F))
  have hR_comm : ∀ X ∈ R, ∀ Y ∈ R, X * Y = Y * X :=
    adjoin_comm_of_comm (s := {A}) fun X hX Y hY => by
      rw [Set.mem_singleton_iff] at hX hY; rw [hX, hY]
  have hS_comm : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X :=
    adjoin_comm_of_comm (s := {A, B}) fun X hX Y hY => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
      rcases hX with hX | hX <;> rcases hY with hY | hY
      · rw [hX, hY]
      · rw [hX, hY]; exact hcomm
      · rw [hX, hY]; exact hcomm.symm
      · rw [hX, hY]
  let _ : CommRing R :=
    { (inferInstance : Ring R) with
      mul_comm := fun X Y => Subtype.ext (hR_comm X.val X.property Y.val Y.property) }
  let _ : CommRing S :=
    { (inferInstance : Ring S) with
      mul_comm := fun X Y => Subtype.ext (hS_comm X.val X.property Y.val Y.property) }
  have _ : Nontrivial R := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hR_le_S : R ≤ S := Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert A _))
  let inc : R →+* S :=
    { toFun := fun x => ⟨x.val, hR_le_S x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hB_mem : B ∈ S := Algebra.subset_adjoin (Set.mem_insert_of_mem A rfl)
  let ev : Polynomial R →+* S := Polynomial.eval₂RingHom inc ⟨B, hB_mem⟩
  have hev_C : ∀ x : R, ev (Polynomial.C x) = inc x := fun x => by
    simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hev_X : ev Polynomial.X = ⟨B, hB_mem⟩ := by
    simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hev_surj : Function.Surjective ev := by
    rintro ⟨X, hX⟩
    let T : Subalgebra F (Matrix (Fin N) (Fin N) F) :=
      { carrier := {M | ∃ Q : Polynomial R, (ev Q).val = M}
        mul_mem' := fun {M₁ M₂} h₁ h₂ => by
          rcases h₁ with ⟨Q₁, rfl⟩
          rcases h₂ with ⟨Q₂, rfl⟩
          exact ⟨Q₁ * Q₂, by rw [map_mul]; rfl⟩
        one_mem' := ⟨1, by rw [map_one]; rfl⟩
        add_mem' := fun {M₁ M₂} h₁ h₂ => by
          rcases h₁ with ⟨Q₁, rfl⟩
          rcases h₂ with ⟨Q₂, rfl⟩
          exact ⟨Q₁ + Q₂, by rw [map_add]; rfl⟩
        zero_mem' := ⟨0, by rw [map_zero]; rfl⟩
        algebraMap_mem' := fun c =>
          ⟨Polynomial.C ⟨algebraMap F _ c, Subalgebra.algebraMap_mem R c⟩, by
            rw [hev_C]; rfl⟩ }
    have hS_le_T : S ≤ T := by
      rw [Algebra.adjoin_le_iff]
      intro M hM
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
      rcases hM with rfl | rfl
      · exact ⟨Polynomial.C ⟨A, Algebra.subset_adjoin rfl⟩, by rw [hev_C]; rfl⟩
      · exact ⟨Polynomial.X, by rw [hev_X]⟩
    obtain ⟨Q, hQ⟩ := hS_le_T hX
    exact ⟨Q, Subtype.ext hQ⟩
  have hB_exp : ∀ j : Fin s, ∃ r : Fin s → R,
      B.mulVec (v j) = ∑ i : Fin s, (r i).val.mulVec (v i) := by
    intro j
    obtain ⟨p, hp⟩ := hv_gen (B.mulVec (v j))
    refine ⟨fun i => ⟨Polynomial.aeval A (p i), by
      change Polynomial.aeval A (p i) ∈ Algebra.adjoin F ({A} : Set _)
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨p i, rfl⟩⟩, hp⟩
  choose rmat hrmat using hB_exp
  let Mmat : ∀ (m : ℕ) (_ : m ≤ s), Matrix (Fin m) (Fin m) (Polynomial R) := fun m hm =>
    Matrix.charmatrix (Matrix.of fun j i : Fin m =>
      rmat ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)
  let Dpoly : ∀ (m : ℕ) (_ : m ≤ s), Polynomial R := fun m hm => (Mmat m hm).det
  have hD_monic : ∀ (m : ℕ) (hm : m ≤ s), (Dpoly m hm).Monic := fun m hm =>
    Matrix.charpoly_monic _
  have hD_deg : ∀ (m : ℕ) (hm : m ≤ s), (Dpoly m hm).natDegree = m := fun m hm => by
    change (Matrix.charpoly _).natDegree = m
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hkey : ∀ (m : ℕ) (hm : m ≤ s),
      let fm : Polynomial F := if h : m < s then g ⟨m, h⟩ else 1
      Polynomial.aeval A fm * (ev (Dpoly m hm)).val = 0 := by
    intro m hm fm
    let Afm : Matrix (Fin N) (Fin N) F := Polynomial.aeval A fm
    have hAfm_mem : Afm ∈ R := by
      change Polynomial.aeval A fm ∈ Algebra.adjoin F ({A} : Set _)
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨fm, rfl⟩
    let w : Fin s → (Fin N → F) := fun j => Afm.mulVec (v j)
    have hw_zero : ∀ i : Fin s, m ≤ i.val → w i = 0 := by
      intro i hi
      have hm_lt : m < s := lt_of_le_of_lt hi i.isLt
      have hfm_eq : fm = g ⟨m, hm_lt⟩ := by simp only [fm, hm_lt, ↓reduceDIte]
      have hdvd : g i ∣ g ⟨m, hm_lt⟩ := hg_dvd ⟨m, hm_lt⟩ i hi
      rcases hdvd with ⟨q, hq⟩
      change (Polynomial.aeval A fm).mulVec (v i) = 0
      rw [hfm_eq, hq, mul_comm, map_mul, ← Matrix.mulVec_mulVec, hv_ann i, Matrix.mulVec_zero]
    have hsys : ∀ j : Fin m,
        ∑ i : Fin m, (ev (Mmat m hm j i)).val.mulVec (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) =
          0 := by
      intro j
      let j' : Fin s := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
      have hB_comm_Afm : B * Afm = Afm * B :=
        hS_comm B hB_mem Afm (hR_le_S hAfm_mem)
      have hBw : B.mulVec (w j') =
          ∑ i : Fin m, (rmat j' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩).val.mulVec
            (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) := by
        calc B.mulVec (w j') = (B * Afm).mulVec (v j') := by rw [Matrix.mulVec_mulVec]
          _ = (Afm * B).mulVec (v j') := by rw [hB_comm_Afm]
          _ = Afm.mulVec (B.mulVec (v j')) := by rw [← Matrix.mulVec_mulVec]
          _ = Afm.mulVec (∑ i : Fin s, (rmat j' i).val.mulVec (v i)) := by rw [hrmat j']
          _ = ∑ i : Fin s, Afm.mulVec ((rmat j' i).val.mulVec (v i)) := by
              rw [Matrix.mulVec_sum]
          _ = ∑ i : Fin s, (rmat j' i).val.mulVec (w i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Matrix.mulVec_mulVec, hR_comm Afm hAfm_mem (rmat j' i).val (rmat j' i).property,
                ← Matrix.mulVec_mulVec]
          _ = ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.val < m),
                (rmat j' i).val.mulVec (w i) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
              have hge : m ≤ i.val := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
                exact hi
              rw [hw_zero i hge, Matrix.mulVec_zero]
          _ = ∑ i : Fin m, (rmat j' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩).val.mulVec
                (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) := by
              symm
              refine Finset.sum_bij (fun (i : Fin m) _ =>
                (⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ : Fin s)) ?_ ?_ ?_ ?_
              · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact i.isLt
              · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := s)) h)
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩
              · intro i _; rfl
      have hterm : ∀ i : Fin m, (ev (Mmat m hm j i)).val =
          (if j = i then B else 0) - (rmat j' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩).val := by
        intro i
        by_cases hji : j = i
        · subst hji
          simp only [Mmat, Matrix.charmatrix_apply_eq, Matrix.of_apply, map_sub, hev_X, hev_C,
            Subalgebra.coe_sub, ↓reduceIte, inc, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            j']
        · simp only [Mmat, Matrix.charmatrix_apply_ne _ _ _ hji, Matrix.of_apply, map_neg, hev_C,
            Subalgebra.coe_neg, hji, ↓reduceIte, zero_sub, inc, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk, j']
      simp_rw [hterm, Matrix.sub_mulVec]
      rw [Finset.sum_sub_distrib]
      have hdiag : ∑ i : Fin m,
          (if j = i then B else 0).mulVec (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) =
          B.mulVec (w j') := by
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, j']
        · intro i _ hij
          simp only [Ne.symm hij, ↓reduceIte, Matrix.zero_mulVec]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdiag, hBw, sub_self]
    have hkill_w : ∀ l : Fin s, (ev (Dpoly m hm)).val.mulVec (w l) = 0 := by
      intro l
      by_cases hl : l.val < m
      · let l₀ : Fin m := ⟨l.val, hl⟩
        have hzero_sum : ∑ j : Fin m,
            (ev ((Mmat m hm).adjugate l₀ j)).val.mulVec
              (∑ i : Fin m,
                (ev (Mmat m hm j i)).val.mulVec (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hsys j, Matrix.mulVec_zero]
        have hswap : ∑ j : Fin m,
            (ev ((Mmat m hm).adjugate l₀ j)).val.mulVec
              (∑ i : Fin m,
                (ev (Mmat m hm j i)).val.mulVec (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)) =
            ∑ i : Fin m,
              (ev (((Mmat m hm).adjugate * Mmat m hm) l₀ i)).val.mulVec
                (w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) := by
          simp_rw [Matrix.mulVec_sum, Matrix.mulVec_mulVec]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Matrix.sum_mulVec]
          congr 1
          simp only [Matrix.mul_apply, map_sum, map_mul]
          exact (map_sum S.val
            (fun x => ev ((Mmat m hm).adjugate l₀ x) * ev (Mmat m hm x i)) Finset.univ).symm
        rw [hswap, Matrix.adjugate_mul] at hzero_sum
        rw [Finset.sum_eq_single l₀] at hzero_sum
        · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, l₀] at hzero_sum
          exact hzero_sum
        · intro i _ hil
          simp only [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hil), smul_eq_mul, mul_zero,
            map_zero, ZeroMemClass.coe_zero, Matrix.zero_mulVec]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hw_zero l (not_lt.mp hl), Matrix.mulVec_zero]
    set T := Afm * (ev (Dpoly m hm)).val
    have hT_mem : T ∈ S := Subalgebra.mul_mem S (hR_le_S hAfm_mem) (ev (Dpoly m hm)).property
    have hT_v : ∀ l : Fin s, T.mulVec (v l) = 0 := by
      intro l
      have hcommT : T = (ev (Dpoly m hm)).val * Afm :=
        hS_comm Afm (hR_le_S hAfm_mem) (ev (Dpoly m hm)).val (ev (Dpoly m hm)).property
      rw [hcommT, ← Matrix.mulVec_mulVec]
      exact hkill_w l
    have hT_all : ∀ u : Fin N → F, T.mulVec u = 0 := by
      intro u
      obtain ⟨p, rfl⟩ := hv_gen u
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hp_mem : Polynomial.aeval A (p k) ∈ S := hR_le_S (by
        change Polynomial.aeval A (p k) ∈ Algebra.adjoin F ({A} : Set _)
        rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p k, rfl⟩)
      rw [Matrix.mulVec_mulVec, hS_comm T hT_mem _ hp_mem, ← Matrix.mulVec_mulVec, hT_v k,
        Matrix.mulVec_zero]
    ext a b
    have hcol := congrFun (hT_all (Pi.single b 1)) a
    simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, Matrix.zero_apply] using hcol
  let ι := (k : Fin s) × Fin (g k).natDegree
  have hcard_ι : Fintype.card ι = N := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hsum_rev : ∑ k : Fin s, (g k).natDegree = ∑ l : Fin s, (fs[l.val]'(l.isLt)).natDegree := by
      let eRev : Fin s ≃ Fin s :=
        { toFun := revIdx
          invFun := revIdx
          left_inv := fun k => Fin.ext (by change s - 1 - (s - 1 - k.val) = k.val; omega)
          right_inv := fun k => Fin.ext (by change s - 1 - (s - 1 - k.val) = k.val; omega) }
      exact Fintype.sum_equiv eRev _ _ (fun _ => rfl)
    rw [hsum_rev]
    have hmap : fs.map Polynomial.natDegree =
        List.ofFn fun l : Fin s => (fs[l.val]'(l.isLt)).natDegree := by
      refine List.ext_getElem
        (by simp only [List.length_map, List.length_ofFn, s]) fun i h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_ofFn]
    have hsum_eq : (fs.map Polynomial.natDegree).sum =
        ∑ l : Fin s, (fs[l.val]'(l.isLt)).natDegree := by
      rw [hmap, List.sum_ofFn]
    exact hsum_eq.symm
  have hA_mem : A ∈ S := hR_le_S (Algebra.subset_adjoin rfl)
  let gen : ι → S := fun ⟨k, j⟩ =>
    ⟨A, hA_mem⟩ ^ j.val * ev (Dpoly k.val (Nat.le_of_lt k.isLt))
  let lin : (ι → F) →ₗ[F] S :=
    { toFun := fun c => ∑ p : ι, c p • gen p
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hspan_ev : ∀ (k : ℕ) (hk : k ≤ s) (Q : Polynomial R),
      (∀ t : ℕ, k ≤ t → Q.coeff t = 0) → ev Q ∈ LinearMap.range lin := by
    intro k
    induction k with
    | zero =>
      intro _ Q hQ
      have hQ0 : Q = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun t => hQ t (Nat.zero_le t))
      rw [hQ0, map_zero]
      exact Submodule.zero_mem _
    | succ k ih =>
      intro hk Q hQ
      have hk_lt : k < s := hk
      let c : R := Q.coeff k
      let Q' : Polynomial R := Q - Polynomial.C c * Dpoly k (Nat.le_of_lt hk_lt)
      have hQ'_lt : ∀ t : ℕ, k ≤ t → Q'.coeff t = 0 := by
        intro t ht
        simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        by_cases htk : t = k
        · subst htk
          have hlc : (Dpoly t (Nat.le_of_lt hk_lt)).coeff t = 1 := by
            calc (Dpoly t (Nat.le_of_lt hk_lt)).coeff t
                = (Dpoly t (Nat.le_of_lt hk_lt)).coeff
                    (Dpoly t (Nat.le_of_lt hk_lt)).natDegree := by
                  rw [hD_deg t (Nat.le_of_lt hk_lt)]
              _ = 1 := (hD_monic t (Nat.le_of_lt hk_lt)).leadingCoeff
          rw [hlc, mul_one, sub_self]
        · have hgt : k < t := lt_of_le_of_ne ht (Ne.symm htk)
          have hQt : Q.coeff t = 0 := hQ t (Nat.succ_le_of_lt hgt)
          have hDt : (Dpoly k (Nat.le_of_lt hk_lt)).coeff t = 0 := by
            apply Polynomial.coeff_eq_zero_of_natDegree_lt
            rw [hD_deg k (Nat.le_of_lt hk_lt)]
            exact hgt
          rw [hQt, hDt, mul_zero, sub_zero]
      have hQ'_mem : ev Q' ∈ LinearMap.range lin := ih (Nat.le_of_lt hk_lt) Q' hQ'_lt
      have hc_mem : inc c * ev (Dpoly k (Nat.le_of_lt hk_lt)) ∈ LinearMap.range lin := by
        have hcR : c.val ∈ Algebra.adjoin F ({A} : Set _) := c.property
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hcR
        rcases hcR with ⟨q, hq⟩
        let gk := g ⟨k, hk_lt⟩
        let r := q %ₘ gk
        have hkey_k : Polynomial.aeval A gk * (ev (Dpoly k (Nat.le_of_lt hk_lt))).val = 0 := by
          have hk' := hkey k (Nat.le_of_lt hk_lt)
          simpa only [hk_lt, ↓reduceDIte] using hk'
        have hrem_eq : inc c * ev (Dpoly k (Nat.le_of_lt hk_lt)) =
            ⟨Polynomial.aeval A r, hR_le_S (by
              change Polynomial.aeval A r ∈ Algebra.adjoin F ({A} : Set _)
              rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨r, rfl⟩)⟩ *
              ev (Dpoly k (Nat.le_of_lt hk_lt)) := by
          apply Subtype.ext
          change c.val * (ev (Dpoly k (Nat.le_of_lt hk_lt))).val =
            Polynomial.aeval A r * (ev (Dpoly k (Nat.le_of_lt hk_lt))).val
          have hdiv := Polynomial.modByMonic_add_div q gk
          have hq_eq : c.val = Polynomial.aeval A r +
              Polynomial.aeval A (q /ₘ gk) * Polynomial.aeval A gk := by
            conv_lhs => rw [← hq, ← hdiv]
            rw [mul_comm gk, map_add, map_mul]
            rfl
          rw [hq_eq, Matrix.add_mul, Matrix.mul_assoc, hkey_k, Matrix.mul_zero, add_zero]
        have hr_lt : ∀ t : ℕ, gk.natDegree ≤ t → r.coeff t = 0 := by
          intro t ht
          by_cases hr0 : r = 0
          · rw [hr0, Polynomial.coeff_zero]
          · apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have hdeg_lt : r.degree < (gk.natDegree : WithBot ℕ) := by
              have := Polynomial.degree_modByMonic_lt q (hg_monic ⟨k, hk_lt⟩)
              rwa [Polynomial.degree_eq_natDegree (hg_monic ⟨k, hk_lt⟩).ne_zero] at this
            exact lt_of_lt_of_le ((Polynomial.natDegree_lt_iff_degree_lt hr0).mpr hdeg_lt) ht
        have hr_sum : r = ∑ j : Fin gk.natDegree,
            Polynomial.C (r.coeff j.val) * Polynomial.X ^ j.val :=
          (poly_eq_sum_C_mul_X_pow_of_coeff_zero r hr_lt).symm
        let coef : ι → F := fun p =>
          if h : p.fst = ⟨k, hk_lt⟩ then r.coeff p.snd.val else 0
        refine ⟨coef, ?_⟩
        rw [hrem_eq]
        apply Subtype.ext
        change (∑ p : ι, coef p • gen p).val =
          Polynomial.aeval A r * (ev (Dpoly k (Nat.le_of_lt hk_lt))).val
        rw [show (∑ p : ι, coef p • gen p).val = ∑ p : ι, (coef p • gen p).val from
          map_sum S.val _ _, Fintype.sum_sigma,
          Finset.sum_eq_single (⟨k, hk_lt⟩ : Fin s)]
        · conv_rhs => rw [hr_sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [coef, ↓reduceDIte, gen, Subalgebra.coe_smul, Subalgebra.coe_mul,
            SubmonoidClass.coe_pow, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
        · intro k' _ hne
          refine Finset.sum_eq_zero fun j _ => ?_
          simp only [coef, hne, ↓reduceDIte, zero_smul, ZeroMemClass.coe_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hdecomp : ev Q = ev Q' + inc c * ev (Dpoly k (Nat.le_of_lt hk_lt)) := by
        have hQeq : Q = Q' + Polynomial.C c * Dpoly k (Nat.le_of_lt hk_lt) := by
          simp only [Q', sub_add_cancel]
        conv_lhs => rw [hQeq, map_add, map_mul, hev_C]
      rw [hdecomp]
      exact Submodule.add_mem _ hQ'_mem hc_mem
  have hlin_surj : Function.Surjective lin := by
    intro x
    obtain ⟨Q, rfl⟩ := hev_surj x
    have hDs_zero : ev (Dpoly s le_rfl) = 0 := by
      apply Subtype.ext
      have hs' := hkey s le_rfl
      simp only [lt_irrefl, ↓reduceDIte, map_one, Matrix.one_mul] at hs'
      exact hs'
    let Q₀ := Q %ₘ Dpoly s le_rfl
    have hev_eq : ev Q = ev Q₀ := by
      have hdiv := Polynomial.modByMonic_add_div Q (Dpoly s le_rfl)
      have h := congrArg ev hdiv
      rw [map_add, map_mul, hDs_zero, zero_mul, add_zero] at h
      exact h.symm
    have hQ₀_lt : ∀ t : ℕ, s ≤ t → Q₀.coeff t = 0 := by
      intro t ht
      by_cases h0 : Q₀ = 0
      · rw [h0, Polynomial.coeff_zero]
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hdeg_lt : Q₀.degree < (s : WithBot ℕ) := by
          have := Polynomial.degree_modByMonic_lt Q (hD_monic s le_rfl)
          rwa [Polynomial.degree_eq_natDegree (hD_monic s le_rfl).ne_zero, hD_deg s le_rfl] at this
        exact lt_of_lt_of_le ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg_lt) ht
    rw [hev_eq]
    exact hspan_ev s le_rfl Q₀ hQ₀_lt
  have hle : Module.finrank F S ≤ N :=
    (finrank_le_card_of_surjective_fin lin hlin_surj).trans (le_of_eq hcard_ι)
  exact hle

/-- M. Gerstenhaber's (1961) commuting-matrices theorem over EVERY field `F` (finite or infinite,
arbitrary characteristic, including `n = 0`): any two commuting `n × n` matrices generate a
unital `F`-subalgebra of dimension at most `n`. -/
theorem gerstenhaber_commuting_finrank_le (F : Type u) [Field F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) (hcomm : A * B = B * A) :
    Module.finrank F (Algebra.adjoin F ({A, B} : Set (Matrix (Fin n) (Fin n) F))) ≤ n := by
  have hspec := (invariantFactors_spec F A).left
  set fs := invariantFactors F A
  rcases hspec with ⟨hmonic, hdeg, hsum, hchain, P, hP, hPA⟩
  obtain ⟨P', _, hP'P, hPP'⟩ := exists_inv_of_isUnit_det hP
  let φ₁ := conjAlgEquiv P P' hP'P hPP'
  let φ : Matrix (Fin n) (Fin n) F ≃ₐ[F]
      Matrix (Fin (fs.map Polynomial.natDegree).sum) (Fin (fs.map Polynomial.natDegree).sum) F :=
    φ₁.trans (Matrix.reindexAlgEquiv F F (finCongr hsum.symm))
  have hφA : φ A = companionBlockDiag fs := by
    have h1 : φ₁ A = (companionBlockDiag fs).submatrix (finCongr hsum.symm)
        (finCongr hsum.symm) := by
      change P * A * P' = _
      rw [hPA, Matrix.mul_assoc, hPP', Matrix.mul_one]
    change Matrix.reindex (finCongr hsum.symm) (finCongr hsum.symm) (φ₁ A) = _
    rw [h1, Matrix.reindex_apply, Matrix.submatrix_submatrix]
    ext i j
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply]
  have hcomm' : companionBlockDiag fs * φ B = φ B * companionBlockDiag fs := by
    rw [← hφA, ← map_mul, ← map_mul, hcomm]
  rw [finrank_adjoin_pair_of_algEquiv φ A B, hφA]
  calc Module.finrank F (Algebra.adjoin F ({companionBlockDiag fs, φ B} : Set _))
      ≤ (fs.map Polynomial.natDegree).sum :=
        gerstenhaber_companionBlockDiag fs hmonic hdeg hchain (φ B) hcomm'
    _ = n := hsum

private lemma split_factor_of_isRoot {K : Type*} [Field K] (r : K) (p : Polynomial K)
    (hp : p ≠ 0) (hroot : p.IsRoot r) :
    ∃ (m : ℕ) (g : Polynomial K),
      1 ≤ m ∧ g.eval r ≠ 0 ∧ p = (Polynomial.X - Polynomial.C r) ^ m * g := by
  have haux : ∀ (d : ℕ) (p : Polynomial K), p.natDegree ≤ d → p ≠ 0 → p.IsRoot r →
      ∃ (m : ℕ) (g : Polynomial K),
        1 ≤ m ∧ g.eval r ≠ 0 ∧ p = (Polynomial.X - Polynomial.C r) ^ m * g := by
    intro d
    induction d with
    | zero =>
      intro p hdeg hp0 hrt
      have hd0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
      have hC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have h0 : p.coeff 0 = 0 := by
        have := hrt
        rw [hC, Polynomial.IsRoot, Polynomial.eval_C] at this
        exact this
      rw [hC, h0, map_zero] at hp0
      exact absurd rfl hp0
    | succ d ih =>
      intro p hdeg hp0 hrt
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hrt
      have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hp0 hq
      have hlin_monic : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
      have hq_deg : q.natDegree ≤ d := by
        have h1 := congrArg Polynomial.natDegree hq
        rw [hlin_monic.natDegree_mul' hq0, Polynomial.natDegree_X_sub_C] at h1
        omega
      by_cases hqrt : q.IsRoot r
      · obtain ⟨m, g, hm, hg, hqeq⟩ := ih q hq_deg hq0 hqrt
        refine ⟨m + 1, g, by omega, hg, ?_⟩
        rw [hq, hqeq, pow_succ', mul_assoc]
      · exact ⟨1, q, le_rfl, hqrt, by rw [pow_one, hq]⟩
  exact haux p.natDegree p le_rfl hp hroot

private lemma isCoprime_X_sub_C_pow_of_eval_ne_zero {K : Type*} [Field K] (r : K)
    (g : Polynomial K) (hg : g.eval r ≠ 0) (m : ℕ) :
    IsCoprime ((Polynomial.X - Polynomial.C r) ^ m) g := by
  have h1 : IsCoprime (Polynomial.X - Polynomial.C r) g := by
    have hdiv := Polynomial.modByMonic_add_div g (Polynomial.X - Polynomial.C r)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
    refine ⟨-Polynomial.C (g.eval r)⁻¹ * (g /ₘ (Polynomial.X - Polynomial.C r)),
      Polynomial.C (g.eval r)⁻¹, ?_⟩
    calc (-Polynomial.C (g.eval r)⁻¹ * (g /ₘ (Polynomial.X - Polynomial.C r))) *
          (Polynomial.X - Polynomial.C r) + Polynomial.C (g.eval r)⁻¹ * g
        = Polynomial.C (g.eval r)⁻¹ *
            (g - (Polynomial.X - Polynomial.C r) * (g /ₘ (Polynomial.X - Polynomial.C r))) := by
          ring
      _ = Polynomial.C (g.eval r)⁻¹ * Polynomial.C (g.eval r) := by
          congr 1
          exact sub_eq_of_eq_add hdiv.symm
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hg, map_one]
  exact h1.pow_left

private lemma schur_split_ineq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a ^ 2 / 4 + 1) + (b ^ 2 / 4 + 1) ≤ (a + b) ^ 2 / 4 + 1 := by
  have hsq : 4 * (a ^ 2 / 4) + 4 * (b ^ 2 / 4) + 4 ≤ (a + b) ^ 2 := by
    have ha4 : 4 * (a ^ 2 / 4) ≤ a ^ 2 := Nat.mul_div_le (a ^ 2) 4
    have hb4 : 4 * (b ^ 2 / 4) ≤ b ^ 2 := Nat.mul_div_le (b ^ 2) 4
    by_cases h11 : a = 1 ∧ b = 1
    · rcases h11 with ⟨rfl, rfl⟩; decide
    · have h2ab : 4 ≤ 2 * a * b := by
        have : 2 ≤ a ∨ 2 ≤ b := by omega
        rcases this with h2 | h2 <;> nlinarith
      nlinarith
  have hdiv := Nat.div_le_div_right (c := 4) hsq
  have hlhs : (4 * (a ^ 2 / 4) + 4 * (b ^ 2 / 4) + 4) / 4 = a ^ 2 / 4 + b ^ 2 / 4 + 1 := by omega
  omega

private lemma exists_eigenvector_of_charpoly_isRoot {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {r : K} (hr : A.charpoly.IsRoot r) :
    ∃ x : Fin n → K, x ≠ 0 ∧ (A - r • (1 : Matrix (Fin n) (Fin n) K)).mulVec x = 0 := by
  have hdet0 : (Matrix.scalar (Fin n) r - A).det = 0 := by
    rw [← Matrix.eval_charpoly, hr]
  have hker_ne : LinearMap.ker (Matrix.scalar (Fin n) r - A).mulVecLin ≠ ⊥ := by
    intro hbot
    obtain ⟨e, he⟩ := LinearMap.exists_leftInverse_of_injective _ hbot
    let Lmat := LinearMap.toMatrix' e
    have hLA : Lmat * (Matrix.scalar (Fin n) r - A) = 1 := by
      have h_eq : (Lmat * (Matrix.scalar (Fin n) r - A)).mulVecLin =
          (1 : Matrix (Fin n) (Fin n) K).mulVecLin := by
        rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.mulVecLin_toMatrix']
        exact he
      exact Matrix.toLin'.injective h_eq
    exact Matrix.det_ne_zero_of_left_inverse hLA hdet0
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨x, hx0, ?_⟩
  have hx' : (Matrix.scalar (Fin n) r - A).mulVec x = 0 := hx
  have hneg : A - r • (1 : Matrix (Fin n) (Fin n) K) = -(Matrix.scalar (Fin n) r - A) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs <;> ring
  rw [hneg, Matrix.neg_mulVec, hx', neg_zero]

private lemma schur_jacobson_isAlgClosed (K : Type v) [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) (𝒜 : Subalgebra K (Matrix (Fin n) (Fin n) K)),
      (∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X * Y = Y * X) →
      Module.finrank K 𝒜 ≤ n ^ 2 / 4 + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒜 hcomm
    by_cases hn0 : n = 0
    · subst hn0
      have _ : Subsingleton 𝒜 := inferInstance
      rw [Module.finrank_zero_of_subsingleton]
      exact Nat.zero_le _
    by_cases hn1 : n = 1
    · subst hn1
      have hle : Module.finrank K 𝒜 ≤ Module.finrank K (Matrix (Fin 1) (Fin 1) K) :=
        Submodule.finrank_le 𝒜.toSubmodule
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at hle
      omega
    have hn2 : 2 ≤ n := by omega
    have hn1_pos : 1 ≤ n := by omega
    have _ : Nontrivial (Matrix (Fin n) (Fin n) K) := by
      refine ⟨⟨0, 1, fun h => ?_⟩⟩
      have h0 := congrFun (congrFun h ⟨0, hn1_pos⟩) ⟨0, hn1_pos⟩
      simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h0
      exact zero_ne_one h0
    by_cases hlocal : ∀ A ∈ 𝒜, ∃ r : K, A.charpoly = (Polynomial.X - Polynomial.C r) ^ n
    · -- Local case: Gustafson's (1976) Nakayama injection
      let _ : CommRing 𝒜 :=
        { (inferInstance : Ring 𝒜) with
          mul_comm := fun X Y => Subtype.ext (hcomm X.val X.property Y.val Y.property) }
      have hnilp_char : ∀ A ∈ 𝒜, ∃ r : K, (A - r • (1 : Matrix (Fin n) (Fin n) K)) ^ n = 0 := by
        intro A hA
        obtain ⟨r, hr⟩ := hlocal A hA
        refine ⟨r, ?_⟩
        have hch := Matrix.aeval_self_charpoly A
        rw [hr, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one] at hch
        exact hch
      have hadd_nilp : ∀ {N₁ N₂ : Matrix (Fin n) (Fin n) K}, N₁ ∈ 𝒜 → N₂ ∈ 𝒜 →
          N₁ ^ n = 0 → N₂ ^ n = 0 → (N₁ + N₂) ^ n = 0 := by
        intro N₁ N₂ hN₁ hN₂ h1 h2
        have hc12 : Commute N₁ N₂ := hcomm N₁ hN₁ N₂ hN₂
        have h2n : (N₁ + N₂) ^ (2 * n) = 0 := by
          rw [hc12.add_pow]
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk_le : k ≤ 2 * n := Finset.mem_range_succ_iff.mp hk
          by_cases hkn : n ≤ k
          · have hpow1 : N₁ ^ k = 0 := by
              rw [← Nat.add_sub_of_le hkn, pow_add, h1, Matrix.zero_mul]
            rw [hpow1, Matrix.zero_mul, Matrix.zero_mul]
          · have hkn' : n ≤ 2 * n - k := by omega
            have hpow2 : N₂ ^ (2 * n - k) = 0 := by
              rw [← Nat.add_sub_of_le hkn', pow_add, h2, Matrix.zero_mul]
            rw [hpow2, Matrix.mul_zero, Matrix.zero_mul]
        obtain ⟨r, hr⟩ := hnilp_char (N₁ + N₂) (Subalgebra.add_mem 𝒜 hN₁ hN₂)
        have hsum_mem : N₁ + N₂ ∈ 𝒜 := Subalgebra.add_mem 𝒜 hN₁ hN₂
        have hsub_mem : N₁ + N₂ - r • 1 ∈ 𝒜 :=
          Subalgebra.sub_mem 𝒜 hsum_mem (Subalgebra.smul_mem 𝒜 (Subalgebra.one_mem 𝒜) r)
        have hcm : Commute (N₁ + N₂) (-(N₁ + N₂ - r • (1 : Matrix (Fin n) (Fin n) K))) :=
          Commute.neg_right (hcomm _ hsum_mem _ hsub_mem)
        have hr_zero : r = 0 := by
          have hr_eq : r • (1 : Matrix (Fin n) (Fin n) K) =
              (N₁ + N₂) + -(N₁ + N₂ - r • 1) := by abel
          have hr_pow : (r • (1 : Matrix (Fin n) (Fin n) K)) ^ (3 * n) = 0 := by
            rw [hr_eq, hcm.add_pow]
            refine Finset.sum_eq_zero fun k hk => ?_
            have hk_le : k ≤ 3 * n := Finset.mem_range_succ_iff.mp hk
            by_cases hk2n : 2 * n ≤ k
            · have hp1 : (N₁ + N₂) ^ k = 0 := by
                rw [← Nat.add_sub_of_le hk2n, pow_add, h2n, Matrix.zero_mul]
              rw [hp1, Matrix.zero_mul, Matrix.zero_mul]
            · have hkn' : n ≤ 3 * n - k := by omega
              have hbase : (N₁ + N₂ - r • (1 : Matrix (Fin n) (Fin n) K)) ^ (3 * n - k) = 0 := by
                rw [← Nat.add_sub_of_le hkn', pow_add, hr, Matrix.zero_mul]
              have hp2 : (-(N₁ + N₂ - r • (1 : Matrix (Fin n) (Fin n) K))) ^ (3 * n - k) = 0 := by
                rw [neg_pow, hbase, mul_zero]
              rw [hp2, Matrix.mul_zero, Matrix.zero_mul]
          rw [← Algebra.algebraMap_eq_smul_one, ← map_pow, Algebra.algebraMap_eq_smul_one] at hr_pow
          have h00 := congrFun (congrFun hr_pow ⟨0, hn1_pos⟩) ⟨0, hn1_pos⟩
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
            Matrix.zero_apply] at h00
          exact eq_zero_of_pow_eq_zero h00
        rw [hr_zero, zero_smul, sub_zero] at hr
        exact hr
      let 𝒩 : Submodule K 𝒜 :=
        { carrier := {N : 𝒜 | N.val ^ n = 0}
          add_mem' := fun {N₁ N₂} h₁ h₂ => hadd_nilp N₁.property N₂.property h₁ h₂
          zero_mem' := zero_pow hn0
          smul_mem' := fun c {N} hN => by
            change (c • N.val) ^ n = 0
            rw [smul_pow, hN, smul_zero] }
      have h𝒜_decomp : (⊤ : Submodule K 𝒜) ≤ Submodule.span K {(1 : 𝒜)} ⊔ 𝒩 := by
        intro A _
        obtain ⟨r, hr⟩ := hnilp_char A.val A.property
        have hdecomp : A = r • (1 : 𝒜) + (A - r • (1 : 𝒜)) := (add_sub_cancel _ _).symm
        rw [hdecomp]
        exact Submodule.add_mem_sup
          (Submodule.smul_mem _ r (Submodule.subset_span rfl)) hr
      have hdim_𝒜_le : Module.finrank K 𝒜 ≤ 1 + Module.finrank K 𝒩 := by
        have htop_eq : Submodule.span K {(1 : 𝒜)} ⊔ 𝒩 = ⊤ := top_unique h𝒜_decomp
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {(1 : 𝒜)}) 𝒩
        rw [htop_eq, finrank_top] at hsup
        have h1 : Module.finrank K (Submodule.span K {(1 : 𝒜)}) ≤ 1 := by
          let f1 : (Fin 1 → K) →ₗ[K] Submodule.span K {(1 : 𝒜)} :=
            { toFun := fun c => ⟨c 0 • (1 : 𝒜), Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
              map_add' := fun a b => Subtype.ext (add_smul (a 0) (b 0) 1)
              map_smul' := fun t a => Subtype.ext (mul_smul t (a 0) 1) }
          have hsurj1 : Function.Surjective f1 := by
            rintro ⟨x, hx⟩
            rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
            exact ⟨fun _ => c, rfl⟩
          have hcard1 := finrank_le_card_of_surjective_fin f1 hsurj1
          rwa [Fintype.card_fin] at hcard1
        omega
      let W : Submodule K (Fin n → K) :=
        Submodule.span K {y : Fin n → K | ∃ (N : 𝒩) (x : Fin n → K), N.val.val.mulVec x = y}
      set q := Module.finrank K W
      have hq_le : q ≤ n := by
        have h := Submodule.finrank_le W
        rwa [Module.finrank_fin_fun] at h
      set p := n - q
      have hquot_dim : Module.finrank K ((Fin n → K) ⧸ W) = p := by
        have h := Submodule.finrank_quotient_add_finrank W
        rw [Module.finrank_fin_fun] at h
        omega
      let bQ : Module.Basis (Fin p) K ((Fin n → K) ⧸ W) :=
        (Module.finBasis K ((Fin n → K) ⧸ W)).reindex (finCongr hquot_dim)
      have hlift : ∀ i : Fin p, ∃ v : Fin n → K, Submodule.Quotient.mk v = bQ i :=
        fun i => Submodule.Quotient.mk_surjective W (bQ i)
      choose v hv using hlift
      let V𝒜 : Submodule K (Fin n → K) :=
        Submodule.span K {y : Fin n → K | ∃ (A : 𝒜) (i : Fin p), A.val.mulVec (v i) = y}
      have hV𝒜_inv : ∀ (A : 𝒜) (x : Fin n → K), x ∈ V𝒜 → A.val.mulVec x ∈ V𝒜 := by
        intro A x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨B, i, rfl⟩
          rw [Matrix.mulVec_mulVec]
          exact Submodule.subset_span ⟨A * B, i, rfl⟩
        · rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
        · intro x y _ _ hx' hy'
          rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx' hy'
        · intro c x _ hx'
          rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx'
      have hV𝒜_sup_W : V𝒜 ⊔ W = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hrep : Submodule.Quotient.mk (p := W) x =
            ∑ i : Fin p, (bQ.repr (Submodule.Quotient.mk x) i) • bQ i :=
          (bQ.sum_repr _).symm
        let u : Fin n → K := ∑ i : Fin p, (bQ.repr (Submodule.Quotient.mk x) i) • v i
        have hu_mem : u ∈ V𝒜 := by
          refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
          exact Submodule.subset_span ⟨1, i, Matrix.one_mulVec (v i)⟩
        have hdiff_mem : x - u ∈ W := by
          rw [← Submodule.Quotient.mk_eq_zero W]
          have hsub : Submodule.Quotient.mk (p := W) (x - u) =
              Submodule.Quotient.mk (p := W) x - Submodule.Quotient.mk (p := W) u :=
            map_sub (Submodule.mkQ W) x u
          rw [hsub, sub_eq_zero, hrep]
          have hsum_mk : Submodule.Quotient.mk (p := W) u =
              ∑ i : Fin p, (bQ.repr (Submodule.Quotient.mk x) i) • bQ i := by
            change Submodule.mkQ W u = _
            simp only [u, map_sum, map_smul]
            refine Finset.sum_congr rfl fun i _ => by rw [← hv i]; rfl
          rw [hsum_mk]
        have hxeq : x = u + (x - u) := (add_sub_cancel u x).symm
        rw [hxeq]
        exact Submodule.add_mem_sup hu_mem hdiff_mem
      let Wpow : ℕ → Submodule K (Fin n → K) :=
        Nat.rec ⊤ fun _ prev => Submodule.span K
          {y : Fin n → K | ∃ (N : 𝒩) (x : Fin n → K), x ∈ prev ∧ N.val.val.mulVec x = y}
      have hV𝒜_sup_Wpow : ∀ k : ℕ, V𝒜 ⊔ Wpow k = ⊤ := by
        intro k
        induction k with
        | zero => exact sup_top_eq V𝒜
        | succ k ih =>
          rw [← hV𝒜_sup_W]
          refine le_antisymm ?_ (sup_le le_sup_left ?_)
          · exact le_top.trans (hV𝒜_sup_W.symm ▸ le_rfl)
          · rw [Submodule.span_le]
            rintro _ ⟨N, x, rfl⟩
            have hx : x ∈ V𝒜 ⊔ Wpow k := by rw [ih]; trivial
            rcases Submodule.mem_sup.mp hx with ⟨u, hu, w, hw, rfl⟩
            rw [Matrix.mulVec_add]
            exact Submodule.add_mem_sup (hV𝒜_inv N.val u hu)
              (Submodule.subset_span ⟨N, w, hw, rfl⟩)
      set m := Module.finrank K 𝒩
      let bN : Module.Basis (Fin m) K 𝒩 := Module.finBasis K 𝒩
      have hWpow_le_prod : ∀ (k : ℕ), Wpow k ≤ Submodule.span K
          {y : Fin n → K | ∃ (idx : Fin k → Fin m) (x : Fin n → K),
            (∏ r : Fin k, (bN (idx r)).val).val.mulVec x = y} := by
        intro k
        induction k with
        | zero =>
          intro x _
          exact Submodule.subset_span ⟨Fin.elim0, x, by
            simp only [Finset.univ_eq_empty, Finset.prod_empty, OneMemClass.coe_one,
              Matrix.one_mulVec]⟩
        | succ k ih =>
          rw [Submodule.span_le]
          rintro _ ⟨N, x, hx, rfl⟩
          have hx' := ih hx
          have hN_rep : N.val.val = ∑ t : Fin m, (bN.repr N t) • (bN t).val.val := by
            have h := congrArg (fun z : 𝒩 => z.val.val) (bN.sum_repr N).symm
            rw [show (∑ t : Fin m, bN.repr N t • bN t).val =
                ∑ t : Fin m, (bN.repr N t • bN t).val from map_sum 𝒩.subtype _ _,
              show (∑ t : Fin m, (bN.repr N t • bN t).val).val =
                ∑ t : Fin m, (bN.repr N t • bN t).val.val from map_sum 𝒜.val _ _] at h
            exact h
          rw [hN_rep, Matrix.sum_mulVec]
          refine Submodule.sum_mem _ fun t _ => ?_
          rw [Matrix.smul_mulVec]
          refine Submodule.smul_mem _ _ ?_
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
          · rintro _ ⟨idx, z, rfl⟩
            rw [Matrix.mulVec_mulVec]
            let idx' : Fin (k + 1) → Fin m := Fin.cons t idx
            refine Submodule.subset_span ⟨idx', z, ?_⟩
            rw [Fin.prod_univ_succ]
            rfl
          · rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
          · intro a b _ _ ha hb
            rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb
          · intro c a _ ha
            rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c ha
      have hWpow_bot : Wpow (m * n + 1) = ⊥ := by
        rw [eq_bot_iff]
        refine (hWpow_le_prod (m * n + 1)).trans ?_
        rw [Submodule.span_le]
        rintro _ ⟨idx, x, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_bot]
        have hfiber : ∃ t : Fin m,
            n ≤ (Finset.univ.filter fun r : Fin (m * n + 1) => idx r = t).card := by
          by_contra hall
          push Not at hall
          have hsum_le : ∑ t : Fin m,
              (Finset.univ.filter fun r : Fin (m * n + 1) => idx r = t).card ≤ m * n := by
            calc ∑ t : Fin m,
                  (Finset.univ.filter fun r : Fin (m * n + 1) => idx r = t).card
                ≤ ∑ _t : Fin m, n := Finset.sum_le_sum fun t _ => Nat.le_of_lt (hall t)
              _ = m * n := by simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
          have hcard := Finset.card_eq_sum_card_fiberwise
            (f := idx) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
          rw [Finset.card_fin] at hcard
          omega
        rcases hfiber with ⟨t, ht⟩
        let S_t : Finset (Fin (m * n + 1)) := Finset.univ.filter fun r => idx r = t
        have hprod_zero : (∏ r : Fin (m * n + 1), (bN (idx r)).val).val = 0 := by
          have h1 : (∏ r : Fin (m * n + 1), (bN (idx r)).val) =
              (∏ r ∈ S_t, (bN (idx r)).val) * (∏ r ∈ Finset.univ \ S_t, (bN (idx r)).val) := by
            have := Finset.prod_union (s₁ := S_t) (s₂ := Finset.univ \ S_t)
              Finset.disjoint_sdiff (f := fun r => (bN (idx r)).val)
            rw [Finset.union_sdiff_of_subset (Finset.subset_univ S_t)] at this
            exact this
          have hSt_pow : (∏ r ∈ S_t, (bN (idx r)).val) = (bN t).val ^ S_t.card := by
            have hconst : ∀ r ∈ S_t, (bN (idx r)).val = (bN t).val := by
              intro r hr
              rw [(Finset.mem_filter.mp hr).right]
            rw [Finset.prod_congr rfl hconst, Finset.prod_const]
          have hpow0 : ((bN t).val ^ S_t.card).val = 0 := by
            rw [SubmonoidClass.coe_pow, ← Nat.add_sub_of_le ht, pow_add, (bN t).property,
              Matrix.zero_mul]
          rw [h1, hSt_pow, Subalgebra.coe_mul, hpow0, Matrix.zero_mul]
        rw [hprod_zero, Matrix.zero_mulVec]
      have hV𝒜_top : V𝒜 = ⊤ := by
        have h := hV𝒜_sup_Wpow (m * n + 1)
        rw [hWpow_bot, sup_bot_eq] at h
        exact h
      let Φ : 𝒩 →ₗ[K] (Fin p → W) :=
        { toFun := fun N i => ⟨N.val.val.mulVec (v i), Submodule.subset_span ⟨N, v i, rfl⟩⟩
          map_add' := fun N₁ N₂ => by
            ext i j
            simp only [Submodule.coe_add, Subalgebra.coe_add, Matrix.add_mulVec, Pi.add_apply]
          map_smul' := fun c N => by
            ext i j
            simp only [Submodule.coe_smul, Subalgebra.coe_smul, Matrix.smul_mulVec,
              RingHom.id_apply, Pi.smul_apply] }
      have hΦ_inj : Function.Injective Φ := by
        refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_)
        intro N hN
        rw [LinearMap.mem_ker] at hN
        have hNv : ∀ i : Fin p, N.val.val.mulVec (v i) = 0 := fun i =>
          congrArg Subtype.val (congrFun hN i)
        have hN_all : ∀ x : Fin n → K, N.val.val.mulVec x = 0 := by
          intro x
          have hx : x ∈ V𝒜 := by rw [hV𝒜_top]; trivial
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨A, i, rfl⟩
            rw [Matrix.mulVec_mulVec, hcomm N.val.val N.val.property A.val A.property,
              ← Matrix.mulVec_mulVec, hNv i, Matrix.mulVec_zero]
          · exact Matrix.mulVec_zero _
          · intro a b _ _ ha hb; rw [Matrix.mulVec_add, ha, hb, add_zero]
          · intro c a _ ha; rw [Matrix.mulVec_smul, ha, smul_zero]
        rw [Submodule.mem_bot]
        apply Subtype.ext
        apply Subtype.ext
        ext a b
        have hcol := congrFun (hN_all (Pi.single b 1)) a
        simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, Matrix.zero_apply,
          ZeroMemClass.coe_zero] using hcol
      have hdim_𝒩_le : Module.finrank K 𝒩 ≤ p * q := by
        have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle
        exact hle
      have hpq_le : p * q ≤ n ^ 2 / 4 := by
        have h4 : 4 * (p * q) ≤ n ^ 2 := by
          have hpq : p + q = n := Nat.sub_add_cancel hq_le
          have hpq_z : (p : ℤ) + (q : ℤ) = (n : ℤ) := by exact_mod_cast hpq
          have h4z : (4 : ℤ) * ((p : ℤ) * (q : ℤ)) ≤ (n : ℤ) ^ 2 := by
            nlinarith [sq_nonneg ((p : ℤ) - (q : ℤ))]
          exact_mod_cast h4z
        have hdiv := Nat.div_le_div_right (c := 4) h4
        simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] using hdiv
      omega
    · -- Split case: some A ∈ 𝒜 has a nontrivial coprime factorization of its charpoly
      push Not at hlocal
      rcases hlocal with ⟨A, hA, hnotpow⟩
      have hcp_deg : A.charpoly.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic A).ne_zero,
          Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        exact fun h => hn0 (Nat.cast_inj.mp h)
      obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root A.charpoly hcp_deg
      obtain ⟨m, g, hm1, hg_eval, hfac⟩ :=
        split_factor_of_isRoot r A.charpoly (Matrix.charpoly_monic A).ne_zero hr_root
      have hg_ne : g ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hfac; exact (Matrix.charpoly_monic A).ne_zero hfac
      have hpow_monic : ((Polynomial.X - Polynomial.C r) ^ m).Monic :=
        (Polynomial.monic_X_sub_C r).pow m
      have hdeg_sum : m + g.natDegree = n := by
        have h1 := congrArg Polynomial.natDegree hfac
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hpow_monic.natDegree_mul' hg_ne,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
        exact h1.symm
      have hg_pos : 1 ≤ g.natDegree := by
        by_contra hg0
        have hgd : g.natDegree = 0 := by omega
        have hg_monic : g.Monic := by
          have hlc := congrArg Polynomial.leadingCoeff hfac
          rw [(Matrix.charpoly_monic A).leadingCoeff, Polynomial.leadingCoeff_mul,
            hpow_monic.leadingCoeff, one_mul] at hlc
          exact hlc.symm
        have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_monic hgd
        have hmn : m = n := by omega
        rw [hg1, mul_one, hmn] at hfac
        exact hnotpow r hfac
      let f₁ : Polynomial K := (Polynomial.X - Polynomial.C r) ^ m
      have hcop : IsCoprime f₁ g := isCoprime_X_sub_C_pow_of_eval_ne_zero r g hg_eval m
      rcases hcop with ⟨u, v, huv⟩
      let V₁ : Submodule K (Fin n → K) := LinearMap.ker (Polynomial.aeval A f₁).mulVecLin
      let V₂ : Submodule K (Fin n → K) := LinearMap.ker (Polynomial.aeval A g).mulVecLin
      have hinf : V₁ ⊓ V₂ = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hx₁, hx₂⟩
        rw [Submodule.mem_bot]
        have hx1 : (Polynomial.aeval A f₁).mulVec x = 0 := hx₁
        have hx2 : (Polynomial.aeval A g).mulVec x = 0 := hx₂
        have h1 : (Polynomial.aeval A (u * f₁ + v * g)).mulVec x = x := by
          rw [huv, map_one, Matrix.one_mulVec]
        rw [map_add, map_mul, map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hx1, hx2, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at h1
        exact h1.symm
      have hsup : V₁ ⊔ V₂ = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have h1 : x = (Polynomial.aeval A (v * g)).mulVec x +
            (Polynomial.aeval A (u * f₁)).mulVec x := by
          rw [← Matrix.add_mulVec, ← map_add, add_comm, huv, map_one, Matrix.one_mulVec]
        rw [h1]
        have hmem1 : (Polynomial.aeval A (v * g)).mulVec x ∈ V₁ := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul]
          have hcomm_p : f₁ * (v * g) = v * (f₁ * g) := by ring
          rw [hcomm_p, ← hfac, map_mul, Matrix.aeval_self_charpoly A, Matrix.mul_zero,
            Matrix.zero_mulVec]
        have hmem2 : (Polynomial.aeval A (u * f₁)).mulVec x ∈ V₂ := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul]
          have hcomm_p : g * (u * f₁) = u * (f₁ * g) := by ring
          rw [hcomm_p, ← hfac, map_mul, Matrix.aeval_self_charpoly A, Matrix.mul_zero,
            Matrix.zero_mulVec]
        exact Submodule.add_mem_sup hmem1 hmem2
      have hV₁_nontriv : 1 ≤ Module.finrank K V₁ := by
        obtain ⟨x, hx0, hxA⟩ := exists_eigenvector_of_charpoly_isRoot hr_root
        have hxV₁ : x ∈ V₁ := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          have hpow_m : f₁ = (Polynomial.X - Polynomial.C r) ^ (m - 1) *
              (Polynomial.X - Polynomial.C r) := by
            rw [← pow_succ, Nat.sub_add_cancel hm1]
          rw [hpow_m, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, ← Matrix.mulVec_mulVec, hxA, Matrix.mulVec_zero]
        have hpos : 0 < Module.finrank K V₁ := by
          by_contra h0
          have hbot : V₁ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          rw [hbot, Submodule.mem_bot] at hxV₁
          exact hx0 hxV₁
        exact hpos
      have hV₂_nontriv : 1 ≤ Module.finrank K V₂ := by
        have hg_deg_ne : g.degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hg_ne]
          exact fun h => by have : g.natDegree = 0 := Nat.cast_inj.mp h; omega
        obtain ⟨s, hs_root⟩ := IsAlgClosed.exists_root g hg_deg_ne
        have hs_cp : A.charpoly.IsRoot s := by
          rw [Polynomial.IsRoot, hfac, Polynomial.eval_mul, hs_root, mul_zero]
        obtain ⟨x, hx0, hxA⟩ := exists_eigenvector_of_charpoly_isRoot hs_cp
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hs_root
        have hxV₂ : x ∈ V₂ := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hq, mul_comm, map_mul, map_sub,
            Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
            ← Matrix.mulVec_mulVec, hxA, Matrix.mulVec_zero]
        have hpos : 0 < Module.finrank K V₂ := by
          by_contra h0
          have hbot : V₂ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          rw [hbot, Submodule.mem_bot] at hxV₂
          exact hx0 hxV₂
        exact hpos
      set a := Module.finrank K V₁
      set b := Module.finrank K V₂
      have hab_sum : a + b = n := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
        rw [hsup, hinf, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at h
        exact h.symm
      have ha_lt : a < n := by omega
      have hb_lt : b < n := by omega
      have hinv : ∀ (B : 𝒜) (p : Polynomial K) (x : Fin n → K),
          (Polynomial.aeval A p).mulVec x = 0 →
          (Polynomial.aeval A p).mulVec (B.val.mulVec x) = 0 := by
        intro B p x hx
        have hcomm_p : Polynomial.aeval A p * B.val = B.val * Polynomial.aeval A p := by
          have hp_mem : Polynomial.aeval A p ∈ 𝒜 := by
            have hle : Algebra.adjoin K ({A} : Set _) ≤ 𝒜 :=
              Algebra.adjoin_le (Set.singleton_subset_iff.mpr hA)
            exact hle (by
              rw [Algebra.adjoin_singleton_eq_range_aeval]
              exact ⟨p, rfl⟩)
          exact hcomm _ hp_mem B.val B.property
        rw [Matrix.mulVec_mulVec, hcomm_p, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
      let b₁ : Module.Basis (Fin a) K V₁ := Module.finBasis K V₁
      let b₂ : Module.Basis (Fin b) K V₂ := Module.finBasis K V₂
      let restrictAlg : ∀ (U : Submodule K (Fin n → K))
          (_ : ∀ (B : 𝒜) (x : Fin n → K), x ∈ U → B.val.mulVec x ∈ U),
          𝒜 →ₐ[K] Module.End K U := fun U hU =>
        { toFun := fun B =>
            { toFun := fun x => ⟨B.val.mulVec x.val, hU B x.val x.property⟩
              map_add' := fun x y => Subtype.ext (Matrix.mulVec_add B.val x.val y.val)
              map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul B.val c x.val) }
          map_one' := by ext x i; exact congrFun (Matrix.one_mulVec x.val) i
          map_mul' := fun B₁ B₂ => by
            ext x i; exact congrFun (Matrix.mulVec_mulVec x.val B₁.val B₂.val).symm i
          map_zero' := by ext x i; exact congrFun (Matrix.zero_mulVec x.val) i
          map_add' := fun B₁ B₂ => by
            ext x i; exact congrFun (Matrix.add_mulVec B₁.val B₂.val x.val) i
          commutes' := fun c => by
            ext x i
            simp only [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, OneMemClass.coe_one,
              Matrix.smul_mulVec, Matrix.one_mulVec, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply]
            rfl }
      let ρ₁ : 𝒜 →ₐ[K] Matrix (Fin a) (Fin a) K :=
        (LinearMap.toMatrixAlgEquiv b₁).toAlgHom.comp (restrictAlg V₁ (fun B => hinv B f₁))
      let ρ₂ : 𝒜 →ₐ[K] Matrix (Fin b) (Fin b) K :=
        (LinearMap.toMatrixAlgEquiv b₂).toAlgHom.comp (restrictAlg V₂ (fun B => hinv B g))
      have hcomm₁ : ∀ X ∈ ρ₁.range, ∀ Y ∈ ρ₁.range, X * Y = Y * X := by
        rintro _ ⟨B₁, rfl⟩ _ ⟨B₂, rfl⟩
        rw [← map_mul, ← map_mul, show B₁ * B₂ = B₂ * B₁ from
          Subtype.ext (hcomm B₁.val B₁.property B₂.val B₂.property)]
      have hcomm₂ : ∀ X ∈ ρ₂.range, ∀ Y ∈ ρ₂.range, X * Y = Y * X := by
        rintro _ ⟨B₁, rfl⟩ _ ⟨B₂, rfl⟩
        rw [← map_mul, ← map_mul, show B₁ * B₂ = B₂ * B₁ from
          Subtype.ext (hcomm B₁.val B₁.property B₂.val B₂.property)]
      have hle₁ := ih a ha_lt ρ₁.range hcomm₁
      have hle₂ := ih b hb_lt ρ₂.range hcomm₂
      let pairMap : 𝒜 →ₗ[K] (ρ₁.range × ρ₂.range) :=
        { toFun := fun B => (⟨ρ₁ B, ⟨B, rfl⟩⟩, ⟨ρ₂ B, ⟨B, rfl⟩⟩)
          map_add' := fun B₁ B₂ => by
            apply Prod.ext <;> apply Subtype.ext <;> exact map_add _ B₁ B₂
          map_smul' := fun c B => by
            apply Prod.ext <;> apply Subtype.ext <;> exact map_smul _ c B }
      have hpair_inj : Function.Injective pairMap := by
        refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_)
        intro B hB
        rw [LinearMap.mem_ker] at hB
        have hB₁ : ρ₁ B = 0 := congrArg (fun p => p.fst.val) hB
        have hB₂ : ρ₂ B = 0 := congrArg (fun p => p.snd.val) hB
        have hkill₁ : ∀ x ∈ V₁, B.val.mulVec x = 0 := by
          intro x hx
          have h0 : restrictAlg V₁ (fun B => hinv B f₁) B = 0 :=
            (LinearMap.toMatrixAlgEquiv b₁).injective
              (hB₁.trans (map_zero (LinearMap.toMatrixAlgEquiv b₁)).symm)
          exact congrArg Subtype.val (LinearMap.congr_fun h0 ⟨x, hx⟩)
        have hkill₂ : ∀ x ∈ V₂, B.val.mulVec x = 0 := by
          intro x hx
          have h0 : restrictAlg V₂ (fun B => hinv B g) B = 0 :=
            (LinearMap.toMatrixAlgEquiv b₂).injective
              (hB₂.trans (map_zero (LinearMap.toMatrixAlgEquiv b₂)).symm)
          exact congrArg Subtype.val (LinearMap.congr_fun h0 ⟨x, hx⟩)
        rw [Submodule.mem_bot]
        apply Subtype.ext
        ext i j
        have hej : Pi.single j (1 : K) ∈ V₁ ⊔ V₂ := by rw [hsup]; trivial
        rcases Submodule.mem_sup.mp hej with ⟨x₁, hx₁, x₂, hx₂, hsum_x⟩
        have hmul : B.val.mulVec (Pi.single j 1) = 0 := by
          rw [← hsum_x, Matrix.mulVec_add, hkill₁ x₁ hx₁, hkill₂ x₂ hx₂, add_zero]
        have hcol := congrFun hmul i
        simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, Matrix.zero_apply,
          ZeroMemClass.coe_zero] using hcol
      have hdim_le : Module.finrank K 𝒜 ≤
          Module.finrank K ρ₁.range + Module.finrank K ρ₂.range := by
        have h := LinearMap.finrank_le_finrank_of_injective hpair_inj
        rwa [Module.finrank_prod] at h
      calc Module.finrank K 𝒜 ≤ Module.finrank K ρ₁.range + Module.finrank K ρ₂.range := hdim_le
        _ ≤ (a ^ 2 / 4 + 1) + (b ^ 2 / 4 + 1) := Nat.add_le_add hle₁ hle₂
        _ ≤ (a + b) ^ 2 / 4 + 1 := schur_split_ineq hV₁_nontriv hV₂_nontriv
        _ = n ^ 2 / 4 + 1 := by rw [hab_sum]

/-- I. Schur (1905) and N. Jacobson's (1944) maximum commutative subalgebra theorem over EVERY
field `F` (including finite fields and `char F = 2`): every commutative `F`-subalgebra of
`Matrix (Fin n) (Fin n) F` has dimension at most `n ^ 2 / 4 + 1`. -/
theorem schur_jacobson_commutative_finrank_le (F : Type u) [Field F] {n : ℕ}
    (𝒜 : Subalgebra F (Matrix (Fin n) (Fin n) F))
    (hcomm : ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X * Y = Y * X) :
    Module.finrank F 𝒜 ≤ n ^ 2 / 4 + 1 := by
  let K := AlgebraicClosure F
  let φ : F →+* K := algebraMap F K
  let 𝒜K : Subalgebra K (Matrix (Fin n) (Fin n) K) :=
    Algebra.adjoin K ((fun M : Matrix (Fin n) (Fin n) F => M.map φ) '' (𝒜 : Set _))
  have hcommK : ∀ X ∈ 𝒜K, ∀ Y ∈ 𝒜K, X * Y = Y * X :=
    adjoin_comm_of_comm fun X hX Y hY => by
      rcases hX with ⟨M, hM, rfl⟩
      rcases hY with ⟨N, hN, rfl⟩
      rw [← Matrix.map_mul, ← Matrix.map_mul, hcomm M hM N hN]
  have hle_K : Module.finrank F 𝒜 ≤ Module.finrank K 𝒜K := by
    set d := Module.finrank F 𝒜
    let b : Module.Basis (Fin d) F 𝒜 := Module.finBasis F 𝒜
    let Bmat : Matrix (Fin n × Fin n) (Fin d) F := Matrix.of fun p i => (b i).val p.fst p.snd
    have hB_inj : LinearMap.ker Bmat.mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
      rw [Submodule.mem_bot]
      have hcomb : ∑ i : Fin d, c i • b i = 0 := by
        apply Subtype.ext
        ext r s
        have hEntry := congrFun hc (r, s)
        have hsum_val : (∑ i : Fin d, c i • b i).val r s = ∑ i : Fin d, c i * (b i).val r s := by
          rw [show (∑ i : Fin d, c i • b i).val = ∑ i : Fin d, (c i • b i).val from
            map_sum 𝒜.val _ _, Matrix.sum_apply]
          refine Finset.sum_congr rfl fun i _ => rfl
        rw [hsum_val]
        simpa only [Matrix.mulVec, dotProduct, Bmat, Matrix.of_apply, Pi.zero_apply,
          Matrix.zero_apply, ZeroMemClass.coe_zero, mul_comm] using hEntry
      have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent c hcomb
      exact funext hlin
    obtain ⟨L, hLB⟩ := LinearMap.exists_leftInverse_of_injective Bmat.mulVecLin hB_inj
    let Lmat : Matrix (Fin d) (Fin n × Fin n) F := LinearMap.toMatrix' L
    have hmat_id : Lmat * Bmat = 1 := by
      have h_eq : (Lmat * Bmat).mulVecLin = (1 : Matrix (Fin d) (Fin d) F).mulVecLin := by
        rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.mulVecLin_toMatrix']
        exact hLB
      exact Matrix.toLin'.injective h_eq
    let v : Fin d → 𝒜K := fun i =>
      ⟨(b i).val.map φ, Algebra.subset_adjoin ⟨(b i).val, (b i).property, rfl⟩⟩
    have hv_li : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : (Bmat.map φ).mulVec c = 0 := by
        ext ⟨r, s⟩
        have hEntry := congrFun (congrFun (congrArg Subtype.val hc) r) s
        have hsum_val : (∑ i : Fin d, c i • v i).val r s =
            ∑ i : Fin d, c i * φ ((b i).val r s) := by
          rw [show (∑ i : Fin d, c i • v i).val = ∑ i : Fin d, (c i • v i).val from
            map_sum 𝒜K.val _ _, Matrix.sum_apply]
          refine Finset.sum_congr rfl fun i _ => rfl
        rw [hsum_val] at hEntry
        simpa only [Matrix.mulVec, dotProduct, Bmat, Matrix.map_apply, Matrix.of_apply,
          Pi.zero_apply, Matrix.zero_apply, ZeroMemClass.coe_zero, mul_comm] using hEntry
      have hc0 : c = 0 := by
        calc c = (1 : Matrix (Fin d) (Fin d) K).mulVec c := (Matrix.one_mulVec c).symm
          _ = ((Lmat * Bmat).map φ).mulVec c := by
              rw [hmat_id, Matrix.map_one φ (map_zero _) (map_one _)]
          _ = (Lmat.map φ * Bmat.map φ).mulVec c := by rw [Matrix.map_mul]
          _ = (Lmat.map φ).mulVec ((Bmat.map φ).mulVec c) := by rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hmul, Matrix.mulVec_zero]
      exact congrFun hc0
    have hcard := hv_li.fintype_card_le_finrank
    rwa [Fintype.card_fin] at hcard
  exact hle_K.trans (schur_jacobson_isAlgClosed K n 𝒜K hcommK)

/-- Explicit Schur extremal commutative `F`-subalgebra `{c • 1 + [[0, X], [0, 0]]}` of rectangular
top-right `(n / 2) × (n - n / 2)` square-zero matrices plus scalars. -/
noncomputable def schurExtremalSubalgebra (F : Type u) [Field F] (n : ℕ) :
    Subalgebra F (Matrix (Fin n) (Fin n) F) where
  carrier := {M : Matrix (Fin n) (Fin n) F |
    ∃ c : F, ∀ i j : Fin n, (n / 2 ≤ i.val ∨ j.val < n / 2) → M i j = if i = j then c else 0}
  add_mem' := fun {M₁ M₂} h₁ h₂ => by
    rcases h₁ with ⟨c₁, h₁⟩
    rcases h₂ with ⟨c₂, h₂⟩
    refine ⟨c₁ + c₂, fun i j hij => ?_⟩
    simp only [Matrix.add_apply, h₁ i j hij, h₂ i j hij]
    split_ifs <;> simp only [add_zero]
  mul_mem' := fun {M₁ M₂} h₁ h₂ => by
    rcases h₁ with ⟨c₁, h₁⟩
    rcases h₂ with ⟨c₂, h₂⟩
    refine ⟨c₁ * c₂, fun i j hij => ?_⟩
    rw [Matrix.mul_apply]
    rcases hij with hi | hj
    · rw [Finset.sum_eq_single i]
      · rw [h₁ i i (Or.inl hi), h₂ i j (Or.inl hi)]
        simp only [↓reduceIte, mul_ite, mul_zero]
      · intro k _ hki
        rw [h₁ i k (Or.inl hi)]
        simp only [Ne.symm hki, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single j]
      · rw [h₁ i j (Or.inr hj), h₂ j j (Or.inr hj)]
        simp only [↓reduceIte, ite_mul, zero_mul]
      · intro k _ hkj
        rw [h₂ k j (Or.inr hj)]
        simp only [hkj, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  algebraMap_mem' := fun r =>
    ⟨r, fun i j _ => by
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]⟩

/-- Exact carrier characterization of `schurExtremalSubalgebra F n`. -/
@[simp] theorem mem_schurExtremalSubalgebra_iff (F : Type u) [Field F] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) F) :
    M ∈ schurExtremalSubalgebra F n ↔
      ∃ c : F, ∀ i j : Fin n,
        (n / 2 ≤ i.val ∨ j.val < n / 2) → M i j = if i = j then c else 0 :=
  Iff.rfl

/-- Exact attainment `finrank = n ^ 2 / 4 + 1` of `schurExtremalSubalgebra F n` over every field
`F` and every `n ≥ 1`. -/
theorem schurExtremalSubalgebra_comm_and_finrank (F : Type u) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    (∀ X ∈ schurExtremalSubalgebra F n, ∀ Y ∈ schurExtremalSubalgebra F n, X * Y = Y * X) ∧
    Module.finrank F (schurExtremalSubalgebra F n) = n ^ 2 / 4 + 1 := by
  constructor
  · intro X hX Y hY
    rcases (mem_schurExtremalSubalgebra_iff F n X).mp hX with ⟨c₁, h₁⟩
    rcases (mem_schurExtremalSubalgebra_iff F n Y).mp hY with ⟨c₂, h₂⟩
    ext i j
    simp only [Matrix.mul_apply]
    have hprod_eq : ∀ (M₁ M₂ : Matrix (Fin n) (Fin n) F) (a₁ a₂ : F),
        (∀ r s : Fin n, (n / 2 ≤ r.val ∨ s.val < n / 2) → M₁ r s = if r = s then a₁ else 0) →
        (∀ r s : Fin n, (n / 2 ≤ r.val ∨ s.val < n / 2) → M₂ r s = if r = s then a₂ else 0) →
        ∑ k : Fin n, M₁ i k * M₂ k j =
          (if i = j then a₁ * a₂ else 0) +
          a₁ * (if i.val < n / 2 ∧ n / 2 ≤ j.val then M₂ i j else 0) +
          a₂ * (if i.val < n / 2 ∧ n / 2 ≤ j.val then M₁ i j else 0) := by
      intro M₁ M₂ a₁ a₂ hm₁ hm₂
      have hterm : ∀ k : Fin n, M₁ i k * M₂ k j =
          (if i = k then a₁ else 0) * (if k = j then a₂ else 0) +
          (if i = k then a₁ else 0) * (if k.val < n / 2 ∧ n / 2 ≤ j.val then M₂ k j else 0) +
          (if i.val < n / 2 ∧ n / 2 ≤ k.val then M₁ i k else 0) * (if k = j then a₂ else 0) := by
        intro k
        have hdec : ∀ (M : Matrix (Fin n) (Fin n) F) (a : F),
            (∀ r s : Fin n, (n / 2 ≤ r.val ∨ s.val < n / 2) → M r s = if r = s then a else 0) →
            ∀ r s : Fin n, M r s = (if r = s then a else 0) +
              (if r.val < n / 2 ∧ n / 2 ≤ s.val then M r s else 0) := by
          intro M a hm r s
          by_cases h : r.val < n / 2 ∧ n / 2 ≤ s.val
          · have hne : r ≠ s := fun heq => by subst heq; omega
            simp only [hne, ↓reduceIte, h.left, h.right, and_self, zero_add]
          · simp only [h, ↓reduceIte, add_zero, hm r s (by omega)]
        have hM₁ := hdec M₁ a₁ hm₁ i k
        have hM₂ := hdec M₂ a₂ hm₂ k j
        have hnil : (if i.val < n / 2 ∧ n / 2 ≤ k.val then M₁ i k else 0) *
            (if k.val < n / 2 ∧ n / 2 ≤ j.val then M₂ k j else 0) = 0 := by
          by_cases hk : k.val < n / 2
          · have h1 : ¬ (i.val < n / 2 ∧ n / 2 ≤ k.val) := by omega
            simp only [h1, ↓reduceIte, zero_mul]
          · have h2 : ¬ (k.val < n / 2 ∧ n / 2 ≤ j.val) := by omega
            simp only [h2, ↓reduceIte, mul_zero]
        conv_lhs => rw [hM₁, hM₂]
        calc ((if i = k then a₁ else 0) + (if i.val < n / 2 ∧ n / 2 ≤ k.val then M₁ i k else 0)) *
              ((if k = j then a₂ else 0) + (if k.val < n / 2 ∧ n / 2 ≤ j.val then M₂ k j else 0))
            = (if i = k then a₁ else 0) * (if k = j then a₂ else 0) +
              (if i = k then a₁ else 0) * (if k.val < n / 2 ∧ n / 2 ≤ j.val then M₂ k j else 0) +
              (if i.val < n / 2 ∧ n / 2 ≤ k.val then M₁ i k else 0) * (if k = j then a₂ else 0) +
              (if i.val < n / 2 ∧ n / 2 ≤ k.val then M₁ i k else 0) *
                (if k.val < n / 2 ∧ n / 2 ≤ j.val then M₂ k j else 0) := by ring
          _ = _ := by rw [hnil, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      have s1 : ∑ k : Fin n, (if i = k then a₁ else 0) * (if k = j then a₂ else 0) =
          if i = j then a₁ * a₂ else 0 := by
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, mul_ite, mul_zero]
        · intro k _ hki; simp only [Ne.symm hki, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have s2 : ∑ k : Fin n,
          (if i = k then a₁ else 0) * (if k.val < n / 2 ∧ n / 2 ≤ j.val then M₂ k j else 0) =
          a₁ * (if i.val < n / 2 ∧ n / 2 ≤ j.val then M₂ i j else 0) := by
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
        · intro k _ hki; simp only [Ne.symm hki, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have s3 : ∑ k : Fin n,
          (if i.val < n / 2 ∧ n / 2 ≤ k.val then M₁ i k else 0) * (if k = j then a₂ else 0) =
          a₂ * (if i.val < n / 2 ∧ n / 2 ≤ j.val then M₁ i j else 0) := by
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          exact mul_comm _ _
        · intro k _ hkj; simp only [hkj, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [s1, s2, s3]
    rw [hprod_eq X Y c₁ c₂ h₁ h₂, hprod_eq Y X c₂ c₁ h₂ h₁]
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring
  · set p := n / 2
    set q := n - p
    have h0_cond : p ≤ (⟨0, hn⟩ : Fin n).val ∨ (⟨0, hn⟩ : Fin n).val < p := by
      change p ≤ 0 ∨ 0 < p
      omega
    let e : schurExtremalSubalgebra F n ≃ₗ[F] (F × (Fin p → Fin q → F)) :=
      { toFun := fun M =>
          (M.val ⟨0, hn⟩ ⟨0, hn⟩,
            fun a b => M.val ⟨a.val, by omega⟩ ⟨p + b.val, by omega⟩)
        invFun := fun z =>
          ⟨Matrix.of fun i j =>
            (if i = j then z.fst else 0) +
            (if hi : i.val < p then
              if hj : p ≤ j.val then z.snd ⟨i.val, hi⟩ ⟨j.val - p, by omega⟩ else 0
            else 0), by
            refine ⟨z.fst, fun i j hij => ?_⟩
            simp only [Matrix.of_apply]
            rcases hij with hi | hj
            · have hni : ¬ i.val < p := not_lt.mpr hi
              simp only [hni, ↓reduceDIte, add_zero]
            · by_cases hi : i.val < p
              · have hnj : ¬ p ≤ j.val := not_le.mpr hj
                simp only [hi, hnj, ↓reduceDIte, add_zero]
              · simp only [hi, ↓reduceDIte, add_zero]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun M => by
          rcases (mem_schurExtremalSubalgebra_iff F n M.val).mp M.property with ⟨c, hc⟩
          have hc0 : M.val ⟨0, hn⟩ ⟨0, hn⟩ = c := by
            simpa only [↓reduceIte] using hc ⟨0, hn⟩ ⟨0, hn⟩ h0_cond
          apply Subtype.ext
          ext i j
          simp only [Matrix.of_apply, hc0]
          by_cases hi : i.val < p
          · by_cases hj : p ≤ j.val
            · have hne : i ≠ j := fun heq => by subst heq; omega
              simp only [hi, hj, hne, ↓reduceDIte, ↓reduceIte, zero_add]
              exact congrArg₂ M.val (Fin.ext rfl)
                (Fin.ext (by change p + (j.val - p) = j.val; omega))
            · simp only [hi, hj, ↓reduceDIte, add_zero]
              exact (hc i j (Or.inr (not_le.mp hj))).symm
          · simp only [hi, ↓reduceDIte, add_zero]
            exact (hc i j (Or.inl (not_lt.mp hi))).symm
        right_inv := fun ⟨c, X⟩ => by
          apply Prod.ext
          · simp only [Matrix.of_apply, ↓reduceIte]
            by_cases h0 : (0 : ℕ) < p
            · have hn0 : ¬ p ≤ (0 : ℕ) := by omega
              simp only [h0, hn0, ↓reduceDIte, add_zero]
            · simp only [h0, ↓reduceDIte, add_zero]
          · ext a b
            have ha : a.val < p := a.isLt
            have hb : p ≤ p + b.val := Nat.le_add_right p b.val
            have hne : (⟨a.val, by omega⟩ : Fin n) ≠ ⟨p + b.val, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            simp only [Matrix.of_apply, hne, ↓reduceIte, zero_add, ha, hb, ↓reduceDIte,
              Nat.add_sub_cancel_left] }
    rw [LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_self,
      Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have hpq : p * q = n ^ 2 / 4 := by
      have hrem : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
      rcases hrem with h0 | h1
      · have hn2 : n = 2 * p := by omega
        have hq2 : q = p := by omega
        rw [hq2, hn2]
        have : (2 * p) ^ 2 = 4 * (p * p) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      · have hn2 : n = 2 * p + 1 := by omega
        have hq2 : q = p + 1 := by omega
        rw [hq2, hn2]
        have : (2 * p + 1) ^ 2 = 4 * (p * (p + 1)) + 1 := by ring
        rw [this]
        omega
    rw [hpq, add_comm]

/-- Strict failure of Gerstenhaber's bound for `4` commuting matrices over EVERY field `F`: at
`n = 4`, the `4` top-right elementary matrices generate a `5 > 4`-dimensional commutative unital
`F`-subalgebra. -/
theorem exists_four_commuting_matrices_finrank_five (F : Type u) [Field F] :
    ∃ M₀ M₁ M₂ M₃ : Matrix (Fin 4) (Fin 4) F,
      (∀ X ∈ ({M₀, M₁, M₂, M₃} : Set (Matrix (Fin 4) (Fin 4) F)),
        ∀ Y ∈ ({M₀, M₁, M₂, M₃} : Set (Matrix (Fin 4) (Fin 4) F)), X * Y = Y * X) ∧
      Module.finrank F
        (Algebra.adjoin F ({M₀, M₁, M₂, M₃} : Set (Matrix (Fin 4) (Fin 4) F))) = 5 := by
  let M₀ : Matrix (Fin 4) (Fin 4) F := Matrix.single 0 2 1
  let M₁ : Matrix (Fin 4) (Fin 4) F := Matrix.single 0 3 1
  let M₂ : Matrix (Fin 4) (Fin 4) F := Matrix.single 1 2 1
  let M₃ : Matrix (Fin 4) (Fin 4) F := Matrix.single 1 3 1
  have hmem_single : ∀ (a b : Fin 4), a.val < 2 → 2 ≤ b.val →
      Matrix.single a b (1 : F) ∈ schurExtremalSubalgebra F 4 := by
    intro a b ha hb
    refine ⟨0, fun i j hij => ?_⟩
    have hne : ¬ (a = i ∧ b = j) := by
      rintro ⟨rfl, rfl⟩
      omega
    simp only [Matrix.single, Matrix.of_apply, hne, ↓reduceIte, ite_self]
  have h0 : M₀ ∈ schurExtremalSubalgebra F 4 := hmem_single 0 2 (by decide) (by decide)
  have h1 : M₁ ∈ schurExtremalSubalgebra F 4 := hmem_single 0 3 (by decide) (by decide)
  have h2 : M₂ ∈ schurExtremalSubalgebra F 4 := hmem_single 1 2 (by decide) (by decide)
  have h3 : M₃ ∈ schurExtremalSubalgebra F 4 := hmem_single 1 3 (by decide) (by decide)
  have hschur := schurExtremalSubalgebra_comm_and_finrank F (n := 4) (by decide)
  have hsub_eq : Algebra.adjoin F ({M₀, M₁, M₂, M₃} : Set (Matrix (Fin 4) (Fin 4) F)) =
      schurExtremalSubalgebra F 4 := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro X hX
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl | rfl | rfl <;> assumption
    · intro M hM
      rcases (mem_schurExtremalSubalgebra_iff F 4 M).mp hM with ⟨c, hc⟩
      have hdecomp : M = algebraMap F (Matrix (Fin 4) (Fin 4) F) c +
          M 0 2 • M₀ + M 0 3 • M₁ + M 1 2 • M₂ + M 1 3 • M₃ := by
        ext i j
        have hsingle : ∀ (a b : Fin 4),
            (Matrix.single a b (1 : F)) i j = if a = i ∧ b = j then 1 else 0 := fun _ _ => rfl
        simp only [Matrix.add_apply, Matrix.smul_apply, Algebra.algebraMap_eq_smul_one,
          Matrix.one_apply, smul_eq_mul, M₀, M₁, M₂, M₃, hsingle]
        by_cases htr : i.val < 2 ∧ 2 ≤ j.val
        · have hne : i ≠ j := fun h => by subst h; omega
          have hi01 : i = 0 ∨ i = 1 := by
            rcases i with ⟨iv, hiv⟩
            have hi2 : iv < 2 := htr.left
            interval_cases iv
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hj23 : j = 2 ∨ j = 3 := by
            rcases j with ⟨jv, hjv⟩
            have hj2 : 2 ≤ jv := htr.right
            interval_cases jv
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hi01 with rfl | rfl <;> rcases hj23 with rfl | rfl <;>
            simp only [Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero,
              add_zero, zero_add]
        · have hcond : 4 / 2 ≤ i.val ∨ j.val < 4 / 2 := by omega
          rw [hc i j hcond]
          have hne02 : ¬ ((0 : Fin 4) = i ∧ (2 : Fin 4) = j) := by
            rintro ⟨rfl, rfl⟩; exact htr ⟨by decide, by decide⟩
          have hne03 : ¬ ((0 : Fin 4) = i ∧ (3 : Fin 4) = j) := by
            rintro ⟨rfl, rfl⟩; exact htr ⟨by decide, by decide⟩
          have hne12 : ¬ ((1 : Fin 4) = i ∧ (2 : Fin 4) = j) := by
            rintro ⟨rfl, rfl⟩; exact htr ⟨by decide, by decide⟩
          have hne13 : ¬ ((1 : Fin 4) = i ∧ (3 : Fin 4) = j) := by
            rintro ⟨rfl, rfl⟩; exact htr ⟨by decide, by decide⟩
          simp only [hne02, hne03, hne12, hne13, ↓reduceIte, mul_zero, add_zero, mul_ite, mul_one]
      rw [hdecomp]
      refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.add_mem _
        (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp only [Set.mem_insert_iff, true_or]))
          _))
        (Subalgebra.smul_mem _ (Algebra.subset_adjoin
          (by simp only [Set.mem_insert_iff, true_or, or_true])) _))
        (Subalgebra.smul_mem _ (Algebra.subset_adjoin
          (by simp only [Set.mem_insert_iff, true_or, or_true])) _))
        (Subalgebra.smul_mem _ (Algebra.subset_adjoin
          (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true])) _)
  refine ⟨M₀, M₁, M₂, M₃, ?_, ?_⟩
  · intro X hX Y hY
    have hX' : X ∈ schurExtremalSubalgebra F 4 := by
      rw [← hsub_eq]; exact Algebra.subset_adjoin hX
    have hY' : Y ∈ schurExtremalSubalgebra F 4 := by
      rw [← hsub_eq]; exact Algebra.subset_adjoin hY
    exact hschur.left X hX' Y hY'
  · rw [hsub_eq, hschur.right]
    rfl

end Cslib.Matrix.SmithFrobeniusGerstenhaber
