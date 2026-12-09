/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Sylvester's Law of Inertia, Jacobi's Minor-Ratio Signature, and Hochschild Cohomology

Strictly zero-`noncomputable`, zero-`Real`, zero-`Complex`, and zero-`CategoryTheory`
formalization of two classical pillars of algebra over Mathlib's canonical matrix, dual-number,
group-algebra, bimodule, and derivation interfaces:

## Main definitions

1. **Lagrange diagonalization, Sylvester inertia, and Jacobi minor-ratio diagonalization:**
   - `lagrangeCongrDiag`: computable congruence diagonalization over any decidable field `K` with
     `(2 : K) ≠ 0`, returning an explicit `GL_n(K)` witness (Lagrange, 1759).
   - `diagInertiaTriple`, `sylvesterInertia`: computable inertia triple `(p, q, z)` over any
     linearly ordered field `F` (Sylvester, 1852).
   - `principalMinor`, `leadingMinor`, `leadingMinorChain`, `jacobiMinorRatio`,
     `IsUnitUpperTri` (built on `Matrix.IsUpperTriangular`), `jacobiUnitUpperDiag`,
     `jacobiSignPreservations`, `jacobiSignChanges`: computable unit-upper-triangular congruence
     diagonalization and minor-sign counts (Jacobi, 1857).
2. **Hochschild cohomology in degrees `0, 1, 2`, square-zero extensions, Gerstenhaber
   deformations, and separability Casimir idempotents:**
   - Built directly on Mathlib's canonical central bimodule typeclasses, `DualNumber R`, and
     `MonoidAlgebra R G` (`Module A M`, `Module Aᵐᵒᵖ M`, `SMulCommClass A Aᵐᵒᵖ M`,
     `IsScalarTower R A M`, `IsScalarTower R Aᵐᵒᵖ M`): zero parallel bimodule or algebra wrappers.
   - `hochZeroSubmodule`, `HochDeriv1`, `hochDeriv1EquivDerivation`, `hochInnerDeriv`,
     `IsHochInnerDeriv1`, `HH1Vanishes`: `HH^0`, `1`-cocycles (bridged to Mathlib's `Derivation`
     for commutative algebras), inner derivations, and `HH^1` vanishing.
   - `hochCoboundary2`, `hochCoboundary2Bilin`, `hochDiff2`, `HochTwoCocycle`,
     `IsHochCoboundary2`, `IsHochCohomologous2`, `HH2Vanishes`.
   - `SquareZeroAlgExt`, `sqZeroProj`, `sqZeroIncl`, `IsSqZeroExtEquiv`, `gerstenhaberStar`.
   - `SeparabilityCasimir`, `matrixSeparabilityCasimir`, `dualNumberOuterDeriv`,
     `dualNumberDeformCocycle`.

## Main results

1. `lagrangeCongrDiag_spec`: `P.valᵀ * A * P.val = Matrix.diagonal d` for symmetric `A`.
2. `diagInertiaTriple_eq_of_congr` and `sylvesterInertia_spec`: uniqueness (`∃!`) and
   computability of Sylvester's inertia triple over every linearly ordered field `F`, proved via
   Mathlib's `QuadraticForm.sigPos_of_equiv_weightedSumSquares` and
   `QuadraticForm.sigNeg_of_equiv_weightedSumSquares` (for variational subspace inertia and Witt
   cancellation see `WittCancellationCartanDieudonneAndChevalleyQuadratic`).
3. `jacobi_leadingMinor_diagonalization` and `jacobi_inertia_signChanges`: unique
   unit-upper-triangular leading-minor diagonalization over every field (all characteristics) and
   Jacobi's sign-change rule over every linearly ordered field.
4. `det_add_diagonal_eq_sum_principalMinor`: all-`CommRing` principal-minor expansion of
   `det (A + Matrix.diagonal w)`.
5. `sylvester_posDef_iff_leadingMinor`, `sylvester_posSemidef_iff_principalMinor`, and
   `sylvester_posSemidef_leadingMinor_sharpness`: Sylvester's two-way PD and PSD criteria over
   every linearly ordered field with `2 × 2` and `3 × 3` leading-minor sharpness counterexamples.
6. `hochZeroSubmodule_self_iff_mem_center`, `hochInnerDeriv_eq_zero_iff`,
   `HochDeriv1.map_algebraMap`, `hochDiff2_coboundary2`, `hochCoboundary2_map_one`,
   `isHochCohomologous2_equivalence`, and `hochschild_twoCocycle_normalization`: low-degree
   Hochschild exactness and cocycle normalization (Hochschild, 1945).
7. `sqZeroAlgExt_exact_and_square_zero`, `sqZeroAlgExt_equiv_iff_cohomologous`, and
   `sqZeroAlgExt_split_iff_coboundary`: two-way classification and splitting of abelian
   square-zero `R`-algebra extensions (Hochschild, 1945/1946).
8. `gerstenhaberStar_assoc_unit_iff`, `gerstenhaberStar_gaugeEquiv_iff`, and
   `gerstenhaberStar_infinitesimalAut_iff`: first-order `R[ε]/(ε^2)` associative deformation,
   gauge-equivalence, and infinitesimal-automorphism characterizations (Gerstenhaber, 1964).
9. `separable_hh1_and_hh2_vanish`, `matrix_hochZeroSubmodule_eq_scalars`,
   `matrix_hochschild_vanishing`, `monoidAlgebra_separabilityCasimir_exists`, and
   `monoidAlgebra_hochschild_vanishing`: Casimir separability vanishing of `HH^1` and `HH^2` for
   all bimodules (Hochschild, 1945; Auslander–Goldman, 1960), instantiated on `M_{n+1}(R)` over
   every `CommRing R` and on `MonoidAlgebra R G` whenever `IsUnit (Fintype.card G : R)`.
10. `dualNumber_hochschild_nonvanishing` and `modTwoGroupAlg_hochschild_nonvanishing`: sharp
    nonvanishing (`HH^1 ≠ 0` and `HH^2 ≠ 0`) and non-separability on `DualNumber R` for every
    nontrivial `CommRing R` and on `MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2))`.
-/

public section

assert_not_exists Real
assert_not_exists Complex
assert_not_exists CategoryTheory.Category

namespace Cslib.Algebra.SylvesterInertiaAndHochschild

open scoped BigOperators TensorProduct

universe u v w t

/-! ### 1. Lagrange diagonalization, Sylvester inertia, Jacobi signature, & Sylvester PD/PSD -/

private lemma isSymm_congr {R : Type u} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymm) (P : Matrix (Fin n) (Fin n) R) :
    (P.transpose * A * P).IsSymm := by
  change (P.transpose * A * P).transpose = P.transpose * A * P
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
    Matrix.mul_assoc]

private lemma congr_mul {R : Type u} [CommRing R] {n : ℕ}
    (A P Q : Matrix (Fin n) (Fin n) R) :
    (P * Q).transpose * A * (P * Q) = Q.transpose * (P.transpose * A * P) * Q := by
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private def swapGL {K : Type u} [Field K] {n : ℕ} (i j : Fin n) :
    Matrix.GeneralLinearGroup (Fin n) K where
  val := Matrix.submatrix (1 : Matrix (Fin n) (Fin n) K) (Equiv.swap i j) id
  inv := Matrix.submatrix (1 : Matrix (Fin n) (Fin n) K) (Equiv.swap i j) id
  val_inv := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single (Equiv.swap i j r)]
    · simp only [↓reduceIte, one_mul, Equiv.swap_apply_self]
    · intro k _ hk
      simp only [Ne.symm hk, ↓reduceIte, zero_mul]
    · intro hr; exact absurd (Finset.mem_univ _) hr
  inv_val := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single (Equiv.swap i j r)]
    · simp only [↓reduceIte, one_mul, Equiv.swap_apply_self]
    · intro k _ hk
      simp only [Ne.symm hk, ↓reduceIte, zero_mul]
    · intro hr; exact absurd (Finset.mem_univ _) hr

private lemma swapGL_congr_apply {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (i j r c : Fin n) :
    ((swapGL (K := K) i j).val.transpose * A * (swapGL (K := K) i j).val) r c =
      A (Equiv.swap i j r) (Equiv.swap i j c) := by
  simp only [swapGL, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Matrix.one_apply]
  have hinner : ∀ k : Fin n,
      (∑ x : Fin n, (if Equiv.swap i j x = r then (1 : K) else 0) * A x k) =
        A (Equiv.swap i j r) k := by
    intro k
    rw [Finset.sum_eq_single (Equiv.swap i j r)]
    · simp only [Equiv.swap_apply_self, ↓reduceIte, one_mul]
    · intro x _ hx
      have hx' : Equiv.swap i j x ≠ r := fun h => hx (by rw [← h, Equiv.swap_apply_self])
      simp only [hx', ↓reduceIte, zero_mul]
    · intro hr; exact absurd (Finset.mem_univ _) hr
  simp_rw [hinner]
  rw [Finset.sum_eq_single (Equiv.swap i j c)]
  · simp only [Equiv.swap_apply_self, ↓reduceIte, mul_one]
  · intro k _ hk
    have hk' : Equiv.swap i j k ≠ c := fun h => hk (by rw [← h, Equiv.swap_apply_self])
    simp only [hk', ↓reduceIte, mul_zero]
  · intro hc; exact absurd (Finset.mem_univ _) hc

private lemma single_mul_single_eq_zero {K : Type u} [Field K] {n : ℕ}
    {i j : Fin n} (hji : j ≠ i) :
    Matrix.single j i (1 : K) * Matrix.single j i (1 : K) = 0 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h1 : j = r ∧ i = k
  · have h2 : ¬ (j = k ∧ i = c) := fun h => hji (h.left.trans h1.right.symm)
    rw [Matrix.single_apply_of_ne j i (1 : K) k c h2, mul_zero]
  · rw [Matrix.single_apply_of_ne j i (1 : K) r k h1, zero_mul]

private def shearGL {K : Type u} [Field K] {n : ℕ} {i j : Fin n} (hji : j ≠ i) :
    Matrix.GeneralLinearGroup (Fin n) K where
  val := (1 : Matrix (Fin n) (Fin n) K) + Matrix.single j i 1
  inv := (1 : Matrix (Fin n) (Fin n) K) - Matrix.single j i 1
  val_inv := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      single_mul_single_eq_zero hji]
    abel
  inv_val := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      single_mul_single_eq_zero hji]
    abel

private lemma shearGL_congr_diag {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {i j : Fin n} (hji : j ≠ i) :
    ((shearGL (K := K) hji).val.transpose * A * (shearGL (K := K) hji).val) i i =
      A i i + A j i + A i j + A j j := by
  have hexp : (shearGL (K := K) hji).val.transpose * A * (shearGL (K := K) hji).val =
      A + Matrix.single i j (1 : K) * A + A * Matrix.single j i (1 : K) +
        Matrix.single i j (1 : K) * A * Matrix.single j i (1 : K) := by
    have hval : (shearGL (K := K) hji).val = 1 + Matrix.single j i 1 := rfl
    rw [hval, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [hexp, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
  have h1 : ∀ k : Fin n, (Matrix.single i j (1 : K) * A) i k = A j k := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.single_apply_same, one_mul]
    · intro x _ hxj
      rw [Matrix.single_apply_of_col_ne i i (Ne.symm hxj) (1 : K), zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h2 : (A * Matrix.single j i (1 : K)) i i = A i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.single_apply_same, mul_one]
    · intro x _ hxj
      rw [Matrix.single_apply_of_row_ne (Ne.symm hxj) i i (1 : K), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h3 : (Matrix.single i j (1 : K) * A * Matrix.single j i (1 : K)) i i = A j j := by
    rw [Matrix.mul_apply]
    simp_rw [h1]
    rw [Finset.sum_eq_single j]
    · rw [Matrix.single_apply_same, mul_one]
    · intro x _ hxj
      rw [Matrix.single_apply_of_row_ne (Ne.symm hxj) i i (1 : K), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [h1 i, h2, h3]

private def elimTopGL {K : Type u} [Field K] {m : ℕ} (b₀ : K) (row : Fin m → K) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) K where
  val := Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun j' => -(b₀⁻¹ * row j')) j)
      (fun i' => Fin.cases 0 (fun j' => if i' = j' then 1 else 0) j) i
  inv := Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun j' => b₀⁻¹ * row j') j)
      (fun i' => Fin.cases 0 (fun j' => if i' = j' then 1 else 0) j) i
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_succ]; simp
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, one_mul, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        have hsum : (∑ k : Fin m, -(b₀⁻¹ * row k) * (if k = j' then (1 : K) else 0)) =
            -(b₀⁻¹ * row j') := by
          simp
        rw [hsum, add_neg_cancel]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_succ]; simp
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, Fin.succ_inj]
        simp
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_succ]; simp
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, one_mul, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        have hsum : (∑ k : Fin m, (b₀⁻¹ * row k) * (if k = j' then (1 : K) else 0)) =
            b₀⁻¹ * row j' := by
          simp
        rw [hsum, neg_add_cancel]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_succ]; simp
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, Fin.succ_inj]
        simp

private lemma elimTopGL_congr_zero {K : Type u} [Field K] {m : ℕ}
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hB : B.IsSymm) (hB0 : B 0 0 ≠ 0) :
    let E := elimTopGL (B 0 0) (fun j => B 0 j.succ)
    let C := E.val.transpose * B * E.val
    C 0 0 = B 0 0 ∧ (∀ j : Fin m, C 0 j.succ = 0) ∧ (∀ i : Fin m, C i.succ 0 = 0) := by
  intro E C
  have hEB : ∀ k : Fin (m + 1), (E.val.transpose * B) 0 k = B 0 k := by
    intro k
    simp only [E, elimTopGL, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Fin.sum_univ_succ]
    simp
  have hC00 : C 0 0 = B 0 0 := by
    change ((E.val.transpose * B) * E.val) 0 0 = B 0 0
    rw [Matrix.mul_apply]
    simp_rw [hEB]
    rw [Fin.sum_univ_succ]
    simp [E, elimTopGL]
  have hC0s : ∀ j : Fin m, C 0 j.succ = 0 := by
    intro j
    change ((E.val.transpose * B) * E.val) 0 j.succ = 0
    rw [Matrix.mul_apply]
    simp_rw [hEB]
    rw [Fin.sum_univ_succ]
    simp only [E, elimTopGL, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    have hsum : (∑ x : Fin m, B 0 x.succ * (if x = j then (1 : K) else 0)) = B 0 j.succ := by
      simp
    rw [hsum]
    have hmul : B 0 0 * -((B 0 0)⁻¹ * B 0 j.succ) = -B 0 j.succ := by
      rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hB0, one_mul]
    rw [hmul, neg_add_cancel]
  have hCs : C.IsSymm := isSymm_congr hB E.val
  refine ⟨hC00, hC0s, fun i => ?_⟩
  rw [← hCs.apply i.succ 0, hC0s i]

private def liftSuccGL {K : Type u} [Field K] {m : ℕ}
    (Q : Matrix.GeneralLinearGroup (Fin m) K) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) K where
  val := Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => Q.val i' j') j) i
  inv := Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => Q.inv i' j') j) i
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_succ]; simp
      · rw [Fin.sum_univ_succ]; simp [(Fin.succ_ne_zero j').symm]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_succ]; simp
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, Fin.succ_inj]
        have hq : (Q.val * Q.inv) i' j' = (1 : Matrix (Fin m) (Fin m) K) i' j' := by
          rw [Q.val_inv]
        simpa only [Matrix.mul_apply, Matrix.one_apply] using hq
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_succ]; simp
      · rw [Fin.sum_univ_succ]; simp [(Fin.succ_ne_zero j').symm]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_succ]; simp
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, Fin.succ_inj]
        have hq : (Q.inv * Q.val) i' j' = (1 : Matrix (Fin m) (Fin m) K) i' j' := by
          rw [Q.inv_val]
        simpa only [Matrix.mul_apply, Matrix.one_apply] using hq

private lemma liftSuccGL_congr_block {K : Type u} [Field K] {m : ℕ}
    {C : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hC0s : ∀ j : Fin m, C 0 j.succ = 0) (hCs0 : ∀ i : Fin m, C i.succ 0 = 0)
    (Q : Matrix.GeneralLinearGroup (Fin m) K) (d' : Fin m → K)
    (hQ : Q.val.transpose * (C.submatrix Fin.succ Fin.succ) * Q.val = Matrix.diagonal d') :
    (liftSuccGL Q).val.transpose * C * (liftSuccGL Q).val =
      Matrix.diagonal (Fin.cons (C 0 0) d') := by
  have hL0 : ∀ k : Fin (m + 1), ((liftSuccGL Q).val.transpose * C) 0 k = C 0 k := by
    intro k
    simp only [liftSuccGL, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Fin.sum_univ_succ]
    simp
  have hLs : ∀ (i' : Fin m) (k : Fin (m + 1)),
      ((liftSuccGL Q).val.transpose * C) i'.succ k = ∑ x : Fin m, Q.val x i' * C x.succ k := by
    intro i' k
    simp only [liftSuccGL, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Fin.sum_univ_succ]
    simp
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp_rw [hL0]
    refine Fin.cases ?_ (fun j' => ?_) j
    · rw [Fin.sum_univ_succ]
      simp [liftSuccGL]
    · rw [Fin.sum_univ_succ]
      simp only [liftSuccGL, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add,
        (Fin.succ_ne_zero j').symm, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => by rw [hC0s k, zero_mul]
  · simp_rw [hLs i']
    refine Fin.cases ?_ (fun j' => ?_) j
    · rw [Fin.sum_univ_succ]
      simp only [liftSuccGL, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero,
        Finset.sum_const_zero, add_zero, mul_one, Fin.succ_ne_zero, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => by rw [hCs0 k, mul_zero]
    · rw [Fin.sum_univ_succ]
      simp only [liftSuccGL, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add,
        Fin.succ_inj, Fin.cons_succ]
      have hq := congrArg (fun M => M i' j') hQ
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        Matrix.diagonal_apply] using hq

private def findOffDiag {K : Type u} [Field K] [DecidableEq K] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    Option {p : Fin (m + 1) × Fin (m + 1) // p.snd ≠ p.fst} :=
  ((List.finRange (m + 1)).flatMap fun i =>
    (List.finRange (m + 1)).filterMap fun j =>
      if h : j ≠ i then some ⟨(i, j), h⟩ else none).find?
        (fun p => decide (A p.val.fst p.val.snd ≠ 0))

/-- J.-L. Lagrange's (1759) computable congruence diagonalization of an `n × n` matrix over a
decidable field `K` of characteristic `≠ 2`, returning `(P, d)` with `P ∈ GL_n(K)` and
`P.valᵀ * A * P.val = Matrix.diagonal d` whenever `A` is symmetric. -/
def lagrangeCongrDiag {K : Type u} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0) :
    {n : ℕ} → Matrix (Fin n) (Fin n) K → Matrix.GeneralLinearGroup (Fin n) K × (Fin n → K)
  | 0, _ => (1, Fin.elim0)
  | m + 1, A =>
    match (List.finRange (m + 1)).find? (fun i => decide (A i i ≠ 0)) with
    | some i₀ =>
      let S₁ := swapGL (K := K) 0 i₀
      let B := S₁.val.transpose * A * S₁.val
      let E := elimTopGL (B 0 0) (fun j => B 0 j.succ)
      let C := E.val.transpose * B * E.val
      let recRes := lagrangeCongrDiag h2 (C.submatrix Fin.succ Fin.succ)
      (S₁ * E * liftSuccGL recRes.fst, Fin.cons (B 0 0) recRes.snd)
    | none =>
      match findOffDiag A with
      | some p =>
        let S₁ := shearGL (K := K) p.property * swapGL (K := K) 0 p.val.fst
        let B := S₁.val.transpose * A * S₁.val
        let E := elimTopGL (B 0 0) (fun j => B 0 j.succ)
        let C := E.val.transpose * B * E.val
        let recRes := lagrangeCongrDiag h2 (C.submatrix Fin.succ Fin.succ)
        (S₁ * E * liftSuccGL recRes.fst, Fin.cons (B 0 0) recRes.snd)
      | none => (1, 0)

private lemma lagrangeCongrDiag_step {K : Type u} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0)
    {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hA : A.IsSymm)
    (ih : ∀ {M : Matrix (Fin m) (Fin m) K}, M.IsSymm →
      (lagrangeCongrDiag h2 M).fst.val.transpose * M * (lagrangeCongrDiag h2 M).fst.val =
        Matrix.diagonal (lagrangeCongrDiag h2 M).snd)
    (S₁ : Matrix.GeneralLinearGroup (Fin (m + 1)) K)
    (hB0 : (S₁.val.transpose * A * S₁.val) 0 0 ≠ 0) :
    let B := S₁.val.transpose * A * S₁.val
    let E := elimTopGL (B 0 0) (fun j => B 0 j.succ)
    let C := E.val.transpose * B * E.val
    let recRes := lagrangeCongrDiag h2 (C.submatrix Fin.succ Fin.succ)
    (S₁ * E * liftSuccGL recRes.fst).val.transpose * A * (S₁ * E * liftSuccGL recRes.fst).val =
      Matrix.diagonal (Fin.cons (B 0 0) recRes.snd) := by
  intro B E C recRes
  have hB : B.IsSymm := isSymm_congr hA S₁.val
  have hC : C.IsSymm := isSymm_congr hB E.val
  obtain ⟨hC00, hC0s, hCs0⟩ := elimTopGL_congr_zero hB hB0
  have hsubSymm : (C.submatrix Fin.succ Fin.succ).IsSymm := by
    ext i j
    exact hC.apply i.succ j.succ
  have hrec := ih hsubSymm
  have hstep : (S₁ * E * liftSuccGL recRes.fst).val.transpose * A *
      (S₁ * E * liftSuccGL recRes.fst).val =
      (liftSuccGL recRes.fst).val.transpose * C * (liftSuccGL recRes.fst).val := by
    simp only [Units.val_mul]
    rw [congr_mul, congr_mul]
  rw [hstep, liftSuccGL_congr_block hC0s hCs0 _ _ hrec, hC00]

/-- Exact correctness of `lagrangeCongrDiag`: for every symmetric matrix `A` over a decidable field
with `(2 : K) ≠ 0`, `P.valᵀ * A * P.val = Matrix.diagonal d`. -/
theorem lagrangeCongrDiag_spec {K : Type u} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) :
    (lagrangeCongrDiag h2 A).fst.val.transpose * A * (lagrangeCongrDiag h2 A).fst.val =
      Matrix.diagonal (lagrangeCongrDiag h2 A).snd := by
  induction n with
  | zero =>
    ext i
    exact i.elim0
  | succ m ih =>
    unfold lagrangeCongrDiag
    cases hdiag : (List.finRange (m + 1)).find? (fun i => decide (A i i ≠ 0)) with
    | some i₀ =>
      have hi₀ : A i₀ i₀ ≠ 0 := by
        have hmem := List.find?_some hdiag
        simpa only [decide_eq_true_eq] using hmem
      dsimp only
      refine lagrangeCongrDiag_step h2 hA ih (swapGL (K := K) 0 i₀) ?_
      rw [swapGL_congr_apply]
      simpa only [Equiv.swap_apply_left] using hi₀
    | none =>
      dsimp only
      have hdiag0 : ∀ i : Fin (m + 1), A i i = 0 := by
        intro i
        have hfalse := List.find?_eq_none.mp hdiag i (List.mem_finRange i)
        simpa only [decide_eq_true_eq, not_not] using hfalse
      cases hpair : findOffDiag A with
      | some p =>
        have hp : A p.val.fst p.val.snd ≠ 0 := by
          have hmem := List.find?_some (by simpa only [findOffDiag] using hpair)
          simpa only [decide_eq_true_eq] using hmem
        dsimp only
        refine lagrangeCongrDiag_step h2 hA ih
          (shearGL (K := K) p.property * swapGL (K := K) 0 p.val.fst) ?_
        have hS₁ : (shearGL (K := K) p.property * swapGL (K := K) 0 p.val.fst).val =
            (shearGL (K := K) p.property).val * (swapGL (K := K) 0 p.val.fst).val := rfl
        rw [hS₁, congr_mul, swapGL_congr_apply, Equiv.swap_apply_left, shearGL_congr_diag,
          hdiag0 p.val.fst, hdiag0 p.val.snd, hA.apply p.val.fst p.val.snd]
        have hsum : (0 : K) + A p.val.fst p.val.snd + A p.val.fst p.val.snd + 0 =
            2 * A p.val.fst p.val.snd := by ring
        rw [hsum]
        exact mul_ne_zero h2 hp
      | none =>
        have hAzero : A = 0 := by
          ext i j
          by_cases hij : i = j
          · subst hij; exact hdiag0 i
          · have hji : j ≠ i := Ne.symm hij
            have hmem : (⟨(i, j), hji⟩ : {p : Fin (m + 1) × Fin (m + 1) // p.snd ≠ p.fst}) ∈
                (List.finRange (m + 1)).flatMap fun a =>
                  (List.finRange (m + 1)).filterMap fun b =>
                    if h : b ≠ a then some ⟨(a, b), h⟩ else none := by
              simp only [List.mem_flatMap, List.mem_filterMap]
              refine ⟨i, List.mem_finRange i, j, List.mem_finRange j, ?_⟩
              simp [hji]
            have hfalse := List.find?_eq_none.mp (by simpa only [findOffDiag] using hpair) _ hmem
            rw [Matrix.zero_apply]
            simpa only [decide_eq_true_eq, not_not] using hfalse
        subst hAzero
        ext i j
        simp

/-- Full inertia triple `(posCount, negCount, zeroCount)` of a diagonal vector `d : Fin n → F`. -/
@[expose] def diagInertiaTriple {F : Type u} [Zero F] [LinearOrder F] {n : ℕ}
    (d : Fin n → F) : ℕ × ℕ × ℕ :=
  ((Finset.univ.filter fun i : Fin n => 0 < d i).card,
    (Finset.univ.filter fun i : Fin n => d i < 0).card,
    (Finset.univ.filter fun i : Fin n => d i = 0).card)

/-- Computable Sylvester inertia triple `(p, q, z)` of an `n × n` symmetric matrix over any
linearly ordered field `F`, computed directly via `lagrangeCongrDiag`. -/
@[expose] def sylvesterInertia {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : ℕ × ℕ × ℕ :=
  diagInertiaTriple (lagrangeCongrDiag (two_ne_zero : (2 : F) ≠ 0) A).snd

private lemma dotProduct_mulVec_congr_diag {F : Type u} [CommRing F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} {P : Matrix (Fin n) (Fin n) F} {d : Fin n → F}
    (hP : P.transpose * A * P = Matrix.diagonal d) (y : Fin n → F) :
    dotProduct (P.mulVec y) (A.mulVec (P.mulVec y)) = ∑ i : Fin n, d i * (y i * y i) := by
  calc
    dotProduct (P.mulVec y) (A.mulVec (P.mulVec y))
        = dotProduct (Matrix.vecMul y P.transpose) (A.mulVec (P.mulVec y)) := by
          rw [Matrix.vecMul_transpose]
    _ = dotProduct y (P.transpose.mulVec (A.mulVec (P.mulVec y))) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct y ((P.transpose * A * P).mulVec y) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct y ((Matrix.diagonal d).mulVec y) := by rw [hP]
    _ = ∑ i : Fin n, d i * (y i * y i) := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ => by ring

private lemma diagCounts_sum_eq {F : Type u} [Zero F] [LinearOrder F] {n : ℕ} (d : Fin n → F) :
    (Finset.univ.filter fun i : Fin n => 0 < d i).card +
      (Finset.univ.filter fun i : Fin n => d i < 0).card +
      (Finset.univ.filter fun i : Fin n => d i = 0).card = n := by
  have h1 : Disjoint (Finset.univ.filter fun i : Fin n => 0 < d i)
      (Finset.univ.filter fun i : Fin n => d i < 0) := by
    rw [Finset.disjoint_filter]
    intro i _ hpos hneg
    exact lt_asymm hpos hneg
  have h2 : Disjoint ((Finset.univ.filter fun i : Fin n => 0 < d i) ∪
      (Finset.univ.filter fun i : Fin n => d i < 0))
      (Finset.univ.filter fun i : Fin n => d i = 0) := by
    rw [Finset.disjoint_left]
    intro i hi h0
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi h0
    rcases hi with hpos | hneg
    · exact ne_of_gt hpos h0
    · exact ne_of_lt hneg h0
  have hunion : ((Finset.univ.filter fun i : Fin n => 0 < d i) ∪
      (Finset.univ.filter fun i : Fin n => d i < 0)) ∪
      (Finset.univ.filter fun i : Fin n => d i = 0) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy (d i) 0 with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inl hgt)
  rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2, hunion,
    Finset.card_fin]

private lemma quadraticForm_equiv_weightedSumSquares_of_congr {F : Type u} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} {P : Matrix.GeneralLinearGroup (Fin n) F} {d : Fin n → F}
    (hP : P.val.transpose * A * P.val = Matrix.diagonal d) :
    ((Matrix.toBilin' A).toQuadraticMap).Equivalent (QuadraticMap.weightedSumSquares F d) := by
  let L : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    { toLinearMap := P.val.mulVecLin
      invFun := P.inv.mulVecLin
      left_inv := fun x => by
        change P.inv.mulVec (P.val.mulVec x) = x
        rw [Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec]
      right_inv := fun x => by
        change P.val.mulVec (P.inv.mulVec x) = x
        rw [Matrix.mulVec_mulVec, P.val_inv, Matrix.one_mulVec] }
  let iso : QuadraticMap.IsometryEquiv (QuadraticMap.weightedSumSquares F d)
      (Matrix.toBilin' A).toQuadraticMap :=
    { toLinearEquiv := L
      map_app' := fun y => by
        simp only [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply']
        change dotProduct (P.val.mulVec y) (A.mulVec (P.val.mulVec y)) =
          QuadraticMap.weightedSumSquares F d y
        rw [dotProduct_mulVec_congr_diag hP, QuadraticMap.weightedSumSquares_apply]
        refine Finset.sum_congr rfl fun i _ => by simp only [smul_eq_mul] }
  exact ⟨iso.symm⟩

/-- **Sylvester Inertia Well-Definedness (via Mathlib `QuadraticForm.Signature`):** any two
`GL_n(F)` congruence diagonalizations of a matrix `A` over a linearly ordered field `F` have
identical `(posCount, negCount, zeroCount)`. -/
theorem diagInertiaTriple_eq_of_congr {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    {P Q : Matrix.GeneralLinearGroup (Fin n) F} {d₁ d₂ : Fin n → F}
    (hP : P.val.transpose * A * P.val = Matrix.diagonal d₁)
    (hQ : Q.val.transpose * A * Q.val = Matrix.diagonal d₂) :
    diagInertiaTriple d₁ = diagInertiaTriple d₂ := by
  have heq1 := quadraticForm_equiv_weightedSumSquares_of_congr hP
  have heq2 := quadraticForm_equiv_weightedSumSquares_of_congr hQ
  have hpos_card : ∀ d : Fin n → F,
      (Finset.univ.filter fun i : Fin n => 0 < d i).card = {i : Fin n | 0 < d i}.ncard := by
    intro d
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  have hneg_card : ∀ d : Fin n → F,
      (Finset.univ.filter fun i : Fin n => d i < 0).card = {i : Fin n | d i < 0}.ncard := by
    intro d
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  have hpos : (Finset.univ.filter fun i : Fin n => 0 < d₁ i).card =
      (Finset.univ.filter fun i : Fin n => 0 < d₂ i).card := by
    rw [hpos_card d₁, hpos_card d₂,
      ← QuadraticForm.sigPos_of_equiv_weightedSumSquares heq1,
      ← QuadraticForm.sigPos_of_equiv_weightedSumSquares heq2]
  have hneg : (Finset.univ.filter fun i : Fin n => d₁ i < 0).card =
      (Finset.univ.filter fun i : Fin n => d₂ i < 0).card := by
    rw [hneg_card d₁, hneg_card d₂,
      ← QuadraticForm.sigNeg_of_equiv_weightedSumSquares heq1,
      ← QuadraticForm.sigNeg_of_equiv_weightedSumSquares heq2]
  have hzero : (Finset.univ.filter fun i : Fin n => d₁ i = 0).card =
      (Finset.univ.filter fun i : Fin n => d₂ i = 0).card := by
    have hs1 := diagCounts_sum_eq d₁
    have hs2 := diagCounts_sum_eq d₂
    omega
  unfold diagInertiaTriple
  rw [hpos, hneg, hzero]

/-- **Computable Sylvester Inertia Specification & Uniqueness (`∃!`):** for every symmetric matrix
`A` over a linearly ordered field `F`, the computable triple `sylvesterInertia A` sums to `n`,
matches every `GL_n(F)` congruence diagonalization of `A`, and is the unique realized inertia
triple. -/
theorem sylvesterInertia_spec {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) F} (hA : A.IsSymm) :
    (let (p, q, z) := sylvesterInertia A; p + q + z = n) ∧
    (∀ (P : Matrix.GeneralLinearGroup (Fin n) F) (d : Fin n → F),
      P.val.transpose * A * P.val = Matrix.diagonal d →
      diagInertiaTriple d = sylvesterInertia A) ∧
    ∃! sig : ℕ × ℕ × ℕ,
      ∃ (P : Matrix.GeneralLinearGroup (Fin n) F) (d : Fin n → F),
        P.val.transpose * A * P.val = Matrix.diagonal d ∧ diagInertiaTriple d = sig := by
  have hlag := lagrangeCongrDiag_spec (two_ne_zero : (2 : F) ≠ 0) hA
  refine ⟨diagCounts_sum_eq _, fun P d hP => diagInertiaTriple_eq_of_congr hP hlag,
    ⟨sylvesterInertia A, ⟨(lagrangeCongrDiag (two_ne_zero : (2 : F) ≠ 0) A).fst,
      (lagrangeCongrDiag (two_ne_zero : (2 : F) ≠ 0) A).snd, hlag, rfl⟩, ?_⟩⟩
  rintro sig ⟨P, d, hP, rfl⟩
  exact diagInertiaTriple_eq_of_congr hP hlag

/-- Principal minor `det (A|_S)` indexed by an arbitrary subset `S : Finset (Fin n)` (equal to `1`
when `S = ∅`), defined via Mathlib's `Matrix.toBlock`. -/
@[expose] def principalMinor {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) : R :=
  (A.toBlock (· ∈ S) (· ∈ S)).det

private def leadingSubmatrix {R : Type u} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : Fin n) : Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) R :=
  A.submatrix (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩)
    (fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩)

/-- Leading principal minor `Δ_k(A)` of the `(k + 1) × (k + 1)` top-left principal submatrix of `A`
for `k : Fin n`. -/
@[expose] def leadingMinor {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : Fin n) : R :=
  (A.submatrix (fun i : Fin (k.val + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩)
    (fun i : Fin (k.val + 1) => ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩)).det

/-- Augmented leading-minor sequence `(1, Δ_0(A), Δ_1(A), ..., Δ_{n-1}(A)) : Fin (n + 1) → R`. -/
@[expose] def leadingMinorChain {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : Fin (n + 1)) : R :=
  if hk : k.val = 0 then 1
  else leadingMinor A ⟨k.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero hk) k.isLt⟩

/-- C. G. J. Jacobi's minor-ratio diagonal vector `k ↦ Δ_k(A) * Δ_{k-1}(A)⁻¹`
(with `Δ_{-1} = 1`). -/
@[expose] def jacobiMinorRatio {K : Type u} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (k : Fin n) : K :=
  leadingMinorChain A k.succ * (leadingMinorChain A k.castSucc)⁻¹

/-- Unit upper-triangular predicate built on Mathlib's `Matrix.IsUpperTriangular`: `1` on the main
diagonal and `0` strictly below it. -/
@[expose] def IsUnitUpperTri {R : Type u} [Zero R] [One R] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, U i i = 1) ∧ U.IsUpperTriangular

private lemma isUnitUpperTri_one {R : Type u} [Zero R] [One R] {n : ℕ} :
    IsUnitUpperTri (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨fun i => by simp, Matrix.blockTriangular_one⟩

private lemma isUnitUpperTri_mul {R : Type u} [Semiring R] {n : ℕ}
    {U V : Matrix (Fin n) (Fin n) R} (hU : IsUnitUpperTri U) (hV : IsUnitUpperTri V) :
    IsUnitUpperTri (U * V) := by
  refine ⟨fun i => ?_, hU.right.mul hV.right⟩
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · rw [hU.left i, hV.left i, mul_one]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hU.right hlt, zero_mul]
    · rw [hV.right hgt, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma isUnitUpperTri_det {R : Type u} [CommRing R] {n : ℕ}
    {U : Matrix (Fin n) (Fin n) R} (hU : IsUnitUpperTri U) : U.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular hU.right]
  exact Finset.prod_eq_one fun i _ => hU.left i

private lemma isUnitUpperTri_inv {K : Type u} [Field K] {n : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin n) K) (hU : IsUnitUpperTri U.val) :
    IsUnitUpperTri U.inv := by
  have hdown : ∀ (d : ℕ) (i j : Fin n), n - 1 - i.val = d →
      (j < i → U.inv i j = 0) ∧ (i = j → U.inv i j = 1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hd
      have hmul := congrArg (fun M => M i j) U.val_inv
      simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
      have hsum_le : j ≤ i → (∑ k : Fin n, U.val i k * U.inv k j) = U.inv i j := by
        intro hji_le
        rw [Finset.sum_eq_single i]
        · rw [hU.left i, one_mul]
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [hU.right hlt, zero_mul]
          · have hklt : n - 1 - k.val < d := by omega
            rw [(ih _ hklt k j rfl).left (lt_of_le_of_lt hji_le hgt), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      refine ⟨fun hji => ?_, fun hij => ?_⟩
      · rw [hsum_le (le_of_lt hji)] at hmul
        simpa only [ne_of_gt hji, ↓reduceIte] using hmul
      · subst hij
        rw [hsum_le le_rfl] at hmul
        simpa only [↓reduceIte] using hmul
  exact ⟨fun i => (hdown _ i i rfl).right rfl, fun i j hji => (hdown _ i j rfl).left hji⟩

private def liftCastSuccGL {K : Type u} [Field K] {m : ℕ}
    (Q : Matrix.GeneralLinearGroup (Fin m) K) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) K where
  val := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
      (fun i' => Fin.lastCases 0 (fun j' => Q.val i' j') j) i
  inv := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
      (fun i' => Fin.lastCases 0 (fun j' => Q.inv i' j') j) i
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_castSucc]; simp
      · rw [Fin.sum_univ_castSucc]; simp [(Fin.castSucc_ne_last j').symm]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_castSucc]; simp
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero,
          Fin.castSucc_inj]
        have hq := congrArg (fun M => M i' j') Q.val_inv
        simpa only [Matrix.mul_apply, Matrix.one_apply] using hq
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_castSucc]; simp
      · rw [Fin.sum_univ_castSucc]; simp [(Fin.castSucc_ne_last j').symm]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_castSucc]; simp
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero,
          Fin.castSucc_inj]
        have hq := congrArg (fun M => M i' j') Q.inv_val
        simpa only [Matrix.mul_apply, Matrix.one_apply] using hq

private def elimLastGL {K : Type u} [Field K] {m : ℕ} (col : Fin m → K) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) K where
  val := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
      (fun i' => Fin.lastCases (col i') (fun j' => if i' = j' then 1 else 0) j) i
  inv := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
      (fun i' => Fin.lastCases (-col i') (fun j' => if i' = j' then 1 else 0) j) i
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_castSucc]; simp
      · rw [Fin.sum_univ_castSucc]; simp [(Fin.castSucc_ne_last j').symm]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_one, Fin.castSucc_ne_last,
          ↓reduceIte]
        have hsum : (∑ x : Fin m, (if i' = x then (1 : K) else 0) * -col x) = -col i' := by
          simp
        rw [hsum, neg_add_cancel]
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero,
          Fin.castSucc_inj]
        simp
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_castSucc]; simp
      · rw [Fin.sum_univ_castSucc]; simp [(Fin.castSucc_ne_last j').symm]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_one, Fin.castSucc_ne_last,
          ↓reduceIte]
        have hsum : (∑ x : Fin m, (if i' = x then (1 : K) else 0) * col x) = col i' := by
          simp
        rw [hsum, add_neg_cancel]
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero,
          Fin.castSucc_inj]
        simp

/-- Computable unit upper-triangular congruence diagonalizer `jacobiUnitUpperDiag A ∈ GL_n(K)` when
all leading principal minors of symmetric `A` are nonzero (works over every field, all chars). -/
def jacobiUnitUpperDiag {K : Type u} [Field K] :
    {n : ℕ} → Matrix (Fin n) (Fin n) K → Matrix.GeneralLinearGroup (Fin n) K
  | 0, _ => 1
  | m + 1, A =>
    let U_m := jacobiUnitUpperDiag (A.submatrix Fin.castSucc Fin.castSucc)
    let U₁ := liftCastSuccGL U_m
    let M := U₁.val.transpose * A * U₁.val
    let col : Fin m → K := fun i => -(M i.castSucc i.castSucc)⁻¹ * M i.castSucc (Fin.last m)
    U₁ * elimLastGL col

/-- Number of strict sign preservations in `(1, Δ_0(A), ..., Δ_{n-1}(A))`. -/
@[expose] def jacobiSignPreservations {F : Type u} [CommRing F] [LinearOrder F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : ℕ :=
  (Finset.univ.filter fun k : Fin n =>
    0 < leadingMinorChain A k.castSucc * leadingMinorChain A k.succ).card

/-- Number of strict sign changes in `(1, Δ_0(A), ..., Δ_{n-1}(A))`. -/
@[expose] def jacobiSignChanges {F : Type u} [CommRing F] [LinearOrder F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : ℕ :=
  (Finset.univ.filter fun k : Fin n =>
    leadingMinorChain A k.castSucc * leadingMinorChain A k.succ < 0).card

private lemma leadingMinor_castSucc {R : Type u} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (k : Fin m) :
    leadingMinor (A.submatrix Fin.castSucc Fin.castSucc) k = leadingMinor A k.castSucc := by
  unfold leadingMinor
  congr 1

private lemma leadingMinor_last {R : Type u} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    leadingMinor A (Fin.last m) = A.det := by
  unfold leadingMinor
  congr 1

private lemma leadingMinorChain_castSucc {R : Type u} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (k : Fin (m + 1)) :
    leadingMinorChain (A.submatrix Fin.castSucc Fin.castSucc) k =
      leadingMinorChain A k.castSucc := by
  unfold leadingMinorChain
  by_cases hk : k.val = 0
  · simp [hk]
  · simp only [hk, ↓reduceDIte, Fin.val_castSucc]
    exact leadingMinor_castSucc A _

private lemma jacobiMinorRatio_castSucc {K : Type u} [Field K] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i : Fin m) :
    jacobiMinorRatio (A.submatrix Fin.castSucc Fin.castSucc) i =
      jacobiMinorRatio A i.castSucc := by
  unfold jacobiMinorRatio
  rw [leadingMinorChain_castSucc, leadingMinorChain_castSucc]
  rfl

private lemma leadingMinorChain_ne_zero {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hmin : ∀ k : Fin n, leadingMinor A k ≠ 0)
    (k : Fin (n + 1)) : leadingMinorChain A k ≠ 0 := by
  unfold leadingMinorChain
  by_cases hk : k.val = 0
  · simp [hk]
  · simp only [hk, ↓reduceDIte]
    exact hmin _

private lemma prod_jacobiMinorRatio {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hmin : ∀ k : Fin n, leadingMinor A k ≠ 0) :
    (∏ i : Fin n, jacobiMinorRatio A i) = leadingMinorChain A (Fin.last n) := by
  induction n with
  | zero =>
    simp [leadingMinorChain]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    have hsub : ∀ k : Fin m,
        leadingMinor (A.submatrix Fin.castSucc Fin.castSucc) k ≠ 0 := fun k => by
      rw [leadingMinor_castSucc]
      exact hmin k.castSucc
    have hprod : (∏ i : Fin m, jacobiMinorRatio A i.castSucc) =
        leadingMinorChain A (Fin.last m).castSucc := by
      have h1 := ih hsub
      rw [leadingMinorChain_castSucc] at h1
      simpa only [jacobiMinorRatio_castSucc] using h1
    rw [hprod]
    unfold jacobiMinorRatio
    have hne : leadingMinorChain A (Fin.last m).castSucc ≠ 0 :=
      leadingMinorChain_ne_zero hmin (Fin.last m).castSucc
    have hsucc : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    rw [hsucc, mul_comm (leadingMinorChain A (Fin.last (m + 1))), ← mul_assoc,
      mul_inv_cancel₀ hne, one_mul]

private lemma isUnitUpperTri_liftCastSuccGL {K : Type u} [Field K] {m : ℕ}
    {Q : Matrix.GeneralLinearGroup (Fin m) K} (hQ : IsUnitUpperTri Q.val) :
    IsUnitUpperTri (liftCastSuccGL Q).val := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [liftCastSuccGL]
    · simp [liftCastSuccGL, hQ.left i']
  · refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
      intro hji
    · exact absurd hji (lt_irrefl _)
    · simp [liftCastSuccGL]
    · exact absurd hji (not_lt.mpr (Fin.le_last _))
    · simp only [liftCastSuccGL, Matrix.of_apply, Fin.lastCases_castSucc]
      exact hQ.right (Fin.castSucc_lt_castSucc_iff.mp hji)

private lemma isUnitUpperTri_elimLastGL {K : Type u} [Field K] {m : ℕ} (col : Fin m → K) :
    IsUnitUpperTri (elimLastGL col).val := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [elimLastGL]
    · simp [elimLastGL]
  · refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
      intro hji
    · exact absurd hji (lt_irrefl _)
    · simp [elimLastGL]
    · exact absurd hji (not_lt.mpr (Fin.le_last _))
    · simp only [elimLastGL, Matrix.of_apply, Fin.lastCases_castSucc]
      simp only [ne_of_gt (Fin.castSucc_lt_castSucc_iff.mp hji), ↓reduceIte]

/-- **C. G. J. Jacobi's (1857) Leading-Minor Congruence Diagonalization (`∃!`, All Fields):** if
`A` is symmetric and every leading principal minor `leadingMinor A k` is nonzero, then
`U := jacobiUnitUpperDiag A` is the unique unit upper-triangular matrix carrying `A` to a diagonal
matrix under congruence, with `U.valᵀ * A * U.val = Matrix.diagonal (jacobiMinorRatio A)` and
`U.val.det = 1`. -/
theorem jacobi_leadingMinor_diagonalization {K : Type u} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    (hmin : ∀ k : Fin n, leadingMinor A k ≠ 0) :
    let U := jacobiUnitUpperDiag A
    IsUnitUpperTri U.val ∧
      U.val.det = 1 ∧
      U.val.transpose * A * U.val = Matrix.diagonal (jacobiMinorRatio A) ∧
      ∀ (V : Matrix (Fin n) (Fin n) K) (d : Fin n → K),
        IsUnitUpperTri V → V.transpose * A * V = Matrix.diagonal d →
        V = U.val ∧ d = jacobiMinorRatio A := by
  have hmain : ∀ {m : ℕ} {B : Matrix (Fin m) (Fin m) K}, B.IsSymm →
      (∀ k : Fin m, leadingMinor B k ≠ 0) →
      IsUnitUpperTri (jacobiUnitUpperDiag B).val ∧
        (jacobiUnitUpperDiag B).val.transpose * B * (jacobiUnitUpperDiag B).val =
          Matrix.diagonal (jacobiMinorRatio B) := by
    intro m
    induction m with
    | zero =>
      intro B _ _
      exact ⟨isUnitUpperTri_one, Matrix.ext fun i => i.elim0⟩
    | succ m ih =>
      intro B hB hBmin
      let B_m := B.submatrix Fin.castSucc Fin.castSucc
      have hBmSymm : B_m.IsSymm := by
        ext i j
        exact hB.apply i.castSucc j.castSucc
      have hBmMin : ∀ k : Fin m, leadingMinor B_m k ≠ 0 := fun k => by
        rw [leadingMinor_castSucc]
        exact hBmin k.castSucc
      obtain ⟨hUm_tri, hUm_diag⟩ := ih hBmSymm hBmMin
      let U_m := jacobiUnitUpperDiag B_m
      let U₁ := liftCastSuccGL U_m
      let M := U₁.val.transpose * B * U₁.val
      let col : Fin m → K := fun i => -(M i.castSucc i.castSucc)⁻¹ * M i.castSucc (Fin.last m)
      let U₂ := elimLastGL col
      have hU_eq : jacobiUnitUpperDiag B = U₁ * U₂ := rfl
      have hU_tri : IsUnitUpperTri (U₁ * U₂).val :=
        isUnitUpperTri_mul (isUnitUpperTri_liftCastSuccGL hUm_tri) (isUnitUpperTri_elimLastGL col)
      have hMsymm : M.IsSymm := isSymm_congr hB U₁.val
      have hM_tl : ∀ i j : Fin m,
          M i.castSucc j.castSucc = if i = j then jacobiMinorRatio B_m i else 0 := by
        intro i j
        have hMij : M i.castSucc j.castSucc =
            (U_m.val.transpose * B_m * U_m.val) i j := by
          simp only [M, U₁, liftCastSuccGL, B_m, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.of_apply, Matrix.submatrix_apply]
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [Fin.sum_univ_castSucc]
          simp
        rw [hMij, hUm_diag, Matrix.diagonal_apply]
      have hdm_ne : ∀ i : Fin m, jacobiMinorRatio B_m i ≠ 0 := fun i =>
        mul_ne_zero (leadingMinorChain_ne_zero hBmMin i.succ)
          (inv_ne_zero (leadingMinorChain_ne_zero hBmMin i.castSucc))
      let D : Matrix (Fin (m + 1)) (Fin (m + 1)) K := U₂.val.transpose * M * U₂.val
      have hDsymm : D.IsSymm := isSymm_congr hMsymm U₂.val
      have hD_eq : (U₁ * U₂).val.transpose * B * (U₁ * U₂).val = D := by
        simp only [Units.val_mul]
        rw [congr_mul]
      have hU2M : ∀ (i' : Fin m) (k : Fin (m + 1)),
          (U₂.val.transpose * M) i'.castSucc k = M i'.castSucc k := by
        intro i' k
        simp only [U₂, elimLastGL, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
        rw [Fin.sum_univ_castSucc]
        simp
      have hD_cast_last : ∀ i' : Fin m, D i'.castSucc (Fin.last m) = 0 := by
        intro i'
        change ((U₂.val.transpose * M) * U₂.val) i'.castSucc (Fin.last m) = 0
        rw [Matrix.mul_apply]
        simp_rw [hU2M i']
        rw [Fin.sum_univ_castSucc]
        simp only [U₂, elimLastGL, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
          mul_one]
        have hsum : (∑ x : Fin m, M i'.castSucc x.castSucc * col x) =
            jacobiMinorRatio B_m i' * col i' := by
          rw [Finset.sum_eq_single i']
          · rw [hM_tl i' i']; simp only [↓reduceIte]
          · intro k _ hki
            rw [hM_tl i' k]
            simp only [hki.symm, ↓reduceIte, zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i') hi
        rw [hsum]
        have hcol : col i' = -(jacobiMinorRatio B_m i')⁻¹ * M i'.castSucc (Fin.last m) := by
          simp only [col, hM_tl i' i', ↓reduceIte]
        rw [hcol, neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (hdm_ne i'), one_mul,
          neg_add_cancel]
      have hD_diag :
          D = Matrix.diagonal (Fin.snoc (jacobiMinorRatio B_m) (D (Fin.last m) (Fin.last m))) := by
        ext i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp
          · rw [Matrix.diagonal_apply]
            simp only [(Fin.castSucc_ne_last j').symm, ↓reduceIte]
            rw [← hDsymm.apply (Fin.last m) j'.castSucc, hD_cast_last j']
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · rw [Matrix.diagonal_apply]
            simp only [Fin.castSucc_ne_last i', ↓reduceIte]
            exact hD_cast_last i'
          · change ((U₂.val.transpose * M) * U₂.val) i'.castSucc j'.castSucc =
              Matrix.diagonal (Fin.snoc (jacobiMinorRatio B_m) (D (Fin.last m) (Fin.last m)))
                i'.castSucc j'.castSucc
            rw [Matrix.mul_apply, Matrix.diagonal_apply]
            simp_rw [hU2M i']
            rw [Fin.sum_univ_castSucc]
            simp only [U₂, elimLastGL, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
              mul_zero, add_zero, Fin.castSucc_inj, Fin.snoc_castSucc]
            have hsum :
                (∑ x : Fin m, M i'.castSucc x.castSucc * (if x = j' then (1 : K) else 0)) =
                  M i'.castSucc j'.castSucc := by
              simp
            rw [hsum, hM_tl i' j']
      have hdetD : D.det = B.det := by
        rw [← hD_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
          isUnitUpperTri_det hU_tri, one_mul, mul_one]
      have hdet_rhs :
          D.det = leadingMinorChain B (Fin.last m).castSucc * D (Fin.last m) (Fin.last m) := by
        conv_lhs => rw [hD_diag]
        rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [prod_jacobiMinorRatio hBmMin]
        dsimp only [B_m]
        rw [leadingMinorChain_castSucc]
      have hBdet_chain : B.det = leadingMinorChain B (Fin.last m).succ := by
        rw [← leadingMinor_last B]
        unfold leadingMinorChain
        simp only [Fin.val_succ, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceDIte, Nat.add_sub_cancel]
        rfl
      have hlast : D (Fin.last m) (Fin.last m) = jacobiMinorRatio B (Fin.last m) := by
        unfold jacobiMinorRatio
        have hne := leadingMinorChain_ne_zero hBmin (Fin.last m).castSucc
        have heq : leadingMinorChain B (Fin.last m).castSucc * D (Fin.last m) (Fin.last m) =
            leadingMinorChain B (Fin.last m).succ := by
          rw [← hdet_rhs, hdetD, hBdet_chain]
        have hmul := congrArg (fun x => x * (leadingMinorChain B (Fin.last m).castSucc)⁻¹) heq
        rw [mul_comm (leadingMinorChain B (Fin.last m).castSucc), mul_assoc,
          mul_inv_cancel₀ hne, mul_one] at hmul
        exact hmul
      have hvec : Fin.snoc (jacobiMinorRatio B_m) (D (Fin.last m) (Fin.last m)) =
          jacobiMinorRatio B := by
        ext i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp [hlast]
        · simp only [Fin.snoc_castSucc, B_m, jacobiMinorRatio_castSucc]
      rw [hU_eq]
      refine ⟨hU_tri, ?_⟩
      rw [hD_eq, hD_diag, hvec]
  obtain ⟨hU_tri, hU_diag⟩ := hmain hA hmin
  refine ⟨hU_tri, isUnitUpperTri_det hU_tri, hU_diag, ?_⟩
  intro V d hV_tri hV_diag
  let U := jacobiUnitUpperDiag A
  let W := U.inv * V
  have hW_tri : IsUnitUpperTri W := isUnitUpperTri_mul (isUnitUpperTri_inv U hU_tri) hV_tri
  have hW_congr : W.transpose * Matrix.diagonal (jacobiMinorRatio A) * W = Matrix.diagonal d := by
    have hUV : U.val * W = V := by
      simp only [W, ← Matrix.mul_assoc, U.val_inv, Matrix.one_mul]
    rw [← hU_diag, ← congr_mul, hUV, hV_diag]
  have hd0_ne : ∀ r : Fin n, jacobiMinorRatio A r ≠ 0 := fun r =>
    mul_ne_zero (leadingMinorChain_ne_zero hmin r.succ)
      (inv_ne_zero (leadingMinorChain_ne_zero hmin r.castSucc))
  have hW_upper : ∀ (r : ℕ) (hr : r < n) (c : Fin n), ⟨r, hr⟩ < c → W ⟨r, hr⟩ c = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr c hrc
      let r' : Fin n := ⟨r, hr⟩
      have hent := congrArg (fun M => M r' c) hW_congr
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] at hent
      have hmul_diag : ∀ k : Fin n,
          (∑ x : Fin n, W x r' * (if x = k then jacobiMinorRatio A x else 0)) =
            W k r' * jacobiMinorRatio A k := by
        intro k
        simp
      simp_rw [hmul_diag] at hent
      have hr'c : r' ≠ c := ne_of_lt hrc
      simp only [hr'c, ↓reduceIte] at hent
      have hsum : (∑ k : Fin n, W k r' * jacobiMinorRatio A k * W k c) =
          jacobiMinorRatio A r' * W r' c := by
        rw [Finset.sum_eq_single r']
        · rw [hW_tri.left r', one_mul]
        · intro k _ hkr
          rcases lt_or_gt_of_ne hkr with hlt | hgt
          · have hklt : k.val < r := hlt
            have hkc : k < c := lt_trans hlt hrc
            have hWkc : W k c = 0 := ih k.val hklt k.isLt c hkc
            rw [hWkc, mul_zero]
          · rw [hW_tri.right hgt, zero_mul, zero_mul]
        · intro hr'; exact absurd (Finset.mem_univ r') hr'
      rw [hsum] at hent
      exact (mul_eq_zero.mp hent).resolve_left (hd0_ne r')
  have hW_one : W = 1 := by
    ext i j
    rw [Matrix.one_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [ne_of_lt hij, ↓reduceIte]
      exact hW_upper i.val i.isLt j hij
    · simp only [↓reduceIte, hW_tri.left i]
    · simp only [ne_of_gt hji, ↓reduceIte, hW_tri.right hji]
  have hVU : V = U.val := by
    calc
      V = U.val * W := by simp only [W, ← Matrix.mul_assoc, U.val_inv, Matrix.one_mul]
      _ = U.val := by rw [hW_one, Matrix.mul_one]
  refine ⟨hVU, ?_⟩
  ext i
  have hd_eq : Matrix.diagonal d = Matrix.diagonal (jacobiMinorRatio A) := by
    rw [← hV_diag, hVU, hU_diag]
  simpa only [Matrix.diagonal_apply, ↓reduceIte] using congrArg (fun M => M i i) hd_eq

/-- **C. G. J. Jacobi's (1857) Sign-Change Rule for Sylvester Inertia:** over every linearly ordered
field `F`, whenever all leading principal minors `Δ_0, ..., Δ_{n-1}` of symmetric `A` are nonzero,
`posCount` equals `jacobiSignPreservations A`, `negCount` equals `jacobiSignChanges A`, and
`zeroCount = 0`. -/
theorem jacobi_inertia_signChanges {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) F} (hA : A.IsSymm)
    (hmin : ∀ k : Fin n, leadingMinor A k ≠ 0) :
    sylvesterInertia A = (jacobiSignPreservations A, jacobiSignChanges A, 0) := by
  obtain ⟨_, _, hU_diag, _⟩ := jacobi_leadingMinor_diagonalization hA hmin
  have huniq := (sylvesterInertia_spec hA).right.left (jacobiUnitUpperDiag A)
    (jacobiMinorRatio A) hU_diag
  rw [← huniq]
  unfold diagInertiaTriple jacobiSignPreservations jacobiSignChanges jacobiMinorRatio
  have hratio_id : ∀ k : Fin n,
      leadingMinorChain A k.succ * (leadingMinorChain A k.castSucc)⁻¹ =
        (leadingMinorChain A k.castSucc * leadingMinorChain A k.succ) *
          ((leadingMinorChain A k.castSucc)⁻¹ * (leadingMinorChain A k.castSucc)⁻¹) ∧
      0 < (leadingMinorChain A k.castSucc)⁻¹ * (leadingMinorChain A k.castSucc)⁻¹ := by
    intro k
    have ha : leadingMinorChain A k.castSucc ≠ 0 := leadingMinorChain_ne_zero hmin k.castSucc
    refine ⟨?_, mul_self_pos.mpr (inv_ne_zero ha)⟩
    have hcancel : leadingMinorChain A k.castSucc * (leadingMinorChain A k.castSucc)⁻¹ = 1 :=
      mul_inv_cancel₀ ha
    calc
      leadingMinorChain A k.succ * (leadingMinorChain A k.castSucc)⁻¹
          = (leadingMinorChain A k.castSucc * (leadingMinorChain A k.castSucc)⁻¹) *
              (leadingMinorChain A k.succ * (leadingMinorChain A k.castSucc)⁻¹) := by
            rw [hcancel, one_mul]
      _ = (leadingMinorChain A k.castSucc * leadingMinorChain A k.succ) *
            ((leadingMinorChain A k.castSucc)⁻¹ * (leadingMinorChain A k.castSucc)⁻¹) := by ring
  have hpos : (Finset.univ.filter fun k : Fin n =>
        0 < leadingMinorChain A k.succ * (leadingMinorChain A k.castSucc)⁻¹) =
      (Finset.univ.filter fun k : Fin n =>
        0 < leadingMinorChain A k.castSucc * leadingMinorChain A k.succ) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨hid, hsq⟩ := hratio_id k
    rw [hid]
    exact mul_pos_iff_of_pos_right hsq
  have hneg : (Finset.univ.filter fun k : Fin n =>
        leadingMinorChain A k.succ * (leadingMinorChain A k.castSucc)⁻¹ < 0) =
      (Finset.univ.filter fun k : Fin n =>
        leadingMinorChain A k.castSucc * leadingMinorChain A k.succ < 0) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨hid, hsq⟩ := hratio_id k
    rw [hid]
    exact ⟨fun h => neg_of_mul_neg_left h (le_of_lt hsq), fun h => mul_neg_of_neg_of_pos h hsq⟩
  have hzero : (Finset.univ.filter fun k : Fin n =>
      leadingMinorChain A k.succ * (leadingMinorChain A k.castSucc)⁻¹ = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k _
    exact mul_ne_zero (leadingMinorChain_ne_zero hmin k.succ)
      (inv_ne_zero (leadingMinorChain_ne_zero hmin k.castSucc))
  rw [hpos, hneg, hzero, Finset.card_empty]

/-- **All-`CommRing` Diagonal-Shift Principal-Minor Expansion:** for every `n × n` matrix `A` and
diagonal vector `w` over a commutative ring `R`,
`det (A + diagonal w) = ∑ S, (∏ i ∉ S, w i) * principalMinor A S`. -/
theorem det_add_diagonal_eq_sum_principalMinor {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (w : Fin n → R) :
    (A + Matrix.diagonal w).det =
      ∑ S : Finset (Fin n),
        (∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S), w i) * principalMinor A S := by
  rw [Matrix.det_apply]
  have hexp : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, (A + Matrix.diagonal w) (σ i) i) =
        ∑ S : Finset (Fin n),
          (∏ i ∈ S, A (σ i) i) *
            ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S),
              if σ i = i then w i else 0 := by
    intro σ
    have hdiag : (∏ i : Fin n, (A + Matrix.diagonal w) (σ i) i) =
        ∏ i : Fin n, (A (σ i) i + if σ i = i then w i else 0) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Matrix.add_apply, Matrix.diagonal_apply]
      by_cases h : σ i = i
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
    rw [hdiag,
      Finset.prod_add (fun i => A (σ i) i) (fun i => if σ i = i then w i else 0) Finset.univ]
    have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := Finset.powerset_univ
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 2
    ext i
    simp
  simp_rw [hexp, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  let fixPred : Equiv.Perm (Fin n) → Prop := fun σ => ∀ i : Fin n, i ∉ S → σ i = i
  have hmem_iff : ∀ {σ : Equiv.Perm (Fin n)}, fixPred σ → ∀ x : Fin n, σ x ∈ S ↔ x ∈ S := by
    intro σ hfix x
    constructor
    · intro hx
      by_contra hx'
      have hfx := hfix x hx'
      rw [hfx] at hx
      exact hx' hx
    · intro hx
      by_contra hx'
      have hfx := hfix (σ x) hx'
      have hxeq : σ x = x := σ.injective hfx
      rw [hxeq] at hx'
      exact hx' hx
  have hvanish : ∀ σ : Equiv.Perm (Fin n), ¬ fixPred σ →
      Equiv.Perm.sign σ • ((∏ i ∈ S, A (σ i) i) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S), if σ i = i then w i else 0) = 0 := by
    intro σ hnot
    have hex : ∃ i : Fin n, i ∉ S ∧ σ i ≠ i := by
      by_contra h
      push Not at h
      exact hnot h
    obtain ⟨i₀, hi₀S, hi₀ne⟩ := hex
    have hprod0 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S),
        if σ i = i then w i else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀S⟩)
        (by simp only [hi₀ne, ↓reduceIte])
    rw [hprod0, mul_zero, smul_zero]
  rw [← Finset.sum_subset (Finset.filter_subset fixPred Finset.univ) (fun σ _ hσ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact hvanish σ hσ)]
  unfold principalMinor
  rw [Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_bij (fun σ hσ => σ.subtypePerm (hmem_iff (Finset.mem_filter.mp hσ).right))
    (fun _ _ => Finset.mem_univ _)
    (fun σ₁ hσ₁ σ₂ hσ₂ heq => by
      have hfix1 : fixPred σ₁ := (Finset.mem_filter.mp hσ₁).right
      have hfix2 : fixPred σ₂ := (Finset.mem_filter.mp hσ₂).right
      apply Equiv.Perm.ext
      intro x
      by_cases hx : x ∈ S
      · simpa only [Equiv.Perm.subtypePerm_apply] using
          congrArg Subtype.val (Equiv.Perm.congr_fun heq ⟨x, hx⟩)
      · rw [hfix1 x hx, hfix2 x hx])
    (fun τ _ => by
      refine ⟨τ.extendDomain (Equiv.refl {j : Fin n // j ∈ S}), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi
        exact Equiv.Perm.extendDomain_apply_not_subtype τ (Equiv.refl _) hi
      · apply Equiv.Perm.ext
        rintro ⟨x, hx⟩
        apply Subtype.ext
        simp only [Equiv.Perm.subtypePerm_apply]
        have h := Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl {j : Fin n // j ∈ S}) hx
        simpa only [Equiv.refl_apply, Equiv.refl_symm] using h)
    (fun σ hσ => by
      have hfix : fixPred σ := (Finset.mem_filter.mp hσ).right
      let τ := σ.subtypePerm (hmem_iff hfix)
      have hσ_ext : τ.extendDomain (Equiv.refl {j : Fin n // j ∈ S}) = σ := by
        apply Equiv.Perm.ext
        intro x
        by_cases hx : x ∈ S
        · have h := Equiv.Perm.extendDomain_apply_subtype τ (Equiv.refl {j : Fin n // j ∈ S}) hx
          simpa only [Equiv.refl_apply, Equiv.refl_symm, τ, Equiv.Perm.subtypePerm_apply] using h
        · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hx, hfix x hx]
      have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign τ := by
        rw [← hσ_ext, Equiv.Perm.sign_extendDomain]
      have hw : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S),
          if σ i = i then w i else 0) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S), w i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [hfix i (Finset.mem_filter.mp hi).right, ↓reduceIte]
      have hA : (∏ i ∈ S, A (σ i) i) =
          ∏ x : {j : Fin n // j ∈ S}, A.toBlock (· ∈ S) (· ∈ S) (τ x) x := by
        rw [← Finset.prod_attach S]
        refine Finset.prod_bij (fun x _ => x) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => h) (fun x _ => ⟨x, Finset.mem_attach _ _, rfl⟩) (fun _ _ => rfl)
      rw [hsign, hw, hA, mul_comm, ← mul_smul_comm])

private lemma principalMinor_singleton {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : Fin n) : principalMinor A {k} = A k k := by
  let e : Fin 1 ≃ {j : Fin n // j ∈ ({k} : Finset (Fin n))} :=
    { toFun := fun _ => ⟨k, Finset.mem_singleton_self k⟩
      invFun := fun _ => 0
      left_inv := fun i => Fin.ext (Nat.lt_one_iff.mp i.isLt).symm
      right_inv := fun j => Subtype.ext (Finset.mem_singleton.mp j.property).symm }
  unfold principalMinor
  rw [← Matrix.det_reindex_self e.symm]
  exact Matrix.det_fin_one _

private lemma principalMinor_lagrange_prod {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F} (hA : A.IsSymm)
    (S : Finset (Fin n)) :
    ∃ (c : F) (d : Fin S.card → F) (xs : Fin S.card → (Fin n → F)),
      0 < c ∧ c * principalMinor A S = (∏ i : Fin S.card, d i) ∧
      (∀ i : Fin S.card, xs i ≠ 0 ∧ dotProduct (xs i) (A.mulVec (xs i)) = d i) := by
  let e : Fin S.card ≃ {j : Fin n // j ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let AS : Matrix (Fin S.card) (Fin S.card) F :=
    A.submatrix (fun i => (e i).val) (fun i => (e i).val)
  have hdet : principalMinor A S = AS.det := by
    unfold principalMinor
    rw [← Matrix.det_reindex_self e.symm]
    rfl
  have hAS_symm : AS.IsSymm := by
    ext i j
    exact hA.apply (e i).val (e j).val
  let liftVec : (Fin S.card → F) → (Fin n → F) :=
    fun v i => if h : i ∈ S then v (e.symm ⟨i, h⟩) else 0
  have hlift_ne : ∀ v : Fin S.card → F, v ≠ 0 → liftVec v ≠ 0 := by
    intro v hv h0
    apply hv
    ext k
    have hxk := congrFun h0 (e k).val
    simp only [liftVec, (e k).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply,
      Pi.zero_apply] at hxk
    exact hxk
  have hlift_quad : ∀ v : Fin S.card → F,
      dotProduct (liftVec v) (A.mulVec (liftVec v)) = dotProduct v (AS.mulVec v) := by
    intro v
    simp only [dotProduct, Matrix.mulVec, AS, Matrix.submatrix_apply]
    have houter : (∑ i : Fin n, liftVec v i * ∑ j : Fin n, A i j * liftVec v j) =
        ∑ i ∈ S, liftVec v i * ∑ j ∈ S, A i j * liftVec v j := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro j _ hj
        simp [liftVec, hj]
      · intro i _ hi
        simp [liftVec, hi]
    rw [houter, ← Finset.sum_attach S]
    refine Finset.sum_bij (fun i _ => e.symm i) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.symm.injective h)
      (fun k _ => ⟨e k, Finset.mem_attach _ _, e.symm_apply_apply k⟩)
      (fun i _ => ?_)
    simp only [liftVec, i.property, ↓reduceDIte, Equiv.apply_symm_apply]
    congr 1
    rw [← Finset.sum_attach S]
    refine Finset.sum_bij (fun j _ => e.symm j) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.symm.injective h)
      (fun k _ => ⟨e k, Finset.mem_attach _ _, e.symm_apply_apply k⟩)
      (fun j _ => ?_)
    simp only [j.property, ↓reduceDIte, Equiv.apply_symm_apply]
  let res := lagrangeCongrDiag (two_ne_zero : (2 : F) ≠ 0) AS
  have hlag := lagrangeCongrDiag_spec (two_ne_zero : (2 : F) ≠ 0) hAS_symm
  have hdetP_ne : res.fst.val.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det res.fst.val_inv
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  refine ⟨res.fst.val.det * res.fst.val.det, res.snd,
    fun i => liftVec (res.fst.val.mulVec (Pi.single i (1 : F))),
    mul_self_pos.mpr hdetP_ne, ?_, fun i => ?_⟩
  · rw [hdet]
    have h := congrArg Matrix.det hlag
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h
    linarith
  · let y : Fin S.card → F := Pi.single i (1 : F)
    have hPy0 : res.fst.val.mulVec y ≠ 0 := by
      intro h0
      have hy : y = 0 := by
        calc
          y = res.fst.inv.mulVec (res.fst.val.mulVec y) := by
            rw [Matrix.mulVec_mulVec, res.fst.inv_val, Matrix.one_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hye := congrFun hy i
      simp [y] at hye
    refine ⟨hlift_ne _ hPy0, ?_⟩
    rw [hlift_quad, dotProduct_mulVec_congr_diag hlag]
    change (∑ j : Fin S.card, res.snd j * (y j * y j)) = res.snd i
    rw [Finset.sum_eq_single i]
    · simp [y]
    · intro j _ hji
      simp [y, Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **J. J. Sylvester's Two-Way Positive-Definite Criterion (`iff`, All Linearly Ordered Fields):**
for a symmetric `n × n` matrix `A`, `∀ x ≠ 0, 0 < x ⬝ᵥ (A *ᵥ x)` holds iff every leading principal
minor `leadingMinor A k` is strictly positive, iff every principal minor is strictly positive, iff
`sylvesterInertia A = (n, 0, 0)`. -/
theorem sylvester_posDef_iff_leadingMinor {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F} (hA : A.IsSymm) :
    ((∀ x : Fin n → F, x ≠ 0 → 0 < dotProduct x (A.mulVec x)) ↔
      ∀ k : Fin n, 0 < leadingMinor A k) ∧
    ((∀ x : Fin n → F, x ≠ 0 → 0 < dotProduct x (A.mulVec x)) ↔
      ∀ S : Finset (Fin n), 0 < principalMinor A S) ∧
    ((∀ x : Fin n → F, x ≠ 0 → 0 < dotProduct x (A.mulVec x)) ↔
      sylvesterInertia A = (n, 0, 0)) := by
  have hlead_eq_princ : ∀ k : Fin n,
      leadingMinor A k = principalMinor A (Finset.univ.filter fun j : Fin n => j.val ≤ k.val) := by
    intro k
    let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.val ≤ k.val
    let e : Fin (k.val + 1) ≃ {j : Fin n // j ∈ S} :=
      { toFun := fun i => ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp i.isLt⟩⟩
        invFun := fun j => ⟨j.val.val, Nat.lt_succ_of_le (Finset.mem_filter.mp j.property).right⟩
        left_inv := fun i => by ext; rfl
        right_inv := fun j => by ext; rfl }
    unfold leadingMinor principalMinor
    rw [← Matrix.det_reindex_self e]
    rfl
  have h1 : (∀ x : Fin n → F, x ≠ 0 → 0 < dotProduct x (A.mulVec x)) →
      ∀ S : Finset (Fin n), 0 < principalMinor A S := by
    intro hPD S
    obtain ⟨c, d, xs, hc, heq, hxs⟩ := principalMinor_lagrange_prod hA S
    have hprod : 0 < ∏ i : Fin S.card, d i := Finset.prod_pos fun i _ => by
      obtain ⟨hne, hq⟩ := hxs i
      rw [← hq]
      exact hPD (xs i) hne
    rw [← heq] at hprod
    exact (mul_pos_iff_of_pos_left hc).mp hprod
  have h2 : (∀ S : Finset (Fin n), 0 < principalMinor A S) →
      ∀ k : Fin n, 0 < leadingMinor A k := fun hS k => by
    rw [hlead_eq_princ k]
    exact hS _
  have h3 : (∀ k : Fin n, 0 < leadingMinor A k) → sylvesterInertia A = (n, 0, 0) := by
    intro hk
    have hmin : ∀ k : Fin n, leadingMinor A k ≠ 0 := fun k => ne_of_gt (hk k)
    rw [jacobi_inertia_signChanges hA hmin]
    have hchain_pos : ∀ k : Fin (n + 1), 0 < leadingMinorChain A k := by
      intro k
      unfold leadingMinorChain
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceDIte]
        exact hk _
    have hpres : jacobiSignPreservations A = n := by
      unfold jacobiSignPreservations
      have hall : (Finset.univ.filter fun k : Fin n =>
          0 < leadingMinorChain A k.castSucc * leadingMinorChain A k.succ) = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro k _
        exact mul_pos (hchain_pos k.castSucc) (hchain_pos k.succ)
      rw [hall, Finset.card_fin]
    have hchg : jacobiSignChanges A = 0 := by
      unfold jacobiSignChanges
      have hemp : (Finset.univ.filter fun k : Fin n =>
          leadingMinorChain A k.castSucc * leadingMinorChain A k.succ < 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _
        exact not_lt.mpr (le_of_lt (mul_pos (hchain_pos k.castSucc) (hchain_pos k.succ)))
      rw [hemp, Finset.card_empty]
    rw [hpres, hchg]
  have h4 : sylvesterInertia A = (n, 0, 0) →
      ∀ x : Fin n → F, x ≠ 0 → 0 < dotProduct x (A.mulVec x) := by
    intro hin x hx0
    let res := lagrangeCongrDiag (two_ne_zero : (2 : F) ≠ 0) A
    have hlag := lagrangeCongrDiag_spec (two_ne_zero : (2 : F) ≠ 0) hA
    have hpos_card : (Finset.univ.filter fun i : Fin n => 0 < res.snd i).card = n :=
      congrArg Prod.fst hin
    have hfilt : (Finset.univ.filter fun i : Fin n => 0 < res.snd i) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
        rw [Finset.card_fin]; exact le_of_eq hpos_card.symm)
    have hd_pos : ∀ i : Fin n, 0 < res.snd i := fun i => by
      have hi : i ∈ Finset.univ.filter (fun j : Fin n => 0 < res.snd j) := by
        rw [hfilt]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).right
    let y := res.fst.inv.mulVec x
    have hPy : res.fst.val.mulVec y = x := by
      simp only [y, Matrix.mulVec_mulVec, res.fst.val_inv, Matrix.one_mulVec]
    have hy0 : y ≠ 0 := fun h => hx0 (by rw [← hPy, h, Matrix.mulVec_zero])
    rw [← hPy, dotProduct_mulVec_congr_diag hlag]
    have hex : ∃ i : Fin n, y i ≠ 0 := by
      by_contra h
      push Not at h
      exact hy0 (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hd_pos i)) (mul_self_nonneg (y i)))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hd_pos i₀) (mul_self_pos.mpr hi₀)⟩
  exact ⟨⟨fun h => h2 (h1 h), fun h => h4 (h3 h)⟩,
    ⟨h1, fun h => h4 (h3 (h2 h))⟩,
    ⟨fun h => h3 (h2 (h1 h)), h4⟩⟩

/-- **J. J. Sylvester's Two-Way Positive-Semidefinite Criterion (`iff`, All Linearly Ordered
Fields):** for a symmetric `n × n` matrix `A`, `∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)` holds iff ALL `2 ^ n`
principal minors `principalMinor A S` are nonnegative, equivalently
`let (_, q, _) := sylvesterInertia A; q = 0`. -/
theorem sylvester_posSemidef_iff_principalMinor {F : Type u} [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hA : A.IsSymm) :
    ((∀ x : Fin n → F, 0 ≤ dotProduct x (A.mulVec x)) ↔
      ∀ S : Finset (Fin n), 0 ≤ principalMinor A S) ∧
    ((∀ x : Fin n → F, 0 ≤ dotProduct x (A.mulVec x)) ↔
      (let (_, q, _) := sylvesterInertia A; q = 0)) := by
  have hiff_princ : (∀ x : Fin n → F, 0 ≤ dotProduct x (A.mulVec x)) ↔
      ∀ S : Finset (Fin n), 0 ≤ principalMinor A S := by
    refine ⟨fun hPSD S => ?_, fun hS => ?_⟩
    · obtain ⟨c, d, xs, hc, heq, hxs⟩ := principalMinor_lagrange_prod hA S
      have hprod : 0 ≤ ∏ i : Fin S.card, d i := Finset.prod_nonneg fun i _ => by
        obtain ⟨_, hq⟩ := hxs i
        rw [← hq]
        exact hPSD (xs i)
      rw [← heq] at hprod
      exact nonneg_of_mul_nonneg_right hprod hc
    · have hshift_PD : ∀ t : F, 0 < t →
          ∀ x : Fin n → F, x ≠ 0 →
            0 < dotProduct x ((A + Matrix.diagonal (fun _ => t)).mulVec x) := by
        intro t ht
        have hAt_symm : (A + Matrix.diagonal (fun _ => t)).IsSymm := by
          change (A + Matrix.diagonal (fun _ => t)).transpose = A + Matrix.diagonal (fun _ => t)
          rw [Matrix.transpose_add, hA.eq, Matrix.diagonal_transpose]
        refine ((sylvester_posDef_iff_leadingMinor hAt_symm).left).mpr fun k => ?_
        have hlead_add : leadingSubmatrix (A + Matrix.diagonal (fun _ => t)) k =
            leadingSubmatrix A k + Matrix.diagonal (fun _ => t) := by
          ext i j
          simp only [leadingSubmatrix, Matrix.submatrix_apply, Matrix.add_apply,
            Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ : Fin n) ≠
                ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ := fun h =>
              hij (Fin.ext (by simpa only using congrArg Fin.val h))
            simp [hij, hne]
        change 0 < (leadingSubmatrix (A + Matrix.diagonal (fun _ => t)) k).det
        rw [hlead_add, det_add_diagonal_eq_sum_principalMinor]
        have hprinc_sub : ∀ T : Finset (Fin (k.val + 1)),
            0 ≤ principalMinor (leadingSubmatrix A k) T := by
          intro T
          let f : Fin (k.val + 1) ↪ Fin n :=
            ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩,
              fun _ _ h => Fin.ext (by simpa only using congrArg Fin.val h)⟩
          let e : {j : Fin (k.val + 1) // j ∈ T} ≃ {j : Fin n // j ∈ T.map f} :=
            { toFun := fun j => ⟨f j.val, Finset.mem_map.mpr ⟨j.val, j.property, rfl⟩⟩
              invFun := fun j =>
                ⟨⟨j.val.val, by
                  rcases Finset.mem_map.mp j.property with ⟨i, _, hi⟩
                  have hval : (f i).val = i.val := rfl
                  rw [← hi, hval]
                  exact i.isLt⟩, by
                  rcases Finset.mem_map.mp j.property with ⟨i, hiT, hi⟩
                  have hval : (f i).val = i.val := rfl
                  have heq : (⟨j.val.val, by rw [← hi, hval]; exact i.isLt⟩ :
                      Fin (k.val + 1)) = i :=
                    Fin.ext ((congrArg Fin.val hi).symm.trans hval)
                  rwa [heq]⟩
              left_inv := fun j => by ext; rfl
              right_inv := fun j => by ext; rfl }
          have hpeq : principalMinor (leadingSubmatrix A k) T = principalMinor A (T.map f) := by
            unfold principalMinor leadingSubmatrix
            rw [← Matrix.det_reindex_self e]
            rfl
          rw [hpeq]
          exact hS (T.map f)
        refine Finset.sum_pos' (fun T _ => ?_) ⟨∅, Finset.mem_univ ∅, ?_⟩
        · exact mul_nonneg (Finset.prod_nonneg fun _ _ => le_of_lt ht) (hprinc_sub T)
        · have hemp : principalMinor (leadingSubmatrix A k) ∅ = 1 := by
            unfold principalMinor
            exact Matrix.det_isEmpty
          rw [hemp, mul_one]
          exact Finset.prod_pos fun _ _ => ht
      intro x
      by_contra hlt
      push Not at hlt
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, Matrix.mulVec_zero, dotProduct_zero] at hlt
        exact lt_irrefl 0 hlt
      have hs_pos : 0 < dotProduct x x := by
        have hex : ∃ i : Fin n, x i ≠ 0 := by
          by_contra h
          push Not at h
          exact hx0 (funext h)
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.sum_pos' (fun i _ => mul_self_nonneg (x i))
          ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
      let q := dotProduct x (A.mulVec x)
      let s := dotProduct x x
      let t := (-q) * (2 * s)⁻¹
      have ht_pos : 0 < t := mul_pos (neg_pos.mpr hlt) (inv_pos.mpr (mul_pos two_pos hs_pos))
      have hpos := hshift_PD t ht_pos x hx0
      have hcalc : dotProduct x ((A + Matrix.diagonal (fun _ => t)).mulVec x) =
          q + t * s := by
        rw [Matrix.add_mulVec, dotProduct_add]
        congr 1
        simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum, s]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hcalc] at hpos
      have hts : t * s = (-q) * (2 : F)⁻¹ := by
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        dsimp only [t]
        rw [mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hs_ne, mul_one]
      rw [hts] at hpos
      have hmul2 : 0 < 2 * (q + -q * (2 : F)⁻¹) := mul_pos two_pos hpos
      have hsimp : 2 * (q + -q * (2 : F)⁻¹) = q := by
        have h2_ne : (2 : F) ≠ 0 := two_ne_zero
        calc
          2 * (q + -q * (2 : F)⁻¹) = 2 * q - q * (2 * (2 : F)⁻¹) := by ring
          _ = 2 * q - q * 1 := by rw [mul_inv_cancel₀ h2_ne]
          _ = q := by ring
      rw [hsimp] at hmul2
      exact lt_asymm hlt hmul2
  have hiff_inert : (∀ x : Fin n → F, 0 ≤ dotProduct x (A.mulVec x)) ↔
      (let (_, q, _) := sylvesterInertia A; q = 0) := by
    let res := lagrangeCongrDiag (two_ne_zero : (2 : F) ≠ 0) A
    have hlag := lagrangeCongrDiag_spec (two_ne_zero : (2 : F) ≠ 0) hA
    change (∀ x : Fin n → F, 0 ≤ dotProduct x (A.mulVec x)) ↔
      (Finset.univ.filter fun i : Fin n => res.snd i < 0).card = 0
    constructor
    · intro hPSD
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hneg
      let y : Fin n → F := Pi.single i (1 : F)
      have hq := hPSD (res.fst.val.mulVec y)
      rw [dotProduct_mulVec_congr_diag hlag] at hq
      have hsum : (∑ j : Fin n, res.snd j * (y j * y j)) = res.snd i := by
        rw [Finset.sum_eq_single i]
        · simp [y]
        · intro j _ hji
          simp [y, Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum] at hq
      exact not_lt.mpr hq hneg
    · intro hneg0 x
      have hd_nonneg : ∀ i : Fin n, 0 ≤ res.snd i := by
        intro i
        by_contra hlt
        push Not at hlt
        have hmem : i ∈ Finset.univ.filter (fun j : Fin n => res.snd j < 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        have hpos : 0 < (Finset.univ.filter fun j : Fin n => res.snd j < 0).card :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      let y := res.fst.inv.mulVec x
      have hPy : res.fst.val.mulVec y = x := by
        simp only [y, Matrix.mulVec_mulVec, res.fst.val_inv, Matrix.one_mulVec]
      rw [← hPy, dotProduct_mulVec_congr_diag hlag]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hd_nonneg i) (mul_self_nonneg (y i))
  exact ⟨hiff_princ, hiff_inert⟩

/-- **Leading-Minor Sharpness for Sylvester's PSD Criterion:** over every linearly ordered field
`F`, both `!![0, 0; 0, -1]` (leading minors `0, 0`) and `!![1, 1, 0; 1, 1, 0; 0, 0, -1]` (leading
minors `1, 0, 0`) are symmetric with all leading principal minors `≥ 0` yet fail positive
semidefiniteness (having a negative non-leading principal minor). -/
theorem sylvester_posSemidef_leadingMinor_sharpness (F : Type u) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    (let C₂ : Matrix (Fin 2) (Fin 2) F := !![0, 0; 0, -1];
      C₂.IsSymm ∧ (∀ k : Fin 2, 0 ≤ leadingMinor C₂ k) ∧
        dotProduct ![(0 : F), 1] (C₂.mulVec ![0, 1]) < 0 ∧ principalMinor C₂ {1} < 0) ∧
    (let C₃ : Matrix (Fin 3) (Fin 3) F := !![1, 1, 0; 1, 1, 0; 0, 0, -1];
      C₃.IsSymm ∧ 0 < leadingMinor C₃ 0 ∧ (∀ k : Fin 3, 0 ≤ leadingMinor C₃ k) ∧
        dotProduct ![(0 : F), 0, 1] (C₃.mulVec ![0, 0, 1]) < 0 ∧ principalMinor C₃ {2} < 0) := by
  have hC2 : let C₂ : Matrix (Fin 2) (Fin 2) F := !![0, 0; 0, -1];
      C₂.IsSymm ∧ (∀ k : Fin 2, 0 ≤ leadingMinor C₂ k) ∧
        dotProduct ![(0 : F), 1] (C₂.mulVec ![0, 1]) < 0 ∧ principalMinor C₂ {1} < 0 := by
    intro C₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [C₂]
    · intro k
      fin_cases k
      · unfold leadingMinor; rw [Matrix.det_fin_one]; simp [C₂]
      · unfold leadingMinor; rw [Matrix.det_fin_two]; simp [C₂]
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, C₂, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
    · rw [principalMinor_singleton]
      simp [C₂]
  have hC3 : let C₃ : Matrix (Fin 3) (Fin 3) F := !![1, 1, 0; 1, 1, 0; 0, 0, -1];
      C₃.IsSymm ∧ 0 < leadingMinor C₃ 0 ∧ (∀ k : Fin 3, 0 ≤ leadingMinor C₃ k) ∧
        dotProduct ![(0 : F), 0, 1] (C₃.mulVec ![0, 0, 1]) < 0 ∧ principalMinor C₃ {2} < 0 := by
    intro C₃
    have hC3_0 : leadingMinor C₃ 0 = 1 := by
      unfold leadingMinor; rw [Matrix.det_fin_one]; simp [C₃]
    refine ⟨?_, by rw [hC3_0]; exact zero_lt_one, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [C₃]
    · intro k
      fin_cases k
      · change 0 ≤ leadingMinor C₃ 0; rw [hC3_0]; exact zero_le_one
      · unfold leadingMinor; rw [Matrix.det_fin_two]; simp [C₃]
      · unfold leadingMinor; rw [Matrix.det_fin_three]; simp [C₃]
    · have hdot : dotProduct ![(0 : F), 0, 1] (C₃.mulVec ![0, 0, 1]) = -1 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, C₃]
      rw [hdot]
      linarith
    · rw [principalMinor_singleton]
      simp [C₃]
  exact ⟨hC2, hC3⟩


/-! ### 2. Hochschild cohomology `HH^0, HH^1, HH^2`, square-zero extensions, & Gerstenhaber -/

section Hochschild

private lemma op_algebraMap_smul {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
    (r : R) (m : M) : MulOpposite.op (algebraMap R A r) • m = r • m := by
  have h : MulOpposite.op (algebraMap R A r) = r • (1 : Aᵐᵒᵖ) := by
    rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, MulOpposite.op_one]
  rw [h, smul_assoc, one_smul]

private lemma smul_r_smul {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (a : A) (r : R) (m : M) : a • (r • m) = r • (a • m) := by
  rw [← algebraMap_smul A r m, ← mul_smul, ← Algebra.commutes, mul_smul, algebraMap_smul]

private lemma op_smul_r_smul {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
    (a : A) (r : R) (m : M) : MulOpposite.op a • (r • m) = r • (MulOpposite.op a • m) := by
  rw [← op_algebraMap_smul (A := A) r m, ← mul_smul, ← MulOpposite.op_mul, Algebra.commutes,
    MulOpposite.op_mul, mul_smul, op_algebraMap_smul]

private lemma op_smul_sum_left {A : Type v} {M : Type w} {ι : Type*} [Ring A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] (s : Finset ι) (f : ι → A) (m : M) :
    MulOpposite.op (∑ i ∈ s, f i) • m = ∑ i ∈ s, MulOpposite.op (f i) • m := by
  change (MulOpposite.opAddEquiv (∑ i ∈ s, f i)) • m = _
  rw [map_sum, Finset.sum_smul]
  rfl

/-- Degree-`0` Hochschild cohomology `HH^0(A, M) = {m ∈ M | ∀ a, a • m = op a • m}` as an
`R`-submodule of `M` over Mathlib's canonical central `A`-`A`-bimodule typeclasses. -/
@[expose] def hochZeroSubmodule (R : Type u) (A : Type v) (M : Type w) [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] : Submodule R M where
  carrier := {m : M | ∀ a : A, a • m = MulOpposite.op a • m}
  add_mem' {m n} hm hn a := by rw [smul_add, smul_add, hm a, hn a]
  zero_mem' a := by rw [smul_zero, smul_zero]
  smul_mem' r {m} hm a := by rw [smul_r_smul, op_smul_r_smul, hm a]

/-- `HH^0(A, A)` coincides with Mathlib's algebra center `Subalgebra.center R A`. -/
theorem hochZeroSubmodule_self_iff_mem_center {R : Type u} {A : Type v} [CommRing R] [Ring A]
    [Algebra R A] (x : A) :
    x ∈ hochZeroSubmodule R A A ↔ x ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff]
  rfl

/-- Hochschild `1`-cocycle (`R`-linear derivation `d : A →ₗ[R] M` into a central `A`-`A`-bimodule
obeying `d(a * b) = a • d(b) + op b • d(a)`), generalizing Mathlib's commutative `Derivation`. -/
@[ext]
structure HochDeriv1 (R : Type u) (A : Type v) (M : Type w) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] where
  /-- Underlying `R`-linear map `A →ₗ[R] M`. -/
  toLinearMap : A →ₗ[R] M
  /-- Noncommutative Leibniz rule `d(a * b) = a • d(b) + op b • d(a)`. -/
  map_mul' : ∀ a b : A,
    toLinearMap (a * b) = a • toLinearMap b + MulOpposite.op b • toLinearMap a

/-- Computable `AddCommGroup` structure on `HochDeriv1 R A M`. -/
instance instAddCommGroupHochDeriv1 (R : Type u) (A : Type v) (M : Type w) [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] :
    AddCommGroup (HochDeriv1 R A M) where
  zero :=
    { toLinearMap := 0
      map_mul' := fun a b => by simp only [LinearMap.zero_apply, smul_zero, add_zero] }
  add d₁ d₂ :=
    { toLinearMap := d₁.toLinearMap + d₂.toLinearMap
      map_mul' := fun a b => by
        simp only [LinearMap.add_apply, d₁.map_mul', d₂.map_mul', smul_add]
        abel }
  neg d :=
    { toLinearMap := -d.toLinearMap
      map_mul' := fun a b => by
        simp only [LinearMap.neg_apply, d.map_mul', smul_neg]
        abel }
  sub d₁ d₂ :=
    { toLinearMap := d₁.toLinearMap - d₂.toLinearMap
      map_mul' := fun a b => by
        simp only [LinearMap.sub_apply, d₁.map_mul', d₂.map_mul', smul_sub]
        abel }
  nsmul n d :=
    { toLinearMap := n • d.toLinearMap
      map_mul' := fun a b => by
        simp only [LinearMap.smul_apply, d.map_mul', smul_add]
        rw [smul_comm n a, smul_comm n (MulOpposite.op b)] }
  zsmul z d :=
    { toLinearMap := z • d.toLinearMap
      map_mul' := fun a b => by
        simp only [LinearMap.smul_apply, d.map_mul', smul_add]
        rw [smul_comm z a, smul_comm z (MulOpposite.op b)] }
  add_assoc a b c := HochDeriv1.ext (add_assoc a.toLinearMap b.toLinearMap c.toLinearMap)
  zero_add a := HochDeriv1.ext (zero_add a.toLinearMap)
  add_zero a := HochDeriv1.ext (add_zero a.toLinearMap)
  nsmul_zero a := HochDeriv1.ext (zero_nsmul a.toLinearMap)
  nsmul_succ n a := HochDeriv1.ext (succ_nsmul a.toLinearMap n)
  zsmul_zero' a := HochDeriv1.ext (zero_zsmul a.toLinearMap)
  zsmul_succ' n a := HochDeriv1.ext (SubNegMonoid.zsmul_succ' n a.toLinearMap)
  zsmul_neg' n a := HochDeriv1.ext (SubNegMonoid.zsmul_neg' n a.toLinearMap)
  sub_eq_add_neg a b := HochDeriv1.ext (sub_eq_add_neg a.toLinearMap b.toLinearMap)
  neg_add_cancel a := HochDeriv1.ext (neg_add_cancel a.toLinearMap)
  add_comm a b := HochDeriv1.ext (add_comm a.toLinearMap b.toLinearMap)

/-- Computable `Module R` structure on `HochDeriv1 R A M`. -/
instance instModuleHochDeriv1 (R : Type u) (A : Type v) (M : Type w) [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] :
    Module R (HochDeriv1 R A M) where
  smul r d :=
    { toLinearMap := r • d.toLinearMap
      map_mul' := fun a b => by
        simp only [LinearMap.smul_apply, d.map_mul', smul_r_smul, smul_add] }
  one_smul d := HochDeriv1.ext (one_smul R d.toLinearMap)
  mul_smul r s d := HochDeriv1.ext (mul_smul r s d.toLinearMap)
  smul_zero r := HochDeriv1.ext (smul_zero r)
  smul_add r d₁ d₂ := HochDeriv1.ext (smul_add r d₁.toLinearMap d₂.toLinearMap)
  add_smul r s d := HochDeriv1.ext (add_smul r s d.toLinearMap)
  zero_smul d := HochDeriv1.ext (zero_smul R d.toLinearMap)

/-- Zero `HochDeriv1` has underlying linear map `0`. -/
@[simp] theorem HochDeriv1.zero_toLinearMap {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] :
    (0 : HochDeriv1 R A M).toLinearMap = 0 := by rfl

/-- Addition of `HochDeriv1` is pointwise on `toLinearMap`. -/
@[simp] theorem HochDeriv1.add_toLinearMap {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (d₁ d₂ : HochDeriv1 R A M) :
    (d₁ + d₂).toLinearMap = d₁.toLinearMap + d₂.toLinearMap := by rfl

/-- Negation of `HochDeriv1` is pointwise on `toLinearMap`. -/
@[simp] theorem HochDeriv1.neg_toLinearMap {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (d : HochDeriv1 R A M) :
    (-d).toLinearMap = -d.toLinearMap := by rfl

/-- Subtraction of `HochDeriv1` is pointwise on `toLinearMap`. -/
@[simp] theorem HochDeriv1.sub_toLinearMap {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (d₁ d₂ : HochDeriv1 R A M) :
    (d₁ - d₂).toLinearMap = d₁.toLinearMap - d₂.toLinearMap := by rfl

/-- Scalar multiplication on `HochDeriv1` is pointwise on `toLinearMap`. -/
@[simp] theorem HochDeriv1.smul_toLinearMap {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (r : R) (d : HochDeriv1 R A M) :
    (r • d).toLinearMap = r • d.toLinearMap := by rfl

/-- Every `R`-derivation vanishes on `algebraMap R A r`. -/
theorem HochDeriv1.map_algebraMap {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (d : HochDeriv1 R A M) (r : R) :
    d.toLinearMap (algebraMap R A r) = 0 := by
  have h1 : d.toLinearMap 1 = 0 := by
    have hm := d.map_mul' 1 1
    rw [mul_one, one_smul, MulOpposite.op_one, one_smul] at hm
    have hsub := congrArg (fun x => x - d.toLinearMap 1) hm
    rw [sub_self, add_sub_cancel_right] at hsub
    exact hsub.symm
  have hrm : algebraMap R A r = r • (1 : A) := by rw [Algebra.smul_def, mul_one]
  rw [hrm, map_smul, h1, smul_zero]

/-- For a commutative `R`-algebra `A` and symmetric `A`-module `M`, `HochDeriv1 R A M` is
canonically `R`-linearly equivalent to Mathlib's `Derivation R A M`. -/
def hochDeriv1EquivDerivation (R : Type u) (A : Type v) (M : Type w) [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    [IsCentralScalar A M] :
    HochDeriv1 R A M ≃ₗ[R] Derivation R A M where
  toFun d :=
    { toLinearMap := d.toLinearMap
      map_one_eq_zero' := by
        simpa only [map_one] using d.map_algebraMap 1
      leibniz' := fun a b => by
        rw [d.map_mul' a b, op_smul_eq_smul] }
  invFun D :=
    { toLinearMap := D.toLinearMap
      map_mul' := fun a b => by
        rw [D.leibniz' a b, op_smul_eq_smul] }
  left_inv _ := rfl
  right_inv D := Derivation.ext fun _ => rfl
  map_add' _ _ := Derivation.ext fun _ => rfl
  map_smul' _ _ := Derivation.ext fun _ => rfl

/-- Evaluation of `hochDeriv1EquivDerivation` agrees with `d.toLinearMap`. -/
@[simp] theorem hochDeriv1EquivDerivation_apply {R : Type u} {A : Type v} {M : Type w}
    [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    [IsCentralScalar A M] (d : HochDeriv1 R A M) (a : A) :
    hochDeriv1EquivDerivation R A M d a = d.toLinearMap a := by rfl

/-- Inverse evaluation of `hochDeriv1EquivDerivation` agrees with `D`. -/
@[simp] theorem hochDeriv1EquivDerivation_symm_apply {R : Type u} {A : Type v} {M : Type w}
    [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    [IsCentralScalar A M] (D : Derivation R A M) (a : A) :
    ((hochDeriv1EquivDerivation R A M).symm D).toLinearMap a = D a := by rfl

/-- Inner derivation (`1`-coboundary `δ^0 m`) sending `a ↦ a • m - op a • m`. -/
def hochInnerDeriv (R : Type u) (A : Type v) (M : Type w) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
    [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] (m : M) : HochDeriv1 R A M where
  toLinearMap :=
    { toFun := fun a => a • m - MulOpposite.op a • m
      map_add' := fun a b => by
        rw [add_smul, MulOpposite.op_add, add_smul]
        abel
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, smul_assoc, MulOpposite.op_smul, smul_sub] }
  map_mul' := fun a b => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_smul, MulOpposite.op_mul, smul_sub,
      smul_comm a (MulOpposite.op b) m]
    abel

/-- Defining evaluation formula for `hochInnerDeriv`. -/
@[simp] theorem hochInnerDeriv_apply {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] (m : M) (a : A) :
    (hochInnerDeriv R A M m).toLinearMap a = a • m - MulOpposite.op a • m := by rfl

/-- Predicate that a `1`-cocycle `d : HochDeriv1 R A M` is an inner derivation (`B^1`). -/
@[expose] def IsHochInnerDeriv1 {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (d : HochDeriv1 R A M) : Prop :=
  ∃ m : M, d = hochInnerDeriv R A M m

/-- Vanishing of `HH^1(A, M)`: every `R`-derivation `A → M` is inner. -/
@[expose] def HH1Vanishes (R : Type u) (A : Type v) (M : Type w) [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] : Prop :=
  ∀ d : HochDeriv1 R A M, IsHochInnerDeriv1 d

/-- Kernel of `δ^0` is `HH^0(A, M)`: `hochInnerDeriv R A M m = 0 ↔ m ∈ hochZeroSubmodule R A M`. -/
theorem hochInnerDeriv_eq_zero_iff {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] (m : M) :
    hochInnerDeriv R A M m = 0 ↔ m ∈ hochZeroSubmodule R A M := by
  constructor
  · intro h a
    have ha := congrArg (fun d : HochDeriv1 R A M => d.toLinearMap a) h
    exact sub_eq_zero.mp ha
  · intro hm
    ext a
    exact sub_eq_zero.mpr (hm a)

/-- Hochschild `2`-coboundary operator `(δ^1 g)(a, b) = a • g(b) - g(a * b) + op b • g(a)`. -/
@[expose] def hochCoboundary2 {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    (g : A →ₗ[R] M) (a b : A) : M :=
  a • g b - g (a * b) + MulOpposite.op b • g a

/-- Bundled `R`-bilinear Hochschild `2`-coboundary `δ^1 g : A →ₗ[R] A →ₗ[R] M`. -/
def hochCoboundary2Bilin {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (g : A →ₗ[R] M) : A →ₗ[R] A →ₗ[R] M where
  toFun a :=
    { toFun := fun b => hochCoboundary2 g a b
      map_add' := fun b c => by
        simp only [hochCoboundary2, mul_add, map_add, smul_add, MulOpposite.op_add, add_smul]
        abel
      map_smul' := fun r b => by
        simp only [hochCoboundary2, RingHom.id_apply, mul_smul_comm, map_smul, smul_r_smul,
          MulOpposite.op_smul, smul_assoc, smul_add, smul_sub] }
  map_add' a₁ a₂ := by
    ext b
    simp only [hochCoboundary2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul,
      map_add, add_smul, smul_add]
    abel
  map_smul' r a := by
    ext b
    simp only [hochCoboundary2, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      RingHom.id_apply, smul_mul_assoc, map_smul, smul_assoc, op_smul_r_smul, smul_add, smul_sub]

/-- Defining evaluation formula for `hochCoboundary2Bilin`. -/
@[simp] theorem hochCoboundary2Bilin_apply {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (g : A →ₗ[R] M) (a b : A) :
    hochCoboundary2Bilin g a b = hochCoboundary2 g a b := by rfl

/-- Hochschild `2`-cocycle differential
`(δ^2 f)(a, b, c) = a • f(b, c) - f(a * b, c) + f(a, b * c) - op c • f(a, b)`. -/
@[expose] def hochDiff2 {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    (f : A →ₗ[R] A →ₗ[R] M) (a b c : A) : M :=
  a • f b c - f (a * b) c + f a (b * c) - MulOpposite.op c • f a b

/-- Cochain complex identity `δ^2 ∘ δ^1 = 0` in Hochschild cohomology. -/
theorem hochDiff2_coboundary2 {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (g : A →ₗ[R] M) (a b c : A) :
    hochDiff2 (hochCoboundary2Bilin g) a b c = 0 := by
  simp only [hochDiff2, hochCoboundary2Bilin_apply, hochCoboundary2, smul_add, smul_sub,
    ← mul_smul, ← MulOpposite.op_mul, smul_comm a (MulOpposite.op c), mul_assoc]
  abel

/-- Normalized Hochschild `2`-cocycle `f : A →ₗ[R] A →ₗ[R] M` with `δ^2 f = 0` and
`f(1, a) = f(a, 1) = 0`. -/
@[ext]
structure HochTwoCocycle (R : Type u) (A : Type v) (M : Type w) [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] where
  /-- Underlying `R`-bilinear `2`-cochain. -/
  toBilin : A →ₗ[R] A →ₗ[R] M
  /-- `2`-cocycle identity `a • f(b, c) - f(ab, c) + f(a, bc) - op c • f(a, b) = 0`. -/
  cocycle' : ∀ a b c : A, hochDiff2 toBilin a b c = 0
  /-- Left unit normalization `f(1, a) = 0`. -/
  norm_left' : ∀ a : A, toBilin 1 a = 0
  /-- Right unit normalization `f(a, 1) = 0`. -/
  norm_right' : ∀ a : A, toBilin a 1 = 0

/-- Computable `AddCommGroup` structure on `HochTwoCocycle R A M`. -/
instance instAddCommGroupHochTwoCocycle (R : Type u) (A : Type v) (M : Type w) [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] :
    AddCommGroup (HochTwoCocycle R A M) where
  zero :=
    { toBilin := 0
      cocycle' := fun a b c => by
        simp only [hochDiff2, LinearMap.zero_apply, smul_zero, sub_self, add_zero]
      norm_left' := fun _ => rfl
      norm_right' := fun _ => rfl }
  add f₁ f₂ :=
    { toBilin := f₁.toBilin + f₂.toBilin
      cocycle' := fun a b c => by
        have h1 := f₁.cocycle' a b c
        have h2 := f₂.cocycle' a b c
        simp only [hochDiff2, LinearMap.add_apply, smul_add] at h1 h2 ⊢
        calc
          a • f₁.toBilin b c + a • f₂.toBilin b c -
              (f₁.toBilin (a * b) c + f₂.toBilin (a * b) c) +
              (f₁.toBilin a (b * c) + f₂.toBilin a (b * c)) -
              (MulOpposite.op c • f₁.toBilin a b + MulOpposite.op c • f₂.toBilin a b)
              = (a • f₁.toBilin b c - f₁.toBilin (a * b) c + f₁.toBilin a (b * c) -
                  MulOpposite.op c • f₁.toBilin a b) +
                (a • f₂.toBilin b c - f₂.toBilin (a * b) c + f₂.toBilin a (b * c) -
                  MulOpposite.op c • f₂.toBilin a b) := by abel
          _ = 0 + 0 := by rw [h1, h2]
          _ = 0 := add_zero 0
      norm_left' := fun a => by
        simp only [LinearMap.add_apply, f₁.norm_left', f₂.norm_left', add_zero]
      norm_right' := fun a => by
        simp only [LinearMap.add_apply, f₁.norm_right', f₂.norm_right', add_zero] }
  neg f :=
    { toBilin := -f.toBilin
      cocycle' := fun a b c => by
        have h1 := f.cocycle' a b c
        simp only [hochDiff2, LinearMap.neg_apply, smul_neg] at h1 ⊢
        calc
          -(a • f.toBilin b c) - -f.toBilin (a * b) c + -f.toBilin a (b * c) -
              -(MulOpposite.op c • f.toBilin a b)
              = -(a • f.toBilin b c - f.toBilin (a * b) c + f.toBilin a (b * c) -
                  MulOpposite.op c • f.toBilin a b) := by abel
          _ = -0 := by rw [h1]
          _ = 0 := neg_zero
      norm_left' := fun a => by simp only [LinearMap.neg_apply, f.norm_left', neg_zero]
      norm_right' := fun a => by simp only [LinearMap.neg_apply, f.norm_right', neg_zero] }
  sub f₁ f₂ :=
    { toBilin := f₁.toBilin - f₂.toBilin
      cocycle' := fun a b c => by
        have h1 := f₁.cocycle' a b c
        have h2 := f₂.cocycle' a b c
        simp only [hochDiff2, LinearMap.sub_apply, smul_sub] at h1 h2 ⊢
        calc
          a • f₁.toBilin b c - a • f₂.toBilin b c -
              (f₁.toBilin (a * b) c - f₂.toBilin (a * b) c) +
              (f₁.toBilin a (b * c) - f₂.toBilin a (b * c)) -
              (MulOpposite.op c • f₁.toBilin a b - MulOpposite.op c • f₂.toBilin a b)
              = (a • f₁.toBilin b c - f₁.toBilin (a * b) c + f₁.toBilin a (b * c) -
                  MulOpposite.op c • f₁.toBilin a b) -
                (a • f₂.toBilin b c - f₂.toBilin (a * b) c + f₂.toBilin a (b * c) -
                  MulOpposite.op c • f₂.toBilin a b) := by abel
          _ = 0 - 0 := by rw [h1, h2]
          _ = 0 := sub_zero 0
      norm_left' := fun a => by
        simp only [LinearMap.sub_apply, f₁.norm_left', f₂.norm_left', sub_zero]
      norm_right' := fun a => by
        simp only [LinearMap.sub_apply, f₁.norm_right', f₂.norm_right', sub_zero] }
  nsmul n f :=
    { toBilin := n • f.toBilin
      cocycle' := fun a b c => by
        have h1 := f.cocycle' a b c
        simp only [hochDiff2, LinearMap.smul_apply] at h1 ⊢
        rw [smul_comm a n, smul_comm (MulOpposite.op c) n, ← smul_sub, ← smul_add, ← smul_sub, h1,
          smul_zero]
      norm_left' := fun a => by simp only [LinearMap.smul_apply, f.norm_left', smul_zero]
      norm_right' := fun a => by simp only [LinearMap.smul_apply, f.norm_right', smul_zero] }
  zsmul z f :=
    { toBilin := z • f.toBilin
      cocycle' := fun a b c => by
        have h1 := f.cocycle' a b c
        simp only [hochDiff2, LinearMap.smul_apply] at h1 ⊢
        rw [smul_comm a z, smul_comm (MulOpposite.op c) z, ← smul_sub, ← smul_add, ← smul_sub, h1,
          smul_zero]
      norm_left' := fun a => by simp only [LinearMap.smul_apply, f.norm_left', smul_zero]
      norm_right' := fun a => by simp only [LinearMap.smul_apply, f.norm_right', smul_zero] }
  add_assoc a b c := HochTwoCocycle.ext (add_assoc a.toBilin b.toBilin c.toBilin)
  zero_add a := HochTwoCocycle.ext (zero_add a.toBilin)
  add_zero a := HochTwoCocycle.ext (add_zero a.toBilin)
  nsmul_zero a := HochTwoCocycle.ext (zero_nsmul a.toBilin)
  nsmul_succ n a := HochTwoCocycle.ext (succ_nsmul a.toBilin n)
  zsmul_zero' a := HochTwoCocycle.ext (zero_zsmul a.toBilin)
  zsmul_succ' n a := HochTwoCocycle.ext (SubNegMonoid.zsmul_succ' n a.toBilin)
  zsmul_neg' n a := HochTwoCocycle.ext (SubNegMonoid.zsmul_neg' n a.toBilin)
  sub_eq_add_neg a b := HochTwoCocycle.ext (sub_eq_add_neg a.toBilin b.toBilin)
  neg_add_cancel a := HochTwoCocycle.ext (neg_add_cancel a.toBilin)
  add_comm a b := HochTwoCocycle.ext (add_comm a.toBilin b.toBilin)

/-- Computable `Module R` structure on `HochTwoCocycle R A M`. -/
instance instModuleHochTwoCocycle (R : Type u) (A : Type v) (M : Type w) [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] :
    Module R (HochTwoCocycle R A M) where
  smul r f :=
    { toBilin := r • f.toBilin
      cocycle' := fun a b c => by
        have h1 := f.cocycle' a b c
        simp only [hochDiff2, LinearMap.smul_apply, smul_r_smul] at h1 ⊢
        rw [← smul_sub, ← smul_add, ← smul_sub, h1, smul_zero]
      norm_left' := fun a => by simp only [LinearMap.smul_apply, f.norm_left', smul_zero]
      norm_right' := fun a => by simp only [LinearMap.smul_apply, f.norm_right', smul_zero] }
  one_smul f := HochTwoCocycle.ext (one_smul R f.toBilin)
  mul_smul r s f := HochTwoCocycle.ext (mul_smul r s f.toBilin)
  smul_zero r := HochTwoCocycle.ext (smul_zero r)
  smul_add r f₁ f₂ := HochTwoCocycle.ext (smul_add r f₁.toBilin f₂.toBilin)
  add_smul r s f := HochTwoCocycle.ext (add_smul r s f.toBilin)
  zero_smul f := HochTwoCocycle.ext (zero_smul R f.toBilin)

/-- Zero `HochTwoCocycle` has underlying bilinear map `0`. -/
@[simp] theorem HochTwoCocycle.zero_toBilin {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] :
    (0 : HochTwoCocycle R A M).toBilin = 0 := by rfl

/-- Addition of `HochTwoCocycle` is pointwise on `toBilin`. -/
@[simp] theorem HochTwoCocycle.add_toBilin {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f₁ f₂ : HochTwoCocycle R A M) :
    (f₁ + f₂).toBilin = f₁.toBilin + f₂.toBilin := by rfl

/-- Negation of `HochTwoCocycle` is pointwise on `toBilin`. -/
@[simp] theorem HochTwoCocycle.neg_toBilin {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) :
    (-f).toBilin = -f.toBilin := by rfl

/-- Subtraction of `HochTwoCocycle` is pointwise on `toBilin`. -/
@[simp] theorem HochTwoCocycle.sub_toBilin {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f₁ f₂ : HochTwoCocycle R A M) :
    (f₁ - f₂).toBilin = f₁.toBilin - f₂.toBilin := by rfl

/-- Scalar multiplication on `HochTwoCocycle` is pointwise on `toBilin`. -/
@[simp] theorem HochTwoCocycle.smul_toBilin {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (r : R) (f : HochTwoCocycle R A M) :
    (r • f).toBilin = r • f.toBilin := by rfl

/-- Predicate that a normalized `2`-cocycle `f` is a Hochschild `2`-coboundary (`f = δ^1 g`). -/
@[expose] def IsHochCoboundary2 {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) : Prop :=
  ∃ g : A →ₗ[R] M, ∀ a b : A, f.toBilin a b = hochCoboundary2 g a b

/-- Cohomology equivalence relation `f₁ - f₂ ∈ B^2(A, M)` on `HochTwoCocycle R A M`. -/
@[expose] def IsHochCohomologous2 {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f₁ f₂ : HochTwoCocycle R A M) : Prop :=
  IsHochCoboundary2 (f₁ - f₂)

/-- Vanishing of `HH^2(A, M)`: every normalized Hochschild `2`-cocycle is a `2`-coboundary. -/
@[expose] def HH2Vanishes (R : Type u) (A : Type v) (M : Type w) [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] : Prop :=
  ∀ f : HochTwoCocycle R A M, IsHochCoboundary2 f

/-- Any `1`-cochain `g` whose coboundary `δ^1 g` equals a normalized `2`-cocycle satisfies
`g 1 = 0`. -/
theorem hochCoboundary2_map_one {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) (g : A →ₗ[R] M)
    (hfg : ∀ a b : A, f.toBilin a b = hochCoboundary2 g a b) : g 1 = 0 := by
  have h11 := hfg 1 1
  rw [f.norm_left' 1] at h11
  simp only [hochCoboundary2, one_smul, mul_one, sub_self, zero_add, MulOpposite.op_one] at h11
  exact h11.symm

/-- `IsHochCohomologous2` is an equivalence relation on `HochTwoCocycle R A M`. -/
theorem isHochCohomologous2_equivalence (R : Type u) (A : Type v) (M : Type w) [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] :
    Equivalence (IsHochCohomologous2 (R := R) (A := A) (M := M)) := by
  refine ⟨fun f => ⟨0, fun a b => ?_⟩, ?_, ?_⟩
  · simp only [sub_self, hochCoboundary2, LinearMap.zero_apply, smul_zero, add_zero]
    rfl
  · rintro f₁ f₂ ⟨g, hg⟩
    refine ⟨-g, fun a b => ?_⟩
    have h := hg a b
    change f₂.toBilin a b - f₁.toBilin a b = hochCoboundary2 (-g) a b
    change f₁.toBilin a b - f₂.toBilin a b = hochCoboundary2 g a b at h
    simp only [hochCoboundary2, LinearMap.neg_apply, smul_neg] at h ⊢
    calc
      f₂.toBilin a b - f₁.toBilin a b = -(f₁.toBilin a b - f₂.toBilin a b) := by abel
      _ = -(a • g b - g (a * b) + MulOpposite.op b • g a) := by rw [h]
      _ = -(a • g b) - -g (a * b) + -(MulOpposite.op b • g a) := by abel
  · rintro f₁ f₂ f₃ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
    refine ⟨g₁ + g₂, fun a b => ?_⟩
    have h1 := hg₁ a b
    have h2 := hg₂ a b
    change f₁.toBilin a b - f₃.toBilin a b = hochCoboundary2 (g₁ + g₂) a b
    change f₁.toBilin a b - f₂.toBilin a b = hochCoboundary2 g₁ a b at h1
    change f₂.toBilin a b - f₃.toBilin a b = hochCoboundary2 g₂ a b at h2
    simp only [hochCoboundary2, LinearMap.add_apply, smul_add] at h1 h2 ⊢
    calc
      f₁.toBilin a b - f₃.toBilin a b =
          (f₁.toBilin a b - f₂.toBilin a b) + (f₂.toBilin a b - f₃.toBilin a b) := by abel
      _ = (a • g₁ b - g₁ (a * b) + MulOpposite.op b • g₁ a) +
          (a • g₂ b - g₂ (a * b) + MulOpposite.op b • g₂ a) := by rw [h1, h2]
      _ = a • g₁ b + a • g₂ b - (g₁ (a * b) + g₂ (a * b)) +
          (MulOpposite.op b • g₁ a + MulOpposite.op b • g₂ a) := by abel

/-- **Hochschild `2`-Cocycle Normalization (Hochschild, 1945):** every unnormalized `2`-cocycle `F`
differs by a `2`-coboundary from a normalized `HochTwoCocycle R A M`. -/
theorem hochschild_twoCocycle_normalization {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (F : A →ₗ[R] A →ₗ[R] M) (hF : ∀ a b c : A, hochDiff2 F a b c = 0) :
    ∃ (f : HochTwoCocycle R A M) (g : A →ₗ[R] M),
      ∀ a b : A, F a b = f.toBilin a b + hochCoboundary2 g a b := by
  let g : A →ₗ[R] M :=
    { toFun := fun a => a • F 1 1
      map_add' := fun a b => add_smul a b (F 1 1)
      map_smul' := fun r a => by simp only [RingHom.id_apply, smul_assoc] }
  have hcob : ∀ a b : A, hochCoboundary2 g a b = MulOpposite.op b • (a • F 1 1) := by
    intro a b
    simp only [hochCoboundary2, g, LinearMap.coe_mk, AddHom.coe_mk, mul_smul, sub_self, zero_add]
  have hF1c : ∀ c : A, F 1 c = MulOpposite.op c • F 1 1 := by
    intro c
    have h := hF 1 1 c
    simp only [hochDiff2, one_smul, one_mul, sub_self, zero_add] at h
    exact sub_eq_zero.mp h
  have hFa1 : ∀ a : A, F a 1 = a • F 1 1 := by
    intro a
    have h := hF a 1 1
    simp only [hochDiff2, mul_one, MulOpposite.op_one, one_smul] at h
    have h' : a • F 1 1 - F a 1 = 0 := by
      calc
        a • F 1 1 - F a 1 = a • F 1 1 - F a 1 + F a 1 - F a 1 := by abel
        _ = 0 := h
    exact (sub_eq_zero.mp h').symm
  let f : HochTwoCocycle R A M :=
    { toBilin := F - hochCoboundary2Bilin g
      cocycle' := fun a b c => by
        have h1 := hF a b c
        have h2 := hochDiff2_coboundary2 g a b c
        simp only [hochDiff2, LinearMap.sub_apply, smul_sub] at h1 h2 ⊢
        calc
          a • F b c - a • hochCoboundary2Bilin g b c -
              (F (a * b) c - hochCoboundary2Bilin g (a * b) c) +
              (F a (b * c) - hochCoboundary2Bilin g a (b * c)) -
              (MulOpposite.op c • F a b - MulOpposite.op c • hochCoboundary2Bilin g a b)
              = (a • F b c - F (a * b) c + F a (b * c) - MulOpposite.op c • F a b) -
                (a • hochCoboundary2Bilin g b c - hochCoboundary2Bilin g (a * b) c +
                  hochCoboundary2Bilin g a (b * c) -
                  MulOpposite.op c • hochCoboundary2Bilin g a b) := by abel
          _ = 0 - 0 := by rw [h1, h2]
          _ = 0 := sub_zero 0
      norm_left' := fun c => by
        change F 1 c - hochCoboundary2 g 1 c = 0
        rw [hcob 1 c, one_smul, hF1c c, sub_self]
      norm_right' := fun a => by
        change F a 1 - hochCoboundary2 g a 1 = 0
        rw [hcob a 1, MulOpposite.op_one, one_smul, hFa1 a, sub_self] }
  refine ⟨f, g, fun a b => ?_⟩
  change F a b = (F a b - hochCoboundary2 g a b) + hochCoboundary2 g a b
  abel

/-- Carrier of the abelian square-zero `R`-algebra extension `0 → M → E_f → A → 0` classified by
`f : HochTwoCocycle R A M` (specializing to Mathlib's `TrivSqZeroExt A M` when `f = 0`). -/
@[ext]
structure SquareZeroAlgExt {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) where
  /-- Quotient `A`-component. -/
  base : A
  /-- Square-zero `M`-component. -/
  inf : M

/-- Computable unital associative `Ring` structure on `SquareZeroAlgExt f` with multiplication
`⟨a, m⟩ * ⟨b, n⟩ = ⟨a * b, a • n + op b • m + f(a, b)⟩` and unit `⟨1, 0⟩`. -/
instance instRingSquareZeroAlgExt {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) : Ring (SquareZeroAlgExt f) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.base + y.base, x.inf + y.inf⟩
  neg x := ⟨-x.base, -x.inf⟩
  sub x y := ⟨x.base - y.base, x.inf - y.inf⟩
  nsmul n x := ⟨n • x.base, n • x.inf⟩
  zsmul z x := ⟨z • x.base, z • x.inf⟩
  natCast n := ⟨n, 0⟩
  intCast z := ⟨z, 0⟩
  mul x y := ⟨x.base * y.base, x.base • y.inf + MulOpposite.op y.base • x.inf +
    f.toBilin x.base y.base⟩
  add_assoc x y z := SquareZeroAlgExt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := SquareZeroAlgExt.ext (zero_add _) (zero_add _)
  add_zero x := SquareZeroAlgExt.ext (add_zero _) (add_zero _)
  nsmul_zero x := SquareZeroAlgExt.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := SquareZeroAlgExt.ext (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' x := SquareZeroAlgExt.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x :=
    SquareZeroAlgExt.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n x :=
    SquareZeroAlgExt.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg x y := SquareZeroAlgExt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel x := SquareZeroAlgExt.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := SquareZeroAlgExt.ext (add_comm _ _) (add_comm _ _)
  left_distrib x y z := by
    apply SquareZeroAlgExt.ext
    · exact left_distrib x.base y.base z.base
    · change x.base • (y.inf + z.inf) + MulOpposite.op (y.base + z.base) • x.inf +
          f.toBilin x.base (y.base + z.base) =
        (x.base • y.inf + MulOpposite.op y.base • x.inf + f.toBilin x.base y.base) +
          (x.base • z.inf + MulOpposite.op z.base • x.inf + f.toBilin x.base z.base)
      rw [smul_add, MulOpposite.op_add, add_smul, map_add]
      abel
  right_distrib x y z := by
    apply SquareZeroAlgExt.ext
    · exact right_distrib x.base y.base z.base
    · change (x.base + y.base) • z.inf + MulOpposite.op z.base • (x.inf + y.inf) +
          f.toBilin (x.base + y.base) z.base =
        (x.base • z.inf + MulOpposite.op z.base • x.inf + f.toBilin x.base z.base) +
          (y.base • z.inf + MulOpposite.op z.base • y.inf + f.toBilin y.base z.base)
      rw [add_smul, smul_add, map_add, LinearMap.add_apply]
      abel
  zero_mul x := by
    apply SquareZeroAlgExt.ext
    · exact zero_mul x.base
    · change (0 : A) • x.inf + MulOpposite.op x.base • (0 : M) + f.toBilin 0 x.base = 0
      rw [zero_smul, smul_zero, map_zero, LinearMap.zero_apply, add_zero, add_zero]
  mul_zero x := by
    apply SquareZeroAlgExt.ext
    · exact mul_zero x.base
    · change x.base • (0 : M) + MulOpposite.op (0 : A) • x.inf + f.toBilin x.base 0 = 0
      rw [smul_zero, MulOpposite.op_zero, zero_smul, map_zero, add_zero, add_zero]
  mul_assoc x y z := by
    apply SquareZeroAlgExt.ext
    · exact mul_assoc x.base y.base z.base
    · change (x.base * y.base) • z.inf +
          MulOpposite.op z.base • (x.base • y.inf + MulOpposite.op y.base • x.inf +
            f.toBilin x.base y.base) + f.toBilin (x.base * y.base) z.base =
        x.base • (y.base • z.inf + MulOpposite.op z.base • y.inf + f.toBilin y.base z.base) +
          MulOpposite.op (y.base * z.base) • x.inf + f.toBilin x.base (y.base * z.base)
      rw [mul_smul, smul_add, smul_add, ← smul_comm x.base (MulOpposite.op z.base) y.inf,
        MulOpposite.op_mul, mul_smul, smul_add, smul_add]
      have hcoc := f.cocycle' x.base y.base z.base
      simp only [hochDiff2] at hcoc
      have hcoc' : MulOpposite.op z.base • f.toBilin x.base y.base +
          f.toBilin (x.base * y.base) z.base =
          x.base • f.toBilin y.base z.base + f.toBilin x.base (y.base * z.base) := by
        have h := sub_eq_zero.mp hcoc
        calc
          MulOpposite.op z.base • f.toBilin x.base y.base + f.toBilin (x.base * y.base) z.base
              = (x.base • f.toBilin y.base z.base - f.toBilin (x.base * y.base) z.base +
                  f.toBilin x.base (y.base * z.base)) + f.toBilin (x.base * y.base) z.base := by
                rw [h]
          _ = x.base • f.toBilin y.base z.base + f.toBilin x.base (y.base * z.base) := by abel
      calc
        x.base • y.base • z.inf +
            (x.base • MulOpposite.op z.base • y.inf +
              MulOpposite.op z.base • MulOpposite.op y.base • x.inf +
              MulOpposite.op z.base • f.toBilin x.base y.base) +
            f.toBilin (x.base * y.base) z.base
            = x.base • y.base • z.inf + x.base • MulOpposite.op z.base • y.inf +
              MulOpposite.op z.base • MulOpposite.op y.base • x.inf +
              (MulOpposite.op z.base • f.toBilin x.base y.base +
                f.toBilin (x.base * y.base) z.base) := by abel
        _ = x.base • y.base • z.inf + x.base • MulOpposite.op z.base • y.inf +
              MulOpposite.op z.base • MulOpposite.op y.base • x.inf +
              (x.base • f.toBilin y.base z.base + f.toBilin x.base (y.base * z.base)) := by
                rw [hcoc']
        _ = x.base • y.base • z.inf + x.base • MulOpposite.op z.base • y.inf +
              x.base • f.toBilin y.base z.base +
              MulOpposite.op z.base • MulOpposite.op y.base • x.inf +
              f.toBilin x.base (y.base * z.base) := by abel
  one_mul x := by
    apply SquareZeroAlgExt.ext
    · exact one_mul x.base
    · change (1 : A) • x.inf + MulOpposite.op x.base • (0 : M) + f.toBilin 1 x.base = x.inf
      rw [one_smul, smul_zero, f.norm_left', add_zero, add_zero]
  mul_one x := by
    apply SquareZeroAlgExt.ext
    · exact mul_one x.base
    · change x.base • (0 : M) + MulOpposite.op (1 : A) • x.inf + f.toBilin x.base 1 = x.inf
      rw [smul_zero, MulOpposite.op_one, one_smul, f.norm_right', zero_add, add_zero]
  natCast_zero := SquareZeroAlgExt.ext Nat.cast_zero rfl
  natCast_succ n := SquareZeroAlgExt.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := SquareZeroAlgExt.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := SquareZeroAlgExt.ext (Int.cast_negSucc n) neg_zero.symm

private lemma HochTwoCocycle.algebraMap_left {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) (r : R) (a : A) : f.toBilin (algebraMap R A r) a = 0 := by
  have h : algebraMap R A r = r • (1 : A) := by rw [Algebra.smul_def, mul_one]
  rw [h, map_smul, LinearMap.smul_apply, f.norm_left', smul_zero]

private lemma HochTwoCocycle.algebraMap_right {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) (a : A) (r : R) : f.toBilin a (algebraMap R A r) = 0 := by
  have h : algebraMap R A r = r • (1 : A) := by rw [Algebra.smul_def, mul_one]
  rw [h, map_smul, f.norm_right', smul_zero]

/-- Computable `Algebra R` structure on `SquareZeroAlgExt f` via `r ↦ ⟨algebraMap R A r, 0⟩`. -/
instance instAlgebraSquareZeroAlgExt {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) : Algebra R (SquareZeroAlgExt f) where
  smul r x := ⟨r • x.base, r • x.inf⟩
  algebraMap :=
    { toFun := fun r => ⟨algebraMap R A r, 0⟩
      map_one' := SquareZeroAlgExt.ext (map_one _) rfl
      map_mul' := fun r s => by
        apply SquareZeroAlgExt.ext
        · exact map_mul (algebraMap R A) r s
        · change (0 : M) = algebraMap R A r • (0 : M) +
              MulOpposite.op (algebraMap R A s) • (0 : M) +
              f.toBilin (algebraMap R A r) (algebraMap R A s)
          rw [smul_zero, smul_zero, f.algebraMap_left, add_zero, add_zero]
      map_zero' := SquareZeroAlgExt.ext (map_zero _) rfl
      map_add' := fun r s => SquareZeroAlgExt.ext (map_add _ r s) (add_zero 0).symm }
  commutes' r x := by
    apply SquareZeroAlgExt.ext
    · exact Algebra.commutes r x.base
    · change algebraMap R A r • x.inf + MulOpposite.op x.base • (0 : M) +
          f.toBilin (algebraMap R A r) x.base =
        x.base • (0 : M) + MulOpposite.op (algebraMap R A r) • x.inf +
          f.toBilin x.base (algebraMap R A r)
      rw [algebraMap_smul, smul_zero, f.algebraMap_left, smul_zero, op_algebraMap_smul,
        f.algebraMap_right, add_zero, add_zero, zero_add, add_zero]
  smul_def' r x := by
    apply SquareZeroAlgExt.ext
    · exact Algebra.smul_def r x.base
    · change r • x.inf = algebraMap R A r • x.inf + MulOpposite.op x.base • (0 : M) +
          f.toBilin (algebraMap R A r) x.base
      rw [algebraMap_smul, smul_zero, f.algebraMap_left, add_zero, add_zero]

/-- Defining unit formula on `SquareZeroAlgExt f`. -/
@[simp] theorem SquareZeroAlgExt.one_eq {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) :
    (1 : SquareZeroAlgExt f) = ⟨1, 0⟩ := by rfl

/-- Defining addition formula on `SquareZeroAlgExt f`. -/
@[simp] theorem SquareZeroAlgExt.add_eq {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) (a b : A) (m n : M) :
    (⟨a, m⟩ : SquareZeroAlgExt f) + ⟨b, n⟩ = ⟨a + b, m + n⟩ := by rfl

/-- Defining twisted multiplication formula on `SquareZeroAlgExt f`. -/
@[simp] theorem SquareZeroAlgExt.mul_eq {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) (a b : A) (m n : M) :
    (⟨a, m⟩ : SquareZeroAlgExt f) * ⟨b, n⟩ =
      ⟨a * b, a • n + MulOpposite.op b • m + f.toBilin a b⟩ := by rfl

/-- Defining `algebraMap` formula on `SquareZeroAlgExt f`. -/
@[simp] theorem SquareZeroAlgExt.algebraMap_eq {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) (r : R) :
    algebraMap R (SquareZeroAlgExt f) r = ⟨algebraMap R A r, 0⟩ := by rfl

/-- Canonical surjective `R`-algebra projection `sqZeroProj f : SquareZeroAlgExt f →ₐ[R] A`. -/
def sqZeroProj {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) : SquareZeroAlgExt f →ₐ[R] A where
  toFun x := x.base
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Defining evaluation formula for `sqZeroProj`. -/
@[simp] theorem sqZeroProj_apply {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) (x : SquareZeroAlgExt f) :
    sqZeroProj f x = x.base := by rfl

/-- Canonical injective square-zero `R`-linear inclusion
`sqZeroIncl f : M →ₗ[R] SquareZeroAlgExt f`. -/
def sqZeroIncl {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) : M →ₗ[R] SquareZeroAlgExt f where
  toFun m := ⟨0, m⟩
  map_add' _ _ := SquareZeroAlgExt.ext (add_zero 0).symm rfl
  map_smul' r _ := SquareZeroAlgExt.ext (smul_zero r).symm rfl

/-- Defining evaluation formula for `sqZeroIncl`. -/
@[simp] theorem sqZeroIncl_apply {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) (m : M) :
    sqZeroIncl f m = ⟨0, m⟩ := by rfl

/-- Equivalence of square-zero `R`-algebra extensions fixing `M` and `A`. -/
@[expose] def IsSqZeroExtEquiv {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f₁ f₂ : HochTwoCocycle R A M) : Prop :=
  ∃ Φ : SquareZeroAlgExt f₁ →ₐ[R] SquareZeroAlgExt f₂,
    (∀ m : M, Φ (sqZeroIncl f₁ m) = sqZeroIncl f₂ m) ∧
    ∀ x : SquareZeroAlgExt f₁, sqZeroProj f₂ (Φ x) = sqZeroProj f₁ x

private lemma sqZeroExt_hom_form {R : Type u} {A : Type v} {M : Type w} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    {f₁ f₂ : HochTwoCocycle R A M}
    (Φ : SquareZeroAlgExt f₁ →ₐ[R] SquareZeroAlgExt f₂)
    (hinc : ∀ m : M, Φ (sqZeroIncl f₁ m) = sqZeroIncl f₂ m)
    (hproj : ∀ x : SquareZeroAlgExt f₁, sqZeroProj f₂ (Φ x) = sqZeroProj f₁ x) :
    ∃ g : A →ₗ[R] M, (∀ x : SquareZeroAlgExt f₁, Φ x = ⟨x.base, g x.base + x.inf⟩) ∧
      ∀ a b : A, (f₁ - f₂).toBilin a b = hochCoboundary2 g a b := by
  let g : A →ₗ[R] M :=
    { toFun := fun a => (Φ ⟨a, 0⟩).inf
      map_add' := fun a b => by
        have hadd : (⟨a + b, 0⟩ : SquareZeroAlgExt f₁) = ⟨a, 0⟩ + ⟨b, 0⟩ :=
          SquareZeroAlgExt.ext rfl (add_zero 0).symm
        rw [hadd, map_add]
        rfl
      map_smul' := fun r a => by
        have hsm : (⟨r • a, 0⟩ : SquareZeroAlgExt f₁) = r • (⟨a, 0⟩ : SquareZeroAlgExt f₁) :=
          SquareZeroAlgExt.ext rfl (smul_zero r).symm
        rw [hsm, map_smul]
        rfl }
  have hform : ∀ x : SquareZeroAlgExt f₁, Φ x = ⟨x.base, g x.base + x.inf⟩ := by
    intro x
    have hx : x = (⟨x.base, 0⟩ : SquareZeroAlgExt f₁) + sqZeroIncl f₁ x.inf :=
      SquareZeroAlgExt.ext (add_zero _).symm (zero_add _).symm
    conv_lhs => rw [hx]
    rw [map_add, hinc x.inf]
    apply SquareZeroAlgExt.ext
    · change (Φ ⟨x.base, 0⟩).base + 0 = x.base
      rw [add_zero]
      exact hproj ⟨x.base, 0⟩
    · rfl
  refine ⟨g, hform, fun a b => ?_⟩
  have hmul := map_mul Φ (⟨a, 0⟩ : SquareZeroAlgExt f₁) (⟨b, 0⟩ : SquareZeroAlgExt f₁)
  have hinf := congrArg SquareZeroAlgExt.inf hmul
  rw [hform ⟨a, 0⟩, hform ⟨b, 0⟩] at hinf
  have hprod : (⟨a, 0⟩ : SquareZeroAlgExt f₁) * ⟨b, 0⟩ = ⟨a * b, f₁.toBilin a b⟩ := by
    apply SquareZeroAlgExt.ext
    · rfl
    · change a • (0 : M) + MulOpposite.op b • (0 : M) + f₁.toBilin a b = f₁.toBilin a b
      rw [smul_zero, smul_zero, add_zero, zero_add]
  rw [hprod, hform ⟨a * b, f₁.toBilin a b⟩] at hinf
  change g (a * b) + f₁.toBilin a b =
      a • (g b + 0) + MulOpposite.op b • (g a + 0) + f₂.toBilin a b at hinf
  rw [add_zero, add_zero] at hinf
  change f₁.toBilin a b - f₂.toBilin a b = a • g b - g (a * b) + MulOpposite.op b • g a
  calc
    f₁.toBilin a b - f₂.toBilin a b =
        (g (a * b) + f₁.toBilin a b) - g (a * b) - f₂.toBilin a b := by abel
    _ = (a • g b + MulOpposite.op b • g a + f₂.toBilin a b) - g (a * b) - f₂.toBilin a b := by
          rw [hinf]
    _ = a • g b - g (a * b) + MulOpposite.op b • g a := by abel

/-- **Short Exactness and Square-Zero Ideal Law on `SquareZeroAlgExt f`:** the image of
`sqZeroIncl f` is a square-zero ideal equal to `ker (sqZeroProj f)`. -/
theorem sqZeroAlgExt_exact_and_square_zero {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) :
    (∀ m n : M, sqZeroIncl f m * sqZeroIncl f n = 0) ∧
    (∀ x : SquareZeroAlgExt f, sqZeroProj f x = 0 ↔ ∃ m : M, sqZeroIncl f m = x) := by
  refine ⟨fun m n => ?_, fun x => ?_⟩
  · apply SquareZeroAlgExt.ext
    · exact zero_mul 0
    · change (0 : A) • n + MulOpposite.op (0 : A) • m + f.toBilin 0 0 = 0
      rw [zero_smul, MulOpposite.op_zero, zero_smul, map_zero, add_zero, add_zero]
  · constructor
    · intro hx
      exact ⟨x.inf, SquareZeroAlgExt.ext hx.symm rfl⟩
    · rintro ⟨m, rfl⟩
      rfl

/-- **Hochschild's Two-Way Square-Zero Extension Equivalence Classification (Hochschild,
1945/1946):** every `R`-algebra morphism of square-zero extensions fixing `M` and `A` is
automatically bijective, and `IsSqZeroExtEquiv f₁ f₂ ↔ IsHochCohomologous2 f₁ f₂`. -/
theorem sqZeroAlgExt_equiv_iff_cohomologous {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f₁ f₂ : HochTwoCocycle R A M) :
    (∀ Φ : SquareZeroAlgExt f₁ →ₐ[R] SquareZeroAlgExt f₂,
      (∀ m : M, Φ (sqZeroIncl f₁ m) = sqZeroIncl f₂ m) →
      (∀ x : SquareZeroAlgExt f₁, sqZeroProj f₂ (Φ x) = sqZeroProj f₁ x) →
      Function.Bijective Φ) ∧
    (IsSqZeroExtEquiv f₁ f₂ ↔ IsHochCohomologous2 f₁ f₂) := by
  refine ⟨fun Φ hinc hproj => ?_, ?_⟩
  · obtain ⟨g, hform, _⟩ := sqZeroExt_hom_form Φ hinc hproj
    constructor
    · intro x y hxy
      rw [hform x, hform y] at hxy
      have hbase : x.base = y.base := congrArg (SquareZeroAlgExt.base (f := f₂)) hxy
      have hinf : g x.base + x.inf = g y.base + y.inf :=
        congrArg (SquareZeroAlgExt.inf (f := f₂)) hxy
      rw [hbase] at hinf
      exact SquareZeroAlgExt.ext hbase (add_left_cancel hinf)
    · intro y
      refine ⟨⟨y.base, y.inf - g y.base⟩, ?_⟩
      rw [hform]
      exact SquareZeroAlgExt.ext rfl (add_sub_cancel _ _)
  · constructor
    · rintro ⟨Φ, hinc, hproj⟩
      obtain ⟨g, _, hcob⟩ := sqZeroExt_hom_form Φ hinc hproj
      exact ⟨g, hcob⟩
    · rintro ⟨g, hg⟩
      have hg1 : g 1 = 0 := hochCoboundary2_map_one (f₁ - f₂) g hg
      let Φ : SquareZeroAlgExt f₁ →ₐ[R] SquareZeroAlgExt f₂ :=
        { toFun := fun x => ⟨x.base, g x.base + x.inf⟩
          map_one' := by
            apply SquareZeroAlgExt.ext
            · rfl
            · change g 1 + 0 = 0
              rw [hg1, add_zero]
          map_mul' := fun x y => by
            apply SquareZeroAlgExt.ext
            · rfl
            · change g (x.base * y.base) +
                  (x.base • y.inf + MulOpposite.op y.base • x.inf + f₁.toBilin x.base y.base) =
                x.base • (g y.base + y.inf) + MulOpposite.op y.base • (g x.base + x.inf) +
                  f₂.toBilin x.base y.base
              have hxy := hg x.base y.base
              change f₁.toBilin x.base y.base - f₂.toBilin x.base y.base =
                x.base • g y.base - g (x.base * y.base) +
                  MulOpposite.op y.base • g x.base at hxy
              rw [smul_add, smul_add]
              have hadd : g (x.base * y.base) + f₁.toBilin x.base y.base =
                  x.base • g y.base + MulOpposite.op y.base • g x.base +
                    f₂.toBilin x.base y.base := by
                calc
                  g (x.base * y.base) + f₁.toBilin x.base y.base
                      = g (x.base * y.base) +
                          (f₁.toBilin x.base y.base - f₂.toBilin x.base y.base) +
                          f₂.toBilin x.base y.base := by abel
                  _ = g (x.base * y.base) +
                        (x.base • g y.base - g (x.base * y.base) +
                          MulOpposite.op y.base • g x.base) +
                        f₂.toBilin x.base y.base := by rw [hxy]
                  _ = x.base • g y.base + MulOpposite.op y.base • g x.base +
                        f₂.toBilin x.base y.base := by abel
              calc
                g (x.base * y.base) +
                    (x.base • y.inf + MulOpposite.op y.base • x.inf + f₁.toBilin x.base y.base)
                    = (g (x.base * y.base) + f₁.toBilin x.base y.base) +
                        x.base • y.inf + MulOpposite.op y.base • x.inf := by abel
                _ = (x.base • g y.base + MulOpposite.op y.base • g x.base +
                        f₂.toBilin x.base y.base) +
                      x.base • y.inf + MulOpposite.op y.base • x.inf := by rw [hadd]
                _ = x.base • g y.base + x.base • y.inf +
                      (MulOpposite.op y.base • g x.base + MulOpposite.op y.base • x.inf) +
                      f₂.toBilin x.base y.base := by abel
          map_zero' := by
            apply SquareZeroAlgExt.ext
            · rfl
            · change g 0 + 0 = 0
              rw [map_zero, add_zero]
          map_add' := fun x y => by
            apply SquareZeroAlgExt.ext
            · rfl
            · change g (x.base + y.base) + (x.inf + y.inf) =
                (g x.base + x.inf) + (g y.base + y.inf)
              rw [map_add]
              abel
          commutes' := fun r => by
            apply SquareZeroAlgExt.ext
            · rfl
            · change g (algebraMap R A r) + 0 = 0
              have hr : algebraMap R A r = r • (1 : A) := by rw [Algebra.smul_def, mul_one]
              rw [hr, map_smul, hg1, smul_zero, add_zero] }
      exact ⟨Φ, fun m => SquareZeroAlgExt.ext rfl (by
        change g 0 + m = m
        rw [map_zero, zero_add]), fun _ => rfl⟩

/-- **Hochschild's Two-Way Square-Zero Extension Splitting Criterion (Hochschild, 1945/1946):**
`SquareZeroAlgExt f` admits an `R`-algebra section `A →ₐ[R] SquareZeroAlgExt f` iff
`IsHochCoboundary2 f`. -/
theorem sqZeroAlgExt_split_iff_coboundary {R : Type u} {A : Type v} {M : Type w} [CommRing R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (f : HochTwoCocycle R A M) :
    (∃ s : A →ₐ[R] SquareZeroAlgExt f, ∀ a : A, sqZeroProj f (s a) = a) ↔
      IsHochCoboundary2 f := by
  constructor
  · rintro ⟨s, hs⟩
    let g : A →ₗ[R] M :=
      { toFun := fun a => -(s a).inf
        map_add' := fun a b => by
          change -(s (a + b)).inf = -(s a).inf + -(s b).inf
          rw [map_add]
          change -((s a).inf + (s b).inf) = -(s a).inf + -(s b).inf
          abel
        map_smul' := fun r a => by
          change -(s (r • a)).inf = r • -(s a).inf
          rw [map_smul]
          change -(r • (s a).inf) = r • -(s a).inf
          rw [smul_neg] }
    refine ⟨g, fun a b => ?_⟩
    have hmul := congrArg SquareZeroAlgExt.inf (map_mul s a b)
    change (s (a * b)).inf =
      (s a).base • (s b).inf + MulOpposite.op (s b).base • (s a).inf +
        f.toBilin (s a).base (s b).base at hmul
    have hsa : (s a).base = a := hs a
    have hsb : (s b).base = b := hs b
    rw [hsa, hsb] at hmul
    simp only [hochCoboundary2, g, LinearMap.coe_mk, AddHom.coe_mk, smul_neg, sub_neg_eq_add]
    calc
      f.toBilin a b =
          (a • (s b).inf + MulOpposite.op b • (s a).inf + f.toBilin a b) -
            a • (s b).inf - MulOpposite.op b • (s a).inf := by abel
      _ = (s (a * b)).inf - a • (s b).inf - MulOpposite.op b • (s a).inf := by rw [← hmul]
      _ = -(a • (s b).inf) + (s (a * b)).inf + -(MulOpposite.op b • (s a).inf) := by abel
  · rintro ⟨g, hg⟩
    have hg1 : g 1 = 0 := hochCoboundary2_map_one f g hg
    let s : A →ₐ[R] SquareZeroAlgExt f :=
      { toFun := fun a => ⟨a, -g a⟩
        map_one' := by
          apply SquareZeroAlgExt.ext
          · rfl
          · change -g 1 = 0
            rw [hg1, neg_zero]
        map_mul' := fun a b => by
          apply SquareZeroAlgExt.ext
          · rfl
          · change -g (a * b) = a • (-g b) + MulOpposite.op b • (-g a) + f.toBilin a b
            rw [smul_neg, smul_neg, hg a b]
            simp only [hochCoboundary2]
            abel
        map_zero' := by
          apply SquareZeroAlgExt.ext
          · rfl
          · change -g 0 = 0
            rw [map_zero, neg_zero]
        map_add' := fun a b => by
          apply SquareZeroAlgExt.ext
          · rfl
          · change -g (a + b) = -g a + -g b
            rw [map_add]
            abel
        commutes' := fun r => by
          apply SquareZeroAlgExt.ext
          · rfl
          · change -g (algebraMap R A r) = 0
            have hr : algebraMap R A r = r • (1 : A) := by rw [Algebra.smul_def, mul_one]
            rw [hr, map_smul, hg1, smul_zero, neg_zero] }
    exact ⟨s, fun _ => rfl⟩

/-- First-order `R[ε]/(ε^2)` deformed product `a ⋆_F b = a b + ε F(a, b)` on `A × A`. -/
@[expose] def gerstenhaberStar {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (F : A →ₗ[R] A →ₗ[R] A) (x y : A × A) : A × A :=
  (x.fst * y.fst, x.fst * y.snd + x.snd * y.fst + F x.fst y.fst)

/-- **Gerstenhaber's First-Order Associativity and Unit Criterion (Gerstenhaber, 1964):**
`gerstenhaberStar F` is associative with two-sided identity `(1, 0)` iff `F` is a normalized
Hochschild `2`-cocycle. -/
theorem gerstenhaberStar_assoc_unit_iff {R : Type u} {A : Type v} [CommRing R] [Ring A]
    [Algebra R A] (F : A →ₗ[R] A →ₗ[R] A) :
    ((∀ x y z : A × A,
        gerstenhaberStar F (gerstenhaberStar F x y) z =
          gerstenhaberStar F x (gerstenhaberStar F y z)) ∧
      (∀ x : A × A,
        gerstenhaberStar F (1, 0) x = x ∧ gerstenhaberStar F x (1, 0) = x)) ↔
    ((∀ a b c : A, hochDiff2 F a b c = 0) ∧ (∀ a : A, F 1 a = 0 ∧ F a 1 = 0)) := by
  constructor
  · rintro ⟨hassoc, hunit⟩
    refine ⟨fun a b c => ?_, fun a => ?_⟩
    · have h := congrArg Prod.snd (hassoc (a, 0) (b, 0) (c, 0))
      simp only [gerstenhaberStar, mul_zero, zero_mul, add_zero, zero_add] at h
      change a * F b c - F (a * b) c + F a (b * c) - F a b * c = 0
      calc
        a * F b c - F (a * b) c + F a (b * c) - F a b * c
            = (a * F b c + F a (b * c)) - (F a b * c + F (a * b) c) := by abel
        _ = 0 := sub_eq_zero.mpr h.symm
    · have hl := congrArg Prod.snd (hunit (a, 0)).left
      have hr := congrArg Prod.snd (hunit (a, 0)).right
      simp only [gerstenhaberStar, mul_zero, zero_mul, add_zero, zero_add] at hl hr
      exact ⟨hl, hr⟩
  · rintro ⟨hcoc, hnorm⟩
    refine ⟨fun x y z => ?_, fun x => ?_⟩
    · apply Prod.ext
      · exact mul_assoc x.fst y.fst z.fst
      · simp only [gerstenhaberStar, mul_add, add_mul, mul_assoc]
        have h := sub_eq_zero.mp (hcoc x.fst y.fst z.fst)
        change x.fst * F y.fst z.fst - F (x.fst * y.fst) z.fst + F x.fst (y.fst * z.fst) =
          F x.fst y.fst * z.fst at h
        have heq : F x.fst y.fst * z.fst + F (x.fst * y.fst) z.fst =
            x.fst * F y.fst z.fst + F x.fst (y.fst * z.fst) := by
          calc
            F x.fst y.fst * z.fst + F (x.fst * y.fst) z.fst
                = (x.fst * F y.fst z.fst - F (x.fst * y.fst) z.fst + F x.fst (y.fst * z.fst)) +
                    F (x.fst * y.fst) z.fst := by rw [h]
            _ = x.fst * F y.fst z.fst + F x.fst (y.fst * z.fst) := by abel
        calc
          x.fst * (y.fst * z.snd) + (x.fst * (y.snd * z.fst) + x.snd * (y.fst * z.fst) +
              F x.fst y.fst * z.fst) + F (x.fst * y.fst) z.fst
              = x.fst * (y.fst * z.snd) + x.fst * (y.snd * z.fst) + x.snd * (y.fst * z.fst) +
                  (F x.fst y.fst * z.fst + F (x.fst * y.fst) z.fst) := by abel
          _ = x.fst * (y.fst * z.snd) + x.fst * (y.snd * z.fst) + x.snd * (y.fst * z.fst) +
                (x.fst * F y.fst z.fst + F x.fst (y.fst * z.fst)) := by rw [heq]
          _ = x.fst * (y.fst * z.snd) + x.fst * (y.snd * z.fst) + x.fst * F y.fst z.fst +
                x.snd * (y.fst * z.fst) + F x.fst (y.fst * z.fst) := by abel
    · constructor
      · apply Prod.ext
        · exact one_mul x.fst
        · simp only [gerstenhaberStar, one_mul, zero_mul, add_zero, (hnorm x.fst).left]
      · apply Prod.ext
        · exact mul_one x.fst
        · simp only [gerstenhaberStar, mul_zero, mul_one, zero_add, add_zero, (hnorm x.fst).right]

/-- **Gerstenhaber's First-Order Gauge-Equivalence Criterion (Gerstenhaber, 1964):** two unital
associative first-order deformations `f₁, f₂` are gauge equivalent via `id + ε g` (`g 1 = 0`) iff
`IsHochCohomologous2 f₁ f₂` (specializing to triviality `IsHochCoboundary2 f₁` at `f₂ = 0`). -/
theorem gerstenhaberStar_gaugeEquiv_iff {R : Type u} {A : Type v} [CommRing R] [Ring A]
    [Algebra R A] (f₁ f₂ : HochTwoCocycle R A A) :
    (∃ g : A →ₗ[R] A, g 1 = 0 ∧
      ∀ x y : A × A,
        let y₁ := gerstenhaberStar f₁.toBilin x y
        (y₁.fst, y₁.snd + g y₁.fst) =
          gerstenhaberStar f₂.toBilin (x.fst, x.snd + g x.fst) (y.fst, y.snd + g y.fst)) ↔
      IsHochCohomologous2 f₁ f₂ := by
  constructor
  · rintro ⟨g, _, hg⟩
    refine ⟨g, fun a b => ?_⟩
    have h := congrArg Prod.snd (hg (a, 0) (b, 0))
    simp only [gerstenhaberStar, mul_zero, zero_mul, add_zero, zero_add] at h
    change f₁.toBilin a b - f₂.toBilin a b = a * g b - g (a * b) + g a * b
    calc
      f₁.toBilin a b - f₂.toBilin a b
          = (f₁.toBilin a b + g (a * b)) - g (a * b) - f₂.toBilin a b := by abel
      _ = (a * g b + g a * b + f₂.toBilin a b) - g (a * b) - f₂.toBilin a b := by rw [h]
      _ = a * g b - g (a * b) + g a * b := by abel
  · rintro ⟨g, hg⟩
    have hg1 : g 1 = 0 := hochCoboundary2_map_one (f₁ - f₂) g hg
    refine ⟨g, hg1, fun x y => ?_⟩
    apply Prod.ext
    · rfl
    · simp only [gerstenhaberStar, mul_add, add_mul]
      have hxy := hg x.fst y.fst
      change f₁.toBilin x.fst y.fst - f₂.toBilin x.fst y.fst =
        x.fst * g y.fst - g (x.fst * y.fst) + g x.fst * y.fst at hxy
      have hadd : f₁.toBilin x.fst y.fst + g (x.fst * y.fst) =
          x.fst * g y.fst + g x.fst * y.fst + f₂.toBilin x.fst y.fst := by
        calc
          f₁.toBilin x.fst y.fst + g (x.fst * y.fst)
              = (f₁.toBilin x.fst y.fst - f₂.toBilin x.fst y.fst) + g (x.fst * y.fst) +
                  f₂.toBilin x.fst y.fst := by abel
          _ = (x.fst * g y.fst - g (x.fst * y.fst) + g x.fst * y.fst) + g (x.fst * y.fst) +
                f₂.toBilin x.fst y.fst := by rw [hxy]
          _ = x.fst * g y.fst + g x.fst * y.fst + f₂.toBilin x.fst y.fst := by abel
      calc
        x.fst * y.snd + x.snd * y.fst + f₁.toBilin x.fst y.fst + g (x.fst * y.fst)
            = x.fst * y.snd + x.snd * y.fst +
                (f₁.toBilin x.fst y.fst + g (x.fst * y.fst)) := by abel
        _ = x.fst * y.snd + x.snd * y.fst +
              (x.fst * g y.fst + g x.fst * y.fst + f₂.toBilin x.fst y.fst) := by rw [hadd]
        _ = x.fst * y.snd + x.fst * g y.fst + (x.snd * y.fst + g x.fst * y.fst) +
              f₂.toBilin x.fst y.fst := by abel

/-- **Gerstenhaber's Infinitesimal Automorphism Criterion (Gerstenhaber, 1964):** `id + ε d` is an
infinitesimal automorphism of the trivial first-order deformation `gerstenhaberStar 0` iff `d` is
an `R`-derivation. -/
theorem gerstenhaberStar_infinitesimalAut_iff {R : Type u} {A : Type v} [CommRing R] [Ring A]
    [Algebra R A] (d : A →ₗ[R] A) :
    (∀ x y : A × A,
      let y₀ := gerstenhaberStar (R := R) 0 x y
      (y₀.fst, y₀.snd + d y₀.fst) =
        gerstenhaberStar (R := R) 0 (x.fst, x.snd + d x.fst) (y.fst, y.snd + d y.fst)) ↔
      ∀ a b : A, d (a * b) = a * d b + d a * b := by
  constructor
  · intro h a b
    have hab := congrArg Prod.snd (h (a, 0) (b, 0))
    simpa only [gerstenhaberStar, LinearMap.zero_apply, mul_zero, zero_mul, add_zero, zero_add]
      using hab
  · intro hd x y
    apply Prod.ext
    · rfl
    · simp only [gerstenhaberStar, LinearMap.zero_apply, add_zero, mul_add, add_mul, hd x.fst y.fst]
      abel

end Hochschild

/-! ### 3. Separability idempotent rigidity (`M_{n+1}(R)`, `MonoidAlgebra R G`) vs sharpness -/

/-- Finite separability (Casimir) idempotent `e = ∑ i, left i ⊗ₜ[R] right i ∈ A ⊗[R] A` with
`∑ i, left i * right i = 1` and
`∀ a, ∑ i, (a * left i) ⊗ₜ right i = ∑ i, left i ⊗ₜ (right i * a)`. -/
structure SeparabilityCasimir (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]
    (ι : Type w) [Fintype ι] where
  /-- Left tensor factors `u_i ∈ A`. -/
  left : ι → A
  /-- Right tensor factors `v_i ∈ A`. -/
  right : ι → A
  /-- Augmentation splitting `∑ i, u_i * v_i = 1`. -/
  sum_mul : ∑ i : ι, left i * right i = 1
  /-- Casimir `A`-centrality `∑ i, a u_i ⊗_R v_i = ∑ i, u_i ⊗_R v_i a` in `A ⊗[R] A`. -/
  casimir : ∀ a : A,
    ∑ i : ι, (a * left i) ⊗ₜ[R] right i = ∑ i : ι, left i ⊗ₜ[R] (right i * a)

private lemma SeparabilityCasimir.bilin_transfer {R : Type u} {A : Type v} {ι : Type w}
    {N : Type t} [CommRing R] [Ring A] [Algebra R A] [Fintype ι] [AddCommGroup N] [Module R N]
    (C : SeparabilityCasimir R A ι) (L : A →ₗ[R] A →ₗ[R] N) (a : A) :
    ∑ i : ι, L (a * C.left i) (C.right i) = ∑ i : ι, L (C.left i) (C.right i * a) := by
  have h := congrArg (TensorProduct.lift L) (C.casimir a)
  simpa only [map_sum, TensorProduct.lift.tmul] using h

/-- **Separability Rigidity Theorem (Hochschild, 1945; Auslander–Goldman, 1960):** every
`R`-algebra `A` admitting a finite `SeparabilityCasimir R A ι` satisfies
`HH1Vanishes R A M ∧ HH2Vanishes R A M` for EVERY central `A`-`A`-bimodule `M`. -/
theorem separable_hh1_and_hh2_vanish {R : Type u} {A : Type v} {ι : Type w} {M : Type t}
    [CommRing R] [Ring A] [Algebra R A] [Fintype ι] [AddCommGroup M] [Module R M] [Module A M]
    [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
    (C : SeparabilityCasimir R A ι) :
    HH1Vanishes R A M ∧ HH2Vanishes R A M := by
  constructor
  · intro d
    let m : M := -∑ i : ι, MulOpposite.op (C.right i) • d.toLinearMap (C.left i)
    refine ⟨m, ?_⟩
    ext a
    let L : A →ₗ[R] A →ₗ[R] M :=
      { toFun := fun x =>
          { toFun := fun y => MulOpposite.op y • d.toLinearMap x
            map_add' := fun y₁ y₂ => by rw [MulOpposite.op_add, add_smul]
            map_smul' := fun r y => by
              simp only [RingHom.id_apply, MulOpposite.op_smul, smul_assoc] }
        map_add' := fun x₁ x₂ => by
          ext y
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, smul_add]
        map_smul' := fun r x => by
          ext y
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            map_smul, op_smul_r_smul] }
    have htr := C.bilin_transfer L a
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at htr
    have hlhs : (∑ i : ι, MulOpposite.op (C.right i) • d.toLinearMap (a * C.left i)) =
        -(a • m) + d.toLinearMap a := by
      have hterm : ∀ i : ι,
          MulOpposite.op (C.right i) • d.toLinearMap (a * C.left i) =
            a • (MulOpposite.op (C.right i) • d.toLinearMap (C.left i)) +
              MulOpposite.op (C.left i * C.right i) • d.toLinearMap a := by
        intro i
        rw [d.map_mul', smul_add, ← smul_comm a (MulOpposite.op (C.right i)), MulOpposite.op_mul,
          mul_smul]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [← Finset.smul_sum, ← op_smul_sum_left, C.sum_mul, MulOpposite.op_one, one_smul]
      have hm : -(a • m) =
          a • (∑ i : ι, MulOpposite.op (C.right i) • d.toLinearMap (C.left i)) := by
        simp only [m, smul_neg, neg_neg]
      rw [hm]
    have hrhs : (∑ i : ι, MulOpposite.op (C.right i * a) • d.toLinearMap (C.left i)) =
        -(MulOpposite.op a • m) := by
      simp_rw [MulOpposite.op_mul, mul_smul]
      rw [← Finset.smul_sum]
      simp only [m, smul_neg, neg_neg]
    rw [hlhs, hrhs] at htr
    change d.toLinearMap a = a • m - MulOpposite.op a • m
    calc
      d.toLinearMap a = a • m + (-(a • m) + d.toLinearMap a) := by abel
      _ = a • m + -(MulOpposite.op a • m) := by rw [htr]
      _ = a • m - MulOpposite.op a • m := by abel
  · intro f
    let g : A →ₗ[R] M :=
      { toFun := fun a => ∑ i : ι, MulOpposite.op (C.right i) • f.toBilin a (C.left i)
        map_add' := fun a₁ a₂ => by
          simp only [map_add, LinearMap.add_apply, smul_add, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp only [map_smul, LinearMap.smul_apply, op_smul_r_smul, RingHom.id_apply,
            Finset.smul_sum] }
    refine ⟨g, fun a b => ?_⟩
    let La : A →ₗ[R] A →ₗ[R] M :=
      { toFun := fun x =>
          { toFun := fun y => MulOpposite.op y • f.toBilin a x
            map_add' := fun y₁ y₂ => by rw [MulOpposite.op_add, add_smul]
            map_smul' := fun r y => by
              simp only [RingHom.id_apply, MulOpposite.op_smul, smul_assoc] }
        map_add' := fun x₁ x₂ => by
          ext y
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, smul_add]
        map_smul' := fun r x => by
          ext y
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            map_smul, op_smul_r_smul] }
    have htr := C.bilin_transfer La b
    simp only [La, LinearMap.coe_mk, AddHom.coe_mk] at htr
    have hrhs : (∑ i : ι, MulOpposite.op (C.right i * b) • f.toBilin a (C.left i)) =
        MulOpposite.op b • g a := by
      simp_rw [MulOpposite.op_mul, mul_smul]
      rw [← Finset.smul_sum]
      rfl
    rw [hrhs] at htr
    have hcoc_sum :
        (∑ i : ι, MulOpposite.op (C.left i * C.right i) • f.toBilin a b) =
          ∑ i : ι, (a • (MulOpposite.op (C.right i) • f.toBilin b (C.left i)) -
            MulOpposite.op (C.right i) • f.toBilin (a * b) (C.left i) +
            MulOpposite.op (C.right i) • f.toBilin a (b * C.left i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc := f.cocycle' a b (C.left i)
      simp only [hochDiff2] at hc
      have hact := congrArg (fun m => MulOpposite.op (C.right i) • m) (sub_eq_zero.mp hc).symm
      rw [MulOpposite.op_mul, mul_smul, hact, smul_add, smul_sub,
        ← smul_comm a (MulOpposite.op (C.right i))]
    rw [← op_smul_sum_left, C.sum_mul, MulOpposite.op_one, one_smul] at hcoc_sum
    rw [hcoc_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, htr]
    rfl

/-- Computable matrix separability Casimir idempotent `∑ i : Fin (n + 1), E_{i,0} ⊗_R E_{0,i}` on
`Matrix (Fin (n + 1)) (Fin (n + 1)) R` over EVERY commutative ring `R`. -/
def matrixSeparabilityCasimir (R : Type u) [CommRing R] (n : ℕ) :
    SeparabilityCasimir R (Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin (n + 1)) where
  left i := Matrix.single i 0 1
  right i := Matrix.single 0 i 1
  sum_mul := by
    ext r c
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply]
    have hterm : ∀ i : Fin (n + 1),
        (∑ x : Fin (n + 1),
          (if i = r ∧ (0 : Fin (n + 1)) = x then (1 : R) else 0) *
            (if (0 : Fin (n + 1)) = x ∧ i = c then (1 : R) else 0)) =
          if i = r ∧ i = c then 1 else 0 := by
      intro i
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · by_cases hr : i = r <;> by_cases hc : i = c <;> simp [hr, hc]
      · intro x _ hx
        simp [hx.symm]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    simp_rw [hterm]
    trans ∑ i : Fin (n + 1), if i = r then (if r = c then (1 : R) else 0) else 0
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hr : i = r
      · subst hr; simp
      · simp [hr]
    · simp
  casimir A := by
    have hL : ∀ i : Fin (n + 1),
        A * Matrix.single i (0 : Fin (n + 1)) (1 : R) =
          ∑ j : Fin (n + 1), A j i • Matrix.single j (0 : Fin (n + 1)) (1 : R) := by
      intro i
      ext r c
      rw [Matrix.mul_apply, Matrix.sum_apply]
      by_cases hc : (0 : Fin (n + 1)) = c
      · subst hc
        have hl : (∑ x : Fin (n + 1), A r x * Matrix.single i (0 : Fin (n + 1)) (1 : R) x 0) =
            A r i := by
          rw [Finset.sum_eq_single i]
          · rw [Matrix.single_apply_same, mul_one]
          · intro x _ hxi
            rw [Matrix.single_apply_of_row_ne (Ne.symm hxi) 0 0 (1 : R), mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hr : (∑ j : Fin (n + 1),
            (A j i • Matrix.single j (0 : Fin (n + 1)) (1 : R)) r 0) = A r i := by
          rw [Finset.sum_eq_single r]
          · simp only [Matrix.smul_apply, Matrix.single_apply_same, smul_eq_mul, mul_one]
          · intro j _ hjr
            rw [Matrix.smul_apply, Matrix.single_apply_of_row_ne hjr 0 0 (1 : R), smul_zero]
          · intro hr'; exact absurd (Finset.mem_univ r) hr'
        rw [hl, hr]
      · have hl : (∑ x : Fin (n + 1), A r x * Matrix.single i (0 : Fin (n + 1)) (1 : R) x c) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            rw [Matrix.single_apply_of_col_ne i x hc (1 : R), mul_zero]
        have hr : (∑ j : Fin (n + 1),
            (A j i • Matrix.single j (0 : Fin (n + 1)) (1 : R)) r c) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            simp only [Matrix.smul_apply, Matrix.single_apply_of_col_ne j r hc (1 : R), smul_zero]
        rw [hl, hr]
    have hR : ∀ j : Fin (n + 1),
        Matrix.single (0 : Fin (n + 1)) j (1 : R) * A =
          ∑ i : Fin (n + 1), A j i • Matrix.single (0 : Fin (n + 1)) i (1 : R) := by
      intro j
      ext r c
      rw [Matrix.mul_apply, Matrix.sum_apply]
      by_cases hr : (0 : Fin (n + 1)) = r
      · subst hr
        have hl : (∑ x : Fin (n + 1), Matrix.single (0 : Fin (n + 1)) j (1 : R) 0 x * A x c) =
            A j c := by
          rw [Finset.sum_eq_single j]
          · rw [Matrix.single_apply_same, one_mul]
          · intro x _ hxj
            rw [Matrix.single_apply_of_col_ne 0 0 (Ne.symm hxj) (1 : R), zero_mul]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hrr : (∑ i : Fin (n + 1),
            (A j i • Matrix.single (0 : Fin (n + 1)) i (1 : R)) 0 c) = A j c := by
          rw [Finset.sum_eq_single c]
          · simp only [Matrix.smul_apply, Matrix.single_apply_same, smul_eq_mul, mul_one]
          · intro i _ hic
            rw [Matrix.smul_apply, Matrix.single_apply_of_col_ne 0 0 hic (1 : R), smul_zero]
          · intro hc'; exact absurd (Finset.mem_univ c) hc'
        rw [hl, hrr]
      · have hl : (∑ x : Fin (n + 1), Matrix.single (0 : Fin (n + 1)) j (1 : R) r x * A x c) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            rw [Matrix.single_apply_of_row_ne hr j x (1 : R), zero_mul]
        have hrr : (∑ i : Fin (n + 1),
            (A j i • Matrix.single (0 : Fin (n + 1)) i (1 : R)) r c) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            simp only [Matrix.smul_apply, Matrix.single_apply_of_row_ne hr i c (1 : R), smul_zero]
        rw [hl, hrr]
    calc
      ∑ i : Fin (n + 1),
          (A * Matrix.single i (0 : Fin (n + 1)) (1 : R)) ⊗ₜ[R]
            Matrix.single (0 : Fin (n + 1)) i (1 : R)
          = ∑ i : Fin (n + 1),
              (∑ j : Fin (n + 1), A j i • Matrix.single j (0 : Fin (n + 1)) (1 : R)) ⊗ₜ[R]
                Matrix.single (0 : Fin (n + 1)) i (1 : R) := by simp_rw [hL]
      _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            A j i • (Matrix.single j (0 : Fin (n + 1)) (1 : R) ⊗ₜ[R]
              Matrix.single (0 : Fin (n + 1)) i (1 : R)) := by
          simp_rw [TensorProduct.sum_tmul, TensorProduct.smul_tmul']
      _ = ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
            Matrix.single j (0 : Fin (n + 1)) (1 : R) ⊗ₜ[R]
              (A j i • Matrix.single (0 : Fin (n + 1)) i (1 : R)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [TensorProduct.tmul_smul]
      _ = ∑ j : Fin (n + 1), Matrix.single j (0 : Fin (n + 1)) (1 : R) ⊗ₜ[R]
            (∑ i : Fin (n + 1), A j i • Matrix.single (0 : Fin (n + 1)) i (1 : R)) := by
          simp_rw [TensorProduct.tmul_sum]
      _ = ∑ j : Fin (n + 1),
            Matrix.single j (0 : Fin (n + 1)) (1 : R) ⊗ₜ[R]
              (Matrix.single (0 : Fin (n + 1)) j (1 : R) * A) := by
          simp_rw [← hR]

/-- Left Casimir factor of `matrixSeparabilityCasimir`. -/
@[simp] theorem matrixSeparabilityCasimir_left (R : Type u) [CommRing R] (n : ℕ)
    (i : Fin (n + 1)) :
    (matrixSeparabilityCasimir R n).left i = Matrix.single i 0 1 := by rfl

/-- Right Casimir factor of `matrixSeparabilityCasimir`. -/
@[simp] theorem matrixSeparabilityCasimir_right (R : Type u) [CommRing R] (n : ℕ)
    (i : Fin (n + 1)) :
    (matrixSeparabilityCasimir R n).right i = Matrix.single 0 i 1 := by rfl

/-- **All-`CommRing` Matrix Center `HH^0`:** over EVERY commutative ring `R`,
`HH^0(M_{n+1}(R), M_{n+1}(R))` consists precisely of scalar matrices `algebraMap R _ r`. -/
theorem matrix_hochZeroSubmodule_eq_scalars (R : Type u) [CommRing R] (n : ℕ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    X ∈ hochZeroSubmodule R (Matrix (Fin (n + 1)) (Fin (n + 1)) R)
        (Matrix (Fin (n + 1)) (Fin (n + 1)) R) ↔
      ∃ r : R, X = algebraMap R (Matrix (Fin (n + 1)) (Fin (n + 1)) R) r := by
  constructor
  · intro hX
    refine ⟨X 0 0, ?_⟩
    ext i j
    have hmul_eval : ∀ r c p q : Fin (n + 1),
        (Matrix.single p q (1 : R) * X) r c = (if p = r then X q c else 0) ∧
        (X * Matrix.single p q (1 : R)) r c = (if q = c then X r p else 0) := by
      intro r c p q
      constructor
      · rw [Matrix.mul_apply]
        by_cases hpr : p = r
        · subst hpr
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single q]
          · rw [Matrix.single_apply_same, one_mul]
          · intro x _ hxq
            rw [Matrix.single_apply_of_col_ne p p (Ne.symm hxq) (1 : R), zero_mul]
          · intro hq; exact absurd (Finset.mem_univ q) hq
        · simp only [hpr, ↓reduceIte]
          exact Finset.sum_eq_zero fun x _ => by
            rw [Matrix.single_apply_of_row_ne hpr q x (1 : R), zero_mul]
      · rw [Matrix.mul_apply]
        by_cases hqc : q = c
        · subst hqc
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single p]
          · rw [Matrix.single_apply_same, mul_one]
          · intro x _ hxp
            rw [Matrix.single_apply_of_row_ne (Ne.symm hxp) q q (1 : R), mul_zero]
          · intro hp; exact absurd (Finset.mem_univ p) hp
        · simp only [hqc, ↓reduceIte]
          exact Finset.sum_eq_zero fun x _ => by
            rw [Matrix.single_apply_of_col_ne p x hqc (1 : R), mul_zero]
    have hscal : (algebraMap R (Matrix (Fin (n + 1)) (Fin (n + 1)) R) (X 0 0)) i j =
        if i = j then X 0 0 else 0 := by
      simp only [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Pi.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [hscal]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hcomm0 := hX (Matrix.single i 0 (1 : R))
      change Matrix.single i 0 (1 : R) * X = X * Matrix.single i 0 (1 : R) at hcomm0
      have hent := congrArg (fun Y => Y i 0) hcomm0
      rw [(hmul_eval i 0 i 0).left, (hmul_eval i 0 i 0).right] at hent
      simpa only [↓reduceIte] using hent.symm
    · simp only [hij, ↓reduceIte]
      have hcommj := hX (Matrix.single j j (1 : R))
      change Matrix.single j j (1 : R) * X = X * Matrix.single j j (1 : R) at hcommj
      have hent := congrArg (fun Y => Y i j) hcommj
      rw [(hmul_eval i j j j).left, (hmul_eval i j j j).right] at hent
      simpa only [Ne.symm hij, ↓reduceIte] using hent.symm
  · rintro ⟨r, rfl⟩ A
    exact (Algebra.commutes r A).symm

/-- **All-`CommRing` Matrix Hochschild Vanishing (`HH^1 = HH^2 = 0`):** over EVERY commutative ring
`R`, `HH1Vanishes` and `HH2Vanishes` hold for EVERY central `M_{n+1}(R)`-bimodule `M`. -/
theorem matrix_hochschild_vanishing (R : Type u) [CommRing R] (n : ℕ) (M : Type w)
    [AddCommGroup M] [Module R M]
    [Module (Matrix (Fin (n + 1)) (Fin (n + 1)) R) M]
    [Module (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ᵐᵒᵖ M]
    [SMulCommClass (Matrix (Fin (n + 1)) (Fin (n + 1)) R)
      (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ᵐᵒᵖ M]
    [IsScalarTower R (Matrix (Fin (n + 1)) (Fin (n + 1)) R) M]
    [IsScalarTower R (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ᵐᵒᵖ M] :
    HH1Vanishes R (Matrix (Fin (n + 1)) (Fin (n + 1)) R) M ∧
      HH2Vanishes R (Matrix (Fin (n + 1)) (Fin (n + 1)) R) M :=
  separable_hh1_and_hh2_vanish (matrixSeparabilityCasimir R n)

private lemma monoidAlgebra_eq_sum_single {R : Type u} {G : Type v} [CommRing R] [Group G]
    [Fintype G] (a : MonoidAlgebra R G) :
    a = ∑ h : G, a.coeff h • MonoidAlgebra.single h 1 := by
  classical
  ext k
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
  rw [Finset.sum_eq_single k]
  · simp [MonoidAlgebra.smul_single, MonoidAlgebra.coeff_single]
  · intro h _ hhk
    simp [MonoidAlgebra.smul_single, MonoidAlgebra.coeff_single, hhk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- **Maschke–Higman Separability Casimir on Mathlib's `MonoidAlgebra R G`:** given `c : R` with
`c * |G| = 1`, `MonoidAlgebra R G` admits the explicit separability Casimir
`∑ g : G, c • [g] ⊗_R [g⁻¹]`. -/
theorem monoidAlgebra_separabilityCasimir_exists {R : Type u} {G : Type v} [CommRing R] [Group G]
    [Fintype G] (c : R) (hc : c * (Fintype.card G : R) = 1) :
    ∃ C : SeparabilityCasimir R (MonoidAlgebra R G) G,
      ∀ g : G, C.left g = c • MonoidAlgebra.single g 1 ∧
        C.right g = MonoidAlgebra.single g⁻¹ 1 := by
  refine ⟨{
    left := fun g => c • MonoidAlgebra.single g 1
    right := fun g => MonoidAlgebra.single g⁻¹ 1
    sum_mul := by
      have hterm : ∀ g : G,
          (c • MonoidAlgebra.single g (1 : R)) * MonoidAlgebra.single g⁻¹ 1 =
            c • (1 : MonoidAlgebra R G) := by
        intro g
        rw [smul_mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one,
          MonoidAlgebra.one_def]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul R, smul_smul, mul_comm (Fintype.card G : R) c, hc, one_smul]
    casimir := fun a => by
      have hbasis : ∀ h : G,
          ∑ g : G, (MonoidAlgebra.single h (1 : R) * (c • MonoidAlgebra.single g 1)) ⊗ₜ[R]
              MonoidAlgebra.single g⁻¹ (1 : R) =
            ∑ g : G, (c • MonoidAlgebra.single g (1 : R)) ⊗ₜ[R]
              (MonoidAlgebra.single g⁻¹ (1 : R) * MonoidAlgebra.single h 1) := by
        intro h
        have hl : ∀ g : G,
            MonoidAlgebra.single h (1 : R) * (c • MonoidAlgebra.single g 1) =
              c • MonoidAlgebra.single (h * g) 1 := fun g => by
          rw [mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one]
        have hr : ∀ g : G,
            MonoidAlgebra.single g⁻¹ (1 : R) * MonoidAlgebra.single h 1 =
              MonoidAlgebra.single (g⁻¹ * h) 1 := fun g => by
          rw [MonoidAlgebra.single_mul_single, mul_one]
        simp_rw [hl, hr]
        refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
        simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_mul_cancel_right]
      calc
        ∑ g : G, (a * (c • MonoidAlgebra.single g (1 : R))) ⊗ₜ[R] MonoidAlgebra.single g⁻¹ (1 : R)
            = ∑ g : G, ((∑ h : G, a.coeff h • MonoidAlgebra.single h (1 : R)) *
                (c • MonoidAlgebra.single g (1 : R))) ⊗ₜ[R] MonoidAlgebra.single g⁻¹ (1 : R) := by
              rw [← monoidAlgebra_eq_sum_single a]
        _ = ∑ g : G, ∑ h : G, a.coeff h •
              ((MonoidAlgebra.single h (1 : R) * (c • MonoidAlgebra.single g (1 : R))) ⊗ₜ[R]
                MonoidAlgebra.single g⁻¹ (1 : R)) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [Finset.sum_mul, TensorProduct.sum_tmul]
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [smul_mul_assoc, TensorProduct.smul_tmul']
        _ = ∑ h : G, a.coeff h •
              ∑ g : G, (MonoidAlgebra.single h (1 : R) * (c • MonoidAlgebra.single g (1 : R))) ⊗ₜ[R]
                MonoidAlgebra.single g⁻¹ (1 : R) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun h _ => (Finset.smul_sum).symm
        _ = ∑ h : G, a.coeff h •
              ∑ g : G, (c • MonoidAlgebra.single g (1 : R)) ⊗ₜ[R]
                (MonoidAlgebra.single g⁻¹ (1 : R) * MonoidAlgebra.single h (1 : R)) := by
              refine Finset.sum_congr rfl fun h _ => congrArg (a.coeff h • ·) (hbasis h)
        _ = ∑ g : G, ∑ h : G,
              (c • MonoidAlgebra.single g (1 : R)) ⊗ₜ[R]
                (MonoidAlgebra.single g⁻¹ (1 : R) *
                  (a.coeff h • MonoidAlgebra.single h (1 : R))) := by
              simp_rw [Finset.smul_sum, ← TensorProduct.tmul_smul, ← mul_smul_comm]
              rw [Finset.sum_comm]
        _ = ∑ g : G, (c • MonoidAlgebra.single g (1 : R)) ⊗ₜ[R]
              (MonoidAlgebra.single g⁻¹ (1 : R) * a) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [← TensorProduct.tmul_sum, ← Finset.mul_sum, ← monoidAlgebra_eq_sum_single a] },
    fun _ => ⟨rfl, rfl⟩⟩

/-- **Maschke–Hochschild Finite Group Algebra Rigidity on `MonoidAlgebra R G`:** whenever
`IsUnit (Fintype.card G : R)`, `HH^1` and `HH^2` vanish for EVERY central
`MonoidAlgebra R G`-bimodule `M`. -/
theorem monoidAlgebra_hochschild_vanishing {R : Type u} {G : Type v} {M : Type w} [CommRing R]
    [Group G] [Fintype G] [AddCommGroup M] [Module R M]
    [Module (MonoidAlgebra R G) M] [Module (MonoidAlgebra R G)ᵐᵒᵖ M]
    [SMulCommClass (MonoidAlgebra R G) (MonoidAlgebra R G)ᵐᵒᵖ M]
    [IsScalarTower R (MonoidAlgebra R G) M] [IsScalarTower R (MonoidAlgebra R G)ᵐᵒᵖ M]
    (hu : IsUnit (Fintype.card G : R)) :
    HH1Vanishes R (MonoidAlgebra R G) M ∧ HH2Vanishes R (MonoidAlgebra R G) M := by
  rcases hu with ⟨u, hu⟩
  have hc : u.inv * (Fintype.card G : R) = 1 := by
    rw [← hu]
    exact u.inv_val
  obtain ⟨C, _⟩ := monoidAlgebra_separabilityCasimir_exists (G := G) u.inv hc
  exact separable_hh1_and_hh2_vanish C

/-- Explicit outer `R`-derivation `a + bε ↦ bε` (`ε ↦ ε`) on Mathlib's `DualNumber R`. -/
def dualNumberOuterDeriv (R : Type u) [CommRing R] :
    HochDeriv1 R (DualNumber R) (DualNumber R) where
  toLinearMap :=
    { toFun := fun x => TrivSqZeroExt.inr x.snd
      map_add' := fun x y => by
        rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.inr_add]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, TrivSqZeroExt.snd_smul, TrivSqZeroExt.inr_smul] }
  map_mul' := fun x y => by
    apply TrivSqZeroExt.ext
    · change (0 : R) = x.fst * 0 + 0 * y.fst
      ring
    · change x.fst * y.snd + x.snd * y.fst =
        (x.fst * y.snd + x.snd * 0) + (0 * y.snd + x.snd * y.fst)
      ring

/-- Defining evaluation formula for `dualNumberOuterDeriv`. -/
@[simp] theorem dualNumberOuterDeriv_apply (R : Type u) [CommRing R] (x : DualNumber R) :
    (dualNumberOuterDeriv R).toLinearMap x = TrivSqZeroExt.inr x.snd := by rfl

/-- Explicit non-coboundary normalized `2`-cocycle `(x, y) ↦ inl (x.snd * y.snd)` on Mathlib's
`DualNumber R`, encoding the nontrivial deformation `ε ⋆ ε = 1`. -/
def dualNumberDeformCocycle (R : Type u) [CommRing R] :
    HochTwoCocycle R (DualNumber R) (DualNumber R) where
  toBilin :=
    { toFun := fun x =>
        { toFun := fun y => TrivSqZeroExt.inl (x.snd * y.snd)
          map_add' := fun y₁ y₂ => by
            rw [TrivSqZeroExt.snd_add, mul_add, TrivSqZeroExt.inl_add]
          map_smul' := fun r y => by
            simp only [RingHom.id_apply, TrivSqZeroExt.snd_smul, smul_eq_mul]
            rw [← TrivSqZeroExt.inl_smul, smul_eq_mul]
            congr 1
            ring }
      map_add' := fun x₁ x₂ => by
        ext y
        · change (x₁.snd + x₂.snd) * y.snd = x₁.snd * y.snd + x₂.snd * y.snd
          ring
        · change (0 : R) = 0 + 0
          ring
      map_smul' := fun r x => by
        ext y
        · change (r * x.snd) * y.snd = r * (x.snd * y.snd)
          ring
        · change (0 : R) = r * 0
          ring }
  cocycle' := fun a b c => by
    apply TrivSqZeroExt.ext
    · change a.fst * (b.snd * c.snd) - (a.fst * b.snd + a.snd * b.fst) * c.snd +
          a.snd * (b.fst * c.snd + b.snd * c.fst) - a.snd * b.snd * c.fst = 0
      ring
    · change a.fst * 0 + a.snd * (b.snd * c.snd) - 0 + 0 -
          (a.snd * b.snd * c.snd + 0 * c.fst) = 0
      ring
  norm_left' := fun a => by
    apply TrivSqZeroExt.ext
    · change (0 : R) * a.snd = 0
      ring
    · rfl
  norm_right' := fun a => by
    apply TrivSqZeroExt.ext
    · change a.snd * (0 : R) = 0
      ring
    · rfl

/-- Defining evaluation formula for `dualNumberDeformCocycle`. -/
@[simp] theorem dualNumberDeformCocycle_apply (R : Type u) [CommRing R] (x y : DualNumber R) :
    (dualNumberDeformCocycle R).toBilin x y = TrivSqZeroExt.inl (x.snd * y.snd) := by rfl

private lemma dualNumberOuterDeriv_not_inner (S : Type u) [CommRing S] [Nontrivial S] :
    ¬ IsHochInnerDeriv1 (dualNumberOuterDeriv S) := by
  intro h
  rcases h with ⟨m, hm⟩
  have hval := congrArg (fun d : HochDeriv1 S (DualNumber S) (DualNumber S) =>
    (d.toLinearMap DualNumber.eps).snd) hm
  change (1 : S) = (DualNumber.eps * m - m * DualNumber.eps).snd at hval
  rw [mul_comm DualNumber.eps m, sub_self, TrivSqZeroExt.snd_zero] at hval
  exact one_ne_zero hval

private lemma dualNumberDeformCocycle_not_coboundary (S : Type u) [CommRing S] [Nontrivial S] :
    ¬ IsHochCoboundary2 (dualNumberDeformCocycle S) := by
  intro h
  rcases h with ⟨g, hg⟩
  have hval := congrArg TrivSqZeroExt.fst (hg DualNumber.eps DualNumber.eps)
  change (1 : S) * 1 =
      (DualNumber.eps * g DualNumber.eps - g (DualNumber.eps * DualNumber.eps) +
        g DualNumber.eps * DualNumber.eps).fst at hval
  rw [DualNumber.eps_mul_eps, map_zero, sub_zero, mul_one] at hval
  have hzero : (DualNumber.eps * g DualNumber.eps + g DualNumber.eps * DualNumber.eps).fst = 0 := by
    change (0 : S) * (g DualNumber.eps).fst + (g DualNumber.eps).fst * 0 = 0
    ring
  rw [hzero] at hval
  exact one_ne_zero hval

/-- **Non-Separable Dual-Number Sharpness (`HH^1 ≠ 0`, `HH^2 ≠ 0`, No Casimir):** over every
nontrivial commutative ring `R` (including `char R = 2`), `DualNumber R` has an explicit outer
derivation, a non-split deformation `2`-cocycle, and admits no finite `SeparabilityCasimir`. -/
theorem dualNumber_hochschild_nonvanishing (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsHochInnerDeriv1 (dualNumberOuterDeriv R) ∧
    ¬ HH1Vanishes R (DualNumber R) (DualNumber R) ∧
    ¬ IsHochCoboundary2 (dualNumberDeformCocycle R) ∧
    ¬ (∃ s : DualNumber R →ₐ[R] SquareZeroAlgExt (dualNumberDeformCocycle R),
        ∀ a : DualNumber R, sqZeroProj (dualNumberDeformCocycle R) (s a) = a) ∧
    ¬ HH2Vanishes R (DualNumber R) (DualNumber R) ∧
    (∀ (ι : Type w) [Fintype ι], IsEmpty (SeparabilityCasimir R (DualNumber R) ι)) := by
  have hR_not_inner := dualNumberOuterDeriv_not_inner R
  have hR_not_hh1 : ¬ HH1Vanishes R (DualNumber R) (DualNumber R) :=
    fun h => hR_not_inner (h (dualNumberOuterDeriv R))
  have hR_not_cob := dualNumberDeformCocycle_not_coboundary R
  have hR_not_split : ¬ (∃ s : DualNumber R →ₐ[R] SquareZeroAlgExt (dualNumberDeformCocycle R),
      ∀ a : DualNumber R, sqZeroProj (dualNumberDeformCocycle R) (s a) = a) := fun h =>
    hR_not_cob ((sqZeroAlgExt_split_iff_coboundary (dualNumberDeformCocycle R)).mp h)
  have hR_not_hh2 : ¬ HH2Vanishes R (DualNumber R) (DualNumber R) :=
    fun h => hR_not_cob (h (dualNumberDeformCocycle R))
  have hno_sep : ∀ (ι : Type w) [Fintype ι],
      IsEmpty (SeparabilityCasimir R (DualNumber R) ι) := by
    intro ι _
    exact ⟨fun C => hR_not_hh1 (separable_hh1_and_hh2_vanish C).left⟩
  exact ⟨hR_not_inner, hR_not_hh1, hR_not_cob, hR_not_split, hR_not_hh2, hno_sep⟩

/-- **Modular Group-Algebra Sharpness (`char = 2`):** in characteristic `2` where `|S_2| = 2 = 0`,
`MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2)) ≃ₐ[ZMod 2] DualNumber (ZMod 2)` fails both
`HH1Vanishes` and `HH2Vanishes`. -/
theorem modTwoGroupAlg_hochschild_nonvanishing :
    ¬ HH1Vanishes (ZMod 2) (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2)))
        (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2))) ∧
    ¬ HH2Vanishes (ZMod 2) (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2)))
        (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2))) := by
  classical
  have htwo : ∀ a : ZMod 2, a + a = 0 := by decide
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hs_ne : s ≠ 1 := by decide
  have hs_sq : s * s = 1 := by decide
  have hs_inv : s⁻¹ = s := by decide
  have hall_perm : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = s := by decide
  have hsum_perm :
      ∀ f : Equiv.Perm (Fin 2) → ZMod 2, (∑ σ : Equiv.Perm (Fin 2), f σ) = f 1 + f s := by
    intro f
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, s} := by
      ext σ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hall_perm σ
    rw [huniv, Finset.sum_pair hs_ne.symm]
  have hcoeff_mul : ∀ (x y : MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2))) (g : Equiv.Perm (Fin 2)),
      (x * y).coeff g = x.coeff 1 * y.coeff g + x.coeff s * y.coeff (s * g) := by
    intro x y g
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    have hsub : (∑ σ ∈ x.coeff.support, x.coeff σ * y.coeff (σ⁻¹ * g)) =
        ∑ σ : Equiv.Perm (Fin 2), x.coeff σ * y.coeff (σ⁻¹ * g) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ => ?_
      have h0 : x.coeff σ = 0 := by simpa using hσ
      rw [h0, zero_mul]
    rw [hsub, hsum_perm]
    simp only [inv_one, one_mul, hs_inv]
  let e : MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2)) ≃ₐ[ZMod 2] DualNumber (ZMod 2) :=
    { toFun := fun x =>
        TrivSqZeroExt.inl (x.coeff 1 + x.coeff s) + TrivSqZeroExt.inr (x.coeff s)
      invFun := fun p =>
        MonoidAlgebra.single (1 : Equiv.Perm (Fin 2)) (p.fst + p.snd) +
          MonoidAlgebra.single s p.snd
      left_inv := fun x => by
        ext σ
        simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
          Finsupp.single_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add]
        rcases hall_perm σ with rfl | rfl
        · simp only [↓reduceIte, hs_ne, add_zero]
          rw [add_assoc, htwo, add_zero]
        · simp only [hs_ne.symm, ↓reduceIte, zero_add]
      right_inv := fun p => by
        apply TrivSqZeroExt.ext
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            add_zero, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
            Finsupp.single_apply, ↓reduceIte, hs_ne, hs_ne.symm, zero_add]
          rw [add_assoc, htwo, add_zero]
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
            Finsupp.single_apply, ↓reduceIte, hs_ne.symm]
      map_mul' := fun x y => by
        have hm1 : (x * y).coeff 1 = x.coeff 1 * y.coeff 1 + x.coeff s * y.coeff s := by
          rw [hcoeff_mul, mul_one]
        have hms : (x * y).coeff s = x.coeff 1 * y.coeff s + x.coeff s * y.coeff 1 := by
          rw [hcoeff_mul, hs_sq]
        apply TrivSqZeroExt.ext
        · change (x * y).coeff 1 + (x * y).coeff s + 0 =
            (x.coeff 1 + x.coeff s + 0) * (y.coeff 1 + y.coeff s + 0)
          rw [hm1, hms]
          ring
        · change 0 + (x * y).coeff s =
            (x.coeff 1 + x.coeff s + 0) * (0 + y.coeff s) +
              (0 + x.coeff s) * (y.coeff 1 + y.coeff s + 0)
          rw [hms]
          calc
            0 + (x.coeff 1 * y.coeff s + x.coeff s * y.coeff 1)
                = x.coeff 1 * y.coeff s + x.coeff s * y.coeff 1 +
                    (x.coeff s * y.coeff s + x.coeff s * y.coeff s) := by
                  rw [htwo, zero_add, add_zero]
            _ = (x.coeff 1 + x.coeff s + 0) * (0 + y.coeff s) +
                  (0 + x.coeff s) * (y.coeff 1 + y.coeff s + 0) := by ring
      map_add' := fun x y => by
        apply TrivSqZeroExt.ext
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            add_zero, MonoidAlgebra.coeff_add, Finsupp.add_apply]
          ring
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add, MonoidAlgebra.coeff_add, Finsupp.add_apply]
      map_smul' := fun r x => by
        apply TrivSqZeroExt.ext
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
            add_zero, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
            TrivSqZeroExt.fst_smul]
          ring
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
            TrivSqZeroExt.snd_smul] }
  let d0 := dualNumberOuterDeriv (ZMod 2)
  let f0 := dualNumberDeformCocycle (ZMod 2)
  let dG : HochDeriv1 (ZMod 2) (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2)))
      (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2))) :=
    { toLinearMap := e.symm.toLinearMap.comp (d0.toLinearMap.comp e.toLinearMap)
      map_mul' := fun a b => by
        change e.symm (d0.toLinearMap (e (a * b))) =
          a * e.symm (d0.toLinearMap (e b)) + e.symm (d0.toLinearMap (e a)) * b
        rw [map_mul, d0.map_mul']
        change e.symm (e a * d0.toLinearMap (e b) + d0.toLinearMap (e a) * e b) = _
        rw [map_add, map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] }
  let fG : HochTwoCocycle (ZMod 2) (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2)))
      (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2))) :=
    { toBilin :=
        { toFun := fun a =>
            { toFun := fun b => e.symm (f0.toBilin (e a) (e b))
              map_add' := fun b₁ b₂ => by simp only [map_add]
              map_smul' := fun r b => by simp only [map_smul, RingHom.id_apply] }
          map_add' := fun a₁ a₂ => by
            refine LinearMap.ext fun b => ?_
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
          map_smul' := fun r a => by
            refine LinearMap.ext fun b => ?_
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              map_smul] }
      cocycle' := fun a b c => by
        have hc := congrArg e.symm (f0.cocycle' (e a) (e b) (e c))
        change e.symm (e a * f0.toBilin (e b) (e c) - f0.toBilin (e a * e b) (e c) +
            f0.toBilin (e a) (e b * e c) - f0.toBilin (e a) (e b) * e c) = e.symm 0 at hc
        simp only [map_sub, map_add, map_mul, map_zero, AlgEquiv.symm_apply_apply] at hc
        change a * e.symm (f0.toBilin (e b) (e c)) - e.symm (f0.toBilin (e (a * b)) (e c)) +
            e.symm (f0.toBilin (e a) (e (b * c))) - e.symm (f0.toBilin (e a) (e b)) * c = 0
        simpa only [map_mul] using hc
      norm_left' := fun a => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, f0.norm_left', map_zero]
      norm_right' := fun a => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, f0.norm_right', map_zero] }
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨mG, hmG⟩ := h dG
    apply dualNumberOuterDeriv_not_inner (ZMod 2)
    refine ⟨e mG, ?_⟩
    apply HochDeriv1.ext
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun d => e (d.toLinearMap (e.symm x))) hmG
    simp only [dG, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      AlgEquiv.apply_symm_apply] at hx
    have hrhs : e ((hochInnerDeriv (ZMod 2) (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2)))
        (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 2))) mG).toLinearMap (e.symm x)) =
        x * e mG - e mG * x := by
      change e (e.symm x * mG - mG * e.symm x) = x * e mG - e mG * x
      rw [map_sub, map_mul, map_mul, AlgEquiv.apply_symm_apply]
    rw [hrhs] at hx
    exact hx
  · obtain ⟨gG, hgG⟩ := h fG
    apply dualNumberDeformCocycle_not_coboundary (ZMod 2)
    let g0 : DualNumber (ZMod 2) →ₗ[ZMod 2] DualNumber (ZMod 2) :=
      e.toLinearMap.comp (gG.comp e.symm.toLinearMap)
    refine ⟨g0, fun a b => ?_⟩
    have hab := congrArg e (hgG (e.symm a) (e.symm b))
    change e (e.symm (f0.toBilin (e (e.symm a)) (e (e.symm b)))) =
        e (e.symm a * gG (e.symm b) - gG (e.symm a * e.symm b) + gG (e.symm a) * e.symm b) at hab
    simp only [map_add, map_sub, map_mul, AlgEquiv.apply_symm_apply] at hab
    change f0.toBilin a b = a * g0 b - g0 (a * b) + g0 a * b
    simpa only [g0, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul] using hab

end Cslib.Algebra.SylvesterInertiaAndHochschild
