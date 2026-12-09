/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.SmithNormalFormFrobeniusAndGerstenhaber
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

/-!
# Verification tests for `SmithNormalFormFrobeniusAndGerstenhaber`

Concrete closed non-vacuity checks and standard-axiom guards over pure algebraic imports (without
`Real` or `Complex`) covering all 29 public declarations (all 19 public theorems and all 10 public
definitions) of `Cslib.Matrix.SmithFrobeniusGerstenhaber`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.SmithNormalFormFrobeniusAndGerstenhaber

open Cslib.Matrix.SmithFrobeniusGerstenhaber

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### 1. Smith normal form on `!![2, 4; 6, 8]`, Diophantine `iff`, `GL_n`/`SL_n`, & cokernel -/

private def sampleSNFMat : Matrix (Fin 2) (Fin 2) ℤ := !![2, 4; 6, 8]
private def sampleSNFP : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -3, 1]
private def sampleSNFQ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, -1]
private def sampleSNFD : Fin (min 2 2) → ℤ := ![2, 4]

private lemma sampleSNF_P_unit : IsUnit sampleSNFP.det := by
  have h : sampleSNFP.det = 1 := by
    simp only [sampleSNFP, Matrix.det_fin_two_of]
    norm_num
  rw [h]
  exact isUnit_one

private lemma sampleSNF_Q_unit : IsUnit sampleSNFQ.det := by
  have h : sampleSNFQ.det = -1 := by
    simp only [sampleSNFQ, Matrix.det_fin_two_of]
    norm_num
  rw [h]
  exact isUnit_one.neg

private lemma sampleSNF_eq :
    sampleSNFP * sampleSNFMat * sampleSNFQ = smithDiagMat 2 2 sampleSNFD := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sampleSNFP, sampleSNFMat, sampleSNFQ, sampleSNFD, smithDiagMat, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceDIte, Nat.zero_ne_one, Nat.one_ne_zero] <;>
    norm_num

private lemma sampleSNF_dvd : ∀ i j : Fin (min 2 2), i ≤ j → sampleSNFD i ∣ sampleSNFD j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact dvd_refl _
  · exact ⟨2, by decide⟩
  · exact absurd hij (by decide)
  · exact dvd_refl _

/-- Concrete SNF existence witness on `!![2, 4; 6, 8]` over `ℤ`, plus uniqueness of its invariant
factors `![2, 4]` up to associates, direct `2 × 2` minor determinant `-8`, and exact determinantal
divisor ideals `(2)` and `(8)`. -/
example :
    (∃ (P Q : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin (min 2 2) → ℤ),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * sampleSNFMat * Q = smithDiagMat 2 2 d ∧
      (∀ i j : Fin (min 2 2), i ≤ j → d i ∣ d j) ∧
      Associated (d ⟨0, by decide⟩) 2 ∧ Associated (d ⟨1, by decide⟩) 4) ∧
    subminorDet sampleSNFMat (RelEmbedding.refl _) (RelEmbedding.refl _) = -8 ∧
    detDivisorIdeal sampleSNFMat 1 = Ideal.span ({(2 : ℤ)} : Set ℤ) ∧
    detDivisorIdeal sampleSNFMat 2 = Ideal.span ({(8 : ℤ)} : Set ℤ) := by
  obtain ⟨P, Q, d, hP, hQ, hPAQ, hdvd⟩ := exists_smithNormalForm sampleSNFMat
  have hass := smithNormalForm_associated_unique hP hQ hPAQ hdvd
    sampleSNF_P_unit sampleSNF_Q_unit sampleSNF_eq sampleSNF_dvd
  have hsub : subminorDet sampleSNFMat (RelEmbedding.refl _) (RelEmbedding.refl _) = -8 := by
    simp only [subminorDet, sampleSNFMat, RelEmbedding.refl_apply, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have h1 := detDivisorIdeal_eq_span_prod sampleSNF_P_unit sampleSNF_Q_unit sampleSNF_eq
    sampleSNF_dvd (k := 1) (by decide)
  have h2 := detDivisorIdeal_eq_span_prod sampleSNF_P_unit sampleSNF_Q_unit sampleSNF_eq
    sampleSNF_dvd (k := 2) (by decide)
  have hp1 : (∏ r : Fin 1, sampleSNFD ⟨r.val, Nat.lt_of_lt_of_le r.isLt (by decide)⟩) = 2 := by
    rw [Fin.prod_univ_one]; rfl
  have hp2 : (∏ r : Fin 2, sampleSNFD ⟨r.val, Nat.lt_of_lt_of_le r.isLt (by decide)⟩) = 8 := by
    rw [Fin.prod_univ_two]; decide
  rw [hp1] at h1
  rw [hp2] at h2
  have hass0 : Associated (d ⟨0, by decide⟩) 2 := by
    have h0 : sampleSNFD ⟨0, by decide⟩ = 2 := rfl
    rw [← h0]
    exact hass ⟨0, by decide⟩
  have hass1 : Associated (d ⟨1, by decide⟩) 4 := by
    have h1' : sampleSNFD ⟨1, by decide⟩ = 4 := rfl
    rw [← h1']
    exact hass ⟨1, by decide⟩
  exact ⟨⟨P, Q, d, hP, hQ, hPAQ, hdvd, hass0, hass1⟩, hsub, h1, h2⟩

/-- Concrete Diophantine solvability `iff` on `!![2, 4; 6, 8]`: solvable for `![6, 14]` and
unsolvable for `![2, 8]`. -/
example :
    (∃ x : Fin 2 → ℤ, sampleSNFMat.mulVec x = ![6, 14]) ∧
    ¬ (∃ x : Fin 2 → ℤ, sampleSNFMat.mulVec x = ![2, 8]) := by
  constructor
  · rw [exists_mulVec_eq_iff_dvd sampleSNF_P_unit sampleSNF_Q_unit sampleSNF_eq]
    refine ⟨fun i => ?_, fun i hi => by omega⟩
    fin_cases i
    · refine ⟨3, ?_⟩
      simp only [sampleSNFP, sampleSNFD, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    · refine ⟨-1, ?_⟩
      simp only [sampleSNFP, sampleSNFD, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
  · rw [exists_mulVec_eq_iff_dvd sampleSNF_P_unit sampleSNF_Q_unit sampleSNF_eq]
    rintro ⟨hdvd, _⟩
    have h1 := hdvd ⟨1, by decide⟩
    have hval : (sampleSNFP.mulVec ![2, 8]) 1 = 2 := by
      simp only [sampleSNFP, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    change (4 : ℤ) ∣ (sampleSNFP.mulVec ![2, 8]) 1 at h1
    rw [hval] at h1
    omega

/-- Exact `ℤ`-lattice cokernel cardinality `|ℤ² / !![2, 4; 6, 8](ℤ²)| = 8`. -/
example :
    Nat.card ((Fin 2 → ℤ) ⧸ Submodule.span ℤ (Set.range sampleSNFMat.transpose)) = 8 := by
  have hnez : ∀ i : Fin (min 2 2), sampleSNFD i ≠ 0 := by
    intro i; fin_cases i <;> decide
  have h := natCard_int_quotient_colSpan (le_refl 2) sampleSNF_P_unit sampleSNF_Q_unit
    sampleSNF_eq hnez
  have hprod : (∏ i : Fin (min 2 2), sampleSNFD i).natAbs = 8 := by
    change (∏ i : Fin 2, sampleSNFD i).natAbs = 8
    rw [Fin.prod_univ_two]
    decide
  rw [h, hprod]

/-- Concrete `GL_1(ℤ)` extension of `![-1]` (unit span, where `SL_1` fails) and `SL_3(ℤ)` extension
of the primitive vector `![-6, 10, 15]`. -/
example :
    (∃ M : Matrix (Fin 1) (Fin 1) ℤ, IsUnit M.det ∧ ∀ i : Fin 1, M i ⟨0, by decide⟩ = ![-1] i) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℤ,
      M.det = 1 ∧ ∀ i : Fin 3, M i ⟨0, by decide⟩ = ![-6, 10, 15] i) := by
  constructor
  · rw [← span_range_eq_top_iff_exists_gl_col (by decide : 1 ≤ 1)]
    rw [Ideal.eq_top_iff_one]
    have h1 : (-1 : ℤ) * (![-1] (0 : Fin 1)) = 1 := by norm_num
    rw [← h1]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
  · rw [← span_range_eq_top_iff_exists_sl_col (by decide : 2 ≤ 3)]
    rw [Ideal.eq_top_iff_one]
    let v : Fin 3 → ℤ := ![-6, 10, 15]
    have hcomb : (-1 : ℤ) * v 0 + (1 : ℤ) * v 1 + (-1 : ℤ) * v 2 = 1 := by
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    rw [← hcomb]
    exact Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨2, rfl⟩))

/-! ### 2. Frobenius RCF, companion matrices, descent, centralizer dim, & nonderogatory `iff` -/

private noncomputable def f2Quad : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1

private lemma f2Quad_monic : f2Quad.Monic := by
  have h1 : (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree <
      ((Polynomial.X : Polynomial (ZMod 2)) ^ 2).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (by rw [Polynomial.natDegree_X]; decide)
        (by rw [Polynomial.natDegree_one]; decide))
  have hadd : f2Quad = Polynomial.X ^ 2 + (Polynomial.X + 1) := by
    simp only [f2Quad, add_assoc]
  rw [hadd]
  exact (Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree h1)

private lemma f2Quad_natDegree : f2Quad.natDegree = 2 := by
  have h1 : (Polynomial.X + (1 : Polynomial (ZMod 2))).natDegree <
      ((Polynomial.X : Polynomial (ZMod 2)) ^ 2).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (by rw [Polynomial.natDegree_X]; decide)
        (by rw [Polynomial.natDegree_one]; decide))
  have hadd : f2Quad = Polynomial.X ^ 2 + (Polynomial.X + 1) := by
    simp only [f2Quad, add_assoc]
  rw [hadd, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]

/-- Exact characteristic and minimal polynomial of the `2 × 2` companion matrix of `X² + X + 1`
over `ZMod 2`, plus its invariant-factor list, centralizer dimension `2`, and nonderogatory
property. -/
example :
    let C := companionMat 2 f2Quad
    C.charpoly = f2Quad ∧
    minpoly (ZMod 2) C = f2Quad ∧
    invariantFactors (ZMod 2) C = [f2Quad] ∧
    Module.finrank (ZMod 2) (matrixCentralizer (ZMod 2) C) = 2 ∧
    (∀ B : Matrix (Fin 2) (Fin 2) (ZMod 2),
      C * B = B * C →
        B ∈ Algebra.adjoin (ZMod 2) ({C} : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)))) := by
  dsimp only
  set C := companionMat 2 f2Quad
  have hcm := charpoly_and_minpoly_companionMat (by decide : 1 ≤ 2) f2Quad_monic f2Quad_natDegree
  have hrcf : IsRCFList C [f2Quad] := by
    refine ⟨fun f hf => ?_, fun f hf => ?_, ?_, List.isChain_singleton f2Quad, ?_⟩
    · rw [List.mem_singleton.mp hf]; exact f2Quad_monic
    · rw [List.mem_singleton.mp hf]; rw [f2Quad_natDegree]; decide
    · simp only [List.map_singleton, List.sum_singleton, f2Quad_natDegree]
    · refine ⟨1, by simp only [Matrix.det_one, isUnit_one], ?_⟩
      rw [Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [companionBlockDiag, Matrix.submatrix_apply, Matrix.of_apply, finCongr_apply,
        Fin.val_cast, C, companionMat, f2Quad_natDegree, i.isLt, j.isLt, ↓reduceDIte]
  have hinv : invariantFactors (ZMod 2) C = [f2Quad] :=
    (existsUnique_rcfList (ZMod 2) C).unique (invariantFactors_spec (ZMod 2) C).left hrcf
  have hnd := minpoly_eq_charpoly_iff (ZMod 2) (by decide : 1 ≤ 2) C
  have hmc : minpoly (ZMod 2) C = C.charpoly := hcm.right.trans hcm.left.symm
  exact ⟨hcm.left, hcm.right, hinv, hnd.left.mp hmc, hnd.right.mp hmc⟩

private lemma not_isMatrixSimilar_zero_nilp {F : Type*} [Field F] :
    ¬ IsMatrixSimilar (0 : Matrix (Fin 2) (Fin 2) F) !![0, 1; 0, 0] := by
  set N : Matrix (Fin 2) (Fin 2) F := !![0, 1; 0, 0]
  rintro ⟨P, hP, hPZ⟩
  rw [Matrix.mul_zero] at hPZ
  have hN0 : N = 0 := by
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr hP
    let P' : Matrix (Fin 2) (Fin 2) F := ↑u⁻¹
    have hPP' : P * P' = 1 := by
      rw [← hu]; exact u.mul_inv
    calc N = N * (P * P') := by rw [hPP', Matrix.mul_one]
      _ = (N * P) * P' := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [← hPZ, Matrix.zero_mul]
  have h01 := congrFun (congrFun hN0 0) 1
  simp only [N, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.zero_apply] at h01
  exact one_ne_zero h01

/-- Concrete derogatory witness (`0 : Matrix (Fin 2) (Fin 2) (ZMod 2)` has invariant factors
`[X, X]`, `charpoly = X²`, `minpoly = X`, centralizer dimension `4`, and fails
`minpoly = charpoly`), plus similarity `iff` with nilpotent `!![0, 1; 0, 0]` and field-extension
descent `ZMod 2 ↪ GaloisField 2 2` and `ZMod 3 ↪ GaloisField 3 2`. -/
example :
    let Z : Matrix (Fin 2) (Fin 2) (ZMod 2) := 0
    let N : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]
    let Z3 : Matrix (Fin 2) (Fin 2) (ZMod 3) := 0
    let N3 : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 0, 0]
    invariantFactors (ZMod 2) Z = [Polynomial.X, Polynomial.X] ∧
    Z.charpoly = Polynomial.X ^ 2 ∧
    minpoly (ZMod 2) Z = Polynomial.X ∧
    minpoly (ZMod 2) Z ≠ Z.charpoly ∧
    Module.finrank (ZMod 2) (matrixCentralizer (ZMod 2) Z) = 4 ∧
    invariantFactors (ZMod 2) Z ≠ invariantFactors (ZMod 2) N ∧
    ¬ IsMatrixSimilar (Z.map (algebraMap (ZMod 2) (GaloisField 2 2)))
        (N.map (algebraMap (ZMod 2) (GaloisField 2 2))) ∧
    ¬ IsMatrixSimilar (Z3.map (algebraMap (ZMod 3) (GaloisField 3 2)))
        (N3.map (algebraMap (ZMod 3) (GaloisField 3 2))) := by
  dsimp only
  set Z : Matrix (Fin 2) (Fin 2) (ZMod 2) := 0
  set N : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]
  set Z3 : Matrix (Fin 2) (Fin 2) (ZMod 3) := 0
  set N3 : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![0, 1; 0, 0]
  have hrcfZ : IsRCFList Z [Polynomial.X, Polynomial.X] := by
    refine ⟨fun f hf => ?_, fun f hf => ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact Polynomial.monic_X
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp only [Polynomial.natDegree_X, le_refl]
    · simp only [List.map_cons, List.map_nil, Polynomial.natDegree_X, List.sum_cons, List.sum_nil]
      norm_num
    · exact List.isChain_pair.mpr (dvd_refl Polynomial.X)
    · refine ⟨1, by simp only [Matrix.det_one, isUnit_one], ?_⟩
      rw [Matrix.one_mul, Matrix.mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Z, Matrix.zero_apply, companionBlockDiag, companionMat, Matrix.submatrix_apply,
          Matrix.of_apply, finCongr_apply, Fin.val_cast, Polynomial.natDegree_X,
          Polynomial.coeff_X_zero, neg_zero, ↓reduceIte, add_zero, zero_add] <;>
        norm_num
  have hspecZ := invariantFactors_spec (ZMod 2) Z
  have hinvZ : invariantFactors (ZMod 2) Z = [Polynomial.X, Polynomial.X] :=
    (existsUnique_rcfList (ZMod 2) Z).unique hspecZ.left hrcfZ
  have hcharZ : Z.charpoly = Polynomial.X ^ 2 := by
    have hprod := hspecZ.right.left
    rw [hinvZ, List.prod_cons, List.prod_singleton, ← sq] at hprod
    exact hprod.symm
  have hminZ : minpoly (ZMod 2) Z = Polynomial.X := by
    have hlast := hspecZ.right.right (by decide : 1 ≤ 2)
    rw [hinvZ] at hlast
    exact (Option.some.inj hlast).symm
  have hcentZ : Module.finrank (ZMod 2) (matrixCentralizer (ZMod 2) Z) = 4 := by
    have h := finrank_matrixCentralizer (ZMod 2) Z
    dsimp only at h
    rw [h, hinvZ]
    change ∑ k : Fin 2, (2 * (2 - 1 - k.val) + 1) *
      ([Polynomial.X, Polynomial.X][k.val]'k.isLt).natDegree = 4
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ,
      Polynomial.natDegree_X]
  have hmcZ : minpoly (ZMod 2) Z ≠ Z.charpoly := fun h => by
    have h2 := (minpoly_eq_charpoly_iff (ZMod 2) (by decide : 1 ≤ 2) Z).left.mp h
    omega
  have hnsim2 : ¬ IsMatrixSimilar Z N := not_isMatrixSimilar_zero_nilp
  have hnsim3 : ¬ IsMatrixSimilar Z3 N3 := not_isMatrixSimilar_zero_nilp
  have hinv_ne : invariantFactors (ZMod 2) Z ≠ invariantFactors (ZMod 2) N :=
    mt (isMatrixSimilar_iff_invariantFactors_eq (ZMod 2) Z N).mpr hnsim2
  exact ⟨hinvZ, hcharZ, hminZ, hmcZ, hcentZ, hinv_ne,
    mt (isMatrixSimilar_map_iff (ZMod 2) (GaloisField 2 2) Z N).mp hnsim2,
    mt (isMatrixSimilar_map_iff (ZMod 3) (GaloisField 3 2) Z3 N3).mp hnsim3⟩

/-- Concrete `4 × 4` Jordan `(2, 1, 1)` centralizer dimension `10` over `ℚ`
(`invariantFactors = [X, X, X²]`, `5 * 1 + 3 * 1 + 1 * 2 = 10`). -/
example :
    let J : Matrix (Fin 4) (Fin 4) ℚ :=
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]
    invariantFactors ℚ J = [Polynomial.X, Polynomial.X, Polynomial.X ^ 2] ∧
    Module.finrank ℚ (matrixCentralizer ℚ J) = 10 := by
  dsimp only
  set J : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]
  have hrcf : IsRCFList J [Polynomial.X, Polynomial.X, Polynomial.X ^ 2] := by
    refine ⟨fun f hf => ?_, fun f hf => ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact Polynomial.monic_X
      · exact Polynomial.monic_X
      · exact Polynomial.monic_X_pow 2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · simp only [Polynomial.natDegree_X, le_refl]
      · simp only [Polynomial.natDegree_X, le_refl]
      · simp only [Polynomial.natDegree_X_pow]; decide
    · simp only [List.map_cons, List.map_nil, Polynomial.natDegree_X, Polynomial.natDegree_X_pow,
        List.sum_cons, List.sum_nil]
      norm_num
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨dvd_refl _, ⟨Polynomial.X, by ring⟩⟩
    · refine ⟨1, by simp only [Matrix.det_one, isUnit_one], ?_⟩
      rw [Matrix.one_mul, Matrix.mul_one]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [J, companionBlockDiag, companionMat, Matrix.submatrix_apply, Matrix.of_apply,
          finCongr_apply, Fin.val_cast, Polynomial.natDegree_X, Polynomial.natDegree_X_pow,
          Polynomial.coeff_X_zero, Polynomial.coeff_X_pow, neg_zero, ↓reduceIte,
          Nat.one_ne_zero, add_zero, zero_add] <;>
        norm_num
  have hinv : invariantFactors ℚ J = [Polynomial.X, Polynomial.X, Polynomial.X ^ 2] :=
    (existsUnique_rcfList ℚ J).unique (invariantFactors_spec ℚ J).left hrcf
  have hcent : Module.finrank ℚ (matrixCentralizer ℚ J) = 10 := by
    have h := finrank_matrixCentralizer ℚ J
    dsimp only at h
    rw [h, hinv]
    change ∑ k : Fin 3, (2 * (3 - 1 - k.val) + 1) *
      ([Polynomial.X, Polynomial.X, Polynomial.X ^ 2][k.val]'k.isLt).natDegree = 10
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getElem_cons_zero,
      List.getElem_cons_succ, Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
  exact ⟨hinv, hcent⟩

/-! ### 3. Gerstenhaber commuting-pair bound & Schur–Jacobson `⌊n²/4⌋ + 1` sharp bound -/

/-- Concrete Gerstenhaber commuting-pair instantiations over `ZMod 2`, `ZMod 3`, and `ℚ` on
commuting derogatory/nilpotent `4 × 4` pairs. -/
example :
    let A2 : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.single 0 2 1
    let B2 : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.single 1 3 1
    let A3 : Matrix (Fin 4) (Fin 4) (ZMod 3) := Matrix.single 0 2 1
    let B3 : Matrix (Fin 4) (Fin 4) (ZMod 3) := Matrix.single 1 3 1
    let AQ : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]
    let BQ : Matrix (Fin 4) (Fin 4) ℚ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    Module.finrank (ZMod 2) (Algebra.adjoin (ZMod 2) ({A2, B2} : Set _)) ≤ 4 ∧
    Module.finrank (ZMod 3) (Algebra.adjoin (ZMod 3) ({A3, B3} : Set _)) ≤ 4 ∧
    Module.finrank ℚ (Algebra.adjoin ℚ ({AQ, BQ} : Set _)) ≤ 4 := by
  refine ⟨gerstenhaber_commuting_finrank_le (ZMod 2) _ _ ?_,
    gerstenhaber_commuting_finrank_le (ZMod 3) _ _ ?_,
    gerstenhaber_commuting_finrank_le ℚ _ _ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
      norm_num

/-- Concrete Schur–Jacobson upper bound and exact attainment on `schurExtremalSubalgebra` over
`ZMod 2` (characteristic `2`), `ZMod 3`, and `ℚ` at `n = 4` (`dim = 5`) and `n = 5` (`dim = 7`),
plus `4` commuting `4 × 4` matrices generating dimension `5 > 4`. -/
example :
    Module.finrank (ZMod 2) (schurExtremalSubalgebra (ZMod 2) 4) = 5 ∧
    Module.finrank (ZMod 2) (schurExtremalSubalgebra (ZMod 2) 5) = 7 ∧
    Module.finrank (ZMod 3) (schurExtremalSubalgebra (ZMod 3) 4) = 5 ∧
    Module.finrank ℚ (schurExtremalSubalgebra ℚ 5) = 7 ∧
    Module.finrank (ZMod 2) (schurExtremalSubalgebra (ZMod 2) 4) ≤ 4 ^ 2 / 4 + 1 ∧
    Matrix.single (0 : Fin 4) 2 (1 : ZMod 2) ∈ schurExtremalSubalgebra (ZMod 2) 4 ∧
    (∃ M₀ M₁ M₂ M₃ : Matrix (Fin 4) (Fin 4) (ZMod 2),
      (∀ X ∈ ({M₀, M₁, M₂, M₃} : Set (Matrix (Fin 4) (Fin 4) (ZMod 2))),
        ∀ Y ∈ ({M₀, M₁, M₂, M₃} : Set (Matrix (Fin 4) (Fin 4) (ZMod 2))), X * Y = Y * X) ∧
      Module.finrank (ZMod 2)
        (Algebra.adjoin (ZMod 2)
          ({M₀, M₁, M₂, M₃} : Set (Matrix (Fin 4) (Fin 4) (ZMod 2)))) = 5) := by
  have h24 := schurExtremalSubalgebra_comm_and_finrank (ZMod 2) (n := 4) (by decide)
  have h25 := schurExtremalSubalgebra_comm_and_finrank (ZMod 2) (n := 5) (by decide)
  have h34 := schurExtremalSubalgebra_comm_and_finrank (ZMod 3) (n := 4) (by decide)
  have hq5 := schurExtremalSubalgebra_comm_and_finrank ℚ (n := 5) (by decide)
  have hmem : Matrix.single (0 : Fin 4) 2 (1 : ZMod 2) ∈ schurExtremalSubalgebra (ZMod 2) 4 := by
    rw [mem_schurExtremalSubalgebra_iff]
    refine ⟨0, fun i j hij => ?_⟩
    have hne : ¬ ((0 : Fin 4) = i ∧ (2 : Fin 4) = j) := by
      rintro ⟨rfl, rfl⟩
      omega
    simp only [Matrix.single, Matrix.of_apply, hne, ↓reduceIte, ite_self]
  exact ⟨h24.right, h25.right, h34.right, hq5.right,
    schur_jacobson_commutative_finrank_le (ZMod 2) (schurExtremalSubalgebra (ZMod 2) 4) h24.left,
    hmem, exists_four_commuting_matrices_finrank_five (ZMod 2)⟩

/-! ### 4. Standard-axiom guards on all 19 public theorems -/

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.exists_smithNormalForm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_smithNormalForm

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.detDivisorIdeal_eq_span_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms detDivisorIdeal_eq_span_prod

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.smithNormalForm_associated_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms smithNormalForm_associated_unique

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.exists_mulVec_eq_iff_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_mulVec_eq_iff_dvd

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.span_range_eq_top_iff_exists_gl_col' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms span_range_eq_top_iff_exists_gl_col

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.span_range_eq_top_iff_exists_sl_col' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms span_range_eq_top_iff_exists_sl_col

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.natCard_int_quotient_colSpan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms natCard_int_quotient_colSpan

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.charpoly_and_minpoly_companionMat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms charpoly_and_minpoly_companionMat

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.existsUnique_rcfList' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_rcfList

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.invariantFactors_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms invariantFactors_spec

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.isMatrixSimilar_iff_invariantFactors_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMatrixSimilar_iff_invariantFactors_eq

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.isMatrixSimilar_map_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMatrixSimilar_map_iff

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.finrank_matrixCentralizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms finrank_matrixCentralizer

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.minpoly_eq_charpoly_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms minpoly_eq_charpoly_iff

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.gerstenhaber_commuting_finrank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gerstenhaber_commuting_finrank_le

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.schur_jacobson_commutative_finrank_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schur_jacobson_commutative_finrank_le

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.mem_schurExtremalSubalgebra_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_schurExtremalSubalgebra_iff

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.schurExtremalSubalgebra_comm_and_finrank' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schurExtremalSubalgebra_comm_and_finrank

/--
info: 'Cslib.Matrix.SmithFrobeniusGerstenhaber.exists_four_commuting_matrices_finrank_five'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_four_commuting_matrices_finrank_five

end CslibFrontierTests.Foundations.SmithNormalFormFrobeniusAndGerstenhaber
