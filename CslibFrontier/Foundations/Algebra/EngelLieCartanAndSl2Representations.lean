/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Engel, Lie, Cartan's Criteria, `sl_2(K)` Theory, and Gaussian `q`-Binomial Unimodality

This module develops classical finite-dimensional Lie algebra and `sl_2(K)` representation theory
strictly over pure algebra (`assert_not_exists Real`, `assert_not_exists Complex`), stated directly
on Mathlib's zero-`Real`/`Complex` `LieAlgebra`, `LieSubalgebra K (Matrix (Fin n) (Fin n) K)`,
`LieIdeal`, `killingForm`, `LieAlgebra.IsSolvable`, `LieAlgebra.IsSemisimple`, and
`LieAlgebra.SpecialLinear.sl`:

1. **Engel's theorem (F. Engel, 1890):** All-field matrix strict upper-triangularization for
   `L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)` of nilpotent matrices
   (`engel_matrix_triangularization`) and sharp upper-triangular dimension `n(n - 1)/2` and
   nilpotency class `n - 1` (`strictUpperTri`, `engel_strictUpperTri_sharp`).
2. **Lie's theorem (S. Lie, 1876) vs. all-prime modular failures:** Upper-triangularization over
   every algebraically closed characteristic-zero field (`lie_solvable_triangularization`), paired
   with explicit `2`-dimensional solvable and `3`-dimensional step-`2` nilpotent matrix
   `LieSubalgebra` counterexamples in every prime characteristic `p` (including algebraically
   closed fields of characteristic `p`, `lie_theorem_fails_every_prime_char`).
3. **Cartan's criteria (É. Cartan, 1894; J. Dieudonné, 1944):** Two-sided trace solvability
   (`cartan_matrix_solvable_iff_trace_eq_zero`), two-sided Killing-form solvability
   (`cartan_isSolvable_iff_killingForm_eq_zero`, supplying the converse missing from Mathlib's
   `LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero`), perfection `[L, L] = L` and
   explicit finite simple-ideal direct-sum decomposition of finite-dimensional semisimple Lie
   algebras (`semisimple_derivedSeries_one_eq_top_and_decomp`), plus concrete witnesses on
   `LieAlgebra.SpecialLinear.sl (Fin 2) K` (`det κ = -128`), `strictUpperTri K 3` (`κ = 0`), and
   modular `LieAlgebra.SpecialLinear.sl (Fin 3) F₃` (`κ = 0`, `[L, L] = L`)
   (`cartan_sl2_heisenberg_and_sl3_charThree_witnesses`).
4. **Complete `sl_2(K)` theory, Clebsch–Gordan, and Sylvester–Stanley–Proctor `q`-binomial
   unimodality (J. J. Sylvester, 1878; R. P. Stanley, 1980; R. A. Proctor, 1982):** `Sl2Rep`
   equivalently bridged to `LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V`
   (`Sl2Rep.equivLieHom`, `Sl2Rep.ofLieModule`), all-`CharZero` Weyl complete reducibility,
   Hard Lefschetz weight symmetry and unimodality, classification of irreducibles `sl2StdRep K m`
   (`sl2Rep_weyl_lefschetz_and_classification`), tensor-product Clebsch–Gordan decomposition
   (`sl2_clebsch_gordan_decomposition`), and Proctor's `⋀^k V(n - 1)` `sl_2(ℚ)` proof of
   Gaussian `q`-binomial unimodality (`sylvester_stanley_qBinomCoeff_unimodal`).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.LieAndSl2

open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-! ### 1. F. Engel's (1890) theorem over all fields (including positive characteristic) -/

/-- Strictly upper-triangular `n × n` matrices over `K` as a Lie subalgebra of `gl_n(K)`. -/
@[expose] def strictUpperTri (K : Type u) [Field K] (n : ℕ) :
    LieSubalgebra K (Matrix (Fin n) (Fin n) K) where
  carrier := {X | ∀ i j : Fin n, j ≤ i → X i j = 0}
  add_mem' hx hy i j hij := by simp only [Matrix.add_apply, hx i j hij, hy i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hx i j hij := by simp only [Matrix.smul_apply, hx i j hij, smul_zero]
  lie_mem' {X Y} hX hY i j hij := by
    change (X * Y - Y * X) i j = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    have h1 : ∑ m : Fin n, X i m * Y m j = 0 := Finset.sum_eq_zero fun m _ => by
      by_cases hm : m ≤ i
      · rw [hX i m hm, zero_mul]
      · rw [hY m j (le_trans hij (le_of_not_ge hm)), mul_zero]
    have h2 : ∑ m : Fin n, Y i m * X m j = 0 := Finset.sum_eq_zero fun m _ => by
      by_cases hm : m ≤ i
      · rw [hY i m hm, zero_mul]
      · rw [hX m j (le_trans hij (le_of_not_ge hm)), mul_zero]
    rw [h1, h2, sub_self]

/-! #### Matrix Lie subalgebra & upper-triangularization helpers -/

private lemma matPow_conj {K : Type u} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    ((P⁻¹).val * X * P.val) ^ k = (P⁻¹).val * X ^ k * P.val := by
  have hPP : P.val * (P⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel P)
  have hPP' : (P⁻¹).val * P.val = 1 := congrArg Units.val (inv_mul_cancel P)
  induction k with
  | zero => simp only [pow_zero, Matrix.mul_one, hPP']
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc (P⁻¹).val * X ^ k * P.val * ((P⁻¹).val * X * P.val)
        = (P⁻¹).val * X ^ k * (P.val * (P⁻¹).val) * X * P.val := by simp only [Matrix.mul_assoc]
      _ = (P⁻¹).val * (X ^ k * X) * P.val := by
            rw [hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma isNilpotent_pow_card {K : Type u} [Field K] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) K} (h : IsNilpotent X) : X ^ n = 0 := by
  let f : Module.End K (Fin n → K) := Matrix.toLinAlgEquiv' X
  have hf : IsNilpotent f := h.map Matrix.toLinAlgEquiv'
  have hch : f.charpoly = Polynomial.X ^ n := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      hf.charpoly_eq_X_pow_finrank
  have hfn : f ^ n = 0 := by
    simpa only [hch, map_pow, Polynomial.aeval_X] using f.aeval_self_charpoly
  exact (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).injective
    (by rw [map_pow, map_zero]; exact hfn)

/-- Extend a nonzero vector `v : Fin (n + 1) → K` to an invertible matrix `P` whose column `0` is
`v`. -/
private lemma exists_gl_col0_eq {K : Type u} [Field K] {n : ℕ} {v : Fin (n + 1) → K}
    (hv : v ≠ 0) :
    ∃ P : Matrix.GeneralLinearGroup (Fin (n + 1)) K,
      P.val.mulVec (Pi.single 0 1) = v := by
  classical
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (K ∙ v)
  have hfin_v : Module.finrank K (K ∙ v) = 1 := finrank_span_singleton hv
  have hfin_W : Module.finrank K W = n := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hW
    rw [hfin_v, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hadd
    omega
  let bW : Module.Basis (Fin n) K W :=
    (Module.finBasis K W).reindex (finCongr hfin_W)
  let cols : Fin (n + 1) → (Fin (n + 1) → K) := Fin.cons v (fun j => (bW j).val)
  have hcols_indep : LinearIndependent K cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v + ∑ j : Fin n, c j.succ • (bW j).val = 0 := by
      simpa only [Fin.sum_univ_succ, cols, Fin.cons_zero, Fin.cons_succ] using hc
    have hv_mem : c 0 • v ∈ K ∙ v := Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hw_mem : ∑ j : Fin n, c j.succ • (bW j).val ∈ W :=
      Submodule.sum_mem W fun j _ => W.smul_mem _ (bW j).property
    have h0_eq : c 0 • v = 0 ∧ ∑ j : Fin n, c j.succ • (bW j).val = 0 := by
      have hdisj := hW.disjoint
      have hneg : c 0 • v = -(∑ j : Fin n, c j.succ • (bW j).val) :=
        eq_neg_of_add_eq_zero_left hsum
      have hmem : c 0 • v ∈ (K ∙ v) ⊓ W := ⟨hv_mem, hneg ▸ W.neg_mem hw_mem⟩
      rw [hdisj.eq_bot, Submodule.mem_bot] at hmem
      refine ⟨hmem, ?_⟩
      rw [hmem, zero_add] at hsum
      exact hsum
    intro i
    refine Fin.cases ?_ ?_ i
    · exact (smul_eq_zero.mp h0_eq.left).resolve_right hv
    · intro j
      have hW0 : (∑ j : Fin n, c j.succ • bW j : W) = 0 := Subtype.ext (by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using
          h0_eq.right)
      exact (Fintype.linearIndependent_iff.mp bW.linearIndependent) (fun j => c j.succ) hW0 j
  let b : Module.Basis (Fin (n + 1)) K (Fin (n + 1) → K) :=
    basisOfLinearIndependentOfCardEqFinrank hcols_indep (by
      rw [Module.finrank_fintype_fun_eq_card])
  let e : (Fin (n + 1) → K) ≃ₗ[K] (Fin (n + 1) → K) :=
    (Pi.basisFun K (Fin (n + 1))).equiv b (Equiv.refl _)
  let Pmat : Matrix (Fin (n + 1)) (Fin (n + 1)) K := LinearMap.toMatrix' e.toLinearMap
  let Pinv : Matrix (Fin (n + 1)) (Fin (n + 1)) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hmul1 : Pmat * Pinv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hmul2 : Pinv * Pmat = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext x; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  refine ⟨⟨Pmat, Pinv, hmul1, hmul2⟩, ?_⟩
  change (LinearMap.toMatrix' e.toLinearMap).mulVecLin (Pi.single 0 1) = v
  rw [LinearMap.mulVecLin_toMatrix']
  have h0 : Pi.single (0 : Fin (n + 1)) (1 : K) = Pi.basisFun K (Fin (n + 1)) 0 := by
    ext i; simp [Pi.basisFun_apply]
  rw [h0, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply,
    coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

/-- Block-embed `M : Matrix (Fin n) (Fin n) K` as `diag(1, M)`. -/
private def blockLiftMat {K : Type u} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 : K) (fun _ => 0) j)
      (fun i' => Fin.cases (0 : K) (fun j' => M i' j') j) i

/-- Block-embed `Q : GL (Fin n) K` as `diag(1, Q) : GL (Fin (n + 1)) K`. -/
private def blockLiftGL {K : Type u} [Field K] {n : ℕ}
    (Q : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) K :=
  have hlift_mul : ∀ A B : Matrix (Fin n) (Fin n) K,
      blockLiftMat A * blockLiftMat B = blockLiftMat (A * B) := by
    intro A B
    ext i j
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ]
    · intro j'; simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ]
    · intro i'; simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ]
    · intro i' j'; simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ]
  have hlift_one : blockLiftMat (1 : Matrix (Fin n) (Fin n) K) = 1 := by
    ext i j
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · simp [blockLiftMat]
    · intro j'; simp [blockLiftMat, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
    · intro i'; simp [blockLiftMat, Matrix.one_apply, Fin.succ_ne_zero i']
    · intro i' j'; simp [blockLiftMat, Matrix.one_apply, Fin.succ_inj]
  { val := blockLiftMat Q.val
    inv := blockLiftMat (Q⁻¹).val
    val_inv := by
      rw [hlift_mul, show Q.val * (Q⁻¹).val = 1 from congrArg Units.val (mul_inv_cancel Q),
        hlift_one]
    inv_val := by
      rw [hlift_mul, show (Q⁻¹).val * Q.val = 1 from congrArg Units.val (inv_mul_cancel Q),
        hlift_one] }

private lemma submatrix_succ_mul_of_col0_zero {K : Type u} [Field K] {n : ℕ}
    {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hX : ∀ i : Fin n, X i.succ 0 = 0) :
    (X * Y).submatrix Fin.succ Fin.succ =
      X.submatrix Fin.succ Fin.succ * Y.submatrix Fin.succ Fin.succ := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, hX, zero_mul, zero_add]

private lemma submatrix_succ_pow_of_col0_zero {K : Type u} [Field K] {n : ℕ}
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hX : ∀ i : Fin n, X i.succ 0 = 0) (k : ℕ) :
    (X ^ k).submatrix Fin.succ Fin.succ = (X.submatrix Fin.succ Fin.succ) ^ k := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply, Fin.succ_inj]
  | succ k ih =>
    rw [pow_succ', pow_succ', submatrix_succ_mul_of_col0_zero hX, ih]

private lemma blockLiftGL_conj_col0_and_sub {K : Type u} [Field K] {n : ℕ}
    (Q : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    ((∀ k : Fin n, X k.succ 0 = 0) →
      ∀ i : Fin n, ((blockLiftGL Q)⁻¹.val * X * (blockLiftGL Q).val) i.succ 0 = 0) ∧
    (X 0 0 = 0 → ((blockLiftGL Q)⁻¹.val * X * (blockLiftGL Q).val) 0 0 = 0) ∧
    (((blockLiftGL Q)⁻¹.val * X * (blockLiftGL Q).val).submatrix Fin.succ Fin.succ =
      (Q⁻¹).val * X.submatrix Fin.succ Fin.succ * Q.val) := by
  have hQinv : (blockLiftGL Q)⁻¹.val = blockLiftMat (Q⁻¹).val := rfl
  have hQval : (blockLiftGL Q).val = blockLiftMat Q.val := rfl
  rw [hQinv, hQval]
  refine ⟨fun hX i => ?_, fun h0 => ?_, ?_⟩
  · simp only [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply, Fin.cases_zero,
      Fin.cases_succ, mul_one, mul_zero, zero_mul, add_zero, zero_add, hX, Finset.sum_const_zero]
  · simp only [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply, Fin.cases_zero,
      Fin.cases_succ, one_mul, mul_one, mul_zero, zero_mul, add_zero, h0, Finset.sum_const_zero]
  · ext i j
    simp only [blockLiftMat, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, zero_add]

private lemma strictUpperTri_pow_eq_zero {K : Type u} [Field K] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ strictUpperTri K n) :
    X ^ n = 0 := by
  have hstep : ∀ k : ℕ, ∀ i j : Fin n, j.val < i.val + k → (X ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      simp only [pow_zero, Matrix.one_apply]
      rw [ite_eq_right (fun h => by subst h; omega)]
    | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : m.val < i.val + k
      · rw [ih i m hm, zero_mul]
      · have hmj : j ≤ m := Fin.le_def.mpr (by omega)
        rw [hX m j hmj, mul_zero]
  ext i j
  exact hstep n i j (by omega)

private lemma strictUpperTri_lowerCentral_vanish {K : Type u} [Field K] {n : ℕ}
    (k : ℕ) {X : strictUpperTri K n}
    (hX : X ∈ LieModule.lowerCentralSeries K (strictUpperTri K n) (strictUpperTri K n) k) :
    ∀ i j : Fin n, j.val < i.val + (k + 1) → X.val i j = 0 := by
  induction k generalizing X with
  | zero =>
    intro i j hij
    exact X.property i j (Fin.le_def.mpr (by omega))
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span] at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨A, B, rfl⟩ i j hij
      change (A.val.val * B.val.val - B.val.val * A.val.val) i j = 0
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      have h1 : ∑ m : Fin n, A.val.val i m * B.val.val m j = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : m ≤ i
        · rw [A.val.property i m hm, zero_mul]
        · rw [ih B.property m j (by have := Fin.le_def.not.mp hm; omega), mul_zero]
      have h2 : ∑ m : Fin n, B.val.val i m * A.val.val m j = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : m.val < i.val + (k + 1)
        · rw [ih B.property i m hm, zero_mul]
        · rw [A.val.property m j (Fin.le_def.mpr (by omega)), mul_zero]
      rw [h1, h2, sub_self]
    · intro i j _; rfl
    · intro A B _ _ hA hB i j hij
      change (A.val + B.val) i j = 0
      simp only [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
    · intro c A _ hA i j hij
      change (c • A.val) i j = 0
      simp only [Matrix.smul_apply, hA i j hij, smul_zero]

private lemma finrank_matrix_support (K : Type u) [Field K] {n : ℕ}
    (S : Submodule K (Matrix (Fin n) (Fin n) K)) (P : Fin n → Fin n → Prop)
    (hmem : ∀ X : Matrix (Fin n) (Fin n) K, X ∈ S ↔ ∀ i j : Fin n, ¬ P i j → X i j = 0) :
    Module.finrank K S =
      (Finset.univ.filter fun p : Fin n × Fin n =>
        @decide (P p.fst p.snd) (Classical.propDecidable _)).card := by
  classical
  let idx := {p : Fin n × Fin n // P p.fst p.snd}
  let stdB : idx → S := fun p =>
    ⟨Matrix.single p.val.fst p.val.snd 1, (hmem _).mpr fun i j hij => by
      simp only [Matrix.single, Matrix.of_apply]
      exact ite_eq_right fun h => by
        rcases h with ⟨rfl, rfl⟩
        exact hij p.property⟩
  have hli : LinearIndependent K stdB := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hval := congrFun (congrFun (congrArg Subtype.val hc) p.val.fst) p.val.snd
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, stdB, Matrix.single,
      Matrix.of_apply] at hval
    have hsum : ∑ q : idx, c q * (if q.val.fst = p.val.fst ∧ q.val.snd = p.val.snd then (1 : K)
        else 0) = c p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        rw [ite_eq_right (fun h => hqp (Subtype.ext (Prod.ext h.left h.right))), mul_zero]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rwa [hsum] at hval
  have hsp : ⊤ ≤ Submodule.span K (Set.range stdB) := by
    intro X _
    have hXeq : X = ∑ p : idx, X.val p.val.fst p.val.snd • stdB p := by
      apply Subtype.ext
      ext i j
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, stdB, Matrix.single, Matrix.of_apply]
      by_cases hij : P i j
      · let p0 : idx := ⟨(i, j), hij⟩
        rw [Finset.sum_eq_single p0]
        · simp [p0]
        · intro q _ hqp
          rw [ite_eq_right (fun h => hqp (Subtype.ext (Prod.ext h.left h.right))), mul_zero]
        · intro hp; exact absurd (Finset.mem_univ p0) hp
      · rw [((hmem X.val).mp X.property) i j hij]
        symm
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [ite_eq_right (fun h => by rcases h with ⟨rfl, rfl⟩; exact hij q.property), mul_zero]
    rw [hXeq]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))
  let b : Module.Basis idx K S := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis b, Fintype.card_subtype]
  congr 1

private lemma finrank_strictUpperTri (K : Type u) [Field K] (n : ℕ) :
    Module.finrank K (strictUpperTri K n) = n * (n - 1) / 2 := by
  change Module.finrank K (strictUpperTri K n).toSubmodule = n * (n - 1) / 2
  rw [finrank_matrix_support K (strictUpperTri K n).toSubmodule (fun i j => i < j) (fun X => by
    constructor
    · intro h i j hij; exact h i j (not_lt.mp hij)
    · intro h i j hij; exact h i j (not_lt.mpr hij))]
  have hcard : (Finset.univ.filter fun p : Fin n × Fin n =>
      @decide (p.fst < p.snd) (Classical.propDecidable _)).card = n * (n - 1) / 2 := by
    have hfilt : (Finset.univ.filter fun p : Fin n × Fin n =>
        @decide (p.fst < p.snd) (Classical.propDecidable _)) =
        (Finset.univ.filter fun p : Fin n × Fin n => p.fst < p.snd) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    rw [hfilt]
    have hlt_eq : (Finset.univ.filter fun p : Fin n × Fin n => p.fst < p.snd).card =
        ∑ j : Fin n, j.val := by
      have hbi : (Finset.univ.filter fun p : Fin n × Fin n => p.fst < p.snd) =
          (Finset.univ : Finset (Fin n)).biUnion fun j =>
            (Finset.univ.filter fun i : Fin n => i < j).image fun i => (i, j) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro h; exact ⟨j, i, h, rfl, rfl⟩
        · rintro ⟨_, _, h, rfl, rfl⟩; exact h
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).left)]
        have hlt_j : (Finset.univ.filter fun i : Fin n => i < j).card = j.val := by
          have heq : (Finset.univ.filter fun i : Fin n => i < j).image Fin.val =
              Finset.range j.val := by
            ext m
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨i, hij, rfl⟩; exact hij
            · intro hm; exact ⟨⟨m, lt_trans hm j.isLt⟩, hm, rfl⟩
          rw [← Finset.card_range j.val, ← heq,
            Finset.card_image_of_injective _ Fin.val_injective]
        exact hlt_j
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).right.symm
    rw [hlt_eq]
    have hsum : ∑ j : Fin n, j.val = ∑ m ∈ Finset.range n, m := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => m) n]
    rw [hsum, Finset.sum_range_id]
  exact hcard

/-- Sharpness of Engel's theorem on `strictUpperTri K n`: membership, nilpotency, exact dimension
`n(n - 1)/2`, and sharp lower central class `n - 1`. -/
theorem engel_strictUpperTri_sharp (K : Type u) [Field K] (n : ℕ) :
    (∀ X : Matrix (Fin n) (Fin n) K,
      X ∈ strictUpperTri K n ↔ ∀ i j : Fin n, j ≤ i → X i j = 0) ∧
    (∀ X ∈ strictUpperTri K n, X ^ n = 0) ∧
    Module.finrank K (strictUpperTri K n) = n * (n - 1) / 2 ∧
    (2 ≤ n →
      LieModule.lowerCentralSeries K (strictUpperTri K n) (strictUpperTri K n) (n - 2) ≠ ⊥) := by
  refine ⟨fun _ => Iff.rfl, fun X hX => strictUpperTri_pow_eq_zero hX,
    finrank_strictUpperTri K n, ?_⟩
  · intro hn2
    classical
    have hmem_single : ∀ {a b : Fin n}, a < b →
        Matrix.single a b (1 : K) ∈ strictUpperTri K n := fun {a b} hab i j hij => by
      simp only [Matrix.single, Matrix.of_apply]
      exact ite_eq_right fun h => by
        rcases h with ⟨rfl, rfl⟩
        exact absurd hij (not_le_of_gt hab)
    have hsingle_mem : ∀ k : ℕ, (hk : k + 1 < n) →
        (⟨Matrix.single (⟨0, by omega⟩ : Fin n) ⟨k + 1, hk⟩ (1 : K),
            hmem_single (Fin.lt_def.mpr (by dsimp only; omega))⟩ : strictUpperTri K n) ∈
          LieModule.lowerCentralSeries K (strictUpperTri K n) (strictUpperTri K n) k := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [LieModule.lowerCentralSeries_zero]
        exact LieSubmodule.mem_top _
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        let step : strictUpperTri K n :=
          ⟨-Matrix.single (⟨k + 1, by omega⟩ : Fin n) ⟨k + 2, hk⟩ (1 : K),
            (strictUpperTri K n).neg_mem
              (hmem_single (Fin.lt_def.mpr (by dsimp only; omega)))⟩
        have hbr : ⁅step,
            (⟨Matrix.single (⟨0, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ (1 : K),
              hmem_single (Fin.lt_def.mpr (by dsimp only; omega))⟩ : strictUpperTri K n)⁆ =
            (⟨Matrix.single (⟨0, by omega⟩ : Fin n) ⟨k + 2, hk⟩ (1 : K),
              hmem_single (Fin.lt_def.mpr (by dsimp only; omega))⟩ : strictUpperTri K n) := by
          apply Subtype.ext
          ext i j
          change (-Matrix.single (⟨k + 1, by omega⟩ : Fin n) (⟨k + 2, hk⟩ : Fin n) (1 : K) *
              Matrix.single (⟨0, by omega⟩ : Fin n) (⟨k + 1, by omega⟩ : Fin n) (1 : K) -
            Matrix.single (⟨0, by omega⟩ : Fin n) (⟨k + 1, by omega⟩ : Fin n) (1 : K) *
              -Matrix.single (⟨k + 1, by omega⟩ : Fin n) (⟨k + 2, hk⟩ : Fin n) (1 : K)) i j = _
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply,
            Matrix.single, Matrix.of_apply]
          have h1 : ∑ m : Fin n,
              -(if (⟨k + 1, by omega⟩ : Fin n) = i ∧ (⟨k + 2, hk⟩ : Fin n) = m
                  then (1 : K) else 0) *
                (if (⟨0, by omega⟩ : Fin n) = m ∧ (⟨k + 1, by omega⟩ : Fin n) = j
                  then 1 else 0) =
              0 := by
            refine Finset.sum_eq_zero fun m _ => ?_
            split_ifs with h1 h2
            · have hm := congrArg Fin.val (h1.right.trans h2.left.symm)
              dsimp only at hm; omega
            · simp
            · simp
            · simp
          have h2 : ∑ m : Fin n,
              (if (⟨0, by omega⟩ : Fin n) = i ∧ (⟨k + 1, by omega⟩ : Fin n) = m
                  then (1 : K) else 0) *
                -(if (⟨k + 1, by omega⟩ : Fin n) = m ∧ (⟨k + 2, hk⟩ : Fin n) = j
                  then 1 else 0) =
              -(if (⟨0, by omega⟩ : Fin n) = i ∧ (⟨k + 2, hk⟩ : Fin n) = j
                  then (1 : K) else 0) := by
            rw [Finset.sum_eq_single (⟨k + 1, by omega⟩ : Fin n)]
            · by_cases hi : (⟨0, by omega⟩ : Fin n) = i <;>
                by_cases hj : (⟨k + 2, hk⟩ : Fin n) = j <;> simp [hi, hj]
            · intro m _ hm
              have : ¬ ((⟨0, by omega⟩ : Fin n) = i ∧ (⟨k + 1, by omega⟩ : Fin n) = m) :=
                fun h => hm h.right.symm
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, h2, zero_sub, neg_neg]
        rw [← hbr, LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top step) hprev
    intro hbot
    have hm := hsingle_mem (n - 2) (by omega)
    rw [hbot, LieSubmodule.mem_bot] at hm
    have h0 := congrFun (congrFun (congrArg Subtype.val hm) ⟨0, by omega⟩) ⟨n - 2 + 1, by omega⟩
    simp only [Matrix.single, Matrix.of_apply, ZeroMemClass.coe_zero, Matrix.zero_apply,
      and_self, ↓reduceIte] at h0
    exact one_ne_zero h0

/-- Conjugation `X ↦ P⁻¹ X P` as a Lie algebra equivalence on `n × n` matrices. -/
private def conjLieEquiv {K : Type u} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix (Fin n) (Fin n) K ≃ₗ⁅K⁆ Matrix (Fin n) (Fin n) K :=
  (P.val.lieConj ⟨(P⁻¹).val, congrArg Units.val (inv_mul_cancel P),
    congrArg Units.val (mul_inv_cancel P)⟩).symm

private lemma conjLieEquiv_apply {K : Type u} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    conjLieEquiv P X = (P⁻¹).val * X * P.val := by
  have hinv : P.val⁻¹ = (P⁻¹).val :=
    Matrix.inv_eq_left_inv (congrArg Units.val (inv_mul_cancel P))
  simp only [conjLieEquiv, Matrix.lieConj_symm_apply, hinv]

/-- Natural Lie module action of a matrix Lie subalgebra on `Fin n → K`. -/
private def MatVec (K : Type u) (n : ℕ) : Type u := Fin n → K

private instance instAddCommGroupMatVec (K : Type u) [Field K] (n : ℕ) :
    AddCommGroup (MatVec K n) :=
  inferInstanceAs (AddCommGroup (Fin n → K))

private instance instModuleMatVec (K : Type u) [Field K] (n : ℕ) :
    Module K (MatVec K n) :=
  inferInstanceAs (Module K (Fin n → K))

private instance instLieRingModuleMatSub {K : Type u} [Field K] {n : ℕ}
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) :
    LieRingModule L (MatVec K n) where
  bracket x v := x.val.mulVec v
  add_lie x y v := Matrix.add_mulVec x.val y.val v
  lie_add x v w := Matrix.mulVec_add x.val v w
  leibniz_lie x y v := by
    let x' : Matrix (Fin n) (Fin n) K := x.val
    let y' : Matrix (Fin n) (Fin n) K := y.val
    let v' : Fin n → K := v
    change x'.mulVec (y'.mulVec v') = (x' * y' - y' * x').mulVec v' + y'.mulVec (x'.mulVec v')
    simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    abel

private instance instLieModuleMatSub {K : Type u} [Field K] {n : ℕ}
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) :
    LieModule K L (MatVec K n) where
  smul_lie c x v := Matrix.smul_mulVec c x.val v
  lie_smul c x v := Matrix.mulVec_smul x.val c v

private lemma engel_common_zero_vec {K : Type u} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K))
    (hnil : ∀ X ∈ L, IsNilpotent X) :
    ∃ v : Fin n → K, v ≠ 0 ∧ ∀ X ∈ L, X.mulVec v = 0 := by
  have hnilM : LieModule.IsNilpotent L (MatVec K n) := by
    rw [LieModule.isNilpotent_iff_forall (R := K)]
    intro x
    refine ⟨n, ?_⟩
    change (Matrix.toLinAlgEquiv' x.val) ^ n = 0
    rw [← map_pow, isNilpotent_pow_card (hnil x.val x.property), map_zero]
  have hntM : Nontrivial (MatVec K n) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact inferInstanceAs (Nontrivial (Fin n → K))
  have hnt : Nontrivial (LieModule.maxTrivSubmodule K L (MatVec K n)) :=
    LieModule.nontrivial_max_triv_of_isNilpotent K L (MatVec K n)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule K L (MatVec K n))
  refine ⟨v, fun h => hv0 (Subtype.ext h), fun X hX => ?_⟩
  exact (LieModule.mem_maxTrivSubmodule K L (MatVec K n) v).mp hv ⟨X, hX⟩

private lemma conjMat_mul_blockLift {K : Type u} [Field K] {n : ℕ}
    (P₁ : Matrix.GeneralLinearGroup (Fin (n + 1)) K) (Q : Matrix.GeneralLinearGroup (Fin n) K)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    ((P₁ * blockLiftGL Q)⁻¹.val * X * (P₁ * blockLiftGL Q).val) =
      (blockLiftGL Q)⁻¹.val * (conjLieEquiv P₁ X) * (blockLiftGL Q).val := by
  have hinv : (P₁ * blockLiftGL Q)⁻¹.val = (blockLiftGL Q)⁻¹.val * (P₁⁻¹).val := by
    rw [mul_inv_rev]; rfl
  have hval : (P₁ * blockLiftGL Q).val = P₁.val * (blockLiftGL Q).val := rfl
  rw [hinv, hval, conjLieEquiv_apply]
  simp only [Matrix.mul_assoc]

private def submatrixSuccLieHom {K : Type u} [Field K] {n : ℕ}
    (L₁ : LieSubalgebra K (Matrix (Fin (n + 1)) (Fin (n + 1)) K))
    (hL₁ : ∀ Y ∈ L₁, ∀ i : Fin n, Y i.succ 0 = 0) :
    L₁ →ₗ⁅K⁆ Matrix (Fin n) (Fin n) K where
  toFun Y := Y.val.submatrix Fin.succ Fin.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {A B} := by
    change (A.val * B.val - B.val * A.val).submatrix Fin.succ Fin.succ =
      A.val.submatrix Fin.succ Fin.succ * B.val.submatrix Fin.succ Fin.succ -
        B.val.submatrix Fin.succ Fin.succ * A.val.submatrix Fin.succ Fin.succ
    rw [← submatrix_succ_mul_of_col0_zero (hL₁ A.val A.property),
      ← submatrix_succ_mul_of_col0_zero (hL₁ B.val B.property)]
    rfl

private lemma conjMat_mul_blockLift_eq_zero {K : Type u} [Field K] {n : ℕ}
    (P₁ : Matrix.GeneralLinearGroup (Fin (n + 1)) K) (Q : Matrix.GeneralLinearGroup (Fin n) K)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hcol0 : ∀ k : Fin n, conjLieEquiv P₁ X k.succ 0 = 0)
    {i j : Fin (n + 1)} (h00 : i = 0 → j = 0 → conjLieEquiv P₁ X 0 0 = 0)
    (h0j : ∀ j' : Fin n, i = 0 → j = j'.succ → False)
    (hsub : ∀ i' j' : Fin n, i = i'.succ → j = j'.succ →
      ((Q⁻¹).val * (conjLieEquiv P₁ X).submatrix Fin.succ Fin.succ * Q.val) i' j' = 0) :
    ((P₁ * blockLiftGL Q)⁻¹.val * X * (P₁ * blockLiftGL Q).val) i j = 0 := by
  rw [conjMat_mul_blockLift P₁ Q X]
  have hbl := blockLiftGL_conj_col0_and_sub Q (conjLieEquiv P₁ X)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact hbl.right.left (h00 rfl rfl)
    | succ j' => exact (h0j j' rfl rfl).elim
  | succ i' =>
    cases j using Fin.cases with
    | zero => exact hbl.left hcol0 i'
    | succ j' =>
      have hsub_eq := congrFun (congrFun hbl.right.right i') j'
      simp only [Matrix.submatrix_apply] at hsub_eq
      rw [hsub_eq]
      exact hsub i' j' rfl rfl

private lemma finrank_le_of_conjLieEquiv_mem {K : Type u} [Field K] {n : ℕ}
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K))
    (P : Matrix.GeneralLinearGroup (Fin n) K)
    (S : Submodule K (Matrix (Fin n) (Fin n) K))
    (hmem : ∀ X ∈ L, (P⁻¹).val * X * P.val ∈ S) :
    Module.finrank K L ≤ Module.finrank K S := by
  have hle : L.toSubmodule.map (conjLieEquiv P).toLinearEquiv.toLinearMap ≤ S := by
    rintro _ ⟨X, hX, rfl⟩
    change conjLieEquiv P X ∈ S
    rw [conjLieEquiv_apply]
    exact hmem X hX
  calc Module.finrank K L
      = Module.finrank K L.toSubmodule := rfl
    _ = Module.finrank K (L.toSubmodule.map (conjLieEquiv P).toLinearEquiv.toLinearMap) :=
        (LinearEquiv.finrank_map_eq (conjLieEquiv P).toLinearEquiv L.toSubmodule).symm
    _ ≤ Module.finrank K S := Submodule.finrank_mono hle

private lemma engel_exists_gl {K : Type u} [Field K] :
    ∀ {n : ℕ} (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)),
      (∀ X ∈ L, IsNilpotent X) →
      ∃ P : Matrix.GeneralLinearGroup (Fin n) K,
        ∀ X ∈ L, ∀ i j : Fin n, j ≤ i → ((P⁻¹).val * X * P.val) i j = 0
  | 0, _, _ => ⟨1, fun _ _ i => i.elim0⟩
  | n + 1, L, hnil => by
    obtain ⟨v, hv, hv_zero⟩ := engel_common_zero_vec (by omega) L hnil
    obtain ⟨P₁, hP₁⟩ := exists_gl_col0_eq hv
    let L₁ : LieSubalgebra K (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
      L.map (conjLieEquiv P₁).toLieHom
    have hL₁_col0 : ∀ Y ∈ L₁, ∀ i : Fin (n + 1), Y i 0 = 0 := by
      rintro _ ⟨X, hX, rfl⟩ i
      have hvec : ((P₁⁻¹).val * X * P₁.val).mulVec (Pi.single 0 1) = 0 := by
        rw [← Matrix.mulVec_mulVec, hP₁, ← Matrix.mulVec_mulVec, hv_zero X hX, Matrix.mulVec_zero]
      have hi := congrFun hvec i
      change (conjLieEquiv P₁ X) i 0 = 0
      rw [conjLieEquiv_apply]
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] using hi
    let subHom := submatrixSuccLieHom L₁ (fun Y hY i => hL₁_col0 Y hY i.succ)
    let L' : LieSubalgebra K (Matrix (Fin n) (Fin n) K) := subHom.range
    have hL'_nil : ∀ Z ∈ L', IsNilpotent Z := by
      rintro _ ⟨⟨_, ⟨X, hX, rfl⟩⟩, rfl⟩
      refine ⟨n + 1, ?_⟩
      have hXcol : ∀ i : Fin n, ((P₁⁻¹).val * X * P₁.val) i.succ 0 = 0 := fun i => by
        rw [← conjLieEquiv_apply P₁ X]
        exact hL₁_col0 (conjLieEquiv P₁ X) ⟨X, hX, rfl⟩ i.succ
      change ((conjLieEquiv P₁ X).submatrix Fin.succ Fin.succ) ^ (n + 1) = 0
      rw [conjLieEquiv_apply, ← submatrix_succ_pow_of_col0_zero hXcol, matPow_conj,
        isNilpotent_pow_card (hnil X hX), Matrix.mul_zero, Matrix.zero_mul]
      rfl
    obtain ⟨Q, hQ⟩ := engel_exists_gl L' hL'_nil
    refine ⟨P₁ * blockLiftGL Q, fun X hX i j hij => ?_⟩
    have hcol0 := hL₁_col0 (conjLieEquiv P₁ X) ⟨X, hX, rfl⟩
    exact conjMat_mul_blockLift_eq_zero P₁ Q X (fun k => hcol0 k.succ) (fun _ _ => hcol0 0)
      (fun j' hi hj => by subst hi hj; exact absurd (Fin.le_def.mp hij) (by simp))
      (fun i' j' hi hj => by
        subst hi hj
        exact hQ ((conjLieEquiv P₁ X).submatrix Fin.succ Fin.succ)
          ⟨⟨conjLieEquiv P₁ X, ⟨X, hX, rfl⟩⟩, rfl⟩ i' j' (Fin.succ_le_succ_iff.mp hij))

/-- **Engel's theorem (1890), matrix triangularization form:** every matrix Lie subalgebra of
nilpotent matrices over any field `K` admits a common zero vector (when `1 ≤ n`), simultaneous
strict upper-triangularization, dimension at most `n(n - 1)/2`, and nilpotency class at most
`n - 1`. -/
theorem engel_matrix_triangularization {K : Type u} [Field K] {n : ℕ}
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) (hnil : ∀ X ∈ L, IsNilpotent X) :
    (1 ≤ n → ∃ v : Fin n → K, v ≠ 0 ∧ ∀ X ∈ L, X.mulVec v = 0) ∧
    (∃ P : Matrix.GeneralLinearGroup (Fin n) K,
      ∀ X ∈ L, ∀ i j : Fin n, j ≤ i → ((P⁻¹).val * X * P.val) i j = 0) ∧
    Module.finrank K L ≤ n * (n - 1) / 2 ∧
    LieModule.lowerCentralSeries K L L (n - 1) = ⊥ := by
  obtain ⟨P, hP⟩ := engel_exists_gl L hnil
  refine ⟨fun hn => engel_common_zero_vec hn L hnil, ⟨P, hP⟩,
    (finrank_le_of_conjLieEquiv_mem L P (strictUpperTri K n).toSubmodule hP).trans_eq
      (finrank_strictUpperTri K n), ?_⟩
  · let φ : L →ₗ⁅K⁆ strictUpperTri K n :=
      { toFun := fun X => ⟨conjLieEquiv P X.val, fun i j hij => by
          rw [conjLieEquiv_apply]; exact hP X.val X.property i j hij⟩
        map_add' := fun X Y => Subtype.ext (map_add (conjLieEquiv P) X.val Y.val)
        map_smul' := fun c X => Subtype.ext (map_smul (conjLieEquiv P) c X.val)
        map_lie' := fun {X Y} => Subtype.ext ((conjLieEquiv P).map_lie X.val Y.val) }
    rw [eq_bot_iff]
    intro X hX
    rw [LieSubmodule.mem_bot]
    have hφX := LieIdeal.map_lowerCentralSeries_le (n - 1) (f := φ) (LieIdeal.mem_map hX)
    have h0 : (φ X).val = 0 := by
      ext i j
      cases n with
      | zero => exact i.elim0
      | succ m =>
        exact strictUpperTri_lowerCentral_vanish m hφX i j (by omega)
    exact Subtype.ext ((conjLieEquiv P).injective (h0.trans (map_zero _).symm))

/-! ### 2. S. Lie's (1876) theorem (`CharZero` + `IsAlgClosed`) vs. all-prime modular failure -/

/-- Upper-triangular `n × n` matrices over `K`. -/
private def upperTriSubmodule (K : Type u) [Field K] (n : ℕ) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {X | ∀ i j : Fin n, j < i → X i j = 0}
  add_mem' hx hy i j hij := by simp only [Matrix.add_apply, hx i j hij, hy i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hx i j hij := by simp only [Matrix.smul_apply, hx i j hij, smul_zero]

private lemma finrank_upperTri (K : Type u) [Field K] (n : ℕ) :
    Module.finrank K (upperTriSubmodule K n) = n * (n + 1) / 2 := by
  rw [finrank_matrix_support K (upperTriSubmodule K n) (fun i j => i ≤ j) (fun X => by
    constructor
    · intro h i j hij; exact h i j (not_le.mp hij)
    · intro h i j hij; exact h i j (not_le.mpr hij))]
  have hfilt : (Finset.univ.filter fun p : Fin n × Fin n =>
      @decide (p.fst ≤ p.snd) (Classical.propDecidable _)) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.fst ≤ p.snd) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  rw [hfilt]
  have hbi : (Finset.univ.filter fun p : Fin n × Fin n => p.fst ≤ p.snd) =
      (Finset.univ : Finset (Fin n)).biUnion fun j =>
        (Finset.univ.filter fun i : Fin n => i ≤ j).image fun i => (i, j) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨j, i, h, rfl, rfl⟩
    · rintro ⟨_, _, h, rfl, rfl⟩; exact h
  rw [hbi, Finset.card_biUnion]
  · have hsum_j : ∑ j : Fin n,
        ((Finset.univ.filter fun i : Fin n => i ≤ j).image fun i => (i, j)).card =
        ∑ j : Fin n, (j.val + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).left)]
      have heq : (Finset.univ.filter fun i : Fin n => i ≤ j).image Fin.val =
          Finset.range (j.val + 1) := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨i, hij, rfl⟩; exact Nat.lt_succ_of_le hij
        · intro hm; exact ⟨⟨m, by omega⟩, Nat.le_of_lt_succ hm, rfl⟩
      rw [← Finset.card_range (j.val + 1), ← heq,
        Finset.card_image_of_injective _ Fin.val_injective]
    rw [hsum_j, Fin.sum_univ_eq_sum_range (fun m => m + 1) n, Finset.sum_add_distrib,
      Finset.sum_range_id, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have h2 : n * (n - 1) / 2 + n = n * (n + 1) / 2 := by
      cases n with
      | zero => rfl
      | succ m =>
        have hev : Even (m * (m + 1)) := by
          rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨k * (k + k + 1), by ring⟩
          · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
        rcases hev with ⟨t, ht⟩
        have h1 : (m + 1) * m = 2 * t := by linarith
        have h2' : (m + 1) * (m + 2) = 2 * (t + m + 1) := by linarith
        simp only [Nat.add_sub_cancel]
        rw [h1, h2', Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
        omega
    exact h2
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).right.symm

private lemma lieBracket_mem_strictUpperTri_of_upperTri {K : Type u} [Field K] {n : ℕ}
    {X Y : Matrix (Fin n) (Fin n) K} (hX : X ∈ upperTriSubmodule K n)
    (hY : Y ∈ upperTriSubmodule K n) :
    ⁅X, Y⁆ ∈ strictUpperTri K n := by
  intro i j hij
  change (X * Y - Y * X) i j = 0
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · have h1 : ∑ m : Fin n, X j m * Y m j = X j j * Y j j := by
      rw [Finset.sum_eq_single j]
      · intro m _ hmj
        rcases lt_or_gt_of_ne hmj with hlt | hgt
        · rw [hX j m hlt, zero_mul]
        · rw [hY m j hgt, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h2 : ∑ m : Fin n, Y j m * X m j = Y j j * X j j := by
      rw [Finset.sum_eq_single j]
      · intro m _ hmj
        rcases lt_or_gt_of_ne hmj with hlt | hgt
        · rw [hY j m hlt, zero_mul]
        · rw [hX m j hgt, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [h1, h2, mul_comm, sub_self]
  · have h1 : ∑ m : Fin n, X i m * Y m j = 0 := Finset.sum_eq_zero fun m _ => by
      by_cases hm : m < i
      · rw [hX i m hm, zero_mul]
      · rw [hY m j (lt_of_lt_of_le hlt (not_lt.mp hm)), mul_zero]
    have h2 : ∑ m : Fin n, Y i m * X m j = 0 := Finset.sum_eq_zero fun m _ => by
      by_cases hm : m < i
      · rw [hY i m hm, zero_mul]
      · rw [hX m j (lt_of_lt_of_le hlt (not_lt.mp hm)), mul_zero]
    rw [h1, h2, sub_self]

private lemma lie_common_eigenvector {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    (hn : 1 ≤ n) (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) [LieAlgebra.IsSolvable L] :
    ∃ (v : Fin n → K) (wt : L →ₗ[K] K), v ≠ 0 ∧ ∀ X : L, X.val.mulVec v = wt X • v := by
  have hnt : Nontrivial (MatVec K n) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact inferInstanceAs (Nontrivial (Fin n → K))
  have hfin : Module.Finite K (MatVec K n) := inferInstanceAs (Module.Finite K (Fin n → K))
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K L (MatVec K n)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace (MatVec K n) χ)
  refine ⟨v, χ, fun h => hv0 (Subtype.ext h), fun X => ?_⟩
  exact (LieModule.mem_weightSpace (R := K) (L := L) (M := MatVec K n) (χ := χ) (m := v)).mp hv X

private lemma lie_exists_gl {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] :
    ∀ {n : ℕ} (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) [LieAlgebra.IsSolvable L],
      ∃ P : Matrix.GeneralLinearGroup (Fin n) K,
        ∀ X ∈ L, ∀ i j : Fin n, j < i → ((P⁻¹).val * X * P.val) i j = 0
  | 0, _, _ => ⟨1, fun _ _ i => i.elim0⟩
  | n + 1, L, _ => by
    obtain ⟨v, wt, hv, hv_eig⟩ := lie_common_eigenvector (by omega) L
    obtain ⟨P₁, hP₁⟩ := exists_gl_col0_eq hv
    let L₁ : LieSubalgebra K (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
      L.map (conjLieEquiv P₁).toLieHom
    have hL₁_col0 : ∀ Y ∈ L₁, ∀ i : Fin n, Y i.succ 0 = 0 := by
      rintro _ ⟨X, hX, rfl⟩ i
      have hvec : ((P₁⁻¹).val * X * P₁.val).mulVec (Pi.single 0 1) =
          wt ⟨X, hX⟩ • Pi.single 0 1 := by
        have hPinv : (P₁⁻¹).val.mulVec v = Pi.single 0 1 := by
          rw [← hP₁, Matrix.mulVec_mulVec,
            show (P₁⁻¹).val * P₁.val = 1 from congrArg Units.val (inv_mul_cancel P₁),
            Matrix.one_mulVec]
        rw [← Matrix.mulVec_mulVec, hP₁, ← Matrix.mulVec_mulVec, hv_eig ⟨X, hX⟩,
          Matrix.mulVec_smul, hPinv]
      have hi := congrFun hvec i.succ
      change (conjLieEquiv P₁ X) i.succ 0 = 0
      rw [conjLieEquiv_apply]
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_apply,
        Fin.succ_ne_zero, ↓reduceIte, smul_zero] using hi
    let subHom := submatrixSuccLieHom L₁ hL₁_col0
    let L' : LieSubalgebra K (Matrix (Fin n) (Fin n) K) := subHom.range
    let compHom : L →ₗ⁅K⁆ L' :=
      { toFun := fun X => ⟨subHom ⟨conjLieEquiv P₁ X.val, ⟨X.val, X.property, rfl⟩⟩,
          ⟨⟨conjLieEquiv P₁ X.val, ⟨X.val, X.property, rfl⟩⟩, rfl⟩⟩
        map_add' := fun X Y => Subtype.ext (by
          change ((conjLieEquiv P₁ (X.val + Y.val)).submatrix Fin.succ Fin.succ) = _
          rw [map_add]; rfl)
        map_smul' := fun c X => Subtype.ext (by
          change ((conjLieEquiv P₁ (c • X.val)).submatrix Fin.succ Fin.succ) = _
          rw [map_smul]; rfl)
        map_lie' := fun {X Y} => Subtype.ext (by
          have hbr := subHom.map_lie
            (x := ⟨conjLieEquiv P₁ X.val, ⟨X.val, X.property, rfl⟩⟩)
            (y := ⟨conjLieEquiv P₁ Y.val, ⟨Y.val, Y.property, rfl⟩⟩)
          have h1 : (⟨conjLieEquiv P₁ ⁅X, Y⁆.val, ⟨⁅X, Y⁆.val, ⁅X, Y⁆.property, rfl⟩⟩ : L₁) =
              ⁅(⟨conjLieEquiv P₁ X.val, ⟨X.val, X.property, rfl⟩⟩ : L₁),
                ⟨conjLieEquiv P₁ Y.val, ⟨Y.val, Y.property, rfl⟩⟩⁆ :=
            Subtype.ext ((conjLieEquiv P₁).map_lie X.val Y.val)
          change subHom ⟨conjLieEquiv P₁ ⁅X, Y⁆.val, _⟩ = _
          rw [h1, hbr]; rfl) }
    have hcomp_surj : Function.Surjective compHom := by
      rintro ⟨_, ⟨⟨_, ⟨X, hX, rfl⟩⟩, rfl⟩⟩
      exact ⟨⟨X, hX⟩, rfl⟩
    have : LieAlgebra.IsSolvable L' :=
      Function.Surjective.lieAlgebra_isSolvable (f := compHom) hcomp_surj
    obtain ⟨Q, hQ⟩ := lie_exists_gl L'
    refine ⟨P₁ * blockLiftGL Q, fun X hX i j hij => ?_⟩
    have hcol0 := hL₁_col0 (conjLieEquiv P₁ X) ⟨X, hX, rfl⟩
    exact conjMat_mul_blockLift_eq_zero P₁ Q X hcol0
      (fun hi hj => by subst hi hj; exact absurd hij (lt_irrefl 0))
      (fun j' hi hj => by subst hi hj; exact absurd (Fin.lt_def.mp hij) (by simp))
      (fun i' j' hi hj => by
        subst hi hj
        exact hQ ((conjLieEquiv P₁ X).submatrix Fin.succ Fin.succ)
          ⟨⟨conjLieEquiv P₁ X, ⟨X, hX, rfl⟩⟩, rfl⟩ i' j' (Fin.succ_lt_succ_iff.mp hij))

private lemma conjLieEquiv_mem_strictUpperTri_of_mem_derivedSeries_one
    {K : Type u} [Field K] {n : ℕ}
    {L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)}
    {P : Matrix.GeneralLinearGroup (Fin n) K}
    (hP : ∀ X ∈ L, ∀ i j : Fin n, j < i → ((P⁻¹).val * X * P.val) i j = 0)
    {Z : L} (hZ : Z ∈ LieAlgebra.derivedSeries K L 1) :
    conjLieEquiv P Z.val ∈ strictUpperTri K n := by
  have hbr_sut : ∀ A B : L, conjLieEquiv P ⁅A, B⁆.val ∈ strictUpperTri K n := fun A B => by
    change conjLieEquiv P ⁅A.val, B.val⁆ ∈ strictUpperTri K n
    rw [(conjLieEquiv P).map_lie]
    exact lieBracket_mem_strictUpperTri_of_upperTri
      (fun i j hij => by rw [conjLieEquiv_apply]; exact hP A.val A.property i j hij)
      (fun i j hij => by rw [conjLieEquiv_apply]; exact hP B.val B.property i j hij)
  let J : LieIdeal K L :=
    { carrier := {A : L | conjLieEquiv P A.val ∈ strictUpperTri K n}
      add_mem' := fun {A B} hA hB => by
        change conjLieEquiv P (A.val + B.val) ∈ strictUpperTri K n
        rw [map_add]; exact (strictUpperTri K n).add_mem hA hB
      zero_mem' := by
        change conjLieEquiv P 0 ∈ strictUpperTri K n
        rw [map_zero]; exact (strictUpperTri K n).zero_mem
      smul_mem' := fun c {A} hA => by
        change conjLieEquiv P (c • A.val) ∈ strictUpperTri K n
        rw [map_smul]; exact (strictUpperTri K n).smul_mem c hA
      lie_mem := fun {A B} _ => hbr_sut A B }
  have hle : LieAlgebra.derivedSeries K L 1 ≤ J := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.toSubmodule_le_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, rfl⟩
    exact hbr_sut a.val b.val
  exact hle hZ

/-- **Lie's theorem (1876):** over an algebraically closed field of characteristic zero, every
solvable matrix Lie subalgebra admits a common eigenvector (when `1 ≤ n`), simultaneous
upper-triangularization, dimension at most `n(n + 1)/2`, and nilpotent derived subalgebra. -/
theorem lie_solvable_triangularization {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) [LieAlgebra.IsSolvable L] :
    (1 ≤ n → ∃ (v : Fin n → K) (wt : L →ₗ[K] K),
      v ≠ 0 ∧ ∀ X : L, X.val.mulVec v = wt X • v) ∧
    (∃ P : Matrix.GeneralLinearGroup (Fin n) K,
      ∀ X ∈ L, ∀ i j : Fin n, j < i → ((P⁻¹).val * X * P.val) i j = 0) ∧
    Module.finrank K L ≤ n * (n + 1) / 2 ∧
    ∀ Z ∈ LieAlgebra.derivedSeries K L 1, Z.val ^ n = 0 := by
  obtain ⟨P, hP⟩ := lie_exists_gl L
  refine ⟨fun hn => lie_common_eigenvector hn L, ⟨P, hP⟩,
    (finrank_le_of_conjLieEquiv_mem L P (upperTriSubmodule K n) hP).trans_eq
      (finrank_upperTri K n), ?_⟩
  · intro Z hZ
    have hZ_conj : conjLieEquiv P Z.val ∈ strictUpperTri K n :=
      conjLieEquiv_mem_strictUpperTri_of_mem_derivedSeries_one hP hZ
    have hpow : (conjLieEquiv P Z.val) ^ n = 0 := strictUpperTri_pow_eq_zero hZ_conj
    rw [conjLieEquiv_apply, matPow_conj] at hpow
    have h := congrArg (fun M => P.val * M * (P⁻¹).val) hpow
    have h1 : P.val * (P⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel P)
    have h2 : P.val * ((P⁻¹).val * Z.val ^ n * P.val) * (P⁻¹).val = Z.val ^ n := by
      calc P.val * ((P⁻¹).val * Z.val ^ n * P.val) * (P⁻¹).val
          = (P.val * (P⁻¹).val) * Z.val ^ n * (P.val * (P⁻¹).val) := by simp only [Matrix.mul_assoc]
        _ = Z.val ^ n := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    rw [h2, Matrix.mul_zero, Matrix.zero_mul] at h
    exact h

/-- Cyclic shift matrix `(i, (i + 1) mod p)` over `K` of size `p × p`. -/
@[expose] def modularShiftMat (K : Type u) [Field K] (p : ℕ) : Matrix (Fin p) (Fin p) K :=
  fun i j => if (i.val + 1) % p = j.val then 1 else 0

/-- Diagonal coordinate matrix `diag(0, 1, ..., p - 1)` over `K` of size `p × p`. -/
@[expose] def modularDiagMat (K : Type u) [Field K] (p : ℕ) : Matrix (Fin p) (Fin p) K :=
  fun i j => if i = j then (i.val : K) else 0

/-- Truncated derivation matrix `D(e_j) = j · e_{j - 1}` over `K` of size `p × p`. -/
@[expose] def modularDerivMat (K : Type u) [Field K] (p : ℕ) : Matrix (Fin p) (Fin p) K :=
  fun i j => if i.val + 1 = j.val then (j.val : K) else 0

/-- Truncated multiplication matrix `M(e_j) = e_{j + 1}` over `K` of size `p × p`. -/
@[expose] def modularMulMat (K : Type u) [Field K] (p : ℕ) : Matrix (Fin p) (Fin p) K :=
  fun i j => if j.val + 1 = i.val then 1 else 0

private lemma lieSpan_eq_mk_span {K : Type u} [Field K] {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) K)}
    (hclosed : ∀ ⦃X Y : Matrix (Fin n) (Fin n) K⦄,
      X ∈ Submodule.span K S → Y ∈ Submodule.span K S → ⁅X, Y⁆ ∈ Submodule.span K S) :
    (LieSubalgebra.lieSpan K (Matrix (Fin n) (Fin n) K) S).toSubmodule = Submodule.span K S := by
  let L : LieSubalgebra K (Matrix (Fin n) (Fin n) K) :=
    { toSubmodule := Submodule.span K S
      lie_mem' := fun {X Y} hX hY => hclosed hX hY }
  have heq : LieSubalgebra.lieSpan K (Matrix (Fin n) (Fin n) K) S = L :=
    le_antisymm (LieSubalgebra.lieSpan_le.mpr fun X hX => Submodule.subset_span hX)
      (fun X hX => (Submodule.span_le.mpr (fun Y hY => LieSubalgebra.subset_lieSpan hY)) hX)
  exact congrArg LieSubalgebra.toSubmodule heq

private lemma lie_mem_of_mem_span {K : Type*} {L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {s t : Set L} {U : Submodule K L}
    (hst : ∀ a ∈ s, ∀ b ∈ t, ⁅a, b⁆ ∈ U)
    {x y : L} (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K t) :
    ⁅x, y⁆ ∈ U := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro a ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro b hb; exact hst a ha b hb
    · rw [lie_zero]; exact zero_mem U
    · intro b₁ b₂ _ _ h₁ h₂; rw [lie_add]; exact add_mem h₁ h₂
    · intro c b _ hb; rw [lie_smul]; exact U.smul_mem c hb
  · rw [zero_lie]; exact zero_mem U
  · intro a₁ a₂ _ _ h₁ h₂; rw [add_lie]; exact add_mem h₁ h₂
  · intro c a _ ha; rw [smul_lie]; exact U.smul_mem c ha

private lemma lieIdeal_bracket_eq_bot {K : Type*} {L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {I J : LieIdeal K L} (h : ∀ a ∈ I, ∀ b ∈ J, ⁅a, b⁆ = 0) :
    ⁅I, J⁆ = ⊥ := by
  rw [← LieSubmodule.toSubmodule_eq_bot, LieSubmodule.lieIdeal_oper_eq_linear_span, eq_bot_iff]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, b, rfl⟩
  exact (Submodule.mem_bot K).mpr (h a.val a.property b.val b.property)

private lemma modular_two_dim_counterexample {p : ℕ} (hp : p.Prime)
    (K : Type u) [Field K] [CharP K p] :
    let L₂ := LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
      {modularShiftMat K p, modularDiagMat K p}
    Module.finrank K L₂ = 2 ∧ LieAlgebra.derivedSeries K L₂ 2 = ⊥ ∧
      (¬ ∃ v : Fin p → K, v ≠ 0 ∧ ∀ X ∈ L₂, ∃ c : K, X.mulVec v = c • v) ∧
      ∃ Z ∈ LieAlgebra.derivedSeries K L₂ 1, Z.val ^ p ≠ 0 := by
  have hp2 : 2 ≤ p := hp.two_le
  let P := modularShiftMat K p
  let Q := modularDiagMat K p
  let S₂ : Submodule K (Matrix (Fin p) (Fin p) K) := Submodule.span K ({P, Q} : Set _)
  let L₂ := LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K) ({P, Q} : Set _)
  have hPQ : ⁅P, Q⁆ = P := by
    ext i j
    change (P * Q - Q * P) i j = P i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, P, Q, modularShiftMat, modularDiagMat]
    rw [Finset.sum_eq_single j (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single i (fun _ _ h => by simp [h.symm])
        (fun h => absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, ite_mul, mul_ite, one_mul, mul_one, mul_zero, zero_mul]
    split_ifs with h
    · have hj_cast : (j.val : K) = (i.val : K) + 1 := by
        rw [← h]
        have hdiv := Nat.div_add_mod (i.val + 1) p
        have hcast := congrArg (fun m : ℕ => (m : K)) hdiv
        simp only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul, zero_add,
          Nat.cast_one] at hcast
        exact hcast
      rw [hj_cast]; ring
    · simp
  have hQP : ⁅Q, P⁆ = -P := by rw [← lie_skew, hPQ]
  have hbr_in_P : ∀ ⦃X Y : Matrix (Fin p) (Fin p) K⦄, X ∈ S₂ → Y ∈ S₂ →
      ⁅X, Y⁆ ∈ Submodule.span K ({P} : Set _) := by
    intro X Y hX hY
    refine lie_mem_of_mem_span ?_ hX hY
    rintro A (rfl | rfl) B (rfl | rfl)
    · rw [lie_self]; exact zero_mem _
    · rw [hPQ]; exact Submodule.subset_span rfl
    · rw [hQP]; exact neg_mem (Submodule.subset_span rfl)
    · rw [lie_self]; exact zero_mem _
  have hL₂_eq : L₂.toSubmodule = S₂ :=
    lieSpan_eq_mk_span fun X Y hX hY =>
      Submodule.span_mono (Set.singleton_subset_iff.mpr (Or.inl rfl)) (hbr_in_P hX hY)
  have hfin2 : Module.finrank K L₂ = 2 := by
    change Module.finrank K L₂.toSubmodule = 2
    rw [hL₂_eq]
    let f : Fin 2 → Matrix (Fin p) (Fin p) K := ![P, Q]
    have hli : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h01 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨1, by omega⟩
      have h11 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
      simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul, f, Matrix.cons_val_zero, Matrix.cons_val_one, P, Q, modularShiftMat,
        modularDiagMat] at h01 h11
      have hm01 : (0 + 1) % p = 1 := Nat.mod_eq_of_lt (by omega)
      have hne01 : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ := by intro h; cases h
      have hne11 : (1 + 1) % p ≠ 1 := by
        intro h
        by_cases hp2' : p = 2
        · subst hp2'; simp at h
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      simp only [hm01, hne01, hne11, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
        Nat.cast_one] at h01 h11
      intro i
      fin_cases i
      · exact h01
      · exact h11
    have hspan : Submodule.span K (Set.range f) = S₂ := by
      congr 1; ext X; simp only [f, Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
        Set.mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_one]; tauto
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hder1_le : ∀ Z : L₂, Z ∈ LieAlgebra.derivedSeries K L₂ 1 →
      Z.val ∈ Submodule.span K ({P} : Set _) := by
    intro Z hZ
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span] at hZ
    refine Submodule.span_induction (p := fun A _ => A.val ∈ Submodule.span K ({P} : Set _))
      ?_ ?_ ?_ ?_ hZ
    · rintro _ ⟨A, B, rfl⟩
      exact hbr_in_P (hL₂_eq ▸ A.val.property) (hL₂_eq ▸ B.val.property)
    · exact zero_mem _
    · intro A B _ _ hA hB; exact add_mem hA hB
    · intro c A _ hA; exact Submodule.smul_mem _ c hA
  have hder2 : LieAlgebra.derivedSeries K L₂ 2 = ⊥ := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def]
    refine lieIdeal_bracket_eq_bot fun A hA B hB => ?_
    rcases Submodule.mem_span_singleton.mp (hder1_le A hA) with ⟨a, ha⟩
    rcases Submodule.mem_span_singleton.mp (hder1_le B hB) with ⟨b, hb⟩
    apply Subtype.ext
    change ⁅A.val, B.val⁆ = 0
    rw [← ha, ← hb, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
  have hP_mem : P ∈ L₂ := LieSubalgebra.subset_lieSpan (Or.inl rfl)
  have hQ_mem : Q ∈ L₂ := LieSubalgebra.subset_lieSpan (Or.inr rfl)
  have hno_eig : ¬ ∃ v : Fin p → K, v ≠ 0 ∧ ∀ X ∈ L₂, ∃ c : K, X.mulVec v = c • v := by
    rintro ⟨v, hv, heig⟩
    obtain ⟨cP, hcP⟩ := heig P hP_mem
    obtain ⟨cQ, hcQ⟩ := heig Q hQ_mem
    have hex : ∃ i₀ : Fin p, v i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hcQ_eq : cQ = (i₀.val : K) := by
      have hq := congrFun hcQ i₀
      simp only [Matrix.mulVec, dotProduct, Q, modularDiagMat, Pi.smul_apply, smul_eq_mul,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hq
      exact mul_right_cancel₀ hi₀ hq.symm
    have hother : ∀ j : Fin p, j ≠ i₀ → v j = 0 := by
      intro j hj
      have hq := congrFun hcQ j
      simp only [Matrix.mulVec, dotProduct, Q, modularDiagMat, Pi.smul_apply, smul_eq_mul,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hcQ_eq] at hq
      have hne : (j.val : K) - (i₀.val : K) ≠ 0 := by
        intro heq
        have hcast : (j.val : K) = (i₀.val : K) := sub_eq_zero.mp heq
        have hlt_ne : ∀ a b : Fin p, a.val < b.val → (a.val : K) ≠ (b.val : K) := by
          intro a b hab hEq
          have hsub : ((b.val - a.val : ℕ) : K) = 0 := by
            rw [Nat.cast_sub (le_of_lt hab), hEq, sub_self]
          have hle :=
            Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff K p (b.val - a.val)).mp hsub)
          omega
        rcases lt_or_gt_of_ne (fun h => hj (Fin.ext h)) with hlt | hgt
        · exact hlt_ne j i₀ hlt hcast
        · exact hlt_ne i₀ j hgt hcast.symm
      have hmul : ((j.val : K) - (i₀.val : K)) * v j = 0 := by
        rw [sub_mul, hq, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left hne
    have hP_apply : ∀ i : Fin p, (P.mulVec v) i = v ⟨(i.val + 1) % p, Nat.mod_lt _ (by omega)⟩ := by
      intro i
      simp only [Matrix.mulVec, dotProduct, P, modularShiftMat, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single ⟨(i.val + 1) % p, Nat.mod_lt _ (by omega)⟩]
      · simp
      · intro j _ hj
        exact ite_eq_right fun h => hj (Fin.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcP0 : cP = 0 := by
      have h1 := congrFun hcP i₀
      rw [hP_apply i₀, Pi.smul_apply, smul_eq_mul] at h1
      have hne : (⟨(i₀.val + 1) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) ≠ i₀ := by
        intro h
        have hval := congrArg Fin.val h
        dsimp only at hval
        by_cases hlast : i₀.val + 1 < p
        · rw [Nat.mod_eq_of_lt hlast] at hval; omega
        · have : i₀.val + 1 = p := by omega
          rw [this, Nat.mod_self] at hval; omega
      rw [hother _ hne] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right hi₀
    let prev : Fin p := ⟨(i₀.val + p - 1) % p, Nat.mod_lt _ (by omega)⟩
    have hprev_succ : (prev.val + 1) % p = i₀.val := by
      dsimp only [prev]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i₀.val + p - 1 + 1 = i₀.val + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i₀.isLt]
    have h2 := congrFun hcP prev
    rw [hP_apply prev, hcP0, zero_smul, Pi.zero_apply] at h2
    have hidx : (⟨(prev.val + 1) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = i₀ :=
      Fin.ext hprev_succ
    rw [hidx] at h2
    exact hi₀ h2
  have hP_pow : ∀ k : ℕ, ∀ i j : Fin p,
      (P ^ k) i j = if (i.val + k) % p = j.val then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply, add_zero, Nat.mod_eq_of_lt i.isLt]
      by_cases h : i = j
      · subst h; simp
      · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
        simp [h, hne]
    | succ k ih =>
      intro i j
      rw [pow_succ', Matrix.mul_apply]
      let m₀ : Fin p := ⟨(i.val + 1) % p, Nat.mod_lt _ (by omega)⟩
      rw [Finset.sum_eq_single m₀]
      · simp only [P, modularShiftMat, m₀, ↓reduceIte, one_mul, ih]
        congr 1
        have hmod : ((i.val + 1) % p + k) % p = (i.val + (k + 1)) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]
        simp only [hmod]
      · intro m _ hm
        have hne : (i.val + 1) % p ≠ m.val := fun h => hm (Fin.ext h.symm)
        simp [P, modularShiftMat, hne]
      · intro h; exact absurd (Finset.mem_univ m₀) h
  have hP_nonnil : P ^ p ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
    rw [hP_pow p ⟨0, by omega⟩ ⟨0, by omega⟩] at h00
    simp only [zero_add, Nat.mod_self, ↓reduceIte, Matrix.zero_apply] at h00
    exact one_ne_zero h00
  have hP_der1 : (⟨P, hP_mem⟩ : L₂) ∈ LieAlgebra.derivedSeries K L₂ 1 := by
    have hbr : ⁅(⟨P, hP_mem⟩ : L₂), (⟨Q, hQ_mem⟩ : L₂)⁆ = (⟨P, hP_mem⟩ : L₂) := Subtype.ext hPQ
    rw [← hbr, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  exact ⟨hfin2, hder2, hno_eig, ⟨P, hP_mem⟩, hP_der1, hP_nonnil⟩

/-- **All-prime modular failure of Lie's theorem:** over every field `K` of prime characteristic `p`
(including algebraically closed fields such as `AlgebraicClosure (ZMod p)`), both a `2`-dimensional
solvable matrix Lie subalgebra (with non-nilpotent commutator) and a `3`-dimensional step-`2`
nilpotent matrix Lie subalgebra lack a common eigenvector. -/
theorem lie_theorem_fails_every_prime_char {p : ℕ} (hp : p.Prime)
    (K : Type u) [Field K] [CharP K p] :
    let L₂ := LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
      {modularShiftMat K p, modularDiagMat K p}
    let L₃ := LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
      {modularDerivMat K p, modularMulMat K p, 1}
    (Module.finrank K L₂ = 2 ∧ LieAlgebra.derivedSeries K L₂ 2 = ⊥ ∧
      (¬ ∃ v : Fin p → K, v ≠ 0 ∧ ∀ X ∈ L₂, ∃ c : K, X.mulVec v = c • v) ∧
      ∃ Z ∈ LieAlgebra.derivedSeries K L₂ 1, Z.val ^ p ≠ 0) ∧
    (Module.finrank K L₃ = 3 ∧ LieModule.lowerCentralSeries K L₃ L₃ 2 = ⊥ ∧
      ¬ ∃ v : Fin p → K, v ≠ 0 ∧ ∀ X ∈ L₃, ∃ c : K, X.mulVec v = c • v) := by
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨modular_two_dim_counterexample hp K, ?_⟩
  · let D := modularDerivMat K p
    let M := modularMulMat K p
    let S₃ : Submodule K (Matrix (Fin p) (Fin p) K) :=
      Submodule.span K ({D, M, (1 : Matrix (Fin p) (Fin p) K)} : Set _)
    let L₃ := LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
      ({D, M, (1 : Matrix (Fin p) (Fin p) K)} : Set _)
    have hDM : ⁅D, M⁆ = 1 := by
      ext i j
      change (D * M - M * D) i j = (1 : Matrix (Fin p) (Fin p) K) i j
      simp only [Matrix.sub_apply, Matrix.mul_apply, D, M, modularDerivMat,
        modularMulMat, Matrix.one_apply]
      have h1 : ∑ m : Fin p,
          (if i.val + 1 = m.val then (m.val : K) else 0) *
            (if j.val + 1 = m.val then (1 : K) else 0) =
          if i = j ∧ i.val + 1 < p then ((i.val + 1 : ℕ) : K) else 0 := by
        by_cases h : i = j ∧ i.val + 1 < p
        · rcases h with ⟨rfl, hlt⟩
          rw [ite_eq_left ⟨rfl, hlt⟩]
          rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
          · simp
          · intro m _ hm
            have hne : i.val + 1 ≠ m.val := fun heq => hm (Fin.ext heq.symm)
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [ite_eq_right h]
          refine Finset.sum_eq_zero fun m _ => ?_
          split_ifs with h1' h2'
          · exact absurd ⟨Fin.ext (by omega), by omega⟩ h
          · simp
          · simp
          · simp
      have h2 : ∑ m : Fin p,
          (if m.val + 1 = i.val then (1 : K) else 0) *
            (if m.val + 1 = j.val then (j.val : K) else 0) =
          if i = j ∧ 0 < i.val then (i.val : K) else 0 := by
        by_cases h : i = j ∧ 0 < i.val
        · rcases h with ⟨rfl, hpos⟩
          rw [ite_eq_left ⟨rfl, hpos⟩]
          rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · simp [Nat.sub_add_cancel hpos]
          · intro m _ hm
            have hne : m.val + 1 ≠ i.val := fun heq => hm (Fin.ext (by dsimp only; omega))
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [ite_eq_right h]
          refine Finset.sum_eq_zero fun m _ => ?_
          split_ifs with h1' h2'
          · exact absurd ⟨Fin.ext (by omega), by omega⟩ h
          · simp
          · simp
          · simp
      rw [h1, h2]
      by_cases hij : i = j
      · subst hij
        simp only [true_and, ↓reduceIte]
        by_cases h0 : 0 < i.val
        · by_cases hlt : i.val + 1 < p
          · simp only [hlt, h0, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
          · have hip : i.val + 1 = p := by omega
            simp only [hlt, h0, ↓reduceIte, zero_sub]
            have hcast : (i.val : K) + 1 = 0 := by
              rw [← Nat.cast_one, ← Nat.cast_add, hip, CharP.cast_eq_zero K p]
            exact eq_of_sub_eq_zero (by linear_combination -hcast)
        · have hi0 : i.val = 0 := by omega
          have h1lt : 1 < p := by omega
          simp [hi0, h1lt]
      · simp [hij]
    have hMD : ⁅M, D⁆ = -1 := by rw [← lie_skew, hDM]
    have h1L : ∀ X : Matrix (Fin p) (Fin p) K, ⁅(1 : Matrix (Fin p) (Fin p) K), X⁆ = 0 :=
      fun X => by change 1 * X - X * 1 = 0; rw [Matrix.one_mul, Matrix.mul_one, sub_self]
    have hR1 : ∀ X : Matrix (Fin p) (Fin p) K, ⁅X, (1 : Matrix (Fin p) (Fin p) K)⁆ = 0 :=
      fun X => by change X * 1 - 1 * X = 0; rw [Matrix.mul_one, Matrix.one_mul, sub_self]
    have hbr_mem : ∀ ⦃X Y : Matrix (Fin p) (Fin p) K⦄, X ∈ S₃ → Y ∈ S₃ →
        ⁅X, Y⁆ ∈ Submodule.span K ({(1 : Matrix (Fin p) (Fin p) K)} : Set _) := by
      intro X Y hX hY
      refine lie_mem_of_mem_span ?_ hX hY
      rintro A (rfl | rfl | rfl) B (rfl | rfl | rfl)
      · rw [lie_self]; exact zero_mem _
      · rw [hDM]; exact Submodule.subset_span rfl
      · rw [hR1]; exact zero_mem _
      · rw [hMD]; exact neg_mem (Submodule.subset_span rfl)
      · rw [lie_self]; exact zero_mem _
      · rw [hR1]; exact zero_mem _
      · rw [h1L]; exact zero_mem _
      · rw [h1L]; exact zero_mem _
      · rw [h1L]; exact zero_mem _
    have hL₃_eq : L₃.toSubmodule = S₃ :=
      lieSpan_eq_mk_span fun X Y hX hY =>
        Submodule.span_mono (by intro Z hZ; exact Or.inr (Or.inr hZ)) (hbr_mem hX hY)
    have hfin3 : Module.finrank K L₃ = 3 := by
      change Module.finrank K L₃.toSubmodule = 3
      rw [hL₃_eq]
      let f : Fin 3 → Matrix (Fin p) (Fin p) K := ![D, M, 1]
      have hf0 : f 0 = D := rfl
      have hf1 : f 1 = M := rfl
      have hf2 : f 2 = 1 := rfl
      have hli : LinearIndependent K f := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h01 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨1, by omega⟩
        have h10 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨0, by omega⟩
        have h00 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
        simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul, hf0, hf1, hf2, D, M, modularDerivMat, modularMulMat,
          Matrix.one_apply] at h01 h10 h00
        have hne01 : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ := by intro h; cases h
        have hne10 : (⟨1, by omega⟩ : Fin p) ≠ ⟨0, by omega⟩ := hne01.symm
        simp only [hne01, hne10, Nat.succ_ne_zero, ↓reduceIte, mul_one, mul_zero, add_zero,
          zero_add, Nat.cast_one] at h01 h10 h00
        intro i
        fin_cases i
        · exact h01
        · exact h10
        · exact h00
      have hspan : Submodule.span K (Set.range f) = S₃ := by
        congr 1
        ext X
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact Or.inl hf0.symm
          · exact Or.inr (Or.inl hf1.symm)
          · exact Or.inr (Or.inr hf2.symm)
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, hf0⟩
          · exact ⟨1, hf1⟩
          · exact ⟨2, hf2⟩
      rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
    have hlcs1 : ∀ Z : L₃, Z ∈ LieModule.lowerCentralSeries K L₃ L₃ 1 →
        Z.val ∈ Submodule.span K ({(1 : Matrix (Fin p) (Fin p) K)} : Set _) := by
      intro Z hZ
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
        ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span] at hZ
      refine Submodule.span_induction
        (p := fun A _ => A.val ∈ Submodule.span K ({(1 : Matrix (Fin p) (Fin p) K)} : Set _))
        ?_ ?_ ?_ ?_ hZ
      · rintro _ ⟨A, B, rfl⟩
        exact hbr_mem (hL₃_eq ▸ A.val.property) (hL₃_eq ▸ B.val.property)
      · exact zero_mem _
      · intro A B _ _ hA hB; exact add_mem hA hB
      · intro c A _ hA; exact Submodule.smul_mem _ c hA
    have hlcs2 : LieModule.lowerCentralSeries K L₃ L₃ 2 = ⊥ := by
      rw [LieModule.lowerCentralSeries_succ]
      refine lieIdeal_bracket_eq_bot fun A _ B hB => ?_
      rcases Submodule.mem_span_singleton.mp (hlcs1 B hB) with ⟨c, hc⟩
      apply Subtype.ext
      change ⁅A.val, B.val⁆ = 0
      rw [← hc, lie_smul, hR1, smul_zero]
    have hno_eig3 : ¬ ∃ v : Fin p → K, v ≠ 0 ∧ ∀ X ∈ L₃, ∃ c : K, X.mulVec v = c • v := by
      rintro ⟨v, hv, heig⟩
      obtain ⟨cD, hcD⟩ := heig D (LieSubalgebra.subset_lieSpan (Or.inl rfl))
      obtain ⟨cM, hcM⟩ := heig M (LieSubalgebra.subset_lieSpan (Or.inr (Or.inl rfl)))
      have h1v : v = 0 := by
        calc v = (1 : Matrix (Fin p) (Fin p) K).mulVec v := (Matrix.one_mulVec v).symm
          _ = ⁅D, M⁆.mulVec v := by rw [hDM]
          _ = D.mulVec (M.mulVec v) - M.mulVec (D.mulVec v) := by
                change (D * M - M * D).mulVec v = _
                simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
          _ = (cM * cD - cD * cM) • v := by
                rw [hcM, hcD, Matrix.mulVec_smul, Matrix.mulVec_smul, hcD, hcM, smul_smul,
                  smul_smul, sub_smul]
          _ = 0 := by rw [mul_comm cM cD, sub_self, zero_smul]
      exact hv h1v
    exact ⟨hfin3, hlcs2, hno_eig3⟩

/-! ### 3. É. Cartan's (1894) trace solvability and Killing-form criteria -/

private lemma lieBracket_mapRingHom {K K' : Type*} [Field K] [Field K'] {n : ℕ}
    (φ : K →+* K') (X Y : Matrix (Fin n) (Fin n) K) :
    ⁅X, Y⁆.map φ = ⁅X.map φ, Y.map φ⁆ := by
  ext i j
  change ((X * Y - Y * X).map φ) i j = (X.map φ * Y.map φ - Y.map φ * X.map φ) i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul]

private lemma derivedSeries_succ_map_incl {K : Type*} {M : Type*} [Field K] [LieRing M]
    [LieAlgebra K M] (L : LieSubalgebra K M) (k : ℕ) :
    (LieAlgebra.derivedSeries K L (k + 1)).toSubmodule.map L.incl.toLinearMap =
      Submodule.span K {Z | ∃ A ∈ (LieAlgebra.derivedSeries K L k).toSubmodule.map
        L.incl.toLinearMap,
        ∃ B ∈ (LieAlgebra.derivedSeries K L k).toSubmodule.map L.incl.toLinearMap,
        Z = ⁅A, B⁆} := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def, LieSubmodule.lieIdeal_oper_eq_linear_span,
    Submodule.map_span]
  congr 1; ext Z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
    exact ⟨a.val.val, ⟨a.val, a.property, rfl⟩, b.val.val, ⟨b.val, b.property, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨⁅a, b⁆, ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩, rfl⟩

private lemma isSolvable_of_derivedSeries_map_incl {K : Type*} {M : Type*} [Field K]
    [LieRing M] [LieAlgebra K M] (L : LieSubalgebra K M)
    (hsolv : LieAlgebra.IsSolvable ((LieAlgebra.derivedSeries K L 1).toLieSubalgebra.map L.incl)) :
    LieAlgebra.IsSolvable L := by
  let e : LieAlgebra.derivedSeries K L 1 →ₗ⁅K⁆
      ((LieAlgebra.derivedSeries K L 1).toLieSubalgebra.map L.incl) :=
    { toFun := fun z => ⟨z.val.val, ⟨z.val, z.property, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  obtain ⟨k, hk⟩ := hsolv.solvable K
  have hL1 : LieAlgebra.derivedSeries K (LieAlgebra.derivedSeries K L 1) k = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [LieSubmodule.mem_bot]
    have hmem := LieIdeal.derivedSeries_map_le (f := e) k (LieIdeal.mem_map hz)
    rw [hk, LieSubmodule.mem_bot] at hmem
    have hval : (e z).val = 0 := congrArg Subtype.val hmem
    exact Subtype.ext (Subtype.ext hval)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hL1
  refine (LieAlgebra.isSolvable_iff K L).mpr ⟨1 + k, ?_⟩
  rwa [LieAlgebra.derivedSeries_def, add_comm 1 k, LieAlgebra.derivedSeriesOfIdeal_add]

/-- **Cartan's trace criterion for solvability (1894, `iff`):** a matrix Lie subalgebra `L` over a
characteristic-zero field `K` is solvable iff `Tr(X * Y) = 0` for all `X ∈ L` and `Y ∈ [L, L]`. -/
theorem cartan_matrix_solvable_iff_trace_eq_zero {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) :
    LieAlgebra.IsSolvable L ↔
      ∀ X : L, ∀ Y ∈ LieAlgebra.derivedSeries K L 1, (X.val * Y.val).trace = 0 := by
  constructor
  · intro hsolv X Y hY
    let Kbar := AlgebraicClosure K
    let ι : K →+* Kbar := algebraMap K Kbar
    let liftM : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) Kbar := fun A => A.map ι
    have hlift0 : liftM 0 = 0 := by ext i j; simp [liftM]
    have hlift_add : ∀ A B, liftM (A + B) = liftM A + liftM B := fun A B => by
      ext i j; simp [liftM]
    have hlift_smul : ∀ (c : K) A, liftM (c • A) = ι c • liftM A := fun c A => by
      ext i j; simp [liftM]
    let Sbar : Submodule Kbar (Matrix (Fin n) (Fin n) Kbar) :=
      Submodule.span Kbar (liftM '' (L.toSubmodule : Set _))
    have hbr_span : ∀ (S T : Submodule K (Matrix (Fin n) (Fin n) K)),
        Submodule.span Kbar
          {Z | ∃ A ∈ Submodule.span Kbar (liftM '' S),
               ∃ B ∈ Submodule.span Kbar (liftM '' T), Z = ⁅A, B⁆} =
        Submodule.span Kbar (liftM ''
          (Submodule.span K {Z | ∃ A ∈ S, ∃ B ∈ T, Z = ⁅A, B⁆} : Set _)) := by
      intro S T
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨A, hA, B, hB, rfl⟩
        refine lie_mem_of_mem_span ?_ hA hB
        rintro _ ⟨A₀, hA₀, rfl⟩ _ ⟨B₀, hB₀, rfl⟩
        rw [← lieBracket_mapRingHom ι A₀ B₀]
        exact Submodule.subset_span ⟨⁅A₀, B₀⁆,
          Submodule.subset_span ⟨A₀, hA₀, B₀, hB₀, rfl⟩, rfl⟩
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨Z, hZ, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
        · rintro _ ⟨A, hA, B, hB, rfl⟩
          change ⁅A, B⁆.map ι ∈ _
          rw [lieBracket_mapRingHom]
          exact Submodule.subset_span ⟨liftM A, Submodule.subset_span ⟨A, hA, rfl⟩,
            liftM B, Submodule.subset_span ⟨B, hB, rfl⟩, rfl⟩
        · rw [hlift0]; exact zero_mem _
        · intro Z₁ Z₂ _ _ h₁ h₂; rw [hlift_add]; exact add_mem h₁ h₂
        · intro c Z₁ _ h₁; rw [hlift_smul]; exact Submodule.smul_mem _ (ι c) h₁
    let Lbar : LieSubalgebra Kbar (Matrix (Fin n) (Fin n) Kbar) :=
      { toSubmodule := Sbar
        lie_mem' := fun {A B} hA hB => by
          have hmem : ⁅A, B⁆ ∈ Submodule.span Kbar
              {Z | ∃ A ∈ Sbar, ∃ B ∈ Sbar, Z = ⁅A, B⁆} :=
            Submodule.subset_span ⟨A, hA, B, hB, rfl⟩
          dsimp only [Sbar] at hmem
          rw [hbr_span L.toSubmodule L.toSubmodule] at hmem
          refine Submodule.span_mono ?_ hmem
          rintro _ ⟨Z, hZ, rfl⟩
          refine ⟨Z, ?_, rfl⟩
          have hle : Submodule.span K {Z | ∃ A ∈ L.toSubmodule, ∃ B ∈ L.toSubmodule, Z = ⁅A, B⁆} ≤
              L.toSubmodule := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨A₀, hA₀, B₀, hB₀, rfl⟩; exact L.lie_mem hA₀ hB₀
          exact hle hZ }
    have hder_bar : ∀ k : ℕ,
        (LieAlgebra.derivedSeries Kbar Lbar k).toSubmodule.map Lbar.incl.toLinearMap =
          Submodule.span Kbar
            (liftM '' (((LieAlgebra.derivedSeries K L k).toSubmodule.map
              L.incl.toLinearMap : Submodule K _) : Set _)) := by
      intro k
      induction k with
      | zero =>
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero,
          LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero,
          LieSubmodule.top_toSubmodule, LieSubmodule.top_toSubmodule, Submodule.map_top,
          Submodule.map_top]
        have hrL : LinearMap.range L.incl.toLinearMap = L.toSubmodule := Submodule.range_subtype _
        have hrLb : LinearMap.range Lbar.incl.toLinearMap = Sbar := Submodule.range_subtype _
        rw [hrL, hrLb]
      | succ k ih =>
        rw [derivedSeries_succ_map_incl Lbar k, derivedSeries_succ_map_incl L k, ih, hbr_span]
    have hbar_solv : LieAlgebra.IsSolvable Lbar := by
      obtain ⟨k, hk⟩ := hsolv.solvable K
      refine (LieAlgebra.isSolvable_iff Kbar Lbar).mpr ⟨k, ?_⟩
      have hmap : (LieAlgebra.derivedSeries Kbar Lbar k).toSubmodule.map
          Lbar.incl.toLinearMap = ⊥ := by
        rw [hder_bar k, hk, LieSubmodule.bot_toSubmodule, Submodule.map_bot, eq_bot_iff]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨Z, hZ, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_bot] at hZ
        subst hZ
        rw [hlift0]
        exact zero_mem _
      rw [eq_bot_iff]
      intro z hz
      rw [LieSubmodule.mem_bot]
      have hm : z.val ∈ (⊥ : Submodule Kbar (Matrix (Fin n) (Fin n) Kbar)) :=
        hmap ▸ ⟨z, hz, rfl⟩
      exact Subtype.ext ((Submodule.mem_bot Kbar).mp hm)
    have : LieAlgebra.IsSolvable Lbar := hbar_solv
    obtain ⟨_, ⟨P, hP⟩, _, _⟩ := lie_solvable_triangularization Lbar
    have hX_ut : conjLieEquiv P (liftM X.val) ∈ upperTriSubmodule Kbar n := by
      intro i j hij
      rw [conjLieEquiv_apply]
      exact hP (liftM X.val) (Submodule.subset_span ⟨X.val, X.property, rfl⟩) i j hij
    have hY_sut : conjLieEquiv P (liftM Y.val) ∈ strictUpperTri Kbar n := by
      have hY_mem : liftM Y.val ∈
          (LieAlgebra.derivedSeries Kbar Lbar 1).toSubmodule.map Lbar.incl.toLinearMap := by
        rw [hder_bar 1]
        exact Submodule.subset_span ⟨Y.val, ⟨Y, hY, rfl⟩, rfl⟩
      rcases hY_mem with ⟨Ybar, hYbar, hYeq⟩
      rw [← hYeq]
      exact conjLieEquiv_mem_strictUpperTri_of_mem_derivedSeries_one hP hYbar
    have htr0 : (liftM X.val * liftM Y.val).trace = 0 := by
      have hconj_mul : conjLieEquiv P (liftM X.val) * conjLieEquiv P (liftM Y.val) =
          (P⁻¹).val * (liftM X.val * liftM Y.val) * P.val := by
        have hPP : P.val * (P⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel P)
        rw [conjLieEquiv_apply, conjLieEquiv_apply]
        calc (P⁻¹).val * liftM X.val * P.val * ((P⁻¹).val * liftM Y.val * P.val)
            = (P⁻¹).val * liftM X.val * (P.val * (P⁻¹).val) * liftM Y.val * P.val := by
              simp only [Matrix.mul_assoc]
          _ = (P⁻¹).val * (liftM X.val * liftM Y.val) * P.val := by
              rw [hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have htr_conj : ((P⁻¹).val * (liftM X.val * liftM Y.val) * P.val).trace =
          (liftM X.val * liftM Y.val).trace := by
        rw [Matrix.trace_mul_cycle,
          show P.val * (P⁻¹).val = 1 from congrArg Units.val (mul_inv_cancel P), Matrix.one_mul]
      rw [← htr_conj, ← hconj_mul, Matrix.trace]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : m < i
      · rw [hX_ut i m hm, zero_mul]
      · rw [hY_sut m i (not_lt.mp hm), mul_zero]
    have hmap_tr : ι ((X.val * Y.val).trace) = (liftM X.val * liftM Y.val).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul, liftM,
        Matrix.map_apply]
    rw [htr0] at hmap_tr
    exact ι.injective (hmap_tr.trans (map_zero ι).symm)
  · intro htr
    let DM : LieSubalgebra K (Matrix (Fin n) (Fin n) K) :=
      (LieAlgebra.derivedSeries K L 1).toLieSubalgebra.map L.incl
    have htf0 : LieModule.traceForm K DM (MatVec K n) = 0 := by
      ext x y
      change LinearMap.trace K (Fin n → K)
        ((Matrix.toLinAlgEquiv' x.val).comp (Matrix.toLinAlgEquiv' y.val)) = 0
      have hcomp : (Matrix.toLinAlgEquiv' x.val).comp (Matrix.toLinAlgEquiv' y.val) =
          Matrix.toLinAlgEquiv' (x.val * y.val) := by
        rw [map_mul]; rfl
      rw [hcomp]
      have htr_eq : LinearMap.trace K (Fin n → K) (Matrix.toLinAlgEquiv' (x.val * y.val)) =
          (x.val * y.val).trace := by
        rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n))]
        congr 1
        ext i j
        simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
          Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
      rw [htr_eq]
      rcases x.property with ⟨x', _, hx'⟩
      rcases y.property with ⟨y', hy', hy'eq⟩
      rw [← hx', ← hy'eq]
      exact htr x' y' hy'
    have : IsNoetherian K (MatVec K n) := inferInstanceAs (IsNoetherian K (Fin n → K))
    have : Module.Free K (MatVec K n) := inferInstanceAs (Module.Free K (Fin n → K))
    have hnilDD : LieModule.IsNilpotent (LieAlgebra.derivedSeries K DM 1) (MatVec K n) :=
      LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero htf0
    let DDM : LieSubalgebra K (Matrix (Fin n) (Fin n) K) :=
      (LieAlgebra.derivedSeries K DM 1).toLieSubalgebra.map DM.incl
    have hDDM_nil : ∀ Z ∈ DDM, IsNilpotent Z := by
      rintro Z ⟨z, hz, rfl⟩
      have hnil_end : IsNilpotent (LieModule.toEnd K
          (LieAlgebra.derivedSeries K DM 1) (MatVec K n) ⟨z, hz⟩) :=
        LieModule.isNilpotent_toEnd_of_isNilpotent K
          (LieAlgebra.derivedSeries K DM 1) (MatVec K n) ⟨z, hz⟩
      obtain ⟨m, hm⟩ := hnil_end
      refine ⟨m, ?_⟩
      have hm' : (Matrix.toLinAlgEquiv' z.val) ^ m = 0 := hm
      rw [← map_pow] at hm'
      exact (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).injective (hm'.trans (map_zero _).symm)
    have hDDM_lcs := (engel_matrix_triangularization DDM hDDM_nil).right.right.right
    have hDDM_der : LieAlgebra.derivedSeries K DDM (n - 1) = ⊥ :=
      le_bot_iff.mp ((LieModule.derivedSeries_le_lowerCentralSeries K DDM (n - 1)).trans
        (le_of_eq hDDM_lcs))
    have hDDM_solv : LieAlgebra.IsSolvable DDM :=
      (LieAlgebra.isSolvable_iff K DDM).mpr ⟨n - 1, hDDM_der⟩
    exact isSolvable_of_derivedSeries_map_incl L (isSolvable_of_derivedSeries_map_incl DM hDDM_solv)

/-- **Cartan's Killing-form criterion for solvability (1894, `iff`):** a finite-dimensional Lie
algebra over a characteristic-zero field `K` is solvable iff its Killing form vanishes on
`L × [L, L]` (supplying the converse to Mathlib's
`LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero`). -/
theorem cartan_isSolvable_iff_killingForm_eq_zero {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    LieAlgebra.IsSolvable L ↔
      ∀ x : L, ∀ y ∈ LieAlgebra.derivedSeries K L 1, killingForm K L x y = 0 := by
  constructor
  · intro hsolv x y hy
    let d := Module.finrank K L
    let b : Module.Basis (Fin d) K L := Module.finBasis K L
    let toMat : Module.End K L ≃ₐ[K] Matrix (Fin d) (Fin d) K := LinearMap.toMatrixAlgEquiv b
    let adMat : L →ₗ⁅K⁆ Matrix (Fin d) (Fin d) K :=
      { toFun := fun a => toMat (LieAlgebra.ad K L a)
        map_add' := fun a c => by rw [map_add, map_add]
        map_smul' := fun c a => by rw [map_smul, map_smul]; rfl
        map_lie' := fun {a c} => by
          rw [LieHom.map_lie]
          change toMat ((LieAlgebra.ad K L a) * (LieAlgebra.ad K L c) -
            (LieAlgebra.ad K L c) * (LieAlgebra.ad K L a)) = _
          rw [map_sub, map_mul, map_mul]
          rfl }
    let M : LieSubalgebra K (Matrix (Fin d) (Fin d) K) := adMat.range
    let adSurj : L →ₗ⁅K⁆ M := adMat.rangeRestrict
    have hsurj : Function.Surjective adSurj := by
      rintro ⟨_, ⟨a, rfl⟩⟩; exact ⟨a, rfl⟩
    have : LieAlgebra.IsSolvable M := Function.Surjective.lieAlgebra_isSolvable (f := adSurj) hsurj
    have htr0 := (cartan_matrix_solvable_iff_trace_eq_zero M).mp this
      (adSurj x) (adSurj y) (LieIdeal.derivedSeries_map_le (f := adSurj) 1 (LieIdeal.mem_map hy))
    rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K b]
    have heq : LinearMap.toMatrix b b ((LieAlgebra.ad K L x).comp (LieAlgebra.ad K L y)) =
        adMat x * adMat y := by
      change toMat ((LieAlgebra.ad K L x) * (LieAlgebra.ad K L y)) =
        toMat (LieAlgebra.ad K L x) * toMat (LieAlgebra.ad K L y)
      exact map_mul toMat (LieAlgebra.ad K L x) (LieAlgebra.ad K L y)
    rw [heq]
    exact htr0
  · exact LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero (R := K) (L := L)

/-- **Perfection and finite simple-ideal direct-sum decomposition of finite-dimensional semisimple
Lie algebras (J. Dieudonné, 1944):** over any field `K`, a finite-dimensional semisimple Lie algebra
`L` satisfies `[L, L] = L` (`LieAlgebra.derivedSeries K L 1 = ⊤`) and decomposes as a finite
internal direct sum of simple (minimal non-abelian) ideals. -/
theorem semisimple_derivedSeries_one_eq_top_and_decomp {K : Type u} {L : Type v} [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L] :
    LieAlgebra.derivedSeries K L 1 = ⊤ ∧
    ∃ (r : ℕ) (S : Fin r → LieIdeal K L),
      (∀ i : Fin r, IsAtom (S i) ∧ LieAlgebra.IsSimple K (S i)) ∧
      (⨆ i : Fin r, S i) = ⊤ ∧
      ∀ i : Fin r, Disjoint (S i) (⨆ j : Fin r, if j = i then ⊥ else S j) := by
  have hder1 : LieAlgebra.derivedSeries K L 1 = ⊤ := by
    rw [eq_top_iff, ← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := L)]
    refine sSup_le fun I hI => ?_
    have hne : ⁅I, I⁆ ≠ ⊥ := by
      intro hbot
      have hab : IsLieAbelian I := ⟨fun x y => by
        have hm : ⁅(x : L), (y : L)⁆ ∈ (⊥ : LieIdeal K L) :=
          hbot ▸ LieSubmodule.lie_mem_lie x.property y.property
        rw [LieSubmodule.mem_bot] at hm
        exact Subtype.ext hm⟩
      exact LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hI hab
    have hle : ⁅I, I⁆ ≤ I := le_trans (LieSubmodule.lie_le_inf I I) inf_le_right
    have heq : ⁅I, I⁆ = I := (hI.le_iff.mp hle).resolve_left hne
    rw [← heq, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    rw [← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, rfl⟩
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a.val) (LieSubmodule.mem_top b.val)
  have hdecomp : ∀ (d : ℕ) (M : LieIdeal K L), Module.finrank K M = d →
      ∃ (r : ℕ) (S : Fin r → LieIdeal K L),
        (∀ i : Fin r, IsAtom (S i)) ∧
        (⨆ i : Fin r, S i) = M ∧
        ∀ i : Fin r, Disjoint (S i) (⨆ j : Fin r, if j = i then ⊥ else S j) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro M hd
      classical
      by_cases hMbot : M = ⊥
      · subst hMbot
        exact ⟨0, Fin.elim0, fun i => i.elim0, by simp, fun i => i.elim0⟩
      · let Sset : Set ℕ :=
          {m : ℕ | ∃ I : LieIdeal K L, I ≤ M ∧ I ≠ ⊥ ∧ Module.finrank K I = m}
        have hSset_ne : Sset.Nonempty := ⟨d, M, le_rfl, hMbot, hd⟩
        let m₀ := Nat.find hSset_ne
        obtain ⟨I, hIM, hIne, hIdim⟩ := Nat.find_spec hSset_ne
        have hIatom : IsAtom I := by
          refine ⟨hIne, fun J hJlt => ?_⟩
          by_contra hJne
          have hge : m₀ ≤ Module.finrank K J :=
            Nat.find_min' hSset_ne ⟨J, hJlt.le.trans hIM, hJne, rfl⟩
          have hJsub_lt : J.toSubmodule < I.toSubmodule :=
            lt_of_le_of_ne (fun x hx => hJlt.le hx) fun heq =>
              hJlt.ne (by ext x; exact SetLike.ext_iff.mp heq x)
          have hlt : Module.finrank K J.toSubmodule < Module.finrank K I.toSubmodule :=
            Submodule.finrank_lt_finrank_of_lt hJsub_lt
          change Module.finrank K J < Module.finrank K I at hlt
          omega
        let M' : LieIdeal K L := M ⊓ Iᶜ
        have hsup : I ⊔ M' = M := by
          dsimp only [M']
          rw [sup_inf_left, sup_compl_eq_top, inf_top_eq, sup_eq_right.mpr hIM]
        have hdisjIM' : Disjoint I M' := disjoint_compl_right.mono_right inf_le_right
        have hIpos : 0 < Module.finrank K I := by
          by_contra h0
          have hf0 : Module.finrank K I.toSubmodule = 0 := by
            change Module.finrank K I = 0
            omega
          have hsub : I.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp hf0
          exact hIne (by
            ext x
            rw [LieSubmodule.mem_bot, ← LieSubmodule.mem_toSubmodule, hsub, Submodule.mem_bot])
        have hM'_lt : Module.finrank K M' < d := by
          have hadd := Submodule.finrank_sup_add_finrank_inf_eq I.toSubmodule M'.toSubmodule
          have hsup_sub : I.toSubmodule ⊔ M'.toSubmodule = M.toSubmodule := by
            rw [← LieSubmodule.sup_toSubmodule, hsup]
          have hinf_sub : I.toSubmodule ⊓ M'.toSubmodule = ⊥ := by
            change (I ⊓ M').toSubmodule = ⊥
            rw [hdisjIM'.eq_bot, LieSubmodule.bot_toSubmodule]
          rw [hsup_sub, hinf_sub, finrank_bot, add_zero] at hadd
          have hadd' : Module.finrank K M = Module.finrank K I + Module.finrank K M' := hadd
          omega
        obtain ⟨r', S', hS'_atom, hS'_sup, hS'_disj⟩ := ih (Module.finrank K M') hM'_lt M' rfl
        let S : Fin (r' + 1) → LieIdeal K L := Fin.cons I S'
        refine ⟨r' + 1, S, fun i => Fin.cases hIatom hS'_atom i, ?_, ?_⟩
        · have hsup_all : (⨆ i : Fin (r' + 1), S i) = I ⊔ ⨆ j : Fin r', S' j := by
            refine le_antisymm ?_ ?_
            · refine iSup_le fun i =>
                Fin.cases le_sup_left (fun j => le_sup_of_le_right (le_iSup S' j)) i
            · exact sup_le (le_iSup S 0) (iSup_le fun j => le_iSup S j.succ)
          rw [hsup_all, hS'_sup, hsup]
        · intro i
          refine Fin.cases ?_ ?_ i
          · have hle : (⨆ j : Fin (r' + 1), if j = 0 then (⊥ : LieIdeal K L) else S j) ≤ M' := by
              refine iSup_le fun j => Fin.cases (by simp) (fun j' => ?_) j
              simp only [Fin.succ_ne_zero, ↓reduceIte, S, Fin.cons_succ]
              exact hS'_sup ▸ le_iSup S' j'
            exact hdisjIM'.mono_right hle
          · intro i'
            have hle : (⨆ j : Fin (r' + 1), if j = i'.succ then (⊥ : LieIdeal K L) else S j) ≤
                I ⊔ ⨆ j' : Fin r', if j' = i' then (⊥ : LieIdeal K L) else S' j' := by
              refine iSup_le fun j => Fin.cases ?_ ?_ j
              · simp only [(Fin.succ_ne_zero i').symm, ↓reduceIte, S, Fin.cons_zero]
                exact le_sup_left
              · intro j'
                by_cases hji : j' = i'
                · subst hji; simp
                · have hne : j'.succ ≠ i'.succ := fun h => hji (Fin.succ_inj.mp h)
                  simp only [hne, ↓reduceIte, S, Fin.cons_succ]
                  refine le_sup_of_le_right ?_
                  have hle' := le_iSup
                    (fun k : Fin r' => if k = i' then (⊥ : LieIdeal K L) else S' k) j'
                  simpa only [hji, ↓reduceIte] using hle'
            refine Disjoint.mono_right hle ?_
            rw [disjoint_iff, inf_sup_left]
            have h1 : S' i' ⊓ I = ⊥ :=
              (hdisjIM'.symm.mono_left (hS'_sup ▸ le_iSup S' i')).eq_bot
            have h2 : S' i' ⊓ (⨆ j' : Fin r', if j' = i' then (⊥ : LieIdeal K L) else S' j') = ⊥ :=
              (hS'_disj i').eq_bot
            simp only [S, Fin.cons_succ, h1, h2, bot_sup_eq]
  obtain ⟨r, S, hS_atom, hS_sup, hS_disj⟩ := hdecomp (Module.finrank K (⊤ : LieIdeal K L)) ⊤ rfl
  exact ⟨hder1, r, S, fun i => ⟨hS_atom i, LieAlgebra.IsSemisimple.isSimple_of_isAtom (S i)
    (hS_atom i)⟩, hS_sup, hS_disj⟩

/-- Standard Chevalley raising element `E = E_{0,1}` in `LieAlgebra.SpecialLinear.sl (Fin 2) K`. -/
@[expose] def sl2BasisE (K : Type u) [Field K] : LieAlgebra.SpecialLinear.sl (Fin 2) K :=
  LieAlgebra.SpecialLinear.single (R := K) (0 : Fin 2) 1 (by decide) 1

/-- Standard Chevalley lowering element `F = E_{1,0}` in `LieAlgebra.SpecialLinear.sl (Fin 2) K`. -/
@[expose] def sl2BasisF (K : Type u) [Field K] : LieAlgebra.SpecialLinear.sl (Fin 2) K :=
  LieAlgebra.SpecialLinear.single (R := K) (1 : Fin 2) 0 (by decide) 1

/-- Standard Chevalley Cartan element `H = E_{0,0} - E_{1,1}` in
`LieAlgebra.SpecialLinear.sl (Fin 2) K`. -/
@[expose] def sl2BasisH (K : Type u) [Field K] : LieAlgebra.SpecialLinear.sl (Fin 2) K :=
  LieAlgebra.SpecialLinear.singleSubSingle (R := K) (0 : Fin 2) 1 1

private lemma sl2_brackets (K : Type u) [Field K] :
    ⁅sl2BasisH K, sl2BasisE K⁆ = (2 : K) • sl2BasisE K ∧
    ⁅sl2BasisH K, sl2BasisF K⁆ = (-2 : K) • sl2BasisF K ∧
    ⁅sl2BasisE K, sl2BasisF K⁆ = sl2BasisH K := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext; ext i j
    change ((sl2BasisH K).val * (sl2BasisE K).val - (sl2BasisE K).val * (sl2BasisH K).val) i j =
      ((2 : K) • (sl2BasisE K).val) i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2BasisE, sl2BasisH, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · apply Subtype.ext; ext i j
    change ((sl2BasisH K).val * (sl2BasisF K).val - (sl2BasisF K).val * (sl2BasisH K).val) i j =
      ((-2 : K) • (sl2BasisF K).val) i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2BasisF, sl2BasisH, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · apply Subtype.ext; ext i j
    change ((sl2BasisE K).val * (sl2BasisF K).val - (sl2BasisF K).val * (sl2BasisE K).val) i j =
      (sl2BasisH K).val i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2BasisE, sl2BasisF, sl2BasisH]

private lemma sl2_decomp {K : Type u} [Field K] (x : LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    x = x.val 0 1 • sl2BasisE K + x.val 1 0 • sl2BasisF K + x.val 0 0 • sl2BasisH K := by
  have htr : x.val 0 0 + x.val 1 1 = 0 := by
    have hx := x.property
    change x.val.trace = 0 at hx
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hx
  have h11 : x.val 1 1 = -x.val 0 0 := eq_neg_of_add_eq_zero_right htr
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2BasisE, sl2BasisF, sl2BasisH, h11]

private noncomputable def sl2Basis (K : Type u) [Field K] :
    Module.Basis (Fin 3) K (LieAlgebra.SpecialLinear.sl (Fin 2) K) :=
  let v : Fin 3 → LieAlgebra.SpecialLinear.sl (Fin 2) K := ![sl2BasisE K, sl2BasisF K, sl2BasisH K]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hv0 : v 0 = sl2BasisE K := rfl
    have hv1 : v 1 = sl2BasisF K := rfl
    have hv2 : v 2 = sl2BasisH K := rfl
    rw [Fin.sum_univ_three, hv0, hv1, hv2] at hc
    have hval : c 0 • (sl2BasisE K).val + c 1 • (sl2BasisF K).val + c 2 • (sl2BasisH K).val = 0 :=
      congrArg Subtype.val hc
    have h01 := congrFun (congrFun hval 0) 1
    have h10 := congrFun (congrFun hval 1) 0
    have h00 := congrFun (congrFun hval 0) 0
    intro i; fin_cases i
    · simpa [sl2BasisE, sl2BasisF, sl2BasisH] using h01
    · simpa [sl2BasisE, sl2BasisF, sl2BasisH] using h10
    · simpa [sl2BasisE, sl2BasisF, sl2BasisH] using h00
  have hsp : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x _
    rw [sl2_decomp x]
    exact add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  Module.Basis.mk hli hsp

private lemma sl2Basis_apply (K : Type u) [Field K] :
    sl2Basis K 0 = sl2BasisE K ∧ sl2Basis K 1 = sl2BasisF K ∧ sl2Basis K 2 = sl2BasisH K := by
  simp [sl2Basis]

private lemma sl2Basis_repr (K : Type u) [Field K] (x : LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    (sl2Basis K).repr x 0 = x.val 0 1 ∧
    (sl2Basis K).repr x 1 = x.val 1 0 ∧
    (sl2Basis K).repr x 2 = x.val 0 0 := by
  have hsum : x = x.val 0 1 • sl2Basis K 0 + x.val 1 0 • sl2Basis K 1 +
      x.val 0 0 • sl2Basis K 2 := by
    rw [(sl2Basis_apply K).left, (sl2Basis_apply K).right.left, (sl2Basis_apply K).right.right]
    exact sl2_decomp x
  have hrepr : ∀ i : Fin 3, (sl2Basis K).repr x i =
      x.val 0 1 * (if i = 0 then 1 else 0) +
      x.val 1 0 * (if i = 1 then 1 else 0) +
      x.val 0 0 * (if i = 2 then 1 else 0) := fun i => by
    conv_lhs => rw [hsum]
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, eq_comm]
  refine ⟨?_, ?_, ?_⟩
  · simpa using hrepr 0
  · simpa using hrepr 1
  · simpa using hrepr 2

private lemma cartan_sl2_witness (K : Type u) [Field K] [CharZero K] :
    let v : Fin 3 → LieAlgebra.SpecialLinear.sl (Fin 2) K :=
      ![sl2BasisE K, sl2BasisF K, sl2BasisH K]
    let b : Matrix (Fin 3) (Fin 3) K :=
      Matrix.of fun i j => killingForm K (LieAlgebra.SpecialLinear.sl (Fin 2) K) (v i) (v j)
    b.det = -128 ∧
    LieAlgebra.IsKilling K (LieAlgebra.SpecialLinear.sl (Fin 2) K) ∧
    LieAlgebra.IsSimple K (LieAlgebra.SpecialLinear.sl (Fin 2) K) ∧
    LieAlgebra.derivedSeries K (LieAlgebra.SpecialLinear.sl (Fin 2) K) 1 = ⊤ := by
  let L := LieAlgebra.SpecialLinear.sl (Fin 2) K
  let bL := sl2Basis K
  let b0 : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun i j =>
      match i, j with
      | 0, 1 => 4
      | 1, 0 => 4
      | 2, 2 => 8
      | _, _ => 0
  have hb_eq : ∀ i j : Fin 3, killingForm K L (bL i) (bL j) = b0 i j := by
    have hkill_xy : ∀ x y : L, killingForm K L x y =
        (⁅x, ⁅y, sl2BasisE K⁆⁆).val 0 1 + (⁅x, ⁅y, sl2BasisF K⁆⁆).val 1 0 +
          (⁅x, ⁅y, sl2BasisH K⁆⁆).val 0 0 := fun x y => by
      rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K bL]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, LinearMap.toMatrix_apply,
        LinearMap.comp_apply]
      rw [(sl2Basis_repr K _).left, (sl2Basis_repr K _).right.left, (sl2Basis_repr K _).right.right]
      change (⁅x, ⁅y, bL 0⁆⁆).val 0 1 + (⁅x, ⁅y, bL 1⁆⁆).val 1 0 + (⁅x, ⁅y, bL 2⁆⁆).val 0 0 = _
      rw [(sl2Basis_apply K).left, (sl2Basis_apply K).right.left, (sl2Basis_apply K).right.right]
    obtain ⟨hHE, hHF, hEF⟩ := sl2_brackets K
    have hEH : ⁅sl2BasisE K, sl2BasisH K⁆ = (-2 : K) • sl2BasisE K := by
      rw [← lie_skew, hHE, ← neg_smul]
    have hFH : ⁅sl2BasisF K, sl2BasisH K⁆ = (2 : K) • sl2BasisF K := by
      rw [← lie_skew, hHF, ← neg_smul, neg_neg]
    have hFE : ⁅sl2BasisF K, sl2BasisE K⁆ = -sl2BasisH K := by rw [← lie_skew, hEF]
    have h00 : killingForm K L (sl2BasisE K) (sl2BasisE K) = 0 := by
      rw [hkill_xy, lie_self, lie_zero, hEF, hEH, lie_smul, lie_self, smul_zero]
      simp [sl2BasisE]
    have h01 : killingForm K L (sl2BasisE K) (sl2BasisF K) = 4 := by
      rw [hkill_xy, hFE, lie_neg, hEH, lie_self, lie_zero, hFH, lie_smul, hEF]
      simp [sl2BasisE, sl2BasisH]; ring
    have h02 : killingForm K L (sl2BasisE K) (sl2BasisH K) = 0 := by
      rw [hkill_xy, hHE, hHF, lie_self, lie_zero, lie_smul, lie_smul, lie_self, smul_zero, hEF]
      simp [sl2BasisH]
    have h10 : killingForm K L (sl2BasisF K) (sl2BasisE K) = 4 := by
      rw [LieModule.traceForm_comm]; exact h01
    have h11 : killingForm K L (sl2BasisF K) (sl2BasisF K) = 0 := by
      rw [hkill_xy, hFE, lie_neg, hFH, lie_self, lie_zero, lie_smul, lie_self, smul_zero]
      simp [sl2BasisF]
    have h12 : killingForm K L (sl2BasisF K) (sl2BasisH K) = 0 := by
      rw [hkill_xy, hHE, hHF, lie_self, lie_zero, lie_smul, lie_smul, hFE, lie_self, smul_zero]
      simp [sl2BasisH]
    have h20 : killingForm K L (sl2BasisH K) (sl2BasisE K) = 0 := by
      rw [LieModule.traceForm_comm]; exact h02
    have h21 : killingForm K L (sl2BasisH K) (sl2BasisF K) = 0 := by
      rw [LieModule.traceForm_comm]; exact h12
    have h22 : killingForm K L (sl2BasisH K) (sl2BasisH K) = 8 := by
      rw [hkill_xy, hHE, hHF, lie_self, lie_zero, lie_smul, lie_smul, hHE, hHF]
      simp [sl2BasisE, sl2BasisF]; ring
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [b0, bL, (sl2Basis_apply K).left] using h00
    · simpa [b0, bL, (sl2Basis_apply K).left, (sl2Basis_apply K).right.left] using h01
    · simpa [b0, bL, (sl2Basis_apply K).left, (sl2Basis_apply K).right.right] using h02
    · simpa [b0, bL, (sl2Basis_apply K).left, (sl2Basis_apply K).right.left] using h10
    · simpa [b0, bL, (sl2Basis_apply K).right.left] using h11
    · simpa [b0, bL, (sl2Basis_apply K).right.left, (sl2Basis_apply K).right.right] using h12
    · simpa [b0, bL, (sl2Basis_apply K).left, (sl2Basis_apply K).right.right] using h20
    · simpa [b0, bL, (sl2Basis_apply K).right.left, (sl2Basis_apply K).right.right] using h21
    · simpa [b0, bL, (sl2Basis_apply K).right.right] using h22
  have hmat_eq : (Matrix.of fun i j =>
      killingForm K L (![sl2BasisE K, sl2BasisF K, sl2BasisH K] i)
        (![sl2BasisE K, sl2BasisF K, sl2BasisH K] j)) = b0 := by
    ext i j
    have hv : ∀ k : Fin 3, ![sl2BasisE K, sl2BasisF K, sl2BasisH K] k = bL k := fun k => by
      fin_cases k
      · exact (sl2Basis_apply K).left.symm
      · exact (sl2Basis_apply K).right.left.symm
      · exact (sl2Basis_apply K).right.right.symm
    simp only [Matrix.of_apply, hv, hb_eq]
  have hdet : (Matrix.of fun i j =>
      killingForm K L (![sl2BasisE K, sl2BasisF K, sl2BasisH K] i)
        (![sl2BasisE K, sl2BasisF K, sl2BasisH K] j)).det = -128 := by
    rw [hmat_eq, Matrix.det_fin_three]
    simp only [b0, Matrix.of_apply]
    ring
  have hKil : LieAlgebra.IsKilling K L := by
    refine ⟨?_⟩
    ext x
    simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_bot]
    refine ⟨fun hx => ?_, fun h => by subst h; intro y _; simp⟩
    have hkx : ∀ j : Fin 3, killingForm K L x (bL j) = 0 := fun j => by
      rw [LieModule.traceForm_comm]
      exact hx (bL j) (LieSubmodule.mem_top _)
    have hexp : ∀ j : Fin 3, killingForm K L x (bL j) =
        x.val 0 1 * b0 0 j + x.val 1 0 * b0 1 j + x.val 0 0 * b0 2 j := fun j => by
      have hxsum : x = x.val 0 1 • bL 0 + x.val 1 0 • bL 1 + x.val 0 0 • bL 2 := by
        rw [(sl2Basis_apply K).left, (sl2Basis_apply K).right.left, (sl2Basis_apply K).right.right]
        exact sl2_decomp x
      conv_lhs => rw [hxsum]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hb_eq]
    have h0 := (hexp 0).symm.trans (hkx 0)
    have h1 := (hexp 1).symm.trans (hkx 1)
    have h2 := (hexp 2).symm.trans (hkx 2)
    simp only [b0, Matrix.of_apply, mul_zero, add_zero, zero_add] at h0 h1 h2
    have h4ne : (4 : K) ≠ 0 := by norm_num
    have h8ne : (8 : K) ≠ 0 := by norm_num
    have hx01 : x.val 0 1 = 0 := (mul_eq_zero.mp h1).resolve_right h4ne
    have hx10 : x.val 1 0 = 0 := (mul_eq_zero.mp h0).resolve_right h4ne
    have hx00 : x.val 0 0 = 0 := (mul_eq_zero.mp h2).resolve_right h8ne
    rw [sl2_decomp x, hx01, hx10, hx00, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  have hSimp : LieAlgebra.IsSimple K L := by
    obtain ⟨hHE, hHF, hEF⟩ := sl2_brackets K
    have hnonab : ¬ IsLieAbelian L := fun hab => by
      have h0 : sl2BasisH K = 0 := by rw [← hEF]; exact hab.trivial _ _
      have h00 := congrFun (congrFun (congrArg Subtype.val h0) 0) 0
      simp [sl2BasisH] at h00
    refine ⟨fun J => ?_, hnonab⟩
    by_cases hJbot : J = ⊥
    · exact Or.inl hJbot
    · right
      obtain ⟨v, hvJ, hv0⟩ : ∃ v ∈ J, v ≠ 0 := by
        by_contra hnone; push Not at hnone
        exact hJbot (eq_bot_iff.mpr fun x hx => (LieSubmodule.mem_bot _).mpr (hnone x hx))
      have h2ne : (2 : K) ≠ 0 := by norm_num
      have hmem_of_smul : ∀ {c : K} {x : L}, c ≠ 0 → c • x ∈ J → x ∈ J := fun {c _} hc hx => by
        simpa [smul_smul, inv_mul_cancel₀ hc] using J.smul_mem c⁻¹ hx
      have hgen_E : sl2BasisE K ∈ J → J = ⊤ := fun hE => by
        have hH : sl2BasisH K ∈ J := by
          rw [← hEF, ← lie_skew]; exact J.neg_mem (J.lie_mem hE)
        have hF : sl2BasisF K ∈ J := hmem_of_smul (neg_ne_zero.mpr h2ne) (by
          rw [← hHF, ← lie_skew]; exact J.neg_mem (J.lie_mem hH))
        rw [eq_top_iff]; intro x _; rw [sl2_decomp x]
        exact add_mem (add_mem (J.smul_mem _ hE) (J.smul_mem _ hF)) (J.smul_mem _ hH)
      have hEH : ⁅sl2BasisE K, sl2BasisH K⁆ = (-2 : K) • sl2BasisE K := by
        rw [← lie_skew, hHE, ← neg_smul]
      have h1 : ⁅sl2BasisE K, v⁆ ∈ J := J.lie_mem hvJ
      have h2 : ⁅sl2BasisE K, ⁅sl2BasisE K, v⁆⁆ ∈ J := J.lie_mem h1
      have hv_eq : ⁅sl2BasisE K, v⁆ =
          v.val 1 0 • sl2BasisH K + (-2 * v.val 0 0) • sl2BasisE K := by
        conv_lhs => rw [sl2_decomp v]
        simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add, hEF, hEH, smul_smul]
        ring_nf
      have hv2_eq : ⁅sl2BasisE K, ⁅sl2BasisE K, v⁆⁆ = (-2 * v.val 1 0) • sl2BasisE K := by
        rw [hv_eq, lie_add, lie_smul, lie_smul, lie_self, smul_zero, add_zero, hEH, smul_smul]
        ring_nf
      by_cases h10 : v.val 1 0 ≠ 0
      · exact hgen_E (hmem_of_smul (mul_ne_zero (neg_ne_zero.mpr h2ne) h10) (hv2_eq ▸ h2))
      · push Not at h10
        by_cases h00 : v.val 0 0 ≠ 0
        · rw [hv_eq, h10, zero_smul, zero_add] at h1
          exact hgen_E (hmem_of_smul (mul_ne_zero (neg_ne_zero.mpr h2ne) h00) h1)
        · push Not at h00
          have h01 : v.val 0 1 ≠ 0 := fun h01 => hv0 (by
            rw [sl2_decomp v, h01, h10, h00]; simp)
          have hvE : v = v.val 0 1 • sl2BasisE K := by
            conv_lhs => rw [sl2_decomp v]
            rw [h10, h00, zero_smul, zero_smul, add_zero, add_zero]
          exact hgen_E (hmem_of_smul h01 (hvE ▸ hvJ))
  have hder1 : LieAlgebra.derivedSeries K L 1 = ⊤ :=
    (semisimple_derivedSeries_one_eq_top_and_decomp (K := K) (L := L)).left
  exact ⟨hdet, hKil, hSimp, hder1⟩

private lemma cartan_heisenberg_witness (K : Type u) [Field K] [CharZero K] :
    LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 1 ≠ ⊥ ∧
    LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 2 = ⊥ ∧
    LieRing.IsNilpotent (strictUpperTri K 3) ∧
    ¬ LieAlgebra.HasTrivialRadical K (strictUpperTri K 3) ∧
    killingForm K (strictUpperTri K 3) = 0 := by
  have hs := engel_strictUpperTri_sharp K 3
  have hlcs1_ne : LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 1 ≠ ⊥ :=
    hs.right.right.right (by decide)
  have hlcs2 : LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 2 = ⊥ :=
    (engel_matrix_triangularization (strictUpperTri K 3) fun X hX =>
      ⟨3, hs.right.left X hX⟩).right.right.right
  have hnil : LieRing.IsNilpotent (strictUpperTri K 3) :=
    (LieModule.isNilpotent_iff K (strictUpperTri K 3) (strictUpperTri K 3)).mpr ⟨2, hlcs2⟩
  have hkill0 : killingForm K (strictUpperTri K 3) = 0 := by
    ext x y
    rw [killingForm_apply_apply]
    have hcomp : (LieAlgebra.ad K (strictUpperTri K 3) x).comp
        (LieAlgebra.ad K (strictUpperTri K 3) y) = 0 := by
      apply LinearMap.ext; intro z
      have h1 : ⁅y, z⁆ ∈ LieModule.lowerCentralSeries K (strictUpperTri K 3)
          (strictUpperTri K 3) 1 := by
        rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top z)
      have h2 : ⁅x, ⁅y, z⁆⁆ ∈ LieModule.lowerCentralSeries K (strictUpperTri K 3)
          (strictUpperTri K 3) 2 := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) h1
      rw [hlcs2, LieSubmodule.mem_bot] at h2
      exact h2
    rw [hcomp, map_zero]
    rfl
  have hnot_tr : ¬ LieAlgebra.HasTrivialRadical K (strictUpperTri K 3) := by
    intro hTR
    have hKil : LieAlgebra.IsKilling K (strictUpperTri K 3) :=
      (LieAlgebra.hasTrivialRadical_iff_isKilling K (strictUpperTri K 3)).mp hTR
    let e01 : strictUpperTri K 3 :=
      ⟨Matrix.single (0 : Fin 3) 1 (1 : K), fun i j hij => by
        simp only [Matrix.single, Matrix.of_apply]
        exact ite_eq_right fun h => by rcases h with ⟨rfl, rfl⟩; exact absurd hij (by decide)⟩
    have hmem : e01 ∈ LieIdeal.killingCompl K (strictUpperTri K 3) ⊤ := by
      rw [LieIdeal.mem_killingCompl]; intro y _; rw [hkill0]; rfl
    rw [hKil.killingCompl_top_eq_bot, LieSubmodule.mem_bot] at hmem
    have h01 := congrFun (congrFun (congrArg Subtype.val hmem) 0) 1
    simp [e01] at h01
  exact ⟨hlcs1_ne, hlcs2, hnil, hnot_tr, hkill0⟩

private lemma lieBracket_single_single {K : Type u} [Field K] {n : ℕ}
    (a b c d : Fin n) :
    ⁅Matrix.single a b (1 : K), Matrix.single c d (1 : K)⁆ =
      (if b = c then Matrix.single a d (1 : K) else 0) -
        (if d = a then Matrix.single c b (1 : K) else 0) := by
  ext i j
  change (Matrix.single a b (1 : K) * Matrix.single c d (1 : K) -
    Matrix.single c d (1 : K) * Matrix.single a b (1 : K)) i j = _
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  congr 1
  · rw [Finset.sum_eq_single b]
    · by_cases hbc : b = c <;> by_cases hia : a = i <;> by_cases hjd : d = j <;>
        simp [hbc, Ne.symm, hia, hjd]
    · intro m _ hmb
      have : ¬ (a = i ∧ b = m) := fun h => hmb h.right.symm
      simp [this]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · rw [Finset.sum_eq_single d]
    · by_cases hda : d = a <;> by_cases hic : c = i <;> by_cases hjb : b = j <;>
        simp [hda, Ne.symm, hic, hjb]
    · intro m _ hmd
      have : ¬ (c = i ∧ d = m) := fun h => hmd h.right.symm
      simp [this]
    · intro hd; exact absurd (Finset.mem_univ d) hd

private lemma cartan_sl3_charThree_witness (F₃ : Type u) [Field F₃] [CharP F₃ 3] :
    Module.finrank F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 8 ∧
    LieAlgebra.derivedSeries F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) 1 = ⊤ ∧
    ¬ LieAlgebra.IsSolvable (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) ∧
    killingForm F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 0 := by
  let trLin : Matrix (Fin 3) (Fin 3) F₃ →ₗ[F₃] F₃ := Matrix.traceLinearMap (Fin 3) F₃ F₃
  let L := LieAlgebra.SpecialLinear.sl (Fin 3) F₃
  have hfin8 : Module.finrank F₃ L = 8 := by
    have hsurj : LinearMap.range trLin = ⊤ := by
      rw [eq_top_iff]
      intro c _
      refine ⟨Matrix.single (0 : Fin 3) 0 c, ?_⟩
      change (Matrix.single (0 : Fin 3) 0 c).trace = c
      simp [Matrix.trace]
    have hrn := LinearMap.finrank_range_add_finrank_ker trLin
    have hmat9 : Module.finrank F₃ (Matrix (Fin 3) (Fin 3) F₃) = 9 := by
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
    have hker : LinearMap.ker trLin = L.toSubmodule := rfl
    rw [hsurj, finrank_top, Module.finrank_self, hmat9, hker] at hrn
    change Module.finrank F₃ L.toSubmodule = 8
    omega
  let eij (i j : Fin 3) (h : i ≠ j) : L :=
    LieAlgebra.SpecialLinear.single (R := F₃) i j h 1
  let h01 : L := LieAlgebra.SpecialLinear.singleSubSingle (R := F₃) (0 : Fin 3) 1 1
  let h12 : L := LieAlgebra.SpecialLinear.singleSubSingle (R := F₃) (1 : Fin 3) 2 1
  have hbr_mem : ∀ a b : L, ⁅a, b⁆ ∈ LieAlgebra.derivedSeries F₃ L 1 := fun a b => by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)
  have heij_mem : ∀ (i k j : Fin 3) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j),
      eij i j hij ∈ LieAlgebra.derivedSeries F₃ L 1 := fun i k j hik hkj hij => by
    have h : ⁅eij i k hik, eij k j hkj⁆ = eij i j hij := by
      apply Subtype.ext
      change ⁅Matrix.single i k (1 : F₃), Matrix.single k j (1 : F₃)⁆ = Matrix.single i j (1 : F₃)
      rw [lieBracket_single_single, ite_eq_left rfl, ite_eq_right hij.symm, sub_zero]
    exact h ▸ hbr_mem _ _
  have hdiag_mem : ∀ (i j : Fin 3) (hij : i ≠ j),
      LieAlgebra.SpecialLinear.singleSubSingle (R := F₃) i j 1 ∈
        LieAlgebra.derivedSeries F₃ L 1 := fun i j hij => by
    have h : ⁅eij i j hij, eij j i hij.symm⁆ =
        LieAlgebra.SpecialLinear.singleSubSingle (R := F₃) i j 1 := by
      apply Subtype.ext
      change ⁅Matrix.single i j (1 : F₃), Matrix.single j i (1 : F₃)⁆ =
        Matrix.single i i (1 : F₃) - Matrix.single j j (1 : F₃)
      rw [lieBracket_single_single, ite_eq_left rfl, ite_eq_left rfl]
    exact h ▸ hbr_mem _ _
  have hB_span : ∀ x : L, x =
      x.val 0 1 • eij 0 1 (by decide) + x.val 0 2 • eij 0 2 (by decide) +
      x.val 1 0 • eij 1 0 (by decide) + x.val 1 2 • eij 1 2 (by decide) +
      x.val 2 0 • eij 2 0 (by decide) + x.val 2 1 • eij 2 1 (by decide) +
      x.val 0 0 • h01 + (-x.val 2 2) • h12 := by
    intro x
    have htr : x.val 0 0 + x.val 1 1 + x.val 2 2 = 0 := by
      have hx := x.property
      change x.val.trace = 0 at hx
      simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using hx
    apply Subtype.ext
    ext i j
    change x.val i j =
      (x.val 0 1 • Matrix.single (0 : Fin 3) 1 (1 : F₃) +
       x.val 0 2 • Matrix.single 0 2 1 + x.val 1 0 • Matrix.single 1 0 1 +
       x.val 1 2 • Matrix.single 1 2 1 + x.val 2 0 • Matrix.single 2 0 1 +
       x.val 2 1 • Matrix.single 2 1 1 +
       x.val 0 0 • (Matrix.single 0 0 1 - Matrix.single 1 1 1) +
       (-x.val 2 2) • (Matrix.single 1 1 1 - Matrix.single 2 2 1) :
       Matrix (Fin 3) (Fin 3) F₃) i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    fin_cases i <;> fin_cases j <;> simp
    linear_combination htr
  have hder1 : LieAlgebra.derivedSeries F₃ L 1 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [hB_span x]
    let D := LieAlgebra.derivedSeries F₃ L 1
    exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
      (D.smul_mem _ (heij_mem 0 2 1 (by decide) (by decide) (by decide)))
      (D.smul_mem _ (heij_mem 0 1 2 (by decide) (by decide) (by decide))))
      (D.smul_mem _ (heij_mem 1 2 0 (by decide) (by decide) (by decide))))
      (D.smul_mem _ (heij_mem 1 0 2 (by decide) (by decide) (by decide))))
      (D.smul_mem _ (heij_mem 2 1 0 (by decide) (by decide) (by decide))))
      (D.smul_mem _ (heij_mem 2 0 1 (by decide) (by decide) (by decide))))
      (D.smul_mem _ (hdiag_mem 0 1 (by decide))))
      (D.smul_mem _ (hdiag_mem 1 2 (by decide)))
  have hnot_solv : ¬ LieAlgebra.IsSolvable L := by
    intro hsolv
    obtain ⟨k, hk⟩ := hsolv.solvable F₃
    have hall : ∀ m : ℕ, LieAlgebra.derivedSeries F₃ L m = ⊤ := by
      intro m
      induction m with
      | zero => rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero]
      | succ m ihm =>
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          ← LieAlgebra.derivedSeries_def, ihm]
        exact hder1
    rw [hall k] at hk
    have hf : Module.finrank F₃ L = 0 := by
      have hsub : (⊤ : Submodule F₃ L) = ⊥ := congrArg LieSubmodule.toSubmodule hk
      rw [← finrank_top F₃ L, hsub, finrank_bot]
    omega
  have h3 : (3 : F₃) = 0 := CharP.cast_eq_zero F₃ 3
  have hkill_all : killingForm F₃ L = 0 := by
    ext x y
    change killingForm F₃ L x y = 0
    let adM : Matrix (Fin 3) (Fin 3) F₃ →ₗ[F₃] Matrix (Fin 3) (Fin 3) F₃ :=
      { toFun := fun Z => ⁅x.val, ⁅y.val, Z⁆⁆
        map_add' := fun Z₁ Z₂ => by rw [lie_add, lie_add]
        map_smul' := fun c Z => by rw [lie_smul, lie_smul]; rfl }
    have hadM_mem : ∀ Z, adM Z ∈ L := fun Z => L.lie_mem x.property (by
      change (y.val * Z - Z * y.val).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self])
    let stdM : Module.Basis (Fin 3 × Fin 3) F₃ (Matrix (Fin 3) (Fin 3) F₃) :=
      Matrix.stdBasis F₃ (Fin 3) (Fin 3)
    have htr_M : LinearMap.trace F₃ (Matrix (Fin 3) (Fin 3) F₃) adM = 0 := by
      rw [LinearMap.trace_eq_matrix_trace F₃ stdM, Matrix.trace]
      let X : Matrix (Fin 3) (Fin 3) F₃ := x.val
      let Y : Matrix (Fin 3) (Fin 3) F₃ := y.val
      have hdiag : ∀ p : Fin 3 × Fin 3,
          LinearMap.toMatrix stdM stdM adM p p =
            (X * Y) p.fst p.fst - X p.fst p.fst * Y p.snd p.snd -
              Y p.fst p.fst * X p.snd p.snd + (Y * X) p.snd p.snd := by
        rintro ⟨a, b⟩
        rw [LinearMap.toMatrix_apply]
        have hrepr : ∀ A : Matrix (Fin 3) (Fin 3) F₃, stdM.repr A (a, b) = A a b := fun A => by
          simp [stdM, Matrix.stdBasis]
        rw [hrepr, Matrix.stdBasis_eq_single]
        change ⁅X, ⁅Y, Matrix.single a b (1 : F₃)⁆⁆ a b = _
        have hmul1 : ∀ (A : Matrix (Fin 3) (Fin 3) F₃) (r c : Fin 3),
            (A * Matrix.single a b (1 : F₃)) r c = if c = b then A r a else 0 := by
          intro A r c
          simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
          rw [Finset.sum_eq_single a]
          · by_cases hcb : c = b <;> simp [hcb, Ne.symm]
          · intro m _ hma; simp [hma.symm]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        have hmul2 : ∀ (A : Matrix (Fin 3) (Fin 3) F₃) (r c : Fin 3),
            (Matrix.single a b (1 : F₃) * A) r c = if r = a then A b c else 0 := by
          intro A r c
          simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
          rw [Finset.sum_eq_single b]
          · by_cases hra : r = a <;> simp [hra, Ne.symm]
          · intro m _ hmb; simp [hmb.symm]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        have hstep : ⁅X, ⁅Y, Matrix.single a b (1 : F₃)⁆⁆ =
            (X * Y) * Matrix.single a b 1 - X * Matrix.single a b 1 * Y -
              Y * Matrix.single a b 1 * X + Matrix.single a b 1 * (Y * X) := by
          change X * (Y * Matrix.single a b 1 - Matrix.single a b 1 * Y) -
            (Y * Matrix.single a b 1 - Matrix.single a b 1 * Y) * X = _
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          abel
        rw [hstep]
        simp only [Matrix.add_apply, Matrix.sub_apply, hmul1, hmul2, ↓reduceIte]
        have hmid : ∀ A B : Matrix (Fin 3) (Fin 3) F₃,
            (A * Matrix.single a b (1 : F₃) * B) a b = A a a * B b b := fun A B => by
          simp only [Matrix.mul_apply, hmul1]
          rw [Finset.sum_eq_single b]
          · simp
          · intro m _ hmb; simp [hmb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        rw [hmid X Y, hmid Y X]
      simp_rw [Matrix.diag_apply, hdiag, Fintype.sum_prod_type]
      have hx0 : x.val.trace = 0 := x.property
      have hy0 : y.val.trace = 0 := y.property
      have hxy : ∑ a : Fin 3, ∑ _b : Fin 3, (x.val * y.val) a a = 3 * (x.val * y.val).trace := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
          ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply]
      have hyx : ∑ _a : Fin 3, ∑ b : Fin 3, (y.val * x.val) b b = 3 * (y.val * x.val).trace := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
          Matrix.trace, Matrix.diag_apply]
      have htr_xy : ∑ a : Fin 3, ∑ b : Fin 3, x.val a a * y.val b b = 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        change x.val.trace * y.val.trace = 0
        rw [hx0, zero_mul]
      have htr_yx : ∑ a : Fin 3, ∑ b : Fin 3, y.val a a * x.val b b = 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        change y.val.trace * x.val.trace = 0
        rw [hy0, zero_mul]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hxy, hyx, htr_xy, htr_yx, h3]
      ring
    let e00 : Matrix (Fin 3) (Fin 3) F₃ := Matrix.single 0 0 1
    have he00_tr : trLin e00 = 1 := by
      change (Matrix.single (0 : Fin 3) 0 (1 : F₃)).trace = 1
      simp [Matrix.trace]
    have hcompl : IsCompl L.toSubmodule (F₃ ∙ e00) := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro A hAL hAe
        rcases Submodule.mem_span_singleton.mp hAe with ⟨c, rfl⟩
        have htr : trLin (c • e00) = 0 := hAL
        rw [map_smul, he00_tr, smul_eq_mul, mul_one] at htr
        rw [htr, zero_smul]
      · rw [codisjoint_iff, eq_top_iff]
        intro A _
        rw [Submodule.mem_sup]
        refine ⟨A - trLin A • e00, ?_, trLin A • e00,
          Submodule.smul_mem _ _ (Submodule.subset_span rfl), sub_add_cancel _ _⟩
        change trLin (A - trLin A • e00) = 0
        rw [map_sub, map_smul, he00_tr, smul_eq_mul, mul_one, sub_self]
    let bL : Module.Basis (Fin 8) F₃ L := Module.finBasisOfFinrankEq F₃ L hfin8
    let b9 : Fin 9 → Matrix (Fin 3) (Fin 3) F₃ := Fin.snoc (fun i => (bL i).val) e00
    have hb9_li : LinearIndependent F₃ b9 := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_castSucc] at hc
      simp only [b9, Fin.snoc_castSucc, Fin.snoc_last] at hc
      have hLmem : ∑ i : Fin 8, c i.castSucc • (bL i).val ∈ L.toSubmodule :=
        Submodule.sum_mem L.toSubmodule fun i _ => L.toSubmodule.smul_mem _ (bL i).property
      have hemem : c (Fin.last 8) • e00 ∈ F₃ ∙ e00 :=
        Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hc_last_vec : c (Fin.last 8) • e00 = 0 := by
        have hneg : c (Fin.last 8) • e00 = -(∑ i : Fin 8, c i.castSucc • (bL i).val) :=
          eq_neg_of_add_eq_zero_right hc
        exact (Submodule.mem_bot F₃).mp
          (hcompl.disjoint.le_bot ⟨hneg ▸ L.toSubmodule.neg_mem hLmem, hemem⟩)
      have hc_last : c (Fin.last 8) = 0 := by
        have h00 := congrFun (congrFun hc_last_vec 0) 0
        simpa [e00] using h00
      rw [hc_last_vec, add_zero] at hc
      have hL0 : (∑ i : Fin 8, c i.castSucc • bL i : L) = 0 := Subtype.ext (by
        have hcoe : L.incl.toLinearMap (∑ i : Fin 8, c i.castSucc • bL i) =
            ∑ i : Fin 8, c i.castSucc • (bL i).val := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
        exact hcoe.trans hc)
      intro k
      refine Fin.lastCases hc_last (fun i => ?_) k
      exact (Fintype.linearIndependent_iff.mp bL.linearIndependent) (fun j => c j.castSucc) hL0 i
    let bM : Module.Basis (Fin 9) F₃ (Matrix (Fin 3) (Fin 3) F₃) :=
      basisOfLinearIndependentOfCardEqFinrank hb9_li (by simp [Module.finrank_matrix])
    have hrepr_L : ∀ (z : L), bM.repr z.val (Fin.last 8) = 0 ∧
        ∀ i : Fin 8, bM.repr z.val i.castSucc = bL.repr z i := by
      intro z
      have hzeq : z.val = ∑ i : Fin 8, bL.repr z i • bM i.castSucc := by
        have h1 := bL.sum_repr z
        have h2 : L.incl.toLinearMap (∑ i : Fin 8, bL.repr z i • bL i) = z.val :=
          congrArg L.incl.toLinearMap h1
        rw [map_sum] at h2
        have h3 : ∑ i : Fin 8, bL.repr z i • (bL i).val = z.val := by
          simp_rw [map_smul] at h2
          exact h2
        simpa only [bM, coe_basisOfLinearIndependentOfCardEqFinrank, b9, Fin.snoc_castSucc] using
          h3.symm
      rw [hzeq, map_sum]
      refine ⟨?_, fun i => ?_⟩
      · change Finsupp.lapply (R := F₃) (Fin.last 8)
            (∑ i : Fin 8, bM.repr (bL.repr z i • bM i.castSucc)) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        change bM.repr (bL.repr z j • bM j.castSucc) (Fin.last 8) = 0
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
          ite_eq_right (fun h => Fin.castSucc_ne_last j h), smul_zero]
      · change Finsupp.lapply (R := F₃) i.castSucc
            (∑ j : Fin 8, bM.repr (bL.repr z j • bM j.castSucc)) = _
        rw [map_sum, Finset.sum_eq_single i]
        · change bM.repr (bL.repr z i • bM i.castSucc) i.castSucc = _
          rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
            smul_eq_mul, mul_one]
        · intro j _ hji
          change bM.repr (bL.repr z j • bM j.castSucc) i.castSucc = 0
          rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
            ite_eq_right (fun h => hji (Fin.castSucc_inj.mp h)), smul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [← htr_M, killingForm_apply_apply, LinearMap.trace_eq_matrix_trace F₃ bL,
      LinearMap.trace_eq_matrix_trace F₃ bM, Matrix.trace, Matrix.trace]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hlast0 : (LinearMap.toMatrix bM bM adM).diag (Fin.last 8) = 0 := by
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
      exact (hrepr_L ⟨adM (bM (Fin.last 8)), hadM_mem _⟩).left
    rw [hlast0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have hbi : bM i.castSucc = (bL i).val := by
      simp [bM, coe_basisOfLinearIndependentOfCardEqFinrank, b9]
    have hact : adM (bM i.castSucc) =
        (((LieAlgebra.ad F₃ L x).comp (LieAlgebra.ad F₃ L y)) (bL i)).val := by
      rw [hbi]; rfl
    rw [hact]
    exact ((hrepr_L (((LieAlgebra.ad F₃ L x).comp (LieAlgebra.ad F₃ L y)) (bL i))).right i).symm
  exact ⟨hfin8, hder1, hnot_solv, hkill_all⟩

/-- Concrete Cartan witnesses on Mathlib's explicit Lie algebras:
`LieAlgebra.SpecialLinear.sl (Fin 2) K` (`det κ = -128`, Killing, simple, `[L, L] = L`),
the 3-dimensional Heisenberg algebra `strictUpperTri K 3` (`lowerCentral 1 ≠ ⊥`,
`lowerCentral 2 = ⊥`, nilpotent, not semisimple, `κ = 0`), and modular
`LieAlgebra.SpecialLinear.sl (Fin 3) F₃` in characteristic `3` (`finrank = 8`, `[L, L] = L`,
non-solvable, `κ = 0`). -/
theorem cartan_sl2_heisenberg_and_sl3_charThree_witnesses (K : Type u) [Field K] [CharZero K] :
    (let v : Fin 3 → LieAlgebra.SpecialLinear.sl (Fin 2) K :=
       ![sl2BasisE K, sl2BasisF K, sl2BasisH K]
     let b : Matrix (Fin 3) (Fin 3) K :=
       Matrix.of fun i j => killingForm K (LieAlgebra.SpecialLinear.sl (Fin 2) K) (v i) (v j)
     b.det = -128 ∧
     LieAlgebra.IsKilling K (LieAlgebra.SpecialLinear.sl (Fin 2) K) ∧
     LieAlgebra.IsSimple K (LieAlgebra.SpecialLinear.sl (Fin 2) K) ∧
     LieAlgebra.derivedSeries K (LieAlgebra.SpecialLinear.sl (Fin 2) K) 1 = ⊤) ∧
    (LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 1 ≠ ⊥ ∧
     LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 2 = ⊥ ∧
     LieRing.IsNilpotent (strictUpperTri K 3) ∧
     ¬ LieAlgebra.HasTrivialRadical K (strictUpperTri K 3) ∧
     killingForm K (strictUpperTri K 3) = 0) ∧
    (∀ (F₃ : Type u) [Field F₃] [CharP F₃ 3],
      Module.finrank F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 8 ∧
      LieAlgebra.derivedSeries F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) 1 = ⊤ ∧
      ¬ LieAlgebra.IsSolvable (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) ∧
      killingForm F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 0) :=
  ⟨cartan_sl2_witness K, cartan_heisenberg_witness K, fun F₃ _ _ => cartan_sl3_charThree_witness F₃⟩

/-! ### 4. Complete `sl_2(K)` theory, Clebsch–Gordan, and `q`-binomial unimodality -/

/-- Chevalley-triple presentation of a representation of `LieAlgebra.SpecialLinear.sl (Fin 2) K` on
a `K`-vector space `V`, canonically equivalent to
`LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V` via `Sl2Rep.equivLieHom` (including
trivial `H = 0` representations). -/
structure Sl2Rep (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] where
  /-- Raising operator `E`. -/
  E : Module.End K V
  /-- Lowering operator `F`. -/
  F : Module.End K V
  /-- Cartan operator `H`. -/
  H : Module.End K V
  /-- Commutation relation `[H, E] = 2 E`. -/
  comm_H_E : H.comp E - E.comp H = (2 : K) • E
  /-- Commutation relation `[H, F] = -2 F`. -/
  comm_H_F : H.comp F - F.comp H = (-2 : K) • F
  /-- Commutation relation `[E, F] = H`. -/
  comm_E_F : E.comp F - F.comp E = H

/-- Integer weight space `V_w = ker(H - w · id)` of an `sl_2`-representation `ρ`. -/
@[expose] def Sl2Rep.weightSpace {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] (ρ : Sl2Rep K V) (w : ℤ) : Submodule K V :=
  LinearMap.ker (ρ.H - (w : K) • LinearMap.id)

/-- Subrepresentation predicate for a `K`-submodule `W` under `ρ`. -/
@[expose] def Sl2Rep.IsSubrep {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] (ρ : Sl2Rep K V) (W : Submodule K V) : Prop :=
  (∀ v ∈ W, ρ.E v ∈ W) ∧ (∀ v ∈ W, ρ.F v ∈ W) ∧ ∀ v ∈ W, ρ.H v ∈ W

/-- Lie-algebra homomorphism `LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V`
determined by an `Sl2Rep K V`. -/
@[expose] def Sl2Rep.toLieHom {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] (ρ : Sl2Rep K V) :
    LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V where
  toFun x := x.val 0 1 • ρ.E + x.val 1 0 • ρ.F + x.val 0 0 • ρ.H
  map_add' x y := by
    change (x.val + y.val) 0 1 • ρ.E + (x.val + y.val) 1 0 • ρ.F + (x.val + y.val) 0 0 • ρ.H = _
    simp only [Matrix.add_apply, add_smul]
    abel
  map_smul' c x := by
    change (c • x.val) 0 1 • ρ.E + (c • x.val) 1 0 • ρ.F + (c • x.val) 0 0 • ρ.H = _
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  map_lie' {x y} := by
    have htrX : x.val 0 0 + x.val 1 1 = 0 := by
      have hx := x.property; change x.val.trace = 0 at hx
      simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hx
    have htrY : y.val 0 0 + y.val 1 1 = 0 := by
      have hy := y.property; change y.val.trace = 0 at hy
      simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hy
    have hx11 : x.val 1 1 = -x.val 0 0 := eq_neg_of_add_eq_zero_right htrX
    have hy11 : y.val 1 1 = -y.val 0 0 := eq_neg_of_add_eq_zero_right htrY
    have h01 : ⁅x, y⁆.val 0 1 = 2 * (x.val 0 0 * y.val 0 1 - x.val 0 1 * y.val 0 0) := by
      change (x.val * y.val - y.val * x.val) 0 1 = _
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hx11, hy11]; ring
    have h10 : ⁅x, y⁆.val 1 0 = 2 * (x.val 1 0 * y.val 0 0 - x.val 0 0 * y.val 1 0) := by
      change (x.val * y.val - y.val * x.val) 1 0 = _
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hx11, hy11]; ring
    have h00 : ⁅x, y⁆.val 0 0 = x.val 0 1 * y.val 1 0 - x.val 1 0 * y.val 0 1 := by
      change (x.val * y.val - y.val * x.val) 0 0 = _
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hHE : ⁅ρ.H, ρ.E⁆ = (2 : K) • ρ.E := ρ.comm_H_E
    have hHF : ⁅ρ.H, ρ.F⁆ = (-2 : K) • ρ.F := ρ.comm_H_F
    have hEF : ⁅ρ.E, ρ.F⁆ = ρ.H := ρ.comm_E_F
    have hEH : ⁅ρ.E, ρ.H⁆ = (-2 : K) • ρ.E := by rw [← lie_skew, hHE, ← neg_smul]
    have hFH : ⁅ρ.F, ρ.H⁆ = (2 : K) • ρ.F := by rw [← lie_skew, hHF, ← neg_smul, neg_neg]
    have hFE : ⁅ρ.F, ρ.E⁆ = -ρ.H := by rw [← lie_skew, hEF]
    rw [h01, h10, h00]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
      hHE, hHF, hEF, hEH, hFH, hFE, smul_add, smul_neg, smul_smul, neg_smul]
    have hE : (2 * (x.val 0 0 * y.val 0 1 - x.val 0 1 * y.val 0 0)) • ρ.E =
        (y.val 0 1 * (x.val 0 0 * 2)) • ρ.E + (-(y.val 0 0 * (x.val 0 1 * 2))) • ρ.E := by
      rw [← add_smul]; congr 1; ring
    have hF : (2 * (x.val 1 0 * y.val 0 0 - x.val 0 0 * y.val 1 0)) • ρ.F =
        (y.val 0 0 * (x.val 1 0 * 2)) • ρ.F + (-(y.val 1 0 * (x.val 0 0 * 2))) • ρ.F := by
      rw [← add_smul]; congr 1; ring
    have hH : (x.val 0 1 * y.val 1 0 - x.val 1 0 * y.val 0 1) • ρ.H =
        (y.val 1 0 * x.val 0 1) • ρ.H + (-(y.val 0 1 * x.val 1 0)) • ρ.H := by
      rw [← add_smul]; congr 1; ring
    rw [hE, hF, hH, neg_smul, neg_smul, neg_smul]
    abel

/-- Extract an `Sl2Rep K V` from any Lie-algebra homomorphism
`LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V`. -/
@[expose] def Sl2Rep.ofLieHom {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V]
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) : Sl2Rep K V where
  E := φ (sl2BasisE K)
  F := φ (sl2BasisF K)
  H := φ (sl2BasisH K)
  comm_H_E := by
    change ⁅φ (sl2BasisH K), φ (sl2BasisE K)⁆ = (2 : K) • φ (sl2BasisE K)
    rw [← φ.map_lie, (sl2_brackets K).left, map_smul]
  comm_H_F := by
    change ⁅φ (sl2BasisH K), φ (sl2BasisF K)⁆ = (-2 : K) • φ (sl2BasisF K)
    rw [← φ.map_lie, (sl2_brackets K).right.left, map_smul]
  comm_E_F := by
    change ⁅φ (sl2BasisE K), φ (sl2BasisF K)⁆ = φ (sl2BasisH K)
    rw [← φ.map_lie, (sl2_brackets K).right.right]

/-- Canonical equivalence between `Sl2Rep K V` and Mathlib Lie-algebra homomorphisms
`LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V`. -/
@[expose] def Sl2Rep.equivLieHom (K : Type u) (V : Type v) [Field K]
    [AddCommGroup V] [Module K V] :
    Sl2Rep K V ≃ (LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) where
  toFun := Sl2Rep.toLieHom
  invFun := Sl2Rep.ofLieHom
  left_inv ρ := by
    cases ρ with
    | mk E F H h1 h2 h3 =>
      have hE : Sl2Rep.toLieHom ⟨E, F, H, h1, h2, h3⟩ (sl2BasisE K) = E := by
        simp [Sl2Rep.toLieHom, sl2BasisE]
      have hF : Sl2Rep.toLieHom ⟨E, F, H, h1, h2, h3⟩ (sl2BasisF K) = F := by
        simp [Sl2Rep.toLieHom, sl2BasisF]
      have hH : Sl2Rep.toLieHom ⟨E, F, H, h1, h2, h3⟩ (sl2BasisH K) = H := by
        simp [Sl2Rep.toLieHom, sl2BasisH]
      simp only [Sl2Rep.ofLieHom, hE, hF, hH]
  right_inv φ := by
    ext x v
    conv_rhs => rw [sl2_decomp x]
    simp only [Sl2Rep.toLieHom, Sl2Rep.ofLieHom, LieHom.coe_mk, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply]

/-- Extract an `Sl2Rep K V` from any Mathlib
`LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V`. -/
@[expose] def Sl2Rep.ofLieModule (K : Type u) (V : Type v) [Field K]
    [AddCommGroup V] [Module K V]
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V] : Sl2Rep K V :=
  Sl2Rep.ofLieHom (LieModule.toEnd K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V)

/-- A submodule `W` is an `Sl2Rep.IsSubrep` for `Sl2Rep.ofLieModule K V` iff it is invariant under
the full Mathlib `LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V` action. -/
theorem Sl2Rep.isSubrep_ofLieModule_iff {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V]
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (LieAlgebra.SpecialLinear.sl (Fin 2) K) V] (W : Submodule K V) :
    (Sl2Rep.ofLieModule K V).IsSubrep W ↔
      ∀ (x : LieAlgebra.SpecialLinear.sl (Fin 2) K), ∀ v ∈ W, ⁅x, v⁆ ∈ W := by
  refine ⟨fun ⟨hE, hF, hH⟩ x v hv => ?_, fun h => ⟨fun v hv => h (sl2BasisE K) v hv,
    fun v hv => h (sl2BasisF K) v hv, fun v hv => h (sl2BasisH K) v hv⟩⟩
  rw [sl2_decomp x, add_lie, add_lie, smul_lie, smul_lie, smul_lie]
  exact add_mem (add_mem (W.smul_mem _ (hE v hv)) (W.smul_mem _ (hF v hv)))
    (W.smul_mem _ (hH v hv))

private def sl2StdE (K : Type u) [Field K] (m : ℕ) : Module.End K (Fin (m + 1) → K) where
  toFun x j :=
    if h : j.val + 1 < m + 1 then (((j.val + 1) * (m - j.val) : ℕ) : K) * x ⟨j.val + 1, h⟩ else 0
  map_add' x y := by
    ext j
    by_cases hj : j.val + 1 < m + 1 <;>
      simp only [hj, ↓reduceDIte, Pi.add_apply, mul_add, add_zero]
  map_smul' c x := by
    ext j
    by_cases hj : j.val + 1 < m + 1 <;>
      simp only [hj, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm,
        mul_zero]

private def sl2StdF (K : Type u) [Field K] (m : ℕ) : Module.End K (Fin (m + 1) → K) where
  toFun x j := if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0
  map_add' x y := by
    ext j
    by_cases hj : 0 < j.val <;> simp only [hj, ↓reduceDIte, Pi.add_apply, add_zero]
  map_smul' c x := by
    ext j
    by_cases hj : 0 < j.val <;>
      simp only [hj, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zero]

private def sl2StdH (K : Type u) [Field K] (m : ℕ) : Module.End K (Fin (m + 1) → K) where
  toFun x j := (((m : ℤ) - 2 * (j.val : ℤ) : ℤ) : K) * x j
  map_add' x y := by
    ext j; simp [mul_add]
  map_smul' c x := by
    ext j; simp [mul_left_comm]

private lemma sl2Std_comm_H_E (K : Type u) [Field K] (m : ℕ) :
    (sl2StdH K m).comp (sl2StdE K m) - (sl2StdE K m).comp (sl2StdH K m) =
      (2 : K) • sl2StdE K m := by
  apply LinearMap.ext; intro x; ext j
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, sl2StdH, sl2StdE, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : j.val + 1 < m + 1
  · simp only [hj, ↓reduceDIte]
    push_cast
    ring
  · simp only [hj, ↓reduceDIte]
    ring

private lemma sl2Std_comm_H_F (K : Type u) [Field K] (m : ℕ) :
    (sl2StdH K m).comp (sl2StdF K m) - (sl2StdF K m).comp (sl2StdH K m) =
      (-2 : K) • sl2StdF K m := by
  apply LinearMap.ext; intro x; ext j
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, sl2StdH, sl2StdF, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : 0 < j.val
  · have hsub : ((j.val - 1 : ℕ) : K) = (j.val : K) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    simp only [hj, ↓reduceDIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hsub]
    ring
  · simp only [hj, ↓reduceDIte]
    ring

private lemma sl2StdF_sl2StdE_apply (K : Type u) [Field K] (m : ℕ)
    (x : Fin (m + 1) → K) (j : Fin (m + 1)) :
    sl2StdF K m (sl2StdE K m x) j =
      (j.val : K) * ((m : K) + 1 - (j.val : K)) * x j := by
  simp only [sl2StdF, sl2StdE, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : 0 < j.val
  · have hlt : j.val - 1 + 1 < m + 1 := by omega
    have hidx : (⟨j.val - 1 + 1, hlt⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp only; omega)
    have hsub : ((m - (j.val - 1) : ℕ) : K) = (m : K) + 1 - (j.val : K) := by
      have h1' : m - (j.val - 1) = m + 1 - j.val := by omega
      rw [h1', Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hj1 : j.val - 1 + 1 = j.val := by omega
    rw [dite_eq_left hj, dite_eq_left hlt, hidx, Nat.cast_mul, hj1, hsub]
  · have hj0 : j.val = 0 := by omega
    rw [dite_eq_right hj, hj0, Nat.cast_zero, zero_mul, zero_mul]

private lemma sl2Std_comm_E_F (K : Type u) [Field K] (m : ℕ) :
    (sl2StdE K m).comp (sl2StdF K m) - (sl2StdF K m).comp (sl2StdE K m) = sl2StdH K m := by
  apply LinearMap.ext; intro x; ext j
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply]
  rw [sl2StdF_sl2StdE_apply]
  simp only [sl2StdE, sl2StdF, sl2StdH, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : (if h : j.val + 1 < m + 1 then
      (((j.val + 1) * (m - j.val) : ℕ) : K) *
        (if h' : 0 < j.val + 1 then x ⟨j.val + 1 - 1, by omega⟩ else 0) else 0) =
      (((j.val + 1 : K) * ((m : K) - (j.val : K))) * x j) := by
    by_cases hj : j.val + 1 < m + 1
    · have hpos : 0 < j.val + 1 := Nat.succ_pos _
      have hidx : (⟨j.val + 1 - 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp only; omega)
      rw [dite_eq_left hj, dite_eq_left hpos, hidx, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (by omega : j.val ≤ m)]
    · have hjm : j.val = m := by omega
      rw [dite_eq_right hj, hjm, sub_self, mul_zero, zero_mul]
  rw [h1]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  ring

/-- Standard `(m + 1)`-dimensional irreducible `sl_2(K)`-representation `V(m)` in the integral
Chevalley basis (`H e_j = (m - 2j) e_j`, `F e_j = e_{j + 1}`, `E e_j = j(m + 1 - j) e_{j - 1}`). -/
def sl2StdRep (K : Type u) [Field K] (m : ℕ) : Sl2Rep K (Fin (m + 1) → K) where
  E := sl2StdE K m
  F := sl2StdF K m
  H := sl2StdH K m
  comm_H_E := sl2Std_comm_H_E K m
  comm_H_F := sl2Std_comm_H_F K m
  comm_E_F := sl2Std_comm_E_F K m

/-- Coordinate action of the raising operator `E` on `sl2StdRep K m`. -/
@[simp] theorem sl2StdRep_E_apply (K : Type u) [Field K] (m : ℕ)
    (x : Fin (m + 1) → K) (j : Fin (m + 1)) :
    (sl2StdRep K m).E x j =
      if h : j.val + 1 < m + 1 then
        (((j.val + 1) * (m - j.val) : ℕ) : K) * x ⟨j.val + 1, h⟩
      else 0 := by
  dsimp only [sl2StdRep, sl2StdE]
  rfl

/-- Coordinate action of the lowering operator `F` on `sl2StdRep K m`. -/
@[simp] theorem sl2StdRep_F_apply (K : Type u) [Field K] (m : ℕ)
    (x : Fin (m + 1) → K) (j : Fin (m + 1)) :
    (sl2StdRep K m).F x j = if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0 := by
  dsimp only [sl2StdRep, sl2StdF]
  rfl

/-- Coordinate action of the Cartan operator `H` on `sl2StdRep K m`. -/
@[simp] theorem sl2StdRep_H_apply (K : Type u) [Field K] (m : ℕ)
    (x : Fin (m + 1) → K) (j : Fin (m + 1)) :
    (sl2StdRep K m).H x j = (((m : ℤ) - 2 * (j.val : ℤ) : ℤ) : K) * x j := by
  dsimp only [sl2StdRep, sl2StdH]
  rfl

/-- Irreducibility and exact weight-space decomposition of `sl2StdRep K m` over every
characteristic-zero field `K`. -/
theorem sl2StdRep_irred_and_weights (K : Type u) [Field K] [CharZero K] (m : ℕ) :
    (∀ W : Submodule K (Fin (m + 1) → K), (sl2StdRep K m).IsSubrep W → W = ⊥ ∨ W = ⊤) ∧
    (∀ j : Fin (m + 1),
      Module.finrank K ((sl2StdRep K m).weightSpace ((m : ℤ) - 2 * (j.val : ℤ))) = 1) ∧
    ∀ w : ℤ, (¬ ∃ j : Fin (m + 1), w = (m : ℤ) - 2 * (j.val : ℤ)) →
      (sl2StdRep K m).weightSpace w = ⊥ := by
  have hmem_wt : ∀ (w : ℤ) (x : Fin (m + 1) → K),
      x ∈ (sl2StdRep K m).weightSpace w ↔
        ∀ j : Fin (m + 1), (((m : ℤ) - 2 * (j.val : ℤ) - w : ℤ) : K) * x j = 0 := by
    intro w x
    simp only [Sl2Rep.weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sl2StdRep, sl2StdH, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    refine forall_congr' fun j => ?_
    simp only [Int.cast_sub, sub_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro W hW
    by_cases hWbot : W = ⊥
    · exact Or.inl hWbot
    · right
      obtain ⟨v, hvW, hv0⟩ : ∃ v ∈ W, v ≠ 0 := by
        by_contra hnone; push Not at hnone
        exact hWbot (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot K).mpr (hnone x hx))
      -- Induct downward on the maximum index `k` with `v k ≠ 0` to reach `Pi.single 0 1 ∈ W`.
      have hreach0 : ∀ k : ℕ, (hk : k < m + 1) →
          ∀ u ∈ W, u ⟨k, hk⟩ ≠ 0 → (∀ j : Fin (m + 1), k < j.val → u j = 0) →
          Pi.single (0 : Fin (m + 1)) (1 : K) ∈ W := by
        intro k
        induction k with
        | zero =>
          intro _ u huW hu0 htop
          have hu_eq : u = u 0 • Pi.single (0 : Fin (m + 1)) (1 : K) := by
            ext j
            by_cases hj : j.val = 0
            · have hjeq : j = 0 := Fin.ext hj
              subst hjeq; simp
            · rw [htop j (by omega), Pi.smul_apply, Pi.single_apply,
                ite_eq_right (fun h => hj (congrArg Fin.val h)), smul_zero]
          have hu0' : u 0 ≠ 0 := hu0
          have := W.smul_mem (u 0)⁻¹ (hu_eq ▸ huW)
          rwa [smul_smul, inv_mul_cancel₀ hu0', one_smul] at this
        | succ k ih =>
          intro hk u huW huk htop
          have hEu : (sl2StdRep K m).E u ∈ W := hW.left u huW
          have hEuk : (sl2StdRep K m).E u ⟨k, by omega⟩ ≠ 0 := by
            change (if h : k + 1 < m + 1 then
                (((k + 1) * (m - k) : ℕ) : K) * u ⟨k + 1, h⟩ else 0) ≠ 0
            rw [dite_eq_left hk]
            have hpos : 0 < (k + 1) * (m - k) := Nat.mul_pos (Nat.succ_pos k) (by omega)
            exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)) huk
          have hEtop : ∀ j : Fin (m + 1), k < j.val → (sl2StdRep K m).E u j = 0 := by
            intro j hj
            change (if h : j.val + 1 < m + 1 then
                (((j.val + 1) * (m - j.val) : ℕ) : K) * u ⟨j.val + 1, h⟩ else 0) = 0
            split_ifs with hlt
            · rw [htop ⟨j.val + 1, hlt⟩ (by dsimp only; omega), mul_zero]
            · rfl
          exact ih (by omega) _ hEu hEuk hEtop
      classical
      let S : Finset (Fin (m + 1)) := Finset.univ.filter fun j => v j ≠ 0
      have hSne : S.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hv0
        ext j
        by_contra hj
        exact Finset.notMem_empty j (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      let kmax := S.max' hSne
      have hkmax_mem : v kmax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).right
      have hkmax_top : ∀ j : Fin (m + 1), kmax.val < j.val → v j = 0 := by
        intro j hj
        by_contra hvj
        have hle := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩)
        exact absurd (Fin.le_def.mp hle) (by omega)
      have he0 : Pi.single (0 : Fin (m + 1)) (1 : K) ∈ W :=
        hreach0 kmax.val kmax.isLt v hvW hkmax_mem hkmax_top
      have hall : ∀ j : ℕ, (hj : j < m + 1) → Pi.single (⟨j, hj⟩ : Fin (m + 1)) (1 : K) ∈ W := by
        intro j
        induction j with
        | zero => intro _; exact he0
        | succ j ih =>
          intro hj
          have hF : (sl2StdRep K m).F (Pi.single (⟨j, by omega⟩ : Fin (m + 1)) (1 : K)) =
              Pi.single (⟨j + 1, hj⟩ : Fin (m + 1)) (1 : K) := by
            ext r
            simp only [sl2StdRep, sl2StdF, LinearMap.coe_mk, AddHom.coe_mk]
            by_cases hr : 0 < r.val
            · simp only [hr, ↓reduceDIte, Pi.single_apply]
              by_cases heq : r = ⟨j + 1, hj⟩
              · subst heq; simp
              · have hne : (⟨r.val - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨j, by omega⟩ := fun h =>
                  heq (Fin.ext (by have := congrArg Fin.val h; dsimp only at this ⊢; omega))
                simp [heq, hne]
            · have hne : r ≠ ⟨j + 1, hj⟩ := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              simp [hr, hne]
          rw [← hF]
          exact hW.right.left _ (ih (by omega))
      rw [eq_top_iff]
      intro x _
      have hx : x = ∑ j : Fin (m + 1), x j • Pi.single j (1 : K) := by
        ext r
        simp [Pi.single_apply]
      rw [hx]
      exact Submodule.sum_mem W fun j _ => W.smul_mem _ (hall j.val j.isLt)
  · intro j
    have heq : (sl2StdRep K m).weightSpace ((m : ℤ) - 2 * (j.val : ℤ)) =
        K ∙ Pi.single j (1 : K) := by
      ext x
      rw [hmem_wt, Submodule.mem_span_singleton]
      constructor
      · intro hx
        refine ⟨x j, ?_⟩
        ext r
        by_cases hr : r = j
        · subst hr; simp
        · have hne : (((m : ℤ) - 2 * (r.val : ℤ) - ((m : ℤ) - 2 * (j.val : ℤ)) : ℤ) : K) ≠ 0 := by
            rw [Int.cast_ne_zero]
            have : r.val ≠ j.val := fun h => hr (Fin.ext h)
            omega
          have hxr : x r = 0 := (mul_eq_zero.mp (hx r)).resolve_left hne
          simp [hr, hxr]
      · rintro ⟨c, rfl⟩ r
        by_cases hr : r = j
        · subst hr; simp
        · simp [hr]
    rw [heq]
    exact finrank_span_singleton (fun (h : (Pi.single j (1 : K) : Fin (m + 1) → K) = 0) =>
      (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h j))
  · intro w hnot
    rw [eq_bot_iff]
    intro x hx
    rw [hmem_wt] at hx
    rw [Submodule.mem_bot]
    ext j
    have hne : (((m : ℤ) - 2 * (j.val : ℤ) - w : ℤ) : K) ≠ 0 := by
      rw [Int.cast_ne_zero]
      intro h0
      exact hnot ⟨j, by omega⟩
    exact (mul_eq_zero.mp (hx j)).resolve_left hne

/-! #### Internal `sl_2(K)` representation theory: ladder, Casimir, Weyl, Hard Lefschetz -/

private lemma sl2_H_E_apply {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (ρ : Sl2Rep K V) (v : V) :
    ρ.H (ρ.E v) = ρ.E (ρ.H v) + (2 : K) • ρ.E v := by
  have h := LinearMap.congr_fun ρ.comm_H_E v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
  exact eq_add_of_sub_eq' h

private lemma sl2_H_F_apply {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (ρ : Sl2Rep K V) (v : V) :
    ρ.H (ρ.F v) = ρ.F (ρ.H v) - (2 : K) • ρ.F v := by
  have h := LinearMap.congr_fun ρ.comm_H_F v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
  exact eq_sub_of_add_eq (by
    calc ρ.H (ρ.F v) + (2 : K) • ρ.F v
        = (ρ.H (ρ.F v) - ρ.F (ρ.H v)) + ρ.F (ρ.H v) + (2 : K) • ρ.F v := by abel
      _ = (-2 : K) • ρ.F v + ρ.F (ρ.H v) + (2 : K) • ρ.F v := by rw [h]
      _ = ρ.F (ρ.H v) := by module)

private lemma sl2_E_F_apply {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (ρ : Sl2Rep K V) (v : V) :
    ρ.E (ρ.F v) = ρ.F (ρ.E v) + ρ.H v := by
  have h := LinearMap.congr_fun ρ.comm_E_F v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
  exact eq_add_of_sub_eq' h

private lemma sl2_H_pow_E {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (ρ : Sl2Rep K V) {v : V} {μ : K} (hv : ρ.H v = μ • v) (k : ℕ) :
    ρ.H ((ρ.E ^ k) v) = (μ + 2 * (k : K)) • (ρ.E ^ k) v := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, sl2_H_E_apply, ih, map_smul,
      ← add_smul]
    congr 1
    push_cast; ring

private lemma sl2_H_pow_F {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (ρ : Sl2Rep K V) {v : V} {μ : K} (hv : ρ.H v = μ • v) (k : ℕ) :
    ρ.H ((ρ.F ^ k) v) = (μ - 2 * (k : K)) • (ρ.F ^ k) v := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, sl2_H_F_apply, ih, map_smul,
      ← sub_smul]
    congr 1
    push_cast; ring

private lemma sl2_E_pow_F_succ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (ρ : Sl2Rep K V) {v : V} {μ : K} (hvH : ρ.H v = μ • v) (hvE : ρ.E v = 0) (k : ℕ) :
    ρ.E ((ρ.F ^ (k + 1)) v) = (((k : K) + 1) * (μ - (k : K))) • (ρ.F ^ k) v := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Nat.cast_zero, sub_zero, one_mul, sl2_E_F_apply,
      hvE, map_zero, hvH]
    rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, sl2_E_F_apply, ih, map_smul,
      sl2_H_pow_F ρ hvH (k + 1)]
    have hpow : ρ.F ((ρ.F ^ k) v) = (ρ.F ^ (k + 1)) v := by
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [hpow, ← add_smul]
    congr 1
    push_cast; ring

private lemma linearIndependent_pow_of_eigenvector_step {K : Type u} {V : Type v}
    [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {H T : Module.End K V} {v : V} {μ δ : K} (hδ : δ ≠ 0)
    (hstep : ∀ k : ℕ, H ((T ^ k) v) = (μ + δ * (k : K)) • (T ^ k) v)
    {N : ℕ} (hne : ∀ i : Fin N, (T ^ i.val) v ≠ 0) :
    LinearIndependent K (fun i : Fin N => (T ^ i.val) v) := by
  have hinj : Function.Injective (fun i : Fin N => μ + δ * (i.val : K)) := by
    intro i j h
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ hδ (add_left_cancel h)))
  exact ((Module.End.eigenspaces_iSupIndep H).comp hinj).linearIndependent _
    (fun i => Module.End.mem_eigenspace_iff.mpr (hstep i.val)) hne

private lemma exists_pow_ne_zero_and_succ_eq_zero {K : Type u} {V : Type v}
    [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {H T : Module.End K V} {v : V} {μ δ : K} (hv : v ≠ 0) (hδ : δ ≠ 0)
    (hstep : ∀ k : ℕ, H ((T ^ k) v) = (μ + δ * (k : K)) • (T ^ k) v) :
    ∃ r : ℕ, (T ^ r) v ≠ 0 ∧ (T ^ (r + 1)) v = 0 := by
  by_contra hnone; push Not at hnone
  have hall : ∀ k : ℕ, (T ^ k) v ≠ 0 := fun k => by
    induction k with
    | zero => simpa using hv
    | succ k ih => exact hnone k ih
  have hli := linearIndependent_pow_of_eigenvector_step hδ hstep
    (N := Module.finrank K V + 1) (fun i => hall i.val)
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

private lemma sl2_highest_weight_ladder_length {K : Type u} {V : Type v} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Sl2Rep K V) {v₀ : V} {μ : K} (hv₀_ne : v₀ ≠ 0) (hv₀_H : ρ.H v₀ = μ • v₀)
    (hv₀_E : ρ.E v₀ = 0) :
    ∃ m : ℕ, (ρ.F ^ m) v₀ ≠ 0 ∧ (ρ.F ^ (m + 1)) v₀ = 0 ∧ μ = (m : K) := by
  obtain ⟨m, hm_ne, hm_zero⟩ :=
    exists_pow_ne_zero_and_succ_eq_zero hv₀_ne (by norm_num : (-2 : K) ≠ 0)
      (fun k => by rw [sl2_H_pow_F ρ hv₀_H k]; congr 1; ring)
  have hE0 := sl2_E_pow_F_succ ρ hv₀_H hv₀_E m
  rw [hm_zero, map_zero] at hE0
  have hcoef := (smul_eq_zero.mp hE0.symm).resolve_right hm_ne
  have hm1 : (m : K) + 1 ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  exact ⟨m, hm_ne, hm_zero, sub_eq_zero.mp ((mul_eq_zero.mp hcoef).resolve_left hm1)⟩

private lemma sl2_exists_int_eigenvalue_over_algClosed {K : Type u} {V : Type v} [Field K]
    [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Sl2Rep K V) {v : V} {μ : K} (hv : v ≠ 0) (hvH : ρ.H v = μ • v) :
    ∃ w : ℤ, μ = (w : K) := by
  -- Step 1: find `r` with `(ρ.E ^ r) v ≠ 0` and `(ρ.E ^ (r + 1)) v = 0`.
  obtain ⟨r, hr_ne, hr_zero⟩ :=
    exists_pow_ne_zero_and_succ_eq_zero hv (by norm_num : (2 : K) ≠ 0) (sl2_H_pow_E ρ hvH)
  let v₀ := (ρ.E ^ r) v
  have hv₀_H : ρ.H v₀ = (μ + 2 * (r : K)) • v₀ := sl2_H_pow_E ρ hvH r
  have hv₀_E : ρ.E v₀ = 0 := by
    change ρ.E ((ρ.E ^ r) v) = 0
    rwa [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
  -- Step 2: highest weight of `v₀` is a nonnegative integer `m`.
  obtain ⟨m, _, _, hm_eq⟩ := sl2_highest_weight_ladder_length ρ hr_ne hv₀_H hv₀_E
  refine ⟨(m : ℤ) - 2 * (r : ℤ), ?_⟩
  push_cast
  linear_combination hm_eq

/-- Every nontrivial finite-dimensional `sl_2(K)`-representation over ANY `[Field K] [CharZero K]`
has an integer `H`-eigenvalue directly in `K` (by descending from `AlgebraicClosure K`). -/
private lemma sl2_exists_int_eigenvector {K : Type u} {V : Type v} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Sl2Rep K V) (hne : Nontrivial V) :
    ∃ (w : ℤ) (v : V), v ≠ 0 ∧ ρ.H v = (w : K) • v := by
  let Kbar := AlgebraicClosure K
  let ι : K →+* Kbar := algebraMap K Kbar
  let d := Module.finrank K V
  let b : Module.Basis (Fin d) K V := Module.finBasis K V
  let toMat : Module.End K V ≃ₐ[K] Matrix (Fin d) (Fin d) K := LinearMap.toMatrixAlgEquiv b
  let mapEnd : Module.End K V →+* Module.End Kbar (Fin d → Kbar) :=
    (Matrix.toLinAlgEquiv' (R := Kbar) (n := Fin d)).toRingHom.comp
      ((RingHom.mapMatrix (m := Fin d) ι).comp toMat.toRingHom)
  have hmap_smul : ∀ (c : K) (f : Module.End K V), mapEnd (c • f) = ι c • mapEnd f := by
    intro c f
    apply LinearMap.ext; intro x; ext i
    change ((toMat (c • f)).map ι).mulVec x i = ι c * ((toMat f).map ι).mulVec x i
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.map_apply, map_smul,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, mul_assoc]
  let ρbar : Sl2Rep Kbar (Fin d → Kbar) :=
    { E := mapEnd ρ.E
      F := mapEnd ρ.F
      H := mapEnd ρ.H
      comm_H_E := by
        have h := congrArg mapEnd ρ.comm_H_E
        rw [map_sub, hmap_smul, map_ofNat] at h
        simpa only [← Module.End.mul_eq_comp, map_mul] using h
      comm_H_F := by
        have h := congrArg mapEnd ρ.comm_H_F
        rw [map_sub, hmap_smul, map_neg, map_ofNat] at h
        simpa only [← Module.End.mul_eq_comp, map_mul] using h
      comm_E_F := by
        have h := congrArg mapEnd ρ.comm_E_F
        rw [map_sub] at h
        simpa only [← Module.End.mul_eq_comp, map_mul] using h }
  have hd_pos : 0 < d := Module.finrank_pos
  have hnt_bar : Nontrivial (Fin d → Kbar) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    infer_instance
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ρbar.H
  obtain ⟨vbar, hvbar_mem, hvbar_ne⟩ := hμ.exists_hasEigenvector
  have hvbar_eq : ρbar.H vbar = μ • vbar := Module.End.mem_eigenspace_iff.mp hvbar_mem
  obtain ⟨w, rfl⟩ := sl2_exists_int_eigenvalue_over_algClosed ρbar hvbar_ne hvbar_eq
  -- Show `ker (ρ.H - (w : K) • id)` is nontrivial since `det (toMat ρ.H - w · I) = 0`.
  have hker_bar_nt : LinearMap.ker (ρbar.H - (w : Kbar) • LinearMap.id) ≠ ⊥ := by
    intro hbot
    have hm : vbar ∈ LinearMap.ker (ρbar.H - (w : Kbar) • LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        hvbar_eq, sub_self]
    rw [hbot, Submodule.mem_bot] at hm
    exact hvbar_ne hm
  have hdet0_bar : ((toMat ρ.H - (w : K) • 1).map ι).det = 0 := by
    have hmap_sub : ρbar.H - (w : Kbar) • LinearMap.id =
        Matrix.toLinAlgEquiv' ((toMat ρ.H - (w : K) • 1).map ι) := by
      have h1 : mapEnd (ρ.H - (w : K) • LinearMap.id) = ρbar.H - (w : Kbar) • LinearMap.id := by
        rw [map_sub, hmap_smul, map_intCast]
        have hid : mapEnd LinearMap.id = LinearMap.id := map_one mapEnd
        rw [hid]
      rw [← h1]
      have h2 : toMat (ρ.H - (w : K) • LinearMap.id) = toMat ρ.H - (w : K) • 1 := by
        rw [map_sub, map_smul, show toMat LinearMap.id = 1 from map_one toMat]
      change Matrix.toLinAlgEquiv' ((toMat (ρ.H - (w : K) • LinearMap.id)).map ι) = _
      rw [h2]
    rw [hmap_sub] at hker_bar_nt
    by_contra hne_det
    have hunit : IsUnit ((toMat ρ.H - (w : K) • 1).map ι).det := isUnit_iff_ne_zero.mpr hne_det
    have hker_bot :
        LinearMap.ker (Matrix.toLinAlgEquiv' ((toMat ρ.H - (w : K) • 1).map ι)) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      have hmul : ((toMat ρ.H - (w : K) • 1).map ι).mulVec x =
          ((toMat ρ.H - (w : K) • 1).map ι).mulVec y := hxy
      let M := ((toMat ρ.H - (w : K) • 1).map ι)
      have hinv := congrArg M⁻¹.mulVec hmul
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
        Matrix.one_mulVec, Matrix.one_mulVec] at hinv
      exact hinv
    exact hker_bar_nt hker_bot
  have hdet0 : (toMat ρ.H - (w : K) • 1).det = 0 := by
    have hmap_det : ι (toMat ρ.H - (w : K) • 1).det = ((toMat ρ.H - (w : K) • 1).map ι).det := by
      rw [RingHom.map_det]; rfl
    rw [hdet0_bar] at hmap_det
    exact ι.injective (hmap_det.trans (map_zero ι).symm)
  let fH : Module.End K V := ρ.H - (w : K) • LinearMap.id
  have hker_ne : LinearMap.ker fH ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective fH := LinearMap.ker_eq_bot.mp hbot
    have hbij : Function.Bijective fH :=
      ⟨hinj, LinearMap.surjective_of_injective hinj⟩
    let e : V ≃ₗ[K] V := LinearEquiv.ofBijective fH hbij
    have hmat_inv : (toMat ρ.H - (w : K) • 1) * toMat e.symm.toLinearMap = 1 := by
      have h1 : toMat e.toLinearMap = toMat ρ.H - (w : K) • 1 := by
        change toMat fH = _
        simp only [fH, map_sub, map_smul, show toMat LinearMap.id = 1 from map_one toMat]
      rw [← h1, ← map_mul]
      have hcomp : e.toLinearMap * e.symm.toLinearMap = 1 := by
        apply LinearMap.ext; intro x
        change e (e.symm x) = x
        exact e.apply_symm_apply x
      rw [hcomp, map_one]
    have hdet1 := congrArg Matrix.det hmat_inv
    rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_one] at hdet1
    exact zero_ne_one hdet1
  obtain ⟨v, hv_mem, hv_ne⟩ : ∃ v : V, v ∈ LinearMap.ker fH ∧ v ≠ 0 := by
    by_contra hnone
    exact hker_ne (eq_bot_iff.mpr fun x hx => by
      by_contra hx0
      exact hnone ⟨x, hx, hx0⟩)
  refine ⟨w, v, hv_ne, ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv_mem
  exact sub_eq_zero.mp hv_mem

/-- Any nonzero highest-weight vector `v₀` (`ρ.H v₀ = μ • v₀`, `ρ.E v₀ = 0`) generates an
irreducible cyclic subrepresentation isomorphic to `sl2StdRep K m` with `μ = m`. -/
private lemma sl2_subrep_of_highest_weight_vector {K : Type u} {V : Type v} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Sl2Rep K V) {v₀ : V} {μ : K} (hv₀_ne : v₀ ≠ 0) (hv₀_H : ρ.H v₀ = μ • v₀)
    (hv₀_E : ρ.E v₀ = 0) :
    ∃ (m : ℕ) (W : Submodule K V) (φ : (Fin (m + 1) → K) ≃ₗ[K] W),
      μ = (m : K) ∧
      v₀ ∈ W ∧
      ρ.IsSubrep W ∧
      (∀ x, (φ ((sl2StdRep K m).E x)).val = ρ.E (φ x).val) ∧
      (∀ x, (φ ((sl2StdRep K m).F x)).val = ρ.F (φ x).val) ∧
      (∀ x, (φ ((sl2StdRep K m).H x)).val = ρ.H (φ x).val) := by
  obtain ⟨m, hm_ne, hm_zero, hμ_eq⟩ := sl2_highest_weight_ladder_length ρ hv₀_ne hv₀_H hv₀_E
  have hv₀_Hm : ρ.H v₀ = (m : K) • v₀ := hμ_eq ▸ hv₀_H
  have hall_ne : ∀ j : Fin (m + 1), (ρ.F ^ j.val) v₀ ≠ 0 := by
    intro j h0
    have hpow : (ρ.F ^ m) v₀ = (ρ.F ^ (m - j.val)) ((ρ.F ^ j.val) v₀) := by
      have hm_eq : m = (m - j.val) + j.val :=
        (Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)).symm
      conv_lhs => rw [hm_eq, pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [h0, map_zero] at hpow
    exact hm_ne hpow
  let vecs : Fin (m + 1) → V := fun j => (ρ.F ^ j.val) v₀
  have hli : LinearIndependent K vecs :=
    linearIndependent_pow_of_eigenvector_step (by norm_num : (-2 : K) ≠ 0)
      (fun k => by rw [sl2_H_pow_F ρ hv₀_Hm k]; congr 1; ring) hall_ne
  let f : (Fin (m + 1) → K) →ₗ[K] V :=
    { toFun := fun x => ∑ j : Fin (m + 1), x j • vecs j
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hf_E : ∀ x, f ((sl2StdRep K m).E x) = ρ.E (f x) := by
    intro x
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, sl2StdRep, sl2StdE]
    have hsplit : ∑ j : Fin (m + 1), x j • ρ.E (vecs j) =
        ∑ j : Fin (m + 1),
          (if h : j.val + 1 < m + 1 then
            (((j.val + 1) * (m - j.val) : ℕ) : K) * x ⟨j.val + 1, h⟩ else 0) • vecs j := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0 : ρ.E (vecs 0) = 0 := by simpa [vecs] using hv₀_E
      rw [h0, smul_zero, zero_add]
      have hlast : (if h : (Fin.last m).val + 1 < m + 1 then
          ((((Fin.last m).val + 1) * (m - (Fin.last m).val) : ℕ) : K) *
            x ⟨(Fin.last m).val + 1, h⟩ else 0) • vecs (Fin.last m) = 0 := by
        simp
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : j.castSucc.val + 1 < m + 1 := by simp
      rw [dite_eq_left hlt]
      have hidx : (⟨j.castSucc.val + 1, hlt⟩ : Fin (m + 1)) = j.succ := Fin.ext (by simp)
      rw [hidx]
      have hEj : ρ.E (vecs j.succ) = (((j.val + 1) * (m - j.val) : ℕ) : K) • vecs j.castSucc := by
        change ρ.E ((ρ.F ^ (j.val + 1)) v₀) = _
        rw [sl2_E_pow_F_succ ρ hv₀_Hm hv₀_E j.val]
        congr 1
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : j.val ≤ m)]
      rw [hEj, smul_smul, mul_comm]
      rfl
    exact hsplit.symm
  have hf_F : ∀ x, f ((sl2StdRep K m).F x) = ρ.F (f x) := by
    intro x
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, sl2StdRep, sl2StdF]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : (if h : 0 < (0 : Fin (m + 1)).val then
        x ⟨(0 : Fin (m + 1)).val - 1, by omega⟩ else 0) • vecs 0 = 0 := by simp
    have hlast : ρ.F (vecs (Fin.last m)) = 0 := by
      change ρ.F ((ρ.F ^ m) v₀) = 0
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
      exact hm_zero
    rw [h0, zero_add, hlast, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpos : 0 < j.succ.val := Nat.succ_pos j.val
    rw [dite_eq_left hpos]
    have hidx : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := Fin.ext (by simp)
    rw [hidx]
    congr 1
    change (ρ.F ^ (j.val + 1)) v₀ = ρ.F ((ρ.F ^ j.val) v₀)
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
  have hf_H : ∀ x, f ((sl2StdRep K m).H x) = ρ.H (f x) := by
    intro x
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, sl2StdRep, sl2StdH]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sl2_H_pow_F ρ hv₀_Hm j.val, smul_smul, mul_comm]
    congr 2
    simp
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    ext j
    exact Fintype.linearIndependent_iff.mp hli x hx j
  let W := LinearMap.range f
  let φ : (Fin (m + 1) → K) ≃ₗ[K] W := LinearEquiv.ofInjective f hf_inj
  have hv₀_mem : v₀ ∈ W := by
    refine ⟨Pi.single 0 (1 : K), ?_⟩
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single 0]
    · simp [vecs]
    · intro j _ hj; simp [hj]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  refine ⟨m, W, φ, hμ_eq, hv₀_mem, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨(sl2StdRep K m).E x, hf_E x⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨(sl2StdRep K m).F x, hf_F x⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨(sl2StdRep K m).H x, hf_H x⟩
  · intro x; exact hf_E x
  · intro x; exact hf_F x
  · intro x; exact hf_H x

/-- Every nontrivial finite-dimensional `sl_2(K)`-representation over `[CharZero K]` contains an
irreducible cyclic highest-weight subrepresentation isomorphic to `sl2StdRep K m`. -/
private lemma sl2_exists_highest_weight_subrep {K : Type u} {V : Type v} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Sl2Rep K V) (hne : Nontrivial V) :
    ∃ (m : ℕ) (W : Submodule K V) (φ : (Fin (m + 1) → K) ≃ₗ[K] W),
      ρ.IsSubrep W ∧
      (∀ x, (φ ((sl2StdRep K m).E x)).val = ρ.E (φ x).val) ∧
      (∀ x, (φ ((sl2StdRep K m).F x)).val = ρ.F (φ x).val) ∧
      (∀ x, (φ ((sl2StdRep K m).H x)).val = ρ.H (φ x).val) := by
  obtain ⟨w, v, hv_ne, hvH⟩ := sl2_exists_int_eigenvector ρ hne
  have hex_r : ∃ r : ℕ, (ρ.E ^ r) v ≠ 0 ∧ (ρ.E ^ (r + 1)) v = 0 :=
    exists_pow_ne_zero_and_succ_eq_zero hv_ne (by norm_num : (2 : K) ≠ 0) (sl2_H_pow_E ρ hvH)
  rcases hex_r with ⟨r, hr_ne, hr_zero⟩
  have hv₀_E : ρ.E ((ρ.E ^ r) v) = 0 := by
    rwa [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
  obtain ⟨m, W, φ, _, _, hsub, hE, hF, hH⟩ :=
    sl2_subrep_of_highest_weight_vector ρ hr_ne (sl2_H_pow_E ρ hvH r) hv₀_E
  exact ⟨m, W, φ, hsub, hE, hF, hH⟩

/-- Casimir operator `C = 2(EF + FE) + H²` of an `sl_2`-representation `ρ`. -/
private def sl2Casimir {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (ρ : Sl2Rep K V) : Module.End K V :=
  (2 : K) • (ρ.E.comp ρ.F + ρ.F.comp ρ.E) + ρ.H.comp ρ.H

private lemma sl2Casimir_comm_E {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (ρ : Sl2Rep K V) (v : V) :
    sl2Casimir ρ (ρ.E v) = ρ.E (sl2Casimir ρ v) := by
  have hEF : ∀ u, ρ.E (ρ.F u) = ρ.F (ρ.E u) + ρ.H u := sl2_E_F_apply ρ
  have hHE : ∀ u, ρ.H (ρ.E u) = ρ.E (ρ.H u) + (2 : K) • ρ.E u := sl2_H_E_apply ρ
  simp only [sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_add, map_smul, hEF, hHE]
  module

private lemma sl2Casimir_comm_F {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (ρ : Sl2Rep K V) (v : V) :
    sl2Casimir ρ (ρ.F v) = ρ.F (sl2Casimir ρ v) := by
  have hEF : ∀ u, ρ.E (ρ.F u) = ρ.F (ρ.E u) + ρ.H u := sl2_E_F_apply ρ
  have hHF : ∀ u, ρ.H (ρ.F u) = ρ.F (ρ.H u) - (2 : K) • ρ.F u := sl2_H_F_apply ρ
  simp only [sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_add, map_sub, map_smul, hEF, hHF]
  module

private lemma sl2Casimir_comm_H {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (ρ : Sl2Rep K V) (v : V) :
    sl2Casimir ρ (ρ.H v) = ρ.H (sl2Casimir ρ v) := by
  have hHE : ∀ u, ρ.H (ρ.E u) = ρ.E (ρ.H u) + (2 : K) • ρ.E u := sl2_H_E_apply ρ
  have hHF : ∀ u, ρ.H (ρ.F u) = ρ.F (ρ.H u) - (2 : K) • ρ.F u := sl2_H_F_apply ρ
  simp only [sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    map_add, map_sub, map_smul, hHE, hHF]
  module

private lemma sl2Casimir_stdRep (K : Type u) [Field K] (m : ℕ) (x : Fin (m + 1) → K) :
    sl2Casimir (sl2StdRep K m) x = (((m * (m + 2) : ℕ) : K)) • x := by
  have hEF := sl2_E_F_apply (sl2StdRep K m) x
  have hC : sl2Casimir (sl2StdRep K m) x =
      (4 : K) • (sl2StdRep K m).F ((sl2StdRep K m).E x) +
        (2 : K) • (sl2StdRep K m).H x + (sl2StdRep K m).H ((sl2StdRep K m).H x) := by
    simp only [sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, hEF]
    module
  rw [hC]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sl2StdRep]
  rw [sl2StdF_sl2StdE_apply]
  simp only [sl2StdH, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- Restricted `sl_2`-representation on a subrepresentation `W`. -/
private def sl2Restrict {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (ρ : Sl2Rep K V) {W : Submodule K V} (hW : ρ.IsSubrep W) : Sl2Rep K W where
  E := ρ.E.restrict hW.left
  F := ρ.F.restrict hW.right.left
  H := ρ.H.restrict hW.right.right
  comm_H_E := by
    ext ⟨v, hv⟩
    exact LinearMap.congr_fun ρ.comm_H_E v
  comm_H_F := by
    ext ⟨v, hv⟩
    exact LinearMap.congr_fun ρ.comm_H_F v
  comm_E_F := by
    ext ⟨v, hv⟩
    exact LinearMap.congr_fun ρ.comm_E_F v

/-- Quotient `sl_2`-representation on `V ⧸ W` for a subrepresentation `W`. -/
private def sl2Quot {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (ρ : Sl2Rep K V) {W : Submodule K V} (hW : ρ.IsSubrep W) : Sl2Rep K (V ⧸ W) where
  E := Submodule.mapQ W W ρ.E (fun v hv => hW.left v hv)
  F := Submodule.mapQ W W ρ.F (fun v hv => hW.right.left v hv)
  H := Submodule.mapQ W W ρ.H (fun v hv => hW.right.right v hv)
  comm_H_E := by
    apply Submodule.linearMap_qext
    ext v
    change Submodule.Quotient.mk ((ρ.H.comp ρ.E - ρ.E.comp ρ.H) v) =
      Submodule.Quotient.mk (((2 : K) • ρ.E) v)
    rw [ρ.comm_H_E]
  comm_H_F := by
    apply Submodule.linearMap_qext
    ext v
    change Submodule.Quotient.mk ((ρ.H.comp ρ.F - ρ.F.comp ρ.H) v) =
      Submodule.Quotient.mk (((-2 : K) • ρ.F) v)
    rw [ρ.comm_H_F]
  comm_E_F := by
    apply Submodule.linearMap_qext
    ext v
    change Submodule.Quotient.mk ((ρ.E.comp ρ.F - ρ.F.comp ρ.E) v) =
      Submodule.Quotient.mk (ρ.H v)
    rw [ρ.comm_E_F]

/-- Every `1`-dimensional `sl_2(K)`-representation over `[CharZero K]` is trivial
(`E = F = H = 0`). -/
private lemma sl2_trivial_of_finrank_eq_one {K : Type u} {V : Type v} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Sl2Rep K V) (h1 : Module.finrank K V = 1) :
    ρ.E = 0 ∧ ρ.F = 0 ∧ ρ.H = 0 := by
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨m, W, φ, _, hE, hF, hH⟩ := sl2_exists_highest_weight_subrep ρ hnt
  have hWdim : Module.finrank K W = m + 1 := by
    rw [← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hle : Module.finrank K W ≤ 1 := h1 ▸ Submodule.finrank_le W
  have hm0 : m = 0 := by omega
  subst hm0
  have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have hstd0 : (sl2StdRep K 0).E = 0 ∧ (sl2StdRep K 0).F = 0 ∧ (sl2StdRep K 0).H = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (apply LinearMap.ext; intro x; ext j; fin_cases j
       simp [sl2StdRep, sl2StdE, sl2StdF, sl2StdH])
  refine ⟨?_, ?_, ?_⟩
  · ext v
    obtain ⟨x, hx⟩ := φ.surjective ⟨v, hWtop ▸ Submodule.mem_top⟩
    have hv : (φ x).val = v := congrArg Subtype.val hx
    rw [← hv, ← hE x, hstd0.left, LinearMap.zero_apply, map_zero]; rfl
  · ext v
    obtain ⟨x, hx⟩ := φ.surjective ⟨v, hWtop ▸ Submodule.mem_top⟩
    have hv : (φ x).val = v := congrArg Subtype.val hx
    rw [← hv, ← hF x, hstd0.right.left, LinearMap.zero_apply, map_zero]; rfl
  · ext v
    obtain ⟨x, hx⟩ := φ.surjective ⟨v, hWtop ▸ Submodule.mem_top⟩
    have hv : (φ x).val = v := congrArg Subtype.val hx
    rw [← hv, ← hH x, hstd0.right.right, LinearMap.zero_apply, map_zero]; rfl

private lemma sl2_isSubrep_map_subtype {K : Type u} {V : Type v} [Field K] [AddCommGroup V]
    [Module K V] {ρ : Sl2Rep K V} {W : Submodule K V} (hW : ρ.IsSubrep W)
    {U : Submodule K W} (hU : (sl2Restrict ρ hW).IsSubrep U) :
    ρ.IsSubrep (U.map W.subtype) :=
  ⟨by rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨ρ.E w.val, hW.left w.val w.property⟩, hU.left w hw, rfl⟩,
   by rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨ρ.F w.val, hW.right.left w.val w.property⟩, hU.right.left w hw, rfl⟩,
   by rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨ρ.H w.val, hW.right.right w.val w.property⟩, hU.right.right w hw, rfl⟩⟩

/-- Codimension-1 complement in Weyl's theorem for `sl_2(K)` via the Casimir operator. -/
private lemma sl2_weyl_codim_one {K : Type u} [Field K] [CharZero K] :
    ∀ (d : ℕ) {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : Sl2Rep K V) (W : Submodule K V),
      ρ.IsSubrep W → Module.finrank K W = d → Module.finrank K (V ⧸ W) = 1 →
      ∃ U : Submodule K V, ρ.IsSubrep U ∧ IsCompl W U := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ ρ W hW hd hcodim
    have hq_triv := sl2_trivial_of_finrank_eq_one (sl2Quot ρ hW) hcodim
    have him_E : ∀ v : V, ρ.E v ∈ W := fun v => by
      have h := LinearMap.congr_fun hq_triv.left (Submodule.Quotient.mk v)
      exact (Submodule.Quotient.mk_eq_zero W).mp h
    have him_F : ∀ v : V, ρ.F v ∈ W := fun v => by
      have h := LinearMap.congr_fun hq_triv.right.left (Submodule.Quotient.mk v)
      exact (Submodule.Quotient.mk_eq_zero W).mp h
    have him_H : ∀ v : V, ρ.H v ∈ W := fun v => by
      have h := LinearMap.congr_fun hq_triv.right.right (Submodule.Quotient.mk v)
      exact (Submodule.Quotient.mk_eq_zero W).mp h
    by_cases hd0 : d = 0
    · have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp (hd.trans hd0)
      subst hWbot
      exact ⟨⊤, ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩, isCompl_bot_top⟩
    · have hW_nt : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (by omega)
      obtain ⟨m, W₁', φ, hW₁'_sub, hE, hF, hH⟩ :=
        sl2_exists_highest_weight_subrep (sl2Restrict ρ hW) hW_nt
      let W₁ : Submodule K V := W₁'.map W.subtype
      have hW₁_le : W₁ ≤ W := Submodule.map_subtype_le W W₁'
      have hW₁_sub : ρ.IsSubrep W₁ := sl2_isSubrep_map_subtype hW hW₁'_sub
      by_cases hW₁_eq : W₁ = W
      · -- `W` itself is irreducible `≅ sl2StdRep K m`.
        have hW_dim : Module.finrank K W = m + 1 := by
          have h1 : Module.finrank K W₁ = Module.finrank K W₁' :=
            Submodule.finrank_map_subtype_eq W W₁'
          rw [← hW₁_eq, h1, ← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        by_cases hm0 : m = 0
        · -- `dim W = 1`: `W` and `V/W` are both trivial, so `E = F = H = 0` on all of `V`!
          have hW_triv := sl2_trivial_of_finrank_eq_one (sl2Restrict ρ hW) (by omega)
          have hEW : ∀ w ∈ W, ρ.E w = 0 := fun w hw =>
            congrArg Subtype.val (LinearMap.congr_fun hW_triv.left ⟨w, hw⟩)
          have hFW : ∀ w ∈ W, ρ.F w = 0 := fun w hw =>
            congrArg Subtype.val (LinearMap.congr_fun hW_triv.right.left ⟨w, hw⟩)
          have hHW : ∀ w ∈ W, ρ.H w = 0 := fun w hw =>
            congrArg Subtype.val (LinearMap.congr_fun hW_triv.right.right ⟨w, hw⟩)
          have hH0 : ∀ v : V, ρ.H v = 0 := fun v => by
            have := LinearMap.congr_fun ρ.comm_E_F v
            simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
            rw [hEW _ (him_F v), hFW _ (him_E v), sub_self] at this
            exact this.symm
          have hE0 : ∀ v : V, ρ.E v = 0 := fun v => by
            have := LinearMap.congr_fun ρ.comm_H_E v
            simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at this
            rw [hH0 (ρ.E v), hH0 v, map_zero, sub_self] at this
            exact (smul_eq_zero.mp this.symm).resolve_left (by norm_num : (2 : K) ≠ 0)
          have hF0 : ∀ v : V, ρ.F v = 0 := fun v => by
            have := LinearMap.congr_fun ρ.comm_H_F v
            simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at this
            rw [hH0 (ρ.F v), hH0 v, map_zero, sub_self] at this
            exact (smul_eq_zero.mp this.symm).resolve_left (by norm_num : (-2 : K) ≠ 0)
          obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
          exact ⟨U, ⟨fun v _ => by rw [hE0 v]; exact zero_mem U,
            fun v _ => by rw [hF0 v]; exact zero_mem U,
            fun v _ => by rw [hH0 v]; exact zero_mem U⟩, hU⟩
        · -- `m ≥ 1`: Casimir acts by `c = m(m + 2) ≠ 0` on `W` and maps `V → W`.
          let C := sl2Casimir ρ
          have hC_W : ∀ w ∈ W, C w = (((m * (m + 2) : ℕ) : K)) • w := by
            intro w hw
            have hw1 : w ∈ W₁ := hW₁_eq.symm ▸ hw
            rcases hw1 with ⟨w', hw', rfl⟩
            obtain ⟨x, hx⟩ := φ.surjective ⟨w', hw'⟩
            have hxw : (φ x).val.val = w'.val := congrArg (fun a : W₁' => a.val.val) hx
            change C w'.val = (((m * (m + 2) : ℕ) : K)) • w'.val
            rw [← hxw]
            have hCE : ∀ y, ρ.E ((φ y).val.val) = (φ ((sl2StdRep K m).E y)).val.val := fun y =>
              (congrArg Subtype.val (hE y)).symm
            have hCF : ∀ y, ρ.F ((φ y).val.val) = (φ ((sl2StdRep K m).F y)).val.val := fun y =>
              (congrArg Subtype.val (hF y)).symm
            have hCH : ∀ y, ρ.H ((φ y).val.val) = (φ ((sl2StdRep K m).H y)).val.val := fun y =>
              (congrArg Subtype.val (hH y)).symm
            have hC_map : C ((φ x).val.val) = (φ (sl2Casimir (sl2StdRep K m) x)).val.val := by
              simp only [C, sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply,
                LinearMap.comp_apply, hCE, hCF, hCH, map_add, map_smul, Submodule.coe_add,
                SetLike.val_smul]
            rw [hC_map, sl2Casimir_stdRep, map_smul, SetLike.val_smul, SetLike.val_smul]
          have hC_im : ∀ v : V, C v ∈ W := fun v => by
            simp only [C, sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply,
              LinearMap.comp_apply]
            exact add_mem (W.smul_mem _ (add_mem (him_E _) (him_F _))) (him_H _)
          have hc_ne : (((m * (m + 2) : ℕ) : K)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hm0 (by omega))
          let U := LinearMap.ker C
          have hU_sub : ρ.IsSubrep U := by
            refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
            · rw [LinearMap.mem_ker] at hv ⊢; rw [sl2Casimir_comm_E, hv, map_zero]
            · rw [LinearMap.mem_ker] at hv ⊢; rw [sl2Casimir_comm_F, hv, map_zero]
            · rw [LinearMap.mem_ker] at hv ⊢; rw [sl2Casimir_comm_H, hv, map_zero]
          have hcompl : IsCompl W U := by
            refine ⟨?_, ?_⟩
            · rw [Submodule.disjoint_def]
              intro w hwW hwU
              rw [LinearMap.mem_ker, hC_W w hwW] at hwU
              exact (smul_eq_zero.mp hwU).resolve_left hc_ne
            · rw [codisjoint_iff, eq_top_iff]
              intro v _
              rw [Submodule.mem_sup]
              let c : K := ((m * (m + 2) : ℕ) : K)
              refine ⟨c⁻¹ • C v, W.smul_mem _ (hC_im v), v - c⁻¹ • C v, ?_, add_sub_cancel _ _⟩
              rw [LinearMap.mem_ker, map_sub, map_smul, hC_W (C v) (hC_im v), smul_smul,
                inv_mul_cancel₀ hc_ne, one_smul, sub_self]
          exact ⟨U, hU_sub, hcompl⟩
      · -- `W₁ < W`: reduce via `V ⧸ W₁` and then `U` (smaller `finrank`)!
        have hW₁_pos : 0 < Module.finrank K W₁ := by
          have h1 : Module.finrank K W₁ = Module.finrank K W₁' :=
            Submodule.finrank_map_subtype_eq W W₁'
          rw [h1, ← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
          exact Nat.succ_pos m
        have hW₁_lt : W₁ < W := lt_of_le_of_ne hW₁_le hW₁_eq
        have hW₁_fin_lt : Module.finrank K W₁ < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hW₁_lt
        let Wq : Submodule K (V ⧸ W₁) := W.map W₁.mkQ
        have hWq_sub : (sl2Quot ρ hW₁_sub).IsSubrep Wq := by
          refine ⟨?_, ?_, ?_⟩
          · rintro _ ⟨w, hw, rfl⟩; exact ⟨ρ.E w, hW.left w hw, rfl⟩
          · rintro _ ⟨w, hw, rfl⟩; exact ⟨ρ.F w, hW.right.left w hw, rfl⟩
          · rintro _ ⟨w, hw, rfl⟩; exact ⟨ρ.H w, hW.right.right w hw, rfl⟩
        have hWq_dim_lt : Module.finrank K Wq < d := by
          have hker : LinearMap.ker (W₁.mkQ.domRestrict W) = W₁.comap W.subtype := by
            ext ⟨w, hw⟩; simp [Submodule.Quotient.mk_eq_zero]
          have hker_dim : Module.finrank K (W₁.comap W.subtype) = Module.finrank K W₁ := by
            have heq : (W₁.comap W.subtype).map W.subtype = W₁ := by
              rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hW₁_le]
            conv_rhs => rw [← heq]
            exact (Submodule.finrank_map_subtype_eq W (W₁.comap W.subtype)).symm
          have hrn := LinearMap.finrank_range_add_finrank_ker (W₁.mkQ.domRestrict W)
          have hrg : LinearMap.range (W₁.mkQ.domRestrict W) = Wq := by
            ext x; simp [Wq]
          rw [hrg, hker, hker_dim, hd] at hrn
          omega
        have hWq_codim : Module.finrank K ((V ⧸ W₁) ⧸ Wq) = 1 := by
          let e : ((V ⧸ W₁) ⧸ Wq) ≃ₗ[K] (V ⧸ W) :=
            Submodule.quotientQuotientEquivQuotient W₁ W hW₁_le
          rw [e.finrank_eq, hcodim]
        obtain ⟨Uq, hUq_sub, hUq_compl⟩ :=
          ih (Module.finrank K Wq) hWq_dim_lt (sl2Quot ρ hW₁_sub) Wq hWq_sub rfl hWq_codim
        let U : Submodule K V := Uq.comap W₁.mkQ
        have hU_sub : ρ.IsSubrep U :=
          ⟨fun v hv => hUq_sub.left _ hv, fun v hv => hUq_sub.right.left _ hv,
            fun v hv => hUq_sub.right.right _ hv⟩
        have hW₁_le_U : W₁ ≤ U := fun v hv => by
          change Submodule.Quotient.mk v ∈ Uq
          rw [(Submodule.Quotient.mk_eq_zero W₁).mpr hv]
          exact zero_mem Uq
        have hWU_top : W ⊔ U = ⊤ := by
          rw [eq_top_iff]
          intro v _
          have hq : W₁.mkQ v ∈ Wq ⊔ Uq := hUq_compl.sup_eq_top ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hq with ⟨_, ⟨w, hw, rfl⟩, uq, huq, heq⟩
          obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective W₁ uq
          have hdiff : v - (w + u) ∈ W₁ :=
            (Submodule.Quotient.mk_eq_zero W₁).mp (by
              change W₁.mkQ (v - (w + u)) = 0
              rw [map_sub, map_add, ← heq]
              simp [Submodule.mkQ_apply])
          have hv_eq : v = w + ((v - (w + u)) + u) := by abel
          rw [hv_eq]
          exact Submodule.mem_sup.mpr ⟨w, hw, (v - (w + u)) + u,
            add_mem (hW₁_le_U hdiff) huq, rfl⟩
        have hWU_inf : W ⊓ U = W₁ := by
          refine le_antisymm ?_ (le_inf hW₁_le hW₁_le_U)
          intro v ⟨hvW, hvU⟩
          have hq : W₁.mkQ v ∈ Wq ⊓ Uq := ⟨⟨v, hvW, rfl⟩, hvU⟩
          rw [hUq_compl.disjoint.eq_bot, Submodule.mem_bot] at hq
          exact (Submodule.Quotient.mk_eq_zero W₁).mp hq
        let W₁U : Submodule K U := W₁.comap U.subtype
        have hW₁U_sub : (sl2Restrict ρ hU_sub).IsSubrep W₁U :=
          ⟨fun u hu => hW₁_sub.left u.val hu, fun u hu => hW₁_sub.right.left u.val hu,
            fun u hu => hW₁_sub.right.right u.val hu⟩
        have hW₁U_dim : Module.finrank K W₁U = Module.finrank K W₁ := by
          have heq : W₁U.map U.subtype = W₁ := by
            rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hW₁_le_U]
          rw [← heq, Submodule.finrank_map_subtype_eq]
        have hW₁U_codim : Module.finrank K (U ⧸ W₁U) = 1 := by
          have hrn1 := Submodule.finrank_quotient_add_finrank W
          have hrn2 := Submodule.finrank_quotient_add_finrank W₁U
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq W U
          rw [hWU_top, hWU_inf, finrank_top] at hmod
          rw [hcodim] at hrn1
          rw [hW₁U_dim] at hrn2
          omega
        obtain ⟨LU, hLU_sub, hLU_compl⟩ :=
          ih (Module.finrank K W₁) hW₁_fin_lt (sl2Restrict ρ hU_sub) W₁U hW₁U_sub hW₁U_dim
            hW₁U_codim
        let Lsub : Submodule K V := LU.map U.subtype
        have hLsub_sub : ρ.IsSubrep Lsub := sl2_isSubrep_map_subtype hU_sub hLU_sub
        refine ⟨Lsub, hLsub_sub, ?_, ?_⟩
        · rw [Submodule.disjoint_def]
          rintro v hvW ⟨u, huL, rfl⟩
          have huW₁ : u ∈ W₁U := by
            change u.val ∈ W₁; rw [← hWU_inf]; exact ⟨hvW, u.property⟩
          have hu0 : u = 0 := Submodule.disjoint_def.mp hLU_compl.disjoint u huW₁ huL
          rw [hu0]; rfl
        · rw [codisjoint_iff, eq_top_iff]
          intro v _
          have hv : v ∈ W ⊔ U := hWU_top ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hv with ⟨w, hw, u, hu, rfl⟩
          have hu' : (⟨u, hu⟩ : U) ∈ W₁U ⊔ LU := hLU_compl.sup_eq_top ▸ Submodule.mem_top
          rcases Submodule.mem_sup.mp hu' with ⟨u₁, hu₁, u₂, hu₂, hsum⟩
          have heq : u = u₁.val + u₂.val := (congrArg Subtype.val hsum).symm
          rw [heq, ← add_assoc]
          exact Submodule.mem_sup.mpr ⟨w + u₁.val, add_mem hw (hW₁_le hu₁), u₂.val, ⟨u₂, hu₂, rfl⟩,
            rfl⟩

/-- Given an `sl_2(K)`-representation on `E` and a codimension-1 subrepresentation `U₀ = ker f`
cut out by a surjective functional `f : E →ₗ[K] K`, Weyl's codimension-1 lemma produces an
`sl_2`-invariant vector `x ∈ E` with `f x ≠ 0`. -/
private lemma sl2_codim_one_exists_invariant {K : Type u} {E : Type v} [Field K] [CharZero K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (ρ : Sl2Rep K E) (U₀ : Submodule K E) (hU₀ : ρ.IsSubrep U₀)
    (evalScal : E →ₗ[K] K) (hker : LinearMap.ker evalScal = U₀)
    (hsurj : Function.Surjective evalScal) :
    ∃ x : E, evalScal x ≠ 0 ∧ ρ.E x = 0 ∧ ρ.F x = 0 ∧ ρ.H x = 0 := by
  have hcodim1 : Module.finrank K (E ⧸ U₀) = 1 := by
    rw [← hker]
    have e := LinearMap.quotKerEquivOfSurjective evalScal hsurj
    rw [e.finrank_eq, Module.finrank_self]
  obtain ⟨L_rep, hL_sub, hL_compl⟩ :=
    sl2_weyl_codim_one (Module.finrank K U₀) ρ U₀ hU₀ rfl hcodim1
  have hL_dim : Module.finrank K L_rep = 1 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hL_compl
    have h2 := Submodule.finrank_quotient_add_finrank U₀
    rw [hcodim1] at h2
    omega
  have hL_triv := sl2_trivial_of_finrank_eq_one (sl2Restrict ρ hL_sub) hL_dim
  have hL_nt : Nontrivial L_rep := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨⟨φ₀, hφ₀_L⟩, hφ₀_ne⟩ := exists_ne (0 : L_rep)
  have hφ₀_not_U₀ : φ₀ ∉ U₀ := fun hU₀_mem =>
    hφ₀_ne (Subtype.ext (Submodule.disjoint_def.mp hL_compl.disjoint φ₀ hU₀_mem hφ₀_L))
  have hc_ne : evalScal φ₀ ≠ 0 := fun h0 => hφ₀_not_U₀ (hker ▸ h0)
  refine ⟨φ₀, hc_ne, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val (LinearMap.congr_fun hL_triv.left ⟨φ₀, hφ₀_L⟩)
  · exact congrArg Subtype.val (LinearMap.congr_fun hL_triv.right.left ⟨φ₀, hφ₀_L⟩)
  · exact congrArg Subtype.val (LinearMap.congr_fun hL_triv.right.right ⟨φ₀, hφ₀_L⟩)

/-- **Weyl's complete reducibility theorem for `sl_2(K)`** over ANY `[Field K] [CharZero K]`. -/
private lemma sl2_weyl_complete_reducibility {K : Type u} {V : Type v} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Sl2Rep K V) (W : Submodule K V) (hW : ρ.IsSubrep W) :
    ∃ U : Submodule K V, ρ.IsSubrep U ∧ IsCompl W U := by
  by_cases hWbot : W = ⊥
  · subst hWbot
    exact ⟨⊤, ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩, isCompl_bot_top⟩
  -- Build the `Hom(V, W)` representation `(X · f)(v) = X(f v) - f(X v)`!
  let actHom (X : Module.End K V) (XW : Module.End K W) : Module.End K (V →ₗ[K] W) :=
    { toFun := fun f => XW.comp f - f.comp X
      map_add' := fun f g => by ext v; simp [map_add]; abel
      map_smul' := fun c f => by ext v; simp [map_smul, smul_sub] }
  let ρW := sl2Restrict ρ hW
  let ρHom : Sl2Rep K (V →ₗ[K] W) :=
    { E := actHom ρ.E ρW.E
      F := actHom ρ.F ρW.F
      H := actHom ρ.H ρW.H
      comm_H_E := by
        ext f v
        have heq : (actHom ρ.H ρW.H (actHom ρ.E ρW.E f) -
            actHom ρ.E ρW.E (actHom ρ.H ρW.H f)) v =
            (ρW.H.comp ρW.E - ρW.E.comp ρW.H) (f v) -
              f ((ρ.H.comp ρ.E - ρ.E.comp ρ.H) v) := by
          simp only [actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
            LinearMap.comp_apply, map_sub]
          abel
        have hgoal := congrArg Subtype.val heq
        rw [ρW.comm_H_E, ρ.comm_H_E] at hgoal
        simpa [actHom, map_smul, smul_sub] using hgoal
      comm_H_F := by
        ext f v
        have heq : (actHom ρ.H ρW.H (actHom ρ.F ρW.F f) -
            actHom ρ.F ρW.F (actHom ρ.H ρW.H f)) v =
            (ρW.H.comp ρW.F - ρW.F.comp ρW.H) (f v) -
              f ((ρ.H.comp ρ.F - ρ.F.comp ρ.H) v) := by
          simp only [actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
            LinearMap.comp_apply, map_sub]
          abel
        have hgoal := congrArg Subtype.val heq
        rw [ρW.comm_H_F, ρ.comm_H_F] at hgoal
        simpa [actHom, map_smul, smul_sub] using hgoal
      comm_E_F := by
        ext f v
        have heq : (actHom ρ.E ρW.E (actHom ρ.F ρW.F f) -
            actHom ρ.F ρW.F (actHom ρ.E ρW.E f)) v =
            (ρW.E.comp ρW.F - ρW.F.comp ρW.E) (f v) -
              f ((ρ.E.comp ρ.F - ρ.F.comp ρ.E) v) := by
          simp only [actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
            LinearMap.comp_apply, map_sub]
          abel
        have hgoal := congrArg Subtype.val heq
        rw [ρW.comm_E_F, ρ.comm_E_F] at hgoal
        simpa [actHom] using hgoal }
  let U₁ : Submodule K (V →ₗ[K] W) :=
    { carrier := {f | ∃ c : K, ∀ w : W, f w.val = c • w}
      add_mem' := by
        rintro f g ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, fun w => by simp [ha w, hb w, add_smul]⟩
      zero_mem' := ⟨0, fun w => by simp⟩
      smul_mem' := by rintro c f ⟨a, ha⟩; exact ⟨c * a, fun w => by simp [ha w, mul_smul]⟩ }
  let U₀ : Submodule K U₁ :=
    { carrier := {f | ∀ w : W, f.val w.val = 0}
      add_mem' := fun hf hg w => by simp [hf w, hg w]
      zero_mem' := fun _ => rfl
      smul_mem' := fun c _ hf w => by simp [hf w] }
  have hU₁_sub : ρHom.IsSubrep U₁ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro f ⟨c, hc⟩
      refine ⟨0, fun w => ?_⟩
      simp only [ρHom, actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
        LinearMap.comp_apply, zero_smul]
      have h1 : f (ρ.E w.val) = c • ρW.E w := hc (ρW.E w)
      rw [hc w, map_smul, h1, sub_self]
    · rintro f ⟨c, hc⟩
      refine ⟨0, fun w => ?_⟩
      simp only [ρHom, actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
        LinearMap.comp_apply, zero_smul]
      have h1 : f (ρ.F w.val) = c • ρW.F w := hc (ρW.F w)
      rw [hc w, map_smul, h1, sub_self]
    · rintro f ⟨c, hc⟩
      refine ⟨0, fun w => ?_⟩
      simp only [ρHom, actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
        LinearMap.comp_apply, zero_smul]
      have h1 : f (ρ.H w.val) = c • ρW.H w := hc (ρW.H w)
      rw [hc w, map_smul, h1, sub_self]
  have hU₀_sub : (sl2Restrict ρHom hU₁_sub).IsSubrep U₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro f hf w
      change (actHom ρ.E ρW.E f.val) w.val = 0
      simp only [actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply]
      rw [hf w, map_zero, show ρ.E w.val = (ρW.E w).val from rfl, hf (ρW.E w), sub_self]
    · intro f hf w
      change (actHom ρ.F ρW.F f.val) w.val = 0
      simp only [actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply]
      rw [hf w, map_zero, show ρ.F w.val = (ρW.F w).val from rfl, hf (ρW.F w), sub_self]
    · intro f hf w
      change (actHom ρ.H ρW.H f.val) w.val = 0
      simp only [actHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply]
      rw [hf w, map_zero, show ρ.H w.val = (ρW.H w).val from rfl, hf (ρW.H w), sub_self]
  -- Pick a linear projection `π₀ : V →ₗ[K] W` with `π₀|_W = id` to witness `finrank (U₁ ⧸ U₀) = 1`.
  obtain ⟨W_lin, hW_lin⟩ := Submodule.exists_isCompl W
  let π₀ : V →ₗ[K] W := W.projectionOnto W_lin hW_lin
  have hπ₀_mem : π₀ ∈ U₁ := ⟨1, fun w => by simp [π₀]⟩
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ : ∃ w ∈ W, w ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hWbot (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot K).mpr (hnone x hx))
  have hscalar : ∀ f : U₁, ∃! c : K, ∀ w : W, f.val w.val = c • w := by
    intro f
    rcases f.property with ⟨c, hc⟩
    refine ⟨c, hc, fun c' hc' => ?_⟩
    have h1 := hc ⟨w₀, hw₀_mem⟩
    have h2 := hc' ⟨w₀, hw₀_mem⟩
    rw [h1] at h2
    have hsub : (c - c') • (⟨w₀, hw₀_mem⟩ : W) = 0 := by rw [sub_smul, h2, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
      (fun h => hw₀_ne (congrArg Subtype.val h)))).symm
  let evalScal : U₁ →ₗ[K] K :=
    { toFun := fun f => (hscalar f).choose
      map_add' := fun f g => by
        refine ((hscalar (f + g)).unique ?_ (hscalar (f + g)).choose_spec.left).symm
        intro w
        change f.val w.val + g.val w.val = _
        rw [(hscalar f).choose_spec.left w, (hscalar g).choose_spec.left w, add_smul]
      map_smul' := fun r f => by
        refine ((hscalar (r • f)).unique ?_ (hscalar (r • f)).choose_spec.left).symm
        intro w
        change r • f.val w.val = _
        rw [(hscalar f).choose_spec.left w, smul_smul]; rfl }
  have heval_ker : LinearMap.ker evalScal = U₀ := by
    ext f
    simp only [LinearMap.mem_ker]
    constructor
    · intro h w
      have hch : (hscalar f).choose = 0 := h
      rw [(hscalar f).choose_spec.left w, hch, zero_smul]
    · intro hf
      exact ((hscalar f).unique (fun w => by rw [hf w, zero_smul])
        (hscalar f).choose_spec.left).symm
  have heval_surj : Function.Surjective evalScal := by
    intro c
    refine ⟨c • ⟨π₀, hπ₀_mem⟩, ?_⟩
    exact ((hscalar _).unique (fun w => by simp [π₀]) (hscalar _).choose_spec.left).symm
  obtain ⟨φ₀, hc_ne, hφ₀_E0, hφ₀_F0, hφ₀_H0⟩ :=
    sl2_codim_one_exists_invariant (sl2Restrict ρHom hU₁_sub) U₀ hU₀_sub
      evalScal heval_ker heval_surj
  have hcomm_of_actHom : ∀ (X : Module.End K V) (XW : Module.End K W),
      actHom X XW φ₀.val = 0 → ∀ v : V, φ₀.val (X v) = XW (φ₀.val v) := fun X XW h0 v =>
    (sub_eq_zero.mp (LinearMap.congr_fun h0 v)).symm
  have hφ₀_E := hcomm_of_actHom ρ.E ρW.E (congrArg Subtype.val hφ₀_E0)
  have hφ₀_F := hcomm_of_actHom ρ.F ρW.F (congrArg Subtype.val hφ₀_F0)
  have hφ₀_H := hcomm_of_actHom ρ.H ρW.H (congrArg Subtype.val hφ₀_H0)
  let U : Submodule K V := LinearMap.ker φ₀.val
  refine ⟨U, ?_, ?_, ?_⟩
  · refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rw [LinearMap.mem_ker] at hv ⊢; rw [hφ₀_E, hv, map_zero]
    · rw [LinearMap.mem_ker] at hv ⊢; rw [hφ₀_F, hv, map_zero]
    · rw [LinearMap.mem_ker] at hv ⊢; rw [hφ₀_H, hv, map_zero]
  · rw [Submodule.disjoint_def]
    intro w hwW hwU
    rw [LinearMap.mem_ker] at hwU
    have h1 := (hscalar φ₀).choose_spec.left ⟨w, hwW⟩
    rw [hwU] at h1
    have hw0 := (smul_eq_zero.mp h1.symm).resolve_left hc_ne
    exact congrArg Subtype.val hw0
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    rw [Submodule.mem_sup]
    let c := evalScal φ₀
    refine ⟨c⁻¹ • (φ₀.val v).val, W.smul_mem _ (φ₀.val v).property, v - c⁻¹ • (φ₀.val v).val,
      ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, map_smul]
    have h1 : φ₀.val (φ₀.val v).val = c • φ₀.val v := (hscalar φ₀).choose_spec.left (φ₀.val v)
    rw [h1, smul_smul, inv_mul_cancel₀ hc_ne, one_smul, sub_self]

/-- Helper: Hard Lefschetz & weight decomposition hold on `sl2StdRep K m`. -/
private lemma sl2StdRep_lefschetz (K : Type u) [Field K] [CharZero K] (m : ℕ) :
    (⨆ w : ℤ, (sl2StdRep K m).weightSpace w) = ⊤ ∧
    (∀ w : ℕ,
      (∀ v ∈ (sl2StdRep K m).weightSpace (-(w : ℤ)),
        ((sl2StdRep K m).E ^ w) v ∈ (sl2StdRep K m).weightSpace (w : ℤ)) ∧
      (∀ v ∈ (sl2StdRep K m).weightSpace (-(w : ℤ)), ((sl2StdRep K m).E ^ w) v = 0 → v = 0) ∧
      (∀ u ∈ (sl2StdRep K m).weightSpace (w : ℤ),
        ∃ v ∈ (sl2StdRep K m).weightSpace (-(w : ℤ)), ((sl2StdRep K m).E ^ w) v = u)) ∧
    (∀ k : ℤ, k ≤ -1 →
      ∀ v ∈ (sl2StdRep K m).weightSpace k, (sl2StdRep K m).E v = 0 → v = 0) ∧
    (∀ k : ℤ, -1 ≤ k →
      ∀ u ∈ (sl2StdRep K m).weightSpace (k + 2),
        ∃ v ∈ (sl2StdRep K m).weightSpace k, (sl2StdRep K m).E v = u) := by
  have hsingle_wt : ∀ j : Fin (m + 1),
      Pi.single j (1 : K) ∈ (sl2StdRep K m).weightSpace ((m : ℤ) - 2 * (j.val : ℤ)) := by
    intro j
    rw [Sl2Rep.weightSpace, LinearMap.mem_ker]
    ext r
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sl2StdRep, sl2StdH, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.single_apply]
    by_cases hr : r = j
    · subst hr; simp
    · simp [hr]
  have hE_single : ∀ j : Fin (m + 1), (hj : 0 < j.val) →
      (sl2StdRep K m).E (Pi.single j (1 : K)) =
        (((j.val * (m + 1 - j.val) : ℕ) : K)) • Pi.single ⟨j.val - 1, by omega⟩ (1 : K) := by
    intro j hj
    ext r
    simp only [sl2StdRep, sl2StdE, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    by_cases hr : r = ⟨j.val - 1, by omega⟩
    · subst hr
      have hlt : j.val - 1 + 1 < m + 1 := by omega
      have hidx : (⟨j.val - 1 + 1, hlt⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp only; omega)
      have h1 : j.val - 1 + 1 = j.val := by omega
      have h2 : m - (j.val - 1) = m + 1 - j.val := by omega
      rw [dite_eq_left hlt, hidx, h1, h2]
      simp
    · rw [ite_eq_right hr, mul_zero]
      by_cases hlt : r.val + 1 < m + 1
      · rw [dite_eq_left hlt]
        have hne : (⟨r.val + 1, hlt⟩ : Fin (m + 1)) ≠ j := fun h =>
          hr (Fin.ext (by have := congrArg Fin.val h; dsimp only at this ⊢; omega))
        rw [ite_eq_right hne, mul_zero]
      · rw [dite_eq_right hlt]
  have hE_pow_single : ∀ (a : ℕ) (j : Fin (m + 1)), (ha : a ≤ j.val) →
      ∃ c : K, c ≠ 0 ∧
        ((sl2StdRep K m).E ^ a) (Pi.single j (1 : K)) =
          c • Pi.single ⟨j.val - a, by omega⟩ (1 : K) := by
    intro a
    induction a with
    | zero =>
      intro j _
      refine ⟨1, one_ne_zero, ?_⟩
      simp
    | succ a ih =>
      intro j ha
      obtain ⟨c, hc, hstep⟩ := ih j (by omega)
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, hstep, map_smul]
      have hpos : 0 < (⟨j.val - a, by omega⟩ : Fin (m + 1)).val := by dsimp only; omega
      rw [hE_single ⟨j.val - a, by omega⟩ hpos, smul_smul]
      have hpos_coef : 0 < (j.val - a) * (m + 1 - (j.val - a)) :=
        Nat.mul_pos (by omega) (by omega)
      refine ⟨c * (((j.val - a) * (m + 1 - (j.val - a)) : ℕ) : K),
        mul_ne_zero hc (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos_coef)), ?_⟩
      congr 1
  have hwt_eq_span : ∀ j : Fin (m + 1),
      (sl2StdRep K m).weightSpace ((m : ℤ) - 2 * (j.val : ℤ)) = K ∙ Pi.single j (1 : K) := by
    intro j
    have hle : K ∙ Pi.single j (1 : K) ≤ (sl2StdRep K m).weightSpace ((m : ℤ) - 2 * (j.val : ℤ)) :=
      Submodule.span_singleton_le_iff_mem _ _ |>.mpr (hsingle_wt j)
    have hne : (Pi.single j (1 : K) : Fin (m + 1) → K) ≠ 0 := fun h =>
      (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h j)
    have hfin1 : Module.finrank K (K ∙ (Pi.single j (1 : K) : Fin (m + 1) → K)) = 1 :=
      finrank_span_singleton hne
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (hfin1.trans ((sl2StdRep_irred_and_weights K m).right.left j).symm)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    have hx : x = ∑ j : Fin (m + 1), x j • Pi.single j (1 : K) := by
      ext r
      simp [Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact Submodule.mem_iSup_of_mem ((m : ℤ) - 2 * (j.val : ℤ)) (hsingle_wt j)
  · intro w
    have hmap : ∀ v ∈ (sl2StdRep K m).weightSpace (-(w : ℤ)),
        ((sl2StdRep K m).E ^ w) v ∈ (sl2StdRep K m).weightSpace (w : ℤ) := by
      intro v hv
      rw [Sl2Rep.weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply] at hv ⊢
      have hH := sl2_H_pow_E (sl2StdRep K m) (sub_eq_zero.mp hv) w
      rw [hH]
      have hcoef : ((-(w : ℤ) : ℤ) : K) + 2 * (w : K) = ((w : ℤ) : K) := by push_cast; ring
      rw [hcoef, sub_self]
    refine ⟨hmap, ?_, ?_⟩
    · intro v hv hEv0
      by_cases hex : ∃ j : Fin (m + 1), -(w : ℤ) = (m : ℤ) - 2 * (j.val : ℤ)
      · rcases hex with ⟨j, hj⟩
        rw [hj, hwt_eq_span j, Submodule.mem_span_singleton] at hv
        rcases hv with ⟨a, rfl⟩
        have hwj : w ≤ j.val := by omega
        obtain ⟨c, hc, hpow⟩ := hE_pow_single w j hwj
        rw [map_smul, hpow, smul_smul] at hEv0
        have ha0 : a * c = 0 := (smul_eq_zero.mp hEv0).resolve_right
          (fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h ⟨j.val - w, by omega⟩))
        rw [(mul_eq_zero.mp ha0).resolve_right hc, zero_smul]
      · rw [(sl2StdRep_irred_and_weights K m).right.right (-(w : ℤ)) hex, Submodule.mem_bot] at hv
        exact hv
    · intro u hu
      by_cases hex : ∃ j : Fin (m + 1), (w : ℤ) = (m : ℤ) - 2 * (j.val : ℤ)
      · rcases hex with ⟨j, hj⟩
        rw [hj, hwt_eq_span j, Submodule.mem_span_singleton] at hu
        rcases hu with ⟨a, rfl⟩
        have hjw : j.val + w < m + 1 := by omega
        let j' : Fin (m + 1) := ⟨j.val + w, hjw⟩
        have hj'_eq : -(w : ℤ) = (m : ℤ) - 2 * (j'.val : ℤ) := by dsimp only [j']; omega
        obtain ⟨c, hc, hpow⟩ := hE_pow_single w j' (by dsimp only [j']; omega)
        have hidx : (⟨j'.val - w, by omega⟩ : Fin (m + 1)) = j :=
          Fin.ext (by dsimp only [j']; omega)
        rw [hidx] at hpow
        refine ⟨(a * c⁻¹) • Pi.single j' (1 : K),
          Submodule.smul_mem _ _ (hj'_eq ▸ hsingle_wt j'), ?_⟩
        rw [map_smul, hpow, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      · rw [(sl2StdRep_irred_and_weights K m).right.right (w : ℤ) hex, Submodule.mem_bot] at hu
        exact ⟨0, zero_mem _, by rw [map_zero, hu]⟩
  · intro k hk v hv hEv0
    by_cases hex : ∃ j : Fin (m + 1), k = (m : ℤ) - 2 * (j.val : ℤ)
    · rcases hex with ⟨j, hj⟩
      rw [hj, hwt_eq_span j, Submodule.mem_span_singleton] at hv
      rcases hv with ⟨a, rfl⟩
      have hj_pos : 0 < j.val := by omega
      rw [map_smul, hE_single j hj_pos, smul_smul] at hEv0
      have hpos : 0 < j.val * (m + 1 - j.val) := Nat.mul_pos hj_pos (by omega)
      have hcne : (((j.val * (m + 1 - j.val) : ℕ) : K)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
      have ha0 : a * (((j.val * (m + 1 - j.val) : ℕ) : K)) = 0 :=
        (smul_eq_zero.mp hEv0).resolve_right
          (fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h ⟨j.val - 1, by omega⟩))
      rw [(mul_eq_zero.mp ha0).resolve_right hcne, zero_smul]
    · rw [(sl2StdRep_irred_and_weights K m).right.right k hex, Submodule.mem_bot] at hv
      exact hv
  · intro k hk u hu
    by_cases hex : ∃ j : Fin (m + 1), k + 2 = (m : ℤ) - 2 * (j.val : ℤ)
    · rcases hex with ⟨j, hj⟩
      rw [hj, hwt_eq_span j, Submodule.mem_span_singleton] at hu
      rcases hu with ⟨a, rfl⟩
      have hj1 : j.val + 1 < m + 1 := by omega
      let j' : Fin (m + 1) := ⟨j.val + 1, hj1⟩
      have hj'_eq : k = (m : ℤ) - 2 * (j'.val : ℤ) := by dsimp only [j']; omega
      have hpos : 0 < j'.val * (m + 1 - j'.val) :=
        Nat.mul_pos (by dsimp only [j']; omega) (by dsimp only [j']; omega)
      have hcne : (((j'.val * (m + 1 - j'.val) : ℕ) : K)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
      refine ⟨(a * (((j'.val * (m + 1 - j'.val) : ℕ) : K))⁻¹) • Pi.single j' (1 : K),
        Submodule.smul_mem _ _ (hj'_eq ▸ hsingle_wt j'), ?_⟩
      rw [map_smul, hE_single j' (by dsimp only [j']; omega), smul_smul, mul_assoc,
        inv_mul_cancel₀ hcne, mul_one]
      have hidx : (⟨j'.val - 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp only [j']; omega)
      rw [hidx]
    · rw [(sl2StdRep_irred_and_weights K m).right.right (k + 2) hex, Submodule.mem_bot] at hu
      exact ⟨0, zero_mem _, by rw [map_zero, hu]⟩

/-- Helper: inductive proof of weight decomposition and Hard Lefschetz by splitting off an
irreducible summand via Weyl complete reducibility. -/
private lemma sl2Rep_weight_and_lefschetz_aux {K : Type u} [Field K] [CharZero K] :
    ∀ (d : ℕ) {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : Sl2Rep K V), Module.finrank K V = d →
      (⨆ w : ℤ, ρ.weightSpace w) = ⊤ ∧
      (∀ w : ℕ,
        (∀ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v ∈ ρ.weightSpace (w : ℤ)) ∧
        (∀ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v = 0 → v = 0) ∧
        (∀ u ∈ ρ.weightSpace (w : ℤ), ∃ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v = u)) ∧
      (∀ k : ℤ, k ≤ -1 → ∀ v ∈ ρ.weightSpace k, ρ.E v = 0 → v = 0) ∧
      (∀ k : ℤ, -1 ≤ k →
        ∀ u ∈ ρ.weightSpace (k + 2), ∃ v ∈ ρ.weightSpace k, ρ.E v = u) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ ρ hd
    by_cases hd0 : d = 0
    · have hsub : Subsingleton V := Module.finrank_zero_iff.mp (hd.trans hd0)
      refine ⟨Subsingleton.elim _ _, fun _ => ⟨fun _ _ => Subsingleton.elim _ _,
        fun _ _ _ => Subsingleton.elim _ _, fun u _ => ⟨0, zero_mem _, Subsingleton.elim _ _⟩⟩,
        fun _ _ _ _ _ => Subsingleton.elim _ _,
        fun _ _ u _ => ⟨0, zero_mem _, Subsingleton.elim _ _⟩⟩
    · have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by omega)
      obtain ⟨m, W, φ, hW_sub, hE, hF, hH⟩ := sl2_exists_highest_weight_subrep ρ hnt
      obtain ⟨U, hU_sub, hcompl⟩ := sl2_weyl_complete_reducibility ρ W hW_sub
      have hW_dim : Module.finrank K W = m + 1 := by
        rw [← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hU_lt : Module.finrank K U < d := by
        have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
        omega
      obtain ⟨hU_top, hU_lef, hU_inj, hU_surj⟩ :=
        ih (Module.finrank K U) hU_lt (sl2Restrict ρ hU_sub) rfl
      obtain ⟨hS_top, hS_lef, hS_inj, hS_surj⟩ := sl2StdRep_lefschetz K m
      have hE_pow_φ : ∀ (r : ℕ) (x : Fin (m + 1) → K),
          (ρ.E ^ r) (φ x).val = (φ (((sl2StdRep K m).E ^ r) x)).val := by
        intro r
        induction r with
        | zero => intro x; simp
        | succ r ihr =>
          intro x
          rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
            LinearMap.comp_apply, LinearMap.comp_apply, ihr, ← hE]
      have hE_pow_U : ∀ (r : ℕ) (u : U),
          (ρ.E ^ r) u.val = (((sl2Restrict ρ hU_sub).E ^ r) u).val := by
        intro r
        induction r with
        | zero => intro u; simp
        | succ r ihr =>
          intro u
          rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
            LinearMap.comp_apply, LinearMap.comp_apply, ihr]; rfl
      have hwt_split : ∀ (w : ℤ) (v : V), v ∈ ρ.weightSpace w →
          ∃ (x : Fin (m + 1) → K) (u : U),
            v = (φ x).val + u.val ∧
            x ∈ (sl2StdRep K m).weightSpace w ∧
            u ∈ (sl2Restrict ρ hU_sub).weightSpace w := by
        intro w v hv
        have hsup : v ∈ W ⊔ U := hcompl.sup_eq_top ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hsup with ⟨w0, hw0, u0, hu0, rfl⟩
        obtain ⟨x, hx⟩ := φ.surjective ⟨w0, hw0⟩
        have hxw0 : (φ x).val = w0 := congrArg Subtype.val hx
        subst hxw0
        let u : U := ⟨u0, hu0⟩
        have hker : ρ.H ((φ x).val + u.val) = (w : K) • ((φ x).val + u.val) := by
          rw [Sl2Rep.weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply] at hv
          exact sub_eq_zero.mp hv
        rw [map_add, smul_add] at hker
        have hdiff : ρ.H (φ x).val - (w : K) • (φ x).val = -((ρ.H u.val) - (w : K) • u.val) := by
          exact eq_neg_of_add_eq_zero_left (by
            calc (ρ.H (φ x).val - (w : K) • (φ x).val) + (ρ.H u.val - (w : K) • u.val)
                = (ρ.H (φ x).val + ρ.H u.val) - ((w : K) • (φ x).val + (w : K) • u.val) := by abel
              _ = 0 := sub_eq_zero.mpr hker)
        have hmW : ρ.H (φ x).val - (w : K) • (φ x).val ∈ W :=
          sub_mem (hW_sub.right.right _ (φ x).property) (W.smul_mem _ (φ x).property)
        have hmU : -((ρ.H u.val) - (w : K) • u.val) ∈ U :=
          U.neg_mem (sub_mem (hU_sub.right.right _ u.property) (U.smul_mem _ u.property))
        have hW0 : ρ.H (φ x).val - (w : K) • (φ x).val = 0 :=
          (Submodule.mem_bot K).mp (hcompl.disjoint.le_bot ⟨hmW, hdiff ▸ hmU⟩)
        have hU0 : ρ.H u.val - (w : K) • u.val = 0 := by
          rw [hW0] at hdiff; exact neg_eq_zero.mp hdiff.symm
        refine ⟨x, u, rfl, ?_, ?_⟩
        · rw [Sl2Rep.weightSpace, LinearMap.mem_ker]
          apply φ.injective; apply Subtype.ext
          rw [map_zero, ZeroMemClass.coe_zero, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, map_sub, map_smul, Submodule.coe_sub, SetLike.val_smul, hH x]
          exact hW0
        · rw [Sl2Rep.weightSpace, LinearMap.mem_ker]
          exact Subtype.ext hU0
      have hwt_join : ∀ (w : ℤ) (x : Fin (m + 1) → K) (u : U),
          x ∈ (sl2StdRep K m).weightSpace w → u ∈ (sl2Restrict ρ hU_sub).weightSpace w →
          (φ x).val + u.val ∈ ρ.weightSpace w := by
        intro w x u hx hu
        rw [Sl2Rep.weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply] at hx hu ⊢
        have hx' : ρ.H (φ x).val - (w : K) • (φ x).val = 0 := by
          have := congrArg (fun a => (φ a).val) hx
          rw [map_sub, map_smul, map_zero, Submodule.coe_sub, SetLike.val_smul, hH x] at this
          exact this
        have hu' : ρ.H u.val - (w : K) • u.val = 0 := congrArg Subtype.val hu
        rw [map_add, smul_add]
        calc ρ.H (φ x).val + ρ.H u.val - ((w : K) • (φ x).val + (w : K) • u.val)
            = (ρ.H (φ x).val - (w : K) • (φ x).val) + (ρ.H u.val - (w : K) • u.val) := by abel
          _ = 0 := by rw [hx', hu', add_zero]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eq_top_iff]
        intro v _
        rcases Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : v ∈ W ⊔ U) with
          ⟨w0, hw0, u0, hu0, rfl⟩
        obtain ⟨x, hx⟩ := φ.surjective ⟨w0, hw0⟩
        have hxw0 : (φ x).val = w0 := congrArg Subtype.val hx
        subst hxw0
        have hx_sup : (φ x).val ∈ ⨆ w : ℤ, ρ.weightSpace w := by
          have hx' : x ∈ ⨆ w : ℤ, (sl2StdRep K m).weightSpace w := hS_top ▸ Submodule.mem_top
          let fφ : (Fin (m + 1) → K) →ₗ[K] V := W.subtype.comp φ.toLinearMap
          have hmem : fφ x ∈ (⨆ w : ℤ, (sl2StdRep K m).weightSpace w).map fφ := ⟨x, hx', rfl⟩
          rw [Submodule.map_iSup] at hmem
          have hle : (⨆ w : ℤ, ((sl2StdRep K m).weightSpace w).map fφ) ≤
              ⨆ w : ℤ, ρ.weightSpace w := iSup_mono fun w => by
            rintro _ ⟨y, hy, rfl⟩
            simpa only [fφ, LinearMap.comp_apply, Submodule.coe_subtype,
              LinearEquiv.coe_toLinearMap,
              ZeroMemClass.coe_zero, add_zero] using hwt_join w y 0 hy (zero_mem _)
          exact hle hmem
        have hu_sup : u0 ∈ ⨆ w : ℤ, ρ.weightSpace w := by
          have hu' : (⟨u0, hu0⟩ : U) ∈ ⨆ w : ℤ, (sl2Restrict ρ hU_sub).weightSpace w :=
            hU_top ▸ Submodule.mem_top
          have hmem : U.subtype ⟨u0, hu0⟩ ∈
              (⨆ w : ℤ, (sl2Restrict ρ hU_sub).weightSpace w).map U.subtype := ⟨⟨u0, hu0⟩, hu', rfl⟩
          rw [Submodule.map_iSup] at hmem
          have hle : (⨆ w : ℤ, ((sl2Restrict ρ hU_sub).weightSpace w).map U.subtype) ≤
              ⨆ w : ℤ, ρ.weightSpace w := iSup_mono fun w => by
            rintro _ ⟨y, hy, rfl⟩
            simpa only [Submodule.coe_subtype, map_zero, ZeroMemClass.coe_zero, zero_add] using
              hwt_join w 0 y (zero_mem _) hy
          exact hle hmem
        exact add_mem hx_sup hu_sup
      · intro w
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          rcases hwt_split (-(w : ℤ)) v hv with ⟨x, u, rfl, hx, hu⟩
          rw [map_add, hE_pow_φ, hE_pow_U]
          exact hwt_join w _ _ ((hS_lef w).left x hx) ((hU_lef w).left u hu)
        · intro v hv hEv0
          rcases hwt_split (-(w : ℤ)) v hv with ⟨x, u, rfl, hx, hu⟩
          rw [map_add, hE_pow_φ, hE_pow_U] at hEv0
          have hW0 : (φ (((sl2StdRep K m).E ^ w) x)).val = 0 := by
            have hneg : (φ (((sl2StdRep K m).E ^ w) x)).val =
                -(((sl2Restrict ρ hU_sub).E ^ w) u).val := eq_neg_of_add_eq_zero_left hEv0
            exact (Submodule.mem_bot K).mp (hcompl.disjoint.le_bot
              ⟨(φ _).property, hneg ▸ U.neg_mem (((sl2Restrict ρ hU_sub).E ^ w) u).property⟩)
          have hU0 : (((sl2Restrict ρ hU_sub).E ^ w) u).val = 0 := by
            rw [hW0, zero_add] at hEv0; exact hEv0
          have hx0 : x = 0 := (hS_lef w).right.left x hx
            (φ.injective (Subtype.ext (hW0.trans (congrArg Subtype.val (map_zero φ)).symm)))
          have hu0 : u = 0 := (hU_lef w).right.left u hu (Subtype.ext hU0)
          rw [hx0, hu0, map_zero]; simp
        · intro v hv
          rcases hwt_split (w : ℤ) v hv with ⟨x, u, rfl, hx, hu⟩
          obtain ⟨x', hx', hEx'⟩ := (hS_lef w).right.right x hx
          obtain ⟨u', hu', hEu'⟩ := (hU_lef w).right.right u hu
          refine ⟨(φ x').val + u'.val, hwt_join (-(w : ℤ)) x' u' hx' hu', ?_⟩
          rw [map_add, hE_pow_φ, hE_pow_U, hEx', hEu']
      · intro k hk v hv hEv0
        rcases hwt_split k v hv with ⟨x, u, rfl, hx, hu⟩
        rw [map_add, ← hE x] at hEv0
        have hW0 : (φ ((sl2StdRep K m).E x)).val = 0 := by
          have hneg : (φ ((sl2StdRep K m).E x)).val = -(ρ.E u.val) :=
            eq_neg_of_add_eq_zero_left hEv0
          exact (Submodule.mem_bot K).mp (hcompl.disjoint.le_bot
            ⟨(φ _).property, hneg ▸ U.neg_mem (hU_sub.left u.val u.property)⟩)
        have hU0 : ρ.E u.val = 0 := by rw [hW0, zero_add] at hEv0; exact hEv0
        have hx0 : x = 0 := hS_inj k hk x hx
          (φ.injective (Subtype.ext (hW0.trans (congrArg Subtype.val (map_zero φ)).symm)))
        have hu0 : u = 0 := hU_inj k hk u hu (Subtype.ext hU0)
        rw [hx0, hu0, map_zero]; simp
      · intro k hk v hv
        rcases hwt_split (k + 2) v hv with ⟨x, u, rfl, hx, hu⟩
        obtain ⟨x', hx', hEx'⟩ := hS_surj k hk x hx
        obtain ⟨u', hu', hEu'⟩ := hU_surj k hk u hu
        refine ⟨(φ x').val + u'.val, hwt_join k x' u' hx' hu', ?_⟩
        rw [map_add, ← hE x', hEx']
        congr 1
        exact congrArg Subtype.val hEu'

/-- **Complete `sl_2(K)` representation theory over every `[Field K] [CharZero K]`:** Weyl's
complete reducibility, integer weight-space decomposition, Hard Lefschetz symmetry and
unimodality, and classification of finite-dimensional irreducible representations. -/
theorem sl2Rep_weyl_lefschetz_and_classification {K : Type u} {V : Type v} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Sl2Rep K V) :
    (∀ W : Submodule K V, ρ.IsSubrep W → ∃ U : Submodule K V, ρ.IsSubrep U ∧ IsCompl W U) ∧
    (⨆ w : ℤ, ρ.weightSpace w) = ⊤ ∧
    (∀ w : ℕ,
      (∀ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v ∈ ρ.weightSpace (w : ℤ)) ∧
      (∀ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v = 0 → v = 0) ∧
      (∀ u ∈ ρ.weightSpace (w : ℤ), ∃ v ∈ ρ.weightSpace (-(w : ℤ)), (ρ.E ^ w) v = u) ∧
      Module.finrank K (ρ.weightSpace (-(w : ℤ))) = Module.finrank K (ρ.weightSpace (w : ℤ))) ∧
    (∀ k : ℤ, k ≤ -1 →
      (∀ v ∈ ρ.weightSpace k, ρ.E v = 0 → v = 0) ∧
      Module.finrank K (ρ.weightSpace k) ≤ Module.finrank K (ρ.weightSpace (k + 2))) ∧
    (∀ k : ℤ, -1 ≤ k →
      (∀ u ∈ ρ.weightSpace (k + 2), ∃ v ∈ ρ.weightSpace k, ρ.E v = u) ∧
      Module.finrank K (ρ.weightSpace (k + 2)) ≤ Module.finrank K (ρ.weightSpace k)) ∧
    ((1 ≤ Module.finrank K V ∧ ∀ W : Submodule K V, ρ.IsSubrep W → W = ⊥ ∨ W = ⊤) →
      let m := Module.finrank K V - 1
      ∃ φ : (Fin (m + 1) → K) ≃ₗ[K] V,
        (∀ x, φ ((sl2StdRep K m).E x) = ρ.E (φ x)) ∧
        (∀ x, φ ((sl2StdRep K m).F x) = ρ.F (φ x)) ∧
        ∀ x, φ ((sl2StdRep K m).H x) = ρ.H (φ x)) := by
  obtain ⟨htop, hlef, hinj, hsurj⟩ :=
    sl2Rep_weight_and_lefschetz_aux (Module.finrank K V) ρ rfl
  have hE_wt : ∀ (k : ℤ) (v : V), v ∈ ρ.weightSpace k → ρ.E v ∈ ρ.weightSpace (k + 2) := by
    intro k v hv
    rw [Sl2Rep.weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hv ⊢
    rw [sl2_H_E_apply, sub_eq_zero.mp hv, map_smul, ← add_smul]
    push_cast; rw [sub_self]
  refine ⟨sl2_weyl_complete_reducibility ρ, htop, ?_, ?_, ?_, ?_⟩
  · intro w
    rcases hlef w with ⟨hmap, hinj_w, hsurj_w⟩
    refine ⟨hmap, hinj_w, hsurj_w, ?_⟩
    let f : ρ.weightSpace (-(w : ℤ)) →ₗ[K] ρ.weightSpace (w : ℤ) :=
      { toFun := fun v => ⟨(ρ.E ^ w) v.val, hmap v.val v.property⟩
        map_add' := fun a b => Subtype.ext (map_add _ a.val b.val)
        map_smul' := fun c a => Subtype.ext (map_smul _ c a.val) }
    have hbij : Function.Bijective f := by
      refine ⟨fun a b h => Subtype.ext ?_, fun u => ?_⟩
      · have h0 : (ρ.E ^ w) (a.val - b.val) = 0 := by
          rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val h)
        exact sub_eq_zero.mp (hinj_w _ (sub_mem a.property b.property) h0)
      · obtain ⟨v, hv, hEv⟩ := hsurj_w u.val u.property
        exact ⟨⟨v, hv⟩, Subtype.ext hEv⟩
    exact (LinearEquiv.ofBijective f hbij).finrank_eq
  · intro k hk
    refine ⟨hinj k hk, ?_⟩
    let f : ρ.weightSpace k →ₗ[K] ρ.weightSpace (k + 2) :=
      { toFun := fun v => ⟨ρ.E v.val, hE_wt k v.val v.property⟩
        map_add' := fun a b => Subtype.ext (map_add _ a.val b.val)
        map_smul' := fun c a => Subtype.ext (map_smul _ c a.val) }
    have hf_inj : Function.Injective f := fun a b h => Subtype.ext (by
      have h0 : ρ.E (a.val - b.val) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val h)
      exact sub_eq_zero.mp (hinj k hk _ (sub_mem a.property b.property) h0))
    exact LinearMap.finrank_le_finrank_of_injective hf_inj
  · intro k hk
    refine ⟨hsurj k hk, ?_⟩
    let f : ρ.weightSpace k →ₗ[K] ρ.weightSpace (k + 2) :=
      { toFun := fun v => ⟨ρ.E v.val, hE_wt k v.val v.property⟩
        map_add' := fun a b => Subtype.ext (map_add _ a.val b.val)
        map_smul' := fun c a => Subtype.ext (map_smul _ c a.val) }
    have hf_surj : Function.Surjective f := fun u => by
      obtain ⟨v, hv, hEv⟩ := hsurj k hk u.val u.property
      exact ⟨⟨v, hv⟩, Subtype.ext hEv⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top] at hrn
    omega
  · rintro ⟨hdim_pos, hirred⟩
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hdim_pos
    obtain ⟨m, W, φ, hW_sub, hE, hF, hH⟩ := sl2_exists_highest_weight_subrep ρ hnt
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      have hdim : Module.finrank K W = 0 := by rw [hbot, finrank_bot]
      have hdim' : Module.finrank K W = m + 1 := by
        rw [← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega
    have hW_top : W = ⊤ := (hirred W hW_sub).resolve_left hW_ne
    have hdim_V : Module.finrank K V = m + 1 := by
      rw [← finrank_top K V, ← hW_top, ← φ.finrank_eq, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    have hm_eq : Module.finrank K V - 1 = m := by omega
    rw [hm_eq]
    let eTop : W ≃ₗ[K] V :=
      (LinearEquiv.ofEq W ⊤ hW_top).trans Submodule.topEquiv
    refine ⟨φ.trans eTop, fun x => ?_, fun x => ?_, fun x => ?_⟩
    · exact hE x
    · exact hF x
    · exact hH x

/-! #### Tensor product `sl_2`-representations and Clebsch–Gordan decomposition -/

private def sl2TensorLeft {K : Type u} [Field K] {m n : ℕ}
    (A : Module.End K (Fin (m + 1) → K)) : Module.End K (Fin (m + 1) × Fin (n + 1) → K) where
  toFun f p := A (fun a => f (a, p.snd)) p.fst
  map_add' f g := by
    ext p
    change A ((fun a => f (a, p.snd)) + (fun a => g (a, p.snd))) p.fst = _
    rw [map_add]; rfl
  map_smul' c f := by
    ext p
    change A (c • (fun a => f (a, p.snd))) p.fst = _
    rw [map_smul]; rfl

private def sl2TensorRight {K : Type u} [Field K] {m n : ℕ}
    (B : Module.End K (Fin (n + 1) → K)) : Module.End K (Fin (m + 1) × Fin (n + 1) → K) where
  toFun f p := B (fun b => f (p.fst, b)) p.snd
  map_add' f g := by
    ext p
    change B ((fun b => f (p.fst, b)) + (fun b => g (p.fst, b))) p.snd = _
    rw [map_add]; rfl
  map_smul' c f := by
    ext p
    change B (c • (fun b => f (p.fst, b))) p.snd = _
    rw [map_smul]; rfl

private lemma sl2TensorLeft_pure {K : Type u} [Field K] {m n : ℕ}
    (A : Module.End K (Fin (m + 1) → K)) (u : Fin (m + 1) → K) (v : Fin (n + 1) → K) :
    sl2TensorLeft (n := n) A (fun p => u p.fst * v p.snd) = fun p => A u p.fst * v p.snd := by
  ext p
  change A (fun a => u a * v p.snd) p.fst = A u p.fst * v p.snd
  have hfun : (fun a => u a * v p.snd) = v p.snd • u := funext fun a => mul_comm _ _
  rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma sl2TensorRight_pure {K : Type u} [Field K] {m n : ℕ}
    (B : Module.End K (Fin (n + 1) → K)) (u : Fin (m + 1) → K) (v : Fin (n + 1) → K) :
    sl2TensorRight (m := m) B (fun p => u p.fst * v p.snd) = fun p => u p.fst * B v p.snd := by
  ext p
  change B (u p.fst • v) p.snd = u p.fst * B v p.snd
  rw [map_smul]; rfl

private lemma sl2TensorLeft_comp {K : Type u} [Field K] {m n : ℕ}
    (A₁ A₂ : Module.End K (Fin (m + 1) → K)) :
    sl2TensorLeft (n := n) (A₁.comp A₂) = (sl2TensorLeft A₁).comp (sl2TensorLeft A₂) := by
  apply LinearMap.ext; intro f; ext p; rfl

private lemma sl2TensorRight_comp {K : Type u} [Field K] {m n : ℕ}
    (B₁ B₂ : Module.End K (Fin (n + 1) → K)) :
    sl2TensorRight (m := m) (B₁.comp B₂) = (sl2TensorRight B₁).comp (sl2TensorRight B₂) := by
  apply LinearMap.ext; intro f; ext p; rfl

private lemma sl2TensorLeft_sub {K : Type u} [Field K] {m n : ℕ}
    (A₁ A₂ : Module.End K (Fin (m + 1) → K)) :
    sl2TensorLeft (n := n) (A₁ - A₂) = sl2TensorLeft A₁ - sl2TensorLeft A₂ := by
  apply LinearMap.ext; intro f; ext p; rfl

private lemma sl2TensorRight_sub {K : Type u} [Field K] {m n : ℕ}
    (B₁ B₂ : Module.End K (Fin (n + 1) → K)) :
    sl2TensorRight (m := m) (B₁ - B₂) = sl2TensorRight B₁ - sl2TensorRight B₂ := by
  apply LinearMap.ext; intro f; ext p; rfl

private lemma sl2TensorLeft_smul {K : Type u} [Field K] {m n : ℕ}
    (c : K) (A : Module.End K (Fin (m + 1) → K)) :
    sl2TensorLeft (n := n) (c • A) = c • sl2TensorLeft A := by
  apply LinearMap.ext; intro f; ext p; rfl

private lemma sl2TensorRight_smul {K : Type u} [Field K] {m n : ℕ}
    (c : K) (B : Module.End K (Fin (n + 1) → K)) :
    sl2TensorRight (m := m) (c • B) = c • sl2TensorRight B := by
  apply LinearMap.ext; intro f; ext p; rfl

private lemma sl2TensorLeft_comm_right {K : Type u} [Field K] {m n : ℕ}
    (A : Module.End K (Fin (m + 1) → K)) (B : Module.End K (Fin (n + 1) → K)) :
    (sl2TensorLeft (n := n) A).comp (sl2TensorRight (m := m) B) =
      (sl2TensorRight (m := m) B).comp (sl2TensorLeft (n := n) A) := by
  apply LinearMap.ext; intro f
  have hf : f = ∑ q : Fin (m + 1) × Fin (n + 1),
      f q • (fun p : Fin (m + 1) × Fin (n + 1) =>
        (Pi.single q.fst (1 : K) : Fin (m + 1) → K) p.fst *
          (Pi.single q.snd (1 : K) : Fin (n + 1) → K) p.snd) := by
    ext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      by_cases h1 : p.fst = q.fst
      · have h2 : p.snd ≠ q.snd := fun h2 => hqp (Prod.ext h1.symm h2.symm)
        simp [Pi.single_apply, h2]
      · simp [Pi.single_apply, h1]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  rw [hf, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
    sl2TensorRight_pure, sl2TensorLeft_pure, sl2TensorLeft_pure, sl2TensorRight_pure]

private def sl2TensorStdRep (K : Type u) [Field K] (m n : ℕ) :
    Sl2Rep K (Fin (m + 1) × Fin (n + 1) → K) where
  E := sl2TensorLeft (sl2StdRep K m).E + sl2TensorRight (sl2StdRep K n).E
  F := sl2TensorLeft (sl2StdRep K m).F + sl2TensorRight (sl2StdRep K n).F
  H := sl2TensorLeft (sl2StdRep K m).H + sl2TensorRight (sl2StdRep K n).H
  comm_H_E := by
    simp only [LinearMap.comp_add, LinearMap.add_comp, ← sl2TensorLeft_comp, ← sl2TensorRight_comp]
    rw [sl2TensorLeft_comm_right (sl2StdRep K m).H (sl2StdRep K n).E,
      sl2TensorLeft_comm_right (sl2StdRep K m).E (sl2StdRep K n).H]
    have h1 : sl2TensorLeft (n := n) ((sl2StdRep K m).H.comp (sl2StdRep K m).E) -
        sl2TensorLeft (n := n) ((sl2StdRep K m).E.comp (sl2StdRep K m).H) =
        (2 : K) • sl2TensorLeft (n := n) (sl2StdRep K m).E := by
      rw [← sl2TensorLeft_sub, (sl2StdRep K m).comm_H_E, sl2TensorLeft_smul]
    have h2 : sl2TensorRight (m := m) ((sl2StdRep K n).H.comp (sl2StdRep K n).E) -
        sl2TensorRight (m := m) ((sl2StdRep K n).E.comp (sl2StdRep K n).H) =
        (2 : K) • sl2TensorRight (m := m) (sl2StdRep K n).E := by
      rw [← sl2TensorRight_sub, (sl2StdRep K n).comm_H_E, sl2TensorRight_smul]
    rw [smul_add, ← h1, ← h2]
    abel
  comm_H_F := by
    simp only [LinearMap.comp_add, LinearMap.add_comp, ← sl2TensorLeft_comp, ← sl2TensorRight_comp]
    rw [sl2TensorLeft_comm_right (sl2StdRep K m).H (sl2StdRep K n).F,
      sl2TensorLeft_comm_right (sl2StdRep K m).F (sl2StdRep K n).H]
    have h1 : sl2TensorLeft (n := n) ((sl2StdRep K m).H.comp (sl2StdRep K m).F) -
        sl2TensorLeft (n := n) ((sl2StdRep K m).F.comp (sl2StdRep K m).H) =
        (-2 : K) • sl2TensorLeft (n := n) (sl2StdRep K m).F := by
      rw [← sl2TensorLeft_sub, (sl2StdRep K m).comm_H_F, sl2TensorLeft_smul]
    have h2 : sl2TensorRight (m := m) ((sl2StdRep K n).H.comp (sl2StdRep K n).F) -
        sl2TensorRight (m := m) ((sl2StdRep K n).F.comp (sl2StdRep K n).H) =
        (-2 : K) • sl2TensorRight (m := m) (sl2StdRep K n).F := by
      rw [← sl2TensorRight_sub, (sl2StdRep K n).comm_H_F, sl2TensorRight_smul]
    rw [smul_add, ← h1, ← h2]
    abel
  comm_E_F := by
    simp only [LinearMap.comp_add, LinearMap.add_comp, ← sl2TensorLeft_comp, ← sl2TensorRight_comp]
    rw [sl2TensorLeft_comm_right (sl2StdRep K m).E (sl2StdRep K n).F,
      sl2TensorLeft_comm_right (sl2StdRep K m).F (sl2StdRep K n).E]
    have h1 : sl2TensorLeft (n := n) ((sl2StdRep K m).E.comp (sl2StdRep K m).F) -
        sl2TensorLeft (n := n) ((sl2StdRep K m).F.comp (sl2StdRep K m).E) =
        sl2TensorLeft (n := n) (sl2StdRep K m).H := by
      rw [← sl2TensorLeft_sub, (sl2StdRep K m).comm_E_F]
    have h2 : sl2TensorRight (m := m) ((sl2StdRep K n).E.comp (sl2StdRep K n).F) -
        sl2TensorRight (m := m) ((sl2StdRep K n).F.comp (sl2StdRep K n).E) =
        sl2TensorRight (m := m) (sl2StdRep K n).H := by
      rw [← sl2TensorRight_sub, (sl2StdRep K n).comm_E_F]
    rw [← h1, ← h2]
    abel

/-- Helper: `finrank` of an independent supremum over a finite index type equals the sum of
`finrank`s. -/
private lemma finrank_iSup_of_iSupIndep {K : Type u} {V : Type v} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type*} [Fintype ι]
    (S : ι → Submodule K V) (hS : iSupIndep S) :
    Module.finrank K ↥(⨆ i : ι, S i) = ∑ i : ι, Module.finrank K (S i) := by
  classical
  have hfin : ∀ s : Finset ι,
      Module.finrank K ↥(⨆ i ∈ s, S i) = ∑ i ∈ s, Module.finrank K (S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hsup : (⨆ i ∈ insert a s, S i) = S a ⊔ (⨆ i ∈ s, S i) := by
        simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      have hdisj : Disjoint (S a) (⨆ i ∈ s, S i) := by
        refine Disjoint.mono_right ?_ (hS.disjoint_biSup fun h => ha h)
        exact iSup₂_mono' fun i hi => ⟨i, hi, le_rfl⟩
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ i ∈ s, S i)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hmod
      rw [hsup, hmod, ih]
  have htop : (⨆ i ∈ (Finset.univ : Finset ι), S i) = ⨆ i : ι, S i := by simp
  rw [← htop]
  exact hfin Finset.univ

private lemma finrank_weightSpace_of_diag_H {K : Type u} {ι : Type*} [Field K] [CharZero K]
    [Fintype ι] (ρ : Sl2Rep K (ι → K)) (wt : ι → ℤ)
    (hH : ∀ (f : ι → K) (i : ι), ρ.H f i = (wt i : K) * f i) (w : ℤ) :
    Module.finrank K (ρ.weightSpace w) =
      ((Finset.univ : Finset ι).filter fun i => wt i = w).card := by
  classical
  let P := (Finset.univ : Finset ι).filter fun i => wt i = w
  have hmem : ∀ f : ι → K, f ∈ ρ.weightSpace w ↔ ∀ i, i ∉ P → f i = 0 := by
    intro f
    simp only [Sl2Rep.weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, funext_iff, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      hH, P, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hf i hi
      have hsub : ((wt i - w : ℤ) : K) * f i = 0 := by
        rw [Int.cast_sub, sub_mul]; exact hf i
      have hne : ((wt i - w : ℤ) : K) ≠ 0 := by
        rw [Int.cast_ne_zero]; exact sub_ne_zero.mpr hi
      exact (mul_eq_zero.mp hsub).resolve_left hne
    · intro hf i
      by_cases hi : wt i = w
      · rw [hi, sub_self]
      · rw [hf i hi, mul_zero, mul_zero, sub_self]
  let e : ρ.weightSpace w ≃ₗ[K] (P → K) :=
    { toFun := fun f q => f.val q.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun i => if h : i ∈ P then g ⟨i, h⟩ else 0,
        (hmem _).mpr fun i hi => dite_eq_right hi⟩
      left_inv := fun f => Subtype.ext (funext fun i => by
        dsimp only
        by_cases hi : i ∈ P
        · exact dite_eq_left hi
        · rw [dite_eq_right hi, ((hmem f.val).mp f.property) i hi])
      right_inv := fun g => funext fun q => dite_eq_left q.property }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- **Clebsch–Gordan decomposition** `V(m) ⊗ V(n) ≅ ⨁_{j = 0}^{min m n} V(m + n - 2j)` for
finite-dimensional irreducible `sl_2(K)`-representations over every `[Field K] [CharZero K]`. -/
theorem sl2_clebsch_gordan_decomposition (K : Type u) [Field K] [CharZero K] (m n : ℕ) :
    ∃ (ρ : Sl2Rep K (Fin (m + 1) × Fin (n + 1) → K))
      (S : Fin (min m n + 1) → Submodule K (Fin (m + 1) × Fin (n + 1) → K)),
      (∀ (u : Fin (m + 1) → K) (v : Fin (n + 1) → K),
        ρ.E (fun p => u p.fst * v p.snd) =
          (fun p => (sl2StdRep K m).E u p.fst * v p.snd + u p.fst * (sl2StdRep K n).E v p.snd) ∧
        ρ.F (fun p => u p.fst * v p.snd) =
          (fun p => (sl2StdRep K m).F u p.fst * v p.snd + u p.fst * (sl2StdRep K n).F v p.snd) ∧
        ρ.H (fun p => u p.fst * v p.snd) =
          (fun p => (sl2StdRep K m).H u p.fst * v p.snd + u p.fst * (sl2StdRep K n).H v p.snd)) ∧
      (∀ (w : ℤ),
        Module.finrank K (ρ.weightSpace w) =
          ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p =>
            ((m : ℤ) - 2 * (p.fst.val : ℤ)) + ((n : ℤ) - 2 * (p.snd.val : ℤ)) = w).card) ∧
      (⨆ j : Fin (min m n + 1), S j) = ⊤ ∧
      (∀ j : Fin (min m n + 1),
        ρ.IsSubrep (S j) ∧
        Disjoint (S j) (⨆ i : Fin (min m n + 1), if i = j then ⊥ else S i) ∧
        ∃ φ : (Fin (m + n - 2 * j.val + 1) → K) ≃ₗ[K] S j,
          (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).E x)).val = ρ.E (φ x).val) ∧
          (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).F x)).val = ρ.F (φ x).val) ∧
          ∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).H x)).val = ρ.H (φ x).val) ∧
      (m + 1) * (n + 1) = ∑ j : Fin (min m n + 1), (m + n - 2 * j.val + 1) := by
  let ρ := sl2TensorStdRep K m n
  have hleibniz : ∀ (u : Fin (m + 1) → K) (v : Fin (n + 1) → K),
      ρ.E (fun p => u p.fst * v p.snd) =
        (fun p => (sl2StdRep K m).E u p.fst * v p.snd + u p.fst * (sl2StdRep K n).E v p.snd) ∧
      ρ.F (fun p => u p.fst * v p.snd) =
        (fun p => (sl2StdRep K m).F u p.fst * v p.snd + u p.fst * (sl2StdRep K n).F v p.snd) ∧
      ρ.H (fun p => u p.fst * v p.snd) =
        (fun p => (sl2StdRep K m).H u p.fst * v p.snd + u p.fst * (sl2StdRep K n).H v p.snd) := by
    intro u v
    refine ⟨?_, ?_, ?_⟩
    · change sl2TensorLeft (sl2StdRep K m).E (fun p => u p.fst * v p.snd) +
        sl2TensorRight (sl2StdRep K n).E (fun p => u p.fst * v p.snd) = _
      rw [sl2TensorLeft_pure, sl2TensorRight_pure]; rfl
    · change sl2TensorLeft (sl2StdRep K m).F (fun p => u p.fst * v p.snd) +
        sl2TensorRight (sl2StdRep K n).F (fun p => u p.fst * v p.snd) = _
      rw [sl2TensorLeft_pure, sl2TensorRight_pure]; rfl
    · change sl2TensorLeft (sl2StdRep K m).H (fun p => u p.fst * v p.snd) +
        sl2TensorRight (sl2StdRep K n).H (fun p => u p.fst * v p.snd) = _
      rw [sl2TensorLeft_pure, sl2TensorRight_pure]; rfl
  let wtOf (p : Fin (m + 1) × Fin (n + 1)) : ℤ :=
    ((m : ℤ) - 2 * (p.fst.val : ℤ)) + ((n : ℤ) - 2 * (p.snd.val : ℤ))
  have hH_apply : ∀ (f : Fin (m + 1) × Fin (n + 1) → K) (p : Fin (m + 1) × Fin (n + 1)),
      ρ.H f p = (wtOf p : K) * f p := by
    intro f p
    change (((m : ℤ) - 2 * (p.fst.val : ℤ) : ℤ) : K) * f p +
      (((n : ℤ) - 2 * (p.snd.val : ℤ) : ℤ) : K) * f p = (wtOf p : K) * f p
    rw [← add_mul, ← Int.cast_add]
  have hwt_dim : ∀ w : ℤ,
      Module.finrank K (ρ.weightSpace w) =
        ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p => wtOf p = w).card :=
    finrank_weightSpace_of_diag_H ρ wtOf hH_apply
  have hcard_wj : ∀ j : Fin (min m n + 1),
      ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p =>
        wtOf p = (m : ℤ) + (n : ℤ) - 2 * (j.val : ℤ)).card = j.val + 1 := by
    intro j
    let P := (Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p =>
      wtOf p = (m : ℤ) + (n : ℤ) - 2 * (j.val : ℤ)
    have hj_le_m : j.val ≤ m := by omega
    have hj_le_n : j.val ≤ n := by omega
    let g : Fin (j.val + 1) → Fin (m + 1) × Fin (n + 1) :=
      fun a => (⟨a.val, by omega⟩, ⟨j.val - a.val, by omega⟩)
    have hbij : P = Finset.univ.image g := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, wtOf, g]
      constructor
      · intro h
        have hab : a.val + b.val = j.val := by omega
        refine ⟨⟨a.val, by omega⟩, Prod.ext rfl (Fin.ext (by dsimp only; omega))⟩
      · rintro ⟨c, hcg⟩
        have h1 : c.val = a.val := congrArg (fun p => p.fst.val) hcg
        have h2 : j.val - c.val = b.val := congrArg (fun p => p.snd.val) hcg
        omega
    have hginj : Function.Injective g := fun a₁ a₂ h =>
      Fin.ext (congrArg (fun p => p.fst.val) h)
    change P.card = j.val + 1
    rw [hbij, Finset.card_image_of_injective _ hginj, Finset.card_fin]
  have hcard_wj2 : ∀ j : Fin (min m n + 1),
      ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p =>
        wtOf p = (m : ℤ) + (n : ℤ) - 2 * (j.val : ℤ) + 2).card = j.val := by
    intro j
    by_cases hj0 : j.val = 0
    · rw [hj0]
      have hemp : ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter fun p =>
          wtOf p = (m : ℤ) + (n : ℤ) - 2 * ((0 : ℕ) : ℤ) + 2) = ∅ := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          wtOf]
        omega
      rw [hemp, Finset.card_empty]
    · let j' : Fin (min m n + 1) := ⟨j.val - 1, by omega⟩
      have heq : (m : ℤ) + (n : ℤ) - 2 * (j.val : ℤ) + 2 =
          (m : ℤ) + (n : ℤ) - 2 * (j'.val : ℤ) := by dsimp only [j']; omega
      rw [heq, hcard_wj j']
      dsimp only [j']; omega
  have hE_wt : ∀ (w : ℤ) (v : Fin (m + 1) × Fin (n + 1) → K),
      v ∈ ρ.weightSpace w → ρ.E v ∈ ρ.weightSpace (w + 2) := by
    intro w v hv
    rw [Sl2Rep.weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hv ⊢
    rw [sl2_H_E_apply, sub_eq_zero.mp hv, map_smul, ← add_smul]
    push_cast; rw [sub_self]
  have hex_summand : ∀ j : Fin (min m n + 1),
      ∃ (W : Submodule K (Fin (m + 1) × Fin (n + 1) → K))
        (φ : (Fin (m + n - 2 * j.val + 1) → K) ≃ₗ[K] W),
        ρ.IsSubrep W ∧
        (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).E x)).val = ρ.E (φ x).val) ∧
        (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).F x)).val = ρ.F (φ x).val) ∧
        (∀ x, (φ ((sl2StdRep K (m + n - 2 * j.val)).H x)).val = ρ.H (φ x).val) := by
    intro j
    let wj : ℤ := (m : ℤ) + (n : ℤ) - 2 * (j.val : ℤ)
    let fE : ρ.weightSpace wj →ₗ[K] ρ.weightSpace (wj + 2) :=
      { toFun := fun v => ⟨ρ.E v.val, hE_wt wj v.val v.property⟩
        map_add' := fun a b => Subtype.ext (map_add _ a.val b.val)
        map_smul' := fun c a => Subtype.ext (map_smul _ c a.val) }
    have hker_pos : 0 < Module.finrank K (LinearMap.ker fE) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker fE
      have hrg_le : Module.finrank K (LinearMap.range fE) ≤
          Module.finrank K (ρ.weightSpace (wj + 2)) := Submodule.finrank_le _
      have hdom : Module.finrank K (ρ.weightSpace wj) = j.val + 1 :=
        (hwt_dim wj).trans (hcard_wj j)
      have hcod : Module.finrank K (ρ.weightSpace (wj + 2)) = j.val :=
        (hwt_dim (wj + 2)).trans (hcard_wj2 j)
      omega
    have hker_nt : Nontrivial (LinearMap.ker fE) :=
      Module.nontrivial_of_finrank_pos (R := K) hker_pos
    obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ := exists_ne (0 : LinearMap.ker fE)
    have hv_val_ne : v.val ≠ 0 := fun h0 => hv_ne (Subtype.ext (Subtype.ext h0))
    have hv_E : ρ.E v.val = 0 := congrArg Subtype.val hv_ker
    have hv_H : ρ.H v.val = ((m + n - 2 * j.val : ℕ) : K) • v.val := by
      have hmem : v.val ∈ LinearMap.ker (ρ.H - (wj : K) • LinearMap.id) := v.property
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply] at hmem
      have h1 := sub_eq_zero.mp hmem
      have hcast : (wj : K) = ((m + n - 2 * j.val : ℕ) : K) := by
        have hle : 2 * j.val ≤ m + n := by omega
        have heq : wj = ((m + n - 2 * j.val : ℕ) : ℤ) := by dsimp only [wj]; omega
        rw [heq, Int.cast_natCast]
      rwa [hcast] at h1
    obtain ⟨d, W, φ, hd_eq, _, hW_sub, hEφ, hFφ, hHφ⟩ :=
      sl2_subrep_of_highest_weight_vector ρ hv_val_ne hv_H hv_E
    have hd_nat : m + n - 2 * j.val = d := Nat.cast_injective hd_eq
    subst hd_nat
    exact ⟨W, φ, hW_sub, hEφ, hFφ, hHφ⟩
  choose S φ hS_sub hφE hφF hφH using hex_summand
  let casVal (j : Fin (min m n + 1)) : K :=
    (((m + n - 2 * j.val) * (m + n - 2 * j.val + 2) : ℕ) : K)
  have hcas_inj : Function.Injective casVal := by
    intro i j hij
    have hnat : (m + n - 2 * i.val) * (m + n - 2 * i.val + 2) =
        (m + n - 2 * j.val) * (m + n - 2 * j.val + 2) := Nat.cast_injective hij
    have ha_eq : m + n - 2 * i.val = m + n - 2 * j.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (m + n - 2 * i.val) * (m + n - 2 * i.val + 2) <
            (m + n - 2 * j.val) * (m + n - 2 * j.val + 2) := by nlinarith
        omega
      · have hmul : (m + n - 2 * j.val) * (m + n - 2 * j.val + 2) <
            (m + n - 2 * i.val) * (m + n - 2 * i.val + 2) := by nlinarith
        omega
    exact Fin.ext (by omega)
  have hS_cas : ∀ j : Fin (min m n + 1),
      S j ≤ Module.End.eigenspace (sl2Casimir ρ) (casVal j) := by
    intro j w hw
    rw [Module.End.mem_eigenspace_iff]
    obtain ⟨x, hx⟩ := (φ j).surjective ⟨w, hw⟩
    have hxw : (φ j x).val = w := congrArg Subtype.val hx
    rw [← hxw]
    have hC_map : sl2Casimir ρ (φ j x).val =
        (φ j (sl2Casimir (sl2StdRep K (m + n - 2 * j.val)) x)).val := by
      simp only [sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        ← hφE j, ← hφF j, ← hφH j, map_add, map_smul, Submodule.coe_add, SetLike.val_smul]
    rw [hC_map, sl2Casimir_stdRep, map_smul, SetLike.val_smul]
  have hS_indep : iSupIndep S :=
    ((Module.End.eigenspaces_iSupIndep (sl2Casimir ρ)).comp hcas_inj).mono hS_cas
  have hdim_sum : (m + 1) * (n + 1) = ∑ j : Fin (min m n + 1), (m + n - 2 * j.val + 1) := by
    have haux : ∀ k : ℕ, k ≤ min m n →
        ∑ j : Fin (k + 1), (m + n - 2 * j.val + 1) = (k + 1) * (m + n + 1 - k) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have h1 : 2 * (k + 1) ≤ m + n := by omega
        have h2 : k + 1 ≤ m + n + 1 := by omega
        zify [h1, h2, show k ≤ m + n + 1 by omega]
        ring
    rw [haux (min m n) le_rfl]
    by_cases hmn : m ≤ n
    · rw [min_eq_left hmn]
      have : m + n + 1 - m = n + 1 := by omega
      rw [this]
    · rw [min_eq_right (by omega)]
      have : m + n + 1 - n = m + 1 := by omega
      rw [this, mul_comm]
  have hsup_top : (⨆ j : Fin (min m n + 1), S j) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_iSup_of_iSupIndep S hS_indep, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hdim_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (φ j).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  refine ⟨ρ, S, hleibniz, hwt_dim, hsup_top, fun j => ?_, hdim_sum⟩
  refine ⟨hS_sub j, ?_, φ j, hφE j, hφF j, hφH j⟩
  have hdisj : Disjoint (S j) (⨆ i ∈ Finset.univ.erase j, S i) :=
    hS_indep.disjoint_biSup (Finset.notMem_erase j Finset.univ)
  refine Disjoint.mono_right ?_ hdisj
  refine iSup_le fun i => ?_
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right hij]
    exact le_iSup₂_of_le i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) le_rfl

/-! #### Gaussian `q`-binomial coefficients, box partitions, and Sylvester–Stanley unimodality -/

/-- Coefficient of `q^d` in the Gaussian binomial polynomial `[n choose k]_q`, defined by the
`q`-Pascal recurrence `[n + 1 choose k + 1]_q = [n choose k + 1]_q + q^{n - k} [n choose k]_q`. -/
@[expose] def qBinomCoeff : ℕ → ℕ → ℕ → ℕ
  | _, 0, d => if d = 0 then 1 else 0
  | 0, _ + 1, _ => 0
  | n + 1, k + 1, d =>
      if n < k then 0
      else qBinomCoeff n (k + 1) d +
        if n - k ≤ d then qBinomCoeff n k (d - (n - k)) else 0

/-- An integer partition of `d` fitting inside a `k × m` rectangle (at most `k` parts, each at
most `m`, stored in weakly decreasing order). -/
structure BoxPartition (k m d : ℕ) where
  /-- The `k` parts in weakly decreasing order. -/
  parts : Fin k → ℕ
  /-- Parts are weakly decreasing (`i ≤ j → parts j ≤ parts i`). -/
  antitone : ∀ ⦃i j : Fin k⦄, i ≤ j → parts j ≤ parts i
  /-- Each part is bounded above by the box width `m`. -/
  le_width : ∀ i : Fin k, parts i ≤ m
  /-- The parts sum to `d`. -/
  sum_eq : (∑ i : Fin k, parts i) = d

private lemma qBinomCoeff_eq_zero_of_lt {n k d : ℕ} (h : n < k) :
    qBinomCoeff n k d = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [qBinomCoeff]
      exact ite_eq_left (by omega : n < k)

private lemma orderEmbOfFin_gap {n k : ℕ} {S : Finset (Fin n)} (hcard : S.card = k) :
    ∀ (i j : Fin k), i ≤ j →
      (S.orderEmbOfFin hcard i).val + (j.val - i.val) ≤ (S.orderEmbOfFin hcard j).val := by
  intro i j hij
  have hstep : ∀ d : ℕ, ∀ (a b : Fin k), b.val = a.val + d →
      (S.orderEmbOfFin hcard a).val + d ≤ (S.orderEmbOfFin hcard b).val := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have : a = b := Fin.ext (by omega)
      subst this; omega
    | succ d ih =>
      intro a b hab
      let b' : Fin k := ⟨a.val + d, by omega⟩
      have h1 := ih a b' rfl
      have hlt : b' < b := Fin.lt_def.mpr (by dsimp only [b']; omega)
      have hstrict := (S.orderEmbOfFin hcard).strictMono hlt
      have hval : (S.orderEmbOfFin hcard b').val < (S.orderEmbOfFin hcard b).val :=
        Fin.lt_def.mp hstrict
      omega
  exact hstep (j.val - i.val) i j (by have := Fin.le_def.mp hij; omega)

private lemma orderEmbOfFin_ge_idx {n k : ℕ} {S : Finset (Fin n)} (hcard : S.card = k)
    (i : Fin k) : i.val ≤ (S.orderEmbOfFin hcard i).val := by
  have h0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hgap := orderEmbOfFin_gap hcard ⟨0, h0⟩ i (Fin.le_def.mpr (Nat.zero_le _))
  dsimp only at hgap
  omega

private lemma orderEmbOfFin_sub_le {n k : ℕ} {S : Finset (Fin n)} (hcard : S.card = k)
    (i : Fin k) : (S.orderEmbOfFin hcard i).val - i.val ≤ n - k := by
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let last : Fin k := ⟨k - 1, by omega⟩
  have hgap := orderEmbOfFin_gap hcard i last (Fin.le_def.mpr (by dsimp only [last]; omega))
  have hlt : (S.orderEmbOfFin hcard last).val < n := (S.orderEmbOfFin hcard last).isLt
  dsimp only [last] at hgap
  omega

private lemma sum_finset_ge_min {n k : ℕ} {S : Finset (Fin n)} (hcard : S.card = k) :
    k * (k - 1) / 2 ≤ ∑ s ∈ S, s.val := by
  rw [← Finset.sum_range_id k, ← Fin.sum_univ_eq_sum_range (fun m => m) k]
  have hsum : ∑ s ∈ S, s.val = ∑ i : Fin k, (S.orderEmbOfFin hcard i).val := by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ S hcard]
    rw [Finset.sum_image (fun a _ b _ h => (S.orderEmbOfFin hcard).injective h)]
  rw [hsum]
  exact Finset.sum_le_sum fun i _ => orderEmbOfFin_ge_idx hcard i

/-- Bijection between `BoxPartition k (n - k) d` and `k`-subsets of `Fin n` with shifted element
sum `d + k(k - 1)/2`. -/
private def boxPartitionEquivSubsets (n k d : ℕ) (hkn : k ≤ n) :
    BoxPartition k (n - k) d ≃
      {S : Finset (Fin n) // S.card = k ∧ (∑ s ∈ S, s.val) = d + k * (k - 1) / 2} where
  toFun bp :=
    let f : Fin k ↪o Fin n :=
      OrderEmbedding.ofStrictMono
        (fun i => ⟨bp.parts ⟨k - 1 - i.val, by omega⟩ + i.val, by
          have hw := bp.le_width ⟨k - 1 - i.val, by omega⟩
          omega⟩)
        (by
          intro i j hij
          have hij' : i.val < j.val := Fin.lt_def.mp hij
          have hrev : (⟨k - 1 - j.val, by omega⟩ : Fin k) ≤ ⟨k - 1 - i.val, by omega⟩ :=
            Fin.le_def.mpr (by dsimp only; omega)
          have hant := bp.antitone hrev
          exact Fin.lt_def.mpr (by dsimp only; omega))
    ⟨Finset.univ.image f, by
      refine ⟨?_, ?_⟩
      · rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
      · rw [Finset.sum_image (fun a _ b _ h => f.injective h)]
        have hsum_parts :
            (∑ i : Fin k, bp.parts ⟨k - 1 - i.val, by omega⟩) = ∑ i : Fin k, bp.parts i := by
          have hrev : ∀ i : Fin k, (⟨k - 1 - i.val, by omega⟩ : Fin k) = i.rev := fun i =>
            Fin.ext (by simp [Fin.val_rev]; omega)
          simp_rw [hrev]
          exact Equiv.sum_comp Fin.revPerm bp.parts
        have hsplit : ∑ i : Fin k, (f i).val =
            (∑ i : Fin k, bp.parts ⟨k - 1 - i.val, by omega⟩) + ∑ i : Fin k, i.val := by
          rw [← Finset.sum_add_distrib]
          rfl
        rw [hsplit, hsum_parts, bp.sum_eq, Fin.sum_univ_eq_sum_range (fun m => m) k,
          Finset.sum_range_id]⟩
  invFun S :=
    let e : Fin k ↪o Fin n := S.val.orderEmbOfFin S.property.left
    { parts := fun i => (e ⟨k - 1 - i.val, by omega⟩).val - (k - 1 - i.val)
      antitone := by
        intro i j hij
        have hij' : i.val ≤ j.val := Fin.le_def.mp hij
        have hgap := orderEmbOfFin_gap S.property.left
          ⟨k - 1 - j.val, by omega⟩ ⟨k - 1 - i.val, by omega⟩
          (Fin.le_def.mpr (by dsimp only; omega))
        dsimp only at hgap
        change (e ⟨k - 1 - j.val, by omega⟩).val - (k - 1 - j.val) ≤
          (e ⟨k - 1 - i.val, by omega⟩).val - (k - 1 - i.val)
        dsimp only [e]
        omega
      le_width := fun i => orderEmbOfFin_sub_le S.property.left ⟨k - 1 - i.val, by omega⟩
      sum_eq := by
        have hrev : ∀ i : Fin k, (⟨k - 1 - i.val, by omega⟩ : Fin k) = i.rev := fun i =>
          Fin.ext (by simp [Fin.val_rev]; omega)
        have hsum1 : ∑ i : Fin k, ((e i.rev).val - i.rev.val) =
            ∑ i : Fin k, ((e i).val - i.val) :=
          Equiv.sum_comp Fin.revPerm (fun i : Fin k => (e i).val - i.val)
        have hrew : ∑ i : Fin k, ((e ⟨k - 1 - i.val, by omega⟩).val - (k - 1 - i.val)) =
            ∑ i : Fin k, ((e i.rev).val - i.rev.val) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hrev i]; simp only [Fin.val_rev]; omega
        rw [hrew, hsum1]
        have hadd : (∑ i : Fin k, ((e i).val - i.val)) + ∑ i : Fin k, i.val =
            ∑ i : Fin k, (e i).val := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Nat.sub_add_cancel (orderEmbOfFin_ge_idx S.property.left i)
        have hSe : ∑ i : Fin k, (e i).val = ∑ s ∈ S.val, s.val := by
          conv_rhs => rw [← Finset.image_orderEmbOfFin_univ S.val S.property.left]
          rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
        rw [hSe, S.property.right, Fin.sum_univ_eq_sum_range (fun m => m) k,
          Finset.sum_range_id] at hadd
        omega }
  left_inv bp := by
    let f : Fin k ↪o Fin n :=
      OrderEmbedding.ofStrictMono
        (fun i => ⟨bp.parts ⟨k - 1 - i.val, by omega⟩ + i.val, by
          have hw := bp.le_width ⟨k - 1 - i.val, by omega⟩
          omega⟩)
        (by
          intro i j hij
          have hij' : i.val < j.val := Fin.lt_def.mp hij
          have hrev : (⟨k - 1 - j.val, by omega⟩ : Fin k) ≤ ⟨k - 1 - i.val, by omega⟩ :=
            Fin.le_def.mpr (by dsimp only; omega)
          have hant := bp.antitone hrev
          exact Fin.lt_def.mpr (by dsimp only; omega))
    have hcard : (Finset.univ.image f).card = k := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
    have hemb : ∀ i : Fin k, (Finset.univ.image f).orderEmbOfFin hcard i = f i := fun i =>
      (congrFun (Finset.orderEmbOfFin_unique hcard
        (fun j => Finset.mem_image_of_mem f (Finset.mem_univ j)) f.strictMono) i).symm
    cases bp with
    | mk parts ant lew sumeq =>
      have hparts : (fun i : Fin k =>
          ((Finset.univ.image f).orderEmbOfFin hcard ⟨k - 1 - i.val, by omega⟩).val -
            (k - 1 - i.val)) = parts := by
        funext i
        rw [hemb]
        change (parts ⟨k - 1 - (k - 1 - i.val), by omega⟩ + (k - 1 - i.val)) - (k - 1 - i.val) =
          parts i
        have hidx : (⟨k - 1 - (k - 1 - i.val), by omega⟩ : Fin k) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
        omega
      change BoxPartition.mk (fun i : Fin k =>
        ((Finset.univ.image f).orderEmbOfFin hcard ⟨k - 1 - i.val, by omega⟩).val -
          (k - 1 - i.val)) _ _ _ = BoxPartition.mk parts ant lew sumeq
      simp only [hparts]
  right_inv S := by
    apply Subtype.ext
    dsimp only
    let e : Fin k ↪o Fin n := S.val.orderEmbOfFin S.property.left
    have hfun : ∀ i : Fin k,
        (⟨(e ⟨k - 1 - (k - 1 - i.val), by omega⟩).val - (k - 1 - (k - 1 - i.val)) + i.val,
          by have := orderEmbOfFin_sub_le S.property.left ⟨k - 1 - (k - 1 - i.val), by omega⟩
             omega⟩ : Fin n) = e i := by
      intro i
      have hidx : (⟨k - 1 - (k - 1 - i.val), by omega⟩ : Fin k) = i :=
        Fin.ext (by dsimp only; omega)
      have hval : k - 1 - (k - 1 - i.val) = i.val := by omega
      have hge := orderEmbOfFin_ge_idx S.property.left i
      apply Fin.ext
      dsimp only
      rw [hidx, hval]
      exact Nat.sub_add_cancel hge
    trans Finset.univ.image e
    · exact Finset.image_congr fun i _ => hfun i
    · exact Finset.image_orderEmbOfFin_univ S.val S.property.left

/-- The number of `k`-element subsets of `Fin n` with element sum `d + k(k - 1)/2` equals
`qBinomCoeff n k d` whenever `k ≤ n`. -/
private lemma last_notMem_map_castSuccEmb {n : ℕ} (T : Finset (Fin n)) :
    Fin.last n ∉ T.map Fin.castSuccEmb := by
  intro hmem
  rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
  have hval := congrArg Fin.val hi
  simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at hval
  omega

private lemma filter_castSucc_map_eq {n : ℕ} {S : Finset (Fin (n + 1))} (hnot : Fin.last n ∉ S) :
    (Finset.univ.filter fun i : Fin n => i.castSucc ∈ S).map Fin.castSuccEmb = S := by
  ext x
  simp only [Finset.mem_map, Fin.castSuccEmb_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx
    have hne : x ≠ Fin.last n := fun h => hnot (h ▸ hx)
    have hlt : x.val < n := by
      have := x.isLt
      have : x.val ≠ n := fun h => hne (Fin.ext h)
      omega
    have heq : (⟨x.val, hlt⟩ : Fin n).castSucc = x := Fin.ext rfl
    exact ⟨⟨x.val, hlt⟩, heq.symm ▸ hx, heq⟩

private lemma card_subsets_eq_qBinomCoeff :
    ∀ (n k d : ℕ), k ≤ n →
      ((Finset.univ : Finset (Finset (Fin n))).filter fun S =>
        S.card = k ∧ (∑ s ∈ S, s.val) = d + k * (k - 1) / 2).card = qBinomCoeff n k d := by
  have hk0_case : ∀ (m d : ℕ),
      ((Finset.univ : Finset (Finset (Fin m))).filter fun S =>
        S.card = 0 ∧ (∑ s ∈ S, s.val) = d + 0 * (0 - 1) / 2).card = qBinomCoeff m 0 d := by
    intro m d
    simp only [qBinomCoeff, Nat.zero_mul, Nat.zero_div, add_zero]
    by_cases hd0 : d = 0
    · subst hd0
      have hfilt : ((Finset.univ : Finset (Finset (Fin m))).filter fun S =>
          S.card = 0 ∧ (∑ s ∈ S, s.val) = 0) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Finset.card_eq_zero.mp h.left, fun h => by subst h; simp⟩
      rw [hfilt, Finset.card_singleton]; simp
    · have hfilt : ((Finset.univ : Finset (Finset (Fin m))).filter fun S =>
          S.card = 0 ∧ (∑ s ∈ S, s.val) = d) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        have hS0 : S = ∅ := Finset.card_eq_zero.mp h.left
        subst hS0
        simp only [Finset.sum_empty] at h
        exact hd0 h.right.symm
      rw [hfilt, Finset.card_empty, ite_eq_right hd0]
  intro n
  induction n with
  | zero =>
    intro k d hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk0_case 0 d
  | succ n ih =>
    intro k d hk
    cases k with
    | zero => exact hk0_case (n + 1) d
    | succ k =>
      have hnk : ¬ (n < k) := by omega
      simp only [qBinomCoeff, ite_eq_right hnk]
      let A := (Finset.univ : Finset (Finset (Fin (n + 1)))).filter fun S =>
        S.card = k + 1 ∧ (∑ s ∈ S, s.val) = d + (k + 1) * (k + 1 - 1) / 2
      let A₀ := A.filter fun S => Fin.last n ∉ S
      let A₁ := A.filter fun S => Fin.last n ∈ S
      have hsplit : A.card = A₀.card + A₁.card := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
        congr 1
        ext S
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      rw [hsplit]
      congr 1
      · -- `A₀.card = qBinomCoeff n (k + 1) d`
        by_cases hkn : k + 1 ≤ n
        · let B₀ := (Finset.univ : Finset (Finset (Fin n))).filter fun T =>
            T.card = k + 1 ∧ (∑ s ∈ T, s.val) = d + (k + 1) * (k + 1 - 1) / 2
          have hmap : A₀ = B₀.image (fun T => T.map Fin.castSuccEmb) := by
            ext S
            simp only [A₀, A, B₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨⟨hcard, hsum⟩, hnot⟩
              let T : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ S
              have hTmap : T.map Fin.castSuccEmb = S := filter_castSucc_map_eq hnot
              refine ⟨T, ⟨?_, ?_⟩, hTmap⟩
              · rw [← hTmap, Finset.card_map] at hcard; exact hcard
              · rw [← hTmap, Finset.sum_map] at hsum; exact hsum
            · rintro ⟨T, ⟨hcard, hsum⟩, rfl⟩
              exact ⟨⟨by rw [Finset.card_map]; exact hcard,
                by rw [Finset.sum_map]; exact hsum⟩, last_notMem_map_castSuccEmb T⟩
          have hinj : Function.Injective (fun T : Finset (Fin n) => T.map Fin.castSuccEmb) := by
            intro T₁ T₂ h
            ext i
            have := Finset.ext_iff.mp h i.castSucc
            simpa only [Finset.mem_map_equiv, Finset.mem_map, Fin.castSuccEmb_apply,
              Fin.castSucc_inj, exists_eq_right] using this
          rw [hmap, Finset.card_image_of_injective _ hinj]
          exact ih (k + 1) d hkn
        · have hemp : A₀ = ∅ := by
            ext S
            simp only [A₀, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            rintro ⟨⟨hcard, _⟩, hnot⟩
            have hsub : S ⊆ Finset.univ.erase (Fin.last n) := fun x hx =>
              Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hx), Finset.mem_univ x⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hle
            omega
          rw [hemp, Finset.card_empty, qBinomCoeff_eq_zero_of_lt (by omega)]
      · -- `A₁.card = if n - k ≤ d then qBinomCoeff n k (d - (n - k)) else 0`
        have htri : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
          have h1 : (∑ i : Fin (k + 1), i.val) = (k + 1) * (k + 1 - 1) / 2 := by
            rw [Fin.sum_univ_eq_sum_range (fun m => m) (k + 1), Finset.sum_range_id]
          rw [Fin.sum_univ_castSucc] at h1
          simp only [Fin.val_castSucc, Fin.val_last] at h1
          rw [Fin.sum_univ_eq_sum_range (fun m => m) k, Finset.sum_range_id] at h1
          exact h1.symm
        by_cases hle : n - k ≤ d
        · rw [ite_eq_left hle]
          let B₁ := (Finset.univ : Finset (Finset (Fin n))).filter fun T =>
            T.card = k ∧ (∑ s ∈ T, s.val) = (d - (n - k)) + k * (k - 1) / 2
          have hmap : A₁ = B₁.image (fun T => insert (Fin.last n) (T.map Fin.castSuccEmb)) := by
            ext S
            simp only [A₁, A, B₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨⟨hcard, hsum⟩, hlast⟩
              let S' := S.erase (Fin.last n)
              let T : Finset (Fin n) := Finset.univ.filter fun i => i.castSucc ∈ S'
              have hTmap : T.map Fin.castSuccEmb = S' :=
                filter_castSucc_map_eq (Finset.notMem_erase (Fin.last n) S)
              have hS_eq : insert (Fin.last n) (T.map Fin.castSuccEmb) = S := by
                rw [hTmap, Finset.insert_erase hlast]
              refine ⟨T, ⟨?_, ?_⟩, hS_eq⟩
              · have h1 := Finset.card_erase_of_mem hlast
                rw [hcard] at h1
                rw [← Finset.card_map (f := Fin.castSuccEmb), hTmap]
                dsimp only [S']
                omega
              · have h1 := Finset.sum_erase_add S (fun s : Fin (n + 1) => s.val) hlast
                rw [hsum, Fin.val_last, htri] at h1
                have h2 : ∑ s ∈ T, s.val = ∑ s ∈ S', s.val := by
                  rw [← hTmap, Finset.sum_map]; rfl
                rw [h2]
                dsimp only [S']
                omega
            · rintro ⟨T, ⟨hcard, hsum⟩, rfl⟩
              have hnot_last : Fin.last n ∉ T.map Fin.castSuccEmb :=
                last_notMem_map_castSuccEmb T
              refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
              · rw [Finset.card_insert_of_notMem hnot_last, Finset.card_map, hcard]
              · rw [Finset.sum_insert hnot_last, Finset.sum_map, Fin.val_last]
                change n + ∑ s ∈ T, s.val = _
                rw [hsum, htri]
                omega
          have hinj : Function.Injective
              (fun T : Finset (Fin n) => insert (Fin.last n) (T.map Fin.castSuccEmb)) := by
            intro T₁ T₂ h
            ext i
            have hi := Finset.ext_iff.mp h i.castSucc
            have hne : i.castSucc ≠ Fin.last n := fun heq => by
              have hval := congrArg Fin.val heq
              simp only [Fin.val_castSucc, Fin.val_last] at hval
              omega
            simpa only [Finset.mem_insert, hne, false_or, Finset.mem_map, Fin.castSuccEmb_apply,
              Fin.castSucc_inj, exists_eq_right] using hi
          rw [hmap, Finset.card_image_of_injective _ hinj]
          exact ih k (d - (n - k)) (by omega)
        · rw [ite_eq_right hle]
          have hemp : A₁ = ∅ := by
            ext S
            simp only [A₁, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            rintro ⟨⟨hcard, hsum⟩, hlast⟩
            let S' := S.erase (Fin.last n)
            have hcard' : S'.card = k := by
              rw [Finset.card_erase_of_mem hlast, hcard]; omega
            have hge := sum_finset_ge_min hcard'
            have h1 := Finset.sum_erase_add S (fun s : Fin (n + 1) => s.val) hlast
            rw [hsum, Fin.val_last, htri] at h1
            dsimp only [S'] at hge
            omega
          rw [hemp, Finset.card_empty]

/-! #### Proctor's `sl_2(ℚ)` representation on `k`-element subsets of `Fin n` -/

private def proctorSwap {n k : ℕ} (T : {S : Finset (Fin n) // S.card = k})
    (a b : Fin n) (ha : a ∈ T.val) (hb : b ∉ T.val) :
    {S : Finset (Fin n) // S.card = k} :=
  ⟨insert b (T.val.erase a), by
    have hnot : b ∉ T.val.erase a := fun h => hb (Finset.mem_of_mem_erase h)
    have hpos : 0 < k := by rw [← T.property]; exact Finset.card_pos.mpr ⟨a, ha⟩
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem ha, T.property]
    omega⟩

private lemma proctorSwap_sum {n k : ℕ} (T : {S : Finset (Fin n) // S.card = k})
    (a b : Fin n) (ha : a ∈ T.val) (hb : b ∉ T.val) :
    (∑ x ∈ (proctorSwap T a b ha hb).val, x.val) + a.val =
      (∑ x ∈ T.val, x.val) + b.val := by
  have hnot : b ∉ T.val.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  have h0 := Finset.sum_erase_add T.val (fun x : Fin n => x.val) ha
  change (∑ x ∈ insert b (T.val.erase a), x.val) + a.val = _
  rw [Finset.sum_insert hnot]
  omega

private lemma proctorSwap_cancel {n k : ℕ} (T : {S : Finset (Fin n) // S.card = k})
    {a a' b : Fin n} (ha'eq : a' = a) (ha : a ∈ T.val) (hb : b ∉ T.val)
    (hb' : b ∈ (proctorSwap T a b ha hb).val) (ha' : a' ∉ (proctorSwap T a b ha hb).val) :
    proctorSwap (proctorSwap T a b ha hb) b a' hb' ha' = T := by
  subst ha'eq
  apply Subtype.ext
  ext x
  simp only [proctorSwap, Finset.mem_insert, Finset.mem_erase]
  by_cases hxa : x = a'
  · subst hxa; simp [ha]
  · by_cases hxb : x = b
    · subst hxb; simp [hb, hxa]
    · simp [hxa, hxb]

private lemma proctorSwap_comm {n k : ℕ} (T : {S : Finset (Fin n) // S.card = k})
    (a₁ b₁ a₂ b₂ : Fin n)
    (ha₁ : a₁ ∈ T.val) (hb₁ : b₁ ∉ T.val) (ha₂ : a₂ ∈ T.val) (hb₂ : b₂ ∉ T.val)
    (ha₁₂ : a₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂)
    (ha₂' : a₂ ∈ (proctorSwap T a₁ b₁ ha₁ hb₁).val)
    (hb₂' : b₂ ∉ (proctorSwap T a₁ b₁ ha₁ hb₁).val)
    (ha₁' : a₁ ∈ (proctorSwap T a₂ b₂ ha₂ hb₂).val)
    (hb₁' : b₁ ∉ (proctorSwap T a₂ b₂ ha₂ hb₂).val) :
    proctorSwap (proctorSwap T a₁ b₁ ha₁ hb₁) a₂ b₂ ha₂' hb₂' =
      proctorSwap (proctorSwap T a₂ b₂ ha₂ hb₂) a₁ b₁ ha₁' hb₁' := by
  apply Subtype.ext
  ext x
  have hba₁ : b₁ ≠ a₂ := fun h => hb₁ (h ▸ ha₂)
  have hba₂ : b₂ ≠ a₁ := fun h => hb₂ (h ▸ ha₁)
  simp only [proctorSwap, Finset.mem_insert, Finset.mem_erase]
  by_cases h1 : x = b₂
  · subst h1; simp [hba₂, hb₁₂.symm]
  · by_cases h2 : x = b₁
    · subst h2; simp [hba₁, hb₁₂]
    · by_cases h3 : x = a₁
      · subst h3; simp [h1, h2, ha₁₂]
      · by_cases h4 : x = a₂
        · subst h4; simp [h1, h2, h3]
        · simp [h1, h2, h3, h4]

private def proctorE (n k : ℕ) : Module.End ℚ ({S : Finset (Fin n) // S.card = k} → ℚ) where
  toFun f T :=
    ∑ s : Fin n,
      if hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val then
        ((s.val * (n - s.val) : ℕ) : ℚ) *
          f (proctorSwap T s ⟨s.val - 1, by omega⟩ hs.left hs.right.right)
      else 0
  map_add' f g := by
    ext T
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val
    · rw [dite_eq_left hs, dite_eq_left hs, dite_eq_left hs, mul_add]
    · rw [dite_eq_right hs, dite_eq_right hs, dite_eq_right hs, add_zero]
  map_smul' c f := by
    ext T
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val
    · rw [dite_eq_left hs, dite_eq_left hs, mul_left_comm]
    · rw [dite_eq_right hs, dite_eq_right hs, mul_zero]

private def proctorF (n k : ℕ) : Module.End ℚ ({S : Finset (Fin n) // S.card = k} → ℚ) where
  toFun f T :=
    ∑ t : Fin n,
      if ht : t ∈ T.val then
        if hlt : t.val + 1 < n then
          if hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val then
            f (proctorSwap T t ⟨t.val + 1, hlt⟩ ht hnot)
          else 0
        else 0
      else 0
  map_add' f g := by
    ext T
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t ∈ T.val
    · rw [dite_eq_left ht, dite_eq_left ht, dite_eq_left ht]
      by_cases hlt : t.val + 1 < n
      · rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt]
        by_cases hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
        · rw [dite_eq_left hnot, dite_eq_left hnot, dite_eq_left hnot]
        · rw [dite_eq_right hnot, dite_eq_right hnot, dite_eq_right hnot, add_zero]
      · rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_right hlt, add_zero]
    · rw [dite_eq_right ht, dite_eq_right ht, dite_eq_right ht, add_zero]
  map_smul' c f := by
    ext T
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t ∈ T.val
    · rw [dite_eq_left ht, dite_eq_left ht]
      by_cases hlt : t.val + 1 < n
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        by_cases hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
        · rw [dite_eq_left hnot, dite_eq_left hnot]
        · rw [dite_eq_right hnot, dite_eq_right hnot, mul_zero]
      · rw [dite_eq_right hlt, dite_eq_right hlt, mul_zero]
    · rw [dite_eq_right ht, dite_eq_right ht, mul_zero]

private def proctorH (n k : ℕ) : Module.End ℚ ({S : Finset (Fin n) // S.card = k} → ℚ) where
  toFun f T :=
    (((2 * ((∑ r ∈ T.val, r.val : ℕ) : ℤ) - (k : ℤ) * ((n : ℤ) - 1) : ℤ)) : ℚ) * f T
  map_add' f g := by ext T; simp [mul_add]
  map_smul' c f := by ext T; simp [mul_left_comm]

private lemma proctor_comm_H_E (n k : ℕ) :
    (proctorH n k).comp (proctorE n k) - (proctorE n k).comp (proctorH n k) =
      (2 : ℚ) • proctorE n k := by
  apply LinearMap.ext; intro f; ext T
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, proctorH, proctorE, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val
  · rw [dite_eq_left hs, dite_eq_left hs]
    have hsum := proctorSwap_sum T s ⟨s.val - 1, by omega⟩ hs.left hs.right.right
    dsimp only at hsum
    have hsum_z : ((∑ r ∈ (proctorSwap T s ⟨s.val - 1, by omega⟩ hs.left hs.right.right).val,
        r.val : ℕ) : ℤ) = ((∑ r ∈ T.val, r.val : ℕ) : ℤ) - 1 := by omega
    rw [hsum_z]
    push_cast
    ring
  · rw [dite_eq_right hs, dite_eq_right hs]
    ring

private lemma proctor_comm_H_F (n k : ℕ) :
    (proctorH n k).comp (proctorF n k) - (proctorF n k).comp (proctorH n k) =
      (-2 : ℚ) • proctorF n k := by
  apply LinearMap.ext; intro f; ext T
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, proctorH, proctorF, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t ∈ T.val
  · rw [dite_eq_left ht, dite_eq_left ht]
    by_cases hlt : t.val + 1 < n
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      by_cases hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
      · rw [dite_eq_left hnot, dite_eq_left hnot]
        have hsum := proctorSwap_sum T t ⟨t.val + 1, hlt⟩ ht hnot
        dsimp only at hsum
        have hsum_z : ((∑ r ∈ (proctorSwap T t ⟨t.val + 1, hlt⟩ ht hnot).val,
            r.val : ℕ) : ℤ) = ((∑ r ∈ T.val, r.val : ℕ) : ℤ) + 1 := by omega
        rw [hsum_z]
        push_cast
        ring
      · rw [dite_eq_right hnot, dite_eq_right hnot]; ring
    · rw [dite_eq_right hlt, dite_eq_right hlt]; ring
  · rw [dite_eq_right ht, dite_eq_right ht]; ring

private lemma proctor_comm_E_F (n k : ℕ) :
    (proctorE n k).comp (proctorF n k) - (proctorF n k).comp (proctorE n k) =
      proctorH n k := by
  apply LinearMap.ext; intro f; ext T
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply, proctorE, proctorF, proctorH,
    LinearMap.coe_mk, AddHom.coe_mk]
  -- Rewrite both double sums over `s, t : Fin n` and cancel off-diagonal terms identically!
  let termEF (s t : Fin n) : ℚ :=
    if hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val then
      let T' := proctorSwap T s ⟨s.val - 1, by omega⟩ hs.left hs.right.right
      if ht : t ∈ T'.val then
        if hlt : t.val + 1 < n then
          if hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T'.val then
            ((s.val * (n - s.val) : ℕ) : ℚ) * f (proctorSwap T' t ⟨t.val + 1, hlt⟩ ht hnot)
          else 0
        else 0
      else 0
    else 0
  let termFE (s t : Fin n) : ℚ :=
    if ht : t ∈ T.val then
      if hlt : t.val + 1 < n then
        if hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val then
          let U' := proctorSwap T t ⟨t.val + 1, hlt⟩ ht hnot
          if hs : s ∈ U'.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ U'.val then
            ((s.val * (n - s.val) : ℕ) : ℚ) *
              f (proctorSwap U' s ⟨s.val - 1, by omega⟩ hs.left hs.right.right)
          else 0
        else 0
      else 0
    else 0
  have hEF_eq : (∑ s : Fin n,
      if hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val then
        ((s.val * (n - s.val) : ℕ) : ℚ) *
          ∑ t : Fin n,
            if ht : t ∈ (proctorSwap T s ⟨s.val - 1, by omega⟩ hs.left hs.right.right).val then
              if hlt : t.val + 1 < n then
                if hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉
                    (proctorSwap T s ⟨s.val - 1, by omega⟩ hs.left hs.right.right).val then
                  f (proctorSwap (proctorSwap T s ⟨s.val - 1, by omega⟩ hs.left hs.right.right)
                    t ⟨t.val + 1, hlt⟩ ht hnot)
                else 0
              else 0
            else 0
      else 0) = ∑ s : Fin n, ∑ t : Fin n, termEF s t := by
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val
    · rw [dite_eq_left hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [termEF]
      rw [dite_eq_left hs]
      split_ifs <;> simp
    · rw [dite_eq_right hs]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      dsimp only [termEF]
      exact dite_eq_right hs
  have hFE_eq : (∑ t : Fin n,
      if ht : t ∈ T.val then
        if hlt : t.val + 1 < n then
          if hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val then
            ∑ s : Fin n,
              if hs : s ∈ (proctorSwap T t ⟨t.val + 1, hlt⟩ ht hnot).val ∧ 0 < s.val ∧
                  (⟨s.val - 1, by omega⟩ : Fin n) ∉
                    (proctorSwap T t ⟨t.val + 1, hlt⟩ ht hnot).val then
                ((s.val * (n - s.val) : ℕ) : ℚ) *
                  f (proctorSwap (proctorSwap T t ⟨t.val + 1, hlt⟩ ht hnot)
                    s ⟨s.val - 1, by omega⟩ hs.left hs.right.right)
              else 0
          else 0
        else 0
      else 0) = ∑ s : Fin n, ∑ t : Fin n, termFE s t := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t ∈ T.val
    · rw [dite_eq_left ht]
      by_cases hlt : t.val + 1 < n
      · rw [dite_eq_left hlt]
        by_cases hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
        · rw [dite_eq_left hnot]
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [termFE]
          rw [dite_eq_left ht, dite_eq_left hlt, dite_eq_left hnot]
        · rw [dite_eq_right hnot]
          symm
          refine Finset.sum_eq_zero fun s _ => ?_
          dsimp only [termFE]
          rw [dite_eq_left ht, dite_eq_left hlt, dite_eq_right hnot]
      · rw [dite_eq_right hlt]
        symm
        refine Finset.sum_eq_zero fun s _ => ?_
        dsimp only [termFE]
        rw [dite_eq_left ht, dite_eq_right hlt]
    · rw [dite_eq_right ht]
      symm
      refine Finset.sum_eq_zero fun s _ => ?_
      dsimp only [termFE]
      rw [dite_eq_right ht]
  rw [hEF_eq, hFE_eq]
  have hoff : ∀ s t : Fin n, s.val ≠ t.val + 1 → termEF s t = termFE s t := by
    intro s t hne
    dsimp only [termEF, termFE]
    by_cases hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val
    · rw [dite_eq_left hs]
      let s_prev : Fin n := ⟨s.val - 1, by omega⟩
      let T' := proctorSwap T s s_prev hs.left hs.right.right
      have hts_prev : t ≠ s_prev := fun h =>
        hne (by have := congrArg Fin.val h; dsimp only [s_prev] at this; omega)
      by_cases ht_all : t ∈ T.val ∧ ∃ hlt : t.val + 1 < n, (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
      · rcases ht_all with ⟨ht, hlt, hnot⟩
        let t_next : Fin n := ⟨t.val + 1, hlt⟩
        rw [dite_eq_left ht, dite_eq_left hlt, dite_eq_left hnot]
        let U' := proctorSwap T t t_next ht hnot
        by_cases hts_eq : t = s
        · subst hts_eq
          have h1 : t ∉ T'.val := by
            simp only [T', proctorSwap, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
            refine ⟨fun h => by have := congrArg Fin.val h; dsimp only [s_prev] at this; omega,
              fun h _ => h rfl⟩
          have h2 : t ∉ U'.val := by
            simp only [U', proctorSwap, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
            refine ⟨fun h => by have := congrArg Fin.val h; dsimp only [t_next] at this; omega,
              fun h _ => h rfl⟩
          have h2' : ¬ (t ∈ U'.val ∧ 0 < t.val ∧ s_prev ∉ U'.val) := fun h => h2 h.left
          rw [dite_eq_right h1, dite_eq_right h2']
        · have ht_T' : t ∈ T'.val := by
            simp only [T', proctorSwap, Finset.mem_insert, Finset.mem_erase]
            exact Or.inr ⟨hts_eq, ht⟩
          have hs_U' : s ∈ U'.val := by
            simp only [U', proctorSwap, Finset.mem_insert, Finset.mem_erase]
            exact Or.inr ⟨Ne.symm hts_eq, hs.left⟩
          by_cases hcol : t_next = s_prev
          · have h1 : t_next ∈ T'.val := by
              rw [hcol]; exact Finset.mem_insert_self _ _
            have h2 : s_prev ∈ U'.val := by
              rw [← hcol]; exact Finset.mem_insert_self _ _
            have h2' : ¬ (s ∈ U'.val ∧ 0 < s.val ∧ s_prev ∉ U'.val) := fun h => h.right.right h2
            rw [dite_eq_left ht_T', dite_eq_left hlt, dite_eq_right (not_not.mpr h1),
              dite_eq_right h2']
          · have htn_T' : t_next ∉ T'.val := by
              simp only [T', proctorSwap, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
              exact ⟨hcol, fun _ hmem => hnot hmem⟩
            have hsp_U' : s_prev ∉ U'.val := by
              simp only [U', proctorSwap, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
              exact ⟨Ne.symm hcol, fun _ hmem => hs.right.right hmem⟩
            have hs_cond : s ∈ U'.val ∧ 0 < s.val ∧ s_prev ∉ U'.val :=
              ⟨hs_U', hs.right.left, hsp_U'⟩
            rw [dite_eq_left ht_T', dite_eq_left hlt, dite_eq_left htn_T', dite_eq_left hs_cond]
            congr 2
            exact proctorSwap_comm T s s_prev t t_next hs.left hs.right.right ht hnot
              (Ne.symm hts_eq) (Ne.symm hcol) ht_T' htn_T' hs_U' hsp_U'
      · -- `ht_all` is false: BOTH sides are 0!
        have hRHS0 : (if ht : t ∈ T.val then
            if hlt : t.val + 1 < n then
              if hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val then
                if hs' : s ∈ (proctorSwap T t ⟨t.val + 1, hlt⟩ ht hnot).val ∧ 0 < s.val ∧
                    (⟨s.val - 1, by omega⟩ : Fin n) ∉
                      (proctorSwap T t ⟨t.val + 1, hlt⟩ ht hnot).val then
                  ((s.val * (n - s.val) : ℕ) : ℚ) *
                    f (proctorSwap (proctorSwap T t ⟨t.val + 1, hlt⟩ ht hnot)
                      s ⟨s.val - 1, by omega⟩ hs'.left hs'.right.right)
                else 0
              else 0
            else 0
          else 0) = 0 := by
          by_cases ht : t ∈ T.val
          · by_cases hlt : t.val + 1 < n
            · by_cases hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
              · exact absurd ⟨ht, hlt, hnot⟩ ht_all
              · simp only [ht, hlt, hnot, ↓reduceDIte]
            · simp only [ht, hlt, ↓reduceDIte]
          · simp only [ht, ↓reduceDIte]
        rw [hRHS0]
        by_cases ht_T' : t ∈ T'.val
        · have ht_T : t ∈ T.val := by
            simp only [T', proctorSwap, Finset.mem_insert, Finset.mem_erase] at ht_T'
            exact (ht_T'.resolve_left hts_prev).right
          by_cases hlt : t.val + 1 < n
          · have htn_T : (⟨t.val + 1, hlt⟩ : Fin n) ∈ T.val := by
              by_contra hnot; exact ht_all ⟨ht_T, hlt, hnot⟩
            have htn_ne_s : (⟨t.val + 1, hlt⟩ : Fin n) ≠ s := fun h =>
              hne (by have := congrArg Fin.val h; dsimp only at this; omega)
            have htn_T' : (⟨t.val + 1, hlt⟩ : Fin n) ∈ T'.val := by
              simp only [T', proctorSwap, Finset.mem_insert, Finset.mem_erase]
              exact Or.inr ⟨htn_ne_s, htn_T⟩
            rw [dite_eq_left ht_T', dite_eq_left hlt, dite_eq_right (not_not.mpr htn_T')]
          · rw [dite_eq_left ht_T', dite_eq_right hlt]
        · rw [dite_eq_right ht_T']
    · -- `hs` is false: LHS = 0, and RHS = 0 too!
      rw [dite_eq_right hs]
      symm
      by_cases ht : t ∈ T.val
      · by_cases hlt : t.val + 1 < n
        · by_cases hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
          · rw [dite_eq_left ht, dite_eq_left hlt, dite_eq_left hnot]
            let U' := proctorSwap T t ⟨t.val + 1, hlt⟩ ht hnot
            have hnot_s : ¬ (s ∈ U'.val ∧ 0 < s.val ∧
                (⟨s.val - 1, by omega⟩ : Fin n) ∉ U'.val) := by
              rintro ⟨hsU, hspos, hspU⟩
              have hs_ne : s ≠ ⟨t.val + 1, hlt⟩ := fun h =>
                hne (by have := congrArg Fin.val h; dsimp only at this; omega)
              have hsT : s ∈ T.val := by
                simp only [U', proctorSwap, Finset.mem_insert, Finset.mem_erase] at hsU
                exact (hsU.resolve_left hs_ne).right
              have hsp_ne_t : (⟨s.val - 1, by omega⟩ : Fin n) ≠ t := fun h =>
                hne (by have := congrArg Fin.val h; dsimp only at this; omega)
              have hspT : (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val := by
                intro hmem
                exact hspU (by
                  simp only [U', proctorSwap, Finset.mem_insert, Finset.mem_erase]
                  exact Or.inr ⟨hsp_ne_t, hmem⟩)
              exact hs ⟨hsT, hspos, hspT⟩
            rw [dite_eq_right hnot_s]
          · simp only [ht, hlt, hnot, ↓reduceDIte]
        · simp only [ht, hlt, ↓reduceDIte]
      · simp only [ht, ↓reduceDIte]
  -- Now split `∑ s, ∑ t, (termEF s t - termFE s t)` onto the diagonal `s.val = t.val + 1`!
  have hdiff_sum : (∑ s : Fin n, ∑ t : Fin n, termEF s t) -
      (∑ s : Fin n, ∑ t : Fin n, termFE s t) =
      ∑ s : Fin n, ∑ t : Fin n, if s.val = t.val + 1 then termEF s t - termFE s t else 0 := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hst : s.val = t.val + 1
    · rw [ite_eq_left hst]
    · rw [ite_eq_right hst, hoff s t hst, sub_self]
  rw [hdiff_sum]
  have hdiag_EF : (∑ s : Fin n, ∑ t : Fin n, if s.val = t.val + 1 then termEF s t else 0) =
      (∑ s : Fin n,
        if s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val then
          ((s.val * (n - s.val) : ℕ) : ℚ) else 0) * f T := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val
    · rw [ite_eq_left hs]
      let t₀ : Fin n := ⟨s.val - 1, by omega⟩
      rw [Finset.sum_eq_single t₀]
      · have hst0 : s.val = t₀.val + 1 := by dsimp only [t₀]; omega
        rw [ite_eq_left hst0]
        dsimp only [termEF]
        rw [dite_eq_left hs]
        have ht0_mem : t₀ ∈ (proctorSwap T s t₀ hs.left hs.right.right).val :=
          Finset.mem_insert_self _ _
        have hlt0 : t₀.val + 1 < n := by dsimp only [t₀]; omega
        have hidx0 : (⟨t₀.val + 1, hlt0⟩ : Fin n) = s := Fin.ext (by dsimp only [t₀]; omega)
        have hs_not : (⟨t₀.val + 1, hlt0⟩ : Fin n) ∉
            (proctorSwap T s t₀ hs.left hs.right.right).val := by
          rw [hidx0]
          simp only [proctorSwap, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp only [t₀] at this; omega,
            fun h _ => h rfl⟩
        rw [dite_eq_left ht0_mem, dite_eq_left hlt0, dite_eq_left hs_not]
        congr 2
        exact proctorSwap_cancel T hidx0 hs.left hs.right.right ht0_mem hs_not
      · intro t _ ht_ne
        have hne : s.val ≠ t.val + 1 := fun h =>
          ht_ne (Fin.ext (by dsimp only [t₀]; omega))
        exact ite_eq_right hne
      · intro ht0; exact absurd (Finset.mem_univ t₀) ht0
    · rw [ite_eq_right hs, zero_mul]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hst : s.val = t.val + 1
      · rw [ite_eq_left hst]; dsimp only [termEF]; rw [dite_eq_right hs]
      · exact ite_eq_right hst
  have hdiag_FE : (∑ s : Fin n, ∑ t : Fin n, if s.val = t.val + 1 then termFE s t else 0) =
      (∑ t : Fin n,
        if t ∈ T.val ∧ ∃ hlt : t.val + 1 < n, (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val then
          (((t.val + 1) * (n - (t.val + 1)) : ℕ) : ℚ) else 0) * f T := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht_all : t ∈ T.val ∧ ∃ hlt : t.val + 1 < n, (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
    · rcases ht_all with ⟨ht, hlt, hnot⟩
      rw [ite_eq_left ⟨ht, hlt, hnot⟩]
      let s₀ : Fin n := ⟨t.val + 1, hlt⟩
      rw [Finset.sum_eq_single s₀]
      · have hst0 : s₀.val = t.val + 1 := rfl
        rw [ite_eq_left hst0]
        dsimp only [termFE]
        rw [dite_eq_left ht, dite_eq_left hlt, dite_eq_left hnot]
        have hs0_mem : s₀ ∈ (proctorSwap T t s₀ ht hnot).val := Finset.mem_insert_self _ _
        have hs0_pos : 0 < s₀.val := Nat.succ_pos _
        have hidx0 : (⟨s₀.val - 1, by omega⟩ : Fin n) = t := Fin.ext (by dsimp only [s₀]; omega)
        have ht_not : (⟨s₀.val - 1, by omega⟩ : Fin n) ∉ (proctorSwap T t s₀ ht hnot).val := by
          rw [hidx0]
          simp only [proctorSwap, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp only [s₀] at this; omega,
            fun h _ => h rfl⟩
        rw [dite_eq_left ⟨hs0_mem, hs0_pos, ht_not⟩]
        congr 2
        exact proctorSwap_cancel T hidx0 ht hnot hs0_mem ht_not
      · intro s _ hs_ne
        have hne : s.val ≠ t.val + 1 := fun h => hs_ne (Fin.ext h)
        exact ite_eq_right hne
      · intro hs0; exact absurd (Finset.mem_univ s₀) hs0
    · rw [ite_eq_right ht_all, zero_mul]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hst : s.val = t.val + 1
      · rw [ite_eq_left hst]
        dsimp only [termFE]
        by_cases ht : t ∈ T.val
        · by_cases hlt : t.val + 1 < n
          · by_cases hnot : (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val
            · exact absurd ⟨ht, hlt, hnot⟩ ht_all
            · simp only [ht, hlt, hnot, ↓reduceDIte]
          · simp only [ht, hlt, ↓reduceDIte]
        · simp only [ht, ↓reduceDIte]
      · exact ite_eq_right hst
  have hsplit_sub : (∑ s : Fin n, ∑ t : Fin n,
      if s.val = t.val + 1 then termEF s t - termFE s t else 0) =
      (∑ s : Fin n, ∑ t : Fin n, if s.val = t.val + 1 then termEF s t else 0) -
        (∑ s : Fin n, ∑ t : Fin n, if s.val = t.val + 1 then termFE s t else 0) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hst : s.val = t.val + 1 <;> simp [hst]
  rw [hsplit_sub, hdiag_EF, hdiag_FE, ← sub_mul]
  congr 1
  -- Cancel the shared blocked-pair sum `B` from both diagonal sums!
  let B : ℚ := ∑ r : Fin n,
    if ∃ hlt : r.val + 1 < n, r ∈ T.val ∧ (⟨r.val + 1, hlt⟩ : Fin n) ∈ T.val then
      (((r.val + 1) * (n - (r.val + 1)) : ℕ) : ℚ) else 0
  have hsum1 : (∑ s : Fin n,
      if s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val then
        ((s.val * (n - s.val) : ℕ) : ℚ) else 0) + B =
      ∑ s ∈ T.val, ((s.val * (n - s.val) : ℕ) : ℚ) := by
    have hB_shift : B = ∑ s : Fin n,
        if s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∈ T.val then
          ((s.val * (n - s.val) : ℕ) : ℚ) else 0 := by
      have h1 : B = ∑ r ∈ Finset.univ.filter (fun r : Fin n =>
          ∃ hlt : r.val + 1 < n, r ∈ T.val ∧ (⟨r.val + 1, hlt⟩ : Fin n) ∈ T.val),
            (((r.val + 1) * (n - (r.val + 1)) : ℕ) : ℚ) := by
        rw [Finset.sum_filter]
      have h2 : (∑ s : Fin n,
          if s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∈ T.val then
            ((s.val * (n - s.val) : ℕ) : ℚ) else 0) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin n =>
            s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∈ T.val),
            ((s.val * (n - s.val) : ℕ) : ℚ) := by
        rw [Finset.sum_filter]
      rw [h1, h2]
      refine Finset.sum_bij
        (fun r hr => ⟨r.val + 1, (Finset.mem_filter.mp hr).right.choose⟩)
        (fun r hr => by
          rcases (Finset.mem_filter.mp hr).right with ⟨hlt, hrT, hr1T⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1T, Nat.succ_pos _, ?_⟩
          have hidx : (⟨r.val + 1 - 1, by omega⟩ : Fin n) = r := Fin.ext (by dsimp only; omega)
          rwa [hidx])
        (fun r₁ _ r₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        (fun s hs => by
          rcases (Finset.mem_filter.mp hs).right with ⟨hsT, hspos, hspT⟩
          have hslt : s.val - 1 + 1 < n := by have := s.isLt; omega
          have hidx : (⟨s.val - 1 + 1, hslt⟩ : Fin n) = s := Fin.ext (by dsimp only; omega)
          refine ⟨⟨s.val - 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hslt, hspT, hidx.symm ▸ hsT⟩,
            Fin.ext (by dsimp only; omega)⟩)
        (fun r _ => rfl)
    rw [hB_shift, ← Finset.sum_add_distrib]
    have hTfilt : Finset.univ.filter (fun s : Fin n => s ∈ T.val) = T.val := by
      ext s; simp
    conv_rhs => rw [← hTfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hsT : s ∈ T.val
    · rw [ite_eq_left hsT]
      by_cases hs0 : 0 < s.val
      · by_cases hsp : (⟨s.val - 1, by omega⟩ : Fin n) ∈ T.val
        · simp [hsT, hs0, hsp]
        · simp [hsT, hs0, hsp]
      · have hse0 : s.val = 0 := by omega
        simp [hse0]
    · simp [hsT]
  have hsum2 : (∑ t : Fin n,
      if t ∈ T.val ∧ ∃ hlt : t.val + 1 < n, (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val then
        (((t.val + 1) * (n - (t.val + 1)) : ℕ) : ℚ) else 0) + B =
      ∑ t ∈ T.val, (((t.val + 1) * (n - (t.val + 1)) : ℕ) : ℚ) := by
    dsimp only [B]
    rw [← Finset.sum_add_distrib]
    have hTfilt : Finset.univ.filter (fun t : Fin n => t ∈ T.val) = T.val := by
      ext t; simp
    conv_rhs => rw [← hTfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases htT : t ∈ T.val
    · rw [ite_eq_left htT]
      by_cases hlt : t.val + 1 < n
      · by_cases htn : (⟨t.val + 1, hlt⟩ : Fin n) ∈ T.val
        · have h1 : ¬ (t ∈ T.val ∧ ∃ h : t.val + 1 < n, (⟨t.val + 1, h⟩ : Fin n) ∉ T.val) :=
            fun ⟨_, _, hn⟩ => hn htn
          have h2 : ∃ h : t.val + 1 < n, t ∈ T.val ∧ (⟨t.val + 1, h⟩ : Fin n) ∈ T.val :=
            ⟨hlt, htT, htn⟩
          rw [ite_eq_right h1, ite_eq_left h2, zero_add]
        · have h1 : t ∈ T.val ∧ ∃ h : t.val + 1 < n, (⟨t.val + 1, h⟩ : Fin n) ∉ T.val :=
            ⟨htT, hlt, htn⟩
          have h2 : ¬ ∃ h : t.val + 1 < n, t ∈ T.val ∧ (⟨t.val + 1, h⟩ : Fin n) ∈ T.val :=
            fun ⟨_, _, hm⟩ => htn hm
          rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      · have htn_eq : t.val + 1 = n := by omega
        have h1 : ¬ (t ∈ T.val ∧ ∃ h : t.val + 1 < n, (⟨t.val + 1, h⟩ : Fin n) ∉ T.val) :=
          fun ⟨_, h, _⟩ => hlt h
        have h2 : ¬ ∃ h : t.val + 1 < n, t ∈ T.val ∧ (⟨t.val + 1, h⟩ : Fin n) ∈ T.val :=
          fun ⟨h, _, _⟩ => hlt h
        rw [ite_eq_right h1, ite_eq_right h2, htn_eq, Nat.sub_self, mul_zero, Nat.cast_zero,
          add_zero]
    · have h1 : ¬ (t ∈ T.val ∧ ∃ h : t.val + 1 < n, (⟨t.val + 1, h⟩ : Fin n) ∉ T.val) :=
        fun ⟨h, _⟩ => htT h
      have h2 : ¬ ∃ h : t.val + 1 < n, t ∈ T.val ∧ (⟨t.val + 1, h⟩ : Fin n) ∈ T.val :=
        fun ⟨_, h, _⟩ => htT h
      rw [ite_eq_right htT, ite_eq_right h1, ite_eq_right h2, add_zero]
  have hsub_eq : (∑ s : Fin n,
      if s ∈ T.val ∧ 0 < s.val ∧ (⟨s.val - 1, by omega⟩ : Fin n) ∉ T.val then
        ((s.val * (n - s.val) : ℕ) : ℚ) else 0) -
      (∑ t : Fin n,
        if t ∈ T.val ∧ ∃ hlt : t.val + 1 < n, (⟨t.val + 1, hlt⟩ : Fin n) ∉ T.val then
          (((t.val + 1) * (n - (t.val + 1)) : ℕ) : ℚ) else 0) =
      (∑ r ∈ T.val, ((r.val * (n - r.val) : ℕ) : ℚ)) -
        (∑ r ∈ T.val, (((r.val + 1) * (n - (r.val + 1)) : ℕ) : ℚ)) := by
    linarith
  rw [hsub_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ r ∈ T.val,
      ((r.val * (n - r.val) : ℕ) : ℚ) - (((r.val + 1) * (n - (r.val + 1)) : ℕ) : ℚ) =
        2 * (r.val : ℚ) - ((n : ℚ) - 1) := by
    intro r _
    have hr1 : r.val ≤ n := Nat.le_of_lt r.isLt
    have hr2 : r.val + 1 ≤ n := r.isLt
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_sub hr2, Nat.cast_add, Nat.cast_one]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    T.property, nsmul_eq_mul]
  push_cast
  ring

private def proctorSl2Rep (n k : ℕ) :
    Sl2Rep ℚ ({S : Finset (Fin n) // S.card = k} → ℚ) where
  E := proctorE n k
  F := proctorF n k
  H := proctorH n k
  comm_H_E := proctor_comm_H_E n k
  comm_H_F := proctor_comm_H_F n k
  comm_E_F := proctor_comm_E_F n k

private lemma proctorSl2Rep_finrank_weightSpace (n k d : ℕ) (hkn : k ≤ n) :
    Module.finrank ℚ
      ((proctorSl2Rep n k).weightSpace (2 * (d : ℤ) - ((k * (n - k) : ℕ) : ℤ))) =
        qBinomCoeff n k d := by
  let w : ℤ := 2 * (d : ℤ) - ((k * (n - k) : ℕ) : ℤ)
  let wt (T : {S : Finset (Fin n) // S.card = k}) : ℤ :=
    2 * ((∑ r ∈ T.val, r.val : ℕ) : ℤ) - (k : ℤ) * ((n : ℤ) - 1)
  let P := (Finset.univ : Finset {S : Finset (Fin n) // S.card = k}).filter fun T => wt T = w
  rw [finrank_weightSpace_of_diag_H (proctorSl2Rep n k) wt (fun _ _ => rfl) w]
  change P.card = qBinomCoeff n k d
  -- Match `P.card` with `card_subsets_eq_qBinomCoeff n k d hkn`!
  have heven : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have h2 : 2 ∣ k * (k - 1) := by
      cases k with
      | zero => simp
      | succ m => simpa [Nat.add_sub_cancel, Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    exact Nat.mul_div_cancel' h2
  have hwt_iff : ∀ T : {S : Finset (Fin n) // S.card = k},
      wt T = w ↔ (∑ s ∈ T.val, s.val) = d + k * (k - 1) / 2 := by
    intro T
    dsimp only [wt, w]
    have hmul_sub : ((k * (n - k) : ℕ) : ℤ) = (k : ℤ) * ((n : ℤ) - (k : ℤ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hkn]
    have heven_z : 2 * ((k * (k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
      have h1 : ((2 * (k * (k - 1) / 2) : ℕ) : ℤ) = ((k * (k - 1) : ℕ) : ℤ) := by
        exact_mod_cast heven
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
          at h1 ⊢
        linarith
    rw [hmul_sub]
    constructor
    · intro h
      have h2 : (2 : ℤ) * ((∑ s ∈ T.val, s.val : ℕ) : ℤ) =
          (2 : ℤ) * ((d : ℤ) + ((k * (k - 1) / 2 : ℕ) : ℤ)) := by
        linarith
      have h1 : ((∑ s ∈ T.val, s.val : ℕ) : ℤ) = (d : ℤ) + ((k * (k - 1) / 2 : ℕ) : ℤ) := by
        linarith
      exact_mod_cast h1
    · intro h
      have h1 : ((∑ s ∈ T.val, s.val : ℕ) : ℤ) = (d : ℤ) + ((k * (k - 1) / 2 : ℕ) : ℤ) := by
        exact_mod_cast h
      linarith
  let Q := (Finset.univ : Finset (Finset (Fin n))).filter fun S =>
    S.card = k ∧ (∑ s ∈ S, s.val) = d + k * (k - 1) / 2
  have hPQ : P.card = Q.card := by
    refine Finset.card_bij (fun T _ => T.val) (fun T hT => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun S hS => ?_)
    · have hwT := (Finset.mem_filter.mp hT).right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.property, (hwt_iff T).mp hwT⟩
    · rcases (Finset.mem_filter.mp hS).right with ⟨hcard, hsum⟩
      exact ⟨⟨S, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hwt_iff ⟨S, hcard⟩).mpr hsum⟩,
        rfl⟩
  rw [hPQ]
  exact card_subsets_eq_qBinomCoeff n k d hkn

/-- **Sylvester–Stanley–Proctor theorem:** the Gaussian binomial coefficients `qBinomCoeff n k d`
count partitions in a `k × (n - k)` box (equivalently `k`-subsets of `Fin n` with shifted sum
`d + k(k - 1)/2`) and form a symmetric, unimodal sequence peaking at `d = k(n - k) / 2`, proved
via Hard Lefschetz on Proctor's `sl_2(ℚ)`-representation. -/
theorem sylvester_stanley_qBinomCoeff_unimodal (n k d : ℕ) :
    (k ≤ n →
      Nonempty (BoxPartition k (n - k) d ≃
        {S : Finset (Fin n) // S.card = k ∧ (∑ s ∈ S, s.val) = d + k * (k - 1) / 2}) ∧
      ((Finset.univ : Finset (Finset (Fin n))).filter fun S =>
        S.card = k ∧ (∑ s ∈ S, s.val) = d + k * (k - 1) / 2).card = qBinomCoeff n k d) ∧
    (k ≤ n → d ≤ k * (n - k) →
      qBinomCoeff n k d = qBinomCoeff n k (k * (n - k) - d)) ∧
    (2 * (d + 1) ≤ k * (n - k) → qBinomCoeff n k d ≤ qBinomCoeff n k (d + 1)) ∧
    (k * (n - k) ≤ 2 * d → qBinomCoeff n k (d + 1) ≤ qBinomCoeff n k d) ∧
    qBinomCoeff n k d ≤ qBinomCoeff n k (k * (n - k) / 2) := by
  by_cases hkn : k ≤ n
  · have hlef := sl2Rep_weyl_lefschetz_and_classification (proctorSl2Rep n k)
    let M : ℕ := k * (n - k)
    have hsymm : ∀ a : ℕ, a ≤ M → qBinomCoeff n k a = qBinomCoeff n k (M - a) := by
      intro a ha
      rw [← proctorSl2Rep_finrank_weightSpace n k a hkn,
        ← proctorSl2Rep_finrank_weightSpace n k (M - a) hkn]
      by_cases h2a : 2 * a ≤ M
      · let w : ℕ := M - 2 * a
        have h1 : 2 * (a : ℤ) - (M : ℤ) = -(w : ℤ) := by dsimp only [w]; omega
        have h2 : 2 * ((M - a : ℕ) : ℤ) - (M : ℤ) = (w : ℤ) := by dsimp only [w]; omega
        rw [h1, h2]
        exact (hlef.right.right.left w).right.right.right
      · let w : ℕ := 2 * a - M
        have h1 : 2 * (a : ℤ) - (M : ℤ) = (w : ℤ) := by dsimp only [w]; omega
        have h2 : 2 * ((M - a : ℕ) : ℤ) - (M : ℤ) = -(w : ℤ) := by dsimp only [w]; omega
        rw [h1, h2]
        exact ((hlef.right.right.left w).right.right.right).symm
    have hasc : ∀ a : ℕ, 2 * (a + 1) ≤ M → qBinomCoeff n k a ≤ qBinomCoeff n k (a + 1) := by
      intro a ha
      rw [← proctorSl2Rep_finrank_weightSpace n k a hkn,
        ← proctorSl2Rep_finrank_weightSpace n k (a + 1) hkn]
      let w0 : ℤ := 2 * (a : ℤ) - (M : ℤ)
      have hw0 : w0 ≤ -1 := by dsimp only [w0]; omega
      have hw1 : 2 * ((a + 1 : ℕ) : ℤ) - (M : ℤ) = w0 + 2 := by dsimp only [w0]; omega
      rw [hw1]
      exact (hlef.right.right.right.left w0 hw0).right
    have hdesc : ∀ a : ℕ, M ≤ 2 * a → qBinomCoeff n k (a + 1) ≤ qBinomCoeff n k a := by
      intro a ha
      rw [← proctorSl2Rep_finrank_weightSpace n k a hkn,
        ← proctorSl2Rep_finrank_weightSpace n k (a + 1) hkn]
      let w0 : ℤ := 2 * (a : ℤ) - (M : ℤ)
      have hw0 : -1 ≤ w0 := by dsimp only [w0]; omega
      have hw1 : 2 * ((a + 1 : ℕ) : ℤ) - (M : ℤ) = w0 + 2 := by dsimp only [w0]; omega
      rw [hw1]
      exact (hlef.right.right.right.right.left w0 hw0).right
    have hpeak : qBinomCoeff n k d ≤ qBinomCoeff n k (M / 2) := by
      by_cases hle : d ≤ M / 2
      · have hchain : ∀ m : ℕ, d + m ≤ M / 2 → qBinomCoeff n k d ≤ qBinomCoeff n k (d + m) := by
          intro m
          induction m with
          | zero => intro _; exact le_rfl
          | succ m ih =>
            intro hm
            exact le_trans (ih (by omega)) (hasc (d + m) (by omega))
        have hstep := hchain (M / 2 - d) (by omega)
        rwa [Nat.add_sub_cancel' hle] at hstep
      · have hchain : ∀ m : ℕ, qBinomCoeff n k (M / 2 + m) ≤ qBinomCoeff n k (M / 2) := by
          intro m
          induction m with
          | zero => exact le_rfl
          | succ m ih =>
            have hge : M ≤ 2 * (M / 2 + m) ∨ M = 2 * (M / 2) + 1 ∧ m = 0 := by omega
            rcases hge with hge | ⟨hodd, hm0⟩
            · exact le_trans (hdesc (M / 2 + m) hge) ih
            · subst hm0
              rw [zero_add]
              have hsym := hsymm (M / 2) (by omega)
              have hsub : M - M / 2 = M / 2 + 1 := by omega
              rw [hsub] at hsym
              exact le_of_eq hsym.symm
        have hstep := hchain (d - M / 2)
        rwa [Nat.add_sub_cancel' (by omega : M / 2 ≤ d)] at hstep
    exact ⟨fun _ => ⟨⟨boxPartitionEquivSubsets n k d hkn⟩,
        card_subsets_eq_qBinomCoeff n k d hkn⟩,
      fun _ hd => hsymm d hd, hasc d, hdesc d, hpeak⟩
  · have hlt : n < k := by omega
    refine ⟨fun h => absurd h hkn, fun h => absurd h hkn, ?_, ?_, ?_⟩
    · intro _; rw [qBinomCoeff_eq_zero_of_lt hlt, qBinomCoeff_eq_zero_of_lt hlt]
    · intro _; rw [qBinomCoeff_eq_zero_of_lt hlt, qBinomCoeff_eq_zero_of_lt hlt]
    · rw [qBinomCoeff_eq_zero_of_lt hlt, qBinomCoeff_eq_zero_of_lt hlt]

end Cslib.Algebra.LieAndSl2
