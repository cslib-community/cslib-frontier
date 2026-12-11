/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Lie.Engel
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Engel's Theorem and Matrix Upper-Triangularization Helpers

This module establishes Engel's theorem for matrix Lie subalgebras over an arbitrary field `K`
(including positive characteristic), together with shared matrix conjugation and dimension helpers
used by Lie's theorem and Cartan's criteria.

## Main results

* `Cslib.Algebra.LieAndSl2.strictUpperTri`: strictly upper-triangular `n × n` matrices as a Lie
  subalgebra of `gl_n(K)`.
* `Cslib.Algebra.LieAndSl2.engel_strictUpperTri_sharp`: membership, nilpotency (`X ^ n = 0`),
  exact dimension `n(n - 1)/2`, and sharp nilpotency class `n - 1` for `strictUpperTri K n`.
* `Cslib.Algebra.LieAndSl2.engel_matrix_triangularization`: every matrix Lie subalgebra of
  nilpotent matrices over any field admits a common zero vector (for `1 ≤ n`), simultaneous strict
  upper-triangularization by `P : GL (Fin n) K`, dimension bound `≤ n(n - 1)/2`, and lower central
  series vanishing at step `n - 1`.

## Implementation notes

* The action of a matrix Lie subalgebra `L ≤ gl_n(K)` on column vectors is packaged via the
  dedicated type wrapper `MatVec K n := Fin n → K` so that its `LieModule K L` instance does not
  collide with ambient module structures on `Fin n → K`.
* Inductive triangularization factors through `exists_gl_col0_eq`, `conjLieEquiv`, `blockLiftGL`,
  and `submatrixSuccLieHom`, which are exposed for reuse in Lie's theorem and Cartan's criteria.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.LieAndSl2

open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-! ### Strictly upper-triangular matrices -/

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

/-! ### Matrix conjugation, block-lifting, and support dimension helpers -/

/-- Matrix powers commute with conjugation by `P : GL (Fin n) K`. -/
lemma matPow_conj (P : Matrix.GeneralLinearGroup (Fin n) K)
    (X : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    ((P⁻¹).val * X * P.val) ^ k = (P⁻¹).val * X ^ k * P.val := by
  have hPP : P.val * (P⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel P)
  have hPP' : (P⁻¹).val * P.val = 1 := congrArg Units.val (inv_mul_cancel P)
  induction k with
  | zero => simp only [pow_zero, Matrix.mul_one, hPP']
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc (P⁻¹).val * X ^ k * P.val * ((P⁻¹).val * X * P.val)
        = (P⁻¹).val * X ^ k * (P.val * (P⁻¹).val) * X * P.val := by
          simp only [Matrix.mul_assoc]
      _ = (P⁻¹).val * (X ^ k * X) * P.val := by
          rw [hPP, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

private lemma isNilpotent_pow_card {X : Matrix (Fin n) (Fin n) K} (h : IsNilpotent X) :
    X ^ n = 0 := by
  let f : Module.End K (Fin n → K) := Matrix.toLinAlgEquiv' X
  have hf : IsNilpotent f := h.map Matrix.toLinAlgEquiv'
  have hch : f.charpoly = Polynomial.X ^ n := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      hf.charpoly_eq_X_pow_finrank
  have hfn : f ^ n = 0 := by
    simpa only [hch, map_pow, Polynomial.aeval_X] using f.aeval_self_charpoly
  refine (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).injective ?_
  rw [map_pow, map_zero]
  exact hfn

/-- Extend a nonzero vector `v : Fin (n + 1) → K` to an invertible matrix `P` whose column `0` is
`v`. -/
lemma exists_gl_col0_eq {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    ∃ P : Matrix.GeneralLinearGroup (Fin (n + 1)) K,
      P.val.mulVec (Pi.single 0 1) = v := by
  classical
  -- Choose a complement `W` to `K ∙ v` and combine `v` with a basis of `W`.
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (K ∙ v)
  have hfin_v : Module.finrank K (K ∙ v) = 1 := finrank_span_singleton hv
  have hfin_W : Module.finrank K W = n := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hW
    rw [hfin_v, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hadd
    omega
  let bW : Module.Basis (Fin n) K W :=
    (Module.finBasis K W).reindex (finCongr hfin_W)
  let cols : Fin (n + 1) → (Fin (n + 1) → K) := Fin.cons v (fun j => (bW j).val)
  -- Verify linear independence of `cols` via the direct sum `K ∙ v ⊕ W`.
  have hcols_indep : LinearIndependent K cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • v + ∑ j : Fin n, c j.succ • (bW j).val = 0 := by
      simpa only [Fin.sum_univ_succ, cols, Fin.cons_zero, Fin.cons_succ] using hc
    have hv_mem : c 0 • v ∈ K ∙ v := Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hw_mem : ∑ j : Fin n, c j.succ • (bW j).val ∈ W :=
      Submodule.sum_mem W fun j _ => W.smul_mem _ (bW j).property
    have hneg : c 0 • v = -(∑ j : Fin n, c j.succ • (bW j).val) :=
      eq_neg_of_add_eq_zero_left hsum
    have hmem : c 0 • v ∈ (K ∙ v) ⊓ W := ⟨hv_mem, hneg ▸ W.neg_mem hw_mem⟩
    rw [hW.disjoint.eq_bot, Submodule.mem_bot] at hmem
    have hWsum : ∑ j : Fin n, c j.succ • (bW j).val = 0 := by
      rwa [hmem, zero_add] at hsum
    intro i
    refine Fin.cases ?_ ?_ i
    · exact (smul_eq_zero.mp hmem).resolve_right hv
    · intro j
      have hW0 : (∑ j : Fin n, c j.succ • bW j : W) = 0 := Subtype.ext (by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using
          hWsum)
      exact (Fintype.linearIndependent_iff.mp bW.linearIndependent) (fun j => c j.succ) hW0 j
  -- Build the change-of-basis matrix `Pmat` sending `e₀` to `v`.
  let b : Module.Basis (Fin (n + 1)) K (Fin (n + 1) → K) :=
    basisOfLinearIndependentOfCardEqFinrank hcols_indep (by
      rw [Module.finrank_fintype_fun_eq_card])
  let e : (Fin (n + 1) → K) ≃ₗ[K] (Fin (n + 1) → K) :=
    (Pi.basisFun K (Fin (n + 1))).equiv b (Equiv.refl _)
  let Pmat : Matrix (Fin (n + 1)) (Fin (n + 1)) K := LinearMap.toMatrix' e.toLinearMap
  let Pinv : Matrix (Fin (n + 1)) (Fin (n + 1)) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hmul1 : Pmat * Pinv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext x
      simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hmul2 : Pinv * Pmat = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      ext x
      simp
    rw [hcomp, LinearMap.toMatrix'_id]
  refine ⟨⟨Pmat, Pinv, hmul1, hmul2⟩, ?_⟩
  change (LinearMap.toMatrix' e.toLinearMap).mulVecLin (Pi.single 0 1) = v
  rw [LinearMap.mulVecLin_toMatrix']
  have h0 : Pi.single (0 : Fin (n + 1)) (1 : K) = Pi.basisFun K (Fin (n + 1)) 0 := by
    ext i
    simp [Pi.basisFun_apply]
  rw [h0, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply,
    coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

/-- Block-embed `M : Matrix (Fin n) (Fin n) K` as `diag(1, M)`. -/
private def blockLiftMat (M : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 : K) (fun _ => 0) j)
      (fun i' => Fin.cases (0 : K) (fun j' => M i' j') j) i

private lemma blockLiftMat_mul (A B : Matrix (Fin n) (Fin n) K) :
    blockLiftMat A * blockLiftMat B = blockLiftMat (A * B) := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro j'
    simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro i'
    simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro i' j'
    simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma blockLiftMat_one :
    blockLiftMat (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i j
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · simp [blockLiftMat]
  · intro j'
    simp [blockLiftMat, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
  · intro i'
    simp [blockLiftMat, Matrix.one_apply, Fin.succ_ne_zero i']
  · intro i' j'
    simp [blockLiftMat, Matrix.one_apply, Fin.succ_inj]

/-- Block-embed `Q : GL (Fin n) K` as `diag(1, Q) : GL (Fin (n + 1)) K`. -/
def blockLiftGL (Q : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) K where
  val := blockLiftMat Q.val
  inv := blockLiftMat (Q⁻¹).val
  val_inv := by
    have hmul : Q.val * (Q⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel Q)
    rw [blockLiftMat_mul, hmul, blockLiftMat_one]
  inv_val := by
    have hmul : (Q⁻¹).val * Q.val = 1 := congrArg Units.val (inv_mul_cancel Q)
    rw [blockLiftMat_mul, hmul, blockLiftMat_one]

private lemma submatrix_succ_mul_of_col0_zero
    {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hX : ∀ i : Fin n, X i.succ 0 = 0) :
    (X * Y).submatrix Fin.succ Fin.succ =
      X.submatrix Fin.succ Fin.succ * Y.submatrix Fin.succ Fin.succ := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, hX, zero_mul, zero_add]

private lemma submatrix_succ_pow_of_col0_zero
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hX : ∀ i : Fin n, X i.succ 0 = 0) (k : ℕ) :
    (X ^ k).submatrix Fin.succ Fin.succ = (X.submatrix Fin.succ Fin.succ) ^ k := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply, Fin.succ_inj]
  | succ k ih =>
    rw [pow_succ', pow_succ', submatrix_succ_mul_of_col0_zero hX, ih]

private lemma blockLiftGL_conj_col0_and_sub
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
  · simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ, hX]
  · simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ, h0]
  · ext i j
    simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Every strictly upper-triangular `n × n` matrix satisfies `X ^ n = 0`. -/
lemma strictUpperTri_pow_eq_zero {X : Matrix (Fin n) (Fin n) K}
    (hX : X ∈ strictUpperTri K n) : X ^ n = 0 := by
  have hstep : ∀ k : ℕ, ∀ i j : Fin n, j.val < i.val + k → (X ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      simp only [pow_zero, Matrix.one_apply]
      refine ite_eq_right fun h => ?_
      subst h
      omega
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

private lemma strictUpperTri_lowerCentral_vanish (k : ℕ) {X : strictUpperTri K n}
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
        · have hlt : i.val < m.val := by
            have hnot := Fin.le_def.not.mp hm
            omega
          rw [ih B.property m j (by omega), mul_zero]
      have h2 : ∑ m : Fin n, B.val.val i m * A.val.val m j = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : m.val < i.val + (k + 1)
        · rw [ih B.property i m hm, zero_mul]
        · rw [A.val.property m j (Fin.le_def.mpr (by omega)), mul_zero]
      rw [h1, h2, sub_self]
    · intro _ _ _
      rfl
    · intro A B _ _ hA hB i j hij
      change (A.val + B.val) i j = 0
      simp only [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
    · intro c A _ hA i j hij
      change (c • A.val) i j = 0
      simp only [Matrix.smul_apply, hA i j hij, smul_zero]

/-- Dimension of a matrix coordinate subspace cut out by entry-vanishing outside a support
predicate `P : Fin n → Fin n → Prop`. -/
lemma finrank_matrix_support (K : Type u) [Field K] {n : ℕ}
    (S : Submodule K (Matrix (Fin n) (Fin n) K)) (P : Fin n → Fin n → Prop)
    (hmem : ∀ X : Matrix (Fin n) (Fin n) K, X ∈ S ↔ ∀ i j : Fin n, ¬ P i j → X i j = 0) :
    Module.finrank K S =
      (Finset.univ.filter fun p : Fin n × Fin n =>
        @decide (P p.fst p.snd) (Classical.propDecidable _)).card := by
  classical
  -- Construct the standard elementary-matrix basis indexed by the support predicate `P`.
  let idx := {p : Fin n × Fin n // P p.fst p.snd}
  let stdB : idx → S := fun p =>
    ⟨Matrix.single p.val.fst p.val.snd 1, (hmem _).mpr fun i j hij => by
      simp only [Matrix.single, Matrix.of_apply]
      refine ite_eq_right fun h => ?_
      rcases h with ⟨rfl, rfl⟩
      exact hij p.property⟩
  have hstdB : ∀ (p : idx) (i j : Fin n),
      (stdB p).val i j = if p.val.fst = i ∧ p.val.snd = j then (1 : K) else 0 :=
    fun _ _ _ => rfl
  -- Linear independence of `stdB`.
  have hli : LinearIndependent K stdB := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have hval := congrFun (congrFun (congrArg Subtype.val hc) p.val.fst) p.val.snd
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at hval
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, hstdB] at hval
    have hsum : ∑ q : idx, c q * (if q.val.fst = p.val.fst ∧ q.val.snd = p.val.snd then (1 : K)
        else 0) = c p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp
        rw [ite_eq_right (fun h => hqp (Subtype.ext (Prod.ext h.left h.right))), mul_zero]
      · intro hp
        exact absurd (Finset.mem_univ p) hp
    rwa [hsum] at hval
  -- Spanning of `S` by `stdB`.
  have hsp : ⊤ ≤ Submodule.span K (Set.range stdB) := by
    intro X _
    have hXeq : X = ∑ p : idx, X.val p.val.fst p.val.snd • stdB p := by
      apply Subtype.ext
      ext i j
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, hstdB]
      by_cases hij : P i j
      · let p0 : idx := ⟨(i, j), hij⟩
        rw [Finset.sum_eq_single p0]
        · simp [p0]
        · intro q _ hqp
          rw [ite_eq_right (fun h => hqp (Subtype.ext (Prod.ext h.left h.right))), mul_zero]
        · intro hp
          exact absurd (Finset.mem_univ p0) hp
      · rw [((hmem X.val).mp X.property) i j hij]
        symm
        refine Finset.sum_eq_zero fun q _ => ?_
        have hne : ¬ (q.val.fst = i ∧ q.val.snd = j) := by
          rintro ⟨rfl, rfl⟩
          exact hij q.property
        simp [hne]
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
    · intro h i j hij
      exact h i j (not_lt.mp hij)
    · intro h i j hij
      exact h i j (not_lt.mpr hij))]
  have hcard : (Finset.univ.filter fun p : Fin n × Fin n =>
      @decide (p.fst < p.snd) (Classical.propDecidable _)).card =
      ∑ j : Fin n, (Finset.Iio j).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [decide_eq_true_eq, ← Finset.card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  rw [hcard]
  simp only [Fin.card_Iio, Fin.sum_univ_eq_sum_range (fun m => m) n, Finset.sum_range_id]

private lemma strictUpperTri_single_mem {a b : Fin n} (hab : a < b) :
    Matrix.single a b (1 : K) ∈ strictUpperTri K n := by
  intro i j hij
  simp only [Matrix.single, Matrix.of_apply]
  refine ite_eq_right fun h => ?_
  rcases h with ⟨rfl, rfl⟩
  exact absurd hij (not_le_of_gt hab)

private lemma strictUpperTri_single_mem_lowerCentralSeries (k : ℕ) (hk : k + 1 < n) :
    (⟨Matrix.single (⟨0, by omega⟩ : Fin n) ⟨k + 1, hk⟩ (1 : K),
        strictUpperTri_single_mem (Fin.mk_lt_mk.mpr (Nat.succ_pos k))⟩ : strictUpperTri K n) ∈
      LieModule.lowerCentralSeries K (strictUpperTri K n) (strictUpperTri K n) k := by
  induction k with
  | zero =>
    rw [LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.mem_top _
  | succ k ih =>
    have hprev := ih (by omega)
    let step : strictUpperTri K n :=
      ⟨-Matrix.single (⟨k + 1, by omega⟩ : Fin n) ⟨k + 2, hk⟩ (1 : K),
        (strictUpperTri K n).neg_mem
          (strictUpperTri_single_mem (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (k + 1))))⟩
    have hbr : ⁅step,
        (⟨Matrix.single (⟨0, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ (1 : K),
          strictUpperTri_single_mem (Fin.mk_lt_mk.mpr (Nat.succ_pos k))⟩ :
            strictUpperTri K n)⁆ =
        (⟨Matrix.single (⟨0, by omega⟩ : Fin n) ⟨k + 2, hk⟩ (1 : K),
          strictUpperTri_single_mem (Fin.mk_lt_mk.mpr (Nat.succ_pos (k + 1)))⟩ :
            strictUpperTri K n) := by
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
          dsimp only at hm
          omega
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
          have hne : ¬ ((⟨0, by omega⟩ : Fin n) = i ∧ (⟨k + 1, by omega⟩ : Fin n) = m) :=
            fun h => hm h.right.symm
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [h1, h2, zero_sub, neg_neg]
    rw [← hbr, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top step) hprev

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
    finrank_strictUpperTri K n, fun hn2 hbot => ?_⟩
  have hm := strictUpperTri_single_mem_lowerCentralSeries (K := K) (n := n) (n - 2) (by omega)
  rw [hbot, LieSubmodule.mem_bot] at hm
  have h0 := congrFun (congrFun (congrArg Subtype.val hm) ⟨0, by omega⟩) ⟨n - 2 + 1, by omega⟩
  simp only [Matrix.single, Matrix.of_apply, ZeroMemClass.coe_zero, Matrix.zero_apply,
    and_self, ↓reduceIte] at h0
  exact one_ne_zero h0

/-! ### Lie-module action on column vectors and Engel's theorem -/

/-- Conjugation `X ↦ P⁻¹ X P` as a Lie algebra equivalence on `n × n` matrices. -/
def conjLieEquiv (P : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix (Fin n) (Fin n) K ≃ₗ⁅K⁆ Matrix (Fin n) (Fin n) K :=
  (P.val.lieConj ⟨(P⁻¹).val, congrArg Units.val (inv_mul_cancel P),
    congrArg Units.val (mul_inv_cancel P)⟩).symm

/-- Explicit formula for `conjLieEquiv P X`. -/
lemma conjLieEquiv_apply (P : Matrix.GeneralLinearGroup (Fin n) K)
    (X : Matrix (Fin n) (Fin n) K) :
    conjLieEquiv P X = (P⁻¹).val * X * P.val := by
  have hinv : P.val⁻¹ = (P⁻¹).val :=
    Matrix.inv_eq_left_inv (congrArg Units.val (inv_mul_cancel P))
  simp only [conjLieEquiv, Matrix.lieConj_symm_apply, hinv]

/-- Natural Lie module action of a matrix Lie subalgebra on `Fin n → K`. -/
@[expose] def MatVec (K : Type u) (n : ℕ) : Type u := Fin n → K

instance instAddCommGroupMatVec (K : Type u) [Field K] (n : ℕ) :
    AddCommGroup (MatVec K n) :=
  inferInstanceAs (AddCommGroup (Fin n → K))

instance instModuleMatVec (K : Type u) [Field K] (n : ℕ) :
    Module K (MatVec K n) :=
  inferInstanceAs (Module K (Fin n → K))

instance instLieRingModuleMatSub (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) :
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

instance instLieModuleMatSub (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) :
    LieModule K L (MatVec K n) where
  smul_lie c x v := Matrix.smul_mulVec c x.val v
  lie_smul c x v := Matrix.mulVec_smul x.val c v

private lemma engel_common_zero_vec (hn : 1 ≤ n)
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K))
    (hnil : ∀ X ∈ L, IsNilpotent X) :
    ∃ v : Fin n → K, v ≠ 0 ∧ ∀ X ∈ L, X.mulVec v = 0 := by
  have hnilM : LieModule.IsNilpotent L (MatVec K n) := by
    rw [LieModule.isNilpotent_iff_forall (R := K)]
    intro x
    refine ⟨n, ?_⟩
    change (Matrix.toLinAlgEquiv' x.val) ^ n = 0
    rw [← map_pow, isNilpotent_pow_card (hnil x.val x.property), map_zero]
  have hntM : Nontrivial (MatVec K n) :=
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    inferInstanceAs (Nontrivial (Fin n → K))
  have hnt : Nontrivial (LieModule.maxTrivSubmodule K L (MatVec K n)) :=
    LieModule.nontrivial_max_triv_of_isNilpotent K L (MatVec K n)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule K L (MatVec K n))
  refine ⟨v, fun h => hv0 (Subtype.ext h), fun X hX => ?_⟩
  exact (LieModule.mem_maxTrivSubmodule K L (MatVec K n) v).mp hv ⟨X, hX⟩

private lemma conjMat_mul_blockLift
    (P₁ : Matrix.GeneralLinearGroup (Fin (n + 1)) K) (Q : Matrix.GeneralLinearGroup (Fin n) K)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    ((P₁ * blockLiftGL Q)⁻¹.val * X * (P₁ * blockLiftGL Q).val) =
      (blockLiftGL Q)⁻¹.val * (conjLieEquiv P₁ X) * (blockLiftGL Q).val := by
  have hinv : (P₁ * blockLiftGL Q)⁻¹.val = (blockLiftGL Q)⁻¹.val * (P₁⁻¹).val := by
    rw [mul_inv_rev]
    rfl
  have hval : (P₁ * blockLiftGL Q).val = P₁.val * (blockLiftGL Q).val := rfl
  rw [hinv, hval, conjLieEquiv_apply]
  simp only [Matrix.mul_assoc]

/-- Projection to the trailing `n × n` block for a matrix Lie subalgebra whose first column vanishes
below the diagonal. -/
@[expose] def submatrixSuccLieHom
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

/-- Entrywise vanishing after composing an initial basis change `P₁` with a block-lifted basis
change `blockLiftGL Q`. -/
lemma conjMat_mul_blockLift_eq_zero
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

/-- Dimension bound for a matrix Lie subalgebra whose conjugate lies in a submodule `S`. -/
lemma finrank_le_of_conjLieEquiv_mem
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

private lemma engel_exists_gl :
    ∀ {n : ℕ} (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)),
      (∀ X ∈ L, IsNilpotent X) →
      ∃ P : Matrix.GeneralLinearGroup (Fin n) K,
        ∀ X ∈ L, ∀ i j : Fin n, j ≤ i → ((P⁻¹).val * X * P.val) i j = 0
  | 0, _, _ => ⟨1, fun _ _ i => i.elim0⟩
  | n + 1, L, hnil => by
    -- Put a common zero vector in column 0 so every matrix in `L₁` has zero first column.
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
    -- Project to the trailing `n × n` block and apply the induction hypothesis.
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
      (fun j' hi hj => by
        subst hi
        subst hj
        exact absurd (Fin.le_def.mp hij) (by simp))
      (fun i' j' hi hj => by
        subst hi
        subst hj
        exact hQ ((conjLieEquiv P₁ X).submatrix Fin.succ Fin.succ)
          ⟨⟨conjLieEquiv P₁ X, ⟨X, hX, rfl⟩⟩, rfl⟩ i' j' (Fin.succ_le_succ_iff.mp hij))

/-- **Engel's theorem (1890), matrix triangularization form:** every matrix Lie subalgebra of
nilpotent matrices over any field `K` admits a common zero vector (when `1 ≤ n`), simultaneous
strict upper-triangularization, dimension at most `n(n - 1)/2`, and nilpotency class at most
`n - 1`. -/
theorem engel_matrix_triangularization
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
  -- Pull back the lower central series vanishing from `strictUpperTri K n` along `conjLieEquiv P`.
  let φ : L →ₗ⁅K⁆ strictUpperTri K n :=
    { toFun := fun X => ⟨conjLieEquiv P X.val, fun i j hij => by
        rw [conjLieEquiv_apply]
        exact hP X.val X.property i j hij⟩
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

end Cslib.Algebra.LieAndSl2
