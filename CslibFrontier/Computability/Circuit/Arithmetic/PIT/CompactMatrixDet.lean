/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.RootCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.SDIT
public import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.List.GetD

/-!
# Compact-Variable Symbolic Linear Matrix Minor Circuits and `MultiTapeTM` Evaluators

Shared classical infrastructure for compacting sparse `SymbolicLinearMatrix` variable indices
onto `Fin A.terms.length`, bounding total degree and division-free Bird determinant circuit size
(`symbolicRankSizeBound`) across all `k × k` submatrices (and full-matrix `SDIT` at `k = A.dim`),
and certifying polynomial-time `Turing.MultiTapeTM` evaluation (`sditEvalRows`,
`computableInPolyTime_sditEvalRows`, `computableInPolyTime_symbolicRankSizeBound`).

## Main definitions

* `Cslib.Circuits.Arithmetic.symbolicRankCompactAssign`: compact integer assignment `ℕ → ℤ` induced
  by `y : List ℤ` on `A.terms.map (·.var)`.
* `Cslib.Circuits.Arithmetic.symbolicRankSizeBound`: polynomial Bird determinant circuit-size and
  degree ceiling `max (3 * dim⁴ + 4 + dim² * (4 * |terms| + 1)) (max dim |terms|)`.
* `Cslib.Circuits.Arithmetic.sditEvalRows`: dense `A.dim × A.dim` integer row table evaluating `A`
  at `symbolicRankCompactAssign A y`.
* `Cslib.Circuits.Arithmetic.compactRatMatrix`: compact-variable polynomial matrix over
  `MvPolynomial (Fin A.terms.length) ℚ`.

## Main results

* `Cslib.Circuits.Arithmetic.detRows_sditEvalRows`,
  `Cslib.Circuits.Arithmetic.compactRatMatrix_submatrix_det_ne_zero`,
  `Cslib.Circuits.Arithmetic.eval_compactRatMatrix_submatrix_det`,
  `Cslib.Circuits.Arithmetic.eval_compactRatMatrix_det`,
  `Cslib.Circuits.Arithmetic.totalDegree_compactRatMatrix_submatrix_det_le`,
  `Cslib.Circuits.Arithmetic.hasCircuit_compactRatMatrix_submatrix_det`.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_symbolicRankSizeBound`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_sditEvalRows`.

## References

* [R. S. Bird, *A simple division-free algorithm for computing determinants*][Bird2011]
* [J. Edmonds, *Systems of distinct representatives and linear algebra*][Edmonds1967]
* [V. Kabanets, R. Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit
  Lower Bounds*][KabanetsImpagliazzo2004]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib Cslib.Circuits Finset MvPolynomial
open Turing Turing.MultiTapeTM

/-- Compact-variable integer assignment induced by `y : List ℤ` on the variable table
`A.terms.map (·.var)`. -/
@[expose] def symbolicRankCompactAssign (A : SymbolicLinearMatrix) (y : List ℤ) (v : ℕ) : ℤ :=
  y.getD ((A.terms.map (·.var)).idxOf v) 0

/-- Polynomial circuit-size and degree bound covering every `k × k` minor (`k ≤ A.dim`) of
`A.toMatrix` via Bird's division-free determinant circuit [Bird2011]. -/
@[expose] def symbolicRankSizeBound (A : SymbolicLinearMatrix) : ℕ :=
  max (3 * A.dim ^ 4 + 4 + A.dim * A.dim * (4 * A.terms.length + 1))
    (max A.dim A.terms.length)

/-- Integer `A.dim × A.dim` row table obtained by evaluating `A : SymbolicLinearMatrix` at the
assignment `v ↦ y.getD ((A.terms.map (·.var)).idxOf v) 0`, summing duplicate `(row, col, var)`
terms and ignoring out-of-bounds entries. At `A.dim = 0`, returns `[]` (determinant `1`). -/
@[expose] def sditEvalRows (A : SymbolicLinearMatrix) (y : List ℤ) : List (List ℤ) :=
  let vars := A.terms.map (·.var)
  tabulateTable A.dim A.dim fun i j =>
    (A.terms.map fun t =>
      if t.row == i && t.col == j then t.coeff * y.getD (vars.idxOf t.var) 0 else 0).sum

/-- `Rational.detRows (sditEvalRows A y)` equals `(A.evalMatrix` at `symbolicRankCompactAssign A y`
followed by `.det)`. -/
theorem detRows_sditEvalRows (A : SymbolicLinearMatrix) (y : List ℤ) :
    Rational.detRows (sditEvalRows A y) = (A.evalMatrix (symbolicRankCompactAssign A y)).det := by
  refine Rational.detRows_eq_det_of_rowEntry _ (length_tabulateTable _ _ _) fun i j => ?_
  unfold sditEvalRows
  rw [rowEntry_tabulateTable_of_lt _ i.isLt j.isLt]
  simp only [SymbolicLinearMatrix.evalMatrix, Matrix.of_apply, symbolicRankCompactAssign]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  by_cases h : t.row = i.val ∧ t.col = j.val <;> simp [h]

/-- Compact-variable polynomial matrix of `A` over `MvPolynomial (Fin A.terms.length) ℚ`. -/
noncomputable def compactRatMatrix (A : SymbolicLinearMatrix) :
    Matrix (Fin A.dim) (Fin A.dim) (MvPolynomial (Fin A.terms.length) ℚ) :=
  Matrix.of fun i j =>
    (A.terms.map fun t =>
      if h : (t.row = i.val ∧ t.col = j.val) ∧
          (A.terms.map (·.var)).idxOf t.var < A.terms.length then
        C (t.coeff : ℚ) * X ⟨(A.terms.map (·.var)).idxOf t.var, h.right⟩
      else 0).sum

/-- Any formally nonzero `k × k` minor of `A.toMatrix` remains nonzero after compacting variables
onto `Fin A.terms.length` via `compactRatMatrix`. -/
theorem compactRatMatrix_submatrix_det_ne_zero (A : SymbolicLinearMatrix) {k : ℕ}
    (I J : Fin k ↪ Fin A.dim) (hne : (A.toMatrix.submatrix I J).det ≠ 0) :
    ((compactRatMatrix A).submatrix I J).det ≠ 0 := by
  intro h0
  let σ : Fin A.terms.length → ℕ := fun idx => (A.terms.map (·.var)).getD idx.val 0
  have hren : (compactRatMatrix A).map (rename σ) =
      A.toMatrix.map (MvPolynomial.map (Int.castRingHom ℚ)) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, compactRatMatrix, SymbolicLinearMatrix.toMatrix,
      Matrix.of_apply, map_list_sum, List.map_map]
    refine congrArg (List.sum (α := MvPolynomial ℕ ℚ)) (List.map_congr_left fun t ht => ?_)
    dsimp only [Function.comp_apply]
    have hidx : (A.terms.map (·.var)).idxOf t.var < A.terms.length := by
      have hmem : t.var ∈ A.terms.map (·.var) := List.mem_map_of_mem ht
      have := List.idxOf_lt_length_iff.2 hmem
      simpa only [List.length_map] using this
    by_cases hij : t.row = i.val ∧ t.col = j.val
    · have hget : σ ⟨(A.terms.map (·.var)).idxOf t.var, hidx⟩ = t.var := by
        simp only [σ, List.getD_eq_getElem?_getD]
        have hlen : (A.terms.map (·.var)).idxOf t.var < (A.terms.map (·.var)).length := by
          simpa only [List.length_map] using hidx
        rw [List.getElem?_eq_getElem hlen, Option.getD_some, List.getElem_idxOf]
      simp [hij, hidx, hget]
    · simp [hij]
  have hsub_ren : ((compactRatMatrix A).submatrix I J).map (rename σ) =
      (A.toMatrix.submatrix I J).map (MvPolynomial.map (Int.castRingHom ℚ)) := by
    refine Matrix.ext fun u v => ?_
    simpa only [Matrix.map_apply, Matrix.submatrix_apply] using congrFun (congrFun hren (I u)) (J v)
  have hdet_zero : ((A.toMatrix.submatrix I J).det).map (Int.castRingHom ℚ) = 0 := by
    have h1 : ((A.toMatrix.submatrix I J).map (MvPolynomial.map (Int.castRingHom ℚ))).det = 0 := by
      rw [← hsub_ren]
      change ((rename σ).toRingHom.mapMatrix ((compactRatMatrix A).submatrix I J)).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    change ((MvPolynomial.map (Int.castRingHom ℚ)).mapMatrix (A.toMatrix.submatrix I J)).det = 0
      at h1
    rwa [← RingHom.map_det] at h1
  exact hne (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    (by rwa [map_zero]))

/-- Evaluating a `k × k` minor of `compactRatMatrix A` at `y` agrees with the corresponding minor
of `(A.evalMatrix (symbolicRankCompactAssign A y)).map (↑·)`. -/
theorem eval_compactRatMatrix_submatrix_det (A : SymbolicLinearMatrix) {k : ℕ}
    (I J : Fin k ↪ Fin A.dim) (y : List ℤ) :
    MvPolynomial.eval (fun idx : Fin A.terms.length => (y.getD idx.val 0 : ℚ))
        ((compactRatMatrix A).submatrix I J).det =
      (((A.evalMatrix (symbolicRankCompactAssign A y)).map (Int.castRingHom ℚ)).submatrix I J).det
    := by
  rw [RingHom.map_det]
  congr 1
  ext u v
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, compactRatMatrix,
    SymbolicLinearMatrix.evalMatrix, Matrix.of_apply, Int.coe_castRingHom, Int.cast_list_sum,
    map_list_sum, List.map_map, symbolicRankCompactAssign]
  refine congrArg (List.sum (α := ℚ)) (List.map_congr_left fun t ht => ?_)
  dsimp only [Function.comp_apply]
  have hidx : (A.terms.map (·.var)).idxOf t.var < A.terms.length := by
    have hmem : t.var ∈ A.terms.map (·.var) := List.mem_map_of_mem ht
    have := List.idxOf_lt_length_iff.2 hmem
    simpa only [List.length_map] using this
  by_cases hij : t.row = (I u).val ∧ t.col = (J v).val <;> simp [hij, hidx]

/-- Full-matrix determinant evaluation of `compactRatMatrix A` equals `Rational.detRows` of
`sditEvalRows A y`. -/
theorem eval_compactRatMatrix_det (A : SymbolicLinearMatrix) (y : List ℤ) :
    MvPolynomial.eval (fun k : Fin A.terms.length => (y.getD k.val 0 : ℚ))
        (compactRatMatrix A).det =
      ((Rational.detRows (sditEvalRows A y) : ℤ) : ℚ) := by
  have h := eval_compactRatMatrix_submatrix_det A (.refl _) (.refl _) y
  have hsub : ((A.evalMatrix (symbolicRankCompactAssign A y)).map (Int.castRingHom ℚ)).det =
      ((Rational.detRows (sditEvalRows A y) : ℤ) : ℚ) := by
    rw [detRows_sditEvalRows]
    exact (RingHom.map_det (Int.castRingHom ℚ) _).symm
  exact h.trans hsub

private theorem totalDegree_compactRatMatrix_entry_le (A : SymbolicLinearMatrix)
    (i j : Fin A.dim) : (compactRatMatrix A i j).totalDegree ≤ 1 := by
  have hsum : ∀ l : List (MvPolynomial (Fin A.terms.length) ℚ),
      (∀ p ∈ l, p.totalDegree ≤ 1) → l.sum.totalDegree ≤ 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
      rw [List.sum_cons]
      exact (totalDegree_add _ _).trans
        (max_le (hl p List.mem_cons_self) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq)))
  refine hsum _ fun p hp => ?_
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 hp
  split_ifs
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact totalDegree_X_le _)
  · simp

/-- Every `k × k` minor of `compactRatMatrix A` has total degree at most `k`. -/
theorem totalDegree_compactRatMatrix_submatrix_det_le (A : SymbolicLinearMatrix) {k : ℕ}
    (I J : Fin k ↪ Fin A.dim) :
    ((compactRatMatrix A).submatrix I J).det.totalDegree ≤ k := by
  classical
  have hterm (σ : Equiv.Perm (Fin k)) :
      (Equiv.Perm.sign σ • ∏ u : Fin k, compactRatMatrix A (I (σ u)) (J u)).totalDegree ≤ k := by
    refine (totalDegree_smul_le _ _).trans ?_
    have hfprod : ∀ s : Finset (Fin k),
        (∏ u ∈ s, compactRatMatrix A (I (σ u)) (J u)).totalDegree ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert u s hu ih =>
        rw [Finset.prod_insert hu, Finset.card_insert_of_notMem hu]
        exact (totalDegree_mul _ _).trans
          ((Nat.add_le_add (totalDegree_compactRatMatrix_entry_le A _ _) ih).trans (by omega))
    simpa using hfprod Finset.univ
  rw [Matrix.det_apply]
  have hfsum : ∀ s : Finset (Equiv.Perm (Fin k)),
      (∑ σ ∈ s, Equiv.Perm.sign σ • ∏ u : Fin k, compactRatMatrix A (I (σ u)) (J u)).totalDegree ≤
        k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert σ s hσ ih =>
      rw [Finset.sum_insert hσ]
      exact (totalDegree_add _ _).trans (max_le (hterm σ) ih)
  exact hfsum Finset.univ

private theorem hasCircuit_list_sum {n b : ℕ} (l : List (MvPolynomial (Fin n) ℚ))
    (hl : ∀ p ∈ l, HasCircuit p b) : HasCircuit l.sum (l.length * (b + 1) + 1) := by
  induction l with
  | nil => simpa using HasCircuit.C (0 : ℚ)
  | cons p ps ih =>
    rw [List.sum_cons, List.length_cons]
    exact ((hl p List.mem_cons_self).add
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))).mono (by ring_nf; omega)

/-- Every `k × k` minor of `compactRatMatrix A` has a division-free arithmetic circuit over `ℚ` of
size at most `symbolicRankSizeBound A` via Bird's determinant circuit [Bird2011]. -/
theorem hasCircuit_compactRatMatrix_submatrix_det (A : SymbolicLinearMatrix) {k : ℕ}
    (I J : Fin k ↪ Fin A.dim) :
    HasCircuit ((compactRatMatrix A).submatrix I J).det (symbolicRankSizeBound A) := by
  have hk_le : k ≤ A.dim := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective I I.injective
  have hentry (i j : Fin A.dim) :
      HasCircuit (compactRatMatrix A i j) (4 * A.terms.length + 1) := by
    let terms : List (MvPolynomial (Fin A.terms.length) ℚ) :=
      A.terms.map fun t =>
        if h : (t.row = i.val ∧ t.col = j.val) ∧
            (A.terms.map (·.var)).idxOf t.var < A.terms.length then
          C (t.coeff : ℚ) * X ⟨(A.terms.map (·.var)).idxOf t.var, h.right⟩
        else 0
    have h := hasCircuit_list_sum (b := 3) terms fun p hp => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.1 hp
      split_ifs
      · exact ((HasCircuit.C (t.coeff : ℚ)).mul (HasCircuit.X _)).mono (by decide)
      · have hz : HasCircuit (0 : MvPolynomial (Fin A.terms.length) ℚ) 1 := by
          simpa only [map_zero] using (HasCircuit.C (0 : ℚ))
        exact hz.mono (by decide : 1 ≤ 3)
    exact h.mono (by simp only [terms, List.length_map]; omega)
  obtain ⟨c, hc_poly, hc_size⟩ := exists_circuit_det (K := ℚ) k
  have hdet_hc : HasCircuit (genericMatrix ℚ k).det (3 * k ^ 4 + 4) := ⟨c, hc_poly, hc_size⟩
  let sub : Fin (k * k) → MvPolynomial (Fin A.terms.length) ℚ := fun idx =>
    compactRatMatrix A (I (finProdFinEquiv.symm idx).1) (J (finProdFinEquiv.symm idx).2)
  have haeval : MvPolynomial.aeval sub (genericMatrix ℚ k).det =
      ((compactRatMatrix A).submatrix I J).det := by
    rw [AlgHom.map_det]
    congr 1
    ext u v
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, genericMatrix, Matrix.of_apply,
      Matrix.submatrix_apply, aeval_X, sub, Equiv.symm_apply_apply]
  have hcomb := hdet_hc.aeval sub fun _ => hentry _ _
  rw [haeval] at hcomb
  have hpow4 : k ^ 4 ≤ A.dim ^ 4 := Nat.pow_le_pow_left hk_le 4
  have hmul2 : k * k ≤ A.dim * A.dim := Nat.mul_le_mul hk_le hk_le
  have hle : 3 * k ^ 4 + 4 + k * k * (4 * A.terms.length + 1) ≤
      3 * A.dim ^ 4 + 4 + A.dim * A.dim * (4 * A.terms.length + 1) := by
    have hprod := Nat.mul_le_mul_right (4 * A.terms.length + 1) hmul2
    omega
  exact hcomb.mono (hle.trans (le_max_left _ _))

/-- `symbolicRankSizeBound` is computable in polynomial time on `MultiTapeTM`. -/
theorem computableInPolyTime_symbolicRankSizeBound :
    ComputableInPolyTime symbolicRankSizeBound encSymbolicLinearMatrix encUnary := by
  unfold symbolicRankSizeBound
  have hdim : ComputableInPolyTime (fun A : SymbolicLinearMatrix => A.dim)
      encSymbolicLinearMatrix encUnary :=
    encSymbolicLinearMatrix_dim_polyTime ComputableInPolyTime.id'
  have hterms : ComputableInPolyTime (fun A : SymbolicLinearMatrix => A.terms.length)
      encSymbolicLinearMatrix encUnary :=
    (ComputableInPolyTime.length_list encSymbolicMatrixTerm).comp
      (encSymbolicLinearMatrix_terms_polyTime ComputableInPolyTime.id')
  have hleft : ComputableInPolyTime
      (fun A : SymbolicLinearMatrix =>
        3 * A.dim ^ 4 + 4 + A.dim * A.dim * (4 * A.terms.length + 1))
      encSymbolicLinearMatrix encUnary := by fun_prop
  have hright : ComputableInPolyTime
      (fun A : SymbolicLinearMatrix => max A.dim A.terms.length)
      encSymbolicLinearMatrix encUnary :=
    ComputableInPolyTime.unary_max.comp (hdim.prod hterms)
  exact ComputableInPolyTime.unary_max.comp (hleft.prod hright)

private def sditEntry (p : SymbolicLinearMatrix × List ℤ) (i j : ℕ) : ℤ :=
  (p.1.terms.map fun t =>
    if t.row == i && t.col == j then
      t.coeff * p.2.getD ((p.1.terms.map (·.var)).idxOf t.var) 0
    else 0).sum

/-- `sditEvalRows` is computable in polynomial time on `MultiTapeTM`. -/
theorem computableInPolyTime_sditEvalRows :
    ComputableInPolyTime (fun p : SymbolicLinearMatrix × List ℤ => sditEvalRows p.1 p.2)
      (encProd encSymbolicLinearMatrix (encList encIntBin)) encIntTable := by
  let encCtx := encProd encSymbolicLinearMatrix (encList encIntBin)
  let encIdx := encProd (encProd encCtx encUnary) encUnary
  let encStep := encProd encIdx encSymbolicMatrixTerm
  have hA_ctx : ComputableInPolyTime (fun p : SymbolicLinearMatrix × List ℤ => p.1)
      encCtx encSymbolicLinearMatrix := ComputableInPolyTime.fst _ _
  have hy_ctx : ComputableInPolyTime (fun p : SymbolicLinearMatrix × List ℤ => p.2)
      encCtx (encList encIntBin) := ComputableInPolyTime.snd _ _
  have hctx_idx : ComputableInPolyTime
      (fun q : TableIndex (SymbolicLinearMatrix × List ℤ) => q.ctx) encIdx encCtx :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hi_idx : ComputableInPolyTime
      (fun q : TableIndex (SymbolicLinearMatrix × List ℤ) => q.row) encIdx encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hj_idx : ComputableInPolyTime
      (fun q : TableIndex (SymbolicLinearMatrix × List ℤ) => q.col) encIdx encUnary :=
    ComputableInPolyTime.snd _ _
  have hidx_s : ComputableInPolyTime
      (fun r : TableIndex (SymbolicLinearMatrix × List ℤ) × SymbolicMatrixTerm => r.1)
      encStep encIdx := ComputableInPolyTime.fst _ _
  have ht_s : ComputableInPolyTime
      (fun r : TableIndex (SymbolicLinearMatrix × List ℤ) × SymbolicMatrixTerm => r.2)
      encStep encSymbolicMatrixTerm := ComputableInPolyTime.snd _ _
  have hA_s := hA_ctx.comp (hctx_idx.comp hidx_s)
  have hy_s := hy_ctx.comp (hctx_idx.comp hidx_s)
  have hterms_idx := encSymbolicLinearMatrix_terms_polyTime (hA_ctx.comp hctx_idx)
  have hvars_s : ComputableInPolyTime
      (fun r : TableIndex (SymbolicLinearMatrix × List ℤ) × SymbolicMatrixTerm =>
        r.1.ctx.1.terms.map (·.var)) encStep (encList encNat) :=
    (ComputableInPolyTime.map (encSymbolicMatrixTerm_var_polyTime ComputableInPolyTime.id')).comp
      (encSymbolicLinearMatrix_terms_polyTime hA_s)
  have hvarIdx_s := ComputableInPolyTime.idxOfWithInput hvars_s
    (encSymbolicMatrixTerm_var_polyTime ht_s)
  have hyGet_s := ComputableInPolyTime.listGetDWithInput hy_s hvarIdx_s (0 : ℤ)
  have hprod_s := ComputableInPolyTime.intBin_mul'
    (encSymbolicMatrixTerm_coeff_polyTime ht_s) hyGet_s
  have hrowEq : ComputableInPolyTime
      (fun r : TableIndex (SymbolicLinearMatrix × List ℤ) × SymbolicMatrixTerm =>
        r.2.row == r.1.row) encStep encBool :=
    (encSymbolicMatrixTerm_row_polyTime ht_s).beq
      (ComputableInPolyTime.unary_to_binary.comp (hi_idx.comp hidx_s))
  have hcolEq : ComputableInPolyTime
      (fun r : TableIndex (SymbolicLinearMatrix × List ℤ) × SymbolicMatrixTerm =>
        r.2.col == r.1.col) encStep encBool :=
    (encSymbolicMatrixTerm_col_polyTime ht_s).beq
      (ComputableInPolyTime.unary_to_binary.comp (hj_idx.comp hidx_s))
  have htermVal : ComputableInPolyTime
      (fun r : TableIndex (SymbolicLinearMatrix × List ℤ) × SymbolicMatrixTerm =>
        if (r.2.row == r.1.row && r.2.col == r.1.col) = true then
          r.2.coeff * r.1.ctx.2.getD ((r.1.ctx.1.terms.map (·.var)).idxOf r.2.var) 0
        else 0) encStep encIntBin := by
    have hcond : ComputableInPolyTime
        (fun r : TableIndex (SymbolicLinearMatrix × List ℤ) × SymbolicMatrixTerm =>
          r.2.row == r.1.row && r.2.col == r.1.col) encStep encBool := by fun_prop
    exact ComputableInPolyTime.ite hcond hprod_s
      (ComputableInPolyTime.const (encOut := encIntBin) 0)
  have hentry : ComputableInPolyTime
      (fun q : TableIndex (SymbolicLinearMatrix × List ℤ) => sditEntry q.ctx q.row q.col)
      encIdx encIntBin :=
    ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.mapWithInput hterms_idx htermVal)
  have hdim_ctx : ComputableInPolyTime (fun p : SymbolicLinearMatrix × List ℤ => p.1.dim)
      encCtx encUnary := encSymbolicLinearMatrix_dim_polyTime hA_ctx
  exact (computableInPolyTime_tabulateTable (g := sditEntry) hdim_ctx hdim_ctx hentry).of_enc_eq
    fun _ => rfl

end Cslib.Circuits.Arithmetic
