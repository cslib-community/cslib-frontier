/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.SparseDescriptorRealization
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Every rational pencil of index at most one has an accepted decoupling

`Cslib.LinearAlgebra.SparseDecouplingCert` certifies that a rational descriptor system
`E ż = F z + G u` has index at most one, and `Cslib.LinearAlgebra.SparseRealizationCert` certifies
the input maps of its reduced system. Here it is shown that both certificates always exist. The
index condition is stated for the pencil itself: a vector `ζ` with `E ζ = 0` whose image `F ζ` lies
in the range of `E` is `0`.

## The argument

Let `b₁, …, b_k` be a basis of a complement of `ker E`, and `c₁, …, c_r` a basis of `ker E`. The
index condition says that the vectors `E bᵢ` and `F cⱼ` are linearly independent, so they are a
basis. With the `bᵢ` and `cⱼ` as columns of `U`, and with `T` the inverse of the matrix with the
columns `E bᵢ` and `F cⱼ`,

  `T E U = [[1, 0], [0, 0]]`,  `T F U = [[A, 0], [K, 1]]`,

which is the form that the checker asks for, with identity matrices as triangular factors.

The checker compares sparse rows entry by entry, and also reads columns outside the declared size.
`Cslib.LinearAlgebra.eqSparse_of_ofSparse_eq` states when equal matrices pass this comparison.

## Main results

* `Cslib.LinearAlgebra.SparseDecouplingCert.exists_check`: a decoupling certificate is accepted for
  every pencil of index at most one.
* `Cslib.LinearAlgebra.SparseRealizationCert.exists_check`: every accepted decoupling has accepted
  input maps.
-/

public section

open Matrix Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra

/-! ### Comparison of sparse rows -/

private theorem pairwise_insertAdd (e : ℕ × ℚ) {r : List (ℕ × ℚ)}
    (h : r.Pairwise fun x y => x.1 < y.1) : (insertAdd e r).Pairwise (fun x y => x.1 < y.1) ∧
      ∀ y ∈ insertAdd e r, y.1 = e.1 ∨ ∃ x ∈ r, y.1 = x.1 := by
  induction r with
  | nil => simp [insertAdd]
  | cons x r ih =>
    rw [List.pairwise_cons] at h
    obtain ⟨ih₁, ih₂⟩ := ih h.2
    simp only [insertAdd, cond_eq_ite, Nat.blt_eq, Nat.beq_eq]
    split_ifs with h₁ h₂
    · refine ⟨List.pairwise_cons.2 ⟨fun y hy => ?_, List.pairwise_cons.2 h⟩, by aesop⟩
      rcases List.mem_cons.1 hy with rfl | hy
      exacts [h₁, h₁.trans (h.1 y hy)]
    · exact ⟨List.pairwise_cons.2 h, by aesop⟩
    · refine ⟨List.pairwise_cons.2 ⟨fun y hy => ?_, ih₁⟩, fun y hy => ?_⟩
      swap
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact .inr ⟨y, List.mem_cons_self, rfl⟩
        · exact (ih₂ y hy).imp_right fun ⟨z, hz, h'⟩ => ⟨z, List.mem_cons_of_mem _ hz, h'⟩
      rcases ih₂ y hy with h' | ⟨z, hz, h'⟩
      exacts [by omega, h' ▸ h.1 z hz]

private theorem pairwise_sparseNormalize (r : List (ℕ × ℚ)) :
    (sparseNormalize r).Pairwise fun x y => x.1 < y.1 := by
  induction r with
  | nil => exact .nil
  | cons e r ih => exact (pairwise_insertAdd e ih).1

private theorem sparseGet_of_mem {r : List (ℕ × ℚ)} (h : r.Pairwise fun x y => x.1 < y.1)
    {e : ℕ × ℚ} (he : e ∈ r) : sparseGet r e.1 = e.2 := by
  induction r with
  | nil => simp at he
  | cons x r ih =>
    rw [List.pairwise_cons] at h
    rw [sparseGet_cons]
    rcases List.mem_cons.1 he with rfl | he
    · rw [ite_eq_left rfl, sparseGet_eq_zero fun y hy hxy => absurd hxy (h.1 y hy).ne', add_zero]
    · rw [ite_eq_right (h.1 e he).ne, ih h.2 he]

/-- The sparse rows have no values in the columns from `n` on. -/
@[expose] def ColsLt (n : ℕ) (rows : List (List (ℕ × ℚ))) : Prop :=
  ∀ i j, n ≤ j → sparseGet (rows.getD i []) j = 0

/-- **Equal matrices pass the comparison** `eqSparse`, if the rows and the columns of both sides lie
in the size of the matrix. -/
theorem eqSparse_of_ofSparse_eq {m n : ℕ} {X Y : List (List (ℕ × ℚ))} (hX : X.length ≤ m)
    (hY : Y.length ≤ m) (hX' : ColsLt n X) (hY' : ColsLt n Y)
    (h : ofSparse m n X = ofSparse m n Y) : eqSparse X Y = true := by
  have hget : ∀ i j, sparseGet ((subSparse X Y).getD i []) j = 0 := fun i j => by
    have := congrFun (congrFun (ofSparse_subSparse (i + 1) (j + 1) X Y) (Fin.last i)) (Fin.last j)
    simp only [ofSparse_apply, Matrix.sub_apply, Fin.val_last] at this
    rw [this, sub_eq_zero]
    rcases Nat.lt_or_ge i m with hi | hi
    · rcases Nat.lt_or_ge j n with hj | hj
      · exact congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
      · rw [hX' i j hj, hY' i j hj]
    · rw [List.getD_eq_default _ _ (hX.trans hi), List.getD_eq_default _ _ (hY.trans hi)]
  simp only [eqSparse, isZeroSparse, List.all_eq_true, beq_iff_eq]
  intro r hr e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  rw [← sparseGet_of_mem (pairwise_sparseNormalize _) he, sparseGet_sparseNormalize]
  simpa [List.getD_eq_getElem?_getD, hi] using hget i e.1

private theorem isZeroSparse_of_ofSparse_eq {m n : ℕ} {X : List (List (ℕ × ℚ))}
    (hX : X.length ≤ m) (hX' : ColsLt n X) (h : ofSparse m n X = 0) : isZeroSparse X = true := by
  have := eqSparse_of_ofSparse_eq (Y := []) hX (Nat.zero_le m) hX' (fun _ _ _ => by simp)
    (h.trans (by ext; simp [ofSparse_apply]))
  cases X <;> simpa [eqSparse, subSparse] using this

private theorem ColsLt.sparseMul {n : ℕ} {C : List (List (ℕ × ℚ))} (hC : ColsLt n C)
    (B : List (List (ℕ × ℚ))) : ColsLt n (sparseMul B C) := fun i j hj => by
  have := congrFun (congrFun (ofSparse_sparseMul (l := i + 1) (n := j + 1) B C le_rfl)
    (Fin.last i)) (Fin.last j)
  simp only [ofSparse_apply, Matrix.mul_apply, Fin.val_last, hC _ j hj, mul_zero,
    Finset.sum_const_zero] at this
  exact this

private theorem ColsLt.subSparse {n : ℕ} {X Y : List (List (ℕ × ℚ))} (hX : ColsLt n X)
    (hY : ColsLt n Y) : ColsLt n (subSparse X Y) := fun i j hj => by
  have := congrFun (congrFun (ofSparse_subSparse (i + 1) (j + 1) X Y) (Fin.last i)) (Fin.last j)
  simpa only [ofSparse_apply, Matrix.sub_apply, Fin.val_last, hX i j hj, hY i j hj,
    sub_zero] using this

private theorem colsLt_map_loCols (k : ℕ) (X : List (List (ℕ × ℚ))) :
    ColsLt k (X.map (loCols k)) := fun i j hj => by
  rw [getD_map_nil _ rfl]
  refine sparseGet_eq_zero fun e he h => ?_
  simp only [loCols, List.mem_filter, Nat.blt_eq] at he
  omega

private theorem ColsLt.map_hiCols {n k r : ℕ} {X : List (List (ℕ × ℚ))} (hX : ColsLt n X)
    (h : n ≤ k + r) : ColsLt r (X.map (hiCols k)) := fun i j hj => by
  rw [getD_map_nil _ rfl, sparseGet_hiCols]
  exact hX i _ (by omega)

private theorem ColsLt.take {n : ℕ} {X : List (List (ℕ × ℚ))} (hX : ColsLt n X) (k : ℕ) :
    ColsLt n (X.take k) := fun i j hj => by
  rcases Nat.lt_or_ge i k with hi | hi
  · simpa [List.getD_eq_getElem?_getD, hi] using hX i j hj
  · simp [List.getD_eq_getElem?_getD, Nat.not_lt.2 hi]

private theorem ColsLt.drop {n : ℕ} {X : List (List (ℕ × ℚ))} (hX : ColsLt n X) (k : ℕ) :
    ColsLt n (X.drop k) := fun i j hj => by
  simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using hX (k + i) j hj

private theorem colsLt_oneSparse (n : ℕ) : ColsLt n (oneSparse n) := fun i j hj => by
  rcases Nat.lt_or_ge i n with hi | hi
  · simp [oneSparse, List.getD_eq_getElem?_getD, hi, sparseGet_cons, (hi.trans_le hj).ne]
  · simp [oneSparse, List.getD_eq_getElem?_getD, Nat.not_lt.2 hi]

private theorem colsLt_sparseOfRows {m n : ℕ} {rows : List (List ℚ)}
    (h : isShape m n rows = true) : ColsLt n (sparseOfRows rows) := fun i j hj => by
  have := congrFun (congrFun (ofSparse_sparseOfRows (i + 1) (j + 1) rows) (Fin.last i))
    (Fin.last j)
  simp only [ofSparse_apply, Fin.val_last, ofLists_apply, ofList_apply] at this
  rw [this]
  simp only [isShape, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine List.getD_eq_default _ _ ?_
  rcases Nat.lt_or_ge i rows.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi, h.2 _ (List.getElem_mem hi)]
    exact hj
  · rw [List.getD_eq_default _ _ hi]
    exact Nat.zero_le j

/-- Every rational matrix has sparse rows of its size. -/
private theorem exists_sparse {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    ∃ X : List (List (ℕ × ℚ)), X.length = m ∧ ColsLt n X ∧ ofSparse m n X = M := by
  obtain ⟨rows, h, rfl⟩ := exists_isShape_ofLists_eq M
  refine ⟨sparseOfRows rows, ?_, colsLt_sparseOfRows h, ofSparse_sparseOfRows _ _ _⟩
  rw [length_sparseOfRows]
  simp only [isShape, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

private theorem isTriangular_oneSparse (lower : Bool) (n : ℕ) :
    isTriangular lower n (oneSparse n) = true := by
  have key : ∀ n i, triGo lower i (List.ofFn fun p : Fin n => [(i + (p : ℕ), (1 : ℚ))]) = true := by
    intro n
    induction n with
    | zero => simp [triGo]
    | succ n ih =>
      intro i
      have := ih (i + 1)
      simp only [Nat.add_right_comm i 1] at this
      simp only [List.ofFn_succ, triGo, Fin.val_zero, add_zero, Fin.val_succ, ← add_assoc, this]
      cases lower <;> simp [sparseGet_cons]
  simpa [isTriangular, oneSparse] using key n 0

/-! ### The normal form -/

private theorem mul_toMatrix_apply {N : ℕ} {κ : Type*} (M : Matrix (Fin N) (Fin N) ℚ)
    (z : κ → Fin N → ℚ) (i : Fin N) (s : κ) :
    (M * (Pi.basisFun ℚ (Fin N)).toMatrix z) i s = (M *ᵥ z s) i := rfl

/-- **The normal form of a pencil of index at most one.** The columns of `U` are a basis of a
complement of `ker E` and a basis of `ker E`; those of `T'` are the images of the first under `E`
and of the second under `F`. -/
private theorem exists_normalForm {N : ℕ} {E F : Matrix (Fin N) (Fin N) ℚ}
    (h : ∀ ζ η, E *ᵥ ζ = 0 → F *ᵥ ζ = E *ᵥ η → ζ = 0) :
    ∃ (k r : ℕ) (_ : k + r = N) (T : Matrix (Fin k ⊕ Fin r) (Fin N) ℚ)
      (T' U : Matrix (Fin N) (Fin k ⊕ Fin r) ℚ) (U' : Matrix (Fin k ⊕ Fin r) (Fin N) ℚ)
      (A : Matrix (Fin k) (Fin k) ℚ) (K : Matrix (Fin r) (Fin k) ℚ),
      T' * T = 1 ∧ U * U' = 1 ∧ T * E * U = fromBlocks 1 0 0 0 ∧
        T * F * U = fromBlocks A 0 K 1 := by
  set W := LinearMap.ker E.mulVecLin with hW
  obtain ⟨C, hC⟩ := W.exists_isCompl
  set bC := Module.finBasis ℚ C
  set bW := Module.finBasis ℚ W
  set b := (bC.prod bW).map (Submodule.prodEquivOfIsCompl C W hC.symm) with hb
  have hinl : ∀ i, b (.inl i) = bC i := fun i => by simp [hb]
  have hinr : ∀ j, b (.inr j) = bW j := fun j => by simp [hb]
  have hE0 : ∀ j, E *ᵥ (bW j : Fin N → ℚ) = 0 := fun j => (bW j).2
  -- the images of the two bases are independent
  set y : Fin _ ⊕ Fin _ → Fin N → ℚ :=
    Sum.elim (fun i => E *ᵥ (bC i : Fin N → ℚ)) fun j => F *ᵥ (bW j : Fin N → ℚ) with hy
  have hli : LinearIndependent ℚ y := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    set u : C := ∑ i, g (.inl i) • bC i with hu
    set v : W := ∑ j, g (.inr j) • bW j with hv
    have h1 : E *ᵥ (u : Fin N → ℚ) + F *ᵥ (v : Fin N → ℚ) = 0 := by
      rw [← hg, Fintype.sum_sum_type]
      simp [hu, hv, hy, mulVec_sum, mulVec_smul]
    have hv0 : v = 0 := Subtype.ext <| h v (-u) v.2 (by
      rw [mulVec_neg]; exact (neg_eq_of_add_eq_zero_right h1).symm)
    have hu0 : u = 0 := by
      have : (u : Fin N → ℚ) ∈ W := by simpa [hv0, hW] using h1
      exact Subtype.ext (Submodule.disjoint_def.1 hC.disjoint _ this u.2)
    have h2 := Fintype.linearIndependent_iff.1 bC.linearIndependent _ hu0
    have h3 := Fintype.linearIndependent_iff.1 bW.linearIndependent _ hv0
    rintro (i | j)
    exacts [h2 i, h3 j]
  have hcard : Fintype.card (Fin (Module.finrank ℚ C) ⊕ Fin (Module.finrank ℚ W)) =
      Module.finrank ℚ (Fin N → ℚ) := (Module.finrank_eq_card_basis b).symm
  set b' := basisOfLinearIndependentOfCardEqFinrank' y hli hcard with hb'
  have hb'y : ⇑b' = y := coe_basisOfLinearIndependentOfCardEqFinrank' ..
  set e := Pi.basisFun ℚ (Fin N)
  have hTY := b'.toMatrix_mul_toMatrix_flip e
  refine ⟨_, _, by simpa using hcard, b'.toMatrix e, e.toMatrix b', e.toMatrix b, b.toMatrix e,
    (b'.toMatrix e * F * e.toMatrix b).toBlocks₁₁, (b'.toMatrix e * F * e.toMatrix b).toBlocks₂₁,
    e.toMatrix_mul_toMatrix_flip b', e.toMatrix_mul_toMatrix_flip b, ?_, ?_⟩
  · have : E * e.toMatrix b = e.toMatrix b' * fromBlocks 1 0 0 0 := by
      ext i (s | s)
      · rw [mul_toMatrix_apply, hinl, Matrix.mul_apply, Fintype.sum_sum_type]
        simp [Module.Basis.toMatrix_apply, hb'y, hy, e, Matrix.one_apply]
      · rw [mul_toMatrix_apply, hinr, hE0, Matrix.mul_apply, Fintype.sum_sum_type]
        simp
    rw [Matrix.mul_assoc, this, ← Matrix.mul_assoc, hTY, Matrix.one_mul]
  · have hinr' : ∀ s j, (b'.toMatrix e * F * e.toMatrix b) s (.inr j) =
        (1 : Matrix (Fin _ ⊕ Fin _) (Fin _ ⊕ Fin _) ℚ) s (.inr j) := fun s j => by
      rw [← hTY, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_toMatrix_apply, hinr]
      simp [Module.Basis.toMatrix_apply, hb'y, hy, e]
    ext (i | i) (j | j)
    · rfl
    · simp [hinr']
    · rfl
    · simp [hinr', Matrix.one_apply]

/-! ### Existence of certificates -/

section Exists

variable {N m : ℕ} {E F G : List (List (ℕ × ℚ))}

/-- **Every rational pencil of index at most one has an accepted decoupling.** The index condition
`h`: a vector of the kernel of `E` whose image under `F` lies in the range of `E` is `0`. -/
theorem SparseDecouplingCert.exists_check (hE : E.length ≤ N) (hF : F.length ≤ N)
    (h : ∀ ζ η, ofSparse N N E *ᵥ ζ = 0 → ofSparse N N F *ᵥ ζ = ofSparse N N E *ᵥ η → ζ = 0) :
    ∃ d : SparseDecouplingCert, d.check N E F = true := by
  obtain ⟨k, r, hN, T, T', U, U', A, K, hT, hU, hTEU, hTFU⟩ := exists_normalForm h
  set σ := blockEquiv hN
  obtain ⟨sT, lT, cT, mT⟩ := exists_sparse (T.submatrix σ id)
  obtain ⟨sT', lT', cT', mT'⟩ := exists_sparse (T'.submatrix id σ)
  obtain ⟨sU, lU, cU, mU⟩ := exists_sparse (U.submatrix id σ)
  obtain ⟨sU', lU', cU', mU'⟩ := exists_sparse (U'.submatrix σ id)
  obtain ⟨sK, lK, cK, mK⟩ := exists_sparse K
  obtain ⟨rA, hA, mA⟩ := exists_isShape_ofLists_eq A
  have hbar : ∀ X : List (List (ℕ × ℚ)), X.length ≤ N →
      fromBlocks (ofSparse k k (blk₁₁ k (sparseMul (sparseMul sT X) sU)))
        (ofSparse k r (blk₁₂ k (sparseMul (sparseMul sT X) sU)))
        (ofSparse r k (blk₂₁ k (sparseMul (sparseMul sT X) sU)))
        (ofSparse r r (blk₂₂ k (sparseMul (sparseMul sT X) sU))) =
      T * ofSparse N N X * U := fun X hX => by
    rw [← ofSparse_submatrix_blockEquiv hN, ofSparse_sparseMul _ _ lU.le,
      ofSparse_sparseMul _ _ hX, mT, mU]
    ext i j
    simp [Matrix.mul_apply, σ]
  have hlen : ∀ X, (sparseMul (sparseMul sT X) sU).length = N := fun X => by
    rw [length_sparseMul, length_sparseMul, lT]
  have hcol : ∀ X, ColsLt N (sparseMul (sparseMul sT X) sU) := fun X => cU.sparseMul _
  obtain ⟨hE₁₁, hE₁₂, hE₂₁, hE₂₂⟩ := fromBlocks_inj.1 ((hbar E hE).trans hTEU)
  obtain ⟨hF₁₁, hF₁₂, hF₂₁, hF₂₂⟩ := fromBlocks_inj.1 ((hbar F hF).trans hTFU)
  have hlo : ∀ X, (((sparseMul (sparseMul sT X) sU).take k).map (loCols k)).length ≤ k ∧
      (((sparseMul (sparseMul sT X) sU).take k).map (hiCols k)).length ≤ k ∧
      (((sparseMul (sparseMul sT X) sU).drop k).map (loCols k)).length ≤ r ∧
      (((sparseMul (sparseMul sT X) sU).drop k).map (hiCols k)).length ≤ r := fun X => by
    simp only [List.length_map, List.length_take, List.length_drop, hlen]
    omega
  have hlu : ∀ (n : ℕ) (X : List (List (ℕ × ℚ))), X.length ≤ n → ColsLt n X →
      ofSparse n n X = 1 → isLUOf n (oneSparse n) (oneSparse n) X = true := fun n X hl hc hX => by
    have h1 : (oneSparse n).length = n := by simp [oneSparse]
    simp only [isLUOf, isTriangular_oneSparse, Bool.true_and]
    refine eqSparse_of_ofSparse_eq (by rw [length_sparseMul, h1]) hl
      ((colsLt_oneSparse n).sparseMul _) hc ?_
    rw [ofSparse_sparseMul _ _ h1.le, ofSparse_oneSparse, Matrix.one_mul, hX]
  have lA : rA.length = k := by
    simp only [isShape, Bool.and_eq_true, beq_iff_eq] at hA
    exact hA.1
  have h1N : (oneSparse N).length ≤ N := by simp [oneSparse]
  refine ⟨⟨k, r, sT, sT', sU, sU', oneSparse k, oneSparse k, oneSparse r, oneSparse r, sK, rA⟩, ?_⟩
  simp only [SparseDecouplingCert.check, SparseDecouplingCert.bar, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq, and_assoc]
  refine ⟨hN, hE, hF, lT, lU, lU', lK, lA, ?_, ?_,
    isZeroSparse_of_ofSparse_eq (hlo E).2.1 (((hcol E).take k).map_hiCols hN.ge) hE₁₂,
    isZeroSparse_of_ofSparse_eq (hlo E).2.2.1 (colsLt_map_loCols k _) hE₂₁,
    isZeroSparse_of_ofSparse_eq (hlo E).2.2.2 (((hcol E).drop k).map_hiCols hN.ge) hE₂₂,
    hlu k _ (hlo E).1 (colsLt_map_loCols k _) hE₁₁,
    hlu r _ (hlo F).2.2.2 (((hcol F).drop k).map_hiCols hN.ge) hF₂₂, ?_, ?_⟩
  · refine eqSparse_of_ofSparse_eq (by rw [length_sparseMul, lT']) h1N (cT.sparseMul _)
      (colsLt_oneSparse N) ?_
    rw [ofSparse_sparseMul _ _ lT.le, mT, mT', ofSparse_oneSparse, submatrix_mul_equiv, hT,
      submatrix_id_id]
  · refine eqSparse_of_ofSparse_eq (by rw [length_sparseMul, lU]) h1N (cU'.sparseMul _)
      (colsLt_oneSparse N) ?_
    rw [ofSparse_sparseMul _ _ lU'.le, mU, mU', ofSparse_oneSparse, submatrix_mul_equiv, hU,
      submatrix_id_id]
  · refine eqSparse_of_ofSparse_eq (by rw [length_sparseMul]; exact (hlo F).2.2.2) (hlo F).2.2.1
      (cK.sparseMul _) (colsLt_map_loCols k _) ?_
    rw [ofSparse_sparseMul _ _ lK.le, hF₂₂, Matrix.one_mul, mK]
    exact hF₂₁.symm
  · refine eqSparse_of_ofSparse_eq (m := k) (n := k) (by rw [length_sparseMul]; exact (hlo E).1)
      (by rw [length_subSparse, length_sparseMul]; exact max_le (hlo F).1 (hlo F).2.1)
      ((colsLt_sparseOfRows hA).sparseMul _)
      ((colsLt_map_loCols k _).subSparse (cK.sparseMul _)) ?_
    rw [ofSparse_sparseMul _ _ (by rw [length_sparseOfRows, lA]), hE₁₁, ofSparse_sparseOfRows, mA,
      ofSparse_subSparse, hF₁₁, ofSparse_sparseMul _ _ lK.le, hF₁₂, Matrix.zero_mul, sub_zero,
      Matrix.one_mul]

/-- **Every accepted decoupling has accepted input maps**, for an input matrix `G` with at most `N`
rows and with no values outside its `m` columns. -/
theorem SparseRealizationCert.exists_check {d : SparseDecouplingCert} (hd : d.check N E F = true)
    (hG : G.length ≤ N) (hGc : ColsLt m G) : ∃ e : SparseRealizationCert,
      e.check d N E F G = true := by
  simp only [SparseDecouplingCert.check, Bool.and_eq_true, beq_iff_eq, and_assoc] at hd
  obtain ⟨hN, -, -, lT, -, -, -, -, -, -, -, -, -, hLE, hLF, -⟩ := hd
  have hinv : ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℚ} (Y : Matrix (Fin n) (Fin m) ℚ),
      M.det ≠ 0 → M * (M⁻¹ * Y) = Y := fun Y hM => by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), Matrix.one_mul]
  obtain ⟨W, lW, cW, mW⟩ := exists_sparse ((ofSparse d.r d.r (blk₂₂ d.k (d.bar F)))⁻¹ *
    ofSparse d.r m (sparseMul (d.T.drop d.k) G))
  obtain ⟨B, lB, cB, mB⟩ := exists_sparse ((ofSparse d.k d.k (blk₁₁ d.k (d.bar E)))⁻¹ *
    ofSparse d.k m (subSparse (sparseMul (d.T.take d.k) G)
      (sparseMul (blk₁₂ d.k (d.bar F)) W)))
  have hlb : ∀ X, (d.bar X).length = N := fun X => by
    rw [length_sparseMul, length_sparseMul, lT]
  refine ⟨⟨W, B⟩, ?_⟩
  simp only [SparseRealizationCert.check, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, and_assoc]
  refine ⟨hG, lW, lB, ?_, ?_⟩
  · refine eqSparse_of_ofSparse_eq (m := d.r) (n := m) ?_ ?_ (cW.sparseMul _) (hGc.sparseMul _) ?_
    · simp only [length_sparseMul, blk₂₂, List.length_map, List.length_drop, hlb]
      omega
    · simp only [length_sparseMul, List.length_drop, lT]
      omega
    · rw [ofSparse_sparseMul _ _ lW.le, mW, hinv _ (det_ne_zero_of_isLUOf hLF)]
  · refine eqSparse_of_ofSparse_eq (m := d.k) (n := m) ?_ ?_ (cB.sparseMul _)
      ((hGc.sparseMul _).subSparse (cW.sparseMul _)) ?_
    · simp only [length_sparseMul, blk₁₁, List.length_map, List.length_take, hlb]
      omega
    · simp only [length_subSparse, length_sparseMul, blk₁₂, List.length_map, List.length_take, hlb,
        lT]
      omega
    · rw [ofSparse_sparseMul _ _ lB.le, mB, hinv _ (det_ne_zero_of_isLUOf hLE)]

end Exists

end Cslib.LinearAlgebra
