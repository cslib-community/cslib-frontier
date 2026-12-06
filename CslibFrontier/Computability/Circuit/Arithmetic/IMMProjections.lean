/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.Projection
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial
public import Mathlib.LinearAlgebra.Matrix.Permanent
import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Projection
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import Mathlib.GroupTheory.Perm.Fin

/-!
# Characteristic-free projections of `IMM`, the determinant, and the permanent

This module provides four algebraic projection bridges that work over every commutative ring or
semiring `K` (in particular over fields of every positive characteristic `p > 0`, including `p = 2`
and odd primes, as well as characteristic `0`):

1. **Branching programs as permanents
   (`Matrix.eq_permanent_submatrix_add_one_of_eq_single_add_vecMul`,
   `Cslib.Circuits.Arithmetic.IsSubstABP.isProjection_permanent`)**: the permanent analogue of
   `Matrix.eq_det_submatrix_sub_one_of_eq_single_add_vecMul`. For any strictly upper-triangular
   matrix `N` on `Fin (m + 1)` with path-sum vector `q = Pi.single 0 1 + q ᵥ* N`, the last entry
   `q (Fin.last m)` equals the permanent of the upper-Hessenberg matrix
   `(N + 1).submatrix Fin.castSucc Fin.succ`, with `1`s on the subdiagonal and no sign factors.
2. **Identity-matrix `0/1` truncation of `IMM` (`Cslib.Circuits.Arithmetic.immTruncSubst`,
   `Cslib.Circuits.Arithmetic.projection_immTruncSubst`,
   `Cslib.Circuits.Arithmetic.isProjection_imm_of_le`)**: for any `d' ≤ d`, setting the trailing
   `d - d'` generic `n × n` matrices to the identity matrix `I_n` projects `IMM_{n,d}` onto
   `IMM_{n,d'}`.
3. **Layered ABP realization of `IMM_{n,d}` (`Cslib.Circuits.Arithmetic.isSubstABP_imm`,
   `Cslib.Circuits.Arithmetic.isProjection_imm_det`,
   `Cslib.Circuits.Arithmetic.isProjection_imm_permanent`)**: for `1 ≤ d` and `[NeZero n]`,
   `IMM_{n,d}` is computed by a specialization branching program on `(d - 1) * n + 2` vertices and
   is therefore a projection of both `(genericMatrix K ((d - 1) * n + 1)).det` and
   `(genericMatrix K ((d - 1) * n + 1)).permanent`.
4. **Formula projection pullback (`Cslib.Circuits.Arithmetic.SPFormula.exists_of_isProjection`)**:
   any projection `Q` of a polynomial computed by `F : SPFormula K N` is computed by a formula of
   no larger `nodeCount` and no larger `productDepth`.

## Main definitions

* `Cslib.Circuits.Arithmetic.immTruncSubst`: the `0/1` substitution sending the last `d - d'`
  matrices of `IMM_{n,d}` to the identity matrix.

## Main results

* `Matrix.eq_permanent_submatrix_add_one_of_eq_single_add_vecMul`: path-sum value of an acyclic
  branching program as a permanent over any commutative semiring.
* `Cslib.Circuits.Arithmetic.IsSubstABP.isProjection_permanent`: specialization branching programs
  give projections of the generic permanent in every characteristic (including `2`).
* `Cslib.Circuits.Arithmetic.projection_immTruncSubst`,
  `Cslib.Circuits.Arithmetic.isProjection_imm_of_le`: `0/1` truncation of `IMM_{n,d}` to
  `IMM_{n,d'}`.
* `Cslib.Circuits.Arithmetic.isSubstABP_imm`,
  `Cslib.Circuits.Arithmetic.isProjection_imm_det`,
  `Cslib.Circuits.Arithmetic.isProjection_imm_permanent`: `IMM_{n,d}` as a projection of the
  `((d - 1) * n + 1) × ((d - 1) * n + 1)` generic determinant and permanent.
* `Cslib.Circuits.Arithmetic.SPFormula.exists_of_isProjection`: projection pullback for
  `SPFormula` preserving `nodeCount` and `productDepth`.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021]
* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
-/

public section

open MvPolynomial
open scoped Matrix

/-! ### Branching programs as permanents -/

namespace Matrix

variable {R : Type*} [CommSemiring R]

/-- Laplace expansion of the permanent of an `(n + 1) × (n + 1)` matrix along its last column. -/
private theorem permanent_succ_column_last {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent =
      ∑ i : Fin (n + 1), A i (Fin.last n) * (A.submatrix i.succAbove Fin.castSucc).permanent := by
  have hrev : A.permanent = (A.submatrix Fin.revPerm Fin.revPerm).permanent :=
    (permanent_submatrix_equiv Fin.revPerm A).symm
  rw [hrev, permanent_succ_column_zero]
  refine (Equiv.sum_comp Fin.revPerm fun i : Fin (n + 1) =>
      A (Fin.revPerm i) (Fin.revPerm 0) *
        ((A.submatrix Fin.revPerm Fin.revPerm).submatrix i.succAbove Fin.succ).permanent).symm.trans
    (Finset.sum_congr rfl fun i _ => ?_)
  have hcol : Fin.revPerm (0 : Fin (n + 1)) = Fin.last n := Fin.ext (by simp [Fin.revPerm])
  have hsub : ((A.submatrix Fin.revPerm Fin.revPerm).submatrix
      (Fin.revPerm i).succAbove Fin.succ).permanent =
      (A.submatrix i.succAbove Fin.castSucc).permanent := by
    have heq : (A.submatrix Fin.revPerm Fin.revPerm).submatrix (Fin.revPerm i).succAbove Fin.succ =
        (A.submatrix i.succAbove Fin.castSucc).submatrix Fin.revPerm Fin.revPerm := by
      ext r c
      simp only [submatrix_apply, Fin.revPerm_apply]
      congr 1
      · rw [Fin.rev_succAbove, Fin.rev_rev]
      · exact Fin.rev_succ c
    rw [heq, permanent_submatrix_equiv]
  rw [hcol, hsub, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_rev]

/-- Laplace expansion of the permanent of an `(n + 1) × (n + 1)` matrix along its last row. -/
private theorem permanent_succ_row_last {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent =
      ∑ j : Fin (n + 1), A (Fin.last n) j * (A.submatrix Fin.castSucc j.succAbove).permanent := by
  rw [← permanent_transpose A, permanent_succ_column_last]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← permanent_transpose]
  simp only [transpose_apply, transpose_submatrix, transpose_transpose]

/-- Restricting a strictly upper-triangular path-sum recurrence by dropping the last vertex. -/
private theorem castSucc_eq_single_add_vecMul {m : ℕ}
    (N : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (hN : ∀ i j, j ≤ i → N i j = 0)
    {q : Fin (m + 2) → R} (hq : q = Pi.single 0 1 + q ᵥ* N) :
    (q ∘ Fin.castSucc) =
      Pi.single 0 1 + (q ∘ Fin.castSucc) ᵥ* N.submatrix Fin.castSucc Fin.castSucc := by
  funext x
  have hx := congrFun hq x.castSucc
  simp only [Function.comp_apply, Pi.add_apply] at hx ⊢
  rw [hx]
  congr 1
  · simp only [Pi.single_apply, Fin.castSucc_eq_zero_iff]
  · rw [Matrix.vecMul, Matrix.vecMul, dotProduct, dotProduct, Fin.sum_univ_castSucc,
      hN (Fin.last (m + 1)) x.castSucc (Fin.le_last _), mul_zero, add_zero]
    rfl

/-- Restricting a strictly upper-triangular path-sum recurrence to any leading prefix
`Fin (k + 1)`. -/
private theorem prefix_eq_single_add_vecMul {m k : ℕ} (hk : k ≤ m)
    (N : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hN : ∀ i j, j ≤ i → N i j = 0)
    {q : Fin (m + 1) → R} (hq : q = Pi.single 0 1 + q ᵥ* N) :
    (q ∘ Fin.castLE (Nat.succ_le_succ hk)) =
      Pi.single 0 1 + (q ∘ Fin.castLE (Nat.succ_le_succ hk)) ᵥ*
        N.submatrix (Fin.castLE (Nat.succ_le_succ hk)) (Fin.castLE (Nat.succ_le_succ hk)) := by
  induction m, hk using Nat.le_induction with
  | base => exact hq
  | succ m hk ih =>
    have h1 := castSucc_eq_single_add_vecMul N hN hq
    exact ih (N.submatrix Fin.castSucc Fin.castSucc) (fun a b hba => hN _ _ hba) h1

/-- Deleting row `i` and the last column from the upper-Hessenberg matrix
`(N + 1).submatrix Fin.castSucc Fin.succ` leaves the same permanent as the leading `i × i`
upper-Hessenberg block. -/
private theorem permanent_hessenberg_minor :
    ∀ {m : ℕ} (N : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (_hN : ∀ a b, b ≤ a → N a b = 0)
      (i : Fin (m + 1)),
      (((N + 1).submatrix Fin.castSucc Fin.succ).submatrix i.succAbove Fin.castSucc).permanent =
        ((N.submatrix (Fin.castLE (by omega : i.val + 1 ≤ m + 2))
          (Fin.castLE (by omega : i.val + 1 ≤ m + 2)) + 1).submatrix
          Fin.castSucc Fin.succ).permanent
  | m, N, hN, i => by
    refine i.lastCases ?_ (fun j => ?_)
    · congr 1
      ext r c
      simp only [submatrix_apply, Fin.succAbove_last]
      rw [Matrix.add_apply, Matrix.add_apply, submatrix_apply]
      congr 1
      simp only [Matrix.one_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    · cases m with
      | zero => exact j.elim0
      | succ m' =>
        set M : Matrix (Fin (m' + 1)) (Fin (m' + 1)) R :=
          ((N + 1).submatrix Fin.castSucc Fin.succ).submatrix j.castSucc.succAbove Fin.castSucc
        have hlast_row : ∀ c : Fin (m' + 1),
            M (Fin.last m') c = if c = Fin.last m' then 1 else 0 := by
          intro c
          have hsr : j.castSucc.succAbove (Fin.last m') = Fin.last (m' + 1) := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (by simp; omega))]
            exact Fin.ext (by simp)
          simp only [M, submatrix_apply, hsr]
          rw [Matrix.add_apply]
          by_cases hc : c = Fin.last m'
          · subst hc
            have heq : (Fin.last (m' + 1)).castSucc = (Fin.last m').castSucc.succ :=
              Fin.ext (by simp)
            rw [heq, hN _ _ le_rfl, Matrix.one_apply_eq, zero_add, ite_eq_left rfl]
          · have hlt : (c.castSucc.succ : Fin (m' + 3)) < (Fin.last (m' + 1)).castSucc := by
              change c.val + 1 < m' + 1
              have := c.isLt
              have hne : c.val ≠ m' := fun h => hc (Fin.ext h)
              omega
            rw [hN _ _ hlt.le, Matrix.one_apply_ne (ne_of_gt hlt), add_zero, ite_eq_right hc]
        rw [permanent_succ_row_last M, Finset.sum_eq_single (Fin.last m')]
        · rw [hlast_row (Fin.last m'), ite_eq_left rfl, one_mul, Fin.succAbove_last]
          have hsub : M.submatrix Fin.castSucc Fin.castSucc =
              (((N.submatrix Fin.castSucc Fin.castSucc) + 1).submatrix
                Fin.castSucc Fin.succ).submatrix j.succAbove Fin.castSucc := by
            ext r c
            have hsr : j.castSucc.succAbove r.castSucc = (j.succAbove r).castSucc := by
              refine Fin.ext ?_
              simp only [Fin.succAbove, Fin.val_castSucc, Fin.lt_def]
              split_ifs <;> simp
            simp only [M, submatrix_apply, hsr]
            rw [Matrix.add_apply, Matrix.add_apply, submatrix_apply]
            congr 1
            simp only [Matrix.one_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
          rw [hsub]
          exact permanent_hessenberg_minor (N.submatrix Fin.castSucc Fin.castSucc)
            (fun a b hba => hN _ _ hba) j
        · intro c _ hc
          rw [hlast_row c, ite_eq_right hc, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h

/-- **Branching programs as permanents.** Let `N` be a strictly upper-triangular matrix on
`Fin (m + 1)` over any commutative semiring `R`, with path-sum vector `q = Pi.single 0 1 + q ᵥ* N`.
Then `q (Fin.last m)` equals the permanent of `(N + 1).submatrix Fin.castSucc Fin.succ`. -/
theorem eq_permanent_submatrix_add_one_of_eq_single_add_vecMul :
    ∀ {m : ℕ} (N : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (_hN : ∀ i j, j ≤ i → N i j = 0)
      {q : Fin (m + 1) → R} (_hq : q = Pi.single 0 1 + q ᵥ* N),
      q (Fin.last m) = ((N + 1).submatrix Fin.castSucc Fin.succ).permanent
  | 0, N, hN, q, hq => by
    have h0 : (q ᵥ* N) 0 = 0 := by
      rw [Matrix.vecMul, dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [hN i 0 (Fin.zero_le i), mul_zero]
    have hq0 : q 0 = 1 := by
      simpa only [Pi.add_apply, Pi.single_eq_same, h0, add_zero] using congrFun hq 0
    simpa only [Fin.last_zero, permanent_isEmpty] using hq0
  | m + 1, N, hN, q, hq => by
    have hlast_ne : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by simp [Fin.ext_iff]
    have hq_last : q (Fin.last (m + 1)) = (q ᵥ* N) (Fin.last (m + 1)) := by
      simpa only [Pi.add_apply, Pi.single_eq_of_ne hlast_ne, zero_add] using
        congrFun hq (Fin.last (m + 1))
    rw [hq_last, Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, hN _ _ le_rfl, mul_zero,
      add_zero, permanent_succ_column_last]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hA_last : ((N + 1).submatrix Fin.castSucc Fin.succ) i (Fin.last m) =
        N i.castSucc (Fin.last (m + 1)) := by
      have hne : i.castSucc ≠ (Fin.last m).succ := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at this
        omega
      change N i.castSucc (Fin.last m).succ +
          (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) R) i.castSucc (Fin.last m).succ =
        N i.castSucc (Fin.last (m + 1))
      rw [Matrix.one_apply_ne hne, add_zero]
      rfl
    have hrec := eq_permanent_submatrix_add_one_of_eq_single_add_vecMul
      (m := i.val)
      (N.submatrix (Fin.castLE (by omega : i.val + 1 ≤ m + 2))
        (Fin.castLE (by omega : i.val + 1 ≤ m + 2)))
      (fun a b hba => hN _ _ hba)
      (prefix_eq_single_add_vecMul (by omega : i.val ≤ m + 1) N hN hq)
    have hlast : Fin.castLE (by omega : i.val + 1 ≤ m + 2) (Fin.last i.val) = i.castSucc :=
      Fin.ext rfl
    rw [hA_last, mul_comm, ← hlast, ← Function.comp_apply (f := q), hrec,
      permanent_hessenberg_minor N hN i]

end Matrix

namespace Cslib.Circuits.Arithmetic

/-! ### Permanent projections from specialization branching programs -/

/-- A specialization branching program of size `k + 1` gives a projection of the
`(k + 1) × (k + 1)` generic permanent over every commutative ring `K` (including char `2`). -/
theorem IsSubstABP.isProjection_permanent {K : Type*} [CommRing K] {σ : Type*} {k : ℕ}
    {P : MvPolynomial σ K} (h : IsSubstABP k P) :
    IsProjection P (genericMatrix K (k + 1)).permanent := by
  obtain ⟨N, q, hM, hN, hq, rfl⟩ := isSubstABP_iff.mp h
  refine isProjection_permanent_iff_exists_isSubstMatrix.mpr
    ⟨(N + 1).submatrix Fin.castSucc Fin.succ, fun a b => ?_,
      (Matrix.eq_permanent_submatrix_add_one_of_eq_single_add_vecMul N hN hq).symm⟩
  simp only [Matrix.submatrix_apply, Matrix.add_apply]
  by_cases hab : a.castSucc = b.succ
  · rw [hN a.castSucc b.succ hab.symm.le, hab, Matrix.one_apply_eq, zero_add]
    exact .one
  · rw [Matrix.one_apply_ne hab, add_zero]
    exact hM a.castSucc b.succ

/-! ### `0/1` identity-matrix truncation of `IMM_{n,d}` -/

section Truncation

/-- The `0/1` substitution sending the first `d'` generic matrices of `IMM_{n,d}` to the variables
of `IMM_{n,d'}` and the trailing `d - d'` matrices to the identity matrix `I_n`. -/
@[expose] def immTruncSubst (K : Type*) [Zero K] [One K] (n d' d : ℕ) :
    Fin d × Fin n × Fin n → (Fin d' × Fin n × Fin n) ⊕ K
  | (i, a, c) =>
    if h : (i : ℕ) < d' then Sum.inl (⟨i, h⟩, a, c)
    else Sum.inr (if a = c then 1 else 0)

/-- Matrix-product identity for truncating a list of generic matrices padded by identities. -/
private theorem list_prod_ofFn_trunc {K : Type*} [CommSemiring K] {n d' d : ℕ} (hd : d' ≤ d) :
    (List.ofFn fun i : Fin d =>
        if h : (i : ℕ) < d' then immMatrix K n d' ⟨i, h⟩ else 1).prod =
      (List.ofFn (immMatrix K n d')).prod := by
  induction d, hd using Nat.le_induction with
  | base =>
    congr 1
    exact congrArg List.ofFn (funext fun i => dite_eq_left i.isLt)
  | succ d hd ih =>
    rw [List.ofFn_succ', List.prod_concat, dite_eq_right (by simp; omega), mul_one]
    exact ih

/-- **Identity-matrix `0/1` truncation of `IMM`.** Over any commutative semiring `K`, setting the
last `d - d'` matrices of `IMM_{n,d}` to `I_n` yields `IMM_{n,d'}`. -/
theorem projection_immTruncSubst {K : Type*} [CommSemiring K] {n d' d : ℕ} [NeZero n]
    (hd : d' ≤ d) :
    projection (immTruncSubst K n d' d) (imm K n d) = imm K n d' := by
  change ((projection (immTruncSubst K n d' d)).mapMatrix (List.ofFn (immMatrix K n d)).prod) 0 0 =
    (List.ofFn (immMatrix K n d')).prod 0 0
  rw [map_list_prod, List.map_ofFn]
  have hmat : ((projection (immTruncSubst K n d' d)).mapMatrix ∘ immMatrix K n d) =
      fun i : Fin d => if h : (i : ℕ) < d' then immMatrix K n d' ⟨i, h⟩ else 1 := by
    funext i
    refine Matrix.ext fun a c => ?_
    simp only [Function.comp_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, immMatrix,
      Matrix.of_apply, projection_X, immTruncSubst]
    split_ifs with h hac
    · rfl
    · subst hac
      rw [Matrix.one_apply_eq, Sum.elim_inr, map_one]
    · rw [Matrix.one_apply_ne hac, Sum.elim_inr, map_zero]
  rw [hmat, list_prod_ofFn_trunc hd]

/-- For `d' ≤ d`, `IMM_{n,d'}` is a `0/1` projection of `IMM_{n,d}` over any commutative
semiring `K`. -/
theorem isProjection_imm_of_le {K : Type*} [CommSemiring K] {n d' d : ℕ} [NeZero n] (hd : d' ≤ d) :
    IsProjection (imm K n d') (imm K n d) :=
  ⟨immTruncSubst K n d' d, projection_immTruncSubst hd⟩

end Truncation

/-! ### Layered specialization branching program for `IMM_{n,d}` -/

section IMMABP

variable {K : Type*} [CommRing K]

/-- Prefix matrix product of the first `L` generic matrices of `IMM_{n, d' + 1}`, padded with
identity matrices for indices `≥ d' + 1`. -/
private noncomputable def immPrefixProd (n d' L : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (d' + 1) × Fin n × Fin n) K) :=
  (List.ofFn fun j : Fin L =>
    if h : j.val < d' + 1 then immMatrix K n (d' + 1) ⟨j.val, h⟩ else 1).prod

private theorem immPrefixProd_one {n d' : ℕ} :
    immPrefixProd (K := K) n d' 1 = immMatrix K n (d' + 1) ⟨0, Nat.succ_pos d'⟩ := by
  simp [immPrefixProd]

private theorem immPrefixProd_succ {n d' L : ℕ} (hL : L < d' + 1) :
    immPrefixProd (K := K) n d' (L + 1) =
      immPrefixProd (K := K) n d' L * immMatrix K n (d' + 1) ⟨L, hL⟩ := by
  simp only [immPrefixProd, List.ofFn_succ', List.prod_concat, Fin.val_last, dite_eq_left hL]
  rfl

private theorem immPrefixProd_full {n d' : ℕ} [NeZero n] :
    immPrefixProd (K := K) n d' (d' + 1) 0 0 = imm K n (d' + 1) := by
  have h : (List.ofFn fun j : Fin (d' + 1) =>
      if h : j.val < d' + 1 then immMatrix K n (d' + 1) ⟨j.val, h⟩ else 1) =
      List.ofFn (immMatrix K n (d' + 1)) :=
    congrArg List.ofFn (funext fun j => dite_eq_left j.isLt)
  rw [immPrefixProd, h, imm]

/-- Structured vertices of the layered branching program for `IMM_{n, d' + 2}`: source,
`d' + 1` intermediate layers of width `n`, and sink. -/
private abbrev IMMVertex (n d' : ℕ) := Fin 1 ⊕ (Fin (d' + 1) × Fin n) ⊕ Fin 1

/-- Topological numbering of `IMMVertex n d'` into `Fin ((d' + 1) * n + 2)` sending source to `0`,
layer `(l, u)` to `1 + (u + n * l)`, and sink to `Fin.last ((d' + 1) * n + 1)`. -/
private def immVertexEquiv (n d' : ℕ) : IMMVertex n d' ≃ Fin ((d' + 1) * n + 2) :=
  ((Equiv.refl (Fin 1)).sumCongr (finProdFinEquiv.sumCongr (Equiv.refl (Fin 1)))).trans <|
    (Equiv.sumCongr (Equiv.refl (Fin 1)) finSumFinEquiv).trans <|
      finSumFinEquiv.trans (finCongr (by omega))

/-- Adjacency matrix of the layered specialization branching program for `IMM_{n, d' + 2}`. -/
private noncomputable def immVertexMat (K : Type*) [CommRing K] (n d' : ℕ) [NeZero n] :
    Matrix (IMMVertex n d') (IMMVertex n d') (MvPolynomial (Fin (d' + 2) × Fin n × Fin n) K) :=
  Matrix.of fun x y => match x, y with
    | .inl _, .inr (.inl (l, v)) =>
      if l.val = 0 then X (⟨0, Nat.succ_pos _⟩, (0 : Fin n), v) else 0
    | .inr (.inl (l₁, u)), .inr (.inl (l₂, v)) =>
      if l₁.val + 1 = l₂.val then X (⟨l₂.val, by omega⟩, u, v) else 0
    | .inr (.inl (l, u)), .inr (.inr _) =>
      if l.val = d' then X (Fin.last (d' + 1), u, (0 : Fin n)) else 0
    | _, _ => 0

/-- Path-sum vector of the layered branching program for `IMM_{n, d' + 2}`. -/
private noncomputable def immVertexPath (K : Type*) [CommRing K] (n d' : ℕ) [NeZero n] :
    IMMVertex n d' → MvPolynomial (Fin (d' + 2) × Fin n × Fin n) K
  | .inl _ => 1
  | .inr (.inl (l, v)) => immPrefixProd (K := K) n (d' + 1) (l.val + 1) 0 v
  | .inr (.inr _) => imm K n (d' + 2)

private theorem isSubstMatrix_immVertexMat (n d' : ℕ) [NeZero n] :
    IsSubstMatrix (immVertexMat K n d') := by
  rintro (i | ⟨l₁, u⟩ | i) (j | ⟨l₂, v⟩ | j) <;>
    simp only [immVertexMat, Matrix.of_apply] <;>
    (try split_ifs) <;> first | exact .X _ | exact .zero

private theorem immVertexMat_eq_zero_of_le (n d' : ℕ) [NeZero n]
    (x y : IMMVertex n d') (hyx : immVertexEquiv n d' y ≤ immVertexEquiv n d' x) :
    immVertexMat K n d' x y = 0 := by
  have hle : (immVertexEquiv n d' y).val ≤ (immVertexEquiv n d' x).val := hyx
  rcases x with i | ⟨l₁, u⟩ | i <;> rcases y with j | ⟨l₂, v⟩ | j <;>
    simp only [immVertexMat, Matrix.of_apply]
  · rw [ite_eq_right]
    intro _
    simp only [immVertexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply,
      Sum.map_inl, Sum.map_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_eq_zero] at hle
    omega
  · rw [ite_eq_right]
    intro hstep
    simp only [immVertexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
      Sum.map_inr, Sum.map_inl, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, finProdFinEquiv,
      Equiv.coe_fn_mk] at hle
    have h1 : u.val + n * l₁.val < n * l₂.val := by
      have : n * l₂.val = n * l₁.val + n := by rw [← hstep, Nat.mul_succ]
      omega
    omega
  · rw [ite_eq_right]
    intro _
    simp only [immVertexEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply,
      Sum.map_inr, Sum.map_inl, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd] at hle
    have hlt := (finProdFinEquiv (l₁, u)).isLt
    omega

private theorem immVertexPath_eq (n d' : ℕ) [NeZero n] :
    immVertexPath K n d' =
      Pi.single (.inl 0) 1 + immVertexPath K n d' ᵥ* immVertexMat K n d' := by
  funext y
  simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_one]
  rcases y with i | ⟨l, v⟩ | i
  · rw [Fin.eq_zero i, Pi.single_eq_same]
    simp [immVertexPath, immVertexMat]
  · rw [Pi.single_eq_of_ne (by simp), zero_add]
    by_cases hl : l.val = 0
    · simp only [immVertexPath, immVertexMat, Matrix.of_apply, hl, one_mul,
        mul_zero, Finset.sum_const_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, zero_add, immPrefixProd_one, immMatrix]
    · have hsum : ∑ l₁ : Fin (d' + 1), ∑ u : Fin n,
          immPrefixProd (K := K) n (d' + 1) (l₁.val + 1) 0 u *
            (if l₁.val + 1 = l.val then X (⟨l.val, by omega⟩, u, v) else 0) =
          ∑ u : Fin n, immPrefixProd (K := K) n (d' + 1) l.val 0 u *
            X (⟨l.val, by omega⟩, u, v) := by
        rw [Finset.sum_eq_single ⟨l.val - 1, by omega⟩]
        · have hsub : l.val - 1 + 1 = l.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hl)
          simp only [hsub, ite_true]
        · intro l₁ _ hne
          have hne' : l₁.val + 1 ≠ l.val := fun h =>
            hne (Fin.ext (by change l₁.val = l.val - 1; omega))
          simp [hne']
        · intro h
          exact absurd (Finset.mem_univ _) h
      simp only [immVertexPath, immVertexMat, Matrix.of_apply, hl, ite_false, mul_zero, zero_add,
        add_zero, hsum]
      rw [immPrefixProd_succ (by omega : l.val < d' + 1 + 1), Matrix.mul_apply]
      rfl
  · rw [Pi.single_eq_of_ne (by simp), zero_add]
    have hsum : ∑ l : Fin (d' + 1), ∑ u : Fin n,
        immPrefixProd (K := K) n (d' + 1) (l.val + 1) 0 u *
          (if l.val = d' then X (Fin.last (d' + 1), u, (0 : Fin n)) else 0) =
        ∑ u : Fin n, immPrefixProd (K := K) n (d' + 1) (d' + 1) 0 u *
          X (Fin.last (d' + 1), u, (0 : Fin n)) := by
      rw [Finset.sum_eq_single (Fin.last d')]
      · simp
      · intro l _ hne
        have hne' : l.val ≠ d' := fun h => hne (Fin.ext h)
        simp [hne']
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [immVertexPath, immVertexMat, Matrix.of_apply, mul_zero, zero_add, add_zero, hsum]
    rw [← immPrefixProd_full (K := K) (n := n) (d' := d' + 1),
      immPrefixProd_succ (Nat.lt_succ_self (d' + 1)), Matrix.mul_apply]
    rfl

private theorem isSubstABP_imm_succ (n d' : ℕ) [NeZero n] :
    IsSubstABP (d' * n) (imm K n (d' + 1)) := by
  cases d' with
  | zero =>
    have himm1 : imm K n 1 = X (0, (0 : Fin n), (0 : Fin n)) := by simp [imm, immMatrix]
    rw [Nat.zero_mul, himm1]
    exact IsSubstABP.of_isSubstEntry (.X _)
  | succ d' =>
    let e := immVertexEquiv n d'
    have he0 : e (.inl 0) = 0 := Fin.ext (by simp [e, immVertexEquiv])
    have heLast : e (.inr (.inr 0)) = Fin.last ((d' + 1) * n + 1) :=
      Fin.ext (by simp [e, immVertexEquiv])
    refine isSubstABP_iff.mpr
      ⟨(immVertexMat K n d').submatrix e.symm e.symm, immVertexPath K n d' ∘ e.symm,
        fun a b => isSubstMatrix_immVertexMat n d' (e.symm a) (e.symm b),
        fun a b hab => immVertexMat_eq_zero_of_le n d' (e.symm a) (e.symm b)
          (by simpa only [e, Equiv.apply_symm_apply] using hab),
        ?_, ?_⟩
    · funext y
      have hy := congrFun (immVertexPath_eq (K := K) n d') (e.symm y)
      simp only [Function.comp_apply, Pi.add_apply, Matrix.vecMul, dotProduct,
        Matrix.submatrix_apply] at hy ⊢
      rw [hy]
      congr 1
      · simp only [Pi.single_apply, ← he0, e.symm_apply_eq]
      · exact (e.symm.sum_comp fun x =>
          immVertexPath K n d' x * immVertexMat K n d' x (e.symm y)).symm
    · simp only [Function.comp_apply, ← heLast, Equiv.symm_apply_apply, immVertexPath]

/-- For `1 ≤ d` and `[NeZero n]`, `IMM_{n,d}` is computed by a specialization branching program of
size `(d - 1) * n + 1` over every commutative ring `K`. -/
theorem isSubstABP_imm {n d : ℕ} [NeZero n] (hd : 1 ≤ d) :
    IsSubstABP ((d - 1) * n) (imm K n d) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  simpa only [Nat.add_sub_cancel] using isSubstABP_imm_succ (K := K) n d'

/-- **`IMM_{n,d}` is a projection of the `((d - 1) * n + 1) × ((d - 1) * n + 1)` generic
determinant** over every commutative ring `K` (all characteristics `p ≥ 0`). -/
theorem isProjection_imm_det {n d : ℕ} [NeZero n] (hd : 1 ≤ d) :
    IsProjection (imm K n d) (genericMatrix K ((d - 1) * n + 1)).det :=
  (isSubstABP_imm (K := K) hd).isProjection_det

/-- **`IMM_{n,d}` is a projection of the `((d - 1) * n + 1) × ((d - 1) * n + 1)` generic
permanent** over every commutative ring `K` (all characteristics `p ≥ 0`, including `2`). -/
theorem isProjection_imm_permanent {n d : ℕ} [NeZero n] (hd : 1 ≤ d) :
    IsProjection (imm K n d) (genericMatrix K ((d - 1) * n + 1)).permanent :=
  (isSubstABP_imm (K := K) hd).isProjection_permanent

end IMMABP

/-! ### Projection pullback for `SPFormula` -/

namespace SPFormula

/-- **Projection pullback for unbounded fan-in formulas.** If `Q` is a projection of
`rename e F.polynomial` (for a renaming `e : Fin N → σ` and a bijection `f : Fin M ≃ τ`), then some
formula `G : SPFormula K M` computes `Q` under `f` with `G.nodeCount ≤ F.nodeCount` and
`G.productDepth ≤ F.productDepth`. -/
theorem exists_of_isProjection {K : Type*} [CommSemiring K] {σ τ : Type*} {N M : ℕ}
    (e : Fin N → σ) (f : Fin M ≃ τ) {F : SPFormula K N} {Q : MvPolynomial τ K}
    (hQ : IsProjection Q (rename e F.polynomial)) :
    ∃ G : SPFormula K M, rename f G.polynomial = Q ∧
      G.nodeCount ≤ F.nodeCount ∧ G.productDepth ≤ F.productDepth := by
  obtain ⟨ρ, hρ⟩ := hQ
  let ρ' : Fin N → Fin M ⊕ K := fun v => (ρ (e v)).map f.symm id
  refine ⟨substFormula (constInput ρ') F, ?_, ?_, ?_⟩
  · rw [polynomial_substFormula, ← hρ]
    change ((rename f).comp (aeval fun i => (constInput ρ' i).polynomial)) F.polynomial =
      ((projection ρ).comp (rename e)) F.polynomial
    congr 1
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, aeval_X, polynomial_constInput, rename_X, projection_X, ρ']
    cases ρ (e v) with
    | inl t => simp [rename_X]
    | inr a => simp
  · simpa only [mul_one] using
      nodeCount_substFormula_le (S := 1) (fun v => (nodeCount_constInput ρ' v).le) le_rfl F
  · simpa only [add_zero] using
      productDepth_substFormula_le (B := 0) (fun v => (productDepth_constInput ρ' v).le) F

end SPFormula

end Cslib.Circuits.Arithmetic
