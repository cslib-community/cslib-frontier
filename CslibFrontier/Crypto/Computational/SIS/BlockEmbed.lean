/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Module
public import CslibFrontier.Foundations.Algebra.Negacyclic.BlockEmbed

/-!
# Degree-to-Rank Block Embedding for Module-SIS and Ring-SIS

Applies the `Y = X^K` negacyclic block-matrix embedding from
`CslibFrontier.Foundations.Algebra.Negacyclic.BlockEmbed` to `ModuleSIS`
(`CslibFrontier.Crypto.Computational.SIS.Module`), complementing `expandModuleMatrix`
(Module-SIS `→` unstructured SIS):

Replacing each polynomial entry `A i j : Fin (K * d) → ZMod q` of an `m × k` degree-`K * d`
Module-SIS matrix `A` (in particular a `1 × k` Ring-SIS row) by its `K × K` `Y`-anticirculant
block `blockRotMatrix K d (A i j)` yields an `(m * K) × (k * K)` degree-`d` Module-SIS matrix
`blockExpandModuleMatrix A` over `ℤ_q[X] / (X^d + 1)`. Under residue-class splitting
`blockSplitPolyVec`, the Module-SIS linear map, injectivity on matrices, non-zeroness, `ℓ_∞`
bounds, and squared `ℓ₂` norms are preserved identically, giving exact two-way solution
equivalences `ModuleSIS.isSolution_blockExpandModuleMatrix_iff` and
`ModuleSIS.isResidueSolution_blockExpandModuleMatrix_iff`.

## Scope

This module provides deterministic algebraic instance/solution equivalences between degree-`K * d`
and rank-`K`-scaled degree-`d` Module-SIS instances (an intermediate algebraic building block under
#640). It does not prove an average-case computational reduction between uniform Module-SIS
distributions of different ranks (since `blockExpandModuleMatrix A` has structured `Y`-anticirculant
blocks rather than independent uniform entries).

## Main definitions

* `Cslib.Crypto.blockSplitPolyVec`, `Cslib.Crypto.blockUnsplitPolyVec`: residue-class splitting
  and recombination between `Fin k → Fin (K * d) → α` and `Fin (k * K) → Fin d → α`.
* `Cslib.Crypto.blockExpandModuleMatrix`: expands an `m × k` degree-`K * d` Module-SIS matrix into
  an `(m * K) × (k * K)` degree-`d` Module-SIS matrix via `Negacyclic.blockRotMatrix`.

## Main results

* `Cslib.Crypto.blockExpandModuleMatrix_injective`: a degree-`K * d` module matrix is determined by
  its block expansion.
* `Cslib.Crypto.blockExpandModuleMatrix_moduleSISMap`: `moduleSISMap` commutes with
  `blockExpandModuleMatrix` and `blockSplitPolyVec`.
* `Cslib.Crypto.blockExpandModuleMatrix_single_mul`: `1 × 1` block expansion is multiplicative on
  `negacyclicMul`.
* `Cslib.Crypto.sum_sq_blockSplitPolyVec`: exact squared `ℓ₂`-norm preservation under
  `blockSplitPolyVec`.
* `Cslib.Crypto.ModuleSIS.isSolution_blockExpandModuleMatrix_iff`,
  `Cslib.Crypto.ModuleSIS.isResidueSolution_blockExpandModuleMatrix_iff`: exact solution
  equivalences between `A` and `blockExpandModuleMatrix A`.
-/

public section

namespace Cslib.Crypto

open Cslib
open scoped _root_.Matrix

/-- Split a module vector `z : Fin k → Fin (K * d) → α` of `k` degree-`< K * d` polynomials into a
module vector `Fin (k * K) → Fin d → α` of `k * K` degree-`< d` polynomials via `Y = X^K`
residue-class splitting. -/
@[expose] def blockSplitPolyVec {k K d : ℕ} {α : Type*} (z : Fin k → Fin (K * d) → α) :
    Fin (k * K) → Fin d → α :=
  fun p =>
    (Negacyclic.blockSplit K d (z (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2).coeffs

/-- Inverse recombination from `Fin (k * K) → Fin d → α` back to `Fin k → Fin (K * d) → α`. -/
@[expose] def blockUnsplitPolyVec {k K d : ℕ} {α : Type*} (w : Fin (k * K) → Fin d → α) :
    Fin k → Fin (K * d) → α :=
  fun j => Negacyclic.blockUnsplit K d fun r => Negacyclic.ofCoeffs (w (finProdFinEquiv (j, r)))

@[simp] theorem blockSplitPolyVec_apply {k K d : ℕ} {α : Type*} (z : Fin k → Fin (K * d) → α)
    (j : Fin k) (r : Fin K) :
    blockSplitPolyVec z (finProdFinEquiv (j, r)) = (Negacyclic.blockSplit K d (z j) r).coeffs := by
  simp only [blockSplitPolyVec, Equiv.symm_apply_apply]

@[simp] theorem blockUnsplitPolyVec_blockSplitPolyVec {k K d : ℕ} {α : Type*}
    (z : Fin k → Fin (K * d) → α) :
    blockUnsplitPolyVec (blockSplitPolyVec z) = z := by
  funext j
  simp only [blockUnsplitPolyVec, blockSplitPolyVec_apply, Negacyclic.ofCoeffs_coeffs,
    Negacyclic.blockUnsplit_blockSplit]

@[simp] theorem blockSplitPolyVec_blockUnsplitPolyVec {k K d : ℕ} {α : Type*}
    (w : Fin (k * K) → Fin d → α) :
    blockSplitPolyVec (blockUnsplitPolyVec w) = w := by
  funext p
  obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [blockSplitPolyVec_apply, blockUnsplitPolyVec, Negacyclic.blockSplit_blockUnsplit,
    Negacyclic.coeffs_ofCoeffs]

/-- `blockSplitPolyVec` is injective. -/
theorem blockSplitPolyVec_injective {k K d : ℕ} {α : Type*} :
    Function.Injective (blockSplitPolyVec (k := k) (K := K) (d := d) (α := α)) :=
  Function.LeftInverse.injective blockUnsplitPolyVec_blockSplitPolyVec

/-- Splitting preserves equality with zero. -/
@[simp] theorem blockSplitPolyVec_eq_zero_iff {k K d : ℕ} {α : Type*} [Zero α]
    (z : Fin k → Fin (K * d) → α) :
    blockSplitPolyVec z = 0 ↔ z = 0 := by
  refine ⟨fun h => blockSplitPolyVec_injective ?_, fun h => ?_⟩
  · funext p q
    simpa only [blockSplitPolyVec, Pi.zero_apply, Negacyclic.blockSplit,
      Negacyclic.coeffs_ofCoeffs] using congrFun (congrFun h p) q
  · subst h
    funext p q
    rfl

/-- Splitting preserves non-zeroness. -/
theorem blockSplitPolyVec_ne_zero_iff {k K d : ℕ} {α : Type*} [Zero α]
    (z : Fin k → Fin (K * d) → α) :
    blockSplitPolyVec z ≠ 0 ↔ z ≠ 0 :=
  not_congr (blockSplitPolyVec_eq_zero_iff z)

/-- Exact squared `ℓ₂`-norm preservation under `blockSplitPolyVec`. -/
theorem sum_sq_blockSplitPolyVec {k K d : ℕ} (z : Fin k → Fin (K * d) → ℤ) :
    (∑ p : Fin (k * K), ∑ q : Fin d, blockSplitPolyVec z p q ^ 2) =
      ∑ j : Fin k, ∑ i : Fin (K * d), z j i ^ 2 := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blockSplitPolyVec_apply]
  exact Negacyclic.sum_blockSplit (fun x : ℤ => x ^ 2) (z j)

/-- Expand an `m × k` degree-`K * d` module matrix `A` over `ℤ_q[X] / (X^{K d} + 1)` into an
`(m * K) × (k * K)` degree-`d` module matrix over `ℤ_q[X] / (X^d + 1)` by replacing each entry
`A i j` with its `K × K` `Y`-anticirculant block `Negacyclic.blockRotMatrix K d (A i j)`. -/
@[expose] def blockExpandModuleMatrix {m k K d q : ℕ}
    (A : Matrix (Fin m) (Fin k) (Fin (K * d) → ZMod q)) :
    Matrix (Fin (m * K)) (Fin (k * K)) (Fin d → ZMod q) :=
  Matrix.of fun p c =>
    (Negacyclic.blockRotMatrix K d (A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm c).1)
      (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm c).2).coeffs

@[simp] theorem blockExpandModuleMatrix_apply {m k K d q : ℕ}
    (A : Matrix (Fin m) (Fin k) (Fin (K * d) → ZMod q))
    (i : Fin m) (t : Fin K) (j : Fin k) (s : Fin K) :
    blockExpandModuleMatrix A (finProdFinEquiv (i, t)) (finProdFinEquiv (j, s)) =
      (Negacyclic.blockRotMatrix K d (A i j) t s).coeffs := by
  simp only [blockExpandModuleMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

/-- A degree-`K * d` module matrix is determined by its block expansion: column `0` of each
`K × K` block recovers `blockSplit K d (A i j)`. -/
theorem blockExpandModuleMatrix_injective {m k K d q : ℕ} :
    Function.Injective
      (blockExpandModuleMatrix (m := m) (k := k) (K := K) (d := d) (q := q)) := by
  intro A B h
  refine Matrix.ext fun i j => ?_
  apply (Negacyclic.blockSplitEquiv K d (ZMod q)).injective
  funext t
  apply Negacyclic.ext
  have hcol (a : Fin (K * d) → ZMod q) :
      Negacyclic.blockRotMatrix K d a t ⟨0, t.pos⟩ = Negacyclic.blockSplit K d a t := by
    simp only [Negacyclic.blockRotMatrix, Matrix.of_apply, Nat.zero_le, ↓reduceDIte, Nat.sub_zero,
      Fin.eta]
  have ht := congrFun (congrFun h (finProdFinEquiv (i, t))) (finProdFinEquiv (j, ⟨0, t.pos⟩))
  simpa only [blockExpandModuleMatrix_apply, hcol, Negacyclic.blockSplitEquiv_apply] using ht

/-- **Degree-to-rank Module-SIS linearity identity**: applying `moduleSISMap` with
`blockExpandModuleMatrix A` to `blockSplitPolyVec z` equals splitting `moduleSISMap A z`. -/
theorem blockExpandModuleMatrix_moduleSISMap {m k K d q : ℕ}
    (A : Matrix (Fin m) (Fin k) (Fin (K * d) → ZMod q))
    (z : Fin k → Fin (K * d) → ZMod q) :
    moduleSISMap (blockExpandModuleMatrix A) (blockSplitPolyVec z) =
      blockSplitPolyVec (moduleSISMap A z) := by
  funext p
  obtain ⟨⟨i, t⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [moduleSISMap, blockSplitPolyVec_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hterm (j : Fin k) :
      (∑ s : Fin K, negacyclicMul (blockExpandModuleMatrix A (finProdFinEquiv (i, t))
          (finProdFinEquiv (j, s))) (blockSplitPolyVec z (finProdFinEquiv (j, s)))) =
        (Negacyclic.blockSplit K d (negacyclicMul (A i j) (z j)) t).coeffs := by
    rw [Negacyclic.blockSplit_negacyclicMul]
    change _ = (∑ s : Fin K,
      Negacyclic.blockRotMatrix K d (A i j) t s * Negacyclic.blockSplit K d (z j) s).coeffs
    rw [Negacyclic.coeffs_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [blockExpandModuleMatrix_apply, blockSplitPolyVec_apply, Negacyclic.coeffs_mul]
  simp_rw [hterm]
  have hsum : ∀ S : Finset (Fin k),
      (∑ j ∈ S, (Negacyclic.blockSplit K d (negacyclicMul (A i j) (z j)) t).coeffs) =
        (Negacyclic.blockSplit K d (∑ j ∈ S, negacyclicMul (A i j) (z j)) t).coeffs := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      funext r
      simp only [Finset.sum_empty, Pi.zero_apply, Negacyclic.blockSplit, Negacyclic.coeffs_ofCoeffs]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
      funext r
      simp only [Pi.add_apply, Negacyclic.blockSplit, Negacyclic.coeffs_ofCoeffs]
  exact hsum Finset.univ

/-- `1 × 1` block expansion is multiplicative on `negacyclicMul` over `Negacyclic (ZMod q) d`. -/
theorem blockExpandModuleMatrix_single_mul {K d q : ℕ} (a b : Fin (K * d) → ZMod q) :
    (blockExpandModuleMatrix (Matrix.of fun (_ _ : Fin 1) => negacyclicMul a b)).map
        Negacyclic.ofCoeffs =
      (blockExpandModuleMatrix (Matrix.of fun (_ _ : Fin 1) => a)).map Negacyclic.ofCoeffs *
        (blockExpandModuleMatrix (Matrix.of fun (_ _ : Fin 1) => b)).map Negacyclic.ofCoeffs := by
  refine Matrix.ext fun p c => ?_
  obtain ⟨⟨i, t⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp only [Matrix.map_apply, blockExpandModuleMatrix_apply, Matrix.of_apply,
    Negacyclic.ofCoeffs_coeffs, Matrix.mul_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_one]
  simp only [blockExpandModuleMatrix_apply, Matrix.of_apply, Negacyclic.ofCoeffs_coeffs]
  exact congrFun (congrFun (Negacyclic.blockRotMatrix_negacyclicMul a b) t) s

namespace ModuleSIS

private theorem forall_prop_blockSplitPolyVec_iff {k K d : ℕ} {α : Type*} (P : α → Prop)
    (z : Fin k → Fin (K * d) → α) :
    (∀ p q, P (blockSplitPolyVec z p q)) ↔ ∀ j i, P (z j i) := by
  constructor
  · intro h j i
    have hK : 0 < K := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt i.isLt)
    have hq := h (finProdFinEquiv (j, ⟨i.val % K, Nat.mod_lt _ hK⟩))
      ⟨i.val / K, Nat.div_lt_of_lt_mul i.isLt⟩
    have heq : (Negacyclic.blockUnsplit K d (Negacyclic.blockSplit K d (z j))) i = z j i :=
      congrFun (Negacyclic.blockUnsplit_blockSplit (z j)) i
    rw [← heq]
    dsimp only [Negacyclic.blockUnsplit]
    simpa only [blockSplitPolyVec_apply] using hq
  · intro h p q
    obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective p
    simpa only [blockSplitPolyVec_apply, Negacyclic.blockSplit, Negacyclic.coeffs_ofCoeffs] using
      h j _

/-- **Equivalence of degree-`K * d` and rank-`K`-scaled degree-`d` Module-SIS**: an integer
polynomial vector `z` is a `ModuleSIS.IsSolution` for `A` if and only if `blockSplitPolyVec z` is
a `ModuleSIS.IsSolution` for `blockExpandModuleMatrix A`. -/
theorem isSolution_blockExpandModuleMatrix_iff {m k K d q β : ℕ}
    (A : Matrix (Fin m) (Fin k) (Fin (K * d) → ZMod q))
    (z : Fin k → Fin (K * d) → ℤ) :
    IsSolution (blockExpandModuleMatrix A) β (blockSplitPolyVec z) ↔ IsSolution A β z := by
  have hcast : (fun p s => ((blockSplitPolyVec z p s : ℤ) : ZMod q)) =
      blockSplitPolyVec (fun j i => (z j i : ZMod q)) := by
    funext p s
    rfl
  simp only [IsSolution, blockSplitPolyVec_ne_zero_iff,
    forall_prop_blockSplitPolyVec_iff (fun x : ℤ => |x| ≤ β), hcast,
    blockExpandModuleMatrix_moduleSISMap, blockSplitPolyVec_eq_zero_iff]

/-- **Equivalence of residue-level degree-`K * d` and degree-`d` Module-SIS** on
`blockExpandModuleMatrix`. -/
theorem isResidueSolution_blockExpandModuleMatrix_iff {m k K d q β : ℕ}
    (A : Matrix (Fin m) (Fin k) (Fin (K * d) → ZMod q))
    (z : Fin k → Fin (K * d) → ZMod q) :
    IsResidueSolution (blockExpandModuleMatrix A) β (blockSplitPolyVec z) ↔
      IsResidueSolution A β z := by
  simp only [IsResidueSolution, inInfNormBound, blockSplitPolyVec_ne_zero_iff,
    forall_prop_blockSplitPolyVec_iff (fun x : ZMod q => |x.valMinAbs| ≤ β),
    blockExpandModuleMatrix_moduleSISMap, blockSplitPolyVec_eq_zero_iff]

end ModuleSIS

-- Concrete non-trivial `1 × 2` Ring-SIS (`K = 2, d = 2, q = 7, β = 1`) witness with `X^4 = -1`
-- wraparound: `z` is a short Ring-SIS solution iff `blockSplitPolyVec z` is a rank-2 degree-2
-- Module-SIS solution for `blockExpandModuleMatrix A`, with equal `ℓ₂²` norm `2`.
private example :
    let A : Matrix (Fin 1) (Fin 2) (Fin (2 * 2) → ZMod 7) :=
      Matrix.of fun _ j => if j.val = 0 then ![1, 2, 3, 4] else ![3, 1, 2, 3]
    let z : Fin 2 → Fin (2 * 2) → ℤ :=
      fun j => if j.val = 0 then ![0, 1, 0, 0] else ![-1, 0, 0, 0]
    ModuleSIS.IsSolution A 1 z ∧
    ModuleSIS.IsSolution (blockExpandModuleMatrix A) 1 (blockSplitPolyVec z) ∧
    (∑ p : Fin (2 * 2), ∑ q : Fin 2, blockSplitPolyVec z p q ^ 2) = 2 := by
  decide

end Cslib.Crypto
