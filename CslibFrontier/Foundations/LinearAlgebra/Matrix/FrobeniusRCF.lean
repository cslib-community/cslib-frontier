/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.SmithNormalForm
import Mathlib.Data.List.TakeWhile
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Adjoin.PowerBasis

/-!
# Frobenius Rational Canonical Form, Field-Extension Descent, and Centralizers

Purely algebraic formalization (without `Real` or `Complex`) of G. Frobenius's rational canonical
form [Frobenius1878; Frobenius1879] over arbitrary fields (finite or infinite, arbitrary
characteristic), together with matrix similarity classification, Noether–Deuring field-extension
descent, Frobenius's exact centralizer dimension formula, and the three-way nonderogatory
characterization.

Applying Smith normal form (`Cslib.Matrix.SmithNormalForm.exists_smithNormalForm` and
`Cslib.Matrix.SmithNormalForm.smithNormalForm_associated_unique`) to `Matrix.charmatrix A` over
`Polynomial F` constructs the unique monic divisibility-chained invariant-factor list
`invariantFactors F A`. Companion block sums `companionBlockDiag` are assembled directly via
Mathlib's `Matrix.blockDiagonal'` and `finSigmaFinEquiv`, avoiding duplicate block-matrix plumbing.

## Main definitions

* `companionMat`: `d × d` Frobenius companion matrix of a polynomial `f`.
* `companionBlockDiag`: block-diagonal direct sum of Frobenius companion matrices for a list `fs`,
  defined via `Matrix.blockDiagonal'` and `finSigmaFinEquiv`.
* `IsRCFList`: rational canonical form invariant-factor predicate (via Mathlib's `IsConj`).
* `invariantFactors`: canonical selector for the unique invariant-factor list of `A` over `F`.

## Main results

* `aeval_companionMat_mulVec_single_zero`: cyclic basis action of
  `Polynomial.aeval (companionMat d f)` on the first standard basis vector for
  `p ∈ Polynomial.degreeLT F d`.
* `charpoly_and_minpoly_companionMat`: characteristic and minimal polynomials of `companionMat d f`
  (for every `d : ℕ`, including `d = 0`).
* `existsUnique_rcfList`, `invariantFactors_spec`: existence, uniqueness, characteristic-polynomial
  product, and minimal-polynomial last-factor specification of Frobenius RCF.
* `exists_algEquiv_blockDiagonal'_companionMat`: `F`-algebra equivalence conjugating `A` directly to
  the sigma-indexed `Matrix.blockDiagonal'` of companion blocks (shared by centralizer and commuting
  subalgebra analyses).
* `isConj_iff_invariantFactors_eq`: matrix similarity classification (`IsConj`) via invariant
  factors.
* `isConj_map_iff`: Noether–Deuring / Frobenius field-extension similarity descent across any
  `Algebra F K` of fields.
* `finrank_matrixCentralizer`: Frobenius's exact centralizer dimension formula for
  `Subalgebra.centralizer F {A}`.
* `minpoly_eq_charpoly_iff`: three-way nonderogatory matrix characterization (for all `n : ℕ`).

## References

* [Frobenius1878]
* [Frobenius1879]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Matrix.FrobeniusRCF

open scoped BigOperators
open Cslib.LinearAlgebra.HermitePIDAndJordanChevalley (smithDiagMatrix)
open Cslib.Matrix.SmithNormalForm (smithDiagMatrix_min_apply exists_smithNormalForm
  detDivisorIdeal detDivisorIdeal_eq_span_prod smithNormalForm_associated_unique)

universe u v

private theorem minpoly_eq_one_of_subsingleton {F : Type u} [Field F] {A : Type v}
    [Ring A] [Algebra F A] [Subsingleton A] (x : A) :
    minpoly F x = 1 := by
  symm
  refine minpoly.unique' F x Polynomial.monic_one
    (by rw [map_one]; exact Subsingleton.elim _ _) fun q hq => Or.inl ?_
  by_contra hq0
  rw [Polynomial.degree_eq_natDegree hq0, Polynomial.degree_one] at hq
  exact absurd (WithBot.coe_lt_coe.mp hq) (Nat.not_lt_zero _)

private theorem diagonal_unit_scale {R : Type u} [CommRing R] {d : ℕ}
    {M P Q : Matrix (Fin d) (Fin d) R} {s : Fin (min d d) → R} {w : Fin d → R}
    (hP : IsUnit P.det) (hPMQ : P * M * Q = smithDiagMatrix d d (min d d) s)
    (u : Fin d → Rˣ)
    (hu : ∀ i : Fin d, (u i : R) * s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩ = w i) :
    ∃ P' : Matrix (Fin d) (Fin d) R, IsUnit P'.det ∧ P' * M * Q = Matrix.diagonal w := by
  let D : Matrix (Fin d) (Fin d) R := Matrix.diagonal fun i => (u i : R)
  have hD : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_iff.mpr fun i _ => (u i).isUnit
  refine ⟨D * P, by rw [Matrix.det_mul]; exact hD.mul hP, ?_⟩
  rw [Matrix.mul_assoc D P M, Matrix.mul_assoc D (P * M) Q, hPMQ]
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij
    simp only [D, Matrix.diagonal_mul, smithDiagMatrix_min_apply, ↓reduceDIte,
      Matrix.diagonal_apply_eq]
    exact hu i
  · simp only [D, Matrix.diagonal_mul, smithDiagMatrix_min_apply, Fin.val_ne_of_ne hij,
      ↓reduceDIte, mul_zero, Matrix.diagonal_apply_ne _ hij]

private theorem det_blockDiagonal' {o : Type*} [Fintype o] [LinearOrder o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {R : Type*} [CommRing R] (M : ∀ i, Matrix (m i) (m i) R) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun k _ => ?_
  let e : { p : (i : o) × m i // p.fst = k } ≃ m k :=
    { toFun := fun p => p.property ▸ p.val.snd
      invFun := fun x => ⟨⟨k, x⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ => by subst h; rfl
      right_inv := fun _ => rfl }
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
    Matrix.blockDiagonal'_apply_eq, e, Equiv.coe_fn_symm_mk]

private theorem charmatrix_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {R : Type*} [CommRing R]
    (M : ∀ i, Matrix (m i) (m i) R) :
    Matrix.charmatrix (Matrix.blockDiagonal' M) =
      Matrix.blockDiagonal' fun i => Matrix.charmatrix (M i) := by
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  by_cases hk : k₁ = k₂
  · subst hk
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.charmatrix_apply_eq, Matrix.blockDiagonal'_apply_eq]
    · have hne : (⟨k₁, i⟩ : Σ k, m k) ≠ ⟨k₁, j⟩ := fun h => hij (eq_of_heq (Sigma.mk.inj h).2)
      simp only [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal'_apply_eq,
        Matrix.charmatrix_apply_ne _ _ _ hij]
  · have hne : (⟨k₁, i⟩ : Σ k, m k) ≠ ⟨k₂, j⟩ := fun h => hk (congrArg Sigma.fst h)
    simp only [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal'_apply_ne _ _ _ hk,
      map_zero, neg_zero]

private def blockDiagonal'AlgHom {o : Type*} [Fintype o] [DecidableEq o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : Type*) [CommSemiring R] :
    (∀ i, Matrix (m i) (m i) R) →ₐ[R] Matrix (Σ i, m i) (Σ i, m i) R where
  toRingHom := Matrix.blockDiagonal'RingHom m R
  commutes' r := by
    change Matrix.blockDiagonal' (fun _ => algebraMap R (Matrix _ _ R) r) = _
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.blockDiagonal'_smul r 1).trans (congrArg (r • ·) Matrix.blockDiagonal'_one)

private theorem aeval_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {R : Type*} [CommSemiring R] (M : ∀ i, Matrix (m i) (m i) R) (p : Polynomial R) :
    Polynomial.aeval (Matrix.blockDiagonal' M) p =
      Matrix.blockDiagonal' fun i => Polynomial.aeval (M i) p := by
  change Polynomial.aeval ((blockDiagonal'AlgHom R) M) p =
    (blockDiagonal'AlgHom R) (fun i => Polynomial.aeval (M i) p)
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply]

/-- Frobenius companion matrix of a polynomial `f` of size `d × d`, with subdiagonal `1`s and last
column `-f.coeff i`. -/
@[expose] noncomputable def companionMat {F : Type u} [CommRing F] (d : ℕ)
    (f : Polynomial F) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun i j =>
    (if j.val + 1 = i.val then (1 : F) else 0) +
    (if j.val = d - 1 then -f.coeff i.val else 0)

private theorem companionMat_mulVec_single_lt {F : Type u} [CommRing F] {d : ℕ}
    (f : Polynomial F) (k : ℕ) (hk : k + 1 < d) :
    (companionMat d f).mulVec (Pi.single (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin d) (1 : F)) =
      Pi.single (⟨k + 1, hk⟩ : Fin d) (1 : F) := by
  ext i
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, companionMat, Matrix.of_apply, show k ≠ d - 1 by omega, ↓reduceIte,
    add_zero]
  by_cases hi : k + 1 = i.val
  · have heq : i = ⟨k + 1, hk⟩ := Fin.ext hi.symm
    subst heq
    simp only [↓reduceIte, Pi.single_eq_same]
  · have hne : i ≠ ⟨k + 1, hk⟩ := fun h => hi (congrArg Fin.val h).symm
    simp only [hi, ↓reduceIte, Pi.single_eq_of_ne hne]

private theorem companionMat_pow_mulVec_zero {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) (k : ℕ) (hk : k < d) :
    ((companionMat d f) ^ k).mulVec (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) =
      Pi.single (⟨k, hk⟩ : Fin d) (1 : F) := by
  induction k with
  | zero => simp only [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (Nat.lt_of_succ_lt hk)]
    exact companionMat_mulVec_single_lt f k hk

private theorem companionMat_mulVec_last {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) :
    (companionMat d f).mulVec (Pi.single (⟨d - 1, by omega⟩ : Fin d) (1 : F)) =
      fun i : Fin d => -f.coeff i.val := by
  ext i
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, companionMat, Matrix.of_apply, show d - 1 + 1 ≠ i.val by omega,
    ↓reduceIte, zero_add]

private theorem monic_eq_X_pow_add_sum {F : Type u} [CommRing F] {d : ℕ}
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    f = Polynomial.X ^ d + ∑ k ∈ Finset.range d, Polynomial.C (f.coeff k) * Polynomial.X ^ k := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hdeg, Finset.sum_range_succ, add_comm]
  rw [← hdeg, Polynomial.coeff_natDegree, hf.leadingCoeff, map_one, one_mul, hdeg]

/-- For any polynomial `g ∈ Polynomial.degreeLT F d` (i.e., `g.degree < d`), applying
`Polynomial.aeval (companionMat d f) g` to the first standard basis vector yields the coefficient
vector of `g`. -/
theorem aeval_companionMat_mulVec_single_zero {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) {g : Polynomial F} (hg : g ∈ Polynomial.degreeLT F d) :
    (Polynomial.aeval (companionMat d f) g).mulVec (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) =
      fun i : Fin d => g.coeff i.val := by
  have hsum : g = ∑ k ∈ Finset.range d, Polynomial.C (g.coeff k) * Polynomial.X ^ k := by
    by_cases hg0 : g = 0
    · subst hg0
      simp only [Polynomial.coeff_zero, map_zero, zero_mul, Finset.sum_const_zero]
    · exact g.as_sum_range_C_mul_X_pow'
        ((Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hg))
  conv_lhs => rw [hsum]
  rw [map_sum]
  ext i
  simp only [Matrix.sum_mulVec, Finset.sum_apply, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem i.val (Finset.mem_range.mpr i.isLt)]
  · rw [companionMat_pow_mulVec_zero hd f i.val i.isLt, Pi.single_eq_same, mul_one]
  · intro k hk hki
    rw [companionMat_pow_mulVec_zero hd f k (Finset.mem_range.mp hk),
      Pi.single_eq_of_ne (fun h => hki (congrArg Fin.val h).symm), mul_zero]

private theorem aeval_companionMat_eq_zero_of_mulVec_zero {F : Type u} [CommRing F] {d : ℕ}
    (hd : 1 ≤ d) (f g : Polynomial F)
    (hkill0 : (Polynomial.aeval (companionMat d f) g).mulVec
      (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) = 0) :
    Polynomial.aeval (companionMat d f) g = 0 := by
  set C := companionMat d f
  ext i j
  have hcomm : Polynomial.aeval C g * C ^ j.val = C ^ j.val * Polynomial.aeval C g := by
    rw [show C ^ j.val = Polynomial.aeval C ((Polynomial.X : Polynomial F) ^ j.val) by
      rw [map_pow, Polynomial.aeval_X], ← map_mul, mul_comm, map_mul]
  have hj := congrFun (by
    rw [← companionMat_pow_mulVec_zero hd f j.val j.isLt, Matrix.mulVec_mulVec, hcomm,
      ← Matrix.mulVec_mulVec, hkill0, Matrix.mulVec_zero] :
      (Polynomial.aeval C g).mulVec (Pi.single j (1 : F)) = 0) i
  rwa [Matrix.mulVec_single_one] at hj

private theorem aeval_companionMat_self {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    Polynomial.aeval (companionMat d f) f = 0 := by
  apply aeval_companionMat_eq_zero_of_mulVec_zero hd f f
  set C := companionMat d f
  let g : Polynomial F := ∑ k ∈ Finset.range d, Polynomial.C (f.coeff k) * Polynomial.X ^ k
  have hg : g ∈ Polynomial.degreeLT F d :=
    Submodule.sum_mem _ fun k hk => by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
      exact Polynomial.monomial_coe_mem_degreeLT ⟨k, Finset.mem_range.mp hk⟩ (f.coeff k)
  conv_lhs => rw [monic_eq_X_pow_add_sum hf hdeg]
  rw [map_add, map_pow, Polynomial.aeval_X, Matrix.add_mulVec,
    show C ^ d = C * C ^ (d - 1) by rw [← pow_succ', Nat.sub_add_cancel hd],
    ← Matrix.mulVec_mulVec, companionMat_pow_mulVec_zero hd f (d - 1) (by omega),
    companionMat_mulVec_last hd f, aeval_companionMat_mulVec_single_zero hd f hg]
  ext i
  simp only [g, Pi.add_apply, Pi.zero_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
    i.isLt, ↓reduceIte, neg_add_cancel]

/-- Exact characteristic polynomial and minimal polynomial of a Frobenius companion matrix
[Frobenius1878] (valid for every `d : ℕ`, including `d = 0` where `f = 1`). -/
theorem charpoly_and_minpoly_companionMat {F : Type u} [Field F] {d : ℕ}
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    (companionMat d f).charpoly = f ∧ minpoly F (companionMat d f) = f := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hdeg
    subst hf1
    exact ⟨Matrix.charpoly_isEmpty, minpoly_eq_one_of_subsingleton _⟩
  · have hmin : minpoly F (companionMat d f) = f := by
      symm
      refine minpoly.unique' F (companionMat d f) hf (aeval_companionMat_self hd hf hdeg)
        fun q hq => or_iff_not_imp_left.mpr fun hq0 haeval => ?_
      have hqmem : q ∈ Polynomial.degreeLT F d :=
        Polynomial.mem_degreeLT.mpr (by rwa [← hdeg, ← Polynomial.degree_eq_natDegree hf.ne_zero])
      have hv := aeval_companionMat_mulVec_single_zero hd f hqmem
      rw [haeval, Matrix.zero_mulVec] at hv
      have hq_eq : Polynomial.degreeLTEquiv F d ⟨q, hqmem⟩ = 0 :=
        funext fun i => (congrFun hv i).symm
      exact hq0 ((Polynomial.degreeLTEquiv_eq_zero_iff_eq_zero hqmem).mp hq_eq)
    refine ⟨?_, hmin⟩
    have hdvd : f ∣ (companionMat d f).charpoly := by
      have h := Matrix.minpoly_dvd_charpoly (companionMat d f)
      rwa [hmin] at h
    have hcp_monic : (companionMat d f).charpoly.Monic := Matrix.charpoly_monic _
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h0 => hcp_monic.ne_zero (by rw [hq, h0, mul_zero])
    have hqdeg : q.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hf.natDegree_mul' hq0, hdeg] at h1
      omega
    have hqmonic : q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hq
      rw [hcp_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hf.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hqmonic hqdeg, mul_one]

private theorem fin_sum_natDegree_eq_sum_map {F : Type u} [Semiring F] (fs : List (Polynomial F)) :
    ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree = (fs.map Polynomial.natDegree).sum := by
  have hmap : fs.map Polynomial.natDegree =
      List.ofFn fun k : Fin fs.length => (fs[k.val]'(k.isLt)).natDegree := by
    refine List.ext_getElem (by simp only [List.length_map, List.length_ofFn]) fun i _ _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
  rw [hmap, List.sum_ofFn]

/-- Block-diagonal direct sum of Frobenius companion matrices for a list `fs` of polynomials,
assembled via `Matrix.blockDiagonal'` and `finSigmaFinEquiv`. -/
@[expose] noncomputable def companionBlockDiag {F : Type u} [CommRing F]
    (fs : List (Polynomial F)) :
    Matrix (Fin (fs.map Polynomial.natDegree).sum) (Fin (fs.map Polynomial.natDegree).sum) F :=
  let hsum : ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree =
      (fs.map Polynomial.natDegree).sum := by
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp only [List.length_ofFn, List.length_map]) fun i _ _ => ?_
    simp only [List.getElem_ofFn, List.getElem_map]
  (Matrix.blockDiagonal' fun k : Fin fs.length =>
    companionMat (fs[k.val]'(k.isLt)).natDegree (fs[k.val]'(k.isLt))).reindex
    (finSigmaFinEquiv.trans (finCongr hsum))
    (finSigmaFinEquiv.trans (finCongr hsum))

/-- Predicate that `fs` is a valid Frobenius rational-canonical-form invariant-factor list for `A`
(monic, positive-degree, divisibility-chained `f₀ ∣ f₁ ∣ ⋯`, degree sum `n`, similar via `IsConj`
to `A`). -/
@[expose] def IsRCFList {F : Type u} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (fs : List (Polynomial F)) : Prop :=
  (∀ f ∈ fs, f.Monic) ∧
  (∀ f ∈ fs, 1 ≤ f.natDegree) ∧
  ∃ hsum : (fs.map Polynomial.natDegree).sum = n,
    fs.IsChain (· ∣ ·) ∧
    IsConj A
      ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm))

private theorem poly_left_div_linear {S : Type*} [Ring S] (b : S) (f : Polynomial S) :
    ∃ (u : Polynomial S) (r : S), f = (Polynomial.X - Polynomial.C b) * u + Polynomial.C r := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u₁, r₁, rfl⟩ := hp
    obtain ⟨u₂, r₂, rfl⟩ := hq
    exact ⟨u₁ + u₂, r₁ + r₂, by rw [mul_add, map_add]; abel⟩
  | monomial n a =>
    induction n generalizing a with
    | zero => exact ⟨0, a, by simp only [Polynomial.monomial_zero_left, mul_zero, zero_add]⟩
    | succ n ih =>
      obtain ⟨u, r, hu⟩ := ih (b * a)
      refine ⟨Polynomial.monomial n a + u, r, ?_⟩
      calc Polynomial.monomial (n + 1) a
          = Polynomial.X * Polynomial.monomial n a := (Polynomial.X_mul_monomial n a).symm
        _ = (Polynomial.X - Polynomial.C b) * Polynomial.monomial n a +
              Polynomial.monomial n (b * a) := by
            rw [sub_mul, Polynomial.C_mul_monomial, sub_add_cancel]
        _ = (Polynomial.X - Polynomial.C b) * (Polynomial.monomial n a + u) + Polynomial.C r := by
            rw [hu, mul_add, add_assoc]

private theorem poly_left_div_linear_unique {S : Type*} [Ring S] (b : S)
    (w : Polynomial S) (r : S) (h : (Polynomial.X - Polynomial.C b) * w + Polynomial.C r = 0) :
    w = 0 ∧ r = 0 := by
  have hw : w = 0 := by
    by_contra hw0
    have hc := congrArg (fun p : Polynomial S => p.coeff (w.natDegree + 1)) h
    simp only [Polynomial.coeff_add, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C, Nat.add_one_ne_zero, ↓reduceIte,
      Polynomial.coeff_zero, add_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self w.natDegree),
      mul_zero, sub_zero] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr hw0 hc
  rw [hw, mul_zero, zero_add] at h
  exact ⟨hw, by
    simpa only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] using
      (congrArg (fun p : Polynomial S => p.coeff 0) h)⟩

private theorem isConj_iff_charmatrix_equiv {F : Type u} [CommRing F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) :
    IsConj A B ↔
      ∃ (P Q : Matrix (Fin n) (Fin n) (Polynomial F)),
        IsUnit P.det ∧ IsUnit Q.det ∧ P * Matrix.charmatrix A * Q = Matrix.charmatrix B := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.val.map Polynomial.C, c⁻¹.val.map Polynomial.C, ?_, ?_, ?_⟩
    · rw [show (c.val.map Polynomial.C).det = Polynomial.C c.val.det from
        (RingHom.map_det Polynomial.C c.val).symm]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp c.isUnit).map Polynomial.C
    · rw [show (c⁻¹.val.map Polynomial.C).det = Polynomial.C c⁻¹.val.det from
        (RingHom.map_det Polynomial.C c⁻¹.val).symm]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp c⁻¹.isUnit).map Polynomial.C
    · rw [(Matrix.charmatrix_mul_map_C_of_mul_eq_mul hc.eq.symm).symm, Matrix.mul_assoc,
        ← Matrix.map_mul, Units.mul_inv, Matrix.map_one Polynomial.C (map_zero _) (map_one _),
        Matrix.mul_one]
  · rintro ⟨P, Q, hP, hQ, hPAQ⟩
    obtain ⟨uP, huP⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr hP
    obtain ⟨uQ, huQ⟩ := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ
    have h1 : P * Matrix.charmatrix A = Matrix.charmatrix B * uQ⁻¹.val := by
      rw [← hPAQ, Matrix.mul_assoc, Matrix.mul_assoc, ← huQ, uQ.mul_inv, Matrix.mul_one]
    set p := matPolyEquiv P
    set p' := matPolyEquiv uP⁻¹.val
    set q' := matPolyEquiv uQ⁻¹.val
    have hm1 : p * (Polynomial.X - Polynomial.C A) = (Polynomial.X - Polynomial.C B) * q' := by
      simpa only [map_mul, Matrix.matPolyEquiv_charmatrix] using congrArg matPolyEquiv h1
    have hpp' : p * p' = 1 := by
      rw [← map_mul, ← huP, uP.mul_inv, map_one]
    obtain ⟨u, P₀, hp⟩ := poly_left_div_linear B p
    obtain ⟨v, R₀, hp'⟩ := poly_left_div_linear A p'
    have hcomm_CP₀ : Polynomial.C P₀ * (Polynomial.X - Polynomial.C A) =
        (Polynomial.X - Polynomial.C B) * Polynomial.C P₀ + Polynomial.C (B * P₀ - P₀ * A) := by
      rw [mul_sub, sub_mul, (Polynomial.commute_X (Polynomial.C P₀)).symm, ← map_mul, ← map_mul,
        map_sub]
      abel
    have hPA : P₀ * A = B * P₀ := by
      have hsim : (Polynomial.X - Polynomial.C B) *
          (u * (Polynomial.X - Polynomial.C A) + Polynomial.C P₀ - q') +
          Polynomial.C (B * P₀ - P₀ * A) = 0 := by
        calc (Polynomial.X - Polynomial.C B) *
              (u * (Polynomial.X - Polynomial.C A) + Polynomial.C P₀ - q') +
              Polynomial.C (B * P₀ - P₀ * A)
            = p * (Polynomial.X - Polynomial.C A) - (Polynomial.X - Polynomial.C B) * q' := by
              rw [hp, add_mul, hcomm_CP₀, mul_sub, mul_add, mul_assoc]; abel
          _ = 0 := sub_eq_zero.mpr hm1
      exact (sub_eq_zero.mp (poly_left_div_linear_unique B _ _ hsim).right).symm
    have hP₀R₀ : P₀ * R₀ = 1 := by
      have hinv : (Polynomial.X - Polynomial.C B) * (q' * v + u * Polynomial.C R₀) +
          Polynomial.C (P₀ * R₀ - 1) = 0 := by
        calc (Polynomial.X - Polynomial.C B) * (q' * v + u * Polynomial.C R₀) +
              Polynomial.C (P₀ * R₀ - 1)
            = (Polynomial.X - Polynomial.C B) * q' * v +
                ((Polynomial.X - Polynomial.C B) * u + Polynomial.C P₀) * Polynomial.C R₀ - 1 := by
              rw [mul_add, ← mul_assoc, ← mul_assoc, add_mul, map_sub, map_mul, map_one]; abel
          _ = p * ((Polynomial.X - Polynomial.C A) * v + Polynomial.C R₀) - 1 := by
              rw [← hm1, ← hp, mul_assoc, mul_add]
          _ = 0 := by rw [← hp', hpp', sub_self]
      exact sub_eq_zero.mp (poly_left_div_linear_unique B _ _ hinv).right
    obtain ⟨c, hc⟩ :=
      (Matrix.isUnit_iff_isUnit_det P₀).mpr (Matrix.isUnit_det_of_right_inverse hP₀R₀)
    exact ⟨c, hc.symm ▸ hPA⟩

private theorem associated_prod_snf_det {R : Type u} [CommRing R] {d : ℕ}
    {M P Q : Matrix (Fin d) (Fin d) R} {s : Fin (min d d) → R}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (hPMQ : P * M * Q = smithDiagMatrix d d (min d d) s) :
    Associated (∏ i : Fin d, s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩) M.det := by
  let s' : Fin d → R := fun i => s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
  have h1 := congrArg Matrix.det hPMQ
  rw [Matrix.det_mul, Matrix.det_mul, show smithDiagMatrix d d (min d d) s = Matrix.diagonal s' from
    Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij; simp only [smithDiagMatrix_min_apply, ↓reduceDIte, Matrix.diagonal_apply_eq, s']
      · simp only [smithDiagMatrix_min_apply, Fin.val_ne_of_ne hij, ↓reduceDIte,
          Matrix.diagonal_apply_ne _ hij],
    Matrix.det_diagonal] at h1
  obtain ⟨u, hu⟩ := hP.mul hQ
  refine ⟨u⁻¹, ?_⟩
  calc (∏ i : Fin d, s' i) * (u⁻¹ : Rˣ) = (P.det * M.det * Q.det) * (u⁻¹ : Rˣ) := by rw [← h1]
    _ = M.det * ((P.det * Q.det) * (u⁻¹ : Rˣ)) := by ring
    _ = M.det := by rw [← hu, Units.mul_inv, mul_one]

private theorem charmatrix_companionMat_snf {F : Type u} [Field F] {d : ℕ} (hd : 1 ≤ d)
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
    let N : Matrix (Fin (d - 1)) (Fin (d - 1)) (Polynomial F) := M.submatrix f_emb g_emb
    have hf_val : ∀ r : Fin (d - 1), (f_emb r).val = r.val + 1 := fun _ => rfl
    have hg_val : ∀ c : Fin (d - 1), (g_emb c).val = c.val := fun _ => rfl
    have hN_tri : N.IsUpperTriangular := fun r c hcr => by
      have hcr' : c.val < r.val := hcr
      have hne1 : f_emb r ≠ g_emb c := fun h => by
        have := congrArg Fin.val h
        rw [hf_val, hg_val] at this
        omega
      simp only [N, Matrix.submatrix_apply, M, Matrix.charmatrix_apply_ne _ _ _ hne1, companionMat,
        Matrix.of_apply, hf_val, hg_val, show c.val + 1 ≠ r.val + 1 by omega,
        show c.val ≠ d - 1 by omega, ↓reduceIte, add_zero, map_zero, neg_zero]
    have hN_diag : ∀ r : Fin (d - 1), N r r = -1 := fun r => by
      have hne1 : f_emb r ≠ g_emb r := fun h => by
        have := congrArg Fin.val h
        rw [hf_val, hg_val] at this
        omega
      simp only [N, Matrix.submatrix_apply, M, Matrix.charmatrix_apply_ne _ _ _ hne1, companionMat,
        Matrix.of_apply, hf_val, hg_val, ↓reduceIte, show r.val ≠ d - 1 by omega, add_zero, map_one]
    have hN_unit : IsUnit N.det := by
      rw [Matrix.det_of_isUpperTriangular hN_tri]
      simp only [hN_diag, Finset.prod_const, Finset.card_fin]
      exact isUnit_one.neg.pow (d - 1)
    have hmem : N.det ∈ detDivisorIdeal M (d - 1) := Ideal.subset_span ⟨f_emb, g_emb, rfl⟩
    rw [detDivisorIdeal_eq_span_prod hP hQ hPMQ hdvd (k := d - 1) (by omega),
      Ideal.mem_span_singleton] at hmem
    exact isUnit_of_dvd_unit hmem hN_unit
  have hs_unit : ∀ i : Fin d, i.val < d - 1 → IsUnit (s' i) := fun i hi =>
    isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun r : Fin (d - 1) => s ⟨r.val, by omega⟩)
      (Finset.mem_univ ⟨i.val, hi⟩)) hprod_unit
  have hlast_assoc : Associated (s' ⟨d - 1, by omega⟩) f := by
    have hdet_assoc : Associated (∏ i : Fin d, s' i) f :=
      (charpoly_and_minpoly_companionMat hf hdeg).left ▸ associated_prod_snf_det hP hQ hPMQ
    have hsplit : (∏ i : Fin d, s' i) =
        (∏ r : Fin (d - 1), s ⟨r.val, by omega⟩) * s' ⟨d - 1, by omega⟩ := by
      rw [← Fintype.prod_equiv (finCongr (Nat.sub_add_cancel hd).symm).symm
        (fun j : Fin ((d - 1) + 1) => s' ⟨j.val, by omega⟩) s' (fun _ => by congr 1),
        Fin.prod_univ_castSucc]
      rfl
    obtain ⟨u, hu⟩ := hprod_unit
    exact Associated.trans ⟨u, by ring⟩ (hu ▸ hsplit ▸ hdet_assoc)
  have hscale : ∀ i : Fin d, ∃ u : (Polynomial F)ˣ,
      (u : Polynomial F) * s' i = if i.val = d - 1 then f else 1 := fun i => by
    by_cases hi : i.val = d - 1
    · obtain ⟨u, hu⟩ := hlast_assoc
      refine ⟨u, ?_⟩
      simp only [hi, ↓reduceIte]
      rw [show i = ⟨d - 1, by omega⟩ from Fin.ext hi, mul_comm, hu]
    · obtain ⟨u, hu⟩ := hs_unit i (by omega)
      exact ⟨u⁻¹, by simp only [hi, ↓reduceIte, ← hu, Units.inv_mul]⟩
  choose u hu using hscale
  obtain ⟨P', hP', hP'eq⟩ := diagonal_unit_scale hP hPMQ u hu
  exact ⟨P', Q, hP', hQ, hP'eq⟩

private theorem length_le_sum_natDegree {F : Type u} [CommRing F]
    (fs : List (Polynomial F)) (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) :
    fs.length ≤ (fs.map Polynomial.natDegree).sum := by
  induction fs with
  | nil => simp only [List.length_nil, List.map_nil, List.sum_nil, le_refl]
  | cons f rest ih =>
    have hf := hdeg f (List.mem_cons_self ..)
    have hrest := ih fun g hg => hdeg g (List.mem_cons_of_mem f hg)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem isChain_dvd_getElem {R : Type*} [CommRing R] {fs : List R}
    (hchain : fs.IsChain (· ∣ ·)) {i j : ℕ} (hij : i ≤ j) (hj : j < fs.length) :
    fs[i]'(lt_of_le_of_lt hij hj) ∣ fs[j]'hj := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact dvd_refl _
  · exact (List.pairwise_iff_getElem.mp hchain.pairwise) i j (lt_of_lt_of_le hlt (le_of_lt hj))
      hj hlt

private theorem charmatrix_companionBlockDiag_snf {F : Type u} [Field F]
    (fs : List (Polynomial F)) (hmonic : ∀ f ∈ fs, f.Monic)
    (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) :
    ∃ (P Q : Matrix (Fin (fs.map Polynomial.natDegree).sum)
        (Fin (fs.map Polynomial.natDegree).sum) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix (companionBlockDiag fs) * Q =
        Matrix.diagonal fun i : Fin (fs.map Polynomial.natDegree).sum =>
          if h : i.val < (fs.map Polynomial.natDegree).sum - fs.length then (1 : Polynomial F)
          else fs[i.val - ((fs.map Polynomial.natDegree).sum - fs.length)]'(by
            have := length_le_sum_natDegree fs hdeg; omega) := by
  let s := fs.length
  let d : Fin s → ℕ := fun k => (fs[k.val]'(k.isLt)).natDegree
  let N := (fs.map Polynomial.natDegree).sum
  let ι := (k : Fin s) × Fin (d k)
  let e : ι ≃ Fin N := finSigmaFinEquiv.trans (finCongr (fin_sum_natDegree_eq_sum_map fs))
  have hsN : s ≤ N := length_le_sum_natDegree fs hdeg
  choose Pk Qk hPk hQk hSNFk using fun k : Fin s =>
    charmatrix_companionMat_snf (hdeg _ (List.getElem_mem k.isLt))
      (hmonic _ (List.getElem_mem k.isLt)) rfl
  let P := Matrix.blockDiagonal' Pk
  let Q := Matrix.blockDiagonal' Qk
  have hP : IsUnit P.det := by
    rw [det_blockDiagonal']; exact IsUnit.prod_iff.mpr fun k _ => hPk k
  have hQ : IsUnit Q.det := by
    rw [det_blockDiagonal']; exact IsUnit.prod_iff.mpr fun k _ => hQk k
  have hblk : P * Matrix.charmatrix (Matrix.blockDiagonal' fun k : Fin s =>
      companionMat (d k) (fs[k.val]'(k.isLt))) * Q =
      Matrix.diagonal fun p : ι => if p.2.val = d p.1 - 1 then fs[p.1.val]'(p.1.isLt) else 1 := by
    rw [charmatrix_blockDiagonal', ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    dsimp only [d]
    simp_rw [hSNFk]
    exact Matrix.blockDiagonal'_diagonal _
  let isLast : ι → Prop := fun p => p.2.val = d p.1 - 1
  let eLast : Fin s ≃ { p : ι // isLast p } :=
    { toFun := fun k =>
        ⟨⟨k, ⟨d k - 1, Nat.sub_lt (hdeg _ (List.getElem_mem k.isLt)) Nat.zero_lt_one⟩⟩, rfl⟩
      invFun := fun p => p.val.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨k, i⟩, hi⟩ => Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hi.symm))) }
  have hcard_notLast : Fintype.card (Fin (N - s)) = Fintype.card { p : ι // ¬ isLast p } := by
    have hsum := Fintype.card_subtype_compl isLast
    rw [Fintype.card_congr e, Fintype.card_fin, ← Fintype.card_congr eLast,
      Fintype.card_fin] at hsum
    rw [Fintype.card_fin]
    omega
  let σ : Fin N ≃ ι :=
    ((finCongr (Nat.sub_add_cancel hsN).symm).trans finSumFinEquiv.symm).trans
      (((Fintype.equivOfCardEq hcard_notLast).sumCongr eLast).trans
        (Equiv.sumComm _ _ |>.trans (Equiv.sumCompl isLast)))
  let π : Equiv.Perm (Fin N) := σ.trans e
  refine ⟨P.submatrix σ e.symm, Q.submatrix e.symm σ, ?_, ?_, ?_⟩
  · have heq : P.submatrix σ e.symm = (P.submatrix e.symm e.symm).submatrix π id := by
      ext i j
      simp only [Matrix.submatrix_apply, π, Equiv.trans_apply, Equiv.symm_apply_apply, id_eq]
    rw [heq, Matrix.det_permute, Matrix.det_submatrix_equiv_self]
    exact ((Equiv.Perm.sign π).map (Int.castRingHom (Polynomial F)).toMonoidHom).isUnit.mul hP
  · have heq : Q.submatrix e.symm σ = (Q.submatrix e.symm e.symm).submatrix id π := by
      ext i j
      simp only [Matrix.submatrix_apply, π, Equiv.trans_apply, Equiv.symm_apply_apply, id_eq]
    rw [heq, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
    exact ((Equiv.Perm.sign π).map (Int.castRingHom (Polynomial F)).toMonoidHom).isUnit.mul hQ
  · rw [companionBlockDiag, Matrix.charmatrix_reindex, Matrix.reindex_apply]
    change P.submatrix σ e.symm *
      (Matrix.charmatrix (Matrix.blockDiagonal' fun k : Fin s =>
        companionMat (d k) (fs[k.val]'(k.isLt)))).submatrix e.symm e.symm *
      Q.submatrix e.symm σ = _
    rw [← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective,
      ← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective, hblk]
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq]
      by_cases hi : i.val < N - s
      · have hcast : finCongr (Nat.sub_add_cancel hsN).symm i = Fin.castAdd s ⟨i.val, hi⟩ :=
          Fin.ext rfl
        have hnot : ¬ isLast (σ i) := by
          simp only [σ, Equiv.trans_apply, hcast, finSumFinEquiv_symm_apply_castAdd,
            Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumComm_apply, Sum.swap_inl,
            Equiv.sumCompl_apply_inr]
          exact ((Fintype.equivOfCardEq hcard_notLast) ⟨i.val, hi⟩).property
        simp only [show ¬ (σ i).2.val = d (σ i).1 - 1 from hnot, ↓reduceIte,
          show i.val < (fs.map Polynomial.natDegree).sum - fs.length from hi, ↓reduceDIte]
      · have hnat : finCongr (Nat.sub_add_cancel hsN).symm i =
            Fin.natAdd (N - s) ⟨i.val - (N - s), by omega⟩ :=
          Fin.ext (Nat.add_sub_of_le (not_lt.mp hi)).symm
        have hσ : σ i = (eLast ⟨i.val - (N - s), by omega⟩).val := by
          simp only [σ, Equiv.trans_apply, hnat, finSumFinEquiv_symm_apply_natAdd,
            Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumComm_apply, Sum.swap_inr,
            Equiv.sumCompl_apply_inl]
        rw [hσ]
        simp only [eLast, Equiv.coe_fn_mk, ↓reduceIte,
          show ¬ i.val < (fs.map Polynomial.natDegree).sum - fs.length from hi, ↓reduceDIte]
        rfl
    · simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ (σ.injective.ne hij),
        Matrix.diagonal_apply_ne _ hij]

private theorem isRCFList_charmatrix_snf {F : Type u} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} {fs : List (Polynomial F)} (hrcf : IsRCFList A fs) :
    ∃ (P Q : Matrix (Fin n) (Fin n) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix A * Q = smithDiagMatrix n n (min n n) (fun i : Fin (min n n) =>
        if h : i.val < n - fs.length then (1 : Polynomial F)
        else fs[i.val - (n - fs.length)]'(by
          rcases hrcf with ⟨_, hdeg, hsum, _, _⟩
          have := length_le_sum_natDegree fs hdeg; have := i.isLt; omega)) ∧
      ∀ i j : Fin (min n n), i ≤ j →
        (if h : i.val < n - fs.length then (1 : Polynomial F)
        else fs[i.val - (n - fs.length)]'(by
          rcases hrcf with ⟨_, hdeg, hsum, _, _⟩
          have := length_le_sum_natDegree fs hdeg; have := i.isLt; omega)) ∣
        (if h : j.val < n - fs.length then (1 : Polynomial F)
        else fs[j.val - (n - fs.length)]'(by
          rcases hrcf with ⟨_, hdeg, hsum, _, _⟩
          have := length_le_sum_natDegree fs hdeg; have := j.isLt; omega)) := by
  rcases hrcf with ⟨hmonic, hdeg, hsum, hchain, hsim⟩
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hPAQ₀⟩ := (isConj_iff_charmatrix_equiv _ _).mp hsim
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hSNF₁⟩ := charmatrix_companionBlockDiag_snf fs hmonic hdeg
  let e : Fin (fs.map Polynomial.natDegree).sum ≃ Fin n := finCongr hsum
  let P₁' := P₁.submatrix e.symm e.symm
  let Q₁' := Q₁.submatrix e.symm e.symm
  refine ⟨P₁' * P₀, Q₀ * Q₁',
    by rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self]; exact hP₁.mul hP₀,
    by rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self]; exact hQ₀.mul hQ₁, ?_, ?_⟩
  · have hcm_sub : Matrix.charmatrix
        ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm)) =
        (Matrix.charmatrix (companionBlockDiag fs)).submatrix e.symm e.symm := by
      simpa only [Matrix.reindex_apply, e, finCongr_symm] using
        Matrix.charmatrix_reindex e (M := companionBlockDiag fs)
    rw [show (P₁' * P₀) * Matrix.charmatrix A * (Q₀ * Q₁') =
        P₁' * (P₀ * Matrix.charmatrix A * Q₀) * Q₁' by simp only [Matrix.mul_assoc],
      hPAQ₀, hcm_sub,
      show P₁' * (Matrix.charmatrix (companionBlockDiag fs)).submatrix e.symm e.symm * Q₁' =
        (P₁ * Matrix.charmatrix (companionBlockDiag fs) * Q₁).submatrix e.symm e.symm by
        simp only [P₁', Q₁', ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm],
      hSNF₁]
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq, smithDiagMatrix_min_apply,
        ↓reduceDIte]
      have hval : (e.symm i).val = i.val := rfl
      simp only [hval, hsum]
    · simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ (e.symm.injective.ne hij),
        smithDiagMatrix_min_apply, Fin.val_ne_of_ne hij, ↓reduceDIte]
  · intro i j hij
    by_cases hi : i.val < n - fs.length
    · simp only [hi, ↓reduceDIte, one_dvd]
    · have hj : ¬ j.val < n - fs.length := by have : i.val ≤ j.val := hij; omega
      simp only [hi, hj, ↓reduceDIte]
      exact isChain_dvd_getElem hchain (by have : i.val ≤ j.val := hij; omega) _

private theorem rcfList_unique {F : Type u} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    {fs gs : List (Polynomial F)} (hfs : IsRCFList A fs) (hgs : IsRCFList A gs) : gs = fs := by
  obtain ⟨Pa, Qa, hPa, hQa, hSNFa, hdvda⟩ := isRCFList_charmatrix_snf hgs
  obtain ⟨Pb, Qb, hPb, hQb, hSNFb, hdvdb⟩ := isRCFList_charmatrix_snf hfs
  have hassoc := smithNormalForm_associated_unique hPa hQa hSNFa hdvda hPb hQb hSNFb hdvdb
  rcases hfs with ⟨hfs_monic, hfs_deg, hfs_sum, _, _⟩
  rcases hgs with ⟨hgs_monic, hgs_deg, hgs_sum, _, _⟩
  have hlen_le_g : gs.length ≤ n := by have := length_le_sum_natDegree gs hgs_deg; omega
  have hlen_le_f : fs.length ≤ n := by have := length_le_sum_natDegree fs hfs_deg; omega
  have hdiag_eq : ∀ i : Fin n,
      (if h : i.val < n - gs.length then (1 : Polynomial F)
       else gs[i.val - (n - gs.length)]'(by have := i.isLt; omega)) =
      (if h : i.val < n - fs.length then (1 : Polynomial F)
       else fs[i.val - (n - fs.length)]'(by have := i.isLt; omega)) := fun i =>
    Polynomial.eq_of_monic_of_associated
      (by split_ifs <;> first | exact Polynomial.monic_one | exact hgs_monic _ (List.getElem_mem _))
      (by split_ifs <;> first | exact Polynomial.monic_one | exact hfs_monic _ (List.getElem_mem _))
      (hassoc ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩)
  have hnot_lt : ∀ (l₁ l₂ : List (Polynomial F)),
      (∀ f ∈ l₂, 1 ≤ f.natDegree) → l₁.length ≤ n → l₂.length ≤ n →
      (∀ i : Fin n,
        (if h : i.val < n - l₁.length then (1 : Polynomial F)
         else l₁[i.val - (n - l₁.length)]'(by have := i.isLt; omega)) =
        (if h : i.val < n - l₂.length then (1 : Polynomial F)
         else l₂[i.val - (n - l₂.length)]'(by have := i.isLt; omega))) →
      ¬ l₁.length < l₂.length := fun l₁ l₂ hl₂_deg hl₁_le hl₂_le heq hlt => by
    have h := heq ⟨n - l₂.length, by omega⟩
    simp only [show n - l₂.length < n - l₁.length by omega, lt_irrefl, ↓reduceDIte] at h
    have hdeg1 := hl₂_deg _
      (List.getElem_mem (by omega : n - l₂.length - (n - l₂.length) < l₂.length))
    rw [← h, Polynomial.natDegree_one] at hdeg1
    omega
  have hlen_eq : gs.length = fs.length := le_antisymm
    (not_lt.mp (hnot_lt fs gs hgs_deg hlen_le_f hlen_le_g fun i => (hdiag_eq i).symm))
    (not_lt.mp (hnot_lt gs fs hfs_deg hlen_le_g hlen_le_f hdiag_eq))
  refine List.ext_getElem hlen_eq fun k hkg hkf => ?_
  have h := hdiag_eq ⟨n - gs.length + k, by omega⟩
  simp only [show ¬ n - gs.length + k < n - gs.length by omega,
    show ¬ n - gs.length + k < n - fs.length by omega, ↓reduceDIte] at h
  convert h using 2 <;> omega

/-- Existence and uniqueness of Frobenius's rational canonical form over every field `F`
[Frobenius1878; Frobenius1879] (including `n = 0` with unique `fs = []`). -/
theorem existsUnique_rcfList (F : Type u) [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    ∃! fs : List (Polynomial F), IsRCFList A fs := by
  classical
  obtain ⟨P, Q, s, hP, hQ, hPAQ, hdvd⟩ := exists_smithNormalForm (Matrix.charmatrix A)
  let s' : Fin n → Polynomial F := fun i => s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
  have hprod_assoc := associated_prod_snf_det hP hQ hPAQ
  have hs_ne : ∀ i : Fin n, s' i ≠ 0 := fun i hi =>
    (Matrix.charpoly_monic A).ne_zero ((associated_zero_iff_eq_zero _).mp
      ((Finset.prod_eq_zero (Finset.mem_univ i) hi ▸ hprod_assoc).symm))
  let u : Fin n → (Polynomial F)ˣ := fun i => (Polynomial.isUnit_C.mpr
    (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hs_ne i))).isUnit).unit
  let d' : Fin n → Polynomial F := fun i => (u i : Polynomial F) * s' i
  have hd'_monic : ∀ i : Fin n, (d' i).Monic := fun i => by
    simp only [d', u, IsUnit.unit_spec, Polynomial.Monic, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (hs_ne i))]
  have hd'_assoc : ∀ i : Fin n, Associated (s' i) (d' i) := fun i => ⟨u i, mul_comm _ _⟩
  have hd'_dvd : ∀ i j : Fin n, i ≤ j → d' i ∣ d' j := fun i j hij =>
    (hd'_assoc i).symm.dvd.trans ((hdvd _ _ hij).trans (hd'_assoc j).dvd)
  have hprod_d' : (∏ i : Fin n, d' i) = A.charpoly :=
    Polynomial.eq_of_monic_of_associated
      (Polynomial.monic_prod_of_monic _ _ fun i _ => hd'_monic i) (Matrix.charpoly_monic A)
      ((Associated.prod Finset.univ d' s' fun i _ => (hd'_assoc i).symm).trans hprod_assoc)
  have hsum_d' : ∑ i : Fin n, (d' i).natDegree = n := by
    simpa only [Polynomial.natDegree_prod _ _ (fun i _ => (hd'_monic i).ne_zero),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
      congrArg Polynomial.natDegree hprod_d'
  let l : List (Polynomial F) := List.ofFn d'
  let pref := l.takeWhile (fun p => decide (p = 1))
  let fs := l.dropWhile (fun p => decide (p = 1))
  have hl_split : pref ++ fs = l := List.takeWhile_append_dropWhile
  have hpref_one : ∀ p ∈ pref, p = 1 := fun p hp =>
    of_decide_eq_true (List.mem_takeWhile_imp (p := fun q : Polynomial F => decide (q = 1)) hp)
  have hfs_chain : fs.IsChain (· ∣ ·) :=
    (List.isChain_iff_getElem.mpr fun i _ => by
      simp only [l, List.getElem_ofFn]
      exact hd'_dvd _ _ (Nat.le_succ i)).suffix
      (hl_split ▸ List.suffix_append pref fs)
  have hfs_monic : ∀ f ∈ fs, f.Monic := fun f hf =>
    let ⟨j, hj⟩ := List.mem_ofFn.mp (hl_split ▸ List.mem_append_right pref hf)
    hj ▸ hd'_monic j
  have hfs_deg : ∀ f ∈ fs, 1 ≤ f.natDegree := fun f hf => by
    by_contra h0
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hfs_monic f hf) (by omega)
    obtain ⟨f₀, rest, hfs_eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hf)
    have hf₀_ne : f₀ ≠ 1 := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using
        List.find?_some ((List.find?_not_eq_head?_dropWhile _ l).trans (congrArg List.head? hfs_eq))
    rw [hfs_eq] at hf hfs_chain
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact hf₀_ne hf1
    · exact hf₀_ne (Polynomial.eq_one_of_monic_natDegree_zero
        (hfs_monic f₀ (hfs_eq ▸ List.mem_cons_self ..))
        (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one
          (hf1 ▸ (List.pairwise_cons.mp hfs_chain.pairwise).1 f hmem))))
  have hfs_sum : (fs.map Polynomial.natDegree).sum = n := by
    have h := congrArg (fun xs => (xs.map Polynomial.natDegree).sum) hl_split
    rwa [List.map_append, List.sum_append,
      List.sum_eq_zero fun x hx =>
        let ⟨p, hp, hpe⟩ := List.mem_map.mp hx
        hpe ▸ hpref_one p hp ▸ Polynomial.natDegree_one,
      zero_add, show l.map Polynomial.natDegree = List.ofFn (fun i => (d' i).natDegree) from
        List.map_ofFn, List.sum_ofFn, hsum_d'] at h
  have hsim : IsConj A
      ((companionBlockDiag fs).submatrix (finCongr hfs_sum.symm) (finCongr hfs_sum.symm)) := by
    rw [isConj_iff_charmatrix_equiv]
    obtain ⟨P₁, hP₁, h1⟩ := diagonal_unit_scale hP hPAQ u fun _ => rfl
    obtain ⟨P₂, Q₂, hP₂, hQ₂, h2⟩ := charmatrix_companionBlockDiag_snf fs hfs_monic hfs_deg
    let e := finCongr hfs_sum
    have h2' : (P₂.reindex e e) * Matrix.charmatrix ((companionBlockDiag fs).reindex e e) *
        (Q₂.reindex e e) = Matrix.diagonal d' := by
      rw [Matrix.charmatrix_reindex]
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm, h2]
      refine Matrix.ext fun i j => ?_
      by_cases hij : i = j
      · subst hij
        have hlen_split : pref.length + fs.length = n := by
          simpa only [l, List.length_append, List.length_ofFn] using congrArg List.length hl_split
        have hget : (pref ++ fs)[i.val]'(Nat.lt_of_lt_of_eq i.isLt
            (List.length_append.trans hlen_split).symm) = d' i := by
          simp only [hl_split, l, List.getElem_ofFn, Fin.eta]
        simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_eq, e, finCongr_symm,
          finCongr_apply, Fin.val_cast, hfs_sum, show n - fs.length = pref.length by omega]
        rw [← hget, List.getElem_append]
        split_ifs with h1
        · exact (hpref_one _ (List.getElem_mem _)).symm
        · rfl
      · simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ (e.symm.injective.ne hij),
          Matrix.diagonal_apply_ne _ hij]
    obtain ⟨uP, huP⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr
      ((Matrix.det_reindex_self e P₂).symm ▸ hP₂)
    obtain ⟨uQ, huQ⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr
      ((Matrix.det_reindex_self e Q₂).symm ▸ hQ₂)
    refine ⟨uP⁻¹.val * P₁, Q * uQ⁻¹.val,
      (Matrix.det_mul _ P₁).symm ▸ ((Matrix.isUnit_iff_isUnit_det _).mp uP⁻¹.isUnit).mul hP₁,
      (Matrix.det_mul Q _).symm ▸ hQ.mul ((Matrix.isUnit_iff_isUnit_det _).mp uQ⁻¹.isUnit), ?_⟩
    rw [show uP⁻¹.val * P₁ * Matrix.charmatrix A * (Q * uQ⁻¹.val) =
        uP⁻¹.val * (P₁ * Matrix.charmatrix A * Q) * uQ⁻¹.val by simp only [Matrix.mul_assoc],
      h1, ← h2', ← huP, ← huQ, ← Matrix.mul_assoc uP⁻¹.val, ← Matrix.mul_assoc uP⁻¹.val,
      uP.inv_mul, Matrix.one_mul, Matrix.mul_assoc, uQ.mul_inv, Matrix.mul_one]
    rfl
  exact ⟨fs, ⟨hfs_monic, hfs_deg, hfs_sum, hfs_chain, hsim⟩,
    fun gs hgs => rcfList_unique ⟨hfs_monic, hfs_deg, hfs_sum, hfs_chain, hsim⟩ hgs⟩

/-- Canonical list of non-unit monic Frobenius invariant factors of `A` over `F`. -/
@[expose] noncomputable def invariantFactors (F : Type u) [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : List (Polynomial F) :=
  (existsUnique_rcfList F A).choose

private def conjAlgEquiv {F : Type u} [CommRing F] {n : ℕ}
    (c : (Matrix (Fin n) (Fin n) F)ˣ) :
    Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix (Fin n) (Fin n) F where
  toFun X := c.val * X * c⁻¹.val
  invFun Y := c⁻¹.val * Y * c.val
  left_inv X := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc c⁻¹.val c.val, Units.inv_mul,
      Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc c.val c⁻¹.val, Units.mul_inv,
      Matrix.one_mul, Matrix.mul_one]
  map_mul' X Y := by
    calc c.val * (X * Y) * c⁻¹.val
        = c.val * X * (c⁻¹.val * c.val) * Y * c⁻¹.val := by
          rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (c.val * X * c⁻¹.val) * (c.val * Y * c⁻¹.val) := by simp only [Matrix.mul_assoc]
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Every matrix `A : Matrix (Fin n) (Fin n) F` is conjugate via an `F`-algebra equivalence to the
sigma-indexed `Matrix.blockDiagonal'` of companion matrices for `invariantFactors F A`. -/
theorem exists_algEquiv_blockDiagonal'_companionMat (F : Type u) [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    let fs := invariantFactors F A
    let ι := (k : Fin fs.length) × Fin (fs[k.val]'(k.isLt)).natDegree
    ∃ φ : Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix ι ι F,
      φ A = Matrix.blockDiagonal' fun k : Fin fs.length =>
        companionMat (fs[k.val]'(k.isLt)).natDegree (fs[k.val]'(k.isLt)) := by
  dsimp only
  set fs := invariantFactors F A
  have hrcf : IsRCFList A fs := (existsUnique_rcfList F A).choose_spec.left
  rcases hrcf with ⟨_, _, hsum, _, c, hc⟩
  let e : ((k : Fin fs.length) × Fin (fs[k.val]'(k.isLt)).natDegree) ≃ Fin n :=
    (finSigmaFinEquiv.trans (finCongr (fin_sum_natDegree_eq_sum_map fs))).trans (finCongr hsum)
  refine ⟨(conjAlgEquiv c).trans (Matrix.reindexAlgEquiv F F e.symm), ?_⟩
  have h1 : conjAlgEquiv c A =
      (companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm) := by
    change c.val * A * c⁻¹.val = _
    rw [hc.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  change Matrix.reindex e.symm e.symm (conjAlgEquiv c A) = _
  rw [h1, companionBlockDiag, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  simp only [Matrix.submatrix_apply, Function.comp_apply, e, Equiv.symm_symm, Equiv.trans_apply]
  congr 1
  · exact (finSigmaFinEquiv.trans (finCongr (fin_sum_natDegree_eq_sum_map fs))).symm_apply_apply _
  · exact (finSigmaFinEquiv.trans (finCongr (fin_sum_natDegree_eq_sum_map fs))).symm_apply_apply _

/-- Complete specification of `invariantFactors F A` [Frobenius1878; Frobenius1879]: RCF validity,
product `= A.charpoly`, and last invariant factor `= minpoly F A` (for `1 ≤ n`). -/
theorem invariantFactors_spec (F : Type u) [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    IsRCFList A (invariantFactors F A) ∧
    (invariantFactors F A).prod = A.charpoly ∧
    (1 ≤ n → (invariantFactors F A).getLast? = some (minpoly F A)) := by
  have hrcf : IsRCFList A (invariantFactors F A) := (existsUnique_rcfList F A).choose_spec.left
  set fs := invariantFactors F A
  obtain ⟨φ, hφA⟩ := exists_algEquiv_blockDiagonal'_companionMat F A
  rcases hrcf with ⟨hmonic, hdeg, hsum, hchain, hsim⟩
  let Cblk : ∀ k : Fin fs.length, Matrix (Fin (fs[k.val]'(k.isLt)).natDegree)
      (Fin (fs[k.val]'(k.isLt)).natDegree) F :=
    fun k => companionMat (fs[k.val]'(k.isLt)).natDegree (fs[k.val]'(k.isLt))
  have hcp : fs.prod = A.charpoly := by
    rcases hsim with ⟨c, hc⟩
    have hsim_cp : A.charpoly =
        ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm)).charpoly := by
      have hB : (companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm) =
          c.val * A * c⁻¹.val := by
        rw [hc.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      rw [hB, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [hsim_cp, Matrix.charpoly, companionBlockDiag,
      show ((Matrix.blockDiagonal' Cblk).reindex _ _).submatrix (finCongr hsum.symm)
        (finCongr hsum.symm) = (Matrix.blockDiagonal' Cblk).reindex
          ((finSigmaFinEquiv.trans (finCongr (fin_sum_natDegree_eq_sum_map fs))).trans
            (finCongr hsum))
          ((finSigmaFinEquiv.trans (finCongr (fin_sum_natDegree_eq_sum_map fs))).trans
            (finCongr hsum)) from rfl,
      Matrix.charmatrix_reindex, Matrix.det_reindex_self, charmatrix_blockDiagonal',
      det_blockDiagonal']
    have hprod : ∏ k : Fin fs.length, (Matrix.charmatrix (Cblk k)).det =
        ∏ k : Fin fs.length, fs[k.val]'(k.isLt) :=
      Finset.prod_congr rfl fun k _ =>
        (charpoly_and_minpoly_companionMat (hmonic _ (List.getElem_mem k.isLt)) rfl).left
    rw [hprod, ← List.prod_ofFn]
    congr 1
    exact List.ext_getElem List.length_ofFn.symm fun i _ _ => by simp only [List.getElem_ofFn]
  refine ⟨⟨hmonic, hdeg, hsum, hchain, hsim⟩, hcp, fun hn => ?_⟩
  have hne : fs ≠ [] := fun h0 => by rw [h0, List.map_nil, List.sum_nil] at hsum; omega
  rw [List.getLast?_eq_some_getLast hne]
  congr 1
  rw [← minpoly.algEquiv_eq φ A, hφA]
  set g := fs.getLast hne
  have hg_eq : g = fs[fs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) :=
    List.getLast_eq_getElem hne
  refine minpoly.unique' F (Matrix.blockDiagonal' Cblk) (hmonic g (List.getLast_mem hne)) ?_
    fun q hq => or_iff_not_imp_left.mpr fun hq0 haeval => ?_
  · rw [aeval_blockDiagonal', ← Matrix.blockDiagonal'_zero]
    congr 1
    funext k
    obtain ⟨r, hr⟩ := hg_eq ▸ isChain_dvd_getElem hchain (by omega : k.val ≤ fs.length - 1) _
    rw [hr, map_mul, aeval_companionMat_self (hdeg _ (List.getElem_mem k.isLt))
      (hmonic _ (List.getElem_mem k.isLt)) rfl, zero_mul]
    rfl
  · rw [aeval_blockDiagonal'] at haeval
    let k₀ : Fin fs.length :=
      ⟨fs.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one⟩
    have haeval_k : Polynomial.aeval (Cblk k₀) q = 0 := Matrix.ext fun i j => by
      have := congrFun (congrFun haeval ⟨k₀, i⟩) ⟨k₀, j⟩
      simpa only [Matrix.blockDiagonal'_apply_eq, Matrix.zero_apply] using this
    have hdvd : g ∣ q := by
      have hd := minpoly.dvd F (Cblk k₀) haeval_k
      rwa [(charpoly_and_minpoly_companionMat (hmonic _ (List.getElem_mem k₀.isLt)) rfl).right,
        ← hg_eq] at hd
    exact not_lt_of_ge (Polynomial.degree_le_of_dvd hdvd hq0) hq

/-- Frobenius matrix-similarity classification (`iff`) [Frobenius1878; Frobenius1879]: two matrices
over `F` are similar (`IsConj`) iff they have identical invariant-factor lists. -/
theorem isConj_iff_invariantFactors_eq (F : Type u) [Field F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) :
    IsConj A B ↔ invariantFactors F A = invariantFactors F B := by
  have hA := (invariantFactors_spec F A).left
  have hB := (invariantFactors_spec F B).left
  constructor
  · intro hsim
    rcases hA with ⟨hmonic, hdeg, hsum, hchain, hAsim⟩
    exact ((existsUnique_rcfList F B).unique hB
      ⟨hmonic, hdeg, hsum, hchain, hsim.symm.trans hAsim⟩).symm
  · intro heq
    rcases hA with ⟨_, _, hsumA, _, hAsim⟩
    rcases hB with ⟨_, _, hsumB, _, hBsim⟩
    have hmat : ∀ (fs₁ fs₂ : List (Polynomial F))
        (hs₁ : (fs₁.map Polynomial.natDegree).sum = n)
        (hs₂ : (fs₂.map Polynomial.natDegree).sum = n), fs₁ = fs₂ →
        (companionBlockDiag fs₁).submatrix (finCongr hs₁.symm) (finCongr hs₁.symm) =
        (companionBlockDiag fs₂).submatrix (finCongr hs₂.symm) (finCongr hs₂.symm) := by
      rintro fs₁ _ hs₁ hs₂ rfl; rfl
    rw [hmat _ _ hsumA hsumB heq] at hAsim
    exact hAsim.trans hBsim.symm

private theorem isConj_map {F : Type u} {K : Type v} [CommRing F] [CommRing K]
    (φ : F →+* K) {n : ℕ} {A B : Matrix (Fin n) (Fin n) F} (h : IsConj A B) :
    IsConj (A.map φ) (B.map φ) := by
  rcases h with ⟨c, hc⟩
  exact ⟨Units.map (RingHom.mapMatrix φ).toMonoidHom c, by
    change c.val.map φ * A.map φ = B.map φ * c.val.map φ
    rw [← Matrix.map_mul, ← Matrix.map_mul, hc.eq]⟩

private theorem companionBlockDiag_map {F : Type u} {K : Type v} [Field F] [Field K]
    (φ : F →+* K) (fs : List (Polynomial F))
    (hsum : ((fs.map (Polynomial.map φ)).map Polynomial.natDegree).sum =
      (fs.map Polynomial.natDegree).sum) :
    (companionBlockDiag (fs.map (Polynomial.map φ))).submatrix
        (finCongr hsum.symm) (finCongr hsum.symm) =
      (companionBlockDiag fs).map φ := by
  let fs' := fs.map (Polynomial.map φ)
  have hdeg_eq : ∀ k : Fin fs.length,
      (fs'[k.val]'(by simp only [fs', List.length_map, k.isLt])).natDegree =
        (fs[k.val]'(k.isLt)).natDegree := fun k => by
    simp only [fs', List.getElem_map]
    exact Polynomial.natDegree_map_eq_of_injective φ.injective _
  let e₁ : ((k : Fin fs.length) × Fin (fs[k.val]'(k.isLt)).natDegree) ≃
      Fin (fs.map Polynomial.natDegree).sum :=
    finSigmaFinEquiv.trans (finCongr (fin_sum_natDegree_eq_sum_map fs))
  let e₂ : ((k : Fin fs'.length) × Fin (fs'[k.val]'(k.isLt)).natDegree) ≃
      Fin (fs.map Polynomial.natDegree).sum :=
    (finSigmaFinEquiv.trans (finCongr (fin_sum_natDegree_eq_sum_map fs'))).trans (finCongr hsum)
  let σ : ((k : Fin fs.length) × Fin (fs[k.val]'(k.isLt)).natDegree) ≃
      ((k : Fin fs'.length) × Fin (fs'[k.val]'(k.isLt)).natDegree) :=
    { toFun := fun ⟨k, i⟩ => ⟨⟨k.val, by simp only [fs', List.length_map, k.isLt]⟩,
        Fin.cast (hdeg_eq k).symm i⟩
      invFun := fun ⟨k, i⟩ => ⟨⟨k.val, by simpa only [fs', List.length_map] using k.isLt⟩,
        Fin.cast (hdeg_eq ⟨k.val, by simpa only [fs', List.length_map] using k.isLt⟩) i⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have he_compat : ∀ p, e₂ (σ p) = e₁ p := fun ⟨k, i⟩ => Fin.ext (by
    simp only [e₁, e₂, σ, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast,
      finSigmaFinEquiv_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ => hdeg_eq ⟨j.val, lt_trans j.isLt k.isLt⟩)
  ext a b
  obtain ⟨⟨k₁, i⟩, rfl⟩ := e₁.surjective a
  obtain ⟨⟨k₂, j⟩, rfl⟩ := e₁.surjective b
  have h1 : e₂.symm (e₁ ⟨k₁, i⟩) = σ ⟨k₁, i⟩ :=
    e₂.injective (by rw [e₂.apply_symm_apply, he_compat])
  have h2 : e₂.symm (e₁ ⟨k₂, j⟩) = σ ⟨k₂, j⟩ :=
    e₂.injective (by rw [e₂.apply_symm_apply, he_compat])
  simp only [companionBlockDiag, Matrix.reindex_apply, Matrix.map_apply, Matrix.submatrix_apply]
  change Matrix.blockDiagonal' _ (e₂.symm (e₁ ⟨k₁, i⟩)) (e₂.symm (e₁ ⟨k₂, j⟩)) =
    φ (Matrix.blockDiagonal' _ (e₁.symm (e₁ ⟨k₁, i⟩)) (e₁.symm (e₁ ⟨k₂, j⟩)))
  rw [h1, h2, e₁.symm_apply_apply, e₁.symm_apply_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [σ, Equiv.coe_fn_mk, Matrix.blockDiagonal'_apply_eq, companionMat, Matrix.of_apply,
      Fin.val_cast, map_add, apply_ite φ, map_one, map_zero, map_neg, fs', List.getElem_map,
      Polynomial.natDegree_map_eq_of_injective φ.injective, Polynomial.coeff_map]
  · have hne : (σ ⟨k₁, i⟩).fst ≠ (σ ⟨k₂, j⟩).fst := fun h =>
      hk (Fin.ext (congrArg (Fin.val (n := fs'.length)) h))
    simp only [Matrix.blockDiagonal'_apply_ne _ _ _ hne, Matrix.blockDiagonal'_apply_ne _ _ _ hk,
      map_zero]

/-- Noether–Deuring / Frobenius field-extension similarity descent (`iff`) [Frobenius1878;
Frobenius1879]: for every field extension `K / F` (finite or infinite, separable or inseparable),
`A` and `B` are similar (`IsConj`) over `K` iff they are similar over `F`. -/
theorem isConj_map_iff (F : Type u) (K : Type v) [Field F] [Field K] [Algebra F K]
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    IsConj (A.map (algebraMap F K)) (B.map (algebraMap F K)) ↔ IsConj A B := by
  let φ : F →+* K := algebraMap F K
  have hinv_map : ∀ M : Matrix (Fin n) (Fin n) F,
      invariantFactors K (M.map φ) = (invariantFactors F M).map (Polynomial.map φ) := fun M => by
    rcases (invariantFactors_spec F M).left with ⟨hmonic, hdeg, hsum, hchain, hsim⟩
    set fs := invariantFactors F M
    have hmonic' : ∀ g ∈ fs.map (Polynomial.map φ), g.Monic := fun g hg => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg; exact (hmonic f hf).map φ
    have hdeg' : ∀ g ∈ fs.map (Polynomial.map φ), 1 ≤ g.natDegree := fun g hg => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      rw [Polynomial.natDegree_map_eq_of_injective φ.injective]; exact hdeg f hf
    have hsum' : ((fs.map (Polynomial.map φ)).map Polynomial.natDegree).sum = n := by
      rw [List.map_map]
      have hcongr : fs.map (Polynomial.natDegree ∘ Polynomial.map φ) =
          fs.map Polynomial.natDegree :=
        List.map_congr_left fun f _ => Polynomial.natDegree_map_eq_of_injective φ.injective f
      rw [hcongr, hsum]
    have hchain' : (fs.map (Polynomial.map φ)).IsChain (· ∣ ·) :=
      List.isChain_iff_getElem.mpr fun i hi => by
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact Polynomial.map_dvd φ ((List.isChain_iff_getElem.mp hchain) i hi)
    have hsim' : IsConj (M.map φ)
        ((companionBlockDiag (fs.map (Polynomial.map φ))).submatrix
          (finCongr hsum'.symm) (finCongr hsum'.symm)) := by
      have h1 := isConj_map φ hsim
      have hcb := companionBlockDiag_map φ fs (hsum'.trans hsum.symm)
      have hsub : ((companionBlockDiag fs).submatrix (finCongr hsum.symm)
          (finCongr hsum.symm)).map φ =
          (companionBlockDiag (fs.map (Polynomial.map φ))).submatrix
            (finCongr hsum'.symm) (finCongr hsum'.symm) := Matrix.ext fun i j => by
        have h := congrFun (congrFun hcb (finCongr hsum.symm i)) (finCongr hsum.symm j)
        simp only [Matrix.map_apply, Matrix.submatrix_apply, finCongr_apply] at h ⊢
        rw [← h]
        rfl
      rwa [hsub] at h1
    exact (existsUnique_rcfList K (M.map φ)).unique
      (invariantFactors_spec K (M.map φ)).left ⟨hmonic', hdeg', hsum', hchain', hsim'⟩
  rw [isConj_iff_invariantFactors_eq K, isConj_iff_invariantFactors_eq F, hinv_map A, hinv_map B]
  exact (List.map_injective_iff.mpr (Polynomial.map_injective φ φ.injective)).eq_iff

private def intertwinerSubmodule {F : Type u} [Field F] {d₁ d₂ : ℕ}
    (C₁ : Matrix (Fin d₁) (Fin d₁) F) (C₂ : Matrix (Fin d₂) (Fin d₂) F) :
    Submodule F (Matrix (Fin d₁) (Fin d₂) F) where
  carrier := {Y | C₁ * Y = Y * C₂}
  add_mem' := fun {X Y} hX hY => by
    change C₁ * (X + Y) = (X + Y) * C₂; rw [Matrix.mul_add, Matrix.add_mul, hX, hY]
  zero_mem' := by change C₁ * 0 = 0 * C₂; rw [Matrix.mul_zero, Matrix.zero_mul]
  smul_mem' := fun c {X} hX => by
    change C₁ * (c • X) = (c • X) * C₂; rw [Matrix.mul_smul, Matrix.smul_mul, hX]

private theorem finrank_intertwiner_companionMat {F : Type u} [Field F] {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) {f₁ f₂ : Polynomial F}
    (hf₁ : f₁.Monic) (hf₂ : f₂.Monic) (hdeg₁ : f₁.natDegree = d₁) (hdeg₂ : f₂.natDegree = d₂)
    (hdvd : f₁ ∣ f₂ ∨ f₂ ∣ f₁) :
    Module.finrank F (intertwinerSubmodule (companionMat d₁ f₁) (companionMat d₂ f₂)) =
      min d₁ d₂ := by
  set C₁ := companionMat d₁ f₁
  set C₂ := companionMat d₂ f₂
  let K : Submodule F (Fin d₁ → F) := LinearMap.ker (Polynomial.aeval C₁ f₂).mulVecLin
  have hcol_rec : ∀ (Y : Matrix (Fin d₁) (Fin d₂) F), C₁ * Y = Y * C₂ → ∀ j : Fin d₂,
      Y.mulVec (Pi.single j 1) = (C₁ ^ j.val).mulVec (Y.mulVec (Pi.single ⟨0, hd₂⟩ 1)) :=
    fun Y hY ⟨j, hj⟩ => by
      induction j with
      | zero => simp only [pow_zero, Matrix.one_mulVec]
      | succ j ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih (Nat.lt_of_succ_lt hj), Matrix.mulVec_mulVec,
          hY, ← Matrix.mulVec_mulVec, companionMat_mulVec_single_lt f₂ j hj]
  have hsum_aeval : ∀ v : Fin d₁ → F, (Polynomial.aeval C₁ f₂).mulVec v =
      (C₁ ^ d₂).mulVec v + ∑ j : Fin d₂, f₂.coeff j.val • (C₁ ^ j.val).mulVec v := fun v => by
    conv_lhs => rw [monic_eq_X_pow_add_sum hf₂ hdeg₂]
    simp only [map_add, map_pow, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.add_mulVec,
      Matrix.sum_mulVec, Matrix.smul_mulVec, ← Fin.sum_univ_eq_sum_range]
  have hY_coeff : ∀ (Y : Matrix (Fin d₁) (Fin d₂) F) (v : Fin d₁ → F),
      (∀ c : Fin d₂, Y.mulVec (Pi.single c 1) = (C₁ ^ c.val).mulVec v) →
      Y.mulVec (fun c : Fin d₂ => -f₂.coeff c.val) =
        -(∑ c : Fin d₂, f₂.coeff c.val • (C₁ ^ c.val).mulVec v) := fun Y v hcol => by
    rw [pi_eq_sum_univ' (fun c : Fin d₂ => -f₂.coeff c.val), Matrix.mulVec_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mulVec_smul, hcol c, neg_smul]
  let φ : intertwinerSubmodule C₁ C₂ ≃ₗ[F] K :=
    { toFun := fun Y => ⟨Y.val.mulVec (Pi.single ⟨0, hd₂⟩ 1), by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hsum_aeval,
          show C₁ ^ d₂ = C₁ * C₁ ^ (d₂ - 1) by rw [← pow_succ', Nat.sub_add_cancel hd₂],
          ← Matrix.mulVec_mulVec, ← hcol_rec Y.val Y.property ⟨d₂ - 1, by omega⟩,
          Matrix.mulVec_mulVec, Y.property, ← Matrix.mulVec_mulVec, companionMat_mulVec_last hd₂ f₂,
          hY_coeff Y.val _ (hcol_rec Y.val Y.property), neg_add_cancel]⟩
      invFun := fun v => ⟨Matrix.of fun i j => ((C₁ ^ j.val).mulVec v.val) i, by
        let Y : Matrix (Fin d₁) (Fin d₂) F := Matrix.of fun i j => ((C₁ ^ j.val).mulVec v.val) i
        have hcol_v : ∀ c, Y.mulVec (Pi.single c 1) = (C₁ ^ c.val).mulVec v.val :=
          Matrix.mulVec_single_one Y
        refine Matrix.ext fun i j => congrFun (?_ : (C₁ * Y).col j = (Y * C₂).col j) i
        rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hcol_v j]
        by_cases hj : j.val + 1 < d₂
        · rw [companionMat_mulVec_single_lt f₂ j.val hj, hcol_v ⟨j.val + 1, hj⟩,
            Matrix.mulVec_mulVec, ← pow_succ']
        · have hj_eq : j = ⟨d₂ - 1, by omega⟩ := Fin.ext (Nat.le_antisymm
            (Nat.le_sub_one_of_lt j.isLt) (Nat.sub_le_of_le_add (not_lt.mp hj)))
          rw [hj_eq, companionMat_mulVec_last hd₂ f₂, hY_coeff Y v.val hcol_v,
            Matrix.mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel hd₂]
          exact eq_neg_of_add_eq_zero_left (hsum_aeval v.val ▸ v.property)⟩
      map_add' := fun X Y => Subtype.ext (Matrix.add_mulVec X.val Y.val _)
      map_smul' := fun c Y => Subtype.ext (Matrix.smul_mulVec c Y.val _)
      left_inv := fun Y => Subtype.ext (Matrix.ext fun i j => by
        simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.of_apply] using
          (congrFun (hcol_rec Y.val Y.property j) i).symm)
      right_inv := fun v => Subtype.ext (funext fun i => by
        simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.of_apply, pow_zero,
          Matrix.one_mulVec]) }
  rw [LinearEquiv.finrank_eq φ]
  rcases hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [Nat.min_eq_left (hdeg₁ ▸ hdeg₂ ▸ Polynomial.natDegree_le_of_dvd ⟨q, hq⟩ hf₂.ne_zero),
      show K = ⊤ from eq_top_iff.mpr fun v _ => by
        simp only [K, C₁, LinearMap.mem_ker, Matrix.mulVecLin_apply, hq, map_mul,
          aeval_companionMat_self hd₁ hf₁ hdeg₁, zero_mul, Matrix.zero_mulVec],
      finrank_top, Module.finrank_fin_fun]
  · have hle : d₂ ≤ d₁ := hdeg₁ ▸ hdeg₂ ▸ Polynomial.natDegree_le_of_dvd ⟨q, hq⟩ hf₁.ne_zero
    have hq_ne : q ≠ 0 := fun h0 => hf₁.ne_zero (by rw [hq, h0, mul_zero])
    have hmul_deg : ∀ g : Polynomial F,
        q * g ∈ Polynomial.degreeLT F d₁ ↔ g ∈ Polynomial.degreeLT F d₂ := fun g => by
      rw [Polynomial.mem_degreeLT, Polynomial.mem_degreeLT, Polynomial.degree_mul,
        Polynomial.degree_eq_natDegree hq_ne,
        show q.natDegree = d₁ - d₂ from
          Nat.eq_sub_of_add_eq' (by rw [← hdeg₂, ← hf₂.natDegree_mul' hq_ne, ← hq, hdeg₁]),
        show (d₁ : WithBot ℕ) = ((d₁ - d₂ : ℕ) : WithBot ℕ) + (d₂ : WithBot ℕ) by
          exact_mod_cast (Nat.sub_add_cancel hle).symm]
      exact WithBot.add_lt_add_iff_left WithBot.coe_ne_bot
    let ψ : Polynomial.degreeLT F d₂ →ₗ[F] K :=
      { toFun := fun h => ⟨(Polynomial.aeval C₁ (q * h.val)).mulVec (Pi.single ⟨0, hd₁⟩ 1), by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul,
            ← mul_assoc, ← hq, map_mul, aeval_companionMat_self hd₁ hf₁ hdeg₁, zero_mul,
            Matrix.zero_mulVec]⟩
        map_add' := fun _ _ => Subtype.ext (by
          simp only [Submodule.coe_add, mul_add, map_add, Matrix.add_mulVec])
        map_smul' := fun _ _ => Subtype.ext (by
          simp only [Submodule.coe_smul, mul_smul_comm, map_smul, Matrix.smul_mulVec,
            RingHom.id_apply]) }
    rw [Nat.min_eq_right hle, ← LinearEquiv.finrank_eq (LinearEquiv.ofBijective ψ ⟨fun a b hab => by
          have hmem := (hmul_deg (a - b).val).mpr (a - b).property
          have hqh0 := (Polynomial.degreeLTEquiv_eq_zero_iff_eq_zero hmem).mp <|
            (aeval_companionMat_mulVec_single_zero hd₁ f₁ hmem).symm.trans
              (congrArg Subtype.val (show ψ (a - b) = 0 by rw [map_sub, hab, sub_self]))
          exact sub_eq_zero.mp (Subtype.ext ((mul_eq_zero.mp hqh0).resolve_left hq_ne)),
        fun ⟨v, hv⟩ => by
          let p := (Polynomial.degreeLTEquiv F d₁).symm v
          have hpv := (aeval_companionMat_mulVec_single_zero hd₁ f₁ p.property).trans
            ((Polynomial.degreeLTEquiv F d₁).apply_symm_apply v)
          obtain ⟨r, hr⟩ : f₁ ∣ f₂ * p.val := (charpoly_and_minpoly_companionMat hf₁ hdeg₁).right ▸
            minpoly.dvd F C₁ (aeval_companionMat_eq_zero_of_mulVec_zero hd₁ f₁ _
              (by simpa only [map_mul, ← Matrix.mulVec_mulVec, hpv, Matrix.mulVecLin_apply] using
                LinearMap.mem_ker.mp hv))
          have hh : q * r = p.val := mul_left_cancel₀ hf₂.ne_zero (by rw [← mul_assoc, ← hq, hr])
          exact ⟨⟨r, (hmul_deg r).mp (hh ▸ p.property)⟩,
            Subtype.ext (show (Polynomial.aeval C₁ (q * r)).mulVec _ = v from hh ▸ hpv)⟩⟩),
      LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv F d₂), Module.finrank_fin_fun]

/-- Frobenius's exact centralizer dimension formula [Frobenius1878] for
`Subalgebra.centralizer F ({A} : Set (Matrix (Fin n) (Fin n) F))` in terms of the degrees of the
invariant factors of `A` (valid for all `n ≥ 0`). -/
theorem finrank_matrixCentralizer (F : Type u) [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    let fs := invariantFactors F A
    Module.finrank F (Subalgebra.centralizer F ({A} : Set (Matrix (Fin n) (Fin n) F))) =
      ∑ k : Fin fs.length, (2 * (fs.length - 1 - k.val) + 1) * (fs[k.val]'(k.isLt)).natDegree := by
  dsimp only
  set fs := invariantFactors F A
  rcases (invariantFactors_spec F A).left with ⟨hmonic, hdeg, _, hchain, _⟩
  obtain ⟨φ, hφA⟩ := exists_algEquiv_blockDiagonal'_companionMat F A
  let d : Fin fs.length → ℕ := fun k => (fs[k.val]'(k.isLt)).natDegree
  let ι := (k : Fin fs.length) × Fin (d k)
  let Cblk : ∀ k : Fin fs.length, Matrix (Fin (d k)) (Fin (d k)) F :=
    fun k => companionMat (d k) (fs[k.val]'(k.isLt))
  let C : Matrix ι ι F := Matrix.blockDiagonal' Cblk
  have hmap_cent : Subalgebra.map φ.toAlgHom
      (Subalgebra.centralizer F ({A} : Set (Matrix (Fin n) (Fin n) F))) =
      Subalgebra.centralizer F ({C} : Set (Matrix ι ι F)) := by
    ext Y
    simp only [Subalgebra.mem_map, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff,
      forall_eq, AlgEquiv.coe_toAlgHom]
    exact ⟨fun ⟨X, hX, hXY⟩ => by
        rw [← hXY, show C = φ A from hφA.symm, ← map_mul, ← map_mul, hX],
      fun hY => ⟨φ.symm Y, φ.injective (by
        rw [map_mul, map_mul, show φ A = C from hφA, φ.apply_symm_apply, hY]),
        φ.apply_symm_apply Y⟩⟩
  rw [(Subalgebra.equivMapOfInjective _ φ.toAlgHom φ.injective).toLinearEquiv.finrank_eq,
    hmap_cent]
  have hCmul : ∀ (M : Matrix ι ι F) (i j : Fin fs.length) (r : Fin (d i)) (c : Fin (d j)),
      (C * M) ⟨i, r⟩ ⟨j, c⟩ = ∑ y : Fin (d i), Cblk i r y * M ⟨i, y⟩ ⟨j, c⟩ := fun M i j r c => by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact Finset.sum_congr rfl fun y _ => by simp only [C, Matrix.blockDiagonal'_apply_eq]
    · intro x _ hxi
      exact Finset.sum_eq_zero fun y _ => by
        simp only [C, Matrix.blockDiagonal'_apply_ne _ _ _ hxi.symm, zero_mul]
  have hmulC : ∀ (M : Matrix ι ι F) (i j : Fin fs.length) (r : Fin (d i)) (c : Fin (d j)),
      (M * C) ⟨i, r⟩ ⟨j, c⟩ = ∑ y : Fin (d j), M ⟨i, r⟩ ⟨j, y⟩ * Cblk j y c := fun M i j r c => by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · exact Finset.sum_congr rfl fun y _ => by simp only [C, Matrix.blockDiagonal'_apply_eq]
    · intro x _ hxj
      exact Finset.sum_eq_zero fun y _ => by
        simp only [C, Matrix.blockDiagonal'_apply_ne _ _ _ hxj, mul_zero]
  let Φ : Subalgebra.centralizer F ({C} : Set (Matrix ι ι F)) ≃ₗ[F]
      (i : Fin fs.length) → (j : Fin fs.length) → intertwinerSubmodule (Cblk i) (Cblk j) :=
    { toFun := fun Z i j => ⟨Matrix.of fun r c => Z.val ⟨i, r⟩ ⟨j, c⟩, Matrix.ext fun r c => by
        have hZ := congrFun (congrFun
          ((Subalgebra.mem_centralizer_iff (R := F)).mp Z.property C rfl) ⟨i, r⟩) ⟨j, c⟩
        rw [hCmul, hmulC] at hZ
        simpa only [Matrix.mul_apply, Matrix.of_apply] using hZ⟩
      invFun := fun B => ⟨Matrix.of fun p q => (B p.1 q.1).val p.2 q.2, by
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ rfl
        exact Matrix.ext fun ⟨i, r⟩ ⟨j, c⟩ => by
          rw [hCmul, hmulC]
          simpa only [Matrix.mul_apply, Matrix.of_apply] using
            congrFun (congrFun (B i j).property r) c⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [LinearEquiv.finrank_eq Φ, Module.finrank_pi_fintype]
  have hinner : ∀ i : Fin fs.length,
      Module.finrank F ((j : Fin fs.length) → intertwinerSubmodule (Cblk i) (Cblk j)) =
        ∑ j : Fin fs.length, d (min i j) := fun i => by
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmin_eq : min (d i) (d j) = d (min i j) :=
      (Monotone.map_min (f := d) fun a b hab => Polynomial.natDegree_le_of_dvd
        (isChain_dvd_getElem hchain hab b.isLt)
        (hmonic _ (List.getElem_mem b.isLt)).ne_zero).symm
    rw [← hmin_eq]
    exact finrank_intertwiner_companionMat (hdeg _ (List.getElem_mem i.isLt))
      (hdeg _ (List.getElem_mem j.isLt)) (hmonic _ (List.getElem_mem i.isLt))
      (hmonic _ (List.getElem_mem j.isLt)) rfl rfl
      ((le_total i.val j.val).imp (fun h => isChain_dvd_getElem hchain h j.isLt)
        (fun h => isChain_dvd_getElem hchain h i.isLt))
  simp_rw [hinner]
  have hsplit : ∀ i j : Fin fs.length, d (min i j) =
      (if i < j then d i else 0) + (if j < i then d j else 0) + (if i = j then d i else 0) :=
    fun i j => by
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [min_eq_left (le_of_lt hij), hij, lt_asymm hij, ne_of_lt hij, ↓reduceIte,
          add_zero]
      · simp only [min_self, lt_irrefl, ↓reduceIte, zero_add]
      · simp only [min_eq_right (le_of_lt hji), hji, lt_asymm hji, ne_of_gt hji, ↓reduceIte,
          zero_add, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hgt : ∑ i : Fin fs.length, ∑ j : Fin fs.length, (if i < j then d i else 0) =
      ∑ k : Fin fs.length, (fs.length - 1 - k.val) * d k :=
    Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        show Finset.univ.filter (fun j : Fin fs.length => i < j) = Finset.Ioi i from
          Finset.ext fun j => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi],
        Fin.card_Ioi]
  rw [Finset.sum_comm (f := fun i j : Fin fs.length => if j < i then d j else 0), hgt,
    show ∑ i : Fin fs.length, ∑ j : Fin fs.length, (if i = j then d i else 0) =
      ∑ k : Fin fs.length, d k from Finset.sum_congr rfl fun i _ => by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte],
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem finrank_adjoin_singleton_eq_natDegree_minpoly {F : Type u} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    Module.finrank F (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))) =
      (minpoly F A).natDegree := by
  let S := Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))
  let : CommRing S := { (inferInstance : Ring S) with mul_comm := mul_comm }
  let x : S := ⟨A, Algebra.subset_adjoin rfl⟩
  have hx_int : IsIntegral F x :=
    (isIntegral_algHom_iff S.val Subtype.val_injective).mp (Matrix.isIntegral A)
  have hx_top : Algebra.adjoin F ({x} : Set S) = ⊤ := eq_top_iff.mpr fun ⟨y, hy⟩ _ => by
    dsimp only [S] at hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy ⊢
    obtain ⟨p, rfl⟩ := hy
    exact ⟨p, Subtype.ext (Polynomial.aeval_algHom_apply S.val x p).symm⟩
  let hpb := PowerBasis.ofAdjoinEqTop hx_int hx_top
  rw [PowerBasis.finrank hpb, PowerBasis.ofAdjoinEqTop_dim,
    ← minpoly.algHom_eq S.val Subtype.val_injective x]
  rfl

/-- Complete nonderogatory (cyclic) matrix characterization [Frobenius1878] (valid for all `n : ℕ`,
including `n = 0`): `minpoly = charpoly` iff `finrank Z(A) = n` iff every matrix commuting with `A`
is a polynomial in `A`. -/
theorem minpoly_eq_charpoly_iff (F : Type u) [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    (minpoly F A = A.charpoly ↔
      Module.finrank F (Subalgebra.centralizer F ({A} : Set (Matrix (Fin n) (Fin n) F))) = n) ∧
    (minpoly F A = A.charpoly ↔
      ∀ B : Matrix (Fin n) (Fin n) F,
        A * B = B * A → B ∈ Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hmc : minpoly F A = A.charpoly :=
      (minpoly_eq_one_of_subsingleton A).trans Matrix.charpoly_isEmpty.symm
    exact ⟨iff_of_true hmc Module.finrank_zero_of_subsingleton,
      iff_of_true hmc fun B _ => Subsingleton.elim B 0 ▸ Subalgebra.zero_mem _⟩
  have hspec := invariantFactors_spec F A
  have hcent := finrank_matrixCentralizer F A
  dsimp only at hcent
  set fs := invariantFactors F A
  rcases hspec with ⟨⟨_, hdeg, hsum, _, _⟩, hprod, hlast⟩
  have hne : fs ≠ [] := fun h0 => by rw [h0, List.map_nil, List.sum_nil] at hsum; omega
  have hmin_last : minpoly F A = fs.getLast hne := by
    have h1 := hlast hn
    rw [List.getLast?_eq_some_getLast hne] at h1
    exact (Option.some.inj h1).symm
  have hsum_fin : ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree = n :=
    (fin_sum_natDegree_eq_sum_map fs).trans hsum
  have hge_n : n ≤ Module.finrank F (Subalgebra.centralizer F ({A} : Set _)) := by
    rw [hcent, ← hsum_fin]
    exact Finset.sum_le_sum fun k _ => Nat.le_mul_of_pos_left _ (by omega)
  have hlen1_iff_min : minpoly F A = A.charpoly ↔ fs.length = 1 := by
    constructor
    · intro hmc
      by_contra hlen
      cases hfs : fs with
      | nil => exact hne hfs
      | cons f₀ rest =>
        have hrest_ne : rest ≠ [] := fun hr => hlen (by rw [hfs, hr]; rfl)
        have hlast_mem : fs.getLast hne ∈ rest := by
          simp only [hfs, List.getLast_cons hrest_ne]; exact List.getLast_mem hrest_ne
        have hle_rest : (fs.getLast hne).natDegree ≤ (rest.map Polynomial.natDegree).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hlast_mem)
        have hf₀_pos := hdeg f₀ (hfs ▸ List.mem_cons_self ..)
        have hmin_deg : (fs.getLast hne).natDegree = n := by
          rw [← hmin_last, hmc, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        rw [hfs, List.map_cons, List.sum_cons] at hsum
        omega
    · intro hlen1
      obtain ⟨f, hf⟩ := List.length_eq_one_iff.mp hlen1
      rw [← hprod, hmin_last]
      simp only [hf, List.getLast_singleton, List.prod_cons, List.prod_nil, mul_one]
  have hlen1_iff_cent :
      Module.finrank F (Subalgebra.centralizer F ({A} : Set _)) = n ↔ fs.length = 1 := by
    constructor
    · intro hdim
      by_contra hlen
      have h0_lt : 0 < fs.length := List.length_pos_of_ne_nil hne
      have hlt : n < Module.finrank F (Subalgebra.centralizer F ({A} : Set _)) := by
        rw [hcent, ← hsum_fin]
        refine Finset.sum_lt_sum (fun k _ => Nat.le_mul_of_pos_left _ (by omega))
          ⟨⟨0, h0_lt⟩, Finset.mem_univ _, ?_⟩
        have hf0 := hdeg _ (List.getElem_mem h0_lt)
        have h3 : 3 ≤ 2 * (fs.length - 1 - 0) + 1 := by omega
        dsimp only
        nlinarith
      omega
    · intro hlen1
      rw [hcent]
      refine (Finset.sum_congr rfl fun k _ => ?_).trans hsum_fin
      simp only [show fs.length - 1 - k.val = 0 by omega, mul_zero, zero_add, one_mul]
  have hfirst := hlen1_iff_min.trans hlen1_iff_cent.symm
  refine ⟨hfirst, ?_⟩
  have hle_alg : Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F)) ≤
      Subalgebra.centralizer F ({A} : Set _) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr fun _ h => h ▸ rfl)
  constructor
  · intro hmc B hAB
    have hdim_adj :
        Module.finrank F (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))).toSubmodule =
        Module.finrank F (Subalgebra.centralizer F ({A} : Set _)).toSubmodule := by
      change Module.finrank F (Algebra.adjoin F ({A} : Set _)) =
        Module.finrank F (Subalgebra.centralizer F ({A} : Set _))
      rw [finrank_adjoin_singleton_eq_natDegree_minpoly A, hmc,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hfirst.mp hmc]
    have hsub_eq := Submodule.eq_of_le_of_finrank_eq hle_alg hdim_adj
    have hBmem : B ∈ (Subalgebra.centralizer F ({A} : Set _)).toSubmodule := by
      rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact hAB
    rwa [← hsub_eq] at hBmem
  · intro hall
    have hfin_le : Module.finrank F (Subalgebra.centralizer F ({A} : Set _)) ≤
        Module.finrank F (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))) :=
      Submodule.finrank_mono (s := (Subalgebra.centralizer F ({A} : Set _)).toSubmodule)
        (t := (Algebra.adjoin F ({A} : Set _)).toSubmodule)
        fun B hB => hall B ((Subalgebra.mem_centralizer_iff (R := F)).mp hB A rfl)
    rw [finrank_adjoin_singleton_eq_natDegree_minpoly A] at hfin_le
    have hmin_le : (minpoly F A).natDegree ≤ n := by
      have h := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
        (Matrix.charpoly_monic A).ne_zero
      rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
    exact hfirst.mpr (le_antisymm (le_trans hfin_le hmin_le) hge_n)

end Cslib.Matrix.FrobeniusRCF
