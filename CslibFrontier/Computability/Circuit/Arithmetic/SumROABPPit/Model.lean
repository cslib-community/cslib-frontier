/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABP
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Unknown-Order ROABP Model and Sums over Arbitrary Fields

This module defines the general-width unknown-order read-once oblivious algebraic branching
program (ROABP) model over an arbitrary field `F` (with zero characteristic or perfection
assumptions), reusing `Cslib.Circuits.Arithmetic.roabpProd` and `IsROABP`.

## Main definitions

* `UnknownOrderROABP`: width-`w`, degree-`≤ d` ROABP on `n` variables in an arbitrary permutation
  order `order : Equiv.Perm (Fin n)` with boundary vectors `leftVec` and `rightVec`.
* `UnknownOrderROABP.intervalProd`, `UnknownOrderROABP.paddedIntervalProd`: unpadded (via
  `roabpProd`) and boundary-padded matrix interval products.
* `UnknownOrderROABP.evalPoly`: formal polynomial `uᵀ M₁(x_{π(1)}) ⋯ Mₙ(x_{π(n)}) v`.
* `UnknownOrderROABP.baseChange`, `UnknownOrderROABP.transpose`: field-extension base change and
  reversed-order transposition.
* `genericRank`: rank of a polynomial matrix over its fraction field.
* `IsSumUnknownOrderROABP`, `sumROABPClass`: sums of `c` unknown-order width-`w` ROABPs and the
  total-degree-`≤ D` subclass.

## Main results

* `isROABP_to_unknownOrderROABP`: embeds canonical `IsROABP w d f` into `UnknownOrderROABP`.

## References

* [N. Nisan, *Lower bounds for non-commutative computation*][Nisan1991NonCommutative]
* [M. Agrawal, R. Gurjar, A. Korwar, and N. Saxena, *Hitting-sets for ROABP and sum of
  set-multilinear circuits*][AgrawalGurjarKorwarSaxena2015]
-/

public section

open scoped Polynomial BigOperators

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open Finset MvPolynomial

/-! ### Shared `List.finRange` interval-filter helpers -/

private theorem finRange_filter_append (m a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (List.finRange m).filter (fun t => decide (a ≤ t.val ∧ t.val < b)) ++
      (List.finRange m).filter (fun t => decide (b ≤ t.val ∧ t.val < c)) =
    (List.finRange m).filter (fun t => decide (a ≤ t.val ∧ t.val < c)) := by
  have haux : ∀ l : List (Fin m), l.Pairwise (· < ·) →
      l.filter (fun t => decide (a ≤ t.val ∧ t.val < b)) ++
        l.filter (fun t => decide (b ≤ t.val ∧ t.val < c)) =
      l.filter (fun t => decide (a ≤ t.val ∧ t.val < c)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.1 hl
      have ih' := ih hxs
      by_cases h1 : a ≤ x.val ∧ x.val < b
      · have h2 : ¬ (b ≤ x.val ∧ x.val < c) := by omega
        have h3 : a ≤ x.val ∧ x.val < c := by omega
        simp only [List.filter_cons, decide_eq_true h1, decide_eq_false h2, decide_eq_true h3,
          ↓reduceIte, Bool.false_eq_true, List.cons_append, ih']
      · by_cases h2 : b ≤ x.val ∧ x.val < c
        · have h3 : a ≤ x.val ∧ x.val < c := by omega
          have hnil : xs.filter (fun t => decide (a ≤ t.val ∧ t.val < b)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy
            have hxy : x.val < y.val := hx y hy
            simp only [decide_eq_true_eq]
            omega
          simp only [List.filter_cons, decide_eq_false h1, decide_eq_true h2, decide_eq_true h3,
            ↓reduceIte, Bool.false_eq_true, hnil, List.nil_append] at ih' ⊢
          rw [ih']
        · have h3 : ¬ (a ≤ x.val ∧ x.val < c) := by omega
          simp only [List.filter_cons, decide_eq_false h1, decide_eq_false h2, decide_eq_false h3,
            Bool.false_eq_true, ↓reduceIte, ih']
  exact haux (List.finRange m) (List.pairwise_lt_finRange m)

private theorem finRange_filter_singleton {m : ℕ} (t : Fin m) :
    (List.finRange m).filter (fun s => decide (t.val ≤ s.val ∧ s.val < t.val + 1)) = [t] := by
  have hmem : ∀ s : Fin m,
      s ∈ (List.finRange m).filter (fun s => decide (t.val ≤ s.val ∧ s.val < t.val + 1)) ↔
        s = t := fun s => by
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Fin.ext_iff]
    omega
  have hnd := (List.nodup_finRange m).filter
    (fun s : Fin m => decide (t.val ≤ s.val ∧ s.val < t.val + 1))
  have hperm : List.Perm
      ((List.finRange m).filter (fun s => decide (t.val ≤ s.val ∧ s.val < t.val + 1))) [t] :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_singleton t)).2 fun s => by
      rw [hmem, List.mem_singleton]
  exact hperm.eq_singleton

/-! ### Unknown-Order ROABP Definition and Algebra -/

/-- A width-`w` read-once oblivious algebraic branching program on `n` variables over a field `F`,
reading variables in an arbitrary permutation order `order : Equiv.Perm (Fin n)` with univariate
matrix layers of entry degree at most `d` and boundary vectors `leftVec`, `rightVec`. -/
structure UnknownOrderROABP (F : Type*) [Field F] (n d w : ℕ) where
  /-- Permutation prescribing the order in which variables are read. -/
  order : Equiv.Perm (Fin n)
  /-- Left boundary row vector `u ∈ F^w`. -/
  leftVec : Fin w → F
  /-- Right boundary column vector `v ∈ F^w`. -/
  rightVec : Fin w → F
  /-- Layer `t` is a `w × w` matrix of univariate polynomials evaluated at `X (order t)`. -/
  layer : Fin n → Matrix (Fin w) (Fin w) F[X]
  /-- Individual degree bound on every entry of every layer matrix. -/
  layer_natDegree_le : ∀ t i j, (layer t i j).natDegree ≤ d

namespace UnknownOrderROABP

variable {F : Type*} [Field F] {n d w : ℕ}

/-- Layer matrices re-indexed by the variable they read, for compatibility with `roabpProd`. -/
@[expose] def layerByVar (P : UnknownOrderROABP F n d w) (x : Fin n) :
    Matrix (Fin w) (Fin w) F[X] := P.layer (P.order.symm x)

/-- Ordered list of variables read at layer positions `t` satisfying `a ≤ t < b`. -/
@[expose] def sliceOrder (π : Equiv.Perm (Fin n)) (a b : ℕ) : List (Fin n) :=
  ((List.finRange n).filter fun t => decide (a ≤ t.val ∧ t.val < b)).map π

theorem mem_sliceOrder_iff (π : Equiv.Perm (Fin n)) (a b : ℕ) (x : Fin n) :
    x ∈ sliceOrder π a b ↔ a ≤ (π.symm x).val ∧ (π.symm x).val < b := by
  simp only [sliceOrder, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨fun ⟨t, ht, h⟩ => h ▸ by simpa only [Equiv.symm_apply_apply] using ht,
    fun hx => ⟨π.symm x, hx, Equiv.apply_symm_apply π x⟩⟩

private theorem sliceOrder_empty_of_ge (π : Equiv.Perm (Fin n)) {a b : ℕ} (h : b ≤ a) :
    sliceOrder π a b = [] := by
  rw [sliceOrder, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro t _
  simp only [decide_eq_true_eq]
  omega

private theorem sliceOrder_append (π : Equiv.Perm (Fin n)) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    sliceOrder π a b ++ sliceOrder π b c = sliceOrder π a c := by
  rw [sliceOrder, sliceOrder, sliceOrder, ← List.map_append, finRange_filter_append n a b c hab hbc]

private theorem sliceOrder_singleton (π : Equiv.Perm (Fin n)) (t : Fin n) :
    sliceOrder π t.val (t.val + 1) = [π t] := by
  rw [sliceOrder, finRange_filter_singleton t, List.map_singleton]

/-- Unpadded interval matrix product for layer indices `a ≤ t < b`, defined directly via
canonical `Cslib.Circuits.Arithmetic.roabpProd`. -/
@[expose] noncomputable def intervalProd (P : UnknownOrderROABP F n d w) (a b : ℕ) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F) :=
  roabpProd P.layerByVar (sliceOrder P.order a b)

theorem intervalProd_empty (P : UnknownOrderROABP F n d w) {a b : ℕ} (h : b ≤ a) :
    P.intervalProd a b = 1 := by
  rw [intervalProd, sliceOrder_empty_of_ge P.order h, roabpProd, List.map_nil, List.prod_nil]

theorem intervalProd_mul (P : UnknownOrderROABP F n d w) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    P.intervalProd a b * P.intervalProd b c = P.intervalProd a c := by
  rw [intervalProd, intervalProd, intervalProd, ← sliceOrder_append P.order hab hbc,
    roabpProd, roabpProd, roabpProd, List.map_append, List.prod_append]

theorem intervalProd_singleton (P : UnknownOrderROABP F n d w) (t : Fin n) :
    P.intervalProd t.val (t.val + 1) =
      (P.layer t).map (Polynomial.aeval (X (P.order t) : MvPolynomial (Fin n) F)) := by
  rw [intervalProd, sliceOrder_singleton, roabpProd, List.map_singleton, List.prod_singleton,
    layerByVar, Equiv.symm_apply_apply]

/-- Constant matrix with first row `u` (at row index `0`) and all other rows zero. -/
@[expose] def leftBoundaryMat {R : Type*} [Zero R] (u : Fin w → R) : Matrix (Fin w) (Fin w) R :=
  Matrix.of fun i j => if i.val = 0 then u j else 0

/-- Constant matrix with first column `v` (at column index `0`) and all other columns zero. -/
@[expose] def rightBoundaryMat {R : Type*} [Zero R] (v : Fin w → R) : Matrix (Fin w) (Fin w) R :=
  Matrix.of fun i j => if j.val = 0 then v i else 0

/-- Padded layer matrix at index `t : Fin (n + 2)`: index `0` is `leftBoundaryMat`, indices
`1, …, n` are the univariate layers `0, …, n - 1`, and index `n + 1` is `rightBoundaryMat`. -/
@[expose] noncomputable def paddedLayer (P : UnknownOrderROABP F n d w) (t : Fin (n + 2)) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F) := if h0 : t.val = 0 then
    leftBoundaryMat (fun j => C (P.leftVec j))
  else if hn : t.val ≤ n then (P.layer ⟨t.val - 1, by omega⟩).map
      (Polynomial.aeval (X (P.order ⟨t.val - 1, by omega⟩) : MvPolynomial (Fin n) F))
  else rightBoundaryMat (fun i => C (P.rightVec i))

/-- Padded interval matrix product over indices `t : Fin (n + 2)` with `p ≤ t ≤ q`. -/
@[expose] noncomputable def paddedIntervalProd (P : UnknownOrderROABP F n d w) (p q : ℕ) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F) :=
  (((List.finRange (n + 2)).filter fun t => decide (p ≤ t.val ∧ t.val < q + 1)).map
    P.paddedLayer).prod

theorem paddedIntervalProd_mul (P : UnknownOrderROABP F n d w) {p m q : ℕ}
    (hpm : p ≤ m) (hmq : m + 1 ≤ q) :
    P.paddedIntervalProd p m * P.paddedIntervalProd (m + 1) q = P.paddedIntervalProd p q := by
  simp only [paddedIntervalProd, ← List.prod_append, ← List.map_append]
  rw [finRange_filter_append (n + 2) p (m + 1) (q + 1) (by omega) (by omega)]

theorem paddedIntervalProd_singleton (P : UnknownOrderROABP F n d w) (t : Fin (n + 2)) :
    P.paddedIntervalProd t.val t.val = P.paddedLayer t := by
  rw [paddedIntervalProd, finRange_filter_singleton t, List.map_singleton, List.prod_singleton]

theorem paddedIntervalProd_eq_intervalProd (P : UnknownOrderROABP F n d w) {a b : ℕ}
    (hb : b ≤ n) : P.paddedIntervalProd (a + 1) b = P.intervalProd a b := by
  by_cases hab : b ≤ a
  · rw [P.intervalProd_empty hab, paddedIntervalProd]
    have hnil : (List.finRange (n + 2)).filter
        (fun t => decide (a + 1 ≤ t.val ∧ t.val < b + 1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t _
      simp only [decide_eq_true_eq]
      omega
    rw [hnil, List.map_nil, List.prod_nil]
  · induction b with
    | zero => omega
    | succ b ih =>
      by_cases hba : a = b
      · subst hba
        rw [P.paddedIntervalProd_singleton ⟨a + 1, by omega⟩, paddedLayer,
          dite_eq_right (by simp), dite_eq_left (by simp; omega),
          P.intervalProd_singleton ⟨a, by omega⟩]
        simp only [Nat.add_sub_cancel]
      · rw [← P.paddedIntervalProd_mul (m := b) (by omega) le_rfl, ih (by omega) (by omega),
          P.paddedIntervalProd_singleton ⟨b + 1, by omega⟩, paddedLayer,
          dite_eq_right (by simp), dite_eq_left (by simp; omega)]
        simp only [Nat.add_sub_cancel]
        rw [← P.intervalProd_singleton ⟨b, by omega⟩, P.intervalProd_mul (by omega) (Nat.le_succ b)]

/-- The formal polynomial `uᵀ M₁(x_{π(1)}) ⋯ Mₙ(x_{π(n)}) v` computed by `P`. -/
@[expose] noncomputable def evalPoly (P : UnknownOrderROABP F n d w) : MvPolynomial (Fin n) F :=
  ∑ i : Fin w, ∑ j : Fin w, C (P.leftVec i) * P.intervalProd 0 n i j * C (P.rightVec j)

/-- Entrywise formula for the full padded product `P.paddedIntervalProd 0 (n + 1)`. -/
theorem paddedIntervalProd_full_apply (P : UnknownOrderROABP F n d w) (i j : Fin w) :
    P.paddedIntervalProd 0 (n + 1) i j = if i.val = 0 ∧ j.val = 0 then P.evalPoly else 0 := by
  cases n with
  | zero =>
    rw [← P.paddedIntervalProd_mul (m := 0) le_rfl le_rfl,
      P.paddedIntervalProd_singleton ⟨0, by omega⟩, P.paddedIntervalProd_singleton ⟨1, by omega⟩,
      paddedLayer, dite_eq_left rfl, paddedLayer, dite_eq_right (by simp), dite_eq_right (by simp)]
    simp only [Matrix.mul_apply, leftBoundaryMat, rightBoundaryMat, Matrix.of_apply,
      evalPoly, intervalProd_empty P le_rfl, Matrix.one_apply]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj]
  | succ m =>
    rw [← P.paddedIntervalProd_mul (m := m + 1) (Nat.zero_le _) le_rfl,
      ← P.paddedIntervalProd_mul (m := 0) le_rfl (by omega : 1 ≤ m + 1),
      P.paddedIntervalProd_singleton ⟨0, by omega⟩, P.paddedIntervalProd_eq_intervalProd le_rfl,
      P.paddedIntervalProd_singleton ⟨m + 2, by omega⟩,
      paddedLayer, dite_eq_left rfl, paddedLayer, dite_eq_right (by simp), dite_eq_right (by simp)]
    simp only [Matrix.mul_apply, leftBoundaryMat, rightBoundaryMat, Matrix.of_apply]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp only [hi, hj, and_self, ↓reduceIte, evalPoly, Finset.sum_mul]
      exact Finset.sum_comm
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]

/-- Base-change of an `UnknownOrderROABP` along a field extension `F → E`. -/
@[expose] noncomputable def baseChange {E : Type*} [Field E] [Algebra F E]
    (P : UnknownOrderROABP F n d w) : UnknownOrderROABP E n d w where
  order := P.order
  leftVec i := algebraMap F E (P.leftVec i)
  rightVec j := algebraMap F E (P.rightVec j)
  layer t := (P.layer t).map (Polynomial.map (algebraMap F E))
  layer_natDegree_le t i j :=
    (Polynomial.natDegree_map_le (f := algebraMap F E)).trans (P.layer_natDegree_le t i j)

private theorem map_aeval_X {E : Type*} [Field E] [Algebra F E] (x : Fin n) (q : F[X]) :
    Polynomial.aeval (X x : MvPolynomial (Fin n) E) (q.map (algebraMap F E)) =
      MvPolynomial.map (algebraMap F E) (Polynomial.aeval (X x : MvPolynomial (Fin n) F) q) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
  refine Polynomial.eval₂_congr ?_ (by simp) rfl
  ext r
  simp [algebraMap_eq]

theorem intervalProd_baseChange {E : Type*} [Field E] [Algebra F E]
    (P : UnknownOrderROABP F n d w) (a b : ℕ) :
    (P.baseChange (E := E)).intervalProd a b =
      (P.intervalProd a b).map (MvPolynomial.map (algebraMap F E)) := by
  simp only [intervalProd, roabpProd, baseChange, layerByVar]
  have h := map_list_prod (RingHom.mapMatrix (MvPolynomial.map (algebraMap F E)))
    ((sliceOrder P.order a b).map fun i =>
      (P.layer (P.order.symm i)).map (Polynomial.aeval (X i : MvPolynomial (Fin n) F)))
  change _ = (RingHom.mapMatrix (MvPolynomial.map (algebraMap F E))) _
  rw [h, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
  refine Matrix.ext fun i j => ?_
  exact map_aeval_X x (P.layer (P.order.symm x) i j)

theorem paddedIntervalProd_baseChange {E : Type*} [Field E] [Algebra F E]
    (P : UnknownOrderROABP F n d w) (p q : ℕ) :
    (P.baseChange (E := E)).paddedIntervalProd p q =
      (P.paddedIntervalProd p q).map (MvPolynomial.map (algebraMap F E)) := by
  simp only [paddedIntervalProd]
  change _ = (RingHom.mapMatrix (MvPolynomial.map (algebraMap F E))) _
  rw [map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun t _ => ?_)
  refine Matrix.ext fun i j => ?_
  simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    paddedLayer, baseChange]
  split_ifs
  · simp only [leftBoundaryMat, Matrix.of_apply]
    split_ifs <;> simp
  · exact map_aeval_X _ _
  · simp only [rightBoundaryMat, Matrix.of_apply]
    split_ifs <;> simp

theorem evalPoly_baseChange {E : Type*} [Field E] [Algebra F E] (P : UnknownOrderROABP F n d w) :
    (P.baseChange (E := E)).evalPoly = MvPolynomial.map (algebraMap F E) P.evalPoly := by
  rw [evalPoly, intervalProd_baseChange, evalPoly]
  simp only [baseChange, map_sum, map_mul, map_C, Matrix.map_apply]

/-- Reversed-order transpose of an `UnknownOrderROABP`, exchanging prefixes and suffixes. -/
@[expose] def transpose (P : UnknownOrderROABP F n d w) : UnknownOrderROABP F n d w where
  order := Fin.revPerm.trans P.order
  leftVec := P.rightVec
  rightVec := P.leftVec
  layer t := (P.layer t.rev).transpose
  layer_natDegree_le t i j := P.layer_natDegree_le t.rev j i

theorem intervalProd_transpose (P : UnknownOrderROABP F n d w) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ n) :
    P.transpose.intervalProd (n - b) (n - a) = (P.intervalProd a b).transpose := by
  have haux : ∀ k a' b' : ℕ, b' - a' = k → a' ≤ b' → b' ≤ n →
      P.transpose.intervalProd (n - b') (n - a') = (P.intervalProd a' b').transpose := by
    intro k
    induction k with
    | zero =>
      intro a' b' hk hab' _
      have heq : a' = b' := by omega
      subst heq
      rw [intervalProd_empty _ le_rfl, intervalProd_empty _ le_rfl, Matrix.transpose_one]
    | succ k ih =>
      intro a' b' hk hab' hb'
      rw [← P.intervalProd_mul (b := a' + 1) (Nat.le_succ a') (by omega), Matrix.transpose_mul,
        ← ih (a' + 1) b' (by omega) (by omega) hb']
      have hrev : (⟨n - (a' + 1), by omega⟩ : Fin n).rev = ⟨a', by omega⟩ := by
        ext
        simp only [Fin.val_rev]
        omega
      have hs : P.transpose.intervalProd (n - (a' + 1)) (n - a') =
          (P.intervalProd a' (a' + 1)).transpose := by
        rw [show n - a' = n - (a' + 1) + 1 by omega,
          P.transpose.intervalProd_singleton ⟨n - (a' + 1), by omega⟩,
          P.intervalProd_singleton ⟨a', by omega⟩]
        ext i j
        simp [transpose, hrev, Matrix.transpose_apply]
      rw [← hs, P.transpose.intervalProd_mul (by omega) (by omega)]
  exact haux (b - a) a b rfl hab hb

private theorem paddedLayer_transpose (P : UnknownOrderROABP F n d w) (t : Fin (n + 2)) :
    P.transpose.paddedLayer ⟨n + 1 - t.val, by omega⟩ = (P.paddedLayer t).transpose := by
  refine Matrix.ext fun i j => ?_
  simp only [paddedLayer, transpose, Matrix.transpose_apply]
  by_cases h0 : t.val = 0
  · have h1 : ¬ n + 1 - t.val = 0 := by omega
    have h2 : ¬ n + 1 - t.val ≤ n := by omega
    rw [dite_eq_left h0, dite_eq_right h1, dite_eq_right h2]
    simp [leftBoundaryMat, rightBoundaryMat]
  · by_cases htn : t.val ≤ n
    · have h1 : ¬ n + 1 - t.val = 0 := by omega
      have h2 : n + 1 - t.val ≤ n := by omega
      have hrev : (⟨n + 1 - t.val - 1, by omega⟩ : Fin n).rev = ⟨t.val - 1, by omega⟩ := by
        ext
        simp only [Fin.val_rev]
        omega
      rw [dite_eq_right h0, dite_eq_left htn, dite_eq_right h1, dite_eq_left h2]
      simp [hrev]
    · have h1 : n + 1 - t.val = 0 := by omega
      rw [dite_eq_right h0, dite_eq_right htn, dite_eq_left h1]
      simp [leftBoundaryMat, rightBoundaryMat]

theorem paddedIntervalProd_transpose (P : UnknownOrderROABP F n d w) {p q : ℕ}
    (hpq : p ≤ q) (hq : q ≤ n + 1) :
    P.transpose.paddedIntervalProd (n + 1 - q) (n + 1 - p) =
      (P.paddedIntervalProd p q).transpose := by
  have haux : ∀ k p' q' : ℕ, q' - p' = k → p' ≤ q' → q' ≤ n + 1 →
      P.transpose.paddedIntervalProd (n + 1 - q') (n + 1 - p') =
        (P.paddedIntervalProd p' q').transpose := by
    intro k
    induction k with
    | zero =>
      intro p' q' hk hpq' hq'
      have heq : p' = q' := by omega
      subst heq
      rw [P.transpose.paddedIntervalProd_singleton ⟨n + 1 - p', by omega⟩,
        P.paddedIntervalProd_singleton ⟨p', by omega⟩]
      exact paddedLayer_transpose P ⟨p', by omega⟩
    | succ k ih =>
      intro p' q' hk hpq' hq'
      rw [← P.paddedIntervalProd_mul (m := p') le_rfl (by omega), Matrix.transpose_mul,
        ← ih (p' + 1) q' (by omega) (by omega) hq', P.paddedIntervalProd_singleton ⟨p', by omega⟩,
        ← paddedLayer_transpose P ⟨p', by omega⟩,
        ← P.transpose.paddedIntervalProd_singleton ⟨n + 1 - p', by omega⟩]
      have hmid := P.transpose.paddedIntervalProd_mul (p := n + 1 - q')
        (m := n + 1 - (p' + 1)) (q := n + 1 - p') (by omega) (by omega)
      rw [show n + 1 - (p' + 1) + 1 = n + 1 - p' by omega] at hmid
      exact hmid.symm
  exact haux (q - p) p q rfl hpq hq

end UnknownOrderROABP

/-- Bridge from canonical `Cslib.Circuits.Arithmetic.IsROABP` into `UnknownOrderROABP`. -/
theorem isROABP_to_unknownOrderROABP {F : Type*} [Field F] {n w d : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : IsROABP w d f) :
    ∃ P : UnknownOrderROABP F n d w, P.evalPoly = f := by
  classical
  obtain ⟨l, M, s, t, hnd, hdeg, rfl⟩ := hf
  set rest := (List.finRange n).filter (fun x => decide (x ∉ l))
  have hfull_nd : (l ++ rest).Nodup := by
    refine List.Nodup.append hnd ((List.nodup_finRange n).filter _) fun x hxl hxr => ?_
    simp only [rest, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hxr
    exact hxr hxl
  have hlen : (l ++ rest).length = n := by
    have hperm : List.Perm (l ++ rest) (List.finRange n) :=
      (List.perm_ext_iff_of_nodup hfull_nd (List.nodup_finRange n)).2 fun x => by
        simp only [List.mem_append, List.mem_finRange, iff_true, rest, List.mem_filter, true_and,
          decide_eq_true_eq]
        exact em (x ∈ l)
    simpa only [List.length_finRange] using hperm.length_eq
  let fn : Fin n → Fin n := fun i => (l ++ rest)[i.val]'(by omega)
  have hfn_inj : Function.Injective fn := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hfull_nd).1 hij)
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective fn (Finite.injective_iff_bijective.1 hfn_inj)
  have hslice : UnknownOrderROABP.sliceOrder π 0 n = l ++ rest :=
    List.ext_getElem (by simp [UnknownOrderROABP.sliceOrder, hlen])
      fun k _ _ => by simp [UnknownOrderROABP.sliceOrder, π, fn]
  refine ⟨{
    order := π
    leftVec := fun i => if i = s then 1 else 0
    rightVec := fun j => if j = t then 1 else 0
    layer := fun k => if π k ∈ l then M (π k) else 1
    layer_natDegree_le := fun k i j => by
      split_ifs with hk
      · exact hdeg (π k) i j
      · simp only [Matrix.one_apply]
        split_ifs <;> simp
  }, ?_⟩
  simp only [UnknownOrderROABP.evalPoly, apply_ite C, map_one, map_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, UnknownOrderROABP.intervalProd, hslice, roabpProd,
    List.map_append, List.prod_append, UnknownOrderROABP.layerByVar, Equiv.apply_symm_apply]
  have hrest_one : (rest.map fun i => (if i ∈ l then M i else 1).map
      (Polynomial.aeval (X i : MvPolynomial (Fin n) F))).prod = 1 :=
    List.prod_eq_one fun A hA => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
      have hxn : x ∉ l := by
        simp only [rest, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
        exact hx
      rw [ite_eq_right hxn]
      ext i j
      simp only [Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
  rw [hrest_one, mul_one]
  have hl_eq := List.map_congr_left (l := l) (f := fun i => (if i ∈ l then M i else 1).map
      (Polynomial.aeval (X i : MvPolynomial (Fin n) F)))
    (g := fun i => (M i).map (Polynomial.aeval (X i : MvPolynomial (Fin n) F)))
    fun x hx => by rw [ite_eq_left hx]
  rw [hl_eq]
  simp

/-- Generic rank of a polynomial matrix over `FractionRing (MvPolynomial σ F)`. -/
@[expose] noncomputable def genericRank {σ F : Type*} [Field F] {m k : ℕ}
    (M : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) : ℕ :=
  (M.map (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)))).rank

/-- A polynomial lies in `Σ^[c] ROABP_F(n, d, w)` if it is a sum of `c` width-`w`, degree-`≤ d`
ROABPs in arbitrary, possibly distinct variable orders. -/
@[expose] def IsSumUnknownOrderROABP {F : Type*} [Field F] {n : ℕ} (c d w : ℕ)
    (f : MvPolynomial (Fin n) F) : Prop :=
  ∃ Ps : Fin c → UnknownOrderROABP F n d w, f = ∑ i : Fin c, (Ps i).evalPoly

/-- The class of total-degree-`≤ D` sums of `c` unknown-order width-`w` ROABPs of individual
degree at most `d`. -/
@[expose] def sumROABPClass (F : Type*) [Field F] (n c d w D : ℕ) :
    Set (MvPolynomial (Fin n) F) := {f | IsSumUnknownOrderROABP c d w f ∧ f.totalDegree ≤ D}

end Cslib.Circuits.Arithmetic.SumROABPPit
