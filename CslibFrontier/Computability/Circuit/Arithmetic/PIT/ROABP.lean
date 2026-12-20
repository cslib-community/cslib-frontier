/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import CslibFrontier.Computability.Complexity.Classes.QuasiP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ROABPGenerator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Tactic.PolyTime

/-!
# Deterministic quasi-polynomial-time PIT for unknown-order rational ROABPs

This module defines a binary encoding `Cslib.Circuits.Arithmetic.encUnknownOrderROABP` and the
polynomial identity testing language `Cslib.Circuits.Arithmetic.UnknownOrderROABPPIT` for
unknown-order read-once oblivious algebraic branching programs (`SumROABPPit.UnknownOrderROABP`)
over `ℚ`, and proves `UnknownOrderROABPPIT ∈ Complexity.QP encUnknownOrderROABP`.

## Encoding and scope

An instance `⟨n, d, w, P⟩ : Σ n d w, SumROABPPit.UnknownOrderROABP ℚ n d w` is serialized via an
injective concrete record (`ROABPData`) containing:

* unary `numVars := n`, `degree := d`, and `width := w` (`encUnary`);
* the variable permutation `order` as a list of `n` unary indices (`encList encUnary`);
* dense `leftVec` and `rightVec` coefficient lists (`encList encRat`);
* dense `n × w × w` layer univariate polynomials represented as length-`(d + 1)` coefficient
  lists (`encList (encList (encList (encList encRat)))` via `Polynomial.coeffsBelow`).

Because `n`, `d`, and `w` are charged in unary (`n + d + w ≤ (encUnknownOrderROABP P).length`),
the explicit dense encoding charges all structural parameters honestly alongside the binary
rational coefficients (`encRat`).

## Algorithm and complexity

Given `P : UnknownOrderROABP ℚ n d w`:

1. When `0 < n` and `0 < w`, `isROABP_unknownOrderROABP_evalPoly` folds `P.leftVec` into the first
   layer and `P.rightVec` into the last layer (or both into layer `0` when `n = 1`), showing
   `IsROABP w d P.evalPoly` without increasing width or degree.
2. Since `CharZero ℚ`, `exists_mem_genROABPHittingSet_eval_ne_zero` (from
   [AgrawalGurjarKorwarSaxena2015, Theorem 1]) produces a hitting set `genROABPHittingSet n w d` in
   time and space `(n + w + d + 2) ^ (O(log₂ n + 1))`. Prepending `[]` covers the boundary `n = 0`
   uniformly (while `w = 0` always computes `0`).
3. At each candidate point `pt`, `evalROABPData` propagates the state vector `v : List ℚ` of width
   `w` left-to-right across the `n` layers by Horner evaluation (`Polynomial.evalCoeffList`) and
   rational dot products (`List.sum`). Using a common-denominator tracking invariant across all `n`
   layers, the numerator and denominator bit-lengths of intermediate entries remain polynomially
   bounded in `|(encUnknownOrderROABP P)| + |pt|`, avoiding exponential blowup.

## Main definitions

* `Cslib.Circuits.Arithmetic.encUnknownOrderROABP`: binary encoding of rational unknown-order
  ROABPs.
* `Cslib.Circuits.Arithmetic.UnknownOrderROABPPIT`: zero-testing language for rational
  unknown-order ROABPs.

## Main results

* `Cslib.Circuits.Arithmetic.numVars_le_length_encUnknownOrderROABP`,
  `degree_le_length_encUnknownOrderROABP`, `width_le_length_encUnknownOrderROABP`,
  `params_add_le_length_encUnknownOrderROABP`: unary parameter bounds against encoding length.
* `Cslib.Circuits.Arithmetic.isROABP_unknownOrderROABP_evalPoly`: conversion from
  `UnknownOrderROABP` (`0 < n`, `0 < w`) to canonical `IsROABP` at the same width and degree.
* `Cslib.Circuits.Arithmetic.unknownOrderROABPPIT_mem_QP`:
  `UnknownOrderROABPPIT ∈ Complexity.QP encUnknownOrderROABP`.

## References

* [M. Agrawal, R. Gurjar, A. Korwar, N. Saxena, *Hitting-sets for ROABP and sum of
  set-multilinear circuits*][AgrawalGurjarKorwarSaxena2015], Theorem 1
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Complexity MvPolynomial SumROABPPit Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators Polynomial

/-! ### Concrete serialized ROABP representation and injective encoding -/

private structure ROABPData where
  numVars : ℕ
  degree : ℕ
  width : ℕ
  order : List ℕ
  leftVec : List ℚ
  rightVec : List ℚ
  layers : List (List (List (List ℚ)))
  deriving DecidableEq

private enc_structure encROABPData : ROABPData where
  numVars : encUnary,
  degree : encUnary,
  width : encUnary,
  order : (encList encUnary),
  leftVec : (encList encRat),
  rightVec : (encList encRat),
  layers : (encList (encList (encList (encList encRat))))

private noncomputable def toROABPData :
    (Σ n d w, UnknownOrderROABP ℚ n d w) → ROABPData
  | ⟨n, d, w, P⟩ =>
    { numVars := n
      degree := d
      width := w
      order := (List.finRange n).map fun t => (P.order t).val
      leftVec := (List.finRange w).map P.leftVec
      rightVec := (List.finRange w).map P.rightVec
      layers := (List.finRange n).map fun t =>
        (List.finRange w).map fun i =>
          (List.finRange w).map fun j =>
            (P.layer t i j).coeffsBelow (d + 1) }

private theorem list_getD_of_le {α : Type*} {l : List α} {i : ℕ} (hi : l.length ≤ i) (d : α) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private theorem sum_range_eq_list_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, ih]

private theorem sum_divInt_eq_divInt_sum (xs : List ℤ) (D : ℕ) :
    (xs.map fun z => Rat.divInt z (D : ℤ)).sum = Rat.divInt xs.sum (D : ℤ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.sum_cons, Rat.divInt_eq_div, Rat.divInt_eq_div,
      Rat.divInt_eq_div, Int.cast_natCast, Int.cast_add, add_div]

private theorem natAbs_sum_le_sum_natAbs (xs : List ℤ) :
    xs.sum.natAbs ≤ (xs.map Int.natAbs).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem list_sum_le_length_mul {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, add_comm (xs.length * B) B]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem getD_map_finRange {α : Type*} {n : ℕ} (f : Fin n → α) (fallback : α)
    (i : Fin n) : ((List.finRange n).map f).getD i.val fallback = f i := by
  have hi : i.val < ((List.finRange n).map f).length := by simp
  rw [← List.getElem_eq_getD (h := hi)]
  simp

private theorem toROABPData_injective : Function.Injective toROABPData := by
  rintro ⟨n₁, d₁, w₁, P₁⟩ ⟨n₂, d₂, w₂, P₂⟩ h
  have hn : n₁ = n₂ := congrArg ROABPData.numVars h
  have hd : d₁ = d₂ := congrArg ROABPData.degree h
  have hw : w₁ = w₂ := congrArg ROABPData.width h
  subst hn hd hw
  have hord : P₁.order = P₂.order := by
    refine Equiv.ext fun t => Fin.ext ?_
    have ht := congrArg (fun R : ROABPData => R.order.getD t.val 0) h
    simpa only [toROABPData, getD_map_finRange] using ht
  have hl : P₁.leftVec = P₂.leftVec := by
    funext i
    have hi := congrArg (fun R : ROABPData => R.leftVec.getD i.val 0) h
    simpa only [toROABPData, getD_map_finRange] using hi
  have hr : P₁.rightVec = P₂.rightVec := by
    funext j
    have hj := congrArg (fun R : ROABPData => R.rightVec.getD j.val 0) h
    simpa only [toROABPData, getD_map_finRange] using hj
  have hlay : P₁.layer = P₂.layer := by
    funext t
    ext i j
    have hij := congrArg
      (fun R : ROABPData => ((R.layers.getD t.val []).getD i.val []).getD j.val []) h
    simp only [toROABPData, getD_map_finRange] at hij
    have h1 := Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_of_le (P₁.layer_natDegree_le t i j))
    have h2 := Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_of_le (P₂.layer_natDegree_le t i j))
    rw [← h1, hij, h2]
  cases P₁
  cases P₂
  simp only at hord hl hr hlay
  subst hord hl hr hlay
  rfl

/-- Binary encoding of rational unknown-order ROABPs `⟨n, d, w, P⟩` charging `(n, d, w)` in unary
and the variable order, boundary vectors, and degree-bounded layer coefficients densely. -/
noncomputable def encUnknownOrderROABP :
    (Σ n d w, UnknownOrderROABP ℚ n d w) ↪ List Bool :=
  ⟨fun P => encROABPData (toROABPData P), fun _ _ h =>
    toROABPData_injective (encROABPData.injective h)⟩

private theorem length_encROABPData_ge (R : ROABPData) :
    2 * R.numVars + 1 + (2 * R.degree + 1 + (2 * R.width + 1)) ≤ (encROABPData R).length := by
  have h1 := encROABPData_numVars_length_le R
  have h2 := encROABPData_degree_length_le R
  have h3 := encROABPData_width_length_le R
  rw [encROABPData_apply]
  simp only [encROABPDataFields, length_encProd, encUnary_apply,
    List.length_replicate] at h1 h2 h3 ⊢
  omega

/-- The variable count `n` is at most `(encUnknownOrderROABP ⟨n, d, w, P⟩).length`. -/
theorem numVars_le_length_encUnknownOrderROABP {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w) :
    n ≤ (encUnknownOrderROABP ⟨n, d, w, P⟩).length := by
  have := length_encROABPData_ge (toROABPData ⟨n, d, w, P⟩)
  change n ≤ (encROABPData (toROABPData ⟨n, d, w, P⟩)).length
  simp only [toROABPData] at this ⊢
  omega

/-- The layer degree bound `d` is at most `(encUnknownOrderROABP ⟨n, d, w, P⟩).length`. -/
theorem degree_le_length_encUnknownOrderROABP {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w) :
    d ≤ (encUnknownOrderROABP ⟨n, d, w, P⟩).length := by
  have := length_encROABPData_ge (toROABPData ⟨n, d, w, P⟩)
  change d ≤ (encROABPData (toROABPData ⟨n, d, w, P⟩)).length
  simp only [toROABPData] at this ⊢
  omega

/-- The branching width `w` is at most `(encUnknownOrderROABP ⟨n, d, w, P⟩).length`. -/
theorem width_le_length_encUnknownOrderROABP {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w) :
    w ≤ (encUnknownOrderROABP ⟨n, d, w, P⟩).length := by
  have := length_encROABPData_ge (toROABPData ⟨n, d, w, P⟩)
  change w ≤ (encROABPData (toROABPData ⟨n, d, w, P⟩)).length
  simp only [toROABPData] at this ⊢
  omega

/-- The sum `n + d + w` is bounded by `(encUnknownOrderROABP ⟨n, d, w, P⟩).length`. -/
theorem params_add_le_length_encUnknownOrderROABP {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w) :
    n + d + w ≤ (encUnknownOrderROABP ⟨n, d, w, P⟩).length := by
  have := length_encROABPData_ge (toROABPData ⟨n, d, w, P⟩)
  change n + d + w ≤ (encROABPData (toROABPData ⟨n, d, w, P⟩)).length
  simp only [toROABPData] at this ⊢
  omega

/-! ### Language definition and canonical `IsROABP` bridge -/

/-- The polynomial identity testing problem for unknown-order rational ROABPs:
instances `⟨n, d, w, P⟩` whose formal polynomial `P.evalPoly` is identically zero. -/
@[expose] def UnknownOrderROABPPIT :
    Set (Σ n d w, UnknownOrderROABP ℚ n d w) :=
  {P | match P with
    | ⟨_, _, _, Q⟩ => Q.evalPoly = 0}

@[simp] theorem mem_unknownOrderROABPPIT {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w) :
    (⟨n, d, w, P⟩ : Σ n d w, UnknownOrderROABP ℚ n d w) ∈ UnknownOrderROABPPIT ↔
      P.evalPoly = 0 :=
  Iff.rfl

private theorem natDegree_sum_fin_le {F : Type*} [Field F] {k : ℕ} (f : Fin k → F[X]) {d : ℕ}
    (hf : ∀ i, (f i).natDegree ≤ d) : (∑ i : Fin k, f i).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => hf i

private theorem roabpProd_ofFn_eq_intervalProd {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) (M : Fin n → Matrix (Fin w) (Fin w) F[X])
    (a : ℕ) :
    ∀ m : ℕ, (hm : a + m ≤ n) →
      (∀ t : Fin n, a ≤ t.val → t.val < a + m → M (P.order t) = P.layer t) →
      roabpProd M (List.ofFn fun k : Fin m => P.order ⟨a + k.val, by omega⟩) =
        P.intervalProd a (a + m)
  | 0, _, _ => by
    simp only [List.ofFn_zero, roabpProd, List.map_nil, List.prod_nil, Nat.add_zero]
    exact (P.intervalProd_empty le_rfl).symm
  | m + 1, hm, hM => by
    have ih := roabpProd_ofFn_eq_intervalProd P M a m (by omega)
      (fun t ht1 ht2 => hM t ht1 (by omega))
    rw [List.ofFn_succ', List.concat_eq_append, roabpProd, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, ← roabpProd]
    have hfn : (List.ofFn fun k : Fin m => P.order ⟨a + k.castSucc.val, by omega⟩) =
        List.ofFn fun k : Fin m => P.order ⟨a + k.val, by omega⟩ := rfl
    rw [hfn, ih]
    have hlt : a + m < n := by omega
    have hlast : (⟨a + (Fin.last m).val, by omega⟩ : Fin n) = ⟨a + m, hlt⟩ := rfl
    have hmat : M (P.order ⟨a + m, hlt⟩) = P.layer ⟨a + m, hlt⟩ :=
      hM ⟨a + m, hlt⟩ (Nat.le_add_right a m) (by simp)
    have hstep : P.intervalProd (a + m) (a + m + 1) =
        (P.layer ⟨a + m, hlt⟩).map
          (Polynomial.aeval (X (P.order ⟨a + m, hlt⟩) : MvPolynomial (Fin n) F)) :=
      P.intervalProd_singleton ⟨a + m, hlt⟩
    rw [hlast, hmat, ← hstep]
    rw [P.intervalProd_mul (a := a) (b := a + m) (c := a + m + 1)
      (Nat.le_add_right a m) (Nat.le_succ (a + m)), Nat.add_assoc]

private theorem isROABP_unknownOrderROABP_evalPoly_one {F : Type*} [Field F] {d w : ℕ}
    (P : UnknownOrderROABP F 1 d w) (hw : 0 < w) : IsROABP w d P.evalPoly := by
  let s₀ : Fin w := ⟨0, hw⟩
  let first : Fin 1 := ⟨0, by decide⟩
  let M : Fin 1 → Matrix (Fin w) (Fin w) F[X] := fun _ =>
    Matrix.of fun s t =>
      if s = s₀ ∧ t = s₀ then
        ∑ i : Fin w, ∑ j : Fin w,
          Polynomial.C (P.leftVec i) * P.layer first i j * Polynomial.C (P.rightVec j)
      else 0
  refine ⟨[P.order first], M, s₀, s₀, List.nodup_singleton _, fun _ s t => ?_, ?_⟩
  · dsimp [M]
    split_ifs
    · refine natDegree_sum_fin_le _ fun i => natDegree_sum_fin_le _ fun j => ?_
      exact (Polynomial.natDegree_mul_C_le _ _).trans
        ((Polynomial.natDegree_C_mul_le _ _).trans (P.layer_natDegree_le first i j))
    · simp
  · have h01 : P.intervalProd 0 1 =
        (P.layer first).map (Polynomial.aeval (X (P.order first) : MvPolynomial (Fin 1) F)) :=
      P.intervalProd_singleton first
    rw [UnknownOrderROABP.evalPoly, h01, roabpProd, List.map_singleton, List.prod_singleton]
    simp [M, s₀, map_sum, map_mul, Polynomial.aeval_C]

private noncomputable def twoLeLeftMat {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) (hn : 0 < n) (s₀ : Fin w) :
    Matrix (Fin w) (Fin w) F[X] :=
  Matrix.of fun s j =>
    if s = s₀ then ∑ i : Fin w, Polynomial.C (P.leftVec i) * P.layer ⟨0, hn⟩ i j else 0

private noncomputable def twoLeRightMat {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) (hn : 0 < n) (t₀ : Fin w) :
    Matrix (Fin w) (Fin w) F[X] :=
  Matrix.of fun i t =>
    if t = t₀ then
      ∑ j : Fin w, P.layer ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ i j * Polynomial.C (P.rightVec j)
    else 0

private def twoLeInnerList {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) : List (Fin n) :=
  List.ofFn fun k : Fin (n - 2) => P.order ⟨k.val + 1, by omega⟩

private def twoLeOrderList {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) (hn : 0 < n) : List (Fin n) :=
  P.order ⟨0, hn⟩ :: twoLeInnerList P ++ [P.order ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩]

private theorem twoLe_first_ne_last {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) (hn2 : 2 ≤ n) :
    P.order ⟨0, by omega⟩ ≠ P.order ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := by
  intro h
  have hv := Fin.ext_iff.1 (P.order.injective h)
  dsimp only at hv
  omega

private theorem twoLeOrderList_nodup {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) (hn2 : 2 ≤ n) :
    (twoLeOrderList P (by omega)).Nodup := by
  have hfn := twoLe_first_ne_last P hn2
  have hinner_nd : (twoLeInnerList P).Nodup := List.nodup_ofFn.2 fun a b hab =>
    Fin.ext (by simpa using Fin.ext_iff.1 (P.order.injective hab))
  have hfirst_not : P.order ⟨0, by omega⟩ ∉ twoLeInnerList P := fun hm => by
    obtain ⟨k, hk⟩ := List.mem_ofFn.1 hm
    have hv := Fin.ext_iff.1 (P.order.injective hk)
    dsimp only at hv
    omega
  have hlast_not : P.order ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ ∉ twoLeInnerList P :=
    fun hm => by
      obtain ⟨k, hk⟩ := List.mem_ofFn.1 hm
      have hv := Fin.ext_iff.1 (P.order.injective hk)
      dsimp only at hv
      omega
  refine List.Nodup.append (List.nodup_cons.2 ⟨hfirst_not, hinner_nd⟩)
    (List.nodup_singleton _) fun x hx1 hx2 => ?_
  simp only [List.mem_singleton] at hx2
  subst hx2
  rcases List.mem_cons.1 hx1 with hfl | hin
  · exact hfn hfl.symm
  · exact hlast_not hin

private theorem twoLeMats_natDegree_le {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) (hn : 0 < n) (s₀ t₀ : Fin w) :
    ∀ x s t,
      ((if x = P.order ⟨0, hn⟩ then twoLeLeftMat P hn s₀
        else if x = P.order ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then twoLeRightMat P hn t₀
        else P.layerByVar x) s t).natDegree ≤ d := by
  intro x s t
  split_ifs
  · dsimp [twoLeLeftMat]
    split_ifs
    · exact natDegree_sum_fin_le _ fun i =>
        (Polynomial.natDegree_C_mul_le _ _).trans (P.layer_natDegree_le ⟨0, hn⟩ i t)
    · simp
  · dsimp [twoLeRightMat]
    split_ifs
    · exact natDegree_sum_fin_le _ fun j =>
        (Polynomial.natDegree_mul_C_le _ _).trans
          (P.layer_natDegree_le ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ s j)
    · simp
  · simp only [UnknownOrderROABP.layerByVar]
    exact P.layer_natDegree_le (P.order.symm x) s t

private theorem roabpProd_twoLe_inner_eq {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) (hn : 0 < n) (hn2 : 2 ≤ n) (s₀ t₀ : Fin w) :
    roabpProd
      (fun x =>
        if x = P.order ⟨0, hn⟩ then twoLeLeftMat P hn s₀
        else if x = P.order ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then twoLeRightMat P hn t₀
        else P.layerByVar x)
      (twoLeInnerList P) =
      P.intervalProd 1 (n - 1) := by
  let M : Fin n → Matrix (Fin w) (Fin w) F[X] := fun x =>
    if x = P.order ⟨0, hn⟩ then twoLeLeftMat P hn s₀
    else if x = P.order ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then twoLeRightMat P hn t₀
    else P.layerByVar x
  have h := roabpProd_ofFn_eq_intervalProd P M 1 (n - 2) (by omega) fun t ht1 ht2 => by
    have htf : P.order t ≠ P.order ⟨0, hn⟩ := fun h => by
      have hv := Fin.ext_iff.1 (P.order.injective h)
      dsimp only at hv
      omega
    have htl : P.order t ≠ P.order ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := fun h => by
      have hv := Fin.ext_iff.1 (P.order.injective h)
      dsimp only at hv
      omega
    dsimp [M]
    rw [ite_eq_right htf, ite_eq_right htl]
    simp [UnknownOrderROABP.layerByVar]
  have hfn :
      (List.ofFn fun k : Fin (n - 2) => P.order ⟨1 + k.val, by omega⟩) = twoLeInnerList P :=
    List.ext_getElem (by simp [twoLeInnerList]) fun k _ _ => by
      simp [twoLeInnerList, Nat.add_comm 1 k]
  rw [hfn, show 1 + (n - 2) = n - 1 by omega] at h
  exact h

private theorem roabpProd_twoLe_factor {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) (hn : 0 < n) (hn2 : 2 ≤ n) (s₀ t₀ : Fin w) :
    let M : Fin n → Matrix (Fin w) (Fin w) F[X] := fun x =>
      if x = P.order ⟨0, hn⟩ then twoLeLeftMat P hn s₀
      else if x = P.order ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then twoLeRightMat P hn t₀
      else P.layerByVar x
    roabpProd M (twoLeOrderList P hn) =
      (twoLeLeftMat P hn s₀).map
          (Polynomial.aeval (X (P.order ⟨0, hn⟩) : MvPolynomial (Fin n) F)) *
        P.intervalProd 1 (n - 1) *
        (twoLeRightMat P hn t₀).map
          (Polynomial.aeval (X (P.order ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :
            MvPolynomial (Fin n) F)) := by
  intro M
  let first : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hfn : P.order first ≠ P.order last := twoLe_first_ne_last P hn2
  have hinner_eq := roabpProd_twoLe_inner_eq P hn hn2 s₀ t₀
  have hfirst_eq : roabpProd M [P.order first] =
      (twoLeLeftMat P hn s₀).map
        (Polynomial.aeval (X (P.order first) : MvPolynomial (Fin n) F)) := by
    rw [roabpProd, List.map_singleton, List.prod_singleton]
    dsimp [M]
    rw [ite_eq_left rfl]
  have hlast_eq : roabpProd M [P.order last] =
      (twoLeRightMat P hn t₀).map
        (Polynomial.aeval (X (P.order last) : MvPolynomial (Fin n) F)) := by
    rw [roabpProd, List.map_singleton, List.prod_singleton]
    dsimp [M]
    rw [ite_eq_right hfn.symm, ite_eq_left rfl]
  have hsplit :
      roabpProd M (twoLeOrderList P hn) =
        roabpProd M [P.order first] * roabpProd M (twoLeInnerList P) *
          roabpProd M [P.order last] := by
    rw [twoLeOrderList]
    rw [show P.order first :: twoLeInnerList P ++ [P.order last] =
      ([P.order first] ++ twoLeInnerList P) ++ [P.order last] from rfl]
    simp only [roabpProd, List.map_append, List.prod_append]
  rw [hsplit, hfirst_eq, hinner_eq, hlast_eq]

private theorem roabpProd_twoLe_eq_evalPoly {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) (hn : 0 < n) (hn2 : 2 ≤ n) (s₀ t₀ : Fin w) :
    P.evalPoly =
      roabpProd
        (fun x =>
          if x = P.order ⟨0, hn⟩ then twoLeLeftMat P hn s₀
          else if x = P.order ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then twoLeRightMat P hn t₀
          else P.layerByVar x)
        (twoLeOrderList P hn) s₀ t₀ := by
  let first : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hfac := congrFun (congrFun (roabpProd_twoLe_factor P hn hn2 s₀ t₀) s₀) t₀
  have h01 : P.intervalProd 0 1 =
      (P.layer first).map (Polynomial.aeval (X (P.order first) : MvPolynomial (Fin n) F)) :=
    P.intervalProd_singleton first
  have hln : P.intervalProd (n - 1) n =
      (P.layer last).map (Polynomial.aeval (X (P.order last) : MvPolynomial (Fin n) F)) := by
    have h := P.intervalProd_singleton last
    have hsucc : last.val + 1 = n := by
      dsimp [last]
      omega
    rwa [show last.val = n - 1 from rfl, hsucc] at h
  have hfull : P.intervalProd 0 n =
      P.intervalProd 0 1 * P.intervalProd 1 (n - 1) * P.intervalProd (n - 1) n := by
    rw [← P.intervalProd_mul (a := 0) (b := n - 1) (c := n) (by omega) (by omega),
      ← P.intervalProd_mul (a := 0) (b := 1) (c := n - 1) (by omega) (by omega)]
  rw [eq_comm, hfac, UnknownOrderROABP.evalPoly, hfull, h01, hln]
  simp only [Matrix.mul_apply, Matrix.map_apply, twoLeLeftMat, twoLeRightMat, Matrix.of_apply,
    ↓reduceIte, map_sum, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_lhs =>
    arg 2
    ext x_1
    arg 2
    ext y_1
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext x_1
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext y
    rw [Finset.sum_comm]

/-- Every `UnknownOrderROABP F n d w` with `0 < n` and `0 < w` computes a canonical `IsROABP w d`
polynomial with the exact same width `w` and degree bound `d`. -/
theorem isROABP_unknownOrderROABP_evalPoly {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) (hn : 0 < n) (hw : 0 < w) :
    IsROABP w d P.evalPoly := by
  by_cases hn1 : n = 1
  · subst hn1
    exact isROABP_unknownOrderROABP_evalPoly_one P hw
  · have hn2 : 2 ≤ n := by omega
    let s₀ : Fin w := ⟨0, hw⟩
    refine ⟨twoLeOrderList P hn, fun x =>
      if x = P.order ⟨0, hn⟩ then twoLeLeftMat P hn s₀
      else if x = P.order ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then twoLeRightMat P hn s₀
      else P.layerByVar x, s₀, s₀, twoLeOrderList_nodup P hn2,
      twoLeMats_natDegree_le P hn s₀ s₀, roabpProd_twoLe_eq_evalPoly P hn hn2 s₀ s₀⟩

/-! ### Computable rational ROABP evaluation and hitting-set decider -/

private def evalROABPStep (p : ROABPData × List ℕ) (v : List ℚ) (t : ℕ) : List ℚ :=
  let x : ℚ := (p.2.getD (p.1.order.getD t 0) 0 : ℚ)
  let mat := p.1.layers.getD t []
  (List.range p.1.width).map fun j =>
    ((List.range p.1.width).map fun i =>
      v.getD i 0 * Polynomial.evalCoeffList x ((mat.getD i []).getD j [])).sum

private def evalROABPData (R : ROABPData) (pt : List ℕ) : ℚ :=
  let v := (List.range R.numVars).foldl (evalROABPStep (R, pt)) R.leftVec
  ((List.range R.width).map fun j => v.getD j 0 * R.rightVec.getD j 0).sum

private def roabpDataHittingSet (R : ROABPData) : List (List ℕ) :=
  [] :: genROABPHittingSet R.numVars R.width R.degree

private def roabpDataIsZero (R : ROABPData) : Bool :=
  (roabpDataHittingSet R).all fun pt => decide (evalROABPData R pt = 0)

private theorem eval_intervalProd_singleton {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w)
    (a : Fin n → ℚ) (t : Fin n) (i j : Fin w) :
    MvPolynomial.eval a (P.intervalProd t.val (t.val + 1) i j) =
      (P.layer t i j).eval (a (P.order t)) := by
  rw [P.intervalProd_singleton t, Matrix.map_apply]
  have hC : (MvPolynomial.eval a).comp MvPolynomial.C = RingHom.id ℚ :=
    RingHom.ext fun _ => eval_C _
  simp [Polynomial.aeval_def, Polynomial.hom_eval₂, hC, Polynomial.eval₂_id]

private theorem evalCoeffList_layer_getD_eq {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w)
    (pt : List ℕ) {k m : ℕ} (hk : k + 1 ≤ n) (hm : m < w) (j : Fin w) :
    Polynomial.evalCoeffList
      ((pt.getD (((List.finRange n).map fun t => (P.order t).val).getD k 0) 0 : ℕ) : ℚ)
      ((((((List.finRange n).map fun t => (List.finRange w).map fun i =>
          (List.finRange w).map fun j => (P.layer t i j).coeffsBelow (d + 1)).getD k []).getD
        m []).getD j.val [])) =
      eval (pointToVec ℚ n pt) (P.intervalProd k (k + 1) ⟨m, hm⟩ j) := by
  have hvar : ((List.finRange n).map fun t => (P.order t).val).getD k 0 =
      (P.order ⟨k, hk⟩).val :=
    getD_map_finRange (fun t => (P.order t).val) 0 ⟨k, hk⟩
  have hx : ((pt.getD (((List.finRange n).map fun t => (P.order t).val).getD k 0) 0 : ℕ) : ℚ) =
      pointToVec ℚ n pt (P.order ⟨k, hk⟩) := by
    rw [hvar]
    rfl
  rw [hx, getD_map_finRange _ [] ⟨k, hk⟩, getD_map_finRange _ [] ⟨m, hm⟩,
    getD_map_finRange _ [] j, ← Polynomial.eval_ofCoeffList,
    Polynomial.ofCoeffList_coeffsBelow
      (Nat.lt_succ_of_le (P.layer_natDegree_le ⟨k, hk⟩ ⟨m, hm⟩ j))]
  exact (eval_intervalProd_singleton P (pointToVec ℚ n pt) ⟨k, hk⟩ ⟨m, hm⟩ j).symm

private theorem evalROABPStep_foldl_eq {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w)
    (pt : List ℕ) : ∀ k ≤ n,
    let v := ((List.range k).foldl (evalROABPStep (toROABPData ⟨n, d, w, P⟩, pt))
      (toROABPData ⟨n, d, w, P⟩).leftVec)
    v.length = w ∧ ∀ j : Fin w,
      v.getD j.val 0 =
        ∑ i : Fin w, P.leftVec i * MvPolynomial.eval (pointToVec ℚ n pt) (P.intervalProd 0 k i j)
  | 0, _ => by
    simp only [List.range_zero, List.foldl_nil, toROABPData, List.length_map, List.length_finRange,
      true_and]
    intro j
    rw [getD_map_finRange]
    simp only [P.intervalProd_empty le_rfl, Matrix.one_apply]
    simp [Finset.sum_ite_eq']
  | k + 1, hk => by
    obtain ⟨hlen, hprev⟩ := evalROABPStep_foldl_eq P pt k (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp [evalROABPStep, toROABPData], fun j => ?_⟩
    set v := (List.range k).foldl (evalROABPStep (toROABPData ⟨n, d, w, P⟩, pt))
      (toROABPData ⟨n, d, w, P⟩).leftVec
    dsimp only [evalROABPStep, toROABPData]
    rw [← List.getElem_eq_getD (h := by simp), List.getElem_map, List.getElem_range]
    have hmul := P.intervalProd_mul (a := 0) (b := k) (c := k + 1) (by omega) (by omega)
    simp only [← hmul, Matrix.mul_apply, map_sum, map_mul]
    have hsum_comm :
        ∑ i : Fin w, P.leftVec i * ∑ m : Fin w,
          eval (pointToVec ℚ n pt) (P.intervalProd 0 k i m) *
            eval (pointToVec ℚ n pt) (P.intervalProd k (k + 1) m j)
          = ∑ m : Fin w,
              (∑ i : Fin w, P.leftVec i * eval (pointToVec ℚ n pt) (P.intervalProd 0 k i m)) *
                eval (pointToVec ℚ n pt) (P.intervalProd k (k + 1) m j) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hfin :
        ∑ m : Fin w,
          (∑ i : Fin w, P.leftVec i * eval (pointToVec ℚ n pt) (P.intervalProd 0 k i m)) *
            eval (pointToVec ℚ n pt) (P.intervalProd k (k + 1) m j) =
        ∑ m ∈ Finset.range w, if hm : m < w then
          (∑ i : Fin w,
            P.leftVec i * eval (pointToVec ℚ n pt) (P.intervalProd 0 k i ⟨m, hm⟩)) *
              eval (pointToVec ℚ n pt) (P.intervalProd k (k + 1) ⟨m, hm⟩ j)
          else 0 :=
      Finset.sum_fin_eq_sum_range _
    rw [hsum_comm, hfin, sum_range_eq_list_sum]
    congr 1
    refine List.map_congr_left fun m hm_mem => ?_
    rw [List.mem_range] at hm_mem
    have heval := evalCoeffList_layer_getD_eq P pt hk hm_mem j
    have hm_spec := hprev ⟨m, hm_mem⟩
    simp only [hm_mem, ↓reduceDIte, hm_spec, heval]

private theorem evalROABPData_toROABPData {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w)
    (pt : List ℕ) :
    evalROABPData (toROABPData ⟨n, d, w, P⟩) pt =
      MvPolynomial.eval (pointToVec ℚ n pt) P.evalPoly := by
  obtain ⟨_, hv⟩ := evalROABPStep_foldl_eq P pt n le_rfl
  rw [evalROABPData, UnknownOrderROABP.evalPoly]
  simp only [map_sum, map_mul, eval_C]
  rw [Finset.sum_comm]
  have h1 :
      ∑ j : Fin w, ∑ i : Fin w, P.leftVec i * eval (pointToVec ℚ n pt) (P.intervalProd 0 n i j) *
          P.rightVec j =
        ∑ j : Fin w,
          ((List.range n).foldl (evalROABPStep (toROABPData ⟨n, d, w, P⟩, pt))
            (toROABPData ⟨n, d, w, P⟩).leftVec).getD j.val 0 * P.rightVec j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hv j]
  have h2 :
      ∑ j : Fin w,
        ((List.range n).foldl (evalROABPStep (toROABPData ⟨n, d, w, P⟩, pt))
          (toROABPData ⟨n, d, w, P⟩).leftVec).getD j.val 0 * P.rightVec j =
      ∑ j ∈ Finset.range w,
        if hj : j < w then
          ((List.range n).foldl (evalROABPStep (toROABPData ⟨n, d, w, P⟩, pt))
            (toROABPData ⟨n, d, w, P⟩).leftVec).getD j 0 * P.rightVec ⟨j, hj⟩
        else 0 :=
    Finset.sum_fin_eq_sum_range _
  rw [h1, h2, sum_range_eq_list_sum]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  dsimp only [toROABPData] at hj ⊢
  rw [dite_eq_left hj, getD_map_finRange _ 0 ⟨j, hj⟩]

private theorem roabpDataIsZero_toROABPData {n d w : ℕ} (P : UnknownOrderROABP ℚ n d w) :
    roabpDataIsZero (toROABPData ⟨n, d, w, P⟩) = true ↔ P.evalPoly = 0 := by
  rw [roabpDataIsZero, List.all_eq_true]
  constructor
  · intro hall
    by_contra hne
    by_cases hw : w = 0
    · subst hw
      apply hne
      simp [UnknownOrderROABP.evalPoly]
    · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
      by_cases hn : n = 0
      · subst hn
        have h0 := hall [] (List.mem_cons_self ..)
        rw [decide_eq_true_eq, evalROABPData_toROABPData] at h0
        have heq : P.evalPoly = MvPolynomial.C (eval (pointToVec ℚ 0 []) P.evalPoly) := by
          have := MvPolynomial.eq_C_of_isEmpty (R := ℚ) (σ := Fin 0) P.evalPoly
          rw [this, eval_C]
        apply hne
        rw [heq, h0, map_zero]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have his : IsROABP w d P.evalPoly := isROABP_unknownOrderROABP_evalPoly P hnpos hwpos
        obtain ⟨pt, hpt, _, hne0⟩ := exists_mem_genROABPHittingSet_eval_ne_zero his hne
        have hzero := hall pt (List.mem_cons_of_mem [] hpt)
        rw [decide_eq_true_eq, evalROABPData_toROABPData] at hzero
        exact hne0 hzero
  · intro hzero pt _
    rw [decide_eq_true_eq, evalROABPData_toROABPData, hzero, map_zero]

/-! ### Polynomial-time rational Horner and ROABP evaluation certificates -/

private theorem length_encRat_le_of_height_le {q : ℚ} {H : ℕ} (hH : q.height ≤ H) :
    (encRat q).length ≤ 3 * H.size + 3 := by
  have h1 := Nat.size_le_size ((Rat.natAbs_num_le_height q).trans hH)
  have h2 := Nat.size_le_size ((Rat.den_le_height q).trans hH)
  rw [length_encRat]
  omega

private theorem height_natCast_le_two_pow_length (x : ℕ) :
    Rat.height (x : ℚ) ≤ 2 ^ (encNat x).length := by
  have hx : x < 2 ^ (encNat x).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.lt_size_self x
  rw [Rat.height]
  exact max_le hx.le Nat.one_le_two_pow

private theorem height_le_two_pow_length_encRat (q : ℚ) :
    q.height ≤ 2 ^ (encRat q).length := by
  rw [Rat.height]
  exact max_le (natAbs_num_lt_two_pow_length_encRat q).le (den_lt_two_pow_length_encRat q).le

private noncomputable def evalRatBaseB (p : ℕ × List ℚ) : ℕ :=
  2 * 2 ^ (encList encRat p.2).length * 2 ^ (encNat p.1).length

private noncomputable def evalRatSz (p : ℕ × List ℚ) : ℕ :=
  3 * (p.2.length * (1 + (encList encRat p.2).length + (encNat p.1).length) + 1) + 3

private theorem evalRatCoeffList_height_step (p : ℕ × List ℚ) {consumed : List ℚ} {acc a : ℚ}
    (hpre : consumed ++ [a] <+: p.2.reverse)
    (hacc : acc.height ≤ evalRatBaseB p ^ consumed.length) :
    (a + (p.1 : ℚ) * acc).height ≤ evalRatBaseB p ^ (consumed ++ [a]).length := by
  have ha_mem : a ∈ p.2 := List.mem_reverse.1 (hpre.subset (by simp))
  have ha_h : a.height ≤ 2 ^ (encList encRat p.2).length :=
    (height_le_two_pow_length_encRat a).trans
      (Nat.pow_le_pow_right (by omega) (SizedListEncoding.length_elem_le p.2 a ha_mem))
  have hx_h : Rat.height (p.1 : ℚ) ≤ 2 ^ (encNat p.1).length :=
    height_natCast_le_two_pow_length p.1
  have hstep_h : (a + (p.1 : ℚ) * acc).height ≤ evalRatBaseB p * acc.height := by
    calc (a + (p.1 : ℚ) * acc).height
        ≤ 2 * a.height * ((p.1 : ℚ) * acc).height := Rat.height_add_le _ _
      _ ≤ 2 * 2 ^ (encList encRat p.2).length * (2 ^ (encNat p.1).length * acc.height) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha_h)
            ((Rat.height_mul_le _ _).trans (Nat.mul_le_mul_right _ hx_h))
      _ = evalRatBaseB p * acc.height := by
          dsimp [evalRatBaseB]
          ring
  rw [List.length_append, List.length_singleton, pow_succ']
  exact hstep_h.trans (Nat.mul_le_mul_left _ hacc)

private theorem evalRatCoeffList_enc_bound (p : ℕ × List ℚ) {consumed : List ℚ} {acc : ℚ}
    (hpre : consumed <+: p.2.reverse)
    (hacc : acc.height ≤ evalRatBaseB p ^ consumed.length) :
    (encRat acc).length ≤ evalRatSz p := by
  have hcl : consumed.length ≤ p.2.length := by
    simpa only [List.length_reverse] using hpre.length_le
  have hbase_eq :
      evalRatBaseB p = 2 ^ (1 + (encList encRat p.2).length + (encNat p.1).length) := by
    dsimp [evalRatBaseB]
    rw [pow_add, pow_add, pow_one]
  have hpow :
      acc.height ≤
        2 ^ (p.2.length * (1 + (encList encRat p.2).length + (encNat p.1).length)) := by
    refine hacc.trans ?_
    rw [hbase_eq, ← pow_mul, mul_comm _ consumed.length]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hcl)
  have hsize_le : acc.height.size ≤
      p.2.length * (1 + (encList encRat p.2).length + (encNat p.1).length) + 1 :=
    (Nat.size_le_size hpow).trans
      (Nat.size_le.2 (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)))
  exact (length_encRat_le_of_height_le le_rfl).trans (by
    dsimp [evalRatSz]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 hsize_le) 3)

private theorem computableInPolyTime_evalRatCoeffList :
    ComputableInPolyTime
      (fun p : ℕ × List ℚ => Polynomial.evalCoeffList (p.1 : ℚ) p.2)
      (encProd encNat (encList encRat)) encRat := by
  have hpar : ComputableInPolyTime (fun p : ℕ × List ℚ => (p.1 : ℚ))
      (encProd encNat (encList encRat)) encRat := by polytime
  have hlist : ComputableInPolyTime (fun p : ℕ × List ℚ => p.2.reverse)
      (encProd encNat (encList encRat)) (encList encRat) := by polytime
  have hstep : ComputableInPolyTime
      (fun q : (ℚ × ℚ) × ℚ => q.2 + q.1.1 * q.1.2)
      (encProd (encProd encRat encRat) encRat) encRat := by polytime
  have hsz : PolyBounded (fun p : ℕ × List ℚ => (encProd encNat (encList encRat) p).length)
      evalRatSz := by
    unfold evalRatSz
    growth_poly
  let inv (p : ℕ × List ℚ) (consumed : List ℚ) (acc : ℚ) : Prop :=
    acc.height ≤ evalRatBaseB p ^ consumed.length
  have hfold := (foldlWith_spec (step := fun (z acc a : ℚ) => a + z * acc)
    hpar hlist (const (0 : ℚ)) hstep inv (fun p => by simp [inv])
    (fun p consumed acc a hpre hacc => evalRatCoeffList_height_step p hpre hacc) hsz
    (fun p consumed acc hpre hacc => evalRatCoeffList_enc_bound p hpre hacc)).1
  simpa only [Polynomial.evalCoeffList, List.foldl_reverse] using hfold

private theorem evalROABPStep_entry_polyTime :
    ComputableInPolyTime
      (fun r : ((((ROABPData × List ℕ) × List ℚ) × ℕ) × ℕ) × ℕ =>
        r.1.1.1.2.getD r.2 0 *
          Polynomial.evalCoeffList
            ((r.1.1.1.1.2.getD (r.1.1.1.1.1.order.getD r.1.1.2 0) 0 : ℕ) : ℚ)
            (((r.1.1.1.1.1.layers.getD r.1.1.2 []).getD r.2 []).getD r.1.2 []))
      (encProd (encProd (encProd (encProd (encProd encROABPData (encList encNat)) (encList encRat))
        encUnary) encUnary) encUnary)
      encRat := by
  let E0 := encProd (encProd (encProd encROABPData (encList encNat)) (encList encRat)) encUnary
  let E1 := encProd E0 encUnary
  let E2 := encProd E1 encUnary
  have hR : ComputableInPolyTime
      (fun q : ((ROABPData × List ℕ) × List ℚ) × ℕ => q.1.1.1) E0 encROABPData := by polytime
  have hpt : ComputableInPolyTime
      (fun q : ((ROABPData × List ℕ) × List ℚ) × ℕ => q.1.1.2) E0 (encList encNat) := by polytime
  have hv : ComputableInPolyTime
      (fun q : ((ROABPData × List ℕ) × List ℚ) × ℕ => q.1.2) E0 (encList encRat) := by polytime
  have ht : ComputableInPolyTime
      (fun q : ((ROABPData × List ℕ) × List ℚ) × ℕ => q.2) E0 encUnary := by polytime
  have hx := listGetDWithInput hpt (listGetDWithInput (encROABPData_order_polyTime hR) ht 0) 0
  have hmat := listGetDWithInput (encROABPData_layers_polyTime hR) ht []
  have hterm1 := listGetDWithInput (hv.comp ((fst E0 encUnary).comp (fst E1 encUnary)))
    (snd E1 encUnary) 0
  have hrow := listGetDWithInput (hmat.comp ((fst E0 encUnary).comp (fst E1 encUnary)))
    (snd E1 encUnary) []
  have hcolIdx : ComputableInPolyTime
      (fun r : ((((ROABPData × List ℕ) × List ℚ) × ℕ) × ℕ) × ℕ => r.1.2)
      E2 encUnary :=
    (fst E1 encUnary).snd'
  have hcoeff := listGetDWithInput hrow hcolIdx []
  have hterm2 := computableInPolyTime_evalRatCoeffList.comp
    ((hx.comp ((fst E0 encUnary).comp (fst E1 encUnary))).prod hcoeff)
  exact rat_mul' hterm1 hterm2

private theorem computableInPolyTime_evalROABPStep :
    ComputableInPolyTime
      (fun q : ((ROABPData × List ℕ) × List ℚ) × ℕ => evalROABPStep q.1.1 q.1.2 q.2)
      (encProd (encProd (encProd encROABPData (encList encNat)) (encList encRat)) encUnary)
      (encList encRat) := by
  have hentry := evalROABPStep_entry_polyTime
  polytime [evalROABPStep]

private theorem list_den_prod_pos (l : List ℚ) : 0 < (l.map Rat.den).prod := by
  induction l with
  | nil => simp
  | cons q l ih => exact Nat.mul_pos q.den_pos ih

private theorem prod_den_le_two_pow_encList (l : List ℚ) :
    (l.map Rat.den).prod ≤ 2 ^ (encList encRat l).length := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.prod_cons, encList_cons, List.length_append, length_delimit]
    have hq : q.den ≤ 2 ^ (encRat q).length := (den_lt_two_pow_length_encRat q).le
    have hpow : (encRat q).length ≤ 2 * (encRat q).length + 1 := by omega
    calc q.den * (l.map Rat.den).prod
        ≤ 2 ^ (encRat q).length * 2 ^ (encList encRat l).length := Nat.mul_le_mul hq ih
      _ ≤ 2 ^ (2 * (encRat q).length + 1) * 2 ^ (encList encRat l).length :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hpow)
      _ = 2 ^ (2 * (encRat q).length + 1 + (encList encRat l).length) := (pow_add 2 _ _).symm

private theorem coeffList_enc_length_le (R : ROABPData) (t i j : ℕ) :
    (encList encRat (((R.layers.getD t []).getD i []).getD j [])).length ≤
      (encROABPData R).length := by
  set L := (encROABPData R).length
  have hlayers := encROABPData_layers_length_le R
  have hmat_le : ∀ m : List (List (List ℚ)), m ∈ R.layers →
      (encList (encList (encList encRat)) m).length ≤ L :=
    fun m hm => (SizedListEncoding.length_elem_le R.layers m hm).trans hlayers
  by_cases ht : t < R.layers.length
  · have hmt : R.layers.getD t [] = R.layers[t] := (List.getElem_eq_getD (h := ht) []).symm
    have hm_le := hmt ▸ hmat_le _ (List.getElem_mem ht)
    by_cases hi : i < (R.layers.getD t []).length
    · have hri : (R.layers.getD t []).getD i [] = (R.layers.getD t [])[i] :=
        (List.getElem_eq_getD (h := hi) []).symm
      have hr_le := hri ▸ (SizedListEncoding.length_elem_le (encA := encList (encList encRat))
        (encL := encList (encList (encList encRat)))
        (R.layers.getD t []) _ (List.getElem_mem hi)).trans hm_le
      by_cases hj : j < ((R.layers.getD t []).getD i []).length
      · have hcj : ((R.layers.getD t []).getD i []).getD j [] =
            ((R.layers.getD t []).getD i [])[j] := (List.getElem_eq_getD (h := hj) []).symm
        exact hcj ▸ (SizedListEncoding.length_elem_le (encA := encList encRat)
          (encL := encList (encList encRat))
          ((R.layers.getD t []).getD i []) _ (List.getElem_mem hj)).trans hr_le
      · rw [list_getD_of_le (not_lt.1 hj)]
        simp
    · rw [list_getD_of_le (not_lt.1 hi)]
      simp
  · rw [list_getD_of_le (not_lt.1 ht)]
    simp

private theorem pt_getD_height_le (pt : List ℕ) (idx : ℕ) :
    ((pt.getD idx 0 : ℕ) : ℚ).height ≤ 2 ^ (encList encNat pt).length := by
  have hx_le : pt.getD idx 0 < 2 ^ (encList encNat pt).length := by
    by_cases hi : idx < pt.length
    · have hxp : pt.getD idx 0 = pt[idx] := (List.getElem_eq_getD (h := hi) 0).symm
      have hlen : (encNat (pt.getD idx 0)).length ≤ (encList encNat pt).length :=
        hxp ▸ (SizedListEncoding.length_elem_le pt _ (List.getElem_mem hi))
      rw [encNat_apply, Nat.size_eq_bits_len] at hlen
      exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) hlen)
    · rw [list_getD_of_le (not_lt.1 hi) 0]
      exact Nat.two_pow_pos _
  simp only [Rat.height, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
  exact max_le hx_le.le Nat.one_le_two_pow

private theorem evalCoeffList_height_le_pow {L P : ℕ} {x : ℚ} (hx : x.height ≤ 2 ^ P) :
    ∀ l : List ℚ, (∀ c ∈ l, c.height ≤ 2 ^ L) →
      (Polynomial.evalCoeffList x l).height ≤ (2 ^ (1 + L + P)) ^ l.length
  | [], _ => by simp
  | a :: l, hl => by
    rw [Polynomial.evalCoeffList_cons, List.length_cons, pow_succ]
    have ha := hl a (List.mem_cons_self ..)
    have hih := evalCoeffList_height_le_pow hx l fun c hc => hl c (List.mem_cons_of_mem _ hc)
    calc (a + x * Polynomial.evalCoeffList x l).height
        ≤ 2 * a.height * (x * Polynomial.evalCoeffList x l).height := Rat.height_add_le _ _
      _ ≤ 2 * 2 ^ L * (2 ^ P * (2 ^ (1 + L + P)) ^ l.length) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha)
            ((Rat.height_mul_le _ _).trans (Nat.mul_le_mul hx hih))
      _ = (2 ^ (1 + L + P)) ^ l.length * 2 ^ (1 + L + P) := by
          rw [pow_add, pow_add, pow_one]
          ring

private theorem coeff_evalRat_height_le (R : ROABPData) (pt : List ℕ) (t i j : ℕ) :
    (Polynomial.evalCoeffList ((pt.getD (R.order.getD t 0) 0 : ℕ) : ℚ)
      (((R.layers.getD t []).getD i []).getD j [])).height ≤
      2 ^ ((encROABPData R).length *
        (1 + (encROABPData R).length + (encList encNat pt).length)) := by
  have hcoeffs := coeffList_enc_length_le R t i j
  have hclen : (((R.layers.getD t []).getD i []).getD j []).length ≤ (encROABPData R).length :=
    (SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) _).trans hcoeffs
  have hc_h : ∀ c ∈ (((R.layers.getD t []).getD i []).getD j []),
      c.height ≤ 2 ^ (encROABPData R).length := fun c hc =>
    (height_le_two_pow_length_encRat c).trans
      (Nat.pow_le_pow_right (by omega) ((SizedListEncoding.length_elem_le _ c hc).trans hcoeffs))
  refine (evalCoeffList_height_le_pow (pt_getD_height_le pt _) _ hc_h).trans ?_
  rw [← pow_mul, mul_comm _ (((R.layers.getD t []).getD i []).getD j []).length]
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hclen)

private theorem rat_eq_divInt_of_dvd {q : ℚ} {D : ℕ} (hD : 0 < D) (hdvd : q.den ∣ D) :
    ∃ z : ℤ, q = Rat.divInt z (D : ℤ) ∧ z.natAbs = q.num.natAbs * (D / q.den) := by
  refine ⟨q.num * ((D / q.den : ℕ) : ℤ), ?_, ?_⟩
  · have hq0 : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
    have hD0 : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hD.ne'
    have hmul : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [Rat.divInt_eq_div, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      eq_div_iff (by exact_mod_cast hD0)]
    calc q * (D : ℚ) = q * (((D / q.den : ℕ) : ℚ) * (q.den : ℚ)) := by rw [hmul]
      _ = (q * (q.den : ℚ)) * ((D / q.den : ℕ) : ℚ) := by ring
      _ = (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) := by
        rw [(eq_div_iff (by exact_mod_cast hq0)).mp (Rat.num_div_den q).symm]
  · simp only [Int.natAbs_mul, Int.natAbs_natCast]

private theorem divInt_den_and_num_mul_eq {z : ℤ} {D : ℕ} (hD : 0 < D) :
    (Rat.divInt z (D : ℤ)).den ∣ D ∧
      (Rat.divInt z (D : ℤ)).num.natAbs * (D / (Rat.divInt z (D : ℤ)).den) = z.natAbs := by
  have hD0 : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hD.ne'
  set q := Rat.divInt z (D : ℤ)
  have hdvd : q.den ∣ D := by
    dsimp [q]
    rw [Rat.den_divInt]
    simp only [hD0, ↓reduceIte, Int.natAbs_natCast, Int.gcd]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hq : q = (z : ℚ) / (D : ℚ) := by
    dsimp [q]
    rw [Rat.divInt_eq_div, Int.cast_natCast]
  have hq_rat : (q.num : ℚ) * (D : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    have := (eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q).symm
    have hD_q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    calc (q.num : ℚ) * (D : ℚ) = q * (q.den : ℚ) * (D : ℚ) := by rw [this]
      _ = (q * (D : ℚ)) * (q.den : ℚ) := by ring
      _ = (z : ℚ) * (q.den : ℚ) := by rw [hq, div_mul_cancel₀ _ hD_q]
  have hq_int : q.num * (D : ℤ) = z * (q.den : ℤ) := by exact_mod_cast hq_rat
  have hmul_eq : q.num.natAbs * D = z.natAbs * q.den := by
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hq_int
  have hden_pos : 0 < q.den := q.den_pos
  have hdiv : q.num.natAbs * (D / q.den) * q.den = z.natAbs * q.den := by
    calc q.num.natAbs * (D / q.den) * q.den
        = q.num.natAbs * ((D / q.den) * q.den) := mul_assoc _ _ _
      _ = q.num.natAbs * D := by rw [Nat.div_mul_cancel hdvd]
      _ = z.natAbs * q.den := hmul_eq
  exact ⟨hdvd, Nat.eq_of_mul_eq_mul_right hden_pos hdiv⟩

private noncomputable def roabpH (p : ROABPData × List ℕ) : ℕ :=
  2 ^ ((encROABPData p.1).length * (1 + (encROABPData p.1).length + (encList encNat p.2).length))

private noncomputable def roabpQstep (p : ROABPData × List ℕ) : ℕ :=
  roabpH p ^ ((encROABPData p.1).length * (encROABPData p.1).length)

private noncomputable def roabpNstep (p : ROABPData × List ℕ) : ℕ :=
  ((encROABPData p.1).length + 1) *
    roabpH p ^ ((encROABPData p.1).length * (encROABPData p.1).length + 1)

private noncomputable def roabpS (p : ROABPData × List ℕ) : ℕ :=
  (encROABPData p.1).length + (encList encNat p.2).length

private noncomputable def roabpB (p : ROABPData × List ℕ) : ℕ :=
  3 * (2 * roabpS p +
    roabpS p * (roabpS p + (roabpS p * roabpS p + 1) * (roabpS p * (1 + roabpS p))) + 1) + 3

private noncomputable def roabpSz (p : ROABPData × List ℕ) : ℕ :=
  (encROABPData p.1).length * (2 * roabpB p + 1)

private noncomputable def roabpFoldInv (p : ROABPData × List ℕ) (consumed : List ℕ)
    (v : List ℚ) : Prop :=
  v.length ≤ (encROABPData p.1).length ∧
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (encROABPData p.1).length * roabpQstep p ^ consumed.length ∧
      ∀ q ∈ v, q.den ∣ D ∧
        q.num.natAbs * (D / q.den) ≤
          2 ^ (2 * (encROABPData p.1).length) * roabpNstep p ^ consumed.length

private def roabpStepEntry (p : ROABPData × List ℕ) (t i j : ℕ) : ℚ :=
  Polynomial.evalCoeffList ((p.2.getD (p.1.order.getD t 0) 0 : ℕ) : ℚ)
    (((p.1.layers.getD t []).getD i []).getD j [])

private def roabpStepDenList (p : ROABPData × List ℕ) (t : ℕ) : List ℕ :=
  (List.range p.1.width).flatMap fun i =>
    (List.range p.1.width).map fun j => (roabpStepEntry p t i j).den

private theorem evalROABPData_inv_init (p : ROABPData × List ℕ) :
    roabpFoldInv p [] p.1.leftVec := by
  set L := (encROABPData p.1).length
  have hlv : (encList encRat p.1.leftVec).length ≤ L := encROABPData_leftVec_length_le p.1
  refine ⟨(SizedListEncoding.length_le (encA := encRat) (encL := encList encRat)
    p.1.leftVec).trans hlv,
    (p.1.leftVec.map Rat.den).prod, list_den_prod_pos _, ?_, fun q hq => ?_⟩
  · simpa only [List.length_nil, pow_zero, mul_one] using
      (prod_den_le_two_pow_encList p.1.leftVec).trans (Nat.pow_le_pow_right (by omega) hlv)
  · refine ⟨List.dvd_prod (List.mem_map_of_mem hq), ?_⟩
    have hql : (encRat q).length ≤ L := (SizedListEncoding.length_elem_le _ q hq).trans hlv
    have hnum : q.num.natAbs ≤ 2 ^ L :=
      (natAbs_num_lt_two_pow_length_encRat q).le.trans (Nat.pow_le_pow_right (by omega) hql)
    have hden : (p.1.leftVec.map Rat.den).prod / q.den ≤ 2 ^ L :=
      (Nat.div_le_self _ _).trans
        ((prod_den_le_two_pow_encList p.1.leftVec).trans (Nat.pow_le_pow_right (by omega) hlv))
    simpa only [List.length_nil, pow_zero, mul_one, two_mul, pow_add] using
      Nat.mul_le_mul hnum hden

private theorem evalROABPData_step_Q (p : ROABPData × List ℕ) (t : ℕ)
    (hw_le : p.1.width ≤ (encROABPData p.1).length) :
    0 < (roabpStepDenList p t).prod ∧ (roabpStepDenList p t).prod ≤ roabpQstep p := by
  have hpos : 0 < (roabpStepDenList p t).prod := by
    refine Nat.pos_iff_ne_zero.2 (List.prod_ne_zero fun h0 => ?_)
    simp only [roabpStepDenList, List.mem_flatMap, List.mem_map, List.mem_range] at h0
    obtain ⟨i, _, j, _, heq⟩ := h0
    exact (roabpStepEntry p t i j).den_nz heq
  have hlen : (roabpStepDenList p t).length = p.1.width * p.1.width := by
    simp [roabpStepDenList, List.length_flatMap, List.map_const', List.sum_replicate]
  have hprod : (roabpStepDenList p t).prod ≤ roabpH p ^ (roabpStepDenList p t).length := by
    refine List.prod_le_pow_length _ (roabpH p) fun d hd => ?_
    simp only [roabpStepDenList, List.mem_flatMap, List.mem_map, List.mem_range] at hd
    obtain ⟨i, _, j, _, rfl⟩ := hd
    exact (Rat.den_le_height _).trans (coeff_evalRat_height_le p.1 p.2 t i j)
  refine ⟨hpos, hprod.trans ?_⟩
  rw [hlen]
  exact Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by omega)) (Nat.mul_le_mul hw_le hw_le)

private theorem evalROABPData_step_entry_term (p : ROABPData × List ℕ) {consumed : List ℕ}
    {v : List ℚ} {t D i j : ℕ} (hD_pos : 0 < D)
    (hv_spec : ∀ q ∈ v, q.den ∣ D ∧
      q.num.natAbs * (D / q.den) ≤
        2 ^ (2 * (encROABPData p.1).length) * roabpNstep p ^ consumed.length)
    (hi : i < p.1.width) (hj : j < p.1.width)
    (hQ_pos : 0 < (roabpStepDenList p t).prod)
    (hQ_le : (roabpStepDenList p t).prod ≤ roabpQstep p) :
    let Q := (roabpStepDenList p t).prod
    ∃ z : ℤ, v.getD i 0 * roabpStepEntry p t i j = Rat.divInt z ((D * Q : ℕ) : ℤ) ∧
      z.natAbs ≤ 2 ^ (2 * (encROABPData p.1).length) * roabpNstep p ^ consumed.length *
        (roabpH p * roabpQstep p) := by
  intro Q
  have hmi_dvd : (roabpStepEntry p t i j).den ∣ Q := by
    refine List.dvd_prod ?_
    simp only [roabpStepDenList, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨i, hi, j, hj, rfl⟩
  obtain ⟨zm, hqm, hzm⟩ := rat_eq_divInt_of_dvd hQ_pos hmi_dvd
  have hh := coeff_evalRat_height_le p.1 p.2 t i j
  have hzm_le : zm.natAbs ≤ roabpH p * roabpQstep p := by
    rw [hzm]
    exact Nat.mul_le_mul ((Rat.natAbs_num_le_height _).trans hh)
      ((Nat.div_le_self _ _).trans hQ_le)
  have hvi_spec : (v.getD i 0).den ∣ D ∧
      (v.getD i 0).num.natAbs * (D / (v.getD i 0).den) ≤
        2 ^ (2 * (encROABPData p.1).length) * roabpNstep p ^ consumed.length := by
    by_cases hiv : i < v.length
    · rw [← List.getElem_eq_getD (h := hiv)]
      exact hv_spec _ (List.getElem_mem hiv)
    · rw [list_getD_of_le (not_lt.1 hiv)]
      simp
  obtain ⟨zv, hqv, hzv⟩ := rat_eq_divInt_of_dvd hD_pos hvi_spec.1
  have hzv_le :
      zv.natAbs ≤ 2 ^ (2 * (encROABPData p.1).length) * roabpNstep p ^ consumed.length := by
    simpa [hzv] using hvi_spec.2
  refine ⟨zv * zm, ?_, (Int.natAbs_mul zv zm).le.trans (Nat.mul_le_mul hzv_le hzm_le)⟩
  rw [show (roabpStepDenList p t).prod = Q from rfl] at hqm
  rw [hqv, hqm, Rat.divInt_eq_div, Rat.divInt_eq_div]
  push_cast
  rw [div_mul_div_comm, Rat.divInt_eq_div]
  push_cast
  rfl

private theorem evalROABPData_step_entry (p : ROABPData × List ℕ) {consumed : List ℕ}
    {v : List ℚ} {t D j : ℕ} (hD_pos : 0 < D) (hw_le : p.1.width ≤ (encROABPData p.1).length)
    (hv_spec : ∀ q ∈ v, q.den ∣ D ∧
      q.num.natAbs * (D / q.den) ≤
        2 ^ (2 * (encROABPData p.1).length) * roabpNstep p ^ consumed.length)
    (hj : j < p.1.width) :
    let Q := (roabpStepDenList p t).prod
    let q := ((List.range p.1.width).map fun i => v.getD i 0 * roabpStepEntry p t i j).sum
    q.den ∣ D * Q ∧
      q.num.natAbs * ((D * Q) / q.den) ≤
        2 ^ (2 * (encROABPData p.1).length) * roabpNstep p ^ (consumed ++ [t]).length := by
  intro Q q
  set L := (encROABPData p.1).length
  obtain ⟨hQ_pos, hQ_le⟩ := evalROABPData_step_Q p t hw_le
  have hterm : ∀ i ∈ List.range p.1.width,
      ∃ z : ℤ, v.getD i 0 * roabpStepEntry p t i j = Rat.divInt z ((D * Q : ℕ) : ℤ) ∧
        z.natAbs ≤ 2 ^ (2 * L) * roabpNstep p ^ consumed.length * (roabpH p * roabpQstep p) :=
    fun i hi => evalROABPData_step_entry_term p hD_pos hv_spec (List.mem_range.1 hi) hj hQ_pos hQ_le
  choose z hz_eq hz_le using fun i hi => hterm i hi
  let zs : List ℤ := (List.range p.1.width).attach.map fun ⟨i, hi⟩ => z i hi
  have hsum_eq : q = Rat.divInt zs.sum ((D * Q : ℕ) : ℤ) := by
    have hmap : ((List.range p.1.width).map fun i => v.getD i 0 * roabpStepEntry p t i j) =
        zs.map fun w => Rat.divInt w ((D * Q : ℕ) : ℤ) := by
      dsimp [zs]
      rw [List.map_map, ← List.attach_map_val (l := List.range p.1.width)
        (f := fun i => v.getD i 0 * roabpStepEntry p t i j)]
      exact List.map_congr_left fun ⟨i, hi⟩ _ => hz_eq i hi
    dsimp [q]
    rw [hmap, sum_divInt_eq_divInt_sum, Int.natCast_mul]
  have hZ_le : zs.sum.natAbs ≤ 2 ^ (2 * L) * roabpNstep p ^ (consumed.length + 1) := by
    have h1 := natAbs_sum_le_sum_natAbs zs
    have h2 : (zs.map Int.natAbs).sum ≤
        p.1.width * (2 ^ (2 * L) * roabpNstep p ^ consumed.length * (roabpH p * roabpQstep p)) := by
      have hsl := list_sum_le_length_mul (l := zs.map Int.natAbs)
        (B := 2 ^ (2 * L) * roabpNstep p ^ consumed.length * (roabpH p * roabpQstep p))
        fun n hn => by
          simp only [zs, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hn
          obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hn
          exact hz_le i hi
      simpa [zs] using hsl
    have hN : roabpNstep p = (L + 1) * (roabpH p * roabpQstep p) := by
      dsimp [roabpNstep, roabpQstep, L]
      rw [pow_succ']
    refine h1.trans (h2.trans ?_)
    rw [pow_succ']
    calc p.1.width * (2 ^ (2 * L) * roabpNstep p ^ consumed.length * (roabpH p * roabpQstep p))
        ≤ (L + 1) * (2 ^ (2 * L) * roabpNstep p ^ consumed.length * (roabpH p * roabpQstep p)) :=
          Nat.mul_le_mul_right _ (hw_le.trans (Nat.le_succ L))
      _ = 2 ^ (2 * L) * (roabpNstep p * roabpNstep p ^ consumed.length) := by
          rw [hN]
          ring
  rw [hsum_eq, List.length_append, List.length_singleton]
  obtain ⟨hdvd, hnum⟩ := divInt_den_and_num_mul_eq (z := zs.sum) (Nat.mul_pos hD_pos hQ_pos)
  exact ⟨hdvd, hnum ▸ hZ_le⟩

private theorem evalROABPData_inv_step (p : ROABPData × List ℕ) {consumed : List ℕ}
    {v : List ℚ} {t : ℕ} (hinv : roabpFoldInv p consumed v) :
    roabpFoldInv p (consumed ++ [t]) (evalROABPStep p v t) := by
  obtain ⟨_, D, hD_pos, hD_le, hv_spec⟩ := hinv
  have hw_le : p.1.width ≤ (encROABPData p.1).length := by
    have := length_encROABPData_ge p.1
    omega
  obtain ⟨hQ_pos, hQ_le⟩ := evalROABPData_step_Q p t hw_le
  refine ⟨by simpa only [evalROABPStep, List.length_map, List.length_range] using hw_le,
    D * (roabpStepDenList p t).prod, Nat.mul_pos hD_pos hQ_pos, ?_, fun q hq => ?_⟩
  · rw [List.length_append, List.length_singleton, pow_succ]
    calc D * (roabpStepDenList p t).prod
        ≤ (2 ^ (encROABPData p.1).length * roabpQstep p ^ consumed.length) * roabpQstep p :=
          Nat.mul_le_mul hD_le hQ_le
      _ = 2 ^ (encROABPData p.1).length * (roabpQstep p ^ consumed.length * roabpQstep p) := by ring
  · simp only [evalROABPStep, List.mem_map, List.mem_range] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    exact evalROABPData_step_entry p hD_pos hw_le hv_spec hj

private theorem evalROABPData_pow_bounds (p : ROABPData × List ℕ) {consumed : List ℕ} {D : ℕ}
    (hcl : consumed.length ≤ (encROABPData p.1).length)
    (hD_le : D ≤ 2 ^ (encROABPData p.1).length * roabpQstep p ^ consumed.length) :
    let E := 2 * roabpS p +
      roabpS p * (roabpS p + (roabpS p * roabpS p + 1) * (roabpS p * (1 + roabpS p)))
    D ≤ 2 ^ E ∧
      2 ^ (2 * (encROABPData p.1).length) * roabpNstep p ^ consumed.length ≤ 2 ^ E := by
  intro E
  set L := (encROABPData p.1).length
  have hLS : L ≤ roabpS p := Nat.le_add_right L _
  have hH_le : roabpH p ≤ 2 ^ (roabpS p * (1 + roabpS p)) := by
    dsimp [roabpH]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul hLS (by dsimp [roabpS]; omega))
  have hQ_le : roabpQstep p ≤ 2 ^ (roabpS p * roabpS p * (roabpS p * (1 + roabpS p))) := by
    dsimp [roabpQstep]
    calc roabpH p ^ (L * L) ≤ (2 ^ (roabpS p * (1 + roabpS p))) ^ (L * L) :=
          Nat.pow_le_pow_left hH_le _
      _ = 2 ^ (L * L * (roabpS p * (1 + roabpS p))) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (roabpS p * roabpS p * (roabpS p * (1 + roabpS p))) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (Nat.mul_le_mul hLS hLS))
  have hN_le :
      roabpNstep p ≤ 2 ^ (roabpS p + (roabpS p * roabpS p + 1) * (roabpS p * (1 + roabpS p))) := by
    dsimp [roabpNstep]
    have hl1' : L + 1 ≤ 2 ^ roabpS p := by
      have h2L : L + 1 ≤ 2 ^ L := by
        induction L with
        | zero => simp
        | succ k ih =>
          rw [pow_succ]
          omega
      exact h2L.trans (Nat.pow_le_pow_right (by omega) hLS)
    calc (L + 1) * roabpH p ^ (L * L + 1)
        ≤ 2 ^ roabpS p * (2 ^ (roabpS p * (1 + roabpS p))) ^ (L * L + 1) :=
          Nat.mul_le_mul hl1' (Nat.pow_le_pow_left hH_le _)
      _ ≤ 2 ^ roabpS p * 2 ^ ((roabpS p * roabpS p + 1) * (roabpS p * (1 + roabpS p))) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [← pow_mul, mul_comm (roabpS p * (1 + roabpS p))]
          exact Nat.pow_le_pow_right (by omega)
            (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul hLS hLS)))
      _ = 2 ^ (roabpS p + (roabpS p * roabpS p + 1) * (roabpS p * (1 + roabpS p))) :=
          (pow_add 2 _ _).symm
  refine ⟨?_, ?_⟩
  · calc D ≤ 2 ^ L * roabpQstep p ^ consumed.length := hD_le
      _ ≤ 2 ^ roabpS p * (2 ^ (roabpS p * roabpS p * (roabpS p * (1 + roabpS p)))) ^ roabpS p :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hLS)
            ((Nat.pow_le_pow_left hQ_le _).trans (Nat.pow_le_pow_right
              (Nat.one_le_pow _ 2 (by omega)) (hcl.trans hLS)))
      _ = 2 ^ (roabpS p + roabpS p * (roabpS p * roabpS p * (roabpS p * (1 + roabpS p)))) := by
          rw [← pow_mul, mul_comm _ (roabpS p), ← pow_add]
      _ ≤ 2 ^ E := by
          refine Nat.pow_le_pow_right (by omega) ?_
          dsimp [E]
          nlinarith
  · calc 2 ^ (2 * L) * roabpNstep p ^ consumed.length
        ≤ 2 ^ (2 * roabpS p) *
            (2 ^ (roabpS p + (roabpS p * roabpS p + 1) * (roabpS p * (1 + roabpS p)))) ^ roabpS p :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 hLS))
            ((Nat.pow_le_pow_left hN_le _).trans (Nat.pow_le_pow_right
              (Nat.one_le_pow _ 2 (by omega)) (hcl.trans hLS)))
      _ = 2 ^ (2 * roabpS p +
            (roabpS p + (roabpS p * roabpS p + 1) * (roabpS p * (1 + roabpS p))) * roabpS p) := by
          rw [← pow_mul, ← pow_add]
      _ = 2 ^ E := by
          dsimp [E]
          ring_nf

private theorem evalROABPData_inv_enc_bound (p : ROABPData × List ℕ) {consumed : List ℕ}
    {v : List ℚ} (hpre : consumed <+: List.range p.1.numVars) (hinv : roabpFoldInv p consumed v) :
    (encList encRat v).length ≤ roabpSz p := by
  obtain ⟨hv_len, D, hD_pos, hD_le, hv_spec⟩ := hinv
  have hcl : consumed.length ≤ p.1.numVars := by
    simpa only [List.length_range] using hpre.length_le
  have hnv : p.1.numVars ≤ (encROABPData p.1).length := by
    have := length_encROABPData_ge p.1
    omega
  obtain ⟨hD_pow, hN_pow⟩ := evalROABPData_pow_bounds p (hcl.trans hnv) hD_le
  let E := 2 * roabpS p +
    roabpS p * (roabpS p + (roabpS p * roabpS p + 1) * (roabpS p * (1 + roabpS p)))
  have h_all_rat : ∀ q ∈ v, (encRat q).length ≤ roabpB p := fun q hq => by
    obtain ⟨hdvd, hnum⟩ := hv_spec q hq
    have hq_den : q.den ≤ 2 ^ E := (Nat.le_of_dvd hD_pos hdvd).trans hD_pow
    have hD_div : 1 ≤ D / q.den := Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) q.den_pos
    have hq_num : q.num.natAbs ≤ 2 ^ E :=
      (Nat.mul_one q.num.natAbs).symm.trans_le
        ((Nat.mul_le_mul_left _ hD_div).trans (hnum.trans hN_pow))
    have hq_h : q.height ≤ 2 ^ E := max_le hq_num hq_den
    have hE_size : (2 ^ E).size ≤ E + 1 :=
      Nat.size_le.2 (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self E))
    have hB_eq : 3 * (E + 1) + 3 = roabpB p := rfl
    exact (length_encRat_le_of_height_le hq_h).trans (by omega)
  exact length_encList_le_mul encRat (n := (encROABPData p.1).length) (b := roabpB p)
    hv_len h_all_rat

private theorem computableInPolyTime_evalROABPData :
    ComputableInPolyTime (fun p : ROABPData × List ℕ => evalROABPData p.1 p.2)
      (encProd encROABPData (encList encNat)) encRat := by
  have hpar : ComputableInPolyTime (fun p : ROABPData × List ℕ => p)
      (encProd encROABPData (encList encNat)) (encProd encROABPData (encList encNat)) := by polytime
  have hlist : ComputableInPolyTime (fun p : ROABPData × List ℕ => List.range p.1.numVars)
      (encProd encROABPData (encList encNat)) (encList encUnary) := by polytime
  have hinit : ComputableInPolyTime (fun p : ROABPData × List ℕ => p.1.leftVec)
      (encProd encROABPData (encList encNat)) (encList encRat) := by polytime
  have hsz : PolyBounded
      (fun p : ROABPData × List ℕ => (encProd encROABPData (encList encNat) p).length) roabpSz := by
    unfold roabpSz roabpB roabpS
    growth_poly
  have hfold := (foldlWith_spec hpar hlist hinit computableInPolyTime_evalROABPStep roabpFoldInv
    evalROABPData_inv_init (fun p _ _ _ _ hinv => evalROABPData_inv_step p hinv) hsz
    (fun p _ _ hpre hinv => evalROABPData_inv_enc_bound p hpre hinv)).1
  have hR : ComputableInPolyTime (fun p : ROABPData × List ℕ => p.1)
      (encProd encROABPData (encList encNat)) encROABPData := by polytime
  have hright := encROABPData_rightVec_polyTime hR
  have hw := encROABPData_width_polyTime hR
  refine rat_sum.comp (listTabulate hw ?_)
  exact rat_mul' (listGetDWithInput (hfold.comp (fst _ _)) (snd _ _) 0)
    (listGetDWithInput (hright.comp (fst _ _)) (snd _ _) 0)

/-! ### Quasi-polynomial-time PIT certificate -/

private theorem log2_add_two_le (m : ℕ) : Nat.log 2 (m + 2) ≤ Nat.log 2 m + 2 := by
  by_cases hm : m < 2
  · have h3 : m + 2 ≤ 3 := by omega
    have h1 : Nat.log 2 (m + 2) ≤ Nat.log 2 3 := Nat.log_mono_right h3
    have hlog3 : Nat.log 2 3 = 1 := by decide
    omega
  · have hm2 : m + 2 ≤ 2 * m := by omega
    calc Nat.log 2 (m + 2) ≤ Nat.log 2 (2 * m) := Nat.log_mono_right hm2
      _ = Nat.log 2 m + 1 := by
        rw [Nat.mul_comm 2 m]
        exact Nat.log_mul_base Nat.one_lt_two (by omega)
      _ ≤ Nat.log 2 m + 2 := by omega

private theorem clog2_le_log2_add_one (m : ℕ) : Nat.clog 2 m ≤ Nat.log 2 m + 1 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).2
      (Nat.lt_pow_succ_log_self Nat.one_lt_two m).le

private theorem roabpDataIsZero_gen_pow_le {dp C : ℕ} (R : ROABPData) :
    let m := (encROABPData R).length
    let L := Nat.log 2 m + 1
    let M := max (10 * C) (3 * dp) + 3
    m + (m + 1) ^ dp +
        (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1)) + 1 ≤
      2 ^ ((M + 2) * L ^ 2) := by
  intro m L M
  have hLpos : 1 ≤ L := Nat.le_add_left 1 _
  have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hLpos
  have hm2_pow : m + 2 ≤ 2 ^ (L + 2) := by
    have h1 := Nat.lt_pow_succ_log_self (b := 2) (by omega) (m + 2)
    have h2 := log2_add_two_le m
    exact h1.le.trans (Nat.pow_le_pow_right (by omega) (by dsimp [L]; omega))
  have hm1_pow : (m + 1) ^ dp ≤ 2 ^ (M * L ^ 2) := by
    have h1 : m + 1 ≤ 2 ^ (3 * L) :=
      (Nat.le_succ (m + 1)).trans (hm2_pow.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    calc (m + 1) ^ dp ≤ (2 ^ (3 * L)) ^ dp := Nat.pow_le_pow_left h1 dp
      _ = 2 ^ (3 * dp * L) := by
          rw [← pow_mul]
          ring_nf
      _ ≤ 2 ^ (M * L ^ 2) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (by dsimp [M]; omega) (by nlinarith))
  have hparams_le := length_encROABPData_ge R
  change 2 * R.numVars + 1 + (2 * R.degree + 1 + (2 * R.width + 1)) ≤ m at hparams_le
  have hsum_le : R.numVars + R.width + R.degree + 2 ≤ 2 ^ (5 * L) := by
    calc R.numVars + R.width + R.degree + 2 ≤ 4 * (m + 2) := by omega
      _ ≤ 4 * 2 ^ (L + 2) := Nat.mul_le_mul_left 4 hm2_pow
      _ = 2 ^ (L + 4) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
          ring_nf
      _ ≤ 2 ^ (5 * L) := Nat.pow_le_pow_right (by omega) (by omega)
  have hclog_le : C * (Nat.clog 2 R.numVars + 1) ≤ 2 * C * L := by
    have h1 : Nat.clog 2 R.numVars ≤ Nat.clog 2 m := Nat.clog_mono_right 2 (by omega)
    have h2 := clog2_le_log2_add_one m
    have h3 : Nat.clog 2 R.numVars + 1 ≤ 2 * L := by
      dsimp [L]
      omega
    nlinarith
  have hgen_le : (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1)) ≤
      2 ^ (M * L ^ 2) := by
    calc (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1))
        ≤ (2 ^ (5 * L)) ^ (C * (Nat.clog 2 R.numVars + 1)) := Nat.pow_le_pow_left hsum_le _
      _ ≤ (2 ^ (5 * L)) ^ (2 * C * L) := Nat.pow_le_pow_right (by omega) hclog_le
      _ = 2 ^ (10 * C * L ^ 2) := by
          rw [← pow_mul]
          ring_nf
      _ ≤ 2 ^ (M * L ^ 2) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by dsimp [M]; omega))
  have hm_le' : m + 1 ≤ 2 ^ (M * L ^ 2) := by
    refine (Nat.le_succ (m + 1)).trans (hm2_pow.trans (Nat.pow_le_pow_right (by omega) ?_))
    have h3_le : 3 * L ≤ M * L ^ 2 :=
      (Nat.mul_le_mul_left 3 (by nlinarith)).trans (Nat.mul_le_mul_right _ (by dsimp [M]; omega))
    omega
  calc m + (m + 1) ^ dp +
        (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1)) + 1
      ≤ (m + 1) + ((m + 1) ^ dp +
          (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1))) := by omega
    _ ≤ 2 ^ (M * L ^ 2) + (2 ^ (M * L ^ 2) + 2 ^ (M * L ^ 2)) :=
        Nat.add_le_add hm_le' (Nat.add_le_add hm1_pow hgen_le)
    _ ≤ 4 * 2 ^ (M * L ^ 2) := by omega
    _ = 2 ^ (M * L ^ 2 + 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
        ring_nf
    _ ≤ 2 ^ ((M + 2) * L ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith [hL2])

private theorem roabpDataIsZero_cost_le {dchk dp C clen : ℕ}
    (hlen : ∀ R : ROABPData,
      (encProd encROABPData encNatPointList
        (R, genROABPHittingSet R.numVars R.width R.degree)).length ≤
        clen * ((encROABPData R).length + (((encROABPData R).length + 1) ^ dp +
          (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1))) + 1)) :
    ∀ R : ROABPData,
      let m := (encROABPData R).length
      let L := Nat.log 2 m + 1
      let M := max (10 * C) (3 * dp) + 3
      let K := dchk * (clen + 3 + M) + M + 2
      m + ((m + 1) ^ dp +
          (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1))) +
          ((encProd encROABPData encNatPointList
            (R, genROABPHittingSet R.numVars R.width R.degree)).length + 1) ^ dchk ≤
        2 * (2 ^ (K * L ^ 2) + 1) := by
  intro R m L M K
  have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (Nat.le_add_left 1 _)
  have hSpair_le : m + ((m + 1) ^ dp +
      (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1))) + 1 ≤
      2 ^ ((M + 2) * L ^ 2) := by
    have h := roabpDataIsZero_gen_pow_le (dp := dp) (C := C) R
    dsimp [m, L, M] at h ⊢
    omega
  have hcl_pow : clen + 1 ≤ 2 ^ (clen + 1) := (Nat.lt_two_pow_self (n := clen + 1)).le
  have hmid1 : (encProd encROABPData encNatPointList
      (R, genROABPHittingSet R.numVars R.width R.degree)).length + 1 ≤
      (clen + 1) * (m + ((m + 1) ^ dp +
        (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1))) + 1) := by
    have h1pos : 1 ≤ m + ((m + 1) ^ dp +
        (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1))) + 1 := by omega
    calc (encProd encROABPData encNatPointList
            (R, genROABPHittingSet R.numVars R.width R.degree)).length + 1
        ≤ clen * (m + ((m + 1) ^ dp +
            (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1))) + 1) + 1 :=
          Nat.add_le_add_right (hlen R) 1
      _ ≤ clen * (m + ((m + 1) ^ dp +
            (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1))) + 1) +
          (m + ((m + 1) ^ dp +
            (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1))) + 1) :=
          Nat.add_le_add_left h1pos _
      _ = (clen + 1) * (m + ((m + 1) ^ dp +
            (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1))) + 1) := by ring
  have hmid2 : (encProd encROABPData encNatPointList
      (R, genROABPHittingSet R.numVars R.width R.degree)).length + 1 ≤
      2 ^ ((clen + 3 + M) * L ^ 2) := by
    calc (encProd encROABPData encNatPointList
          (R, genROABPHittingSet R.numVars R.width R.degree)).length + 1
        ≤ 2 ^ (clen + 1) * 2 ^ ((M + 2) * L ^ 2) :=
          hmid1.trans (Nat.mul_le_mul hcl_pow hSpair_le)
      _ = 2 ^ (clen + 1 + (M + 2) * L ^ 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((clen + 3 + M) * L ^ 2) :=
          Nat.pow_le_pow_right (by omega) (by nlinarith [hL2])
  have hmid_le : ((encProd encROABPData encNatPointList
      (R, genROABPHittingSet R.numVars R.width R.degree)).length + 1) ^ dchk ≤
      2 ^ (dchk * (clen + 3 + M) * L ^ 2) := by
    calc ((encProd encROABPData encNatPointList
          (R, genROABPHittingSet R.numVars R.width R.degree)).length + 1) ^ dchk
        ≤ (2 ^ ((clen + 3 + M) * L ^ 2)) ^ dchk := Nat.pow_le_pow_left hmid2 dchk
      _ = 2 ^ (dchk * (clen + 3 + M) * L ^ 2) := by
          rw [← pow_mul]
          ring_nf
  calc m + ((m + 1) ^ dp +
        (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1))) +
        ((encProd encROABPData encNatPointList
          (R, genROABPHittingSet R.numVars R.width R.degree)).length + 1) ^ dchk
      ≤ 2 ^ ((M + 2) * L ^ 2) + 2 ^ (dchk * (clen + 3 + M) * L ^ 2) := by omega
    _ ≤ 2 ^ (K * L ^ 2) + 2 ^ (K * L ^ 2) :=
        Nat.add_le_add
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by dsimp [K]; omega)))
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by dsimp [K]; omega)))
    _ ≤ 2 * (2 ^ (K * L ^ 2) + 1) := by omega

private theorem roabpDataIsZero_computableInO :
    ∃ K : ℕ, ComputableInOWithOutput roabpDataIsZero encROABPData encBool
      (fun R => 2 ^ (K * (Nat.log 2 (encROABPData R).length + 1) ^ 2))
      (fun R => 2 ^ (K * (Nat.log 2 (encROABPData R).length + 1) ^ 2)) := by
  have hcheck : ComputableInPolyTime
      (fun p : ROABPData × List (List ℕ) =>
        ([] :: p.2).all fun pt => decide (evalROABPData p.1 pt = 0))
      (encProd encROABPData encNatPointList) encBool := by
    have heval := computableInPolyTime_evalROABPData
    polytime
  obtain ⟨dchk, hchkO⟩ := hcheck.exists_computableInO_pow
  have hparams : ComputableInPolyTime
      (fun R : ROABPData => (R.numVars, (R.width, R.degree))) encROABPData encROABPParams := by
    polytime [encROABPParams]
  obtain ⟨dp, hpO⟩ := hparams.exists_computableInO_pow
  obtain ⟨C, hgen⟩ := exists_computableInO_genROABPHittingSet
  have hid : ComputableInOWithOutput (fun R : ROABPData => R) encROABPData encROABPData
      (fun R => (encROABPData R).length) (fun R => (encROABPData R).length) :=
    ComputableInOWithOutput.of_eq fun _ => rfl
  have hpair := hid.prod (hgen.comp hpO)
  have hcomp := hchkO.comp hpair
  obtain ⟨clen, hlen⟩ := hpair.length_le
  have hlen' : ∀ R : ROABPData,
      (encProd encROABPData encNatPointList
        (R, genROABPHittingSet R.numVars R.width R.degree)).length ≤
        clen * ((encROABPData R).length + (((encROABPData R).length + 1) ^ dp +
          (R.numVars + R.width + R.degree + 2) ^ (C * (Nat.clog 2 R.numVars + 1))) + 1) := by
    intro R
    have hR := hlen R
    dsimp only [Function.comp_apply] at hR
    exact hR
  let M : ℕ := max (10 * C) (3 * dp) + 3
  let K : ℕ := dchk * (clen + 3 + M) + M + 2
  exact ⟨K, (hcomp.mono 2 (roabpDataIsZero_cost_le hlen')
    (roabpDataIsZero_cost_le hlen')).of_enc_eq fun _ => rfl⟩

/-- **Quasipolynomial-time deterministic PIT for unknown-order rational ROABPs.** -/
theorem unknownOrderROABPPIT_mem_QP :
    UnknownOrderROABPPIT ∈ Complexity.QP encUnknownOrderROABP := by
  obtain ⟨K, hO⟩ := roabpDataIsZero_computableInO
  have hO' : ComputableInOWithOutput (roabpDataIsZero ∘ toROABPData) encUnknownOrderROABP encBool
      (fun P => 2 ^ (K * (Nat.log 2 (encUnknownOrderROABP P).length + 1) ^ 2))
      (fun P => 2 ^ (K * (Nat.log 2 (encUnknownOrderROABP P).length + 1) ^ 2)) :=
    hO.of_encIn_eq toROABPData fun _ => rfl
  have hdt : UnknownOrderROABPPIT ∈ Complexity.DTIME encUnknownOrderROABP
      (fun m => 2 ^ (K * (Nat.log 2 m + 1) ^ 2)) := by
    have hset : UnknownOrderROABPPIT = {P | (roabpDataIsZero ∘ toROABPData) P = true} := by
      ext ⟨n, d, w, P⟩
      simp only [Set.mem_ofPred_eq, mem_unknownOrderROABPPIT, Function.comp_apply]
      exact (roabpDataIsZero_toROABPData P).symm
    rw [hset]
    exact setOf_mem_DTIME_of_computableInO hO' fun _ => le_rfl
  refine DTIME_subset_QP (K + 2) (DTIME_mono_of_le_mul_add (C := 2 ^ K) (fun m => ?_) hdt)
  by_cases hm : m < 2
  · have hm_log : Nat.log 2 m = 0 := Nat.log_eq_zero_iff.2 (Or.inl hm)
    simp only [hm_log, zero_add, one_pow, mul_one]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_two_pow)) (Nat.le_add_right _ _)
  · have h2le : 2 ≤ Nat.log 2 m + 1 := by
      have : 1 ≤ Nat.log 2 m := Nat.log_pos (by omega) (by omega)
      omega
    have hK_le : K ≤ (Nat.log 2 m + 1) ^ K := by
      have h1 : K < 2 ^ K := Nat.lt_two_pow_self
      exact h1.le.trans (Nat.pow_le_pow_left h2le K)
    have hexp : K * (Nat.log 2 m + 1) ^ 2 ≤ (Nat.log 2 m + 1) ^ (K + 2) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hK_le
    calc 2 ^ (K * (Nat.log 2 m + 1) ^ 2)
        ≤ 2 ^ ((Nat.log 2 m + 1) ^ (K + 2)) := Nat.pow_le_pow_right (by omega) hexp
      _ ≤ 2 ^ K * 2 ^ ((Nat.log 2 m + 1) ^ (K + 2)) + 2 ^ K :=
          (Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow)).trans (Nat.le_add_right _ _)

end Cslib.Circuits.Arithmetic
