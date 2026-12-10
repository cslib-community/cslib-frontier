/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.List.GetD

/-!
# Executable represented-ring and represented-field arithmetic and Lagrange interpolation

Executable arithmetic operations (`Cslib.FieldOps`) on a raw carrier `α` representing a commutative
ring or finite field, shared across represented-field sum-check, Galois-ring interpolation, and
modular polynomial interpolation:

* **Ring and field lawfulness** (`FieldOps.RingLawful`, `FieldOps.Lawful`): homomorphism laws into
  a `CommRing R` (for polynomial arithmetic and coefficient-list interpolation given inverted
  denominators) and field inversion / distinct-node laws into a `Field F`.
* **Pointwise and coefficient-list Lagrange interpolation** (`FieldOps.lagrangeEval`,
  `FieldOps.padd`, `FieldOps.psmul`, `FieldOps.pmulLinear`, `FieldOps.peval`, `FieldOps.basisNum`,
  `FieldOps.basisDen`, `FieldOps.interp`) with algebraic correctness and compositional
  polynomial-time certificates (`FieldOps.IsPolyTime`).
* **Totalized `ZMod p` instantiation** (`FieldOps.zmodOps`): executable operations on `ℕ` modulo
  `max p 1` (`p - 1 + 1`), lawful for `[NeZero p]` / `[Fact p.Prime]` and polynomial-time in unary.

## Main definitions

* `Cslib.FieldOps`, `Cslib.FieldOps.RingLawful`, `Cslib.FieldOps.Lawful`,
  `Cslib.FieldOps.IsPolyTime`.
* `Cslib.FieldOps.lagrangeEval`, `Cslib.FieldOps.padd`, `Cslib.FieldOps.psmul`,
  `Cslib.FieldOps.pmulLinear`, `Cslib.FieldOps.peval`, `Cslib.FieldOps.basisNum`,
  `Cslib.FieldOps.basisDen`, `Cslib.FieldOps.interp`.
* `Cslib.FieldOps.zmodOps`.

## Main results

* `Cslib.FieldOps.RingLawful.ofCoeffList_interp`,
  `Cslib.FieldOps.RingLawful.eval_ofCoeffList_interp`,
  `Cslib.FieldOps.RingLawful.isUnit_toRing_basisDen`.
* `Cslib.FieldOps.Lawful.toField_lagrangeEval`, `Cslib.FieldOps.Lawful.eval_ofCoeffList_interp`.
* `Cslib.FieldOps.IsPolyTime.lagrangeEval`, `Cslib.FieldOps.IsPolyTime.interp`.
* `Cslib.FieldOps.zmodOps_ringLawful`, `Cslib.FieldOps.zmodOps_lawful`,
  `Cslib.FieldOps.zmodOps_isPolyTime`.
-/

public section

namespace Cslib

open Finset Polynomial Turing.MultiTapeTM

/-- Executable arithmetic operations on a raw carrier `α` representing a commutative ring or finite
field, with a canonical normalizer `norm` and an enumeration `node : ℕ → α` of interpolation nodes
and challenge elements. -/
structure FieldOps (α : Type) where
  /-- Representative of the additive identity `0`. -/
  zero : α
  /-- Representative of the multiplicative identity `1`. -/
  one : α
  /-- Canonical normalizer sending equivalent representatives to a common value. -/
  norm : α → α
  /-- Multiplicative inverse on representatives (arbitrary on non-units). -/
  inv : α → α
  /-- Addition on representatives. -/
  add : α → α → α
  /-- Subtraction on representatives. -/
  sub : α → α → α
  /-- Multiplication on representatives. -/
  mul : α → α → α
  /-- Enumeration of interpolation nodes and challenge elements. -/
  node : ℕ → α

namespace FieldOps

section Ops

variable {α : Type}

/-- Product of a list of representatives, left-folded from `ops.one`. -/
@[expose] def listProd (ops : FieldOps α) (ls : List α) : α :=
  ls.foldl ops.mul ops.one

/-- Executable Lagrange interpolation of `(ops.node 0, ys[0]), …, (ops.node D, ys[D])` evaluated
at `z` using `ops`. -/
@[expose] def lagrangeEval (ops : FieldOps α) (D : ℕ) (z : α) (ys : List α) : α :=
  ((List.range (D + 1)).map fun u =>
    ops.mul (ys.getD u ops.zero)
      (ops.listProd ((List.range (D + 1)).map fun v =>
        if v = u then ops.one
        else ops.mul (ops.sub z (ops.node v)) (ops.inv (ops.sub (ops.node u) (ops.node v))))))
    |>.foldl ops.add ops.zero

/-- Coefficientwise sum of two constant-term-first polynomial coefficient lists. -/
@[expose] def padd (ops : FieldOps α) (P Q : List α) : List α :=
  (List.range (max P.length Q.length)).map fun k =>
    ops.add (P.getD k ops.zero) (Q.getD k ops.zero)

/-- Scaling a polynomial coefficient list by a ring element. -/
@[expose] def psmul (ops : FieldOps α) (c : α) (P : List α) : List α :=
  P.map fun a => ops.mul c a

/-- Multiplication of a polynomial coefficient list by `X - v`. -/
@[expose] def pmulLinear (ops : FieldOps α) (v : α) (P : List α) : List α :=
  (List.range (P.length + 1)).map fun k =>
    ops.sub ((ops.zero :: P).getD k ops.zero) (ops.mul v (P.getD k ops.zero))

/-- Horner evaluation of a constant-term-first polynomial coefficient list at `z`. -/
@[expose] def peval (ops : FieldOps α) (P : List α) (z : α) : α :=
  P.foldr (fun a acc => ops.add a (ops.mul z acc)) ops.zero

/-- The numerator `∏_{j < v.length, j ≠ i} (X - v_j)` of the `i`-th Lagrange basis polynomial. -/
@[expose] def basisNum (ops : FieldOps α) (v : List α) (i : ℕ) : List α :=
  (List.range v.length).foldl
    (fun P j => if j = i then P else ops.pmulLinear (v.getD j ops.zero) P) [ops.one]

/-- The denominator `∏_{j < v.length, j ≠ i} (v_i - v_j)` of the `i`-th Lagrange basis
polynomial. -/
@[expose] def basisDen (ops : FieldOps α) (v : List α) (i : ℕ) : α :=
  (List.range v.length).foldl
    (fun d j => if j = i then d else ops.mul d (ops.sub (v.getD i ops.zero) (v.getD j ops.zero)))
    ops.one

/-- Constant-term-first coefficient list of the Lagrange interpolant of `y` at explicit nodes
`v`. -/
@[expose] def interp (ops : FieldOps α) (v y : List α) : List α :=
  (List.range v.length).foldl (fun P i =>
    ops.padd P (ops.psmul (ops.mul (y.getD i ops.zero) (ops.inv (ops.basisDen v i)))
      (ops.basisNum v i))) []

/-- Any predicate satisfied by `init` and every output of `op` holds on `ls.foldl op init`. -/
theorem foldl_closed {P : α → Prop} {op : α → α → α} {init : α}
    (hinit : P init) (hop : ∀ a b, P (op a b)) (ls : List α) :
    P (ls.foldl op init) := by
  induction ls generalizing init with
  | nil => exact hinit
  | cons x ls ih => exact ih (hop init x)

/-- Any predicate satisfied by `ops.zero` and every output of `ops.add` holds on
`ops.lagrangeEval`. -/
theorem lagrangeEval_closed (ops : FieldOps α) {P : α → Prop}
    (hzero : P ops.zero) (hadd : ∀ a b, P (ops.add a b)) (D : ℕ) (z : α) (ys : List α) :
    P (ops.lagrangeEval D z ys) :=
  foldl_closed hzero hadd _

/-- Length of `ops.padd`. -/
@[simp] theorem length_padd (ops : FieldOps α) (P Q : List α) :
    (ops.padd P Q).length = max P.length Q.length := by
  simp [padd]

/-- Length of `ops.psmul`. -/
@[simp] theorem length_psmul (ops : FieldOps α) (c : α) (P : List α) :
    (ops.psmul c P).length = P.length := by
  simp [psmul]

/-- Length of `ops.pmulLinear`. -/
@[simp] theorem length_pmulLinear (ops : FieldOps α) (v : α) (P : List α) :
    (ops.pmulLinear v P).length = P.length + 1 := by
  simp [pmulLinear]

private theorem mem_padd_closed (ops : FieldOps α) {P : α → Prop}
    (hadd : ∀ a b, P (ops.add a b)) (p q : List α) {a : α} (ha : a ∈ ops.padd p q) : P a := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
  exact hadd _ _

/-- The basis numerator has one more coefficient than its number of linear factors. -/
theorem length_basisNum (ops : FieldOps α) (v : List α) (i : ℕ) :
    (ops.basisNum v i).length = if i < v.length then v.length else v.length + 1 := by
  have h (m : ℕ) : ((List.range m).foldl
      (fun P j => if j = i then P else ops.pmulLinear (v.getD j ops.zero) P) [ops.one]).length =
      if i < m then m else m + 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hmi : m = i
      · subst hmi
        simpa using ih
      · simp only [hmi, ↓reduceIte, length_pmulLinear, ih]
        by_cases hm : i < m
        · simp [hm, Nat.lt_succ_of_lt hm]
        · simp [hm, show ¬ i < m + 1 by omega]
  exact h v.length

/-- Interpolation returns one coefficient per node, including any trailing zeros. -/
theorem length_interp (ops : FieldOps α) (v y : List α) : (ops.interp v y).length = v.length := by
  have h (m : ℕ) (hm : m ≤ v.length) : ((List.range m).foldl (fun P i =>
      ops.padd P (ops.psmul (ops.mul (y.getD i ops.zero) (ops.inv (ops.basisDen v i)))
        (ops.basisNum v i))) []).length = if m = 0 then 0 else v.length := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        length_padd, length_psmul, length_basisNum, ih (by omega)]
      simp only [Nat.succ_ne_zero, show m < v.length by omega, ↓reduceIte]
      split <;> simp
  rw [interp, h _ le_rfl]
  split <;> omega

/-- Every coefficient returned by `ops.interp` is an output of `ops.add`. -/
theorem mem_interp_closed (ops : FieldOps α) {P : α → Prop}
    (hadd : ∀ a b, P (ops.add a b)) (v y : List α) {a : α} (ha : a ∈ ops.interp v y) : P a := by
  have h : ∀ w ∈ ops.interp v y, P w := by
    unfold interp
    refine (List.range v.length).foldlRecOn (motive := fun l : List α => ∀ w ∈ l, P w)
      _ (by simp) fun _ _ _ _ _ hw => ops.mem_padd_closed hadd _ _ hw
  exact h a ha

/-- The degree of the polynomial represented by `ops.interp v y` is strictly below `v.length`. -/
theorem degree_ofCoeffList_interp_lt {R : Type*} [Semiring R] (ops : FieldOps α) (toRing : α → R)
    (v y : List α) :
    (ofCoeffList ((ops.interp v y).map toRing)).degree < v.length :=
  (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun _ hk => by
    rw [coeff_ofCoeffList, List.getD_eq_default _ _ (by simp [length_interp, hk])]

end Ops

/-! ### Algebraic correctness: `CommRing` (`RingLawful`) and `Field` (`Lawful`) -/

/-- Ring-homomorphism correctness of `ops : FieldOps α` as a representation of a commutative ring
`R` via `toRing`, without requiring inversion, canonical normalization, or interpolation nodes. -/
structure RingLawful {α : Type} {R : Type*} [CommRing R]
    (ops : FieldOps α) (toRing : α → R) : Prop where
  /-- `ops.zero` represents `0`. -/
  toRing_zero : toRing ops.zero = 0
  /-- `ops.one` represents `1`. -/
  toRing_one : toRing ops.one = 1
  /-- `ops.norm` preserves the represented ring element. -/
  toRing_norm : ∀ a, toRing (ops.norm a) = toRing a
  /-- `ops.add` represents ring addition. -/
  toRing_add : ∀ a b, toRing (ops.add a b) = toRing a + toRing b
  /-- `ops.sub` represents ring subtraction. -/
  toRing_sub : ∀ a b, toRing (ops.sub a b) = toRing a - toRing b
  /-- `ops.mul` represents ring multiplication. -/
  toRing_mul : ∀ a b, toRing (ops.mul a b) = toRing a * toRing b

namespace RingLawful

variable {α : Type} {R : Type*} [CommRing R] {ops : FieldOps α} {toRing : α → R}

private theorem map_foldl {β : Type*} {f : α → β} {op : α → α → α} {op' : β → β → β}
    (hop : ∀ a b, f (op a b) = op' (f a) (f b)) (init : α) (ls : List α) :
    f (ls.foldl op init) = (ls.map f).foldl op' (f init) := by
  induction ls generalizing init with
  | nil => rfl
  | cons x ls ih => rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih, hop]

/-- `toRing` commutes with `ops.listProd`. -/
theorem map_listProd (h : ops.RingLawful toRing) (ls : List α) :
    toRing (ops.listProd ls) = (ls.map toRing).prod := by
  rw [listProd, map_foldl h.toRing_mul, h.toRing_one, List.prod_eq_foldl]

private theorem map_foldl_add (h : ops.RingLawful toRing) (ls : List α) :
    toRing (ls.foldl ops.add ops.zero) = (ls.map toRing).sum := by
  rw [map_foldl h.toRing_add, h.toRing_zero, List.sum_eq_foldl]

/-- Coefficient-list addition represents polynomial addition. -/
theorem ofCoeffList_padd (h : ops.RingLawful toRing) (P Q : List α) :
    ofCoeffList ((ops.padd P Q).map toRing) =
      ofCoeffList (P.map toRing) + ofCoeffList (Q.map toRing) := by
  ext k
  rw [coeff_add, coeff_ofCoeffList, coeff_ofCoeffList, coeff_ofCoeffList]
  by_cases hk : k < max P.length Q.length
  · rw [List.getD_eq_getElem _ _ (by simp [padd, hk])]
    simp only [padd, List.getElem_map, List.getElem_range, h.toRing_add,
      ← h.toRing_zero, List.getD_map]
  · rw [List.getD_eq_default _ _ (by simp [padd]; omega),
      List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega), add_zero]

/-- Coefficient-list scalar multiplication represents scalar multiplication in `R[X]`. -/
theorem ofCoeffList_psmul (h : ops.RingLawful toRing) (c : α) (P : List α) :
    ofCoeffList ((ops.psmul c P).map toRing) = C (toRing c) * ofCoeffList (P.map toRing) := by
  ext k
  rw [coeff_C_mul, coeff_ofCoeffList, coeff_ofCoeffList]
  by_cases hk : k < P.length
  · rw [List.getD_eq_getElem _ _ (by simp [psmul, hk]),
      List.getD_eq_getElem _ _ (by simp [hk])]
    simp only [psmul, List.getElem_map, h.toRing_mul]
  · rw [List.getD_eq_default _ _ (by simp [psmul]; omega),
      List.getD_eq_default _ _ (by simp; omega), mul_zero]

/-- `ops.pmulLinear v P` represents `(X - C (toRing v)) * P`. -/
theorem ofCoeffList_pmulLinear (h : ops.RingLawful toRing) (v : α) (P : List α) :
    ofCoeffList ((ops.pmulLinear v P).map toRing) =
      (X - C (toRing v)) * ofCoeffList (P.map toRing) := by
  ext k
  rw [sub_mul, coeff_sub, coeff_C_mul, coeff_ofCoeffList, coeff_ofCoeffList]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero, List.getD_eq_getElem _ _ (by simp [pmulLinear])]
    simp only [pmulLinear, List.getElem_map, List.getElem_range, List.getD_cons_zero,
      h.toRing_sub, h.toRing_zero, h.toRing_mul]
    rw [← h.toRing_zero, List.getD_map]
  | succ k =>
    rw [coeff_X_mul, coeff_ofCoeffList]
    by_cases hk : k < P.length
    · rw [List.getD_eq_getElem _ _ (by simp [pmulLinear, hk])]
      simp only [pmulLinear, List.getElem_map, List.getElem_range, List.getD_cons_succ,
        h.toRing_sub, h.toRing_mul, ← h.toRing_zero, List.getD_map]
    · rw [List.getD_eq_default _ _ (by simp [pmulLinear]; omega),
        List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (by simp; omega), mul_zero, sub_self]

/-- Horner evaluation `ops.peval` agrees with polynomial evaluation in `R`. -/
theorem toRing_peval (h : ops.RingLawful toRing) (P : List α) (z : α) :
    toRing (ops.peval P z) = (ofCoeffList (P.map toRing)).eval (toRing z) := by
  induction P with
  | nil => simp [peval, h.toRing_zero]
  | cons a P ih =>
    rw [peval, List.foldr_cons, ← peval, h.toRing_add, h.toRing_mul, ih,
      List.map_cons, ofCoeffList_cons, eval_add, eval_C, eval_mul, eval_X]

/-- `ops.basisNum v i` represents `∏_{j < v.length, j ≠ i} (X - v_j)`. -/
theorem ofCoeffList_basisNum (h : ops.RingLawful toRing) (v : List α) (i : ℕ) :
    ofCoeffList ((ops.basisNum v i).map toRing) =
      ∏ j ∈ (range v.length).erase i, (X - C (toRing (v.getD j ops.zero))) := by
  have hfold (m : ℕ) : ofCoeffList (((List.range m).foldl
      (fun P j => if j = i then P else ops.pmulLinear (v.getD j ops.zero) P) [ops.one]).map
        toRing) =
      ∏ j ∈ (range m).erase i, (X - C (toRing (v.getD j ops.zero))) := by
    induction m with
    | zero => simp [h.toRing_one, ofCoeffList_cons]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, range_add_one]
      by_cases hmi : m = i
      · subst hmi
        simp only [↓reduceIte]
        rw [ih, erase_insert (by simp), Finset.erase_eq_of_notMem (by simp)]
      · simp only [hmi, ↓reduceIte]
        rw [h.ofCoeffList_pmulLinear, ih, erase_insert_of_ne hmi, prod_insert (by simp)]
  exact hfold v.length

/-- `ops.basisDen v i` represents `∏_{j < v.length, j ≠ i} (v_i - v_j)`. -/
theorem toRing_basisDen (h : ops.RingLawful toRing) (v : List α) (i : ℕ) :
    toRing (ops.basisDen v i) =
      ∏ j ∈ (range v.length).erase i,
        (toRing (v.getD i ops.zero) - toRing (v.getD j ops.zero)) := by
  have hfold (m : ℕ) : toRing ((List.range m).foldl
      (fun d j => if j = i then d
        else ops.mul d (ops.sub (v.getD i ops.zero) (v.getD j ops.zero)))
      ops.one) =
      ∏ j ∈ (range m).erase i, (toRing (v.getD i ops.zero) - toRing (v.getD j ops.zero)) := by
    induction m with
    | zero => simp [h.toRing_one]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, range_add_one]
      by_cases hmi : m = i
      · subst hmi
        simp only [↓reduceIte]
        rw [ih, erase_insert (by simp), Finset.erase_eq_of_notMem (by simp)]
      · simp only [hmi, ↓reduceIte]
        rw [h.toRing_mul, h.toRing_sub, ih, erase_insert_of_ne hmi, prod_insert (by simp), mul_comm]
  exact hfold v.length

/-- Pairwise unit differences of the decoded nodes make each Lagrange denominator a unit. -/
theorem isUnit_toRing_basisDen (h : ops.RingLawful toRing) {v : List α}
    (hunit : Pairwise fun i j : Fin v.length =>
      IsUnit (toRing (v.getD i ops.zero) - toRing (v.getD j ops.zero))) (i : Fin v.length) :
    IsUnit (toRing (ops.basisDen v i)) := by
  rw [h.toRing_basisDen, IsUnit.prod_iff]
  intro j hj
  obtain ⟨hne, hmem⟩ := mem_erase.mp hj
  exact hunit (i := i) (j := ⟨j, mem_range.mp hmem⟩) fun heq => hne (congrArg Fin.val heq.symm)

/-- **Lagrange formula**: `ops.interp v y` represents the Lagrange sum with the computed inverses
of the denominators. -/
theorem ofCoeffList_interp (h : ops.RingLawful toRing) (v y : List α) :
    ofCoeffList ((ops.interp v y).map toRing) = ∑ i ∈ range v.length,
      C (toRing (y.getD i ops.zero) * toRing (ops.inv (ops.basisDen v i))) *
        ∏ j ∈ (range v.length).erase i, (X - C (toRing (v.getD j ops.zero))) := by
  have hfold (m : ℕ) : ofCoeffList (((List.range m).foldl (fun P i =>
      ops.padd P (ops.psmul (ops.mul (y.getD i ops.zero) (ops.inv (ops.basisDen v i)))
        (ops.basisNum v i))) []).map toRing) = ∑ i ∈ range m,
      C (toRing (y.getD i ops.zero) * toRing (ops.inv (ops.basisDen v i))) *
        ∏ j ∈ (range v.length).erase i, (X - C (toRing (v.getD j ops.zero))) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sum_range_succ,
        h.ofCoeffList_padd, ih, h.ofCoeffList_psmul, h.toRing_mul, h.ofCoeffList_basisNum]
  exact hfold v.length

/-- **Ring interpolation property**: given correct inverses of the Lagrange denominators,
`ops.interp v y` takes the value `y[k]` at each node `v[k]`. -/
theorem eval_ofCoeffList_interp (h : ops.RingLawful toRing) (v y : List α)
    (hinv : ∀ i < v.length,
      toRing (ops.basisDen v i) * toRing (ops.inv (ops.basisDen v i)) = 1)
    {k : ℕ} (hk : k < v.length) :
    (ofCoeffList ((ops.interp v y).map toRing)).eval (toRing (v.getD k ops.zero)) =
      toRing (y.getD k ops.zero) := by
  rw [h.ofCoeffList_interp v y, eval_finsetSum, sum_eq_single k]
  · rw [eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    rw [← h.toRing_basisDen, mul_assoc, mul_comm (toRing (ops.inv _)), hinv k hk, mul_one]
  · intro i _ hik
    rw [eval_mul, eval_prod, prod_eq_zero (i := k) (mem_erase.mpr ⟨Ne.symm hik, mem_range.mpr hk⟩)
      (by simp), mul_zero]
  · intro hk'
    exact absurd (mem_range.mpr hk) hk'

end RingLawful

/-- Algebraic correctness of `ops : FieldOps α` as a representation of a field `F` via `toField`,
extending `RingLawful` with canonical normalization, multiplicative inversion on nonzero elements,
and `q` distinct nodes `ops.node 0, …, ops.node (q - 1)` mapping `0 ↦ 0` and `1 ↦ 1`. -/
structure Lawful {α : Type} {F : Type*} [Field F]
    (ops : FieldOps α) (toField : α → F) (q : ℕ) : Prop extends ops.RingLawful toField where
  /-- `ops.norm` agrees on two inputs iff they represent the same field element. -/
  norm_eq_iff : ∀ a b, ops.norm a = ops.norm b ↔ toField a = toField b
  /-- `ops.inv` represents multiplicative inversion on nonzero elements. -/
  toField_inv : ∀ {a}, toField a ≠ 0 → toField (ops.inv a) = (toField a)⁻¹
  /-- Node `0` represents `0`. -/
  toField_node_zero : toField (ops.node 0) = 0
  /-- Node `1` represents `1`. -/
  toField_node_one : toField (ops.node 1) = 1
  /-- The first `q` nodes represent distinct elements of `F`. -/
  node_injOn : Set.InjOn (fun v : ℕ => toField (ops.node v)) (Finset.range q : Set ℕ)

namespace Lawful

variable {α : Type} {F : Type*} [Field F] {ops : FieldOps α} {toField : α → F} {q : ℕ}

/-- The first `D + 1` nodes represent distinct elements of `F` whenever `D < q`. -/
theorem node_injOn_succ (h : ops.Lawful toField q) {D : ℕ} (hD : D < q) :
    Set.InjOn (fun v : ℕ => toField (ops.node v)) (Finset.range (D + 1) : Set ℕ) :=
  h.node_injOn.mono (Finset.coe_subset.2 (Finset.range_mono (Nat.succ_le_of_lt hD)))

/-- Interpreting `ops.lagrangeEval D z ys` in `F` equals evaluating `Lagrange.interpolate` on the
nodes `ops.node 0, …, ops.node D` whenever `D < q`. -/
theorem toField_lagrangeEval (h : ops.Lawful toField q) {D : ℕ} (hD : D < q)
    (z : α) (ys : List α) :
    toField (ops.lagrangeEval D z ys) =
      (Lagrange.interpolate (Finset.range (D + 1)) (fun v : ℕ => toField (ops.node v))
        (fun u => toField (ys.getD u ops.zero))).eval (toField z) := by
  have hinj := h.node_injOn_succ hD
  rw [lagrangeEval, h.map_foldl_add, List.map_map,
    Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Function.comp_apply, h.toRing_mul, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C]
  refine congrArg (_ * ·) ?_
  rw [h.map_listProd, List.map_map,
    List.prod_map_range, Fin.prod_univ_eq_prod_range, Lagrange.eval_basis,
    ← Finset.mul_prod_erase _ _ hu]
  simp only [Function.comp_apply, ↓reduceIte, h.toRing_one, one_mul]
  refine Finset.prod_congr rfl fun v hv => ?_
  obtain ⟨hne, hvmem⟩ := Finset.mem_erase.1 hv
  have hsubne : toField (ops.sub (ops.node u) (ops.node v)) ≠ 0 := by
    rw [h.toRing_sub]
    exact sub_ne_zero.2 fun heq => hne (hinj hu hvmem heq).symm
  simp only [hne, ↓reduceIte, h.toRing_mul, h.toRing_sub, h.toField_inv hsubne, div_eq_mul_inv]

/-- **Field interpolation property**: at pairwise distinct decoded nodes in `F`, `ops.interp v y`
takes the value `y[k]` at each node `v[k]`. -/
theorem eval_ofCoeffList_interp (h : ops.Lawful toField q) {v y : List α}
    (hinj : Pairwise fun i j : Fin v.length =>
      toField (v.getD i ops.zero) ≠ toField (v.getD j ops.zero))
    {k : ℕ} (hk : k < v.length) :
    (ofCoeffList ((ops.interp v y).map toField)).eval (toField (v.getD k ops.zero)) =
      toField (y.getD k ops.zero) := by
  refine h.toRingLawful.eval_ofCoeffList_interp v y (fun i hi => ?_) hk
  have hne : toField (ops.basisDen v i) ≠ 0 := by
    rw [h.toRing_basisDen, Finset.prod_ne_zero_iff]
    intro j hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hj
    exact sub_ne_zero.2 <| hinj (i := ⟨i, hi⟩) (j := ⟨j, Finset.mem_range.1 hmem⟩)
      fun heq => hne (congrArg Fin.val heq).symm
  rw [h.toField_inv hne, mul_inv_cancel₀ hne]

end Lawful

/-! ### Polynomial-time certificates for `FieldOps` -/

/-- Encoding of a parameterized binary-operation input `(s, a, b)` as
`encProd encπ (encProd encα encα)`: framed parameter, framed first operand, and unframed second
operand. -/
abbrev encBinOpArgs {π α : Type} (encπ : π ↪ List Bool) (encα : α ↪ List Bool) :
    π × α × α ↪ List Bool :=
  encProd encπ (encProd encα encα)

/-- Polynomial-time certificate for a parameterized family `ops : π → FieldOps α`, together with
a parameter-only polynomial bound on the encoded lengths of `norm`, `add`, `sub`, and `mul` outputs
(the operations feeding fold accumulators and verifier step outputs; `zero` and `one` are already
bounded in `(encπ s).length` by `zero_pt` and `one_pt`). -/
structure IsPolyTime {π α : Type} (ops : π → FieldOps α)
    (encπ : π ↪ List Bool) (encα : α ↪ List Bool) : Prop where
  /-- `zero` is polynomial-time computable from the parameter. -/
  zero_pt : ComputableInPolyTime (fun s => (ops s).zero) encπ encα
  /-- `one` is polynomial-time computable from the parameter. -/
  one_pt : ComputableInPolyTime (fun s => (ops s).one) encπ encα
  /-- `norm` is polynomial-time computable. -/
  norm_pt : ComputableInPolyTime (fun t : π × α => (ops t.1).norm t.2) (encProd encπ encα) encα
  /-- `inv` is polynomial-time computable. -/
  inv_pt : ComputableInPolyTime (fun t : π × α => (ops t.1).inv t.2) (encProd encπ encα) encα
  /-- `add` is polynomial-time computable. -/
  add_pt : ComputableInPolyTime (fun t : π × α × α => (ops t.1).add t.2.1 t.2.2)
    (encBinOpArgs encπ encα) encα
  /-- `sub` is polynomial-time computable. -/
  sub_pt : ComputableInPolyTime (fun t : π × α × α => (ops t.1).sub t.2.1 t.2.2)
    (encBinOpArgs encπ encα) encα
  /-- `mul` is polynomial-time computable. -/
  mul_pt : ComputableInPolyTime (fun t : π × α × α => (ops t.1).mul t.2.1 t.2.2)
    (encBinOpArgs encπ encα) encα
  /-- `node` is polynomial-time computable from the parameter and a unary index. -/
  node_pt : ComputableInPolyTime (fun t : π × ℕ => (ops t.1).node t.2) (encProd encπ encUnary) encα
  /-- Uniform polynomial bound in `(encπ s).length` on encoded outputs of `norm`, `add`, `sub`,
  and `mul`. -/
  elemBound : ∃ B : π → ℕ, PolyBounded (fun s => (encπ s).length) B ∧
    (∀ s a, (encα ((ops s).norm a)).length ≤ B s) ∧
    (∀ s a b, (encα ((ops s).add a b)).length ≤ B s) ∧
    (∀ s a b, (encα ((ops s).sub a b)).length ≤ B s) ∧
    (∀ s a b, (encα ((ops s).mul a b)).length ≤ B s)

namespace IsPolyTime

open ComputableInPolyTime

/-- Dynamic-default `List.getD` is polynomial-time in the list, unary index, and default value. -/
theorem listGetD_dyn {α γ : Type} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {ls : γ → List α} {idx : γ → ℕ} {d : γ → α}
    (hls : ComputableInPolyTime ls encIn (encList encα))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hd : ComputableInPolyTime d encIn encα) :
    ComputableInPolyTime (fun x => (ls x).getD (idx x) (d x)) encIn encα := by
  simpa only [List.getD_eq_getElem?_getD] using
    optionGetDWithInput (ComputableInPolyTime.getElem? hls hidx) hd

private lemma foldlOp {π α γ : Type} {encπ : π ↪ List Bool} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {s : γ → π} {init : γ → α} {ls : γ → List α}
    {op : π → α → α → α} {B : π → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hinit : ComputableInPolyTime init encIn encα)
    (hls : ComputableInPolyTime ls encIn (encList encα))
    (hop : ComputableInPolyTime (fun t : π × α × α => op t.1 t.2.1 t.2.2)
      (encBinOpArgs encπ encα) encα)
    (hB : PolyBounded (fun p => (encπ p).length) B)
    (hle : ∀ p a b, (encα (op p a b)).length ≤ B p) :
    ComputableInPolyTime (fun x => (ls x).foldl (op (s x)) (init x)) encIn encα :=
  foldlWithInput_of_bounded_growth (encA := encα) (encL := encList encα)
    hinit ⟨hls, by polytime, inferInstance, inferInstance⟩
    (growth := fun x => B (s x))
    ⟨hB.comp hs.polyBounded_length, fun x _ a _ => (hle (s x) _ a).trans (Nat.le_add_left _ _)⟩

variable {π α γ : Type} {ops : π → FieldOps α} {encπ : π ↪ List Bool} {encα : α ↪ List Bool}
  {encIn : γ ↪ List Bool}

/-- Compositional polynomial-time certificate for `FieldOps.listProd`. -/
theorem listProd (h : IsPolyTime ops encπ encα) {s : γ → π} {ls : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hls : ComputableInPolyTime ls encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).listProd (ls x)) encIn encα := by
  obtain ⟨_, hB, _, _, _, hmul_le⟩ := h.elemBound
  exact foldlOp (op := fun p => (ops p).mul) hs (h.one_pt.comp hs) hls h.mul_pt hB hmul_le

private lemma foldlAdd (h : IsPolyTime ops encπ encα) {s : γ → π} {ls : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hls : ComputableInPolyTime ls encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ls x).foldl (ops (s x)).add (ops (s x)).zero) encIn encα := by
  obtain ⟨_, hB, _, hadd_le, _, _⟩ := h.elemBound
  exact foldlOp (op := fun p => (ops p).add) hs (h.zero_pt.comp hs) hls h.add_pt hB hadd_le

/-- Compositional polynomial-time certificate for `FieldOps.zero`. -/
theorem zero (h : IsPolyTime ops encπ encα) {s : γ → π}
    (hs : ComputableInPolyTime s encIn encπ) :
    ComputableInPolyTime (fun x => (ops (s x)).zero) encIn encα := h.zero_pt.comp hs

/-- Compositional polynomial-time certificate for `FieldOps.one`. -/
theorem one (h : IsPolyTime ops encπ encα) {s : γ → π}
    (hs : ComputableInPolyTime s encIn encπ) :
    ComputableInPolyTime (fun x => (ops (s x)).one) encIn encα := h.one_pt.comp hs

/-- Compositional polynomial-time certificate for `FieldOps.norm`. -/
theorem norm (h : IsPolyTime ops encπ encα) {s : γ → π} {a : γ → α}
    (hs : ComputableInPolyTime s encIn encπ) (ha : ComputableInPolyTime a encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).norm (a x)) encIn encα := h.norm_pt.comp (hs.prod ha)

private lemma inv' (h : IsPolyTime ops encπ encα) {s : γ → π} {a : γ → α}
    (hs : ComputableInPolyTime s encIn encπ) (ha : ComputableInPolyTime a encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).inv (a x)) encIn encα := h.inv_pt.comp (hs.prod ha)

/-- Compositional polynomial-time certificate for `FieldOps.add`. -/
theorem add (h : IsPolyTime ops encπ encα) {s : γ → π} {a b : γ → α}
    (hs : ComputableInPolyTime s encIn encπ) (ha : ComputableInPolyTime a encIn encα)
    (hb : ComputableInPolyTime b encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).add (a x) (b x)) encIn encα :=
  h.add_pt.comp (g := fun x => (s x, a x, b x)) (by polytime)

/-- Compositional polynomial-time certificate for `FieldOps.sub`. -/
theorem sub (h : IsPolyTime ops encπ encα) {s : γ → π} {a b : γ → α}
    (hs : ComputableInPolyTime s encIn encπ) (ha : ComputableInPolyTime a encIn encα)
    (hb : ComputableInPolyTime b encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).sub (a x) (b x)) encIn encα :=
  h.sub_pt.comp (g := fun x => (s x, a x, b x)) (by polytime)

private lemma mul' (h : IsPolyTime ops encπ encα) {s : γ → π} {a b : γ → α}
    (hs : ComputableInPolyTime s encIn encπ) (ha : ComputableInPolyTime a encIn encα)
    (hb : ComputableInPolyTime b encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).mul (a x) (b x)) encIn encα :=
  h.mul_pt.comp (g := fun x => (s x, a x, b x)) (by polytime)

private lemma node' (h : IsPolyTime ops encπ encα) {s : γ → π} {u : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ) (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x => (ops (s x)).node (u x)) encIn encα := h.node_pt.comp (hs.prod hu)

attribute [local fun_prop] listGetD_dyn listProd foldlAdd
  zero one norm inv' add sub mul' node'

/-- Compositional polynomial-time certificate for `FieldOps.lagrangeEval`. -/
theorem lagrangeEval (h : IsPolyTime ops encπ encα)
    {s : γ → π} {D : γ → ℕ} {z : γ → α} {ys : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hz : ComputableInPolyTime z encIn encα)
    (hys : ComputableInPolyTime ys encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).lagrangeEval (D x) (z x) (ys x)) encIn encα := by
  polytime [FieldOps.lagrangeEval]

/-- Compositional polynomial-time certificate for `FieldOps.padd`. -/
theorem padd (h : IsPolyTime ops encπ encα) {s : γ → π} {P Q : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hP : ComputableInPolyTime P encIn (encList encα))
    (hQ : ComputableInPolyTime Q encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).padd (P x) (Q x)) encIn (encList encα) := by
  have hmax : ComputableInPolyTime (fun x => max (P x).length (Q x).length) encIn encUnary :=
    (unary_add' hP.length_list' (unary_sub' hQ.length_list' hP.length_list')).of_enc_eq
      fun x => by congr 1; omega
  exact mapWithInput (range.comp hmax) (by polytime)

/-- Compositional polynomial-time certificate for `FieldOps.psmul`. -/
theorem psmul (h : IsPolyTime ops encπ encα) {s : γ → π} {c : γ → α} {P : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hc : ComputableInPolyTime c encIn encα)
    (hP : ComputableInPolyTime P encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).psmul (c x) (P x)) encIn (encList encα) := by
  polytime [FieldOps.psmul]

/-- Compositional polynomial-time certificate for `FieldOps.pmulLinear`. -/
theorem pmulLinear (h : IsPolyTime ops encπ encα) {s : γ → π} {v : γ → α} {P : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hv : ComputableInPolyTime v encIn encα)
    (hP : ComputableInPolyTime P encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).pmulLinear (v x) (P x)) encIn (encList encα) := by
  polytime [FieldOps.pmulLinear]

/-- Compositional polynomial-time certificate for `FieldOps.peval`. -/
theorem peval (h : IsPolyTime ops encπ encα) {s : γ → π} {P : γ → List α} {z : γ → α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hP : ComputableInPolyTime P encIn (encList encα))
    (hz : ComputableInPolyTime z encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).peval (P x) (z x)) encIn encα := by
  obtain ⟨B, hB, _, hadd_le, _, _⟩ := h.elemBound
  simp only [FieldOps.peval, List.foldr_eq_foldl_reverse]
  exact foldlWithInput_of_bounded_growth (encA := encα) (encL := encList encα)
    (step := fun x acc a => (ops (s x)).add a ((ops (s x)).mul (z x) acc))
    (by polytime) ⟨listReverseWithInput hP, by polytime, inferInstance, inferInstance⟩
    ⟨hB.comp hs.polyBounded_length,
      fun x _ a _ => (hadd_le (s x) a _).trans (Nat.le_add_left _ _)⟩

/-- Compositional polynomial-time certificate for `FieldOps.basisDen`. -/
theorem basisDen (h : IsPolyTime ops encπ encα) {s : γ → π} {v : γ → List α} {i : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hv : ComputableInPolyTime v encIn (encList encα))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (ops (s x)).basisDen (v x) (i x)) encIn encα := by
  obtain ⟨B, hB, _, _, _, hmul_le⟩ := h.elemBound
  unfold FieldOps.basisDen
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (step := fun x d j => if j = i x then d
      else (ops (s x)).mul d
        ((ops (s x)).sub ((v x).getD (i x) (ops (s x)).zero) ((v x).getD j (ops (s x)).zero)))
    (by polytime) ⟨range.comp hv.length_list', by polytime, inferInstance, inferInstance⟩
    ⟨hB.comp hs.polyBounded_length, fun x d j _ => ?_⟩
  split_ifs
  · exact Nat.le_add_right _ _
  · exact (hmul_le (s x) d _).trans (Nat.le_add_left _ _)

attribute [local fun_prop] padd psmul pmulLinear basisDen

/-- Compositional polynomial-time certificate for `FieldOps.basisNum`. -/
theorem basisNum (h : IsPolyTime ops encπ encα) {s : γ → π} {v : γ → List α} {i : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hv : ComputableInPolyTime v encIn (encList encα))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (ops (s x)).basisNum (v x) (i x)) encIn (encList encα) := by
  obtain ⟨B, hB, _, _, hsub_le, _⟩ := h.elemBound
  let B' (x : γ) : ℕ := B (s x) + (encα (ops (s x)).one).length
  have hB' : PolyBounded (fun x => (encIn x).length) B' :=
    (hB.comp hs.polyBounded_length).add (h.one_pt.comp hs).polyBounded_length
  unfold FieldOps.basisNum
  refine (foldlWith_spec (encA := encUnary) (encL := encList encUnary) (par := fun x => x)
    (step := fun x P j => if j = i x then P
      else (ops (s x)).pmulLinear ((v x).getD j (ops (s x)).zero) P)
    id' (range.comp hv.length_list') (by polytime) (by polytime)
    (fun x consumed P => P.length ≤ consumed.length + 1 ∧ ∀ c ∈ P, (encα c).length ≤ B' x)
    (fun x => ⟨by simp, by simp [B']⟩)
    (fun x consumed P j _ hP => by
      refine ⟨?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        split_ifs
        · omega
        · rw [length_pmulLinear]
          omega
      · split_ifs
        · exact hP.2
        · intro c hc
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc
          exact (hsub_le (s x) _ _).trans (Nat.le_add_right _ _))
    (size := fun x => ((v x).length + 1) * (2 * B' x + 1)) (by growth_poly)
    (fun x consumed P hpre hP => by
      have hlen : consumed.length ≤ (v x).length := by simpa using hpre.length_le
      exact (length_encList_le encα P hP.2).trans
        (Nat.mul_le_mul_right _ (by omega)))).1

attribute [local fun_prop] basisNum

/-- Compositional polynomial-time certificate for `FieldOps.interp`. -/
theorem interp (h : IsPolyTime ops encπ encα) {s : γ → π} {v y : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hv : ComputableInPolyTime v encIn (encList encα))
    (hy : ComputableInPolyTime y encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).interp (v x) (y x)) encIn (encList encα) := by
  obtain ⟨B, hB, _, hadd_le, _, _⟩ := h.elemBound
  have hB' : PolyBounded (fun x => (encIn x).length) (fun x => B (s x)) :=
    hB.comp hs.polyBounded_length
  unfold FieldOps.interp
  refine (foldlWith_spec (encA := encUnary) (encL := encList encUnary) (par := fun x => x)
    (step := fun x P i => (ops (s x)).padd P ((ops (s x)).psmul
      ((ops (s x)).mul ((y x).getD i (ops (s x)).zero)
        ((ops (s x)).inv ((ops (s x)).basisDen (v x) i)))
      ((ops (s x)).basisNum (v x) i)))
    id' (range.comp hv.length_list') (const []) (by polytime)
    (fun x _ P => P.length ≤ (v x).length + 1 ∧ ∀ c ∈ P, (encα c).length ≤ B (s x))
    (fun x => ⟨by simp, by simp⟩)
    (fun x _ P _ _ hP => ⟨by
      rw [length_padd, length_psmul]
      refine max_le hP.1 ?_
      rw [length_basisNum]
      split_ifs <;> omega,
      fun c hc => (ops (s x)).mem_padd_closed (P := fun a => (encα a).length ≤ B (s x))
        (hadd_le (s x)) _ _ hc⟩)
    (size := fun x => ((v x).length + 1) * (2 * B (s x) + 1)) (by growth_poly)
    (fun x _ P _ hP => (length_encList_le encα P hP.2).trans
      (Nat.mul_le_mul_right _ hP.1))).1

end IsPolyTime

/-! ### Totalized `ZMod p` instantiation -/

/-- Executable `FieldOps ℕ` for `ZMod p`, totalized modulo `max p 1` (`p - 1 + 1`) with `node = id`
and multiplicative inverse by unary search in `0, …, p - 1`. -/
@[expose] def zmodOps (p : ℕ) : FieldOps ℕ where
  zero := 0
  one := 1 % (p - 1 + 1)
  norm a := a % (p - 1 + 1)
  inv a := ((List.range p).find? fun k => decide ((a * k) % p = 1 % p)).elim 0 id
  add a b := (a + b) % (p - 1 + 1)
  sub a b := (a % (p - 1 + 1) + ((p - 1 + 1) - b % (p - 1 + 1))) % (p - 1 + 1)
  mul a b := (a * b) % (p - 1 + 1)
  node := id

private theorem mod_posMod_le (p a : ℕ) : a % (p - 1 + 1) ≤ p := by
  have := Nat.mod_lt a (by omega : 0 < p - 1 + 1)
  omega

/-- Ring-homomorphism correctness of `zmodOps p` into `ZMod p` for every nonzero modulus `p`. -/
theorem zmodOps_ringLawful {p : ℕ} [NeZero p] :
    (zmodOps p).RingLawful (Nat.cast : ℕ → ZMod p) := by
  have hp : p - 1 + 1 = p := Nat.sub_add_cancel (NeZero.pos p)
  refine
    { toRing_zero := Nat.cast_zero
      toRing_one := by simp [zmodOps, hp]
      toRing_norm := fun a => by simp [zmodOps, hp]
      toRing_add := fun a b => by simp [zmodOps, hp]
      toRing_sub := fun a b => by
        simp only [zmodOps, hp, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg]
        ring
      toRing_mul := fun a b => by simp [zmodOps, hp] }

/-- Field correctness of `zmodOps p` into `ZMod p` for every prime `p`. -/
theorem zmodOps_lawful {p : ℕ} [Fact p.Prime] :
    (zmodOps p).Lawful (Nat.cast : ℕ → ZMod p) p := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  refine
    { toRingLawful := zmodOps_ringLawful
      norm_eq_iff := fun a b => by
        simp only [zmodOps, hsub, ZMod.natCast_eq_natCast_iff']
      toField_inv := fun {a} ha => ?_
      toField_node_zero := Nat.cast_zero
      toField_node_one := Nat.cast_one
      node_injOn := fun u hu v hv huv => ?_ }
  · let pred (k : ℕ) : Bool := decide ((a * k) % p = 1 % p)
    have hk₀_ok : pred ((a : ZMod p)⁻¹).val = true := by
      rw [decide_eq_true_iff, ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_one,
        ZMod.natCast_zmod_val, mul_inv_cancel₀ ha]
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨_, List.mem_range.2 (ZMod.val_lt _), hk₀_ok⟩)
    have hmul : (a : ZMod p) * (k : ZMod p) = 1 := by
      rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
      exact of_decide_eq_true (List.find?_some (p := pred) hk)
    change ((((List.range p).find? pred).elim 0 id : ℕ) : ZMod p) = (a : ZMod p)⁻¹
    rw [hk, Option.elim_some, id_eq]
    exact mul_left_cancel₀ ha (hmul.trans (mul_inv_cancel₀ ha).symm)
  · simp only [Finset.coe_range, Set.mem_Iio] at hu hv
    simpa only [zmodOps, id_eq, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using
      (ZMod.natCast_eq_natCast_iff' u v p).1 huv

/-- Polynomial-time certificate for `zmodOps` in unary. -/
theorem zmodOps_isPolyTime : FieldOps.IsPolyTime zmodOps encUnary encUnary := by
  open ComputableInPolyTime in
  refine
    { zero_pt := const 0
      one_pt := by polytime [zmodOps]
      norm_pt := by polytime [zmodOps]
      inv_pt := by
        dsimp only [zmodOps]
        exact optionElimWithInput (findWithInput (range.comp (fst _ _)) (by fun_prop))
          (const 0) (by fun_prop)
      add_pt := by polytime [zmodOps, encBinOpArgs]
      sub_pt := by polytime [zmodOps, encBinOpArgs]
      mul_pt := by polytime [zmodOps, encBinOpArgs]
      node_pt := snd _ _
      elemBound := ⟨id, polyBounded id',
        fun p a => by simpa [zmodOps, encUnary_apply] using mod_posMod_le p a,
        fun p a b => by simpa [zmodOps, encUnary_apply] using mod_posMod_le p (a + b),
        fun p a b => by simpa [zmodOps, encUnary_apply] using mod_posMod_le p _,
        fun p a b => by simpa [zmodOps, encUnary_apply] using mod_posMod_le p (a * b)⟩ }

end FieldOps

end Cslib
