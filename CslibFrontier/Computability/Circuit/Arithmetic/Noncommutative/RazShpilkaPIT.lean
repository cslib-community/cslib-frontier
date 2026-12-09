/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Encoding
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.ABP
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Nisan
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Formula
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sigma
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ZMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.GetD
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Deterministic polynomial identity testing and minimization for non-commutative ABPs

This file formalizes **Raz and Shpilka's deterministic algorithm** ([RazShpilka2005]) for
non-commutative polynomial identity testing (PIT) and equivalence testing, multi-tape
Turing-machine `P` membership for each **fixed** prime field `ZMod p` (`p` is a parameter, not part
of the input; fields such as `ℚ` are not covered by the `P` certification), and constructive
layered-ABP minimization achieving [Nisan1991NonCommutative]-optimal widths and least size over
arbitrary fields (correctness and minimality only; no complexity bound is proved for minimization):

* **Part 1 — Incremental spanning-basis elimination (`basisReduce`)**: over any field `K` with
  decidable equality, extracts a linearly independent subset of row vectors together with an exact
  coordinate matrix expressing every input row in that basis, and satisfies unit pivot coordinates
  for the selected basis rows.
* **Part 2 — Layered non-commutative ABP PIT & equivalence (`razShpilkaIsZero`,
  `razShpilkaEquiv`)**: maintains a basis of linearly independent prefix polynomials layer by
  layer on `NoncommABP K (Fin n) d`, deciding `A.polynomial = 0` (`razShpilkaIsZero_eq_true_iff`)
  and `A.polynomial = B.polynomial` via difference ABPs (`NoncommABP.sub`,
  `razShpilkaEquiv_eq_true_iff`).
* **Part 3 — General unlayered ABPs & arithmetic formulas (`razShpilkaGeneralIsZero`,
  `razShpilkaFormulaIsZero`, `razShpilkaFormulaEquiv`)**: translates `GeneralNoncommABP K n` and
  non-commutative `Formula (arithSignature K) n` (`Formula.toGeneralNoncommABP`) to layered ABPs
  and decides their identity and equivalence.
* **Part 4 — Constructive Nisan-optimal ABP minimization (`minimizeNoncommABP`)**: compresses a
  layered ABP layer by layer via `basisReduce` (`forwardCompress`), achieving exact
  [Nisan1991NonCommutative] Hankel-matrix widths and least total ABP size
  (`minimizeNoncommABP_isLeast_size`) over arbitrary fields. No running-time or `P` complexity
  certificate is proved for `minimizeNoncommABP`.
* **Part 5 — Multi-tape Turing machine `P` membership (`NoncommABPPIT`, `NoncommABPEquiv`,
  `GeneralNoncommABPPIT`, `GeneralNoncommABPEquiv`, `NoncommFormulaPIT`, `NoncommFormulaEquiv`)**:
  places layered-ABP, general-ABP, and RPN-encoded non-commutative formula PIT and equivalence for
  each fixed prime field `ZMod p` in `Cslib.Complexity.P`. In the serialized data encodings
  (`encNoncommABPData`, `encNoncommABPPairData`, `encGeneralNoncommABPData`,
  `encGeneralNoncommABPPairData`, `encNoncommFormula`, `encNoncommFormulaPair`), structural `ℕ`
  fields (`numVars`, `degree`, `widths`, `inner`, `kind`, `varIdx`) are encoded in unary via
  `encUnary`, while `ZMod p` field elements are encoded in binary via `encZMod p`. No `P` theorem
  is stated for binary structural encodings.

## Main definitions

* `Cslib.Circuits.Arithmetic.basisReduce`: incremental spanning-basis row reduction over a field.
* `Cslib.Circuits.Arithmetic.razShpilkaIsZero`: deterministic PIT decider for `NoncommABP`.
* `Cslib.Circuits.Arithmetic.NoncommABP.sub`: layered non-commutative ABP computing
  `A.polynomial - B.polynomial`.
* `Cslib.Circuits.Arithmetic.razShpilkaEquiv`: deterministic equivalence decider for `NoncommABP`.
* `Cslib.Circuits.Arithmetic.razShpilkaGeneralIsZero`: deterministic PIT decider for
  `GeneralNoncommABP`.
* `Cslib.Circuits.Arithmetic.razShpilkaGeneralEquiv`: deterministic equivalence decider for
  `GeneralNoncommABP`.
* `Cslib.Circuits.Formula.toGeneralNoncommABP`: linear-size translation from non-commutative
  formulas to `GeneralNoncommABP`.
* `Cslib.Circuits.Arithmetic.razShpilkaFormulaIsZero`: deterministic PIT decider for
  non-commutative `Formula (arithSignature K) n`.
* `Cslib.Circuits.Arithmetic.razShpilkaFormulaEquiv`: deterministic equivalence decider for
  non-commutative `Formula (arithSignature K) n`.
* `Cslib.Circuits.Arithmetic.minimizeNoncommABP`: constructive Nisan-optimal layered ABP
  minimization over arbitrary fields (correctness and minimality proved; no complexity bound).
* `Cslib.Circuits.Arithmetic.NoncommABPPIT`: layered non-commutative ABP PIT language over
  `ZMod p`.
* `Cslib.Circuits.Arithmetic.NoncommABPEquiv`: layered non-commutative ABP equivalence language over
  `ZMod p`.
* `Cslib.Circuits.Arithmetic.GeneralNoncommABPPIT`: general non-commutative ABP PIT language over
  `ZMod p`.
* `Cslib.Circuits.Arithmetic.GeneralNoncommABPEquiv`: general non-commutative ABP equivalence
  language over `ZMod p`.
* `Cslib.Circuits.Arithmetic.NoncommFormulaPIT`: non-commutative formula PIT language over `ZMod p`.
* `Cslib.Circuits.Arithmetic.NoncommFormulaEquiv`: non-commutative formula equivalence language over
  `ZMod p`.

## Main results

* `Cslib.Circuits.Arithmetic.razShpilkaIsZero_eq_true_iff`:
  `razShpilkaIsZero A = true ↔ A.polynomial = 0` over every field `[Field K] [DecidableEq K]`.
* `Cslib.Circuits.Arithmetic.razShpilkaEquiv_eq_true_iff`:
  `razShpilkaEquiv A B = true ↔ A.polynomial = B.polynomial`.
* `Cslib.Circuits.Arithmetic.razShpilkaGeneralIsZero_eq_true_iff`:
  `razShpilkaGeneralIsZero A = true ↔ A.polynomial = 0`.
* `Cslib.Circuits.Arithmetic.razShpilkaGeneralEquiv_eq_true_iff`:
  `razShpilkaGeneralEquiv A B = true ↔ A.polynomial = B.polynomial`.
* `Cslib.Circuits.Formula.polynomial_toGeneralNoncommABP`: correctness of formula-to-ABP
  translation (`F.toGeneralNoncommABP.polynomial = F.noncommPolynomial`).
* `Cslib.Circuits.Arithmetic.razShpilkaFormulaIsZero_eq_true_iff`:
  `razShpilkaFormulaIsZero F = true ↔ F.noncommPolynomial = 0`.
* `Cslib.Circuits.Arithmetic.razShpilkaFormulaEquiv_eq_true_iff`:
  `razShpilkaFormulaEquiv F G = true ↔ F.noncommPolynomial = G.noncommPolynomial`.
* `Cslib.Circuits.Arithmetic.minimizeNoncommABP_isLeast_size`: `minimizeNoncommABP A` attains the
  minimum total vertex count among all equivalent `NoncommABP`s of depth `d`.
* `Cslib.Circuits.Arithmetic.noncommABPPIT_mem_P`: `NoncommABPPIT p ∈ P (encNoncommABPData p)`.
* `Cslib.Circuits.Arithmetic.noncommABPEquiv_mem_P`:
  `NoncommABPEquiv p ∈ P (encNoncommABPPairData p)`.
* `Cslib.Circuits.Arithmetic.generalNoncommABPPIT_mem_P`:
  `GeneralNoncommABPPIT p ∈ P (encGeneralNoncommABPData p)`.
* `Cslib.Circuits.Arithmetic.generalNoncommABPEquiv_mem_P`:
  `GeneralNoncommABPEquiv p ∈ P (encGeneralNoncommABPPairData p)`.
* `Cslib.Circuits.Arithmetic.noncommFormulaPIT_mem_P`:
  `NoncommFormulaPIT p ∈ P (encNoncommFormula p)`.
* `Cslib.Circuits.Arithmetic.noncommFormulaEquiv_mem_P`:
  `NoncommFormulaEquiv p ∈ P (encNoncommFormulaPair p)`.

## References

* [N. Nisan, *Lower Bounds for Non-Commutative Computation*][Nisan1991NonCommutative]
* [R. Raz and A. Shpilka, *Deterministic polynomial identity testing in non-commutative
  models*][RazShpilka2005]
-/

public section

namespace Cslib.Circuits.Arithmetic

open FreeAlgebra

/-! ### Part 1: Incremental spanning-basis elimination over an arbitrary field -/

section BasisReduce

/-- One echelonized basis element recorded during incremental spanning-basis reduction:
`pivCol` is the pivot column `< m`, `rowIdx` is the original row index, `normRow` is the
echelon-normalized row vector of length `m`, and `invCoord` expresses `normRow` as a linear
combination of the selected original pivot rows `0 .. t`. -/
structure BasisVec (K : Type*) where
  /-- Pivot column where `normRow` equals `1` (and earlier `normRow`s were reduced away). -/
  pivCol : ℕ
  /-- Index of this pivot vector in the original input row list. -/
  rowIdx : ℕ
  /-- Normalized echelon vector of length `m`. -/
  normRow : List K
  /-- Exact linear-combination coefficients expressing `normRow` in terms of original pivots. -/
  invCoord : List K
  deriving Repr

/-- Running state of incremental spanning-basis reduction over rows `0 .. j - 1`. -/
structure BasisState (K : Type*) where
  /-- Echelonized basis vectors chosen so far. -/
  basis : List (BasisVec K)
  /-- For each processed row `l`, its coordinate vector in the chosen original pivot rows. -/
  rowCoords : List (List K)
  deriving Repr

variable {K : Type*} [Field K]

/-- Subtract `α • w` from `u` across columns `0 .. m - 1`, returning a list of length `m`. -/
@[expose] def vecSubScale (m : ℕ) (u : List K) (α : K) (w : List K) : List K :=
  (List.range m).map (fun col => u.getD col 0 - α * w.getD col 0)

/-- Add `α • w` to `u` across entries `0 .. r - 1`, returning a list of length `r`. -/
@[expose] def vecAddScale (r : ℕ) (u : List K) (α : K) (w : List K) : List K :=
  (List.range r).map (fun a => u.getD a 0 + α * w.getD a 0)

/-- Reduce a candidate row `v` against `basis`, returning the residual vector `cur` (length `m`)
and the accumulated coordinates `coord` (length `basis.length`) in the original pivot rows. -/
@[expose] def reduceOneRow (m : ℕ) (basis : List (BasisVec K)) (v : List K) :
    List K × List K :=
  basis.foldl
    (fun acc b =>
      let α := acc.1.getD b.pivCol 0
      (vecSubScale m acc.1 α b.normRow, vecAddScale basis.length acc.2 α b.invCoord))
    ((List.range m).map (fun col => v.getD col 0), List.replicate basis.length 0)

/-- Process one `(row, rowIdx)` pair during incremental spanning-basis reduction. -/
@[expose] def basisReduceStep [DecidableEq K] (m : ℕ) (state : BasisState K)
    (rowPair : List K × ℕ) : BasisState K :=
  let v := rowPair.1
  let j := rowPair.2
  let r := state.basis.length
  let res := reduceOneRow m state.basis v
  let cur := res.1
  let coord := res.2
  ((List.range m).find? (fun col => decide (cur.getD col 0 ≠ 0))).elim
    ⟨state.basis, state.rowCoords ++ [coord]⟩
    (fun p =>
      let inv := (cur.getD p 0)⁻¹
      let normRow := cur.map (fun x => inv * x)
      let invCoord := coord.map (fun x => -(inv * x)) ++ [inv]
      let unitCoord : List K := List.replicate r (0 : K) ++ [(1 : K)]
      ⟨state.basis ++ [⟨p, j, normRow, invCoord⟩], state.rowCoords ++ [unitCoord]⟩)

/-- Extract a linearly independent subset of row indices from `rows` (seen as vectors in
`Fin m → K`) together with row-coordinate vectors expressing every row in that basis. -/
@[expose] def basisReduce [DecidableEq K] (m : ℕ) (rows : List (List K)) :
    List ℕ × List (List K) :=
  let st := rows.zipIdx.foldl (basisReduceStep m) ⟨[], []⟩
  (st.basis.map BasisVec.rowIdx, st.rowCoords)

private theorem vecSubScale_length (m : ℕ) (u : List K) (α : K) (w : List K) :
    (vecSubScale m u α w).length = m := by
  simp [vecSubScale]

private theorem vecSubScale_getD {m : ℕ} (u : List K) (α : K) (w : List K) {col : ℕ}
    (hcol : col < m) :
    (vecSubScale m u α w).getD col 0 = u.getD col 0 - α * w.getD col 0 := by
  simp [vecSubScale, List.getD_eq_getElem?_getD, hcol]

private theorem vecAddScale_length (r : ℕ) (u : List K) (α : K) (w : List K) :
    (vecAddScale r u α w).length = r := by
  simp [vecAddScale]

private theorem vecAddScale_getD {r : ℕ} (u : List K) (α : K) (w : List K) {a : ℕ}
    (ha : a < r) :
    (vecAddScale r u α w).getD a 0 = u.getD a 0 + α * w.getD a 0 := by
  simp [vecAddScale, List.getD_eq_getElem?_getD, ha]

private theorem vecAddScale_getD_ge {r : ℕ} (u : List K) (α : K) (w : List K) {a : ℕ}
    (ha : r ≤ a) :
    (vecAddScale r u α w).getD a 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [vecAddScale_length] using ha)]
  rfl

private def rowVec (m : ℕ) (rows : List (List K)) (j : ℕ) : Fin m → K :=
  fun col => (rows.getD j []).getD col.val 0

private def BasisInv (m : ℕ) (rows : List (List K)) (j : ℕ) (st : BasisState K) : Prop :=
  st.rowCoords.length = j ∧
  (∀ c ∈ st.rowCoords, c.length ≤ st.basis.length) ∧
  (∀ a : Fin st.basis.length, (st.basis[a.val]).rowIdx < j) ∧
  (∀ a : Fin st.basis.length, (st.basis[a.val]).pivCol < m) ∧
  (∀ a : Fin st.basis.length, (st.basis[a.val]).normRow.length = m) ∧
  (∀ t : Fin st.basis.length,
    (st.basis[t.val]).normRow.getD (st.basis[t.val]).pivCol 0 = 1 ∧
    ∀ s : Fin st.basis.length, s.val < t.val →
      (st.basis[t.val]).normRow.getD (st.basis[s.val]).pivCol 0 = 0) ∧
  (∀ t : Fin st.basis.length,
    (st.basis[t.val]).invCoord.length = t.val + 1 ∧
    ∀ col : Fin m,
      (st.basis[t.val]).normRow.getD col.val 0 =
        ∑ a : Fin (t.val + 1), (st.basis[t.val]).invCoord.getD a.val 0 *
          rowVec m rows (st.basis[a.val]).rowIdx col) ∧
  (∀ t : Fin st.basis.length,
    ∃ μ : Fin (t.val + 1) → K,
      rowVec m rows (st.basis[t.val]).rowIdx =
        ∑ s : Fin (t.val + 1), μ s • fun col : Fin m => (st.basis[s.val]).normRow.getD col.val 0) ∧
  LinearIndependent K (fun a : Fin st.basis.length => rowVec m rows (st.basis[a.val]).rowIdx) ∧
  (∀ l : ℕ, l < j → ∀ col : Fin m,
    rowVec m rows l col =
      ∑ a : Fin st.basis.length, (st.rowCoords.getD l []).getD a.val 0 *
        rowVec m rows (st.basis[a.val]).rowIdx col) ∧
  (∀ a b : Fin st.basis.length,
    (st.rowCoords.getD (st.basis[b.val]).rowIdx []).getD a.val 0 =
      if a.val = b.val then 1 else 0)

private theorem basisInv_zero (m : ℕ) (rows : List (List K)) :
    BasisInv m rows 0 ⟨[], []⟩ := by
  refine ⟨rfl, by simp, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
    fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
    fun a => Fin.elim0 a, ?_, fun _ hl => absurd hl (Nat.not_lt_zero _),
    fun a => Fin.elim0 a⟩
  rw [linearIndependent_iff']
  intro s g _ i
  exact absurd i.isLt (Nat.not_lt_zero _)

private theorem getD_ge_length_eq_zero {L : List K} {a : ℕ} (ha : L.length ≤ a) :
    L.getD a 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none ha]
  rfl

private theorem getD_map_mul (f : K → K) (L : List K) {i : ℕ} (hi : i < L.length) :
    (L.map f).getD i 0 = f (L.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem unitCoord_getD (r i : ℕ) (hi : i ≤ r) :
    (List.replicate r (0 : K) ++ [(1 : K)]).getD i 0 = if i = r then 1 else 0 := by
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · rw [List.getD_append _ _ _ _ (by simp [hlt])]
    simp [Nat.ne_of_lt hlt, List.getD_eq_getElem?_getD, hlt]
  · rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.sub_self]
    simp

private theorem reduceOneRow_step_sum {m r t : ℕ} (rows : List (List K))
    (basis : List (BasisVec K)) (hr : basis.length = r) (ht : t < r)
    (b : BasisVec K) (hb_invLen : b.invCoord.length = t + 1)
    (hb_normInv : ∀ col : Fin m, b.normRow.getD col.val 0 =
      ∑ a : Fin (t + 1), b.invCoord.getD a.val 0 *
        rowVec m rows (basis[a.val]'(by omega)).rowIdx col)
    (coord : List K) (α : K) (col : Fin m) :
    ∑ a : Fin basis.length,
        (vecAddScale basis.length coord α b.invCoord).getD a.val 0 *
          rowVec m rows (basis[a.val]).rowIdx col =
      (∑ a : Fin basis.length,
          coord.getD a.val 0 * rowVec m rows (basis[a.val]).rowIdx col) +
        α * b.normRow.getD col.val 0 := by
  have hcongr :
      ∑ a : Fin basis.length,
          (vecAddScale basis.length coord α b.invCoord).getD a.val 0 *
            rowVec m rows (basis[a.val]).rowIdx col =
        ∑ a : Fin basis.length,
          (coord.getD a.val 0 * rowVec m rows (basis[a.val]).rowIdx col +
            α * (b.invCoord.getD a.val 0 * rowVec m rows (basis[a.val]).rowIdx col)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [vecAddScale_getD _ _ _ a.isLt]
    ring
  rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [hb_normInv col]
  let f : ℕ → K := fun idx =>
    if hidx : idx < basis.length then
      b.invCoord.getD idx 0 * rowVec m rows (basis[idx]).rowIdx col
    else 0
  have hL :
      ∑ a : Fin basis.length,
          b.invCoord.getD a.val 0 * rowVec m rows (basis[a.val]).rowIdx col =
        ∑ idx ∈ Finset.range basis.length, f idx := by
    rw [← Fin.sum_univ_eq_sum_range f basis.length]
    exact Finset.sum_congr rfl fun a _ => by simp [f, a.isLt]
  have hR :
      ∑ a : Fin (t + 1),
          b.invCoord.getD a.val 0 * rowVec m rows (basis[a.val]'(by omega)).rowIdx col =
        ∑ idx ∈ Finset.range (t + 1), f idx := by
    rw [← Fin.sum_univ_eq_sum_range f (t + 1)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : a.val < basis.length := by omega
    simp [f, ha]
  rw [hL, hR]
  congr 1
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : t + 1 ≤ basis.length))
    fun idx h1 h2 => ?_
  simp only [Finset.mem_range, not_lt] at h1 h2
  simp only [f, h1, ↓reduceDIte]
  rw [getD_ge_length_eq_zero (hb_invLen.symm ▸ h2), zero_mul]

private theorem reduceOneRow_inv (m : ℕ) (rows : List (List K)) (j : ℕ)
    (st : BasisState K) (hst : BasisInv m rows j st) (v : List K) (t : ℕ)
    (ht : t ≤ st.basis.length) :
    let res := (st.basis.take t).foldl
      (fun acc b =>
        let α := acc.1.getD b.pivCol 0
        (vecSubScale m acc.1 α b.normRow, vecAddScale st.basis.length acc.2 α b.invCoord))
      ((List.range m).map (fun col => v.getD col 0), List.replicate st.basis.length 0)
    res.1.length = m ∧
    res.2.length = st.basis.length ∧
    (∀ a : ℕ, t ≤ a → res.2.getD a 0 = 0) ∧
    (∀ s : ℕ, (hs : s < t) →
      res.1.getD (st.basis[s]'(lt_of_lt_of_le hs ht)).pivCol 0 = 0) ∧
    (∀ col : Fin m,
      res.1.getD col.val 0 +
        ∑ a : Fin st.basis.length, res.2.getD a.val 0 *
          rowVec m rows (st.basis[a.val]).rowIdx col = v.getD col.val 0) := by
  rcases hst with ⟨_, _, _, hpivCol, _, hech, hnormInv, _, _, _, _⟩
  induction t with
  | zero =>
    refine ⟨by simp, by simp, fun a _ => ?_, fun _ hs => absurd hs (Nat.not_lt_zero _),
      fun col => ?_⟩
    · by_cases ha : a < st.basis.length
      · simp [List.getD_eq_getElem?_getD, ha]
      · refine getD_ge_length_eq_zero ?_
        simp only [List.take_zero, List.foldl_nil, List.length_replicate]
        omega
    · simp only [List.take_zero, List.foldl_nil]
      rw [Finset.sum_eq_zero fun a _ => by simp [List.getD_eq_getElem?_getD, a.isLt], add_zero]
      simp [List.getD_eq_getElem?_getD, col.isLt]
  | succ t ih =>
    have ht' : t < st.basis.length := ht
    have htake : st.basis.take (t + 1) = st.basis.take t ++ [st.basis[t]] :=
      List.take_succ_eq_append_getElem ht'
    obtain ⟨_, _, htail0, hkill, hsum⟩ := ih (le_of_lt ht')
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (st.basis.take t).foldl
      (fun acc b =>
        let α := acc.1.getD b.pivCol 0
        (vecSubScale m acc.1 α b.normRow, vecAddScale st.basis.length acc.2 α b.invCoord))
      ((List.range m).map (fun col => v.getD col 0), List.replicate st.basis.length 0)
    set b := st.basis[t]
    set α := acc.1.getD b.pivCol 0
    have hinvlen : b.invCoord.length = t + 1 := (hnormInv ⟨t, ht'⟩).1
    refine ⟨vecSubScale_length m _ _ _, vecAddScale_length st.basis.length _ _ _,
      fun a ha => ?_, fun s hs => ?_, fun col => ?_⟩
    · by_cases har : a < st.basis.length
      · rw [vecAddScale_getD _ _ _ har, htail0 a (by omega),
          getD_ge_length_eq_zero (by omega : b.invCoord.length ≤ a), mul_zero, add_zero]
      · exact vecAddScale_getD_ge _ _ _ (le_of_not_gt har)
    · have hslt : s < st.basis.length := lt_of_lt_of_le hs ht
      have hspiv : (st.basis[s]).pivCol < m := hpivCol ⟨s, hslt⟩
      rw [vecSubScale_getD _ _ _ hspiv]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
      · rw [hkill s hlt, (hech ⟨t, ht'⟩).2 ⟨s, hslt⟩ hlt, mul_zero, sub_zero]
      · have hpi : (st.basis[s]).pivCol = b.pivCol := by simp only [b, heq]
        rw [hpi, (hech ⟨t, ht'⟩).1, mul_one, sub_self]
    · rw [vecSubScale_getD _ _ _ col.isLt,
        reduceOneRow_step_sum rows st.basis rfl ht' b hinvlen (hnormInv ⟨t, ht'⟩).2 acc.2 α col,
        ← hsum col]
      ring

private theorem sum_lower_tri_swap {r m : ℕ}
    (γ : Fin r → K) (μ : ∀ a : Fin r, Fin (a.val + 1) → K)
    (v : Fin r → Fin m → K) (w : Fin r → Fin m → K)
    (hw : ∀ a : Fin r, w a = ∑ s : Fin (a.val + 1), μ a s • v ⟨s.val, by omega⟩)
    (col : Fin m) :
    ∑ a : Fin r, γ a * w a col =
      ∑ s : Fin r,
        (∑ a : Fin r, if h : s.val ≤ a.val then γ a * μ a ⟨s.val, by omega⟩ else 0) * v s col := by
  have h1 :
      ∑ a : Fin r, γ a * w a col =
        ∑ a : Fin r, ∑ s : Fin r,
          (if h : s.val ≤ a.val then γ a * μ a ⟨s.val, by omega⟩ * v s col else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hw a, Finset.sum_apply, Finset.mul_sum]
    let g : ℕ → K := fun idx =>
      if hidx : idx < a.val + 1 then γ a * (μ a ⟨idx, hidx⟩ * v ⟨idx, by omega⟩ col) else 0
    have hL :
        ∑ s : Fin (a.val + 1), γ a * ((μ a s • v ⟨s.val, by omega⟩) col) =
          ∑ idx ∈ Finset.range (a.val + 1), g idx := by
      rw [← Fin.sum_univ_eq_sum_range g (a.val + 1)]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [g, s.isLt, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
    have hR :
        ∑ s : Fin r, (if h : s.val ≤ a.val then γ a * μ a ⟨s.val, by omega⟩ * v s col else 0) =
          ∑ idx ∈ Finset.range r, g idx := by
      rw [← Fin.sum_univ_eq_sum_range g r]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hsa : s.val ≤ a.val
      · have hs' : s.val < a.val + 1 := Nat.lt_succ_of_le hsa
        simp [g, hsa, mul_assoc]
      · have hs' : ¬ s.val < a.val + 1 := by omega
        simp [g, hsa]
    rw [hL, hR]
    refine Finset.sum_subset (Finset.range_mono a.isLt) fun idx h1 h2 => ?_
    simp only [Finset.mem_range, not_lt] at h2
    simp only [g, Nat.not_lt_of_ge h2, ↓reduceDIte]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by
    by_cases h : s.val ≤ a.val <;> simp [h]

private theorem cur_ne_zero_of_not_in_normSpan {m : ℕ} (basis : List (BasisVec K))
    (hech : ∀ t : Fin basis.length,
      (basis[t.val]).normRow.getD (basis[t.val]).pivCol 0 = 1 ∧
      ∀ s : Fin basis.length, s.val < t.val →
        (basis[t.val]).normRow.getD (basis[s.val]).pivCol 0 = 0)
    (hpivCol : ∀ a : Fin basis.length, (basis[a.val]).pivCol < m)
    {cur : Fin m → K}
    (hkill : ∀ s : Fin basis.length, cur ⟨(basis[s.val]).pivCol, hpivCol s⟩ = 0)
    (δ : Fin basis.length → K)
    (hcur : cur = ∑ s : Fin basis.length,
      δ s • fun col : Fin m => (basis[s.val]).normRow.getD col.val 0) :
    ∀ s : Fin basis.length, δ s = 0 := by
  have hind : ∀ idx : ℕ, (hidx : idx < basis.length) → δ ⟨idx, hidx⟩ = 0 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      have h0 := hkill ⟨idx, hidx⟩
      rw [hcur, Finset.sum_apply] at h0
      have hsum :
          ∑ s : Fin basis.length,
              (δ s • fun col : Fin m => (basis[s.val]).normRow.getD col.val 0)
                ⟨(basis[idx]).pivCol, hpivCol ⟨idx, hidx⟩⟩ =
            δ ⟨idx, hidx⟩ := by
        rw [Finset.sum_eq_single ⟨idx, hidx⟩]
        · simp only [Pi.smul_apply, smul_eq_mul, (hech ⟨idx, hidx⟩).1, mul_one]
        · intro s _ hsne
          simp only [Pi.smul_apply, smul_eq_mul]
          rcases lt_or_gt_of_ne (fun h => hsne (Fin.ext h)) with hlt | hgt
          · rw [ih s.val hlt s.isLt, zero_mul]
          · rw [(hech s).2 ⟨idx, hidx⟩ hgt, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsum] at h0
      exact h0
  exact fun s => hind s.val s.isLt

private theorem basisInv_append_pivot_pivCoords {K : Type*} [Field K]
    (st : BasisState K) (newB : BasisVec K) (j : ℕ) (hnewRow : newB.rowIdx = j)
    (hrcLen : st.rowCoords.length = j)
    (hrcLe : ∀ r ∈ st.rowCoords, r.length ≤ st.basis.length)
    (hrowIdx : ∀ a : Fin st.basis.length, (st.basis[a.val]).rowIdx < j)
    (hpivCoords : ∀ a b : Fin st.basis.length,
      (st.rowCoords.getD (st.basis[b.val]).rowIdx []).getD a.val 0 = if a.val =
          b.val then 1 else 0) :
    let basis' := st.basis ++ [newB]
    let unitCoord : List K := List.replicate st.basis.length (0 : K) ++ [(1 : K)]
    let rc' := st.rowCoords ++ [unitCoord]
    ∀ a b : Fin basis'.length,
      (rc'.getD (basis'[b.val]).rowIdx []).getD a.val 0 = if a.val = b.val then 1 else 0 := by
  intro basis' unitCoord rc' a b
  set r := st.basis.length
  have hbasis'_len : basis'.length = r + 1 := by simp [basis', r]
  have hget_lt : ∀ {i : ℕ} (hi : i < r) (hi' : i < basis'.length),
      basis'[i]'hi' = st.basis[i]'hi := fun hi _ => List.getElem_append_left hi
  have hget_last : ∀ {i : ℕ} (hi : i = r) (hi' : i < basis'.length),
      basis'[i]'hi' = newB := fun hi _ => by
    subst hi
    simp [basis', r]
  rcases Nat.lt_succ_iff_lt_or_eq.mp (lt_of_lt_of_eq b.isLt hbasis'_len) with hb | hb
  · rw [hget_lt hb b.isLt]
    have hbidx : (st.basis[b.val]'hb).rowIdx < st.rowCoords.length :=
      hrcLen.symm ▸ hrowIdx ⟨b.val, hb⟩
    rw [List.getD_append _ _ _ _ hbidx]
    rcases Nat.lt_succ_iff_lt_or_eq.mp (lt_of_lt_of_eq a.isLt hbasis'_len) with ha | ha
    · exact hpivCoords ⟨a.val, ha⟩ ⟨b.val, hb⟩
    · simp only [show a.val ≠ b.val by omega, ↓reduceIte]
      exact getD_ge_length_eq_zero (Nat.le_trans (hrcLe _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbidx]
        exact List.getElem_mem _)) (Nat.le_of_eq ha.symm))
  · rw [hget_last hb b.isLt, hnewRow, List.getD_append_right _ _ _ _ hrcLen.le, hrcLen,
      Nat.sub_self, show ([unitCoord].getD 0 [] : List K) = unitCoord from rfl,
      unitCoord_getD st.basis.length a.val (Nat.le_of_lt_succ (lt_of_lt_of_eq a.isLt hbasis'_len)),
      hb]

private theorem basisInv_append_pivot_normInv (m : ℕ) (rows : List (List K)) (j : ℕ)
    (st : BasisState K) (cur coord : List K) (hlen1 : cur.length = m)
    (hlen2 : coord.length = st.basis.length)
    (hsum : ∀ col : Fin m,
      cur.getD col.val 0 +
        ∑ a : Fin st.basis.length, coord.getD a.val 0 *
          rowVec m rows (st.basis[a.val]).rowIdx col = rowVec m rows j col)
    (hnormInv : ∀ t : Fin st.basis.length,
      (st.basis[t.val]).invCoord.length = t.val + 1 ∧
      ∀ col : Fin m, (st.basis[t.val]).normRow.getD col.val 0 =
        ∑ a : Fin (t.val + 1), (st.basis[t.val]).invCoord.getD a.val 0 *
          rowVec m rows (st.basis[a.val]'(Nat.lt_of_le_of_lt (Nat.le_of_lt_succ a.isLt)
            t.isLt)).rowIdx col)
    (p : ℕ) (t : Fin (st.basis ++ [(⟨p, j, cur.map (fun x => (cur.getD p 0)⁻¹ * x),
      coord.map (fun x => -((cur.getD p 0)⁻¹ * x)) ++ [(cur.getD p 0)⁻¹]⟩ : BasisVec K)]).length) :
    let inv := (cur.getD p 0)⁻¹
    let newB : BasisVec K := ⟨p, j, cur.map (fun x => inv * x),
      coord.map (fun x => -(inv * x)) ++ [inv]⟩
    let basis' := st.basis ++ [newB]
    basis'[t.val].invCoord.length = t.val + 1 ∧
      ∀ col : Fin m, basis'[t.val].normRow.getD col.val 0 =
        ∑ a : Fin (t.val + 1), basis'[t.val].invCoord.getD a.val 0 *
          rowVec m rows (basis'[a.val]'(Nat.lt_of_le_of_lt (Nat.le_of_lt_succ a.isLt)
            t.isLt)).rowIdx col := by
  intro inv newB basis'
  set r := st.basis.length
  have hbasis'_len : basis'.length = r + 1 := by simp [basis', r]
  have hget_lt : ∀ {i : ℕ} (hi : i < r) (hi' : i < basis'.length),
      basis'[i]'hi' = st.basis[i]'hi := fun hi _ => List.getElem_append_left hi
  have hget_last : ∀ {i : ℕ} (hi : i = r) (hi' : i < basis'.length),
      basis'[i]'hi' = newB := fun hi _ => by
    subst hi
    simp [basis', r]
  rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa [hbasis'_len] using t.isLt) with ht | ht
  · rw [hget_lt ht t.isLt]
    refine ⟨(hnormInv ⟨t.val, ht⟩).1, fun col => ?_⟩
    rw [(hnormInv ⟨t.val, ht⟩).2 col]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : a.val < r := by omega
    rw [hget_lt ha (by omega)]
  · rw [hget_last ht t.isLt]
    refine ⟨by simp [newB, hlen2, ht, r], fun col => ?_⟩
    rw [getD_map_mul _ cur (hlen1.symm ▸ col.isLt),
      show cur.getD col.val 0 = rowVec m rows j col -
        ∑ a : Fin r, coord.getD a.val 0 * rowVec m rows (st.basis[a.val]).rowIdx col by
        rw [← hsum col]
        ring]
    have hcast : t.val + 1 = r + 1 := by omega
    have hsum_split :
        ∑ a : Fin (t.val + 1), newB.invCoord.getD a.val 0 *
            rowVec m rows (basis'[a.val]'(by omega)).rowIdx col =
          ∑ a : Fin (r + 1), newB.invCoord.getD a.val 0 *
            rowVec m rows (basis'[a.val]'(by omega)).rowIdx col :=
      Fintype.sum_equiv (Fin.castOrderIso hcast).toEquiv _ _ (fun _ => rfl)
    rw [hsum_split, Fin.sum_univ_castSucc]
    have hlast :
        newB.invCoord.getD (Fin.last r).val 0 *
            rowVec m rows (basis'[(Fin.last r).val]'(by omega)).rowIdx col =
          inv * rowVec m rows j col := by
      have hinv_last : newB.invCoord.getD (Fin.last r).val 0 = inv := by
        simp only [newB, Fin.val_last]
        rw [List.getD_append_right _ _ _ _ (by simp [hlen2]), List.length_map, hlen2, Nat.sub_self]
        rfl
      rw [hinv_last, hget_last (Fin.val_last r) (by omega)]
    have hinit :
        ∑ a : Fin r, newB.invCoord.getD a.castSucc.val 0 *
              rowVec m rows (basis'[a.castSucc.val]'(by omega)).rowIdx col =
          -(inv * ∑ a : Fin r,
            coord.getD a.val 0 * rowVec m rows (st.basis[a.val]).rowIdx col) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinv_a : newB.invCoord.getD a.castSucc.val 0 = -(inv * coord.getD a.val 0) := by
        simp only [newB, Fin.val_castSucc]
        rw [List.getD_append _ _ _ _ (by simp [r, hlen2, a.isLt]),
          getD_map_mul _ coord (hlen2.symm ▸ a.isLt)]
      rw [hinv_a, hget_lt (show a.castSucc.val < r from a.isLt) (by omega)]
      dsimp only [Fin.val_castSucc]
      ring
    rw [hlast, hinit]
    ring

private theorem basisInv_append_pivot_rowNormSpan (m : ℕ) (rows : List (List K)) (j : ℕ)
    (st : BasisState K) (cur coord : List K) (hlen1 : cur.length = m)
    (hsum : ∀ col : Fin m,
      cur.getD col.val 0 +
        ∑ a : Fin st.basis.length, coord.getD a.val 0 *
          rowVec m rows (st.basis[a.val]).rowIdx col = rowVec m rows j col)
    (hrowNormSpan : ∀ t : Fin st.basis.length, ∃ μ : Fin (t.val + 1) → K,
      rowVec m rows (st.basis[t.val]).rowIdx =
        ∑ s : Fin (t.val + 1), μ s • fun col : Fin m =>
          (st.basis[s.val]'(Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.isLt)
            t.isLt)).normRow.getD col.val 0)
    (p : ℕ) (hp_ne : cur.getD p 0 ≠ 0)
    (t : Fin (st.basis ++ [(⟨p, j, cur.map (fun x => (cur.getD p 0)⁻¹ * x),
      coord.map (fun x => -((cur.getD p 0)⁻¹ * x)) ++ [(cur.getD p 0)⁻¹]⟩ : BasisVec K)]).length) :
    let inv := (cur.getD p 0)⁻¹
    let newB : BasisVec K := ⟨p, j, cur.map (fun x => inv * x),
      coord.map (fun x => -(inv * x)) ++ [inv]⟩
    let basis' := st.basis ++ [newB]
    ∃ μ : Fin (t.val + 1) → K, rowVec m rows basis'[t.val].rowIdx =
      ∑ s : Fin (t.val + 1), μ s • fun col : Fin m =>
        (basis'[s.val]'(Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.isLt)
          t.isLt)).normRow.getD col.val 0 := by
  intro inv newB basis'
  set r := st.basis.length
  have hbasis'_len : basis'.length = r + 1 := by simp [basis', r]
  have hget_lt : ∀ {i : ℕ} (hi : i < r) (hi' : i < basis'.length),
      basis'[i]'hi' = st.basis[i]'hi := fun hi _ => List.getElem_append_left hi
  have hget_last : ∀ {i : ℕ} (hi : i = r) (hi' : i < basis'.length),
      basis'[i]'hi' = newB := fun hi _ => by
    subst hi
    simp [basis', r]
  rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa [hbasis'_len] using t.isLt) with ht | ht
  · rw [hget_lt ht t.isLt]
    obtain ⟨μ, hμ⟩ := hrowNormSpan ⟨t.val, ht⟩
    refine ⟨μ, ?_⟩
    rw [hμ]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : s.val < r := by omega
    rw [hget_lt hs (by omega)]
  · rw [hget_last ht t.isLt]
    have hdecomp : rowVec m rows j =
        (cur.getD p 0) • (fun col : Fin m => newB.normRow.getD col.val 0) +
          ∑ a : Fin r, coord.getD a.val 0 • rowVec m rows (st.basis[a.val]).rowIdx := by
      funext col
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [getD_map_mul _ cur (hlen1.symm ▸ col.isLt), ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul,
        hsum col]
    choose μ hμ using hrowNormSpan
    let μ' : Fin (t.val + 1) → K := fun s =>
      if hs : s.val < r then
        ∑ a : Fin r, if ha : s.val ≤ a.val then
          coord.getD a.val 0 * μ ⟨a.val, a.isLt⟩ ⟨s.val, Nat.lt_succ_of_le ha⟩
        else 0
      else cur.getD p 0
    refine ⟨μ', ?_⟩
    have hcast : t.val + 1 = r + 1 := by omega
    have hrhs :
        ∑ s : Fin (t.val + 1), μ' s • (fun col : Fin m =>
            (basis'[s.val]'(Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.isLt) t.isLt)).normRow.getD
              col.val 0) =
          ∑ s : Fin (r + 1), μ' (Fin.cast hcast.symm s) •
            fun col : Fin m => (basis'[s.val]'(by omega)).normRow.getD col.val 0 :=
      Fintype.sum_equiv (Fin.castOrderIso hcast).toEquiv _ _ (fun _ => rfl)
    rw [hdecomp, add_comm, hrhs, Fin.sum_univ_castSucc]
    congr 1
    · funext col
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_lower_tri_swap (fun a => coord.getD a.val 0) μ
        (fun s c => (st.basis[s.val]).normRow.getD c.val 0)
        (fun a => rowVec m rows (st.basis[a.val]).rowIdx) hμ col]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [μ', Fin.val_cast, Fin.val_castSucc, show s.val < r from s.isLt, ↓reduceDIte]
      rw [hget_lt s.isLt (by omega)]
    · simp only [μ', Fin.val_cast, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      rw [hget_last rfl (by omega)]

private theorem basisInv_append_pivot_last_zero (m : ℕ) (rows : List (List K)) (j : ℕ)
    (st : BasisState K) (cur coord : List K)
    (hpivCol : ∀ a : Fin st.basis.length, (st.basis[a.val]).pivCol < m)
    (hech : ∀ t : Fin st.basis.length,
      (st.basis[t.val]).normRow.getD (st.basis[t.val]).pivCol 0 = 1 ∧
      ∀ s : Fin st.basis.length, s.val < t.val →
        (st.basis[t.val]).normRow.getD (st.basis[s.val]).pivCol 0 = 0)
    (hrowNormSpan : ∀ t : Fin st.basis.length, ∃ μ : Fin (t.val + 1) → K,
      rowVec m rows (st.basis[t.val]).rowIdx =
        ∑ s : Fin (t.val + 1), μ s • fun col : Fin m =>
          (st.basis[s.val]'(Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.isLt)
            t.isLt)).normRow.getD col.val 0)
    (hkill : ∀ s : ℕ, (hs : s < st.basis.length) → cur.getD (st.basis[s]'hs).pivCol 0 = 0)
    (hsum : ∀ col : Fin m,
      cur.getD col.val 0 +
        ∑ a : Fin st.basis.length, coord.getD a.val 0 *
          rowVec m rows (st.basis[a.val]).rowIdx col = rowVec m rows j col)
    (p : ℕ) (hp_lt : p < m) (hp_ne : cur.getD p 0 ≠ 0)
    (β : Fin (st.basis.length + 1) → K)
    (hsum_r1 : ∑ a : Fin st.basis.length,
        β a.castSucc • rowVec m rows (st.basis[a.val]).rowIdx +
      β (Fin.last st.basis.length) • rowVec m rows j = 0) :
    β (Fin.last st.basis.length) = 0 := by
  by_contra hβlast
  let γ : Fin st.basis.length → K := fun a =>
    -(β (Fin.last st.basis.length))⁻¹ *
      (β a.castSucc + β (Fin.last st.basis.length) * coord.getD a.val 0)
  have hcur_span_orig : (fun col : Fin m => cur.getD col.val 0) =
      ∑ a : Fin st.basis.length, γ a • rowVec m rows (st.basis[a.val]).rowIdx := by
    funext col
    have h0 := congrFun hsum_r1 col
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
    have hmul : β (Fin.last st.basis.length) * (cur.getD col.val 0 -
        ∑ a : Fin st.basis.length, γ a * rowVec m rows (st.basis[a.val]).rowIdx col) = 0 := by
      rw [mul_sub, Finset.mul_sum]
      have hγ : ∀ a : Fin st.basis.length,
          β (Fin.last st.basis.length) * (γ a * rowVec m rows (st.basis[a.val]).rowIdx col) =
            -(β a.castSucc * rowVec m rows (st.basis[a.val]).rowIdx col +
              β (Fin.last st.basis.length) *
                (coord.getD a.val 0 * rowVec m rows (st.basis[a.val]).rowIdx col)) := fun a => by
        dsimp only [γ]
        rw [← mul_assoc, ← mul_assoc, mul_neg, mul_inv_cancel₀ hβlast]
        ring
      simp_rw [hγ, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linear_combination h0 + β (Fin.last st.basis.length) * hsum col
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hβlast)
  choose μ hμ using hrowNormSpan
  let δ : Fin st.basis.length → K := fun s =>
    ∑ a : Fin st.basis.length, if hs : s.val ≤ a.val then γ a * μ a ⟨s.val, by omega⟩ else 0
  have hcur_norm : (fun col : Fin m => cur.getD col.val 0) =
      ∑ s : Fin st.basis.length,
        δ s • fun col : Fin m => (st.basis[s.val]).normRow.getD col.val 0 := by
    rw [hcur_span_orig]
    funext col
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_lower_tri_swap γ μ (fun s c => (st.basis[s.val]).normRow.getD c.val 0)
      (fun a => rowVec m rows (st.basis[a.val]).rowIdx) hμ col
  have hδ0 := cur_ne_zero_of_not_in_normSpan st.basis hech hpivCol
    (fun s => hkill s.val s.isLt) δ hcur_norm
  exact hp_ne (by simpa [hδ0] using congrFun hcur_norm ⟨p, hp_lt⟩)

private theorem basisInv_append_pivot_linIndep (m : ℕ) (rows : List (List K)) (j : ℕ)
    (st : BasisState K) (cur coord : List K) (newB : BasisVec K) (hrow_newB : newB.rowIdx = j)
    (hpivCol : ∀ a : Fin st.basis.length, (st.basis[a.val]).pivCol < m)
    (hech : ∀ t : Fin st.basis.length,
      (st.basis[t.val]).normRow.getD (st.basis[t.val]).pivCol 0 = 1 ∧
      ∀ s : Fin st.basis.length, s.val < t.val →
        (st.basis[t.val]).normRow.getD (st.basis[s.val]).pivCol 0 = 0)
    (hrowNormSpan : ∀ t : Fin st.basis.length, ∃ μ : Fin (t.val + 1) → K,
      rowVec m rows (st.basis[t.val]).rowIdx =
        ∑ s : Fin (t.val + 1), μ s • fun col : Fin m =>
          (st.basis[s.val]'(Nat.lt_of_le_of_lt (Nat.le_of_lt_succ s.isLt)
            t.isLt)).normRow.getD col.val 0)
    (hlin : LinearIndependent K (fun a : Fin st.basis.length =>
      rowVec m rows (st.basis[a.val]).rowIdx))
    (hkill : ∀ s : ℕ, (hs : s < st.basis.length) → cur.getD (st.basis[s]'hs).pivCol 0 = 0)
    (hsum : ∀ col : Fin m,
      cur.getD col.val 0 +
        ∑ a : Fin st.basis.length, coord.getD a.val 0 *
          rowVec m rows (st.basis[a.val]).rowIdx col = rowVec m rows j col)
    (p : ℕ) (hp_lt : p < m) (hp_ne : cur.getD p 0 ≠ 0) :
    LinearIndependent K (fun a : Fin (st.basis ++ [newB]).length =>
      rowVec m rows (st.basis ++ [newB])[a.val].rowIdx) := by
  set r := st.basis.length
  let basis' := st.basis ++ [newB]
  have hbasis'_len : basis'.length = r + 1 := by simp [basis', r]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let β : Fin (r + 1) → K := fun a => g (Fin.cast hbasis'_len.symm a)
  have hsum_r1 : ∑ a : Fin r, β a.castSucc • rowVec m rows (st.basis[a.val]).rowIdx +
      β (Fin.last r) • rowVec m rows j = 0 := by
    rw [Fintype.sum_equiv (Fin.castOrderIso hbasis'_len).toEquiv _
        (fun a => β a • rowVec m rows (basis'[a.val]'(by omega)).rowIdx)
        (fun a => by simp [β, Fin.castOrderIso, basis']),
      Fin.sum_univ_castSucc] at hg
    have heq1 :
        ∑ a : Fin r, β a.castSucc • rowVec m rows (basis'[a.castSucc.val]'(by omega)).rowIdx =
          ∑ a : Fin r, β a.castSucc • rowVec m rows (st.basis[a.val]).rowIdx :=
      Finset.sum_congr rfl fun a _ => by
        simp [basis', List.getElem_append_left a.isLt]
    have heq2 : rowVec m rows (basis'[(Fin.last r).val]'(by omega)).rowIdx = rowVec m rows j := by
      rw [show basis'[(Fin.last r).val]'(by omega) = newB by simp [basis', r], hrow_newB]
    rwa [heq1, heq2] at hg
  have hlast0 := basisInv_append_pivot_last_zero m rows j st cur coord hpivCol hech hrowNormSpan
    hkill hsum p hp_lt hp_ne β hsum_r1
  rw [hlast0, zero_smul, add_zero] at hsum_r1
  have hcast0 := Fintype.linearIndependent_iff.mp hlin (fun a => β a.castSucc) hsum_r1
  intro a
  rcases Nat.lt_succ_iff_lt_or_eq.mp (lt_of_lt_of_eq a.isLt hbasis'_len) with ha_lt | ha_eq
  · exact hcast0 ⟨a.val, ha_lt⟩
  · convert hlast0 using 1
    exact congrArg g (Fin.ext (by simp [ha_eq, r]))

private theorem basisInv_append_pivot_coordSpan (m : ℕ) (rows : List (List K)) (j : ℕ)
    (st : BasisState K) (newB : BasisVec K) (hrow_newB : newB.rowIdx = j)
    (hrcLen : st.rowCoords.length = j)
    (hrcLe : ∀ c ∈ st.rowCoords, c.length ≤ st.basis.length)
    (hcoordSpan : ∀ l < j, ∀ col : Fin m, rowVec m rows l col =
      ∑ a : Fin st.basis.length, (st.rowCoords.getD l []).getD a.val 0 *
        rowVec m rows (st.basis[a.val]).rowIdx col)
    (l : ℕ) (hl : l < j + 1) (col : Fin m) :
    let unitCoord : List K := List.replicate st.basis.length (0 : K) ++ [(1 : K)]
    let basis' := st.basis ++ [newB]
    let rc' := st.rowCoords ++ [unitCoord]
    rowVec m rows l col =
      ∑ a : Fin basis'.length, (rc'.getD l []).getD a.val 0 *
        rowVec m rows basis'[a.val].rowIdx col := by
  intro unitCoord basis' rc'
  set r := st.basis.length
  have hbasis'_len : basis'.length = r + 1 := by simp [basis', r]
  have hget_lt : ∀ {i : ℕ} (hi : i < r) (hi' : i < basis'.length),
      basis'[i]'hi' = st.basis[i]'hi := fun hi _ => List.getElem_append_left hi
  have hget_last : ∀ {i : ℕ} (hi : i = r) (hi' : i < basis'.length),
      basis'[i]'hi' = newB := fun hi _ => by
    subst hi
    simp [basis', r]
  have hsplit := Fintype.sum_equiv (Fin.castOrderIso hbasis'_len).toEquiv
    (fun a => (rc'.getD l []).getD a.val 0 * rowVec m rows basis'[a.val].rowIdx col)
    (fun a => (rc'.getD l []).getD a.val 0 *
      rowVec m rows (basis'[a.val]'(by omega)).rowIdx col)
    (fun a => by simp [Fin.castOrderIso])
  rw [hsplit, Fin.sum_univ_castSucc]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl
  · have hl_len : l < st.rowCoords.length := hrcLen.symm ▸ hl'
    rw [List.getD_append _ _ _ _ hl_len, hcoordSpan l hl' col]
    have hleft :
        ∑ a : Fin r, (st.rowCoords.getD l []).getD a.castSucc.val 0 *
            rowVec m rows (basis'[a.castSucc.val]'(by omega)).rowIdx col =
          ∑ a : Fin r, (st.rowCoords.getD l []).getD a.val 0 *
            rowVec m rows (st.basis[a.val]).rowIdx col :=
      Finset.sum_congr rfl fun a _ => by
        rw [hget_lt (show a.castSucc.val < r from a.isLt) (by omega)]
        simp only [Fin.val_castSucc]
    have hright : (st.rowCoords.getD l []).getD (Fin.last r).val 0 = 0 := by
      have hlmem : st.rowCoords.getD l [] ∈ st.rowCoords := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl_len]
        exact List.getElem_mem _
      exact getD_ge_length_eq_zero (by simpa using hrcLe _ hlmem)
    rw [hleft, hright, zero_mul, add_zero]
  · rw [List.getD_append_right _ _ _ _ hrcLen.le, hrcLen, Nat.sub_self,
      show ([unitCoord].getD 0 [] : List K) = unitCoord from rfl]
    have hzero :
        ∑ a : Fin r, unitCoord.getD a.castSucc.val 0 *
            rowVec m rows (basis'[a.castSucc.val]'(by omega)).rowIdx col = 0 :=
      Finset.sum_eq_zero fun a _ => by
        rw [unitCoord_getD r a.castSucc.val (Nat.le_of_lt a.isLt)]
        simp [Nat.ne_of_lt a.isLt]
    rw [hzero, unitCoord_getD r (Fin.last r).val le_rfl]
    simp only [Fin.val_last, ↓reduceIte, zero_add, one_mul]
    rw [hget_last rfl (by omega), hrow_newB]

private theorem basisInv_append_pivot (m : ℕ) (rows : List (List K)) (j : ℕ) (_hj : j < rows.length)
    (st : BasisState K) (hst : BasisInv m rows j st) (cur coord : List K)
    (hlen1 : cur.length = m) (hlen2 : coord.length = st.basis.length)
    (hkill : ∀ s : ℕ, (hs : s < st.basis.length) →
      cur.getD (st.basis[s]'hs).pivCol 0 = 0)
    (hsum : ∀ col : Fin m,
      cur.getD col.val 0 +
        ∑ a : Fin st.basis.length, coord.getD a.val 0 *
          rowVec m rows (st.basis[a.val]).rowIdx col = rowVec m rows j col)
    (p : ℕ) (hp_lt : p < m) (hp_ne : cur.getD p 0 ≠ 0) :
    BasisInv m rows (j + 1)
      ⟨st.basis ++ [⟨p, j, cur.map (fun x => (cur.getD p 0)⁻¹ * x),
        coord.map (fun x => -((cur.getD p 0)⁻¹ * x)) ++ [(cur.getD p 0)⁻¹]⟩],
        st.rowCoords ++ [List.replicate st.basis.length (0 : K) ++ [(1 : K)]]⟩ := by
  rcases hst with ⟨hrcLen, hrcLe, hrowIdx, hpivCol, hnormLen, hech, hnormInv,
    hrowNormSpan, hlin, hcoordSpan, hpivCoords⟩
  set r := st.basis.length
  set inv := (cur.getD p 0)⁻¹
  set normRow := cur.map (fun x => inv * x)
  set invCoord := coord.map (fun x => -(inv * x)) ++ [inv]
  set unitCoord : List K := List.replicate r (0 : K) ++ [(1 : K)]
  set newB : BasisVec K := ⟨p, j, normRow, invCoord⟩
  let basis' := st.basis ++ [newB]
  have hbasis'_len : basis'.length = r + 1 := by simp [basis', r]
  have hget_lt : ∀ {i : ℕ} (hi : i < r) (hi' : i < basis'.length),
      basis'[i]'hi' = st.basis[i]'hi := fun hi _ => List.getElem_append_left hi
  have hget_last : ∀ {i : ℕ} (hi : i = r) (hi' : i < basis'.length),
      basis'[i]'hi' = newB := fun hi _ => by
    subst hi
    simp [basis', r]
  refine ⟨by simp [hrcLen], ?_, ?_, ?_, ?_, ?_,
    basisInv_append_pivot_normInv m rows j st cur coord hlen1 hlen2 hsum hnormInv p,
    basisInv_append_pivot_rowNormSpan m rows j st cur coord hlen1 hsum hrowNormSpan p hp_ne,
    basisInv_append_pivot_linIndep m rows j st cur coord newB rfl hpivCol hech hrowNormSpan hlin
      hkill hsum p hp_lt hp_ne,
    basisInv_append_pivot_coordSpan m rows j st newB rfl hrcLen hrcLe hcoordSpan,
    basisInv_append_pivot_pivCoords st newB j rfl hrcLen hrcLe hrowIdx hpivCoords⟩
  · intro c hc
    simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton]
      at hc ⊢
    rcases hc with hc | rfl
    · exact (hrcLe c hc).trans (Nat.le_succ r)
    · simp [unitCoord, r]
  · intro a
    rcases Nat.lt_succ_iff_lt_or_eq.mp (lt_of_lt_of_eq a.isLt hbasis'_len) with ha | ha
    · rw [hget_lt ha a.isLt]
      exact Nat.lt_succ_of_lt (hrowIdx ⟨a.val, ha⟩)
    · rw [hget_last ha a.isLt]
      exact Nat.lt_succ_self j
  · intro a
    rcases Nat.lt_succ_iff_lt_or_eq.mp (lt_of_lt_of_eq a.isLt hbasis'_len) with ha | ha
    · rw [hget_lt ha a.isLt]
      exact hpivCol ⟨a.val, ha⟩
    · rw [hget_last ha a.isLt]
      exact hp_lt
  · intro a
    rcases Nat.lt_succ_iff_lt_or_eq.mp (lt_of_lt_of_eq a.isLt hbasis'_len) with ha | ha
    · rw [hget_lt ha a.isLt]
      exact hnormLen ⟨a.val, ha⟩
    · rw [hget_last ha a.isLt]
      simpa [newB, normRow] using hlen1
  · intro t
    rcases Nat.lt_succ_iff_lt_or_eq.mp (lt_of_lt_of_eq t.isLt hbasis'_len) with ht | ht
    · rw [hget_lt ht t.isLt]
      refine ⟨(hech ⟨t.val, ht⟩).1, fun s hst => ?_⟩
      have hs : s.val < r := lt_trans hst ht
      rw [hget_lt hs s.isLt]
      exact (hech ⟨t.val, ht⟩).2 ⟨s.val, hs⟩ hst
    · rw [hget_last ht t.isLt]
      refine ⟨?_, fun s hst => ?_⟩
      · rw [getD_map_mul _ cur (hlen1.symm ▸ hp_lt)]
        exact inv_mul_cancel₀ hp_ne
      · have hs : s.val < r := by omega
        rw [hget_lt hs s.isLt, getD_map_mul _ cur (hlen1.symm ▸ hpivCol ⟨s.val, hs⟩),
          hkill s.val hs, mul_zero]

private theorem basisReduceStep_preserves [DecidableEq K] (m : ℕ) (rows : List (List K))
    (j : ℕ) (hj : j < rows.length) (st : BasisState K) (hst : BasisInv m rows j st) :
    BasisInv m rows (j + 1) (basisReduceStep m st (rows[j], j)) := by
  have hinv := reduceOneRow_inv m rows j st hst (rows[j]) st.basis.length le_rfl
  rw [List.take_length] at hinv
  rcases hinv with ⟨hlen1, hlen2, _, hkill, hsum⟩
  have hrow_eq : ∀ col : Fin m, (rows[j]).getD col.val 0 = rowVec m rows j col := fun col => by
    simp [rowVec, List.getD_eq_getElem?_getD, hj]
  have hsum' : ∀ col : Fin m, (reduceOneRow m st.basis rows[j]).1.getD col.val 0 +
      ∑ a : Fin st.basis.length, (reduceOneRow m st.basis rows[j]).2.getD a.val 0 *
        rowVec m rows (st.basis[a.val]).rowIdx col = rowVec m rows j col := fun col => by
    rw [← hrow_eq col]
    exact hsum col
  dsimp only [basisReduceStep]
  cases hfind : (List.range m).find?
      (fun col => decide ((reduceOneRow m st.basis (rows[j])).1.getD col 0 ≠ 0)) with
  | none =>
    simp only [Option.elim_none]
    rcases hst with ⟨hrcLen, hrcLe, hrowIdx, hpivCol, hnormLen, hech, hnormInv,
      hrowNormSpan, hlin, hcoordSpan, hpivCoords⟩
    have hcur0 : ∀ col : Fin m, (reduceOneRow m st.basis rows[j]).1.getD col.val 0 = 0 :=
      fun col => by
        have hmem : col.val ∈ List.range m := List.mem_range.mpr col.isLt
        have hf := List.find?_eq_none.mp hfind col.val hmem
        simpa using hf
    refine ⟨?_, ?_, ?_, hpivCol, hnormLen, hech, hnormInv, hrowNormSpan, hlin, ?_, ?_⟩
    · simp [hrcLen]
    · intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hrcLe c hc
      · exact hlen2.le
    · intro a
      exact Nat.lt_succ_of_lt (hrowIdx a)
    · intro l hl col
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl
      · rw [List.getD_append _ _ _ _ (by simpa [hrcLen] using hl')]
        exact hcoordSpan l hl' col
      · rw [List.getD_append_right _ _ _ _ (by omega), hrcLen, Nat.sub_self]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
        have := hsum' col
        rw [hcur0 col, zero_add] at this
        exact this.symm
    · intro a b
      rw [List.getD_append _ _ _ _ (hrcLen.symm ▸ hrowIdx b)]
      exact hpivCoords a b
  | some p =>
    simp only [Option.elim_some]
    have hp_mem : p ∈ List.range m := List.mem_of_find?_eq_some hfind
    have hp_lt : p < m := List.mem_range.mp hp_mem
    have hp_ne : (reduceOneRow m st.basis rows[j]).1.getD p 0 ≠ 0 := by
      have hsat := List.find?_some hfind
      simpa using hsat
    exact basisInv_append_pivot m rows j hj st hst
      (reduceOneRow m st.basis rows[j]).1 (reduceOneRow m st.basis rows[j]).2
      hlen1 hlen2 hkill hsum' p hp_lt hp_ne

private theorem basisReduce_inv [DecidableEq K] (m : ℕ) (rows : List (List K)) :
    BasisInv m rows rows.length (rows.zipIdx.foldl (basisReduceStep m) ⟨[], []⟩) := by
  have hpref : ∀ j : ℕ, j ≤ rows.length →
      BasisInv m rows j ((rows.zipIdx.take j).foldl (basisReduceStep m) ⟨[], []⟩) := by
    intro j hj
    induction j with
    | zero => simpa using basisInv_zero m rows
    | succ j ih =>
      have hj' : j < rows.length := hj
      have htake : rows.zipIdx.take (j + 1) = rows.zipIdx.take j ++ [(rows[j], j)] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hj')]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact basisReduceStep_preserves m rows j hj' _ (ih (Nat.le_of_lt hj'))
  have hfull := hpref rows.length le_rfl
  rwa [List.take_of_length_le (by simp)] at hfull

private theorem basisReduce_spec [DecidableEq K] (m : ℕ) (rows : List (List K)) :
    let res := basisReduce m rows
    res.1.length ≤ rows.length ∧
    (∀ i ∈ res.1, i < rows.length) ∧
    res.2.length = rows.length ∧
    (∀ c ∈ res.2, c.length ≤ res.1.length) ∧
    (∀ j : ℕ, j < rows.length → ∀ col : Fin m,
      rowVec m rows j col =
        ∑ a : Fin res.1.length, (res.2.getD j []).getD a.val 0 *
          rowVec m rows (res.1[a.val]) col) ∧
    LinearIndependent K (fun a : Fin res.1.length => rowVec m rows res.1[a.val]) ∧
    (∀ a b : Fin res.1.length,
      (res.2.getD res.1[b.val] []).getD a.val 0 = if a.val = b.val then 1 else 0) := by
  have hinv := basisReduce_inv m rows
  rcases hinv with ⟨hrcLen, hrcLe, hrowIdx, _, _, _, _, _, hlin, hcoordSpan, hpivCoords⟩
  dsimp only [basisReduce]
  set st := rows.zipIdx.foldl (basisReduceStep m) ⟨[], []⟩
  have hst_len : (st.basis.map BasisVec.rowIdx).length = st.basis.length := by simp
  refine ⟨?_, ?_, hrcLen, ?_, ?_, ?_, ?_⟩
  · have hnodup : (st.basis.map BasisVec.rowIdx).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      have ha_lt : a.val < st.basis.length := by simpa using a.isLt
      have hb_lt : b.val < st.basis.length := by simpa using b.isLt
      have h1 := hpivCoords ⟨a.val, ha_lt⟩ ⟨b.val, hb_lt⟩
      have h2 := hpivCoords ⟨a.val, ha_lt⟩ ⟨a.val, ha_lt⟩
      simp only [List.getElem_map] at hab
      simp only [hab, ↓reduceIte] at h2
      rw [h2] at h1
      by_contra hne
      simp only [show a.val ≠ b.val from fun h => hne (Fin.ext h), ↓reduceIte] at h1
      exact one_ne_zero h1
    calc (st.basis.map BasisVec.rowIdx).length
        = (st.basis.map BasisVec.rowIdx).toFinset.card :=
          (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ (Finset.range rows.length).card := by
          refine Finset.card_le_card fun x hx => ?_
          rw [List.mem_toFinset] at hx
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
          exact Finset.mem_range.mpr (hrowIdx ⟨k, hk⟩)
      _ = rows.length := Finset.card_range _
  · intro i hi
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    exact hrowIdx ⟨k, hk⟩
  · intro c hc
    simpa [hst_len] using hrcLe c hc
  · intro j hj col
    rw [hcoordSpan j hj col]
    exact (Fintype.sum_equiv (Fin.castOrderIso hst_len).toEquiv
      (fun a => (st.rowCoords.getD j []).getD a.val 0 *
        rowVec m rows (st.basis.map BasisVec.rowIdx)[a.val] col)
      (fun a => (st.rowCoords.getD j []).getD a.val 0 *
        rowVec m rows (st.basis[a.val]).rowIdx col)
      (fun a => by simp [Fin.castOrderIso])).symm
  · have heqv : (fun a : Fin (st.basis.map BasisVec.rowIdx).length =>
        rowVec m rows (st.basis.map BasisVec.rowIdx)[a.val]) =
      (fun a : Fin st.basis.length => rowVec m rows (st.basis[a.val]).rowIdx) ∘
        (Fin.castOrderIso hst_len).toEquiv := funext fun a => by
      simp [Fin.castOrderIso]
    rw [heqv]
    exact hlin.comp (Fin.castOrderIso hst_len).toEquiv
      (Fin.castOrderIso hst_len).toEquiv.injective
  · intro a b
    have h := hpivCoords ⟨a.val, by simpa using a.isLt⟩ ⟨b.val, by simpa using b.isLt⟩
    simpa using h

end BasisReduce

/-! ### Part 2: Raz–Shpilka layered non-commutative ABP PIT and equivalence -/

section RazShpilkaPIT

variable {K : Type*} [Field K]

/-- Build the `wNext` transition coefficient rows for layer `k → k + 1` of a `NoncommABP`:
row `j` encodes `A.pre (k + 1) j` in the shifted basis `{ A.pre k (pivIdx[a]) * ι K x }`
with flattened columns `(a, x) ↦ a * n + x`. -/
@[expose] def razShpilkaTransitionRows {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k : ℕ) (r : ℕ) (C : List (List K)) : List (List K) :=
  (List.range (A.width (k + 1))).map fun j =>
    (List.range r).flatMap fun a =>
      (List.range n).map fun x =>
        if hj : j < A.width (k + 1) then
          if hx : x < n then
            (List.range (A.width k)).foldl
              (fun acc l =>
                if hl : l < A.width k then
                  acc + (C.getD l []).getD a 0 * A.weight k ⟨x, hx⟩ ⟨l, hl⟩ ⟨j, hj⟩
                else acc)
              0
          else 0
        else 0

/-- Perform one layer-transition step `k → k + 1` of Raz–Shpilka PIT: form `V_{k+1}` from the
previous basis size `r_k` and coordinate table `C_k`, and reduce its rows to obtain
`(pivIdx_{k+1}, C_{k+1})`. -/
@[expose] def razShpilkaStep [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (state : List ℕ × List (List K)) (k : ℕ) : List ℕ × List (List K) :=
  basisReduce (state.1.length * n) (razShpilkaTransitionRows A k state.1.length state.2)

/-- Run the Raz–Shpilka basis-maintenance loop for `k` layers of `A`, returning the pivot
vertex indices (`⊆ Fin (A.width k)`) and coordinate matrix at layer `k`. -/
@[expose] def razShpilkaLayerAt [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k : ℕ) : List ℕ × List (List K) :=
  (List.range k).foldl (razShpilkaStep A) ([0], [[1]])

/-- Run the Raz–Shpilka basis-maintenance loop across all `d` layers of `A`, returning the
final pivot vertex indices (`⊆ Fin (A.width d)`) and coordinate matrix at layer `d`. -/
@[expose] def razShpilkaLayers [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    List ℕ × List (List K) :=
  razShpilkaLayerAt A d

/-- **Raz–Shpilka deterministic PIT** ([RazShpilka2005]) for a layered homogeneous
`NoncommABP K (Fin n) d`: returns `true` if and only if `A.polynomial = 0`. -/
@[expose] def razShpilkaIsZero [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) : Bool :=
  (razShpilkaLayers A).1.isEmpty

/-- Shifting a homogeneous linearly independent family `{ b a | a < r }` of degree `k` on the
right by every variable `x : Fin n` yields a linearly independent family `{ b a * ι K x }` of
size `r * n` in `FreeAlgebra K (Fin n)`. -/
private theorem linearIndependent_shift_right {n k r : ℕ}
    (b : Fin r → FreeAlgebra K (Fin n)) (hb : LinearIndependent K b)
    (hhom : ∀ a : Fin r, (b a).IsHomogeneous k) :
    LinearIndependent K (fun p : Fin r × Fin n => b p.1 * ι K p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro α hsum ⟨a₀, y₀⟩
  have hlin0 : ∑ a : Fin r, α (a, y₀) • b a = 0 := by
    refine FreeAlgebra.ext_coeff fun w => ?_
    rw [map_zero, map_sum]
    by_cases hw : w.toList.length = k
    · obtain ⟨u, rfl⟩ := FreeMonoid.exists_ofFn_eq w hw
      have hcoeff0 := congrArg (FreeAlgebra.coeff (FreeMonoid.ofFn (Fin.snoc u y₀))) hsum
      rw [map_zero, Fintype.sum_prod_type_right, map_sum, Finset.sum_eq_single y₀] at hcoeff0
      · rw [map_sum] at hcoeff0
        refine (Finset.sum_congr rfl fun a _ => ?_).trans hcoeff0
        rw [map_smul, map_smul, FreeMonoid.ofFn_snoc,
          FreeAlgebra.coeff_mul_mul_of_isHomogeneous (ι K y₀) _ _
            (by simpa [FreeMonoid.length_ofFn] using hhom a),
          FreeAlgebra.coeff_ι, Finsupp.single_eq_same, mul_one]
      · intro y _ hy
        rw [map_sum]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [map_smul, FreeMonoid.ofFn_snoc,
          FreeAlgebra.coeff_mul_mul_of_isHomogeneous (ι K y) _ _
            (by simpa [FreeMonoid.length_ofFn] using hhom a),
          FreeAlgebra.coeff_ι, Finsupp.single_eq_of_ne (FreeMonoid.of_injective.ne hy.symm),
          mul_zero, smul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun a _ => by rw [map_smul, (hhom a).coeff_eq_zero hw, smul_zero]
  exact Fintype.linearIndependent_iff.mp hb (fun a => α (a, y₀)) hlin0 a₀

private theorem flatMap_getD_add {r n : ℕ} (f : ℕ → ℕ → K) {a x : ℕ}
    (ha : a < r) (hx : x < n) :
    ((List.range r).flatMap (fun i => (List.range n).map (f i))).getD (a * n + x) 0 =
      f a x := by
  induction r generalizing a with
  | zero => exact absurd ha (Nat.not_lt_zero _)
  | succ r ih =>
    have hlen : ((List.range r).flatMap (fun i => (List.range n).map (f i))).length = r * n := by
      clear ha ih
      induction r with
      | zero => simp
      | succ t iht =>
        rw [List.range_succ, List.flatMap_append, List.length_append, iht]
        simp only [List.flatMap_singleton, List.length_map, List.length_range]
        ring
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | rfl
    · have hlt : a * n + x <
          ((List.range r).flatMap (fun i => (List.range n).map (f i))).length := by
        rw [hlen]
        calc a * n + x < a * n + n := Nat.add_lt_add_left hx _
          _ = (a + 1) * n := by ring
          _ ≤ r * n := Nat.mul_le_mul_right n ha'
      rw [List.getD_append _ _ _ _ hlt]
      exact ih ha'
    · rw [List.getD_append_right _ _ _ _ (hlen.symm ▸ Nat.le_add_right _ _), hlen,
        Nat.add_sub_cancel_left]
      simp [List.getD_eq_getElem?_getD, hx]

/-- Bijection `Fin r × Fin n ≃ Fin (r * n)` mapping `(a, x) ↦ a * n + x` in row-major order. -/
private def pairFinEquiv (r n : ℕ) : Fin r × Fin n ≃ Fin (r * n) where
  toFun p := ⟨p.1.val * n + p.2.val, by
    calc p.1.val * n + p.2.val < p.1.val * n + n := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * n := by ring
      _ ≤ r * n := Nat.mul_le_mul_right n p.1.isLt⟩
  invFun idx :=
    if hn : n = 0 then Fin.elim0 ⟨0, by simpa [hn] using idx.isLt⟩
    else
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      (⟨idx.val / n, Nat.div_lt_of_lt_mul (mul_comm r n ▸ idx.isLt)⟩,
        ⟨idx.val % n, Nat.mod_lt _ hn_pos⟩)
  left_inv p := by
    obtain ⟨a, x⟩ := p
    have hn : n ≠ 0 := Nat.ne_zero_of_lt x.isLt
    simp only [hn, ↓reduceDIte]
    ext
    · dsimp only
      rw [mul_comm a.val n, Nat.mul_add_div (Nat.pos_of_ne_zero hn), Nat.div_eq_of_lt x.isLt,
        add_zero]
    · dsimp only
      rw [mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]
  right_inv idx := by
    by_cases hn : n = 0
    · exact absurd (hn ▸ idx.isLt : idx.val < r * 0) (by simp)
    · simp only [hn, ↓reduceDIte]
      ext
      exact Nat.div_add_mod' idx.val n

private theorem foldl_range_fin {m : ℕ} (f : Fin m → K) (t : ℕ) (ht : t ≤ m) :
    (List.range t).foldl
      (fun acc l => if hl : l < m then acc + f ⟨l, hl⟩ else acc) 0 =
      ∑ l : Fin t, f ⟨l.val, lt_of_lt_of_le l.isLt ht⟩ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (Nat.le_of_lt ht), Fin.sum_univ_castSucc]
    have ht_lt : t < m := ht
    simp only [ht_lt, ↓reduceDIte, Fin.val_castSucc, Fin.val_last]

private def LayerProp {n d : ℕ} (A : NoncommABP K (Fin n) d) (k : ℕ)
    (st : List ℕ × List (List K)) : Prop :=
  st.1.length ≤ A.width k ∧
  (∀ i ∈ st.1, i < A.width k) ∧
  st.2.length = A.width k ∧
  (∀ c ∈ st.2, c.length ≤ st.1.length) ∧
  (∀ (hbound : ∀ a : Fin st.1.length, st.1[a.val] < A.width k),
    LinearIndependent K (fun a : Fin st.1.length => A.pre k ⟨st.1[a.val], hbound a⟩) ∧
    (∀ j : Fin (A.width k),
      A.pre k j =
        ∑ a : Fin st.1.length, (st.2.getD j.val []).getD a.val 0 •
          A.pre k ⟨st.1[a.val], hbound a⟩) ∧
    (∀ a b : Fin st.1.length,
      (st.2.getD st.1[b.val] []).getD a.val 0 = if a.val = b.val then 1 else 0))

private theorem razShpilkaTransitionRows_eval {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k r : ℕ) (coords : List (List K)) (j : Fin (A.width (k + 1))) (a : Fin r) (x : Fin n) :
    rowVec (r * n) (razShpilkaTransitionRows A k r coords) j.val (pairFinEquiv r n (a, x)) =
      ∑ l : Fin (A.width k), (coords.getD l.val []).getD a.val 0 * A.weight k x l j := by
  have hrows_j : (razShpilkaTransitionRows A k r coords).getD j.val [] =
      (List.range r).flatMap fun a' =>
        (List.range n).map fun x' =>
          if hj : j.val < A.width (k + 1) then
            if hx : x' < n then
              (List.range (A.width k)).foldl
                (fun acc l =>
                  if hl : l < A.width k then
                    acc + (coords.getD l []).getD a' 0 *
                      A.weight k ⟨x', hx⟩ ⟨l, hl⟩ ⟨j.val, hj⟩
                  else acc) 0
            else 0
          else 0 := by
    simp [razShpilkaTransitionRows, List.getD_eq_getElem?_getD, j.isLt]
  dsimp only [rowVec]
  change ((razShpilkaTransitionRows A k r coords).getD j.val []).getD (a.val * n + x.val) 0 = _
  rw [hrows_j, flatMap_getD_add _ a.isLt x.isLt]
  simp only [j.isLt, x.isLt, ↓reduceDIte]
  simpa using foldl_range_fin
    (fun l : Fin (A.width k) => (coords.getD l.val []).getD a.val 0 * A.weight k x l j)
    (A.width k) le_rfl

private theorem linearCombination_razShpilkaTransitionRows {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k : ℕ) (basis : List ℕ) (coords : List (List K))
    (hbound_k : ∀ a : Fin basis.length, basis[a.val] < A.width k)
    (hspan_k : ∀ j : Fin (A.width k), A.pre k j =
      ∑ a : Fin basis.length, (coords.getD j.val []).getD a.val 0 •
        A.pre k ⟨basis[a.val], hbound_k a⟩)
    (j : Fin (A.width (k + 1))) :
    let e := pairFinEquiv basis.length n
    let shiftVec : Fin (basis.length * n) → FreeAlgebra K (Fin n) := fun col =>
      let p := e.symm col
      A.pre k ⟨basis[p.1.val], hbound_k p.1⟩ * ι K p.2
    Fintype.linearCombination K shiftVec
        (rowVec (basis.length * n) (razShpilkaTransitionRows A k basis.length coords) j.val) =
      A.pre (k + 1) j := by
  intro e shiftVec
  rw [Fintype.linearCombination_apply, Fintype.sum_equiv e.symm
    (fun col => rowVec (basis.length * n) (razShpilkaTransitionRows A k basis.length coords) j.val
      col • shiftVec col)
    (fun p : Fin basis.length × Fin n =>
      rowVec (basis.length * n) (razShpilkaTransitionRows A k basis.length coords) j.val (e p) •
        (A.pre k ⟨basis[p.1.val], hbound_k p.1⟩ * ι K p.2))
    (fun col => by simp [e, shiftVec]), Fintype.sum_prod_type]
  have hstep1 :
      ∑ a : Fin basis.length, ∑ x : Fin n,
          rowVec (basis.length * n) (razShpilkaTransitionRows A k basis.length coords) j.val
            (e (a, x)) • (A.pre k ⟨basis[a.val], hbound_k a⟩ * ι K x) =
        ∑ a : Fin basis.length, ∑ x : Fin n, ∑ l : Fin (A.width k),
          ((coords.getD l.val []).getD a.val 0 • A.pre k ⟨basis[a.val], hbound_k a⟩) *
            (A.weight k x l j • ι K x) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    rw [razShpilkaTransitionRows_eval A k basis.length coords j a x, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← smul_smul, ← mul_smul_comm, ← smul_mul_assoc]
  rw [hstep1]
  calc ∑ a : Fin basis.length, ∑ x : Fin n, ∑ l : Fin (A.width k),
          ((coords.getD l.val []).getD a.val 0 • A.pre k ⟨basis[a.val], hbound_k a⟩) *
            (A.weight k x l j • ι K x)
      = ∑ x : Fin n, ∑ l : Fin (A.width k),
          (∑ a : Fin basis.length, (coords.getD l.val []).getD a.val 0 •
            A.pre k ⟨basis[a.val], hbound_k a⟩) *
            (A.weight k x l j • ι K x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul ..).symm
    _ = ∑ x : Fin n, ∑ l : Fin (A.width k), A.pre k l * (A.weight k x l j • ι K x) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun l _ => by rw [← hspan_k l]
    _ = ∑ l : Fin (A.width k), A.pre k l * ∑ x : Fin n, A.weight k x l j • ι K x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ = A.pre (k + 1) j := by
        rw [NoncommABP.pre_succ]
        rfl

private theorem sum_fin_of_eq_one {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : m = 1)
    (f : Fin m → M) : ∑ i : Fin m, f i = f ⟨0, by omega⟩ := by
  subst hm
  exact Fin.sum_univ_one f

private theorem polynomial_eq_pre_deg {R X : Type*} [CommRing R] [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) :
    A.polynomial = A.pre d ⟨0, A.width_deg.symm ▸ Nat.zero_lt_one⟩ := by
  rw [A.polynomial_eq_sum_pre_mul_suf d 0 (add_zero d), sum_fin_of_eq_one A.width_deg,
    A.suf_zero, mul_one]

private theorem polynomial_eq_suf_zero {R X : Type*} [CommRing R] [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) :
    A.polynomial = A.suf 0 d ⟨0, A.width_zero.symm ▸ Nat.zero_lt_one⟩ := by
  rw [A.polynomial_eq_sum_pre_mul_suf 0 d (zero_add d), sum_fin_of_eq_one A.width_zero,
    A.pre_zero, one_mul]

private theorem razShpilka_step_preserves [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k : ℕ) (st : List ℕ × List (List K)) (hst : LayerProp A k st) :
    LayerProp A (k + 1) (razShpilkaStep A st k) := by
  rcases hst with ⟨_, hmem_k, _, _, halg_k⟩
  have hbound_k : ∀ a : Fin st.1.length, st.1[a.val] < A.width k :=
    fun a => hmem_k _ (List.getElem_mem a.isLt)
  obtain ⟨hlin_k, hspan_k, _⟩ := halg_k hbound_k
  set r := st.1.length
  set rows := razShpilkaTransitionRows A k r st.2
  have hrows_len : rows.length = A.width (k + 1) := by simp [rows, razShpilkaTransitionRows]
  rcases basisReduce_spec (r * n) rows with
    ⟨hlen1, hmem1, hrcLen1, hrcLe1, hcoordSpan1, hlin1, hpiv1⟩
  dsimp only [LayerProp, razShpilkaStep]
  refine ⟨by simpa [hrows_len] using hlen1, fun i hi => by simpa [hrows_len] using hmem1 i hi,
    by simpa [hrows_len] using hrcLen1, hrcLe1, fun hbound1 => ?_⟩
  set res1 := basisReduce (r * n) rows
  let e := pairFinEquiv r n
  let shiftVec : Fin (r * n) → FreeAlgebra K (Fin n) := fun col =>
    let p := e.symm col
    A.pre k ⟨st.1[p.1.val], hbound_k p.1⟩ * ι K p.2
  have hshift : LinearIndependent K shiftVec :=
    (linearIndependent_shift_right _ hlin_k (fun a => A.isHomogeneous_pre k _)).comp
      e.symm e.symm.injective
  let Ψ : (Fin (r * n) → K) →ₗ[K] FreeAlgebra K (Fin n) := Fintype.linearCombination K shiftVec
  have hΨ_inj : Function.Injective Ψ := fun c₁ c₂ h => funext fun i => by
    have hc : ∑ col : Fin (r * n), (c₁ - c₂) col • shiftVec col = 0 := by
      rw [← Fintype.linearCombination_apply]
      change Ψ (c₁ - c₂) = 0
      rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hshift (c₁ - c₂) hc i)
  have hΨ_row : ∀ j : Fin (A.width (k + 1)), Ψ (rowVec (r * n) rows j.val) = A.pre (k + 1) j :=
    linearCombination_razShpilkaTransitionRows A k st.1 st.2 hbound_k hspan_k
  refine ⟨?_, fun j => ?_, hpiv1⟩
  · have hcomp : (fun a : Fin res1.1.length => A.pre (k + 1) ⟨res1.1[a.val], hbound1 a⟩) =
        Ψ ∘ (fun a : Fin res1.1.length => rowVec (r * n) rows res1.1[a.val]) :=
      funext fun a => (hΨ_row ⟨res1.1[a.val], hbound1 a⟩).symm
    rw [hcomp]
    exact hlin1.map' Ψ (LinearMap.ker_eq_bot_of_injective hΨ_inj)
  · have hvec : rowVec (r * n) rows j.val =
        ∑ a : Fin res1.1.length, (res1.2.getD j.val []).getD a.val 0 •
          rowVec (r * n) rows res1.1[a.val] := by
      funext col
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hcoordSpan1 j.val (hrows_len.symm ▸ j.isLt) col
    rw [← hΨ_row j, hvec, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, hΨ_row ⟨res1.1[a.val], hbound1 a⟩]

private theorem razShpilka_inv [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    ∀ k : ℕ, k ≤ d →
      LayerProp A k ((List.range k).foldl (razShpilkaStep A) ([0], [[1]])) := by
  intro k hk
  induction k with
  | zero =>
    rw [List.range_zero, List.foldl_nil]
    simp only [LayerProp]
    have hw0 : A.width 0 = 1 := A.width_zero
    refine ⟨by simp [hw0], fun i hi => by simp [List.mem_singleton.mp hi, hw0], by simp [hw0],
      fun c hc => by simp [List.mem_singleton.mp hc],
      fun hbound => ⟨?_, fun j => ?_, fun a b => ?_⟩⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hs i
      rw [sum_fin_of_eq_one (by simp : ([0] : List ℕ).length = 1), NoncommABP.pre_zero,
        Algebra.smul_def, mul_one] at hs
      have h0 : g ⟨0, by simp⟩ = 0 := by
        simpa only [FreeAlgebra.coeff_algebraMap, Finsupp.single_eq_same, map_zero] using
          congrArg (FreeAlgebra.coeff (1 : FreeMonoid (Fin n))) hs
      exact (Fin.ext (Nat.lt_one_iff.mp i.isLt) : i = ⟨0, by simp⟩) ▸ h0
    · rw [sum_fin_of_eq_one (by simp : ([0] : List ℕ).length = 1),
        show j.val = 0 by omega]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, one_smul]
      rw [A.pre_zero, A.pre_zero]
    · rw [show a = ⟨0, by simp⟩ from Fin.ext (Nat.lt_one_iff.mp a.isLt),
        show b = ⟨0, by simp⟩ from Fin.ext (Nat.lt_one_iff.mp b.isLt)]
      rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact razShpilka_step_preserves A k _ (ih (Nat.le_of_lt hk))

/-- **Raz–Shpilka PIT correctness** ([RazShpilka2005]): `razShpilkaIsZero A = true` if and only
if `A.polynomial = 0`, over every field `[Field K] [DecidableEq K]`. -/
theorem razShpilkaIsZero_eq_true_iff [DecidableEq K] {n d : ℕ}
    (A : NoncommABP K (Fin n) d) :
    razShpilkaIsZero A = true ↔ A.polynomial = 0 := by
  rcases razShpilka_inv A d le_rfl with ⟨_, hmem, _, _, halg⟩
  have hbound : ∀ a : Fin (razShpilkaLayers A).1.length,
      (razShpilkaLayers A).1[a.val] < A.width d :=
    fun a => hmem _ (List.getElem_mem a.isLt)
  obtain ⟨hlin, hspan, _⟩ := halg hbound
  let sink : Fin (A.width d) := ⟨0, A.width_deg.symm ▸ Nat.zero_lt_one⟩
  have hpoly : A.polynomial = A.pre d sink := polynomial_eq_pre_deg A
  dsimp only [razShpilkaIsZero]
  constructor
  · intro hisEmpty
    have hlen : (razShpilkaLayers A).1.length = 0 := by
      simp [List.isEmpty_iff.mp hisEmpty]
    rw [hpoly, hspan sink]
    exact Finset.sum_eq_zero fun a _ => absurd (lt_of_lt_of_eq a.isLt hlen) (Nat.not_lt_zero _)
  · intro hzero
    by_contra hne
    have hpos : 0 < (razShpilkaLayers A).1.length :=
      List.length_pos_iff.mpr (by simpa [List.isEmpty_iff] using hne)
    let a0 : Fin (razShpilkaLayers A).1.length := ⟨0, hpos⟩
    have hpre_ne : A.pre d ⟨(razShpilkaLayers A).1[0], hbound a0⟩ ≠ 0 := hlin.ne_zero a0
    have hidx0 : (⟨(razShpilkaLayers A).1[0], hbound a0⟩ : Fin (A.width d)) = sink :=
      Fin.ext (Nat.lt_one_iff.mp (A.width_deg ▸ hbound a0))
    rw [hidx0, ← hpoly] at hpre_ne
    exact hpre_ne hzero

/-- Layer-width schedule for `NoncommABP.sub`. -/
@[expose] def subWidth {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
    (A B : NoncommABP R X d) (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = d then 1 else A.width k + B.width k

theorem subWidth_mid_lt {R : Type*} [CommRing R] {X : Type*} {d k j : ℕ}
    {A B : NoncommABP R X d} (hk0 : k ≠ 0) (hkd : k ≠ d)
    (hj : j < subWidth A B k) (hnot : ¬ j < A.width k) :
    j - A.width k < B.width k := by
  dsimp only [subWidth] at hj
  simp only [hk0, hkd, ↓reduceIte] at hj
  omega

/-- Edge-weight helper for `NoncommABP.sub`. -/
@[expose] def subWeight {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
    (A B : NoncommABP R X d) (_hd : 1 ≤ d)
    (k : ℕ) (x : X) (i : Fin (subWidth A B k)) (j : Fin (subWidth A B (k + 1))) : R :=
  if hk0 : k = 0 then
    if hd1 : d = 1 then
      A.weight 0 x ⟨0, by rw [A.width_zero]; exact Nat.zero_lt_one⟩
        ⟨0, by rw [Nat.zero_add, ← hd1, A.width_deg]; exact Nat.zero_lt_one⟩ -
      B.weight 0 x ⟨0, by rw [B.width_zero]; exact Nat.zero_lt_one⟩
        ⟨0, by rw [Nat.zero_add, ← hd1, B.width_deg]; exact Nat.zero_lt_one⟩
    else
      if hj : j.val < A.width 1 then
        A.weight 0 x ⟨0, by rw [A.width_zero]; exact Nat.zero_lt_one⟩
          ⟨j.val, by simpa only [Nat.zero_add] using hj⟩
      else
        -B.weight 0 x ⟨0, by rw [B.width_zero]; exact Nat.zero_lt_one⟩
          ⟨j.val - A.width 1,
            subWidth_mid_lt (k := 1) (by omega) (by omega) (show j.val < subWidth A B 1 from
              hk0 ▸ j.isLt) hj⟩
  else if hkd : k + 1 = d then
    if hi : i.val < A.width k then
      A.weight k x ⟨i.val, hi⟩
        ⟨0, by rw [hkd, A.width_deg]; exact Nat.zero_lt_one⟩
    else
      B.weight k x
        ⟨i.val - A.width k, subWidth_mid_lt hk0 (by omega) i.isLt hi⟩
        ⟨0, by rw [hkd, B.width_deg]; exact Nat.zero_lt_one⟩
  else if hlt : k + 1 < d then
    if hi : i.val < A.width k then
      if hj : j.val < A.width (k + 1) then
        A.weight k x ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else 0
    else
      if hj : j.val < A.width (k + 1) then 0
      else
        B.weight k x
          ⟨i.val - A.width k, subWidth_mid_lt hk0 (by omega) i.isLt hi⟩
          ⟨j.val - A.width (k + 1), subWidth_mid_lt (by omega) (by omega) j.isLt hj⟩
  else 0

/-- Layered difference ABP `A - B` for `1 ≤ d`, computing `A.polynomial - B.polynomial`
with internal layer widths `A.width k + B.width k`. -/
@[expose] def NoncommABP.sub {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) : NoncommABP R X d where
  width k := subWidth A B k
  width_zero := by simp [subWidth]
  width_deg := by
    have hd0 : d ≠ 0 := by omega
    simp [subWidth, hd0]
  weight k x := Matrix.of (subWeight A B hd k x)

private theorem sum_fin_eq_add {M : Type*} [AddCommMonoid M] {m a b : ℕ}
    (h : m = a + b) (f : Fin m → M) :
    ∑ i : Fin m, f i =
      (∑ i : Fin a, f ⟨i.val, by omega⟩) + ∑ i : Fin b, f ⟨a + i.val, by omega⟩ := by
  subst h
  rw [Fin.sum_univ_add]
  rfl

private theorem sub_pre_one {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) (hd_ne1 : d ≠ 1) (j : Fin ((A.sub B hd).width 1)) :
    if hj : j.val < A.width 1 then (A.sub B hd).pre 1 j = A.pre 1 ⟨j.val, hj⟩
    else ∀ hjB : j.val - A.width 1 < B.width 1,
      (A.sub B hd).pre 1 j = -B.pre 1 ⟨j.val - A.width 1, hjB⟩ := by
  let sS : Fin ((A.sub B hd).width 0) := ⟨0, (A.sub B hd).width_zero.symm ▸ Nat.zero_lt_one⟩
  let sA : Fin (A.width 0) := ⟨0, A.width_zero.symm ▸ Nat.zero_lt_one⟩
  let sB : Fin (B.width 0) := ⟨0, B.width_zero.symm ▸ Nat.zero_lt_one⟩
  by_cases hj : j.val < A.width 1
  · simp only [hj, ↓reduceDIte]
    rw [NoncommABP.pre_succ, A.pre_succ, sum_fin_of_eq_one (A.sub B hd).width_zero,
      sum_fin_of_eq_one A.width_zero, NoncommABP.pre_zero, A.pre_zero, one_mul, one_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hw : (A.sub B hd).weight 0 x sS j = A.weight 0 x sA ⟨j.val, hj⟩ := by
      change subWeight A B hd 0 x sS j = _
      simp [subWeight, hd_ne1, hj, sA]
    rw [hw]
  · simp only [hj, ↓reduceDIte]
    intro hjB
    rw [NoncommABP.pre_succ, B.pre_succ, sum_fin_of_eq_one (A.sub B hd).width_zero,
      sum_fin_of_eq_one B.width_zero, NoncommABP.pre_zero, B.pre_zero, one_mul, one_mul,
      NoncommABP.edge, NoncommABP.edge, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hw : (A.sub B hd).weight 0 x sS j = -B.weight 0 x sB ⟨j.val - A.width 1, hjB⟩ := by
      change subWeight A B hd 0 x sS j = _
      simp [subWeight, hd_ne1, hj, sB]
    rw [hw, neg_smul]

private theorem sub_edge_mid_eq {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) {k : ℕ} (hk0 : k ≠ 0) (hkd : k + 1 < d)
    (i : Fin ((A.sub B hd).width k)) (j : Fin ((A.sub B hd).width (k + 1))) :
    (A.sub B hd).edge k i j =
      if hj : j.val < A.width (k + 1) then
        if hi : i.val < A.width k then A.edge k ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if hi : i.val < A.width k then 0
      else B.edge k ⟨i.val - A.width k, subWidth_mid_lt hk0 (by omega) i.isLt hi⟩
        ⟨j.val - A.width (k + 1), subWidth_mid_lt (Nat.succ_ne_zero k) (by omega) j.isLt hj⟩ := by
  have hkd1 : k + 1 ≠ d := by omega
  split_ifs with hj hi hi
  · refine Finset.sum_congr rfl fun x _ => ?_
    change subWeight A B hd k x i j • _ = _
    simp only [subWeight, hk0, hkd1, hkd, hi, hj, ↓reduceDIte]
  · refine Finset.sum_eq_zero fun x _ => ?_
    change subWeight A B hd k x i j • _ = 0
    simp [subWeight, hk0, hkd1, hkd, hi, hj]
  · refine Finset.sum_eq_zero fun x _ => ?_
    change subWeight A B hd k x i j • _ = 0
    simp [subWeight, hk0, hkd1, hkd, hi, hj]
  · refine Finset.sum_congr rfl fun x _ => ?_
    change subWeight A B hd k x i j • _ = _
    simp only [subWeight, hk0, hkd1, hkd, hi, hj, ↓reduceDIte]

private theorem sub_pre_eq {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) :
    ∀ k : ℕ, k < d → k ≠ 0 →
      ∀ j : Fin ((A.sub B hd).width k),
        if hj : j.val < A.width k then (A.sub B hd).pre k j = A.pre k ⟨j.val, hj⟩
        else ∀ hjB : j.val - A.width k < B.width k,
          (A.sub B hd).pre k j = -B.pre k ⟨j.val - A.width k, hjB⟩ := by
  intro k hkd hk0
  induction k with
  | zero => exact absurd rfl hk0
  | succ k ih =>
    intro j
    by_cases hk0' : k = 0
    · subst hk0'
      exact sub_pre_one A B hd (by omega) j
    · have ihk := ih (Nat.lt_of_succ_lt hkd) hk0'
      have hws : (A.sub B hd).width k = A.width k + B.width k := by
        simp [NoncommABP.sub, subWidth, hk0', show k ≠ d by omega]
      by_cases hj : j.val < A.width (k + 1)
      · simp only [hj, ↓reduceDIte]
        have hR : ∑ i : Fin (B.width k),
            (A.sub B hd).pre k ⟨A.width k + i.val, by omega⟩ *
              (A.sub B hd).edge k ⟨A.width k + i.val, by omega⟩ j = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [sub_edge_mid_eq A B hd hk0' hkd]
            simp [hj]
        rw [NoncommABP.pre_succ, sum_fin_eq_add hws, A.pre_succ, hR, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := ihk ⟨i.val, by omega⟩
        simp only [i.isLt, ↓reduceDIte] at hi
        rw [hi, sub_edge_mid_eq A B hd hk0' hkd]
        simp only [hj, i.isLt, ↓reduceDIte]
      · simp only [hj, ↓reduceDIte]
        intro hjB
        have hL : ∑ i : Fin (A.width k),
            (A.sub B hd).pre k ⟨i.val, by omega⟩ *
              (A.sub B hd).edge k ⟨i.val, by omega⟩ j = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [sub_edge_mid_eq A B hd hk0' hkd]
            simp [hj, i.isLt]
        rw [NoncommABP.pre_succ, sum_fin_eq_add hws, B.pre_succ, ← Finset.sum_neg_distrib,
          hL, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := ihk ⟨A.width k + i.val, by omega⟩
        simp only [show ¬ A.width k + i.val < A.width k by omega, ↓reduceDIte] at hi
        rw [hi (by simp [i.isLt]), neg_mul, sub_edge_mid_eq A B hd hk0' hkd]
        simp only [hj, show ¬ A.width k + i.val < A.width k by omega, ↓reduceDIte]
        have hidx : (⟨A.width k + i.val - A.width k,
            subWidth_mid_lt hk0' (by omega)
              (by omega : A.width k + i.val < (A.sub B hd).width k)
              (by omega)⟩ : Fin (B.width k)) = i :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        simp only [hidx]

theorem polynomial_sub {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A B : NoncommABP R X d) (hd : 1 ≤ d) :
    (A.sub B hd).polynomial = A.polynomial - B.polynomial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let sinkS : Fin ((A.sub B hd).width (m + 1)) := ⟨0, (A.sub B hd).width_deg.symm ▸ Nat.zero_lt_one⟩
  let sinkA : Fin (A.width (m + 1)) := ⟨0, A.width_deg.symm ▸ Nat.zero_lt_one⟩
  let sinkB : Fin (B.width (m + 1)) := ⟨0, B.width_deg.symm ▸ Nat.zero_lt_one⟩
  rw [polynomial_eq_pre_deg (A.sub B hd), polynomial_eq_pre_deg A, polynomial_eq_pre_deg B]
  change (A.sub B hd).pre (m + 1) sinkS = A.pre (m + 1) sinkA - B.pre (m + 1) sinkB
  rw [NoncommABP.pre_succ, A.pre_succ, B.pre_succ]
  by_cases hm0 : m = 0
  · subst hm0
    let sS : Fin ((A.sub B hd).width 0) := ⟨0, (A.sub B hd).width_zero.symm ▸ Nat.zero_lt_one⟩
    let sA : Fin (A.width 0) := ⟨0, A.width_zero.symm ▸ Nat.zero_lt_one⟩
    let sB : Fin (B.width 0) := ⟨0, B.width_zero.symm ▸ Nat.zero_lt_one⟩
    rw [sum_fin_of_eq_one (A.sub B hd).width_zero, sum_fin_of_eq_one A.width_zero,
      sum_fin_of_eq_one B.width_zero, NoncommABP.pre_zero, A.pre_zero, B.pre_zero,
      one_mul, one_mul, one_mul, NoncommABP.edge, NoncommABP.edge, NoncommABP.edge,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hw : (A.sub B hd).weight 0 x sS sinkS =
        A.weight 0 x sA sinkA - B.weight 0 x sB sinkB := by
      change subWeight A B hd 0 x sS sinkS = _
      simp [subWeight, sA, sinkA, sB, sinkB]
    rw [hw, sub_smul]
  · have ihm := sub_pre_eq A B hd m (Nat.lt_succ_self m) hm0
    have hws : (A.sub B hd).width m = A.width m + B.width m := by
      simp [NoncommABP.sub, subWidth, hm0]
    rw [sum_fin_eq_add hws, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hp := ihm ⟨i.val, by omega⟩
      simp only [i.isLt, ↓reduceDIte] at hp
      rw [hp]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      change subWeight A B hd m x ⟨i.val, _⟩ sinkS • _ = _
      simp only [subWeight, hm0, i.isLt, ↓reduceDIte, sinkA]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hp := ihm ⟨A.width m + i.val, by omega⟩
      simp only [show ¬ A.width m + i.val < A.width m by omega, ↓reduceDIte] at hp
      rw [hp (by simp [i.isLt]), neg_mul]
      congr 2
      · exact congrArg _ (Fin.ext (Nat.add_sub_cancel_left _ _))
      · refine Finset.sum_congr rfl fun x _ => ?_
        change subWeight A B hd m x ⟨A.width m + i.val, _⟩ sinkS • _ = _
        simp only [subWeight, hm0, show ¬ A.width m + i.val < A.width m by omega, ↓reduceDIte,
          sinkB]
        exact congrArg (fun j => B.weight m x j sinkB • ι R x)
          (Fin.ext (Nat.add_sub_cancel_left _ _))

/-- **Raz–Shpilka deterministic equivalence test** ([RazShpilka2005]) for layered homogeneous
non-commutative ABPs of the same degree `d`. -/
@[expose] def razShpilkaEquiv [DecidableEq K] {n d : ℕ} (A B : NoncommABP K (Fin n) d) : Bool :=
  if hd : 1 ≤ d then razShpilkaIsZero (A.sub B hd) else true

/-- **Raz–Shpilka equivalence correctness**: `razShpilkaEquiv A B = true` if and only if
`A.polynomial = B.polynomial`, over every field `[Field K] [DecidableEq K]`. -/
theorem razShpilkaEquiv_eq_true_iff [DecidableEq K] {n d : ℕ}
    (A B : NoncommABP K (Fin n) d) :
    razShpilkaEquiv A B = true ↔ A.polynomial = B.polynomial := by
  dsimp only [razShpilkaEquiv]
  by_cases hd : 1 ≤ d
  · simp only [hd, ↓reduceDIte]
    rw [razShpilkaIsZero_eq_true_iff (A.sub B hd), polynomial_sub A B hd, sub_eq_zero]
  · simp only [hd, ↓reduceDIte, true_iff]
    obtain rfl : d = 0 := by omega
    rw [polynomial_eq_pre_deg A, polynomial_eq_pre_deg B, A.pre_zero, B.pre_zero]

end RazShpilkaPIT

/-! ### General (unlayered, non-homogeneous) non-commutative ABPs in matrix form -/

/-- A general (unlayered, non-homogeneous) non-commutative ABP over `R` and variables `X`,
represented in topological order with `inner + 2` vertices (`0` source, `1, …, inner` internal,
`Fin.last (inner + 1)` sink) and strictly upper-triangular constant and per-variable edge-weight
matrices. This matrix representation directly matches the serialized `GeneralNoncommABPData`
encoding used for polynomial-time identity testing and formula translation, complementing the
`LabelledBP` representation in `GeneralABP.lean`. -/
structure GeneralNoncommABP (R : Type*) [CommSemiring R] (X : Type*) where
  /-- Number of internal vertices (total vertices `inner + 2`). -/
  inner : ℕ
  /-- Strictly upper-triangular constant-term edge-weight matrix. -/
  constWeight : Matrix (Fin (inner + 2)) (Fin (inner + 2)) R
  /-- Strictly upper-triangular per-variable linear edge-weight matrices. -/
  varWeight : X → Matrix (Fin (inner + 2)) (Fin (inner + 2)) R
  /-- Strict upper triangularity of `constWeight`. -/
  constWeight_eq_zero : ∀ i j : Fin (inner + 2), j ≤ i → constWeight i j = 0
  /-- Strict upper triangularity of each `varWeight x`. -/
  varWeight_eq_zero : ∀ x (i j : Fin (inner + 2)), j ≤ i → varWeight x i j = 0

namespace GeneralNoncommABP

variable {R X : Type*} [CommSemiring R]

/-- Affine-form label on edge `(i, j)` of a `GeneralNoncommABP`. -/
@[expose] noncomputable def edge [Fintype X] (A : GeneralNoncommABP R X)
    (i j : Fin (A.inner + 2)) : FreeAlgebra R X :=
  algebraMap R (FreeAlgebra R X) (A.constWeight i j) + ∑ x : X, A.varWeight x i j • ι R x

/-- Matrix of affine-form edge labels of a `GeneralNoncommABP`. -/
@[expose] noncomputable def edgeMatrix [Fintype X] (A : GeneralNoncommABP R X) :
    Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X) :=
  Matrix.of A.edge

/-- All-pairs path-sum matrix `∑_{r < inner + 2} edgeMatrix ^ r` of a `GeneralNoncommABP`. -/
@[expose] noncomputable def pathSum [Fintype X] (A : GeneralNoncommABP R X) :
    Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X) :=
  ∑ r ∈ Finset.range (A.inner + 2), A.edgeMatrix ^ r

/-- Non-commutative polynomial computed by a `GeneralNoncommABP` from source `0` to sink
`Fin.last (A.inner + 1)`. -/
@[expose] noncomputable def polynomial [Fintype X] (A : GeneralNoncommABP R X) :
    FreeAlgebra R X :=
  A.pathSum 0 (Fin.last (A.inner + 1))

/-- Transitive closure `∑_{r < inner + 2} constWeight ^ r` of constant-weight edges. -/
@[expose] def constClosure (A : GeneralNoncommABP R X) :
    Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) R :=
  ∑ r ∈ Finset.range (A.inner + 2), A.constWeight ^ r

/-- Embedding of internal vertex `i : Fin A.inner` into `Fin (A.inner + 2)` at index `i + 1`. -/
@[expose] def midIdx (A : GeneralNoncommABP R X) (i : Fin A.inner) : Fin (A.inner + 2) :=
  ⟨i.val + 1, by omega⟩

theorem midIdx_val (A : GeneralNoncommABP R X) (i : Fin A.inner) :
    (A.midIdx i).val = i.val + 1 := rfl

private theorem strictUpperTri_pow_eq_zero_of_lt {S : Type*} [Semiring S] {N : ℕ}
    {E : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0) :
    ∀ (r : ℕ) (i j : Fin N), j.val < i.val + r → (E ^ r) i j = 0 := by
  intro r
  induction r with
  | zero =>
    intro i j hij
    have hne : i ≠ j := fun h => absurd (congrArg Fin.val h) (by omega)
    simp [Matrix.one_apply_ne hne]
  | succ r ih =>
    intro i j hij
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : k ≤ i
    · rw [hE i k hik, zero_mul]
    · have hik' : i.val < k.val := not_le.mp hik
      rw [ih k j (by omega), mul_zero]

private theorem strictUpperTri_pow_eq_zero {S : Type*} [Semiring S] {N : ℕ}
    {E : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0) :
    E ^ N = 0 := by
  ext i j
  exact strictUpperTri_pow_eq_zero_of_lt hE N i j (by omega)

private theorem strictUpperTri_geomSum_fix_left {S : Type*} [Semiring S] {N : ℕ}
    {E : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0) :
    (1 : Matrix (Fin N) (Fin N) S) + E * (∑ r ∈ Finset.range N, E ^ r) =
      ∑ r ∈ Finset.range N, E ^ r := by
  have hES : E * ∑ r ∈ Finset.range N, E ^ r = ∑ r ∈ Finset.range N, E ^ (r + 1) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← pow_succ']
  have h1 : (∑ r ∈ Finset.range (N + 1), E ^ r) =
      (1 : Matrix (Fin N) (Fin N) S) + ∑ r ∈ Finset.range N, E ^ (r + 1) := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
  rw [hES, ← h1, Finset.sum_range_succ, strictUpperTri_pow_eq_zero hE, add_zero]

private theorem strictUpperTri_eq_geomSum_mul_of_fix {S : Type*} [Semiring S] {N : ℕ}
    {E B T : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0)
    (hfix : B + E * T = T) :
    T = (∑ r ∈ Finset.range N, E ^ r) * B := by
  have hstep : ∀ k : ℕ, T = (∑ r ∈ Finset.range k, E ^ r) * B + E ^ k * T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc T = (∑ r ∈ Finset.range k, E ^ r) * B + E ^ k * T := ih
        _ = (∑ r ∈ Finset.range k, E ^ r) * B + E ^ k * (B + E * T) := by rw [hfix]
        _ = (∑ r ∈ Finset.range k, E ^ r) * B + (E ^ k * B + E ^ k * (E * T)) := by
          rw [Matrix.mul_add]
        _ = ((∑ r ∈ Finset.range k, E ^ r) * B + E ^ k * B) + E ^ (k + 1) * T := by
          rw [add_assoc, ← Matrix.mul_assoc, ← pow_succ]
        _ = (∑ r ∈ Finset.range (k + 1), E ^ r) * B + E ^ (k + 1) * T := by
          rw [Finset.sum_range_succ, Matrix.add_mul]
  have hN := hstep N
  rw [strictUpperTri_pow_eq_zero hE, Matrix.zero_mul, add_zero] at hN
  exact hN

private theorem edgeMatrix_eq_zero_of_le [Fintype X] (A : GeneralNoncommABP R X)
    (i j : Fin (A.inner + 2)) (hji : j ≤ i) :
    A.edgeMatrix i j = 0 := by
  dsimp only [edgeMatrix, edge, Matrix.of_apply]
  rw [A.constWeight_eq_zero i j hji, map_zero, zero_add]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [A.varWeight_eq_zero x i j hji, zero_smul]

theorem eq_pathSum_of_eq_one_add_mul [Fintype X] (A : GeneralNoncommABP R X)
    {S : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X)}
    (hfix : 1 + A.edgeMatrix * S = S) :
    S = A.pathSum := by
  simpa only [pathSum, Matrix.mul_one] using
    strictUpperTri_eq_geomSum_mul_of_fix (edgeMatrix_eq_zero_of_le A) hfix

private theorem one_add_edgeMatrix_mul_pathSum [Fintype X] (A : GeneralNoncommABP R X) :
    1 + A.edgeMatrix * A.pathSum = A.pathSum :=
  strictUpperTri_geomSum_fix_left (edgeMatrix_eq_zero_of_le A)

private theorem pathSum_eq_zero_of_lt [Fintype X] (A : GeneralNoncommABP R X)
    {i j : Fin (A.inner + 2)} (hji : j < i) :
    A.pathSum i j = 0 := by
  rw [pathSum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  exact strictUpperTri_pow_eq_zero_of_lt (edgeMatrix_eq_zero_of_le A) r i j (by omega)

private theorem pathSum_diag [Fintype X] (A : GeneralNoncommABP R X) (i : Fin (A.inner + 2)) :
    A.pathSum i i = 1 := by
  rw [← one_add_edgeMatrix_mul_pathSum A, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply]
  have hsum : ∑ k : Fin (A.inner + 2), A.edgeMatrix i k * A.pathSum k i = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k ≤ i
    · rw [edgeMatrix_eq_zero_of_le A i k hki, zero_mul]
    · rw [pathSum_eq_zero_of_lt A (not_le.mp hki), mul_zero]
  rw [hsum, add_zero]

private theorem constClosure_eq_zero_of_lt (A : GeneralNoncommABP R X)
    {i j : Fin (A.inner + 2)} (hji : j < i) :
    A.constClosure i j = 0 := by
  rw [constClosure, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  exact strictUpperTri_pow_eq_zero_of_lt A.constWeight_eq_zero r i j (by omega)

/-- Two-vertex general ABP computing the constant polynomial `c`. -/
@[expose] def ofConst (c : R) : GeneralNoncommABP R X where
  inner := 0
  constWeight := Matrix.of fun i j => if i = 0 ∧ j = 1 then c else 0
  varWeight _ := 0
  constWeight_eq_zero i j hji := by fin_cases i <;> fin_cases j <;> simp_all
  varWeight_eq_zero _ _ _ _ := rfl

private theorem polynomial_of_inner_zero [Fintype X] (A : GeneralNoncommABP R X)
    (h0 : A.inner = 0) : A.polynomial = A.edge 0 (Fin.last (A.inner + 1)) := by
  have hpow : A.edgeMatrix ^ 2 = 0 := by
    have := strictUpperTri_pow_eq_zero (edgeMatrix_eq_zero_of_le A)
    simpa [h0] using this
  have hfix : 1 + A.edgeMatrix * (1 + A.edgeMatrix) = 1 + A.edgeMatrix := by
    rw [Matrix.mul_add, Matrix.mul_one, ← sq, hpow, add_zero]
  rw [polynomial, ← eq_pathSum_of_eq_one_add_mul A hfix, Matrix.add_apply]
  have hne : (0 : Fin (A.inner + 2)) ≠ Fin.last (A.inner + 1) := by
    intro h
    have := congrArg Fin.val h
    simp [h0] at this
  rw [Matrix.one_apply_ne hne, zero_add, edgeMatrix, Matrix.of_apply]

theorem polynomial_ofConst [Fintype X] (c : R) :
    (ofConst (X := X) c).polynomial = algebraMap R (FreeAlgebra R X) c := by
  rw [polynomial_of_inner_zero _ rfl, edge]
  have hc : (ofConst (X := X) c).constWeight 0 (Fin.last ((ofConst (X := X) c).inner + 1)) = c :=
    rfl
  have hv : ∀ x : X, (ofConst (X := X) c).varWeight x 0
      (Fin.last ((ofConst (X := X) c).inner + 1)) = 0 := fun _ => rfl
  simp [hc, hv]

/-- Two-vertex general ABP computing the variable `x`. -/
@[expose] def ofVar [DecidableEq X] (x : X) : GeneralNoncommABP R X where
  inner := 0
  constWeight := 0
  varWeight y := Matrix.of fun i j => if y = x ∧ i = 0 ∧ j = 1 then 1 else 0
  constWeight_eq_zero _ _ _ := rfl
  varWeight_eq_zero _ i j hji := by fin_cases i <;> fin_cases j <;> simp_all

theorem polynomial_ofVar [Fintype X] [DecidableEq X] (x : X) :
    (ofVar (R := R) x).polynomial = ι R x := by
  rw [polynomial_of_inner_zero _ rfl, edge]
  have hc : (ofVar (R := R) x).constWeight 0 (Fin.last ((ofVar (R := R) x).inner + 1)) = 0 := rfl
  have hv : ∀ y : X, (ofVar (R := R) x).varWeight y 0
      (Fin.last ((ofVar (R := R) x).inner + 1)) = if y = x then 1 else 0 := fun y => by
    change (if y = x ∧ (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then (1 : R) else 0) = _
    simp
  simp [hc, hv]

/-- Scale a `GeneralNoncommABP` by a scalar `c` on outgoing edges from source `0`. -/
@[expose] def smul (A : GeneralNoncommABP R X) (c : R) : GeneralNoncommABP R X where
  inner := A.inner
  constWeight := Matrix.of fun i j => if i = 0 then c * A.constWeight i j else A.constWeight i j
  varWeight x := Matrix.of fun i j => if i = 0 then c * A.varWeight x i j else A.varWeight x i j
  constWeight_eq_zero i j hji := by simp [A.constWeight_eq_zero i j hji]
  varWeight_eq_zero x i j hji := by simp [A.varWeight_eq_zero x i j hji]

private theorem edgeMatrix_smul [Fintype X] (A : GeneralNoncommABP R X) (c : R)
    (i j : Fin ((A.smul c).inner + 2)) :
    (A.smul c).edgeMatrix i j =
      if i = 0 then c • A.edgeMatrix ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      else A.edgeMatrix ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ := by
  rw [edgeMatrix, Matrix.of_apply, edge, edgeMatrix, Matrix.of_apply, edge]
  change (algebraMap R (FreeAlgebra R X)
    (if (⟨i.val, i.isLt⟩ : Fin (A.inner + 2)) = 0 then
      c * A.constWeight ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      else A.constWeight ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩) +
    ∑ x : X, (if (⟨i.val, i.isLt⟩ : Fin (A.inner + 2)) = 0 then
      c * A.varWeight x ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      else A.varWeight x ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩) • ι R x) = _
  have h0 : ((⟨i.val, i.isLt⟩ : Fin (A.inner + 2)) = 0) ↔ i = 0 :=
    ⟨fun h => Fin.ext (congrArg Fin.val h), fun h => Fin.ext (congrArg Fin.val h)⟩
  simp only [h0]
  split_ifs with hi
  · rw [map_mul, Algebra.smul_def, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_smul, Algebra.smul_def]
  · rfl

theorem polynomial_smul [Fintype X] (A : GeneralNoncommABP R X) (c : R) :
    (A.smul c).polynomial = c • A.polynomial := by
  let S : Matrix (Fin ((A.smul c).inner + 2)) (Fin ((A.smul c).inner + 2)) (FreeAlgebra R X) :=
    Matrix.of fun i j =>
      if i = 0 ∧ j ≠ 0 then c • A.pathSum ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
      else A.pathSum ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  have hfix : 1 + (A.smul c).edgeMatrix * S = S := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply]
    have hA : (1 : Matrix (Fin ((A.smul c).inner + 2)) (Fin ((A.smul c).inner + 2))
        (FreeAlgebra R X)) i j +
        ∑ k : Fin ((A.smul c).inner + 2),
          A.edgeMatrix ⟨i.val, i.isLt⟩ ⟨k.val, k.isLt⟩ *
            A.pathSum ⟨k.val, k.isLt⟩ ⟨j.val, j.isLt⟩ =
        A.pathSum ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ := by
      have h := congrFun (congrFun (one_add_edgeMatrix_mul_pathSum A) ⟨i.val, i.isLt⟩)
        ⟨j.val, j.isLt⟩
      rw [Matrix.add_apply, Matrix.mul_apply] at h
      exact h
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0
        have hsum : ∑ k : Fin ((A.smul c).inner + 2), (A.smul c).edgeMatrix 0 k * S k 0 = 0 :=
          Finset.sum_eq_zero fun k _ => by
            by_cases hk0 : k = 0
            · subst hk0
              rw [edgeMatrix_eq_zero_of_le _ 0 0 le_rfl, zero_mul]
            · have hk_pos : (0 : Fin (A.inner + 2)) < ⟨k.val, k.isLt⟩ :=
                Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h => hk0 (Fin.ext h))
              have hS : S k 0 = 0 := by
                dsimp only [S, Matrix.of_apply]
                simp only [hk0, false_and, ↓reduceIte]
                exact pathSum_eq_zero_of_lt A hk_pos
              rw [hS, mul_zero]
        rw [Matrix.one_apply_eq, hsum, add_zero]
        simp [S, pathSum_diag]
      · rw [Matrix.one_apply_ne (Ne.symm hj0), zero_add] at hA ⊢
        have hsum : ∑ k : Fin ((A.smul c).inner + 2), (A.smul c).edgeMatrix 0 k * S k j =
            c • ∑ k : Fin ((A.smul c).inner + 2),
              A.edgeMatrix ⟨(0 : Fin ((A.smul c).inner + 2)).val, (0 : Fin _).isLt⟩
                ⟨k.val, k.isLt⟩ * A.pathSum ⟨k.val, k.isLt⟩ ⟨j.val, j.isLt⟩ := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk0 : k = 0
          · subst hk0
            rw [edgeMatrix_eq_zero_of_le _ 0 0 le_rfl,
              edgeMatrix_eq_zero_of_le A _ _ le_rfl, zero_mul, zero_mul, smul_zero]
          · rw [edgeMatrix_smul A c 0 k]
            simp only [↓reduceIte, smul_mul_assoc, S, Matrix.of_apply, hk0, false_and]
        rw [hsum, hA]
        simp [S, hj0]
    · have hsum : ∑ k : Fin ((A.smul c).inner + 2), (A.smul c).edgeMatrix i k * S k j =
          ∑ k : Fin ((A.smul c).inner + 2),
            A.edgeMatrix ⟨i.val, i.isLt⟩ ⟨k.val, k.isLt⟩ *
              A.pathSum ⟨k.val, k.isLt⟩ ⟨j.val, j.isLt⟩ :=
        Finset.sum_congr rfl fun k _ => by
          rw [edgeMatrix_smul A c i k]
          simp only [hi0, ↓reduceIte]
          by_cases hk0 : k = 0
          · subst hk0
            have h0 : A.edgeMatrix ⟨i.val, i.isLt⟩
                ⟨(0 : Fin ((A.smul c).inner + 2)).val, (0 : Fin _).isLt⟩ = 0 :=
              edgeMatrix_eq_zero_of_le A ⟨i.val, i.isLt⟩ 0 (Fin.zero_le _)
            rw [h0, zero_mul, zero_mul]
          · simp [S, hk0]
      rw [hsum, hA]
      simp [S, hi0]
  rw [polynomial, ← eq_pathSum_of_eq_one_add_mul (A.smul c) hfix]
  simp only [S, polynomial, Matrix.of_apply]
  rfl

/-- Direct-sum addition `A + B` of two `GeneralNoncommABP`s sharing the same source and sink. -/
@[expose] def add (A B : GeneralNoncommABP R X) : GeneralNoncommABP R X where
  inner := A.inner + B.inner
  constWeight := Matrix.of fun i j =>
    if i.val = 0 then
      if hj1 : j.val ≤ A.inner then A.constWeight 0 ⟨j.val, by omega⟩
      else if j.val ≤ A.inner + B.inner then
        B.constWeight 0 ⟨j.val - A.inner, by omega⟩
      else A.constWeight 0 (Fin.last (A.inner + 1)) + B.constWeight 0 (Fin.last (B.inner + 1))
    else if hi1 : i.val ≤ A.inner then
      if hj1 : j.val ≤ A.inner then A.constWeight ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      else if j.val ≤ A.inner + B.inner then 0
      else A.constWeight ⟨i.val, by omega⟩ (Fin.last (A.inner + 1))
    else if i.val ≤ A.inner + B.inner then
      if j.val ≤ A.inner then 0
      else if j.val ≤ A.inner + B.inner then
        B.constWeight ⟨i.val - A.inner, by omega⟩ ⟨j.val - A.inner, by omega⟩
      else B.constWeight ⟨i.val - A.inner, by omega⟩ (Fin.last (B.inner + 1))
    else 0
  varWeight x := Matrix.of fun i j =>
    if i.val = 0 then
      if hj1 : j.val ≤ A.inner then A.varWeight x 0 ⟨j.val, by omega⟩
      else if j.val ≤ A.inner + B.inner then
        B.varWeight x 0 ⟨j.val - A.inner, by omega⟩
      else A.varWeight x 0 (Fin.last (A.inner + 1)) + B.varWeight x 0 (Fin.last (B.inner + 1))
    else if hi1 : i.val ≤ A.inner then
      if hj1 : j.val ≤ A.inner then A.varWeight x ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      else if j.val ≤ A.inner + B.inner then 0
      else A.varWeight x ⟨i.val, by omega⟩ (Fin.last (A.inner + 1))
    else if i.val ≤ A.inner + B.inner then
      if j.val ≤ A.inner then 0
      else if j.val ≤ A.inner + B.inner then
        B.varWeight x ⟨i.val - A.inner, by omega⟩ ⟨j.val - A.inner, by omega⟩
      else B.varWeight x ⟨i.val - A.inner, by omega⟩ (Fin.last (B.inner + 1))
    else 0
  constWeight_eq_zero i j hji := by
    have hji' : j.val ≤ i.val := hji
    dsimp only [Matrix.of_apply]
    split_ifs with hi0 hj1 hj2 hi1 hj1' hj2' hi2 hj1'' hj2''
    · exact A.constWeight_eq_zero 0 ⟨j.val, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
    · omega
    · omega
    · exact A.constWeight_eq_zero ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
    · rfl
    · omega
    · rfl
    · exact B.constWeight_eq_zero ⟨i.val - A.inner, by omega⟩ ⟨j.val - A.inner, by omega⟩
        (Fin.mk_le_mk.mpr (by omega))
    · omega
    · rfl
  varWeight_eq_zero x i j hji := by
    have hji' : j.val ≤ i.val := hji
    dsimp only [Matrix.of_apply]
    split_ifs with hi0 hj1 hj2 hi1 hj1' hj2' hi2 hj1'' hj2''
    · exact A.varWeight_eq_zero x 0 ⟨j.val, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
    · omega
    · omega
    · exact A.varWeight_eq_zero x ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        (Fin.mk_le_mk.mpr (by omega))
    · rfl
    · omega
    · rfl
    · exact B.varWeight_eq_zero x ⟨i.val - A.inner, by omega⟩ ⟨j.val - A.inner, by omega⟩
        (Fin.mk_le_mk.mpr (by omega))
    · omega
    · rfl

private theorem sum_fin_add_split {M : Type*} [AddCommMonoid M] {N : ℕ} (n1 n2 : ℕ)
    (hN : N = n1 + n2) (f : Fin (N + 2) → M) :
    ∑ k : Fin (N + 2), f k =
      f 0 + (∑ k : Fin n1, f ⟨k.val + 1, by omega⟩) +
        (∑ k : Fin n2, f ⟨k.val + n1 + 1, by omega⟩) + f (Fin.last (N + 1)) := by
  subst hN
  have h1 : ∀ m (g : Fin (m + 1) → M), ∑ k : Fin (m + 1), g k =
      (∑ k : Fin m, g ⟨k.val, by omega⟩) + g (Fin.last m) := fun m g => Fin.sum_univ_castSucc g
  rw [h1 (n1 + n2 + 1) f]
  congr 1
  let e : Fin (n1 + n2 + 1) ≃ Fin ((1 + n1) + n2) := finCongr (by omega)
  rw [Fintype.sum_equiv e (fun x => f ⟨x.val, by omega⟩) (fun x => f ⟨x.val, by omega⟩)
    (fun _ => rfl)]
  rw [Fin.sum_univ_add]
  congr 1
  · rw [Fin.sum_univ_add]
    congr 1
    · rw [Fin.sum_univ_one]
      rfl
    · refine Finset.sum_congr rfl fun k _ => congrArg f (Fin.ext (Nat.add_comm _ _))
  · refine Finset.sum_congr rfl fun k _ =>
      congrArg f (Fin.ext (show 1 + n1 + k.val = k.val + n1 + 1 by omega))

private theorem sum_fin_inner_split {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Fin (n + 2) → M) :
    ∑ k : Fin (n + 2), f k =
      f 0 + (∑ k : Fin n, f ⟨k.val + 1, by omega⟩) + f (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, add_assoc]
  rfl

private theorem matrix_one_apply_congr {S : Type*} [Zero S] [One S] {n m : ℕ}
    {i j : Fin n} {i' j' : Fin m} (h : i.val = j.val ↔ i'.val = j'.val) :
    (1 : Matrix (Fin n) (Fin n) S) i j = (1 : Matrix (Fin m) (Fin m) S) i' j' := by
  by_cases hij : i = j
  · rw [hij, Fin.ext (h.mp (congrArg Fin.val hij)), Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hij,
      Matrix.one_apply_ne fun h' => hij (Fin.ext (h.mpr (congrArg Fin.val h')))]

private theorem pathSum_inner_eq [Fintype X] (A : GeneralNoncommABP R X)
    (i j : Fin (A.inner + 2)) (hj : j.val ≤ A.inner) :
    (1 : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X)) i j +
      ∑ k : Fin A.inner, A.edgeMatrix i ⟨k.val + 1, by omega⟩ *
        A.pathSum ⟨k.val + 1, by omega⟩ j = A.pathSum i j := by
  have h := congrFun (congrFun (one_add_edgeMatrix_mul_pathSum A) i) j
  rw [Matrix.add_apply, Matrix.mul_apply, sum_fin_inner_split A.inner,
    edgeMatrix_eq_zero_of_le A i 0 (Fin.zero_le i), zero_mul, zero_add,
    pathSum_eq_zero_of_lt A (Fin.lt_def.mpr (show j.val < A.inner + 1 by omega) :
      j < Fin.last (A.inner + 1)), mul_zero, add_zero] at h
  exact h

private theorem pathSum_last_eq [Fintype X] (A : GeneralNoncommABP R X)
    (i : Fin (A.inner + 2)) (hi : i.val ≤ A.inner) :
    (∑ k : Fin A.inner, A.edgeMatrix i ⟨k.val + 1, by omega⟩ *
        A.pathSum ⟨k.val + 1, by omega⟩ (Fin.last (A.inner + 1))) +
      A.edgeMatrix i (Fin.last (A.inner + 1)) = A.pathSum i (Fin.last (A.inner + 1)) := by
  have h := congrFun (congrFun (one_add_edgeMatrix_mul_pathSum A) i) (Fin.last (A.inner + 1))
  rw [Matrix.add_apply,
    Matrix.one_apply_ne (fun he => Nat.ne_of_lt (by omega : i.val < A.inner + 1)
      (congrArg Fin.val he)),
    zero_add, Matrix.mul_apply, sum_fin_inner_split A.inner,
    edgeMatrix_eq_zero_of_le A i 0 (Fin.zero_le i), zero_mul, zero_add,
    pathSum_diag A (Fin.last (A.inner + 1)), mul_one] at h
  exact h

private theorem pathSum_succ_eq [Fintype X] (A : GeneralNoncommABP R X)
    (i j : Fin (A.inner + 2)) :
    (1 : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X)) i j +
      ∑ k : Fin (A.inner + 1), A.edgeMatrix i ⟨k.val + 1, by omega⟩ *
        A.pathSum ⟨k.val + 1, by omega⟩ j = A.pathSum i j := by
  have h := congrFun (congrFun (one_add_edgeMatrix_mul_pathSum A) i) j
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ,
    edgeMatrix_eq_zero_of_le A i 0 (Fin.zero_le i), zero_mul, zero_add] at h
  simpa [Fin.succ] using h

private noncomputable def addPathSum [Fintype X] (A B : GeneralNoncommABP R X) :
    Matrix (Fin ((A.add B).inner + 2)) (Fin ((A.add B).inner + 2)) (FreeAlgebra R X) :=
  let n1 := A.inner
  let n2 := B.inner
  Matrix.of fun i j =>
    if i.val = 0 then
      if j.val = 0 then 1
      else if hj1 : j.val ≤ n1 then A.pathSum 0 ⟨j.val, by omega⟩
      else if hj2 : j.val ≤ n1 + n2 then B.pathSum 0 ⟨j.val - n1, by omega⟩
      else A.polynomial + B.polynomial
    else if hi1 : i.val ≤ n1 then
      if hj1 : j.val ≤ n1 then A.pathSum ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      else if j.val ≤ n1 + n2 then 0
      else A.pathSum ⟨i.val, by omega⟩ (Fin.last (n1 + 1))
    else if hi2 : i.val ≤ n1 + n2 then
      if hj1 : j.val ≤ n1 then 0
      else if hj2 : j.val ≤ n1 + n2 then
        B.pathSum ⟨i.val - n1, by omega⟩ ⟨j.val - n1, by omega⟩
      else B.pathSum ⟨i.val - n1, by omega⟩ (Fin.last (n2 + 1))
    else if i = j then 1 else 0

private def addBlockEntry {M : Type*} [Zero M] [Add M] {n1 n2 : ℕ}
    (W₁ : Matrix (Fin (n1 + 2)) (Fin (n1 + 2)) M)
    (W₂ : Matrix (Fin (n2 + 2)) (Fin (n2 + 2)) M)
    (i j : Fin (n1 + n2 + 2)) : M :=
  if i.val = 0 then
    if hj1 : j.val ≤ n1 then W₁ 0 ⟨j.val, by omega⟩
    else if j.val ≤ n1 + n2 then W₂ 0 ⟨j.val - n1, by omega⟩
    else W₁ 0 (Fin.last (n1 + 1)) + W₂ 0 (Fin.last (n2 + 1))
  else if hi1 : i.val ≤ n1 then
    if hj1 : j.val ≤ n1 then W₁ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    else if j.val ≤ n1 + n2 then 0
    else W₁ ⟨i.val, by omega⟩ (Fin.last (n1 + 1))
  else if i.val ≤ n1 + n2 then
    if j.val ≤ n1 then 0
    else if j.val ≤ n1 + n2 then W₂ ⟨i.val - n1, by omega⟩ ⟨j.val - n1, by omega⟩
    else W₂ ⟨i.val - n1, by omega⟩ (Fin.last (n2 + 1))
  else 0

private theorem edgeMatrix_add [Fintype X] (A B : GeneralNoncommABP R X)
    (i j : Fin ((A.add B).inner + 2)) :
    (A.add B).edgeMatrix i j =
      if i.val = 0 then
        if hj1 : j.val ≤ A.inner then A.edgeMatrix 0 ⟨j.val, by omega⟩
        else if hj2 : j.val ≤ A.inner + B.inner then B.edgeMatrix 0 ⟨j.val - A.inner, by omega⟩
        else A.edgeMatrix 0 (Fin.last (A.inner + 1)) + B.edgeMatrix 0 (Fin.last (B.inner + 1))
      else if hi1 : i.val ≤ A.inner then
        if hj1 : j.val ≤ A.inner then A.edgeMatrix ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        else if j.val ≤ A.inner + B.inner then 0
        else A.edgeMatrix ⟨i.val, by omega⟩ (Fin.last (A.inner + 1))
      else if hi2 : i.val ≤ A.inner + B.inner then
        if hj1 : j.val ≤ A.inner then 0
        else if hj2 : j.val ≤ A.inner + B.inner then
          B.edgeMatrix ⟨i.val - A.inner, by omega⟩ ⟨j.val - A.inner, by omega⟩
        else B.edgeMatrix ⟨i.val - A.inner, by omega⟩ (Fin.last (B.inner + 1))
      else 0 := by
  have hc : (A.add B).constWeight i j = addBlockEntry A.constWeight B.constWeight i j := rfl
  have hv : ∀ x : X, (A.add B).varWeight x i j =
      addBlockEntry (A.varWeight x) (B.varWeight x) i j := fun _ => rfl
  rw [edgeMatrix, Matrix.of_apply, edge, hc]
  simp_rw [hv]
  dsimp only [addBlockEntry]
  split_ifs <;> simp [edgeMatrix, edge, map_add, add_smul, Finset.sum_add_distrib, add_assoc,
    add_left_comm]

private theorem addPathSum_last_eq_zero [Fintype X] (A B : GeneralNoncommABP R X)
    {j : Fin ((A.add B).inner + 2)} (hj : j.val ≤ A.inner + B.inner) :
    addPathSum A B (Fin.last ((A.add B).inner + 1)) j = 0 := by
  have hne : (Fin.last ((A.add B).inner + 1) : Fin ((A.add B).inner + 2)) ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [add] at this
    omega
  have hval : (Fin.last ((A.add B).inner + 1)).val = A.inner + B.inner + 1 := rfl
  dsimp only [addPathSum, Matrix.of_apply]
  simp only [hval, show A.inner + B.inner + 1 ≠ 0 by omega,
    show ¬ A.inner + B.inner + 1 ≤ A.inner by omega,
    show ¬ A.inner + B.inner + 1 ≤ A.inner + B.inner by omega, ↓reduceIte, ↓reduceDIte, hne]

private theorem addPathSum_last_last [Fintype X] (A B : GeneralNoncommABP R X) :
    addPathSum A B (Fin.last ((A.add B).inner + 1)) (Fin.last ((A.add B).inner + 1)) = 1 := by
  dsimp only [addPathSum, Matrix.of_apply]
  simp [add]

private theorem addPathSum_fixpoint_src_le [Fintype X] (A B : GeneralNoncommABP R X)
    (j : Fin ((A.add B).inner + 2)) (hj0 : j.val ≠ 0) (hj2 : j.val ≤ A.inner + B.inner) :
    (1 + (A.add B).edgeMatrix * addPathSum A B) 0 j = addPathSum A B 0 j := by
  let n1 := A.inner
  let n2 := B.inner
  have hinner : (A.add B).inner = n1 + n2 := rfl
  have hjne : j ≠ 0 := fun h => hj0 (congrArg Fin.val h)
  rw [Matrix.add_apply, Matrix.mul_apply, sum_fin_add_split n1 n2 hinner,
    edgeMatrix_eq_zero_of_le _ 0 0 le_rfl, zero_mul, zero_add,
    Matrix.one_apply_ne hjne.symm, zero_add,
    addPathSum_last_eq_zero A B hj2, mul_zero, add_zero]
  by_cases hj1 : j.val ≤ n1
  · have hA := pathSum_inner_eq A 0 ⟨j.val, by omega⟩ hj1
    rw [Matrix.one_apply_ne (fun h => hj0 (congrArg Fin.val h).symm), zero_add] at hA
    have h1 : ∑ k : Fin n1, (A.add B).edgeMatrix 0 ⟨k.val + 1, by omega⟩ *
        addPathSum A B ⟨k.val + 1, by omega⟩ j =
        ∑ k : Fin n1, A.edgeMatrix 0 ⟨k.val + 1, by omega⟩ *
          A.pathSum ⟨k.val + 1, by omega⟩ ⟨j.val, by omega⟩ :=
      Finset.sum_congr rfl fun k _ => by
        rw [edgeMatrix_add]
        dsimp only [addPathSum, Matrix.of_apply]
        simp [n1, show k.val + 1 ≤ n1 by omega, hj1]
    have h2 : ∑ k : Fin n2, (A.add B).edgeMatrix 0 ⟨k.val + n1 + 1, by omega⟩ *
        addPathSum A B ⟨k.val + n1 + 1, by omega⟩ j = 0 :=
      Finset.sum_eq_zero fun k _ => by
        dsimp only [addPathSum, Matrix.of_apply]
        simp [n1, n2, show ¬ k.val + n1 + 1 ≤ n1 by omega,
          show k.val + n1 + 1 ≤ n1 + n2 by omega, hj1]
    rw [h1, h2, add_zero, hA]
    dsimp only [addPathSum, Matrix.of_apply]
    simp [n1, hj0, hj1]
  · have hB := pathSum_inner_eq B 0 ⟨j.val - n1, by omega⟩ (show j.val - n1 ≤ B.inner by omega)
    rw [Matrix.one_apply_ne (fun h => Nat.ne_of_lt (by omega : 0 < j.val - n1)
      (congrArg Fin.val h)), zero_add] at hB
    have h1 : ∑ k : Fin n1, (A.add B).edgeMatrix 0 ⟨k.val + 1, by omega⟩ *
        addPathSum A B ⟨k.val + 1, by omega⟩ j = 0 :=
      Finset.sum_eq_zero fun k _ => by
        dsimp only [addPathSum, Matrix.of_apply]
        simp [n1, show k.val + 1 ≤ n1 by omega, hj1, hj2]
    have h2 : ∑ k : Fin n2, (A.add B).edgeMatrix 0 ⟨k.val + n1 + 1, by omega⟩ *
        addPathSum A B ⟨k.val + n1 + 1, by omega⟩ j =
        ∑ k : Fin n2, B.edgeMatrix 0 ⟨k.val + 1, by omega⟩ *
          B.pathSum ⟨k.val + 1, by omega⟩ ⟨j.val - n1, by omega⟩ :=
      Finset.sum_congr rfl fun k _ => by
        rw [edgeMatrix_add]
        dsimp only [addPathSum, Matrix.of_apply]
        have hsub : k.val + n1 + 1 - n1 = k.val + 1 := by omega
        simp [n1, n2, show ¬ k.val + n1 + 1 ≤ n1 by omega,
          show k.val + n1 + 1 ≤ n1 + n2 by omega, hj1, hj2, hsub]
    rw [h1, h2, zero_add, hB]
    dsimp only [addPathSum, Matrix.of_apply]
    simp [n1, hj0, hj1, hj2]

private theorem addPathSum_fixpoint_src [Fintype X] (A B : GeneralNoncommABP R X)
    (j : Fin ((A.add B).inner + 2)) :
    (1 + (A.add B).edgeMatrix * addPathSum A B) 0 j = addPathSum A B 0 j := by
  let n1 := A.inner
  let n2 := B.inner
  have hinner : (A.add B).inner = n1 + n2 := rfl
  by_cases hj0 : j.val = 0
  · obtain rfl : j = 0 := Fin.ext hj0
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, sum_fin_add_split n1 n2 hinner,
      edgeMatrix_eq_zero_of_le _ 0 0 le_rfl, zero_mul, zero_add,
      addPathSum_last_eq_zero A B (Nat.zero_le _), mul_zero, add_zero]
    have h1 : ∑ k : Fin n1, (A.add B).edgeMatrix 0 ⟨k.val + 1, by omega⟩ *
        addPathSum A B ⟨k.val + 1, by omega⟩ 0 = 0 :=
      Finset.sum_eq_zero fun k _ => by
        dsimp only [addPathSum, Matrix.of_apply]
        simp [show k.val + 1 ≤ A.inner by omega,
          pathSum_eq_zero_of_lt A (Fin.lt_def.mpr
            (show (0 : Fin (n1 + 2)).val < (⟨k.val + 1, by omega⟩ : Fin (n1 + 2)).val from
              Nat.succ_pos k.val))]
    have h2 : ∑ k : Fin n2, (A.add B).edgeMatrix 0 ⟨k.val + n1 + 1, by omega⟩ *
        addPathSum A B ⟨k.val + n1 + 1, by omega⟩ 0 = 0 :=
      Finset.sum_eq_zero fun k _ => by
        dsimp only [addPathSum, Matrix.of_apply]
        simp [n1, n2, show ¬ k.val + n1 + 1 ≤ n1 by omega,
          show k.val + n1 + 1 ≤ n1 + n2 by omega]
    rw [h1, h2, add_zero, add_zero]
    dsimp only [addPathSum, Matrix.of_apply]
    simp
  · by_cases hj2 : j.val ≤ n1 + n2
    · exact addPathSum_fixpoint_src_le A B j hj0 hj2
    · obtain rfl : j = Fin.last ((A.add B).inner + 1) :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.not_le.mp hj2))
      rw [Matrix.add_apply, Matrix.one_apply_ne (fun h => hj0 (congrArg Fin.val h).symm), zero_add,
        Matrix.mul_apply, sum_fin_add_split n1 n2 hinner,
        edgeMatrix_eq_zero_of_le _ 0 0 le_rfl, zero_mul, zero_add]
      have h1 : ∑ k : Fin n1, (A.add B).edgeMatrix 0 ⟨k.val + 1, by omega⟩ *
          addPathSum A B ⟨k.val + 1, by omega⟩ (Fin.last ((A.add B).inner + 1)) =
          ∑ k : Fin n1, A.edgeMatrix 0 ⟨k.val + 1, by omega⟩ *
            A.pathSum ⟨k.val + 1, by omega⟩ (Fin.last (n1 + 1)) :=
        Finset.sum_congr rfl fun k _ => by
          rw [edgeMatrix_add]
          dsimp only [addPathSum, Matrix.of_apply]
          simp [add, n1, n2, show k.val + 1 ≤ n1 by omega,
            show ¬ n1 + n2 + 1 ≤ n1 by omega, show ¬ n1 + n2 + 1 ≤ n1 + n2 by omega]
      have h2 : ∑ k : Fin n2, (A.add B).edgeMatrix 0 ⟨k.val + n1 + 1, by omega⟩ *
          addPathSum A B ⟨k.val + n1 + 1, by omega⟩ (Fin.last ((A.add B).inner + 1)) =
          ∑ k : Fin n2, B.edgeMatrix 0 ⟨k.val + 1, by omega⟩ *
            B.pathSum ⟨k.val + 1, by omega⟩ (Fin.last (n2 + 1)) :=
        Finset.sum_congr rfl fun k _ => by
          rw [edgeMatrix_add]
          dsimp only [addPathSum, Matrix.of_apply]
          have hsub : k.val + n1 + 1 - n1 = k.val + 1 := by omega
          simp [add, n1, n2, show ¬ k.val + n1 + 1 ≤ n1 by omega,
            show k.val + n1 + 1 ≤ n1 + n2 by omega,
            show ¬ n1 + n2 + 1 ≤ n1 by omega, show ¬ n1 + n2 + 1 ≤ n1 + n2 by omega, hsub]
      have h3E : (A.add B).edgeMatrix 0 (Fin.last ((A.add B).inner + 1)) =
          A.edgeMatrix 0 (Fin.last (n1 + 1)) + B.edgeMatrix 0 (Fin.last (n2 + 1)) := by
        rw [edgeMatrix_add]
        simp [add, n1, n2, show ¬ n1 + n2 + 1 ≤ n1 by omega,
          show ¬ n1 + n2 + 1 ≤ n1 + n2 by omega]
      rw [h1, h2, h3E, addPathSum_last_last, mul_one]
      dsimp only [addPathSum, Matrix.of_apply]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_last, add, n1, n2,
        show n1 + n2 + 1 ≠ 0 by omega, show ¬ n1 + n2 + 1 ≤ n1 by omega,
        show ¬ n1 + n2 + 1 ≤ n1 + n2 by omega, ↓reduceDIte, polynomial]
      rw [← pathSum_last_eq A 0 (Nat.zero_le _), ← pathSum_last_eq B 0 (Nat.zero_le _)]
      abel

private theorem addPathSum_fixpoint_left [Fintype X] (A B : GeneralNoncommABP R X)
    (i j : Fin ((A.add B).inner + 2)) (hi0 : i.val ≠ 0) (hi1 : i.val ≤ A.inner) :
    (1 + (A.add B).edgeMatrix * addPathSum A B) i j = addPathSum A B i j := by
  let n1 := A.inner
  let n2 := B.inner
  have hinner : (A.add B).inner = n1 + n2 := rfl
  rw [Matrix.add_apply, Matrix.mul_apply, sum_fin_add_split n1 n2 hinner,
    edgeMatrix_eq_zero_of_le _ i 0 (Fin.zero_le i), zero_mul, zero_add]
  have h2 : ∑ k : Fin n2, (A.add B).edgeMatrix i ⟨k.val + n1 + 1, by omega⟩ *
      addPathSum A B ⟨k.val + n1 + 1, by omega⟩ j = 0 :=
    Finset.sum_eq_zero fun k _ => by
      rw [edgeMatrix_add]
      simp [n1, n2, hi0, hi1, show ¬ k.val + n1 + 1 ≤ n1 by omega,
        show k.val + n1 + 1 ≤ n1 + n2 by omega]
  rw [h2, add_zero]
  by_cases hj1 : j.val ≤ n1
  · have h1 : ∑ k : Fin n1, (A.add B).edgeMatrix i ⟨k.val + 1, by omega⟩ *
        addPathSum A B ⟨k.val + 1, by omega⟩ j =
        ∑ k : Fin n1, A.edgeMatrix ⟨i.val, by omega⟩ ⟨k.val + 1, by omega⟩ *
          A.pathSum ⟨k.val + 1, by omega⟩ ⟨j.val, by omega⟩ :=
      Finset.sum_congr rfl fun k _ => by
        rw [edgeMatrix_add]
        dsimp only [addPathSum, Matrix.of_apply]
        simp [n1, hi0, hi1, show k.val + 1 ≤ n1 by omega, hj1]
    rw [matrix_one_apply_congr (n := (A.add B).inner + 2) (m := n1 + 2)
        (i := i) (j := j) (i' := ⟨i.val, by omega⟩) (j' := ⟨j.val, by omega⟩) Iff.rfl,
      h1, addPathSum_last_eq_zero A B (by omega),
      mul_zero, add_zero, pathSum_inner_eq A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hj1]
    dsimp only [addPathSum, Matrix.of_apply]
    simp [n1, hi0, hi1, hj1]
  · by_cases hj2 : j.val ≤ n1 + n2
    · have hij : i ≠ j := fun h => hj1 (h ▸ hi1)
      have h1 : ∑ k : Fin n1, (A.add B).edgeMatrix i ⟨k.val + 1, by omega⟩ *
          addPathSum A B ⟨k.val + 1, by omega⟩ j = 0 :=
        Finset.sum_eq_zero fun k _ => by
          dsimp only [addPathSum, Matrix.of_apply]
          simp [n1, n2, show k.val + 1 ≤ n1 by omega, hj1, hj2]
      rw [Matrix.one_apply_ne hij, h1, addPathSum_last_eq_zero A B hj2, mul_zero, add_zero,
        add_zero]
      dsimp only [addPathSum, Matrix.of_apply]
      simp [n1, n2, hi0, hi1, hj1, hj2]
    · obtain rfl : j = Fin.last ((A.add B).inner + 1) :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.not_le.mp hj2))
      have h1 : ∑ k : Fin n1, (A.add B).edgeMatrix i ⟨k.val + 1, by omega⟩ *
          addPathSum A B ⟨k.val + 1, by omega⟩ (Fin.last ((A.add B).inner + 1)) =
          ∑ k : Fin n1, A.edgeMatrix ⟨i.val, by omega⟩ ⟨k.val + 1, by omega⟩ *
            A.pathSum ⟨k.val + 1, by omega⟩ (Fin.last (n1 + 1)) :=
        Finset.sum_congr rfl fun k _ => by
          rw [edgeMatrix_add]
          dsimp only [addPathSum, Matrix.of_apply]
          simp [add, n1, n2, hi0, hi1, show k.val + 1 ≤ n1 by omega,
            show ¬ n1 + n2 + 1 ≤ n1 by omega, show ¬ n1 + n2 + 1 ≤ n1 + n2 by omega]
      have h3E : (A.add B).edgeMatrix i (Fin.last ((A.add B).inner + 1)) =
          A.edgeMatrix ⟨i.val, by omega⟩ (Fin.last (n1 + 1)) := by
        rw [edgeMatrix_add]
        simp [add, n1, n2, hi0, hi1, show ¬ n1 + n2 + 1 ≤ n1 by omega,
          show ¬ n1 + n2 + 1 ≤ n1 + n2 by omega]
      rw [Matrix.one_apply_ne (fun h => Nat.ne_of_lt (by omega : i.val < n1 + n2 + 1)
          (congrArg Fin.val h)), zero_add, h1, h3E, addPathSum_last_last, mul_one,
        pathSum_last_eq A ⟨i.val, by omega⟩ hi1]
      dsimp only [addPathSum, Matrix.of_apply]
      simp [add, n1, n2, hi0, hi1, show ¬ n1 + n2 + 1 ≤ n1 by omega,
        show ¬ n1 + n2 + 1 ≤ n1 + n2 by omega]

private theorem addPathSum_fixpoint_right [Fintype X] (A B : GeneralNoncommABP R X)
    (i j : Fin ((A.add B).inner + 2)) (hi0 : i.val ≠ 0) (hi1 : ¬ i.val ≤ A.inner)
    (hi2 : i.val ≤ A.inner + B.inner) :
    (1 + (A.add B).edgeMatrix * addPathSum A B) i j = addPathSum A B i j := by
  let n1 := A.inner
  let n2 := B.inner
  have hinner : (A.add B).inner = n1 + n2 := rfl
  rw [Matrix.add_apply, Matrix.mul_apply, sum_fin_add_split n1 n2 hinner,
    edgeMatrix_eq_zero_of_le _ i 0 (Fin.zero_le i), zero_mul, zero_add]
  have h1 : ∑ k : Fin n1, (A.add B).edgeMatrix i ⟨k.val + 1, by omega⟩ *
      addPathSum A B ⟨k.val + 1, by omega⟩ j = 0 :=
    Finset.sum_eq_zero fun k _ => by
      rw [edgeMatrix_add]
      simp [n1, hi0, hi1, hi2, show k.val + 1 ≤ n1 by omega]
  rw [h1, zero_add]
  by_cases hj1 : j.val ≤ n1
  · have hij : i ≠ j := fun h => hi1 (h ▸ hj1)
    have h2 : ∑ k : Fin n2, (A.add B).edgeMatrix i ⟨k.val + n1 + 1, by omega⟩ *
        addPathSum A B ⟨k.val + n1 + 1, by omega⟩ j = 0 :=
      Finset.sum_eq_zero fun k _ => by
        dsimp only [addPathSum, Matrix.of_apply]
        simp [n1, n2, show ¬ k.val + n1 + 1 ≤ n1 by omega,
          show k.val + n1 + 1 ≤ n1 + n2 by omega, hj1]
    rw [Matrix.one_apply_ne hij, h2, addPathSum_last_eq_zero A B (by omega), mul_zero, add_zero,
      add_zero]
    dsimp only [addPathSum, Matrix.of_apply]
    simp [n1, hi0, hi1, hi2, hj1]
  · by_cases hj2 : j.val ≤ n1 + n2
    · have h2 : ∑ k : Fin n2, (A.add B).edgeMatrix i ⟨k.val + n1 + 1, by omega⟩ *
          addPathSum A B ⟨k.val + n1 + 1, by omega⟩ j =
          ∑ k : Fin n2, B.edgeMatrix ⟨i.val - n1, by omega⟩ ⟨k.val + 1, by omega⟩ *
            B.pathSum ⟨k.val + 1, by omega⟩ ⟨j.val - n1, by omega⟩ :=
        Finset.sum_congr rfl fun k _ => by
          rw [edgeMatrix_add]
          dsimp only [addPathSum, Matrix.of_apply]
          have hsub : k.val + n1 + 1 - n1 = k.val + 1 := by omega
          simp [n1, n2, hi0, hi1, hi2, show ¬ k.val + n1 + 1 ≤ n1 by omega,
            show k.val + n1 + 1 ≤ n1 + n2 by omega, hj1, hj2, hsub]
      rw [matrix_one_apply_congr (n := (A.add B).inner + 2) (m := n2 + 2)
          (i := i) (j := j) (i' := ⟨i.val - n1, by omega⟩) (j' := ⟨j.val - n1, by omega⟩)
          (show i.val = j.val ↔ i.val - n1 = j.val - n1 by omega),
        h2, addPathSum_last_eq_zero A B hj2, mul_zero, add_zero,
        pathSum_inner_eq B ⟨i.val - n1, by omega⟩ ⟨j.val - n1, by omega⟩
          (show j.val - n1 ≤ B.inner by omega)]
      dsimp only [addPathSum, Matrix.of_apply]
      simp [n1, n2, hi0, hi1, hi2, hj1, hj2]
    · obtain rfl : j = Fin.last ((A.add B).inner + 1) :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.not_le.mp hj2))
      have h2 : ∑ k : Fin n2, (A.add B).edgeMatrix i ⟨k.val + n1 + 1, by omega⟩ *
          addPathSum A B ⟨k.val + n1 + 1, by omega⟩ (Fin.last ((A.add B).inner + 1)) =
          ∑ k : Fin n2, B.edgeMatrix ⟨i.val - n1, by omega⟩ ⟨k.val + 1, by omega⟩ *
            B.pathSum ⟨k.val + 1, by omega⟩ (Fin.last (n2 + 1)) :=
        Finset.sum_congr rfl fun k _ => by
          rw [edgeMatrix_add]
          dsimp only [addPathSum, Matrix.of_apply]
          have hsub : k.val + n1 + 1 - n1 = k.val + 1 := by omega
          simp [add, n1, n2, hi0, hi1, hi2, show ¬ k.val + n1 + 1 ≤ n1 by omega,
            show k.val + n1 + 1 ≤ n1 + n2 by omega,
            show ¬ n1 + n2 + 1 ≤ n1 by omega, show ¬ n1 + n2 + 1 ≤ n1 + n2 by omega, hsub]
      have h3E : (A.add B).edgeMatrix i (Fin.last ((A.add B).inner + 1)) =
          B.edgeMatrix ⟨i.val - n1, by omega⟩ (Fin.last (n2 + 1)) := by
        rw [edgeMatrix_add]
        simp [add, n1, n2, hi0, hi1, hi2, show ¬ n1 + n2 + 1 ≤ n1 by omega,
          show ¬ n1 + n2 + 1 ≤ n1 + n2 by omega]
      rw [Matrix.one_apply_ne (fun h => Nat.ne_of_lt (by omega : i.val < n1 + n2 + 1)
          (congrArg Fin.val h)), zero_add, h2, h3E, addPathSum_last_last, mul_one,
        pathSum_last_eq B ⟨i.val - n1, by omega⟩ (show i.val - n1 ≤ B.inner by omega)]
      dsimp only [addPathSum, Matrix.of_apply]
      simp [add, n1, n2, hi0, hi1, hi2, show ¬ n1 + n2 + 1 ≤ n1 by omega,
        show ¬ n1 + n2 + 1 ≤ n1 + n2 by omega]

theorem polynomial_add [Fintype X] (A B : GeneralNoncommABP R X) :
    (A.add B).polynomial = A.polynomial + B.polynomial := by
  have hfix : 1 + (A.add B).edgeMatrix * addPathSum A B = addPathSum A B := by
    ext i j
    by_cases hi0 : i.val = 0
    · have hi0' : i = 0 := Fin.ext hi0
      subst hi0'
      exact addPathSum_fixpoint_src A B j
    · by_cases hi1 : i.val ≤ A.inner
      · exact addPathSum_fixpoint_left A B i j hi0 hi1
      · by_cases hi2 : i.val ≤ A.inner + B.inner
        · exact addPathSum_fixpoint_right A B i j hi0 hi1 hi2
        · have hilast : i = Fin.last ((A.add B).inner + 1) := Fin.ext (by
            have hlt : i.val < A.inner + B.inner + 2 := i.isLt
            simp [add]
            omega)
          subst hilast
          rw [Matrix.add_apply, Matrix.mul_apply]
          have hEzero : ∀ k, (A.add B).edgeMatrix (Fin.last ((A.add B).inner + 1)) k = 0 :=
            fun k => edgeMatrix_eq_zero_of_le _ _ k (Fin.le_last k)
          simp only [hEzero, zero_mul, Finset.sum_const_zero, add_zero]
          have hval : (Fin.last ((A.add B).inner + 1)).val = A.inner + B.inner + 1 := rfl
          dsimp only [addPathSum, Matrix.of_apply]
          simp only [hval, show A.inner + B.inner + 1 ≠ 0 by omega,
            show ¬ A.inner + B.inner + 1 ≤ A.inner by omega,
            show ¬ A.inner + B.inner + 1 ≤ A.inner + B.inner by omega, ↓reduceIte, ↓reduceDIte]
          by_cases hij : Fin.last ((A.add B).inner + 1) = j
          · subst hij
            simp
          · simp [Matrix.one_apply_ne hij, hij]
  rw [polynomial, ← eq_pathSum_of_eq_one_add_mul (A.add B) hfix]
  dsimp only [addPathSum, Matrix.of_apply]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_last, add,
    show A.inner + B.inner + 1 ≠ 0 by omega,
    show ¬ A.inner + B.inner + 1 ≤ A.inner by omega,
    show ¬ A.inner + B.inner + 1 ≤ A.inner + B.inner by omega, ↓reduceDIte]

/-- Series composition `A * B` of two `GeneralNoncommABP`s, identifying `A`'s sink with `B`'s
source at internal vertex `A.inner + 1`. -/
@[expose] def mul (A B : GeneralNoncommABP R X) : GeneralNoncommABP R X where
  inner := A.inner + B.inner + 1
  constWeight := Matrix.of fun i j =>
    if hi : i.val ≤ A.inner + 1 then
      if hj : j.val ≤ A.inner + 1 then A.constWeight ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      else if hip : i.val = A.inner + 1 then B.constWeight 0 ⟨j.val - (A.inner + 1), by omega⟩
      else 0
    else if hj : A.inner + 1 ≤ j.val then
      B.constWeight ⟨i.val - (A.inner + 1), by omega⟩ ⟨j.val - (A.inner + 1), by omega⟩
    else 0
  varWeight x := Matrix.of fun i j =>
    if hi : i.val ≤ A.inner + 1 then
      if hj : j.val ≤ A.inner + 1 then A.varWeight x ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      else if hip : i.val = A.inner + 1 then B.varWeight x 0 ⟨j.val - (A.inner + 1), by omega⟩
      else 0
    else if hj : A.inner + 1 ≤ j.val then
      B.varWeight x ⟨i.val - (A.inner + 1), by omega⟩ ⟨j.val - (A.inner + 1), by omega⟩
    else 0
  constWeight_eq_zero i j hji := by
    have hji' : j.val ≤ i.val := hji
    dsimp only [Matrix.of_apply]
    split_ifs with hi hj hip hj'
    · exact A.constWeight_eq_zero ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
    · omega
    · rfl
    · exact B.constWeight_eq_zero ⟨i.val - (A.inner + 1), by omega⟩
        ⟨j.val - (A.inner + 1), by omega⟩ (Fin.mk_le_mk.mpr (by omega))
    · rfl
  varWeight_eq_zero x i j hji := by
    have hji' : j.val ≤ i.val := hji
    dsimp only [Matrix.of_apply]
    split_ifs with hi hj hip hj'
    · exact A.varWeight_eq_zero x ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        (Fin.mk_le_mk.mpr (by omega))
    · omega
    · rfl
    · exact B.varWeight_eq_zero x ⟨i.val - (A.inner + 1), by omega⟩
        ⟨j.val - (A.inner + 1), by omega⟩ (Fin.mk_le_mk.mpr (by omega))
    · rfl

private theorem sum_fin_mul_split {M : Type*} [AddCommMonoid M] {N : ℕ} (n1 n2 : ℕ)
    (hN : N = n1 + n2 + 1) (f : Fin (N + 2) → M) :
    ∑ k : Fin (N + 2), f k =
      (∑ k : Fin (n1 + 2), f ⟨k.val, by omega⟩) +
        (∑ k : Fin (n2 + 1), f ⟨k.val + (n1 + 2), by omega⟩) := by
  subst hN
  let e : Fin (n1 + n2 + 1 + 2) ≃ Fin ((n1 + 2) + (n2 + 1)) := finCongr (by omega)
  rw [Fintype.sum_equiv e f (fun x => f ⟨x.val, by omega⟩) (fun _ => rfl)]
  rw [Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ => congrArg f (Fin.ext (Nat.add_comm _ _))

private noncomputable def mulPathSum [Fintype X] (A B : GeneralNoncommABP R X) :
    Matrix (Fin ((A.mul B).inner + 2)) (Fin ((A.mul B).inner + 2)) (FreeAlgebra R X) :=
  let n1 := A.inner
  Matrix.of fun i j =>
    have hi_lt : i.val < A.inner + B.inner + 3 := i.isLt
    have hj_lt : j.val < A.inner + B.inner + 3 := j.isLt
    if hi : i.val ≤ n1 + 1 then
      if hj : j.val ≤ n1 + 1 then A.pathSum ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      else A.pathSum ⟨i.val, by omega⟩ (Fin.last (n1 + 1)) *
        B.pathSum 0 ⟨j.val - (n1 + 1), by omega⟩
    else if hj : j.val ≤ n1 + 1 then 0
    else B.pathSum ⟨i.val - (n1 + 1), by omega⟩ ⟨j.val - (n1 + 1), by omega⟩

private def mulBlockEntry {M : Type*} [Zero M] {n1 n2 : ℕ}
    (W₁ : Matrix (Fin (n1 + 2)) (Fin (n1 + 2)) M)
    (W₂ : Matrix (Fin (n2 + 2)) (Fin (n2 + 2)) M)
    (i j : Fin (n1 + n2 + 1 + 2)) : M :=
  if hi : i.val ≤ n1 + 1 then
    if hj : j.val ≤ n1 + 1 then W₁ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    else if i.val = n1 + 1 then W₂ 0 ⟨j.val - (n1 + 1), by omega⟩
    else 0
  else if hj : n1 + 1 ≤ j.val then
    W₂ ⟨i.val - (n1 + 1), by omega⟩ ⟨j.val - (n1 + 1), by omega⟩
  else 0

private theorem edgeMatrix_mul [Fintype X] (A B : GeneralNoncommABP R X)
    (i j : Fin ((A.mul B).inner + 2)) :
    (A.mul B).edgeMatrix i j =
      if hi : i.val ≤ A.inner + 1 then
        if hj : j.val ≤ A.inner + 1 then A.edgeMatrix ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        else if i.val = A.inner + 1 then
          B.edgeMatrix 0 ⟨j.val - (A.inner + 1), by
            have := j.isLt; change j.val < A.inner + B.inner + 3 at this; omega⟩
        else 0
      else if hj : A.inner + 1 ≤ j.val then
        B.edgeMatrix
          ⟨i.val - (A.inner + 1), by
            have := i.isLt; change i.val < A.inner + B.inner + 3 at this; omega⟩
          ⟨j.val - (A.inner + 1), by
            have := j.isLt; change j.val < A.inner + B.inner + 3 at this; omega⟩
      else 0 := by
  have hc : (A.mul B).constWeight i j = mulBlockEntry A.constWeight B.constWeight i j := rfl
  have hv : ∀ x : X, (A.mul B).varWeight x i j =
      mulBlockEntry (A.varWeight x) (B.varWeight x) i j := fun _ => rfl
  rw [edgeMatrix, Matrix.of_apply, edge, hc]
  simp_rw [hv]
  dsimp only [mulBlockEntry]
  split_ifs <;> simp [edgeMatrix, edge]

private theorem mulPathSum_fixpoint_left [Fintype X] (A B : GeneralNoncommABP R X)
    (i j : Fin ((A.mul B).inner + 2)) (hi : i.val ≤ A.inner + 1) :
    (1 + (A.mul B).edgeMatrix * mulPathSum A B) i j = mulPathSum A B i j := by
  let n1 := A.inner
  let n2 := B.inner
  have hinner : (A.mul B).inner = n1 + n2 + 1 := rfl
  rw [Matrix.add_apply, Matrix.mul_apply, sum_fin_mul_split n1 n2 hinner]
  by_cases hj : j.val ≤ n1 + 1
  · have h2 : ∑ k : Fin (n2 + 1), (A.mul B).edgeMatrix i ⟨k.val + (n1 + 2), by omega⟩ *
        mulPathSum A B ⟨k.val + (n1 + 2), by omega⟩ j = 0 :=
      Finset.sum_eq_zero fun k _ => by
        simp [mulPathSum, n1, show ¬ k.val + (n1 + 2) ≤ n1 + 1 by omega, hj]
    have h1 : ∑ k : Fin (n1 + 2), (A.mul B).edgeMatrix i ⟨k.val, by omega⟩ *
        mulPathSum A B ⟨k.val, by omega⟩ j =
        ∑ k : Fin (n1 + 2), A.edgeMatrix ⟨i.val, by omega⟩ k * A.pathSum k ⟨j.val, by omega⟩ :=
      Finset.sum_congr rfl fun k _ => by
        rw [edgeMatrix_mul]
        simp [mulPathSum, n1, hi, hj, show k.val ≤ n1 + 1 by omega]
    have hA := congrFun (congrFun (one_add_edgeMatrix_mul_pathSum A) ⟨i.val, by omega⟩)
      ⟨j.val, by omega⟩
    rw [Matrix.add_apply, Matrix.mul_apply] at hA
    rw [h2, add_zero, h1,
      matrix_one_apply_congr (n := (A.mul B).inner + 2) (m := n1 + 2)
        (i := i) (j := j) (i' := ⟨i.val, by omega⟩) (j' := ⟨j.val, by omega⟩) Iff.rfl, hA]
    simp [mulPathSum, n1, hi, hj]
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [Matrix.one_apply_ne hij, zero_add]
    by_cases hip : i.val = n1 + 1
    · have h1 : ∑ k : Fin (n1 + 2), (A.mul B).edgeMatrix i ⟨k.val, by omega⟩ *
          mulPathSum A B ⟨k.val, by omega⟩ j = 0 :=
        Finset.sum_eq_zero fun k _ => by
          rw [edgeMatrix_eq_zero_of_le _ i ⟨k.val, by omega⟩ (Fin.mk_le_mk.mpr (by omega)),
            zero_mul]
      have h2 : ∑ k : Fin (n2 + 1), (A.mul B).edgeMatrix i ⟨k.val + (n1 + 2), by omega⟩ *
          mulPathSum A B ⟨k.val + (n1 + 2), by omega⟩ j =
          ∑ k : Fin (n2 + 1), B.edgeMatrix 0 ⟨k.val + 1, by omega⟩ *
            B.pathSum ⟨k.val + 1, by omega⟩ ⟨j.val - (n1 + 1), by omega⟩ :=
        Finset.sum_congr rfl fun k _ => by
          rw [edgeMatrix_mul]
          have hsub : k.val + (n1 + 2) - (n1 + 1) = k.val + 1 := by omega
          simp [mulPathSum, n1, hip, hj, show ¬ k.val + (n1 + 2) ≤ n1 + 1 by omega, hsub]
      have hB := pathSum_succ_eq B 0 ⟨j.val - (n1 + 1), by omega⟩
      rw [Matrix.one_apply_ne (fun h => Nat.ne_of_lt (by omega : 0 < j.val - (n1 + 1))
        (congrArg Fin.val h)), zero_add] at hB
      rw [h1, zero_add, h2, hB]
      simp only [mulPathSum, Matrix.of_apply, n1, hi, hj, ↓reduceDIte]
      have hlast : (⟨i.val, by omega⟩ : Fin (n1 + 2)) = Fin.last (n1 + 1) :=
        Fin.ext (by simpa using hip)
      rw [hlast, pathSum_diag A, one_mul]
    · have h2 : ∑ k : Fin (n2 + 1), (A.mul B).edgeMatrix i ⟨k.val + (n1 + 2), by omega⟩ *
          mulPathSum A B ⟨k.val + (n1 + 2), by omega⟩ j = 0 :=
        Finset.sum_eq_zero fun k _ => by
          rw [edgeMatrix_mul]
          simp [n1, hi, hip, show ¬ k.val + (n1 + 2) ≤ n1 + 1 by omega]
      have h1 : ∑ k : Fin (n1 + 2), (A.mul B).edgeMatrix i ⟨k.val, by omega⟩ *
          mulPathSum A B ⟨k.val, by omega⟩ j =
          (∑ k : Fin (n1 + 2), A.edgeMatrix ⟨i.val, by omega⟩ k *
            A.pathSum k (Fin.last (n1 + 1))) * B.pathSum 0 ⟨j.val - (n1 + 1), by omega⟩ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [edgeMatrix_mul]
        simp [mulPathSum, n1, hi, hj, show k.val ≤ n1 + 1 by omega, mul_assoc]
      have hA := congrFun (congrFun (one_add_edgeMatrix_mul_pathSum A) ⟨i.val, by omega⟩)
        (Fin.last (n1 + 1))
      rw [Matrix.add_apply,
        Matrix.one_apply_ne (fun h => hip (by simpa using congrArg Fin.val h)),
        zero_add, Matrix.mul_apply] at hA
      rw [h2, add_zero, h1, hA]
      simp [mulPathSum, n1, hi, hj]

private theorem mulPathSum_fixpoint_right [Fintype X] (A B : GeneralNoncommABP R X)
    (i j : Fin ((A.mul B).inner + 2)) (hi : ¬ i.val ≤ A.inner + 1) :
    (1 + (A.mul B).edgeMatrix * mulPathSum A B) i j = mulPathSum A B i j := by
  let n1 := A.inner
  let n2 := B.inner
  have hinner : (A.mul B).inner = n1 + n2 + 1 := rfl
  rw [Matrix.add_apply, Matrix.mul_apply, sum_fin_mul_split n1 n2 hinner]
  have h1 : ∑ k : Fin (n1 + 2), (A.mul B).edgeMatrix i ⟨k.val, by omega⟩ *
      mulPathSum A B ⟨k.val, by omega⟩ j = 0 :=
    Finset.sum_eq_zero fun k _ => by
      rw [edgeMatrix_eq_zero_of_le _ i ⟨k.val, by omega⟩ (Fin.mk_le_mk.mpr (by omega)), zero_mul]
  rw [h1, zero_add]
  by_cases hj : j.val ≤ n1 + 1
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    have h2 : ∑ k : Fin (n2 + 1), (A.mul B).edgeMatrix i ⟨k.val + (n1 + 2), by omega⟩ *
        mulPathSum A B ⟨k.val + (n1 + 2), by omega⟩ j = 0 :=
      Finset.sum_eq_zero fun k _ => by
        simp [mulPathSum, n1, show ¬ k.val + (n1 + 2) ≤ n1 + 1 by omega, hj]
    rw [Matrix.one_apply_ne hij, h2, add_zero]
    simp [mulPathSum, n1, hi, hj]
  · have h2 : ∑ k : Fin (n2 + 1), (A.mul B).edgeMatrix i ⟨k.val + (n1 + 2), by omega⟩ *
        mulPathSum A B ⟨k.val + (n1 + 2), by omega⟩ j =
        ∑ k : Fin (n2 + 1),
          B.edgeMatrix ⟨i.val - (n1 + 1), by omega⟩ ⟨k.val + 1, by omega⟩ *
            B.pathSum ⟨k.val + 1, by omega⟩ ⟨j.val - (n1 + 1), by omega⟩ :=
      Finset.sum_congr rfl fun k _ => by
        rw [edgeMatrix_mul]
        have hsub : k.val + (n1 + 2) - (n1 + 1) = k.val + 1 := by omega
        simp [mulPathSum, n1, hi, hj, show n1 + 1 ≤ k.val + (n1 + 2) by omega,
          show ¬ k.val + (n1 + 2) ≤ n1 + 1 by omega, hsub]
    rw [matrix_one_apply_congr (n := (A.mul B).inner + 2) (m := n2 + 2)
        (i := i) (j := j) (i' := ⟨i.val - (n1 + 1), by omega⟩)
        (j' := ⟨j.val - (n1 + 1), by omega⟩)
        (show i.val = j.val ↔ i.val - (n1 + 1) = j.val - (n1 + 1) by omega), h2,
      pathSum_succ_eq B ⟨i.val - (n1 + 1), by omega⟩ ⟨j.val - (n1 + 1), by omega⟩]
    simp [mulPathSum, n1, hi, hj]

theorem polynomial_mul [Fintype X] (A B : GeneralNoncommABP R X) :
    (A.mul B).polynomial = A.polynomial * B.polynomial := by
  have hfix : 1 + (A.mul B).edgeMatrix * mulPathSum A B = mulPathSum A B := by
    ext i j
    by_cases hi : i.val ≤ A.inner + 1
    · exact mulPathSum_fixpoint_left A B i j hi
    · exact mulPathSum_fixpoint_right A B i j hi
  rw [polynomial, ← eq_pathSum_of_eq_one_add_mul (A.mul B) hfix]
  dsimp only [mulPathSum, Matrix.of_apply]
  have hsub : A.inner + B.inner + 1 + 1 - (A.inner + 1) = B.inner + 1 := by omega
  simp only [Fin.val_zero, Nat.zero_le, Fin.val_last, mul,
    show ¬ A.inner + B.inner + 1 + 1 ≤ A.inner + 1 by omega, ↓reduceDIte, hsub]
  rfl

/-- Homogenized layered `NoncommABP R X d` extracting the degree-`d` homogeneous component of a
`GeneralNoncommABP R X` for `d ≥ 1`. -/
@[expose] def toNoncommABP (A : GeneralNoncommABP R X) :
    (d : ℕ) → 1 ≤ d → NoncommABP R X d
  | 0, hd => absurd hd (by omega)
  | 1, _ =>
    { width := fun _ => 1
      width_zero := rfl
      width_deg := rfl
      weight := fun _ x _ _ =>
        (A.constClosure * A.varWeight x * A.constClosure) 0 (Fin.last (A.inner + 1)) }
  | m + 2, _ =>
    { width := fun k => if k = 0 ∨ k = m + 2 then 1 else A.inner
      width_zero := by simp
      width_deg := by simp
      weight := fun k x =>
        if hk0 : k = 0 then
          Matrix.of fun _ j =>
            (A.constClosure * A.varWeight x) 0 (A.midIdx (Fin.cast (by simp [hk0]) j))
        else if hklast : k = m + 1 then
          Matrix.of fun i _ =>
            (A.constClosure * A.varWeight x * A.constClosure)
              (A.midIdx (Fin.cast (by simp [hklast]) i)) (Fin.last (A.inner + 1))
        else if hklt : k < m + 1 then
          Matrix.of fun i j =>
            (A.constClosure * A.varWeight x)
              (A.midIdx (Fin.cast (ite_eq_right_iff.mpr (fun h => absurd h (by omega))) i))
              (A.midIdx (Fin.cast (ite_eq_right_iff.mpr (fun h => absurd h (by omega))) j))
        else 0 }

private def stepProd (A : GeneralNoncommABP R X) :
    List X → Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) R
  | [] => 1
  | x :: xs => A.constClosure * A.varWeight x * stepProd A xs

private theorem stepProd_append (A : GeneralNoncommABP R X) (xs ys : List X) :
    stepProd A (xs ++ ys) = stepProd A xs * stepProd A ys := by
  induction xs with
  | nil => simp [stepProd]
  | cons x xs ih => simp [stepProd, ih, Matrix.mul_assoc]

private theorem coeff_one_edge_mul [Fintype X] (A : GeneralNoncommABP R X)
    (i k : Fin (A.inner + 2)) (q : FreeAlgebra R X) :
    coeff (1 : FreeMonoid X) (A.edge i k * q) =
      A.constWeight i k * coeff (1 : FreeMonoid X) q := by
  rw [edge, add_mul, ← Algebra.smul_def, Finset.sum_mul, map_add, map_smul, smul_eq_mul, map_sum]
  have h0 : ∑ x : X, coeff (1 : FreeMonoid X) ((A.varWeight x i k • ι R x) * q) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [smul_mul_assoc, map_smul, coeff_mul]
    simp only [FreeMonoid.toList_one, List.length_nil, zero_add, Finset.range_one,
      Finset.sum_singleton, List.take_nil, List.drop_nil]
    have hι : coeff (1 : FreeMonoid X) (ι R x) = 0 := by
      rw [coeff_ι, Finsupp.single_eq_of_ne]
      intro h
      have := congrArg (fun w : FreeMonoid X => w.toList.length) h
      simp at this
    change A.varWeight x i k • (coeff (1 : FreeMonoid X) (ι R x) * coeff (1 : FreeMonoid X) q) = 0
    rw [hι, zero_mul, smul_zero]
  rw [h0, add_zero]

private theorem coeff_of_mul_edge_mul [Fintype X] (A : GeneralNoncommABP R X)
    (i k : Fin (A.inner + 2)) (q : FreeAlgebra R X) (x : X) (w : FreeMonoid X) :
    coeff (FreeMonoid.of x * w) (A.edge i k * q) =
      A.constWeight i k * coeff (FreeMonoid.of x * w) q + A.varWeight x i k * coeff w q := by
  rw [edge, add_mul, ← Algebra.smul_def, Finset.sum_mul, map_add, map_smul, smul_eq_mul, map_sum]
  congr 1
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · rw [smul_mul_assoc, map_smul, coeff_mul_mul_of_isHomogeneous q _ _ (isHomogeneous_ι x),
      coeff_ι, Finsupp.single_eq_same, one_mul, smul_eq_mul]
  · intro y _ hy
    rw [smul_mul_assoc, map_smul, coeff_mul_mul_of_isHomogeneous q _ _ (isHomogeneous_ι y),
      coeff_ι, Finsupp.single_eq_of_ne (FreeMonoid.of_injective.ne hy.symm), zero_mul, smul_zero]

private theorem coeff_pathSum_eq_stepProd [Fintype X] (A : GeneralNoncommABP R X) (xs : List X) :
    Matrix.of (fun i j => coeff (FreeMonoid.ofList xs) (A.pathSum i j)) =
      stepProd A xs * A.constClosure := by
  induction xs with
  | nil =>
    rw [stepProd, Matrix.one_mul]
    have hfix : (1 : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) R) +
        A.constWeight * Matrix.of (fun i j => coeff (1 : FreeMonoid X) (A.pathSum i j)) =
        Matrix.of (fun i j => coeff (1 : FreeMonoid X) (A.pathSum i j)) := by
      ext i j
      have hA := congrFun (congrFun (one_add_edgeMatrix_mul_pathSum A) i) j
      have hc := congrArg (coeff (1 : FreeMonoid X)) hA
      rw [Matrix.add_apply, Matrix.mul_apply, map_add, map_sum] at hc
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, ← hc]
      congr 1
      · by_cases hij : i = j
        · subst hij
          simp [coeff_one]
        · simp [Matrix.one_apply_ne hij]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.of_apply, edgeMatrix, Matrix.of_apply, coeff_one_edge_mul]
    have h := strictUpperTri_eq_geomSum_mul_of_fix A.constWeight_eq_zero hfix
    simpa [constClosure] using h
  | cons x xs ih =>
    let M := Matrix.of (fun i j => coeff (FreeMonoid.ofList (x :: xs)) (A.pathSum i j))
    let M' := Matrix.of (fun i j => coeff (FreeMonoid.ofList xs) (A.pathSum i j))
    have hfix : A.varWeight x * M' + A.constWeight * M = M := by
      ext i j
      have hA := congrFun (congrFun (one_add_edgeMatrix_mul_pathSum A) i) j
      have hc := congrArg (coeff (FreeMonoid.ofList (x :: xs))) hA
      rw [Matrix.add_apply, Matrix.mul_apply, map_add, map_sum] at hc
      have h10 : coeff (FreeMonoid.ofList (x :: xs))
          ((1 : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X)) i j) = 0 := by
        by_cases hij : i = j
        · subst hij
          rw [Matrix.one_apply_eq, coeff_one, Finsupp.single_eq_of_ne]
          intro h
          have := congrArg (fun w : FreeMonoid X => w.toList.length) h
          simp at this
        · rw [Matrix.one_apply_ne hij, map_zero]
      rw [h10, zero_add] at hc
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, add_comm, ← Finset.sum_add_distrib]
      dsimp only [M, M', Matrix.of_apply]
      rw [← hc]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [edgeMatrix, Matrix.of_apply, FreeMonoid.ofList_cons, coeff_of_mul_edge_mul]
    have hM := strictUpperTri_eq_geomSum_mul_of_fix A.constWeight_eq_zero hfix
    change M = _
    rw [hM, show (∑ r ∈ Finset.range (A.inner + 2), A.constWeight ^ r) = A.constClosure from rfl,
      show M' = stepProd A xs * A.constClosure from ih, stepProd,
      Matrix.mul_assoc, Matrix.mul_assoc]

private theorem stepProd_col_zero (A : GeneralNoncommABP R X) {xs : List X} (hne : xs ≠ [])
    (i : Fin (A.inner + 2)) : stepProd A xs i 0 = 0 := by
  induction xs generalizing i with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [stepProd, stepProd, Matrix.mul_one, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by
        rw [A.varWeight_eq_zero x k 0 (Fin.zero_le k), mul_zero]
    | cons y ys =>
      rw [stepProd, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [ih (List.cons_ne_nil y ys) k, mul_zero]

private theorem constClosure_mul_varWeight_last (A : GeneralNoncommABP R X) (x : X)
    (j : Fin (A.inner + 2)) :
    (A.constClosure * A.varWeight x) (Fin.last (A.inner + 1)) j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = Fin.last (A.inner + 1)
  · subst hk
    rw [A.varWeight_eq_zero x (Fin.last (A.inner + 1)) j (Fin.le_last j), mul_zero]
  · have hlt : k < Fin.last (A.inner + 1) := lt_of_le_of_ne (Fin.le_last k) hk
    rw [constClosure_eq_zero_of_lt A hlt, zero_mul]

private theorem constClosure_mul_varWeight_mul_constClosure_last (A : GeneralNoncommABP R X) (x : X)
    (j : Fin (A.inner + 2)) :
    (A.constClosure * A.varWeight x * A.constClosure) (Fin.last (A.inner + 1)) j = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [constClosure_mul_varWeight_last A x k, zero_mul]

private theorem coeff_pre_toNoncommABP [Fintype X] (A : GeneralNoncommABP R X) {m : ℕ}
    (hd : 1 ≤ m + 2) :
    ∀ (k : ℕ) (_hk1 : 1 ≤ k) (_hkm : k ≤ m + 1) (v : Fin k → X)
      (j : Fin ((A.toNoncommABP (m + 2) hd).width k)),
      coeff (FreeMonoid.ofFn v) ((A.toNoncommABP (m + 2) hd).pre k j) =
        stepProd A (List.ofFn v) 0
          (A.midIdx (Fin.cast (by dsimp [toNoncommABP]; simp [show k ≠ 0 by omega,
            show k ≠ m + 2 by omega]) j)) := by
  let L := A.toNoncommABP (m + 2) hd
  intro k
  induction k with
  | zero => exact fun hk1 => absurd hk1 (by omega)
  | succ k ih =>
    intro _ hkm v j
    have hv : v = Fin.snoc (Fin.init v) (v (Fin.last k)) := (Fin.snoc_init_self v).symm
    rw [hv, FreeMonoid.ofFn_snoc, NoncommABP.coeff_pre_succ]
    cases k with
    | zero =>
      rw [sum_fin_of_eq_one L.width_zero, FreeMonoid.ofFn_zero, L.pre_zero, coeff_one,
        Finsupp.single_eq_same, one_mul]
      have hlist : List.ofFn (Fin.snoc (Fin.init v) (v (Fin.last 0))) = [v 0] := by
        simp [List.ofFn_succ, Fin.snoc]
      rw [hlist, stepProd, stepProd, Matrix.mul_one]
      dsimp only [L, toNoncommABP]
      simp only [↓reduceDIte]
      rfl
    | succ k' =>
      have hk'lt : k' + 1 < m + 1 := by omega
      have hlist : List.ofFn (Fin.snoc (Fin.init v) (v (Fin.last (k' + 1)))) =
          List.ofFn (Fin.init v) ++ [v (Fin.last (k' + 1))] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        simp [Fin.init]
      rw [hlist, stepProd_append, stepProd, stepProd, Matrix.mul_one, Matrix.mul_apply,
        sum_fin_inner_split A.inner, stepProd_col_zero A (by simp) 0, zero_mul, zero_add,
        constClosure_mul_varWeight_last A, mul_zero, add_zero]
      let e : Fin (L.width (k' + 1)) ≃ Fin A.inner :=
        (Fin.castOrderIso (by
          dsimp [L, toNoncommABP]
          exact ite_eq_right_iff.mpr fun h => absurd h (by omega))).toEquiv
      refine Fintype.sum_equiv e _ _ fun i => ?_
      rw [ih (Nat.succ_pos k') (by omega) (Fin.init v) i]
      congr 1
      dsimp only [L, toNoncommABP]
      have hne0 : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
      have hnem : k' + 1 ≠ m + 1 := by omega
      simp only [hne0, hnem, hk'lt, ↓reduceDIte]
      rfl

theorem coeff_polynomial_toNoncommABP [Fintype X] (A : GeneralNoncommABP R X) {d : ℕ}
    (hd : 1 ≤ d) (w : FreeMonoid X) (hw : w.toList.length = d) :
    coeff w (A.toNoncommABP d hd).polynomial = coeff w A.polynomial := by
  obtain ⟨u, rfl⟩ := FreeMonoid.exists_ofFn_eq w hw
  have hA : coeff (FreeMonoid.ofFn u) A.polynomial =
      (stepProd A (List.ofFn u) * A.constClosure) 0 (Fin.last (A.inner + 1)) := by
    have h := congrFun (congrFun (coeff_pathSum_eq_stepProd A (List.ofFn u)) 0)
      (Fin.last (A.inner + 1))
    simpa [polynomial, FreeMonoid.ofFn] using h
  rw [hA]
  cases d with
  | zero => exact absurd hd (by omega)
  | succ d =>
    cases d with
    | zero =>
      let L := A.toNoncommABP 1 hd
      have hu : FreeMonoid.ofFn u = FreeMonoid.ofFn (fun _ : Fin 0 => u 0) * FreeMonoid.of (u 0) :=
        by
        rw [← FreeMonoid.ofFn_snoc]
        congr 1
        ext i
        fin_cases i
        rfl
      have hL : coeff (FreeMonoid.ofFn u) L.polynomial =
          (A.constClosure * A.varWeight (u 0) * A.constClosure) 0 (Fin.last (A.inner + 1)) := by
        rw [NoncommABP.polynomial, map_sum, sum_fin_of_eq_one (rfl : L.width 1 = 1), hu,
          NoncommABP.coeff_pre_succ, sum_fin_of_eq_one (rfl : L.width 0 = 1),
          FreeMonoid.ofFn_zero, L.pre_zero, coeff_one, Finsupp.single_eq_same, one_mul]
        rfl
      rw [hL]
      simp [List.ofFn_succ, stepProd]
    | succ m =>
      let L := A.toNoncommABP (m + 2) hd
      have hu : u = Fin.snoc (Fin.init u) (u (Fin.last (m + 1))) := (Fin.snoc_init_self u).symm
      rw [hu, NoncommABP.polynomial, map_sum]
      have hlist : List.ofFn (Fin.snoc (Fin.init u) (u (Fin.last (m + 1)))) =
          List.ofFn (Fin.init u) ++ [u (Fin.last (m + 1))] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        simp [Fin.init]
      rw [hlist, stepProd_append, stepProd, stepProd, Matrix.mul_one, Matrix.mul_assoc,
        Matrix.mul_apply, sum_fin_inner_split A.inner, stepProd_col_zero A (by simp) 0,
        zero_mul, zero_add, constClosure_mul_varWeight_mul_constClosure_last A, mul_zero, add_zero,
        sum_fin_of_eq_one L.width_deg, FreeMonoid.ofFn_snoc, NoncommABP.coeff_pre_succ]
      let e : Fin (L.width (m + 1)) ≃ Fin A.inner :=
        (Fin.castOrderIso (by
          dsimp [L, toNoncommABP]
          simp)).toEquiv
      refine Fintype.sum_equiv e _ _ fun i => ?_
      rw [coeff_pre_toNoncommABP A hd (m + 1) (Nat.succ_pos m) le_rfl (Fin.init u) i]
      congr 1
      dsimp only [L, toNoncommABP]
      simp only [Nat.succ_ne_zero m, ↓reduceDIte]
      rfl

end GeneralNoncommABP

/-! ### Part 3: General (unlayered, non-homogeneous) non-commutative ABPs and formulas -/

section GeneralAndFormula

variable {K : Type*} [Field K]

/-- Constant term computed by summing constant-weight path powers `0 .. A.inner + 1` from source
`0` to sink `Fin.last (A.inner + 1)` in a `GeneralNoncommABP`. -/
@[expose] def generalConstTerm {R X : Type*} [CommRing R] (A : GeneralNoncommABP R X) : R :=
  (∑ r ∈ Finset.range (A.inner + 2), A.constWeight ^ r) 0 (Fin.last (A.inner + 1))

private theorem coeff_one_mul_eq {R X : Type*} [CommRing R] (a b : FreeAlgebra R X) :
    coeff (1 : FreeMonoid X) (a * b) = coeff (1 : FreeMonoid X) a * coeff (1 : FreeMonoid X) b := by
  rw [FreeAlgebra.coeff_mul]
  simp only [FreeMonoid.toList_one, List.length_nil, zero_add, Finset.range_one,
    Finset.sum_singleton, List.take_nil, List.drop_nil]
  rfl

private theorem coeff_one_pow_entry {R X : Type*} [CommRing R] [Fintype X]
    (A : GeneralNoncommABP R X) (r : ℕ) (i j : Fin (A.inner + 2)) :
    coeff (1 : FreeMonoid X) ((A.edgeMatrix ^ r) i j) = (A.constWeight ^ r) i j := by
  induction r generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst hij
      simp [FreeAlgebra.coeff_one]
    · simp [Matrix.one_apply_ne hij]
  | succ r ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_one_mul_eq, ih i k]
    congr 1
    rw [GeneralNoncommABP.edgeMatrix.eq_1, Matrix.of_apply, GeneralNoncommABP.edge.eq_1,
      map_add, FreeAlgebra.coeff_algebraMap, Finsupp.single_eq_same, map_sum]
    have hlin0 : ∑ x : X, coeff (1 : FreeMonoid X) (A.varWeight x k j • ι R x) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [map_smul, FreeAlgebra.coeff_ι, Finsupp.single_eq_of_ne]
      · simp
      · intro h
        have hlen := congrArg (fun w : FreeMonoid X => w.toList.length) h
        simp at hlen
    rw [hlin0, add_zero]

private theorem coeff_generalPolynomial_one {R X : Type*} [CommRing R] [Fintype X]
    (A : GeneralNoncommABP R X) :
    coeff (1 : FreeMonoid X) A.polynomial = generalConstTerm A := by
  rw [GeneralNoncommABP.polynomial, GeneralNoncommABP.pathSum, Matrix.sum_apply, map_sum]
  dsimp only [generalConstTerm]
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ => coeff_one_pow_entry A r 0 (Fin.last (A.inner + 1))

private theorem coeff_mul_eq_zero_of_length_gt {R X : Type*} [CommRing R]
    {a b : FreeAlgebra R X} {ra rb : ℕ}
    (ha : ∀ u : FreeMonoid X, ra < u.toList.length → coeff u a = 0)
    (hb : ∀ v : FreeMonoid X, rb < v.toList.length → coeff v b = 0)
    {w : FreeMonoid X} (hw : ra + rb < w.toList.length) :
    coeff w (a * b) = 0 := by
  rw [FreeAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi_le : i ≤ w.toList.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hleft : ra < i
  · have hlen1 : ra < ({ toList := List.take i w.toList } : FreeMonoid X).toList.length := by
      simpa [List.length_take, Nat.min_eq_left hi_le] using hleft
    rw [ha _ hlen1, zero_mul]
  · have hlen2 : rb < ({ toList := List.drop i w.toList } : FreeMonoid X).toList.length := by
      simp only [List.length_drop]
      omega
    rw [hb _ hlen2, mul_zero]

private theorem coeff_pow_edgeMatrix_eq_zero_of_gt {R X : Type*} [CommRing R] [Fintype X]
    (A : GeneralNoncommABP R X) (r : ℕ) (i j : Fin (A.inner + 2))
    (w : FreeMonoid X) (hw : r < w.toList.length) :
    coeff w ((A.edgeMatrix ^ r) i j) = 0 := by
  induction r generalizing i j w with
  | zero =>
    have hw1 : (1 : FreeMonoid X) ≠ w := fun h => by simp [← h] at hw
    by_cases hij : i = j
    · subst hij
      rw [pow_zero, Matrix.one_apply_eq]
      simp [FreeAlgebra.coeff_one, hw1]
    · simp [Matrix.one_apply_ne hij]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine coeff_mul_eq_zero_of_length_gt (ra := r) (rb := 1) (ih i k) (fun v hv => ?_) hw
    rw [GeneralNoncommABP.edgeMatrix.eq_1, Matrix.of_apply, GeneralNoncommABP.edge.eq_1,
      map_add, map_sum]
    simp only [map_smul, FreeAlgebra.coeff_algebraMap, FreeAlgebra.coeff_ι, smul_eq_mul]
    have hv1 : (1 : FreeMonoid X) ≠ v := fun h => by simp [← h] at hv
    have hconst0 : (Finsupp.single (1 : FreeMonoid X) (A.constWeight k j)) v = 0 :=
      Finsupp.single_eq_of_ne hv1.symm
    have hlin0 : ∑ x : X, A.varWeight x k j * (Finsupp.single (FreeMonoid.of x) (1 : R)) v = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hvx : FreeMonoid.of x ≠ v := by
        intro h
        have hlen := congrArg (fun u : FreeMonoid X => u.toList.length) h
        simp only [FreeMonoid.toList_of, List.length_singleton] at hlen
        omega
      rw [Finsupp.single_eq_of_ne hvx.symm, mul_zero]
    rw [hconst0, hlin0, add_zero]

private theorem coeff_generalPolynomial_eq_zero_of_gt {R X : Type*} [CommRing R] [Fintype X]
    (A : GeneralNoncommABP R X) {w : FreeMonoid X} (hw : A.inner + 1 < w.toList.length) :
    coeff w A.polynomial = 0 := by
  rw [GeneralNoncommABP.polynomial, GeneralNoncommABP.pathSum, Matrix.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hr_le : r ≤ A.inner + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact coeff_pow_edgeMatrix_eq_zero_of_gt A r 0 (Fin.last (A.inner + 1)) w (by omega)

private theorem eq_zero_of_forall_coeff {R X : Type*} [CommSemiring R] {f : FreeAlgebra R X}
    (hf : ∀ w : FreeMonoid X, coeff w f = 0) : f = 0 := by
  have h0 : equivMonoidAlgebraFreeMonoid f = 0 := by
    ext w
    rw [← coeff_def w f, hf w]
    rfl
  exact equivMonoidAlgebraFreeMonoid.map_eq_zero_iff.mp h0

private theorem eq_zero_of_coeff_ofFn {R X : Type*} [CommSemiring R] {k : ℕ}
    {f : FreeAlgebra R X} (hf : f.IsHomogeneous k)
    (hcoeff : ∀ u : Fin k → X, coeff (FreeMonoid.ofFn u) f = 0) : f = 0 := by
  refine eq_zero_of_forall_coeff fun w => ?_
  by_cases hw : w.toList.length = k
  · have hweq : w = FreeMonoid.ofFn (fun i : Fin k => w.toList[i.val]'(by omega)) := by
      have hl : w.toList = List.ofFn (fun i : Fin k => w.toList[i.val]'(by omega)) :=
        List.ext_getElem (by simp [hw]) fun i h1 h2 => by simp
      calc w = { toList := w.toList } := (FreeMonoid.ofList_toList w).symm
        _ = FreeMonoid.ofFn (fun i : Fin k => w.toList[i.val]'(by omega)) :=
          congrArg (fun xs : List X => ({ toList := xs } : FreeMonoid X)) hl
    rw [hweq]
    exact hcoeff _
  · exact hf.coeff_eq_zero hw

private def localConstClosure {R X : Type*} [CommSemiring R] (A : GeneralNoncommABP R X) :
    Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) R :=
  ∑ r ∈ Finset.range (A.inner + 2), A.constWeight ^ r

private theorem localConstClosure_eq {R X : Type*} [CommSemiring R] (A : GeneralNoncommABP R X) :
    localConstClosure A = A.constClosure :=
  (GeneralNoncommABP.constClosure.eq_1 A).symm

private theorem midIdx_eq_mk {R X : Type*} [CommSemiring R] (A : GeneralNoncommABP R X)
    (i : Fin A.inner) :
    (⟨i.val + 1, by omega⟩ : Fin (A.inner + 2)) = A.midIdx i :=
  Fin.ext (A.midIdx_val i).symm

private def generalToLayered {R X : Type*} [CommSemiring R] (A : GeneralNoncommABP R X) :
    (d : ℕ) → 1 ≤ d → NoncommABP R X d
  | 0, hd => absurd hd (by omega)
  | 1, _ =>
    { width := fun _ => 1
      width_zero := rfl
      width_deg := rfl
      weight := fun _ x _ _ =>
        (localConstClosure A * A.varWeight x * localConstClosure A) 0 (Fin.last (A.inner + 1)) }
  | m + 2, _ =>
    { width := fun k => if k = 0 ∨ k = m + 2 then 1 else A.inner
      width_zero := by simp
      width_deg := by simp
      weight := fun k x =>
        if hk0 : k = 0 then
          Matrix.of fun _ j =>
            (localConstClosure A * A.varWeight x) 0
              ⟨(Fin.cast (by simp [hk0]) j : Fin A.inner).val + 1, by omega⟩
        else if hklast : k = m + 1 then
          Matrix.of fun i _ =>
            (localConstClosure A * A.varWeight x * localConstClosure A)
              ⟨(Fin.cast (by simp [hklast]) i : Fin A.inner).val + 1, by omega⟩
              (Fin.last (A.inner + 1))
        else if hklt : k < m + 1 then
          Matrix.of fun i j =>
            (localConstClosure A * A.varWeight x)
              ⟨(Fin.cast (ite_eq_right_iff.mpr (fun h => absurd h (by omega))) i :
                Fin A.inner).val + 1, by omega⟩
              ⟨(Fin.cast (ite_eq_right_iff.mpr (fun h => absurd h (by omega))) j :
                Fin A.inner).val + 1, by omega⟩
        else 0 }

private theorem generalToLayered_eq_toNoncommABP {R X : Type*} [CommSemiring R]
    (A : GeneralNoncommABP R X) (d : ℕ) (hd : 1 ≤ d) :
    generalToLayered A d hd = A.toNoncommABP d hd := by
  cases d with
  | zero => exact absurd hd (by omega)
  | succ d =>
    cases d with
    | zero =>
      rw [generalToLayered, GeneralNoncommABP.toNoncommABP.eq_2]
      simp only [localConstClosure_eq]
    | succ m =>
      rw [generalToLayered, GeneralNoncommABP.toNoncommABP.eq_3]
      simp only [localConstClosure_eq, midIdx_eq_mk]

/-- **Raz–Shpilka deterministic PIT** for unlayered non-homogeneous `GeneralNoncommABP K (Fin n)`.
Checks constant-term vanishing and homogenized layered PIT across degrees `1 .. A.inner + 1`. -/
def razShpilkaGeneralIsZero [DecidableEq K] {n : ℕ}
    (A : GeneralNoncommABP K (Fin n)) : Bool :=
  decide (generalConstTerm A = 0) &&
    ((List.range (A.inner + 1)).map (· + 1)).all (fun d =>
      if hd : 1 ≤ d then razShpilkaIsZero (generalToLayered A d hd) else true)

/-- **General non-commutative ABP PIT correctness**: `razShpilkaGeneralIsZero A = true` if and
only if `A.polynomial = 0`, over every field `[Field K] [DecidableEq K]`. -/
theorem razShpilkaGeneralIsZero_eq_true_iff [DecidableEq K] {n : ℕ}
    (A : GeneralNoncommABP K (Fin n)) :
    razShpilkaGeneralIsZero A = true ↔ A.polynomial = 0 := by
  simp only [razShpilkaGeneralIsZero, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_map, List.mem_range]
  constructor
  · rintro ⟨hc0, hlayers⟩
    refine eq_zero_of_forall_coeff fun w => ?_
    by_cases hw0 : w.toList.length = 0
    · have hw1 : w = 1 := by
        rw [← FreeMonoid.ofList_toList w, List.length_eq_zero_iff.mp hw0]
        rfl
      rw [hw1, coeff_generalPolynomial_one, hc0]
    · by_cases hwle : w.toList.length ≤ A.inner + 1
      · set d := w.toList.length
        have hd : 1 ≤ d := Nat.pos_of_ne_zero hw0
        have hmem := hlayers d ⟨d - 1, by omega, by omega⟩
        simp only [hd, ↓reduceDIte] at hmem
        have hlayer0 : (generalToLayered A d hd).polynomial = 0 :=
          (razShpilkaIsZero_eq_true_iff (generalToLayered A d hd)).mp hmem
        rw [generalToLayered_eq_toNoncommABP] at hlayer0
        rw [← A.coeff_polynomial_toNoncommABP hd w rfl, hlayer0, map_zero]
      · exact coeff_generalPolynomial_eq_zero_of_gt A (by omega)
  · intro hzero
    refine ⟨?_, ?_⟩
    · rw [← coeff_generalPolynomial_one, hzero, map_zero]
    · rintro d ⟨j, _, rfl⟩
      have hd : 1 ≤ j + 1 := Nat.succ_pos j
      simp only [hd, ↓reduceDIte]
      rw [razShpilkaIsZero_eq_true_iff, generalToLayered_eq_toNoncommABP]
      refine eq_zero_of_coeff_ofFn (A.toNoncommABP (j + 1) hd).isHomogeneous_polynomial
        fun u => ?_
      have hlen : (FreeMonoid.ofFn u).toList.length = j + 1 := by simp [FreeMonoid.ofFn]
      rw [A.coeff_polynomial_toNoncommABP hd _ hlen, hzero, map_zero]

/-- **Raz–Shpilka deterministic equivalence test** for unlayered non-homogeneous
`GeneralNoncommABP K (Fin n)` of possibly different inner sizes. -/
def razShpilkaGeneralEquiv [DecidableEq K] {n : ℕ}
    (A B : GeneralNoncommABP K (Fin n)) : Bool :=
  razShpilkaGeneralIsZero (A.add (B.smul (-1)))

/-- **General non-commutative ABP equivalence correctness**:
`razShpilkaGeneralEquiv A B = true ↔ A.polynomial = B.polynomial`. -/
theorem razShpilkaGeneralEquiv_eq_true_iff [DecidableEq K] {n : ℕ}
    (A B : GeneralNoncommABP K (Fin n)) :
    razShpilkaGeneralEquiv A B = true ↔ A.polynomial = B.polynomial := by
  dsimp only [razShpilkaGeneralEquiv]
  rw [razShpilkaGeneralIsZero_eq_true_iff, GeneralNoncommABP.polynomial_add,
    GeneralNoncommABP.polynomial_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]

end GeneralAndFormula

end Cslib.Circuits.Arithmetic

namespace Cslib.Circuits

open Cslib.Circuits.Arithmetic

/-- Explicit computable translation from a non-commutative arithmetic formula
`Formula (arithSignature K) n` to a `GeneralNoncommABP K (Fin n)`. -/
@[expose] def Formula.toGeneralNoncommABP {K : Type*} [CommSemiring K] {n : ℕ} :
    Formula (arithSignature K) n → GeneralNoncommABP K (Fin n)
  | .input i => GeneralNoncommABP.ofVar i
  | .gate op args =>
    match op, args with
    | .const c, _ => GeneralNoncommABP.ofConst c
    | .add, args => (args 0).toGeneralNoncommABP.add (args 1).toGeneralNoncommABP
    | .mul, args => (args 0).toGeneralNoncommABP.mul (args 1).toGeneralNoncommABP

/-- Correctness of `Formula.toGeneralNoncommABP`: computes `F.noncommPolynomial`. -/
theorem Formula.polynomial_toGeneralNoncommABP {K : Type*} [CommSemiring K] {n : ℕ}
    (F : Formula (arithSignature K) n) :
    F.toGeneralNoncommABP.polynomial = F.noncommPolynomial := by
  induction F with
  | input i =>
    rw [Formula.toGeneralNoncommABP, GeneralNoncommABP.polynomial_ofVar,
      Formula.noncommPolynomial_input]
  | gate op args ih =>
    cases op with
    | const c =>
      rw [Formula.toGeneralNoncommABP, GeneralNoncommABP.polynomial_ofConst,
        Formula.noncommPolynomial_const]
    | add =>
      rw [Formula.toGeneralNoncommABP, GeneralNoncommABP.polynomial_add,
        Formula.noncommPolynomial_add, ih 0, ih 1]
    | mul =>
      rw [Formula.toGeneralNoncommABP, GeneralNoncommABP.polynomial_mul,
        Formula.noncommPolynomial_mul, ih 0, ih 1]

/-- Size bound for `Formula.toGeneralNoncommABP`: `inner ≤ F.size`. -/
theorem Formula.inner_toGeneralNoncommABP_le {K : Type*} [CommSemiring K] {n : ℕ}
    (F : Formula (arithSignature K) n) :
    F.toGeneralNoncommABP.inner ≤ F.size := by
  induction F with
  | input i => simp [Formula.toGeneralNoncommABP, GeneralNoncommABP.ofVar]
  | gate op args ih =>
    cases op with
    | const c => simp [Formula.toGeneralNoncommABP, GeneralNoncommABP.ofConst]
    | add =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [Formula.toGeneralNoncommABP, GeneralNoncommABP.add, Formula.size,
        Fin.sum_univ_two] at h0 h1 ⊢
      omega
    | mul =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [Formula.toGeneralNoncommABP, GeneralNoncommABP.mul, Formula.size,
        Fin.sum_univ_two] at h0 h1 ⊢
      omega

end Cslib.Circuits

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits FreeAlgebra
open scoped Matrix

/-- **Raz–Shpilka deterministic PIT** for non-commutative arithmetic formulas
`Formula (arithSignature K) n`. -/
@[expose] def razShpilkaFormulaIsZero {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (F : Formula (arithSignature K) n) : Bool :=
  razShpilkaGeneralIsZero F.toGeneralNoncommABP

/-- **Non-commutative formula PIT correctness**: `razShpilkaFormulaIsZero F = true` if and only
if `F.noncommPolynomial = 0`. -/
theorem razShpilkaFormulaIsZero_eq_true_iff {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (F : Formula (arithSignature K) n) :
    razShpilkaFormulaIsZero F = true ↔ F.noncommPolynomial = 0 := by
  rw [razShpilkaFormulaIsZero, razShpilkaGeneralIsZero_eq_true_iff,
    Formula.polynomial_toGeneralNoncommABP]

/-- **Raz–Shpilka deterministic equivalence test** for non-commutative arithmetic formulas. -/
@[expose] def razShpilkaFormulaEquiv {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (F G : Formula (arithSignature K) n) : Bool :=
  razShpilkaGeneralEquiv F.toGeneralNoncommABP G.toGeneralNoncommABP

/-- **Non-commutative formula equivalence correctness**:
`razShpilkaFormulaEquiv F G = true ↔ F.noncommPolynomial = G.noncommPolynomial`. -/
theorem razShpilkaFormulaEquiv_eq_true_iff {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (F G : Formula (arithSignature K) n) :
    razShpilkaFormulaEquiv F G = true ↔ F.noncommPolynomial = G.noncommPolynomial := by
  rw [razShpilkaFormulaEquiv, razShpilkaGeneralEquiv_eq_true_iff,
    Formula.polynomial_toGeneralNoncommABP, Formula.polynomial_toGeneralNoncommABP]

end Cslib.Circuits.Arithmetic

namespace FreeAlgebra

/-- The reversal anti-automorphism on `FreeAlgebra R X`, reversing every monomial word. -/
noncomputable def rev {R : Type*} [CommSemiring R] {X : Type*} (p : FreeAlgebra R X) :
    FreeAlgebra R X :=
  MulOpposite.unop (FreeAlgebra.lift R (fun x : X => MulOpposite.op (ι R x)) p)

private theorem rev_ι {R : Type*} [CommSemiring R] {X : Type*} (x : X) :
    (ι R x).rev = ι R x := by
  simp [rev, lift_ι_apply]

private theorem rev_one {R : Type*} [CommSemiring R] {X : Type*} :
    (1 : FreeAlgebra R X).rev = 1 := by
  simp [rev]

private theorem rev_add {R : Type*} [CommSemiring R] {X : Type*} (a b : FreeAlgebra R X) :
    (a + b).rev = a.rev + b.rev := by
  simp [rev]

private theorem rev_smul {R : Type*} [CommSemiring R] {X : Type*} (r : R) (a : FreeAlgebra R X) :
    (r • a).rev = r • a.rev := by
  simp [rev]

private theorem rev_sum {R : Type*} [CommSemiring R] {X ι : Type*} (s : Finset ι)
    (f : ι → FreeAlgebra R X) :
    (∑ i ∈ s, f i).rev = ∑ i ∈ s, (f i).rev := by
  simp [rev, map_sum]

private theorem rev_mul {R : Type*} [CommSemiring R] {X : Type*} (a b : FreeAlgebra R X) :
    (a * b).rev = b.rev * a.rev := by
  simp [rev, map_mul]

private theorem rev_rev {R : Type*} [CommSemiring R] {X : Type*} (a : FreeAlgebra R X) :
    a.rev.rev = a := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [rev, AlgHom.commutes]
  | grade1 x => simp [rev_ι]
  | mul a b iha ihb => rw [rev_mul, rev_mul, iha, ihb]
  | add a b iha ihb => rw [rev_add, rev_add, iha, ihb]

private noncomputable def revEquiv (R X : Type*) [CommSemiring R] :
    FreeAlgebra R X ≃ₗ[R] FreeAlgebra R X where
  toFun := rev
  map_add' := rev_add
  map_smul' := rev_smul
  invFun := rev
  left_inv := rev_rev
  right_inv := rev_rev

end FreeAlgebra

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits FreeAlgebra
open scoped Matrix

/-! ### Part 4: Constructive Nisan-optimal non-commutative ABP minimization -/

section Minimization

variable {K : Type*} [Field K]

private theorem linearIndependent_rev_iff {K X ι : Type*} [CommRing K]
    (v : ι → FreeAlgebra K X) :
    LinearIndependent K (fun i => (v i).rev) ↔ LinearIndependent K v :=
  (FreeAlgebra.revEquiv K X).toLinearMap.linearIndependent_iff (FreeAlgebra.revEquiv K X).ker

/-- Reversed layered `NoncommABP` computing `A.polynomial.rev`: reverses layer
order `k ↦ d - k` and transposes each edge-weight matrix. -/
@[expose] def NoncommABP.reverse {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
    (A : NoncommABP R X d) : NoncommABP R X d where
  width k := A.width (d - k)
  width_zero := by simpa using A.width_deg
  width_deg := by simpa using A.width_zero
  weight k x := Matrix.of fun i j =>
    if hk : k < d then
      A.weight (d - 1 - k) x
        (Fin.cast (congrArg A.width (by omega)) j)
        (Fin.cast (congrArg A.width (by omega)) i)
    else 0

private theorem suf_cast {R X : Type*} [CommSemiring R] [Fintype X] {d m₁ m₂ r : ℕ}
    (A : NoncommABP R X d) (hm : m₁ = m₂) (i : Fin (A.width m₁)) :
    A.suf m₁ r i = A.suf m₂ r (Fin.cast (congrArg A.width hm) i) := by
  subst hm
  rfl

private theorem suf_cast_len {R X : Type*} [CommSemiring R] [Fintype X] {d m r₁ r₂ : ℕ}
    (A : NoncommABP R X d) (hr : r₁ = r₂) (i : Fin (A.width m)) :
    A.suf m r₁ i = A.suf m r₂ i := by
  subst hr
  rfl

private theorem edge_cast {R X : Type*} [CommSemiring R] [Fintype X] {d k₁ k₂ : ℕ}
    (A : NoncommABP R X d) (hk : k₁ = k₂)
    (i : Fin (A.width k₁)) (j : Fin (A.width (k₁ + 1))) :
    A.edge k₁ i j = A.edge k₂ (Fin.cast (congrArg A.width hk) i)
      (Fin.cast (congrArg A.width (congrArg (· + 1) hk)) j) := by
  subst hk
  rfl

private theorem reverse_edge {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) {k : ℕ} (hk : k < d)
    (i : Fin (A.reverse.width k)) (j : Fin (A.reverse.width (k + 1)))
    (i' : Fin (A.width (d - (k + 1) + 1))) (j' : Fin (A.width (d - (k + 1))))
    (hi : i.val = i'.val) (hj : j.val = j'.val) :
    A.reverse.edge k i j = A.edge (d - (k + 1)) j' i' := by
  have hsub : d - 1 - k = d - (k + 1) := by omega
  have hw_eq : A.reverse.edge k i j =
      A.edge (d - 1 - k)
        (Fin.cast (congrArg A.width (by omega : d - (k + 1) = d - 1 - k)) j)
        (Fin.cast (congrArg A.width (by omega : d - k = d - 1 - k + 1)) i) := by
    simp only [NoncommABP.edge]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hw : A.reverse.weight k x i j =
        A.weight (d - 1 - k) x
          (Fin.cast (congrArg A.width (by omega : d - (k + 1) = d - 1 - k)) j)
          (Fin.cast (congrArg A.width (by omega : d - k = d - 1 - k + 1)) i) := by
      change (if h : k < d then A.weight (d - 1 - k) x _ _ else 0) = _
      simp only [hk, ↓reduceDIte]
    rw [hw]
  rw [hw_eq, edge_cast A hsub]
  congr 1
  · exact Fin.ext hj
  · exact Fin.ext hi

private theorem reverse_edge_rev {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d k m : ℕ}
    (A : NoncommABP R X d) (hk : k < d) (hm : d - (k + 1) = m)
    (i : Fin (A.reverse.width k)) (j : Fin (A.reverse.width (k + 1)))
    (i' : Fin (A.width (m + 1))) (j' : Fin (A.width m))
    (hi : i.val = i'.val) (hj : j.val = j'.val) :
    A.reverse.edge k i j = A.edge m j' i' := by
  subst hm
  exact reverse_edge A hk i j i' j' hi hj

private theorem rev_edge {R : Type*} [CommSemiring R] {X : Type*} [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) (k : ℕ) (i : Fin (A.width k)) (j : Fin (A.width (k + 1))) :
    (A.edge k i j).rev = A.edge k i j := by
  simp only [NoncommABP.edge, FreeAlgebra.rev_sum, FreeAlgebra.rev_smul, FreeAlgebra.rev_ι]

private theorem reverse_pre_eq_rev_suf {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) :
    ∀ (k : ℕ), k ≤ d → ∀ (i : Fin (A.reverse.width k)) (i' : Fin (A.width (d - k))),
      i.val = i'.val → A.reverse.pre k i = (A.suf (d - k) k i').rev := by
  intro k
  induction k with
  | zero =>
    intro _ i i' _
    rw [NoncommABP.pre_zero, A.suf_zero, FreeAlgebra.rev_one]
  | succ k ih =>
    intro hk j j' hj
    have hk_lt : k < d := Nat.lt_of_succ_le hk
    have hidx : d - (k + 1) + 1 = d - k := by omega
    rw [NoncommABP.pre_succ, A.suf_succ, FreeAlgebra.rev_sum]
    let e : Fin (A.width (d - (k + 1) + 1)) ≃ Fin (A.reverse.width k) :=
      (Fin.castOrderIso (congrArg A.width hidx)).toEquiv
    rw [← Fintype.sum_equiv e
      (fun i => (A.edge (d - (k + 1)) j' i * A.suf (d - (k + 1) + 1) k i).rev)
      (fun i => A.reverse.pre k i * A.reverse.edge k i j)
      (fun i => ?_)]
    rw [FreeAlgebra.rev_mul, rev_edge]
    have hpre_i : A.reverse.pre k (e i) = (A.suf (d - (k + 1) + 1) k i).rev := by
      rw [suf_cast A hidx i]
      exact ih (Nat.le_of_lt hk_lt) (e i) _ rfl
    have hedge_i : A.reverse.edge k (e i) j = A.edge (d - (k + 1)) j' i :=
      reverse_edge A hk_lt (e i) j i j' rfl hj
    rw [hpre_i, hedge_i]

private theorem reverse_suf_eq_rev_pre {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) :
    ∀ (m : ℕ), m ≤ d → ∀ (i : Fin (A.reverse.width (d - m))) (i' : Fin (A.width m)),
      i.val = i'.val → A.reverse.suf (d - m) m i = (A.pre m i').rev := by
  intro m
  induction m with
  | zero =>
    intro _ i i' _
    rw [NoncommABP.suf_zero, A.pre_zero, FreeAlgebra.rev_one]
  | succ m ih =>
    intro hm i i' hi
    have hm_lt : m < d := Nat.lt_of_succ_le hm
    have hstep : d - (m + 1) + 1 = d - m := by omega
    rw [NoncommABP.suf_succ, A.pre_succ, FreeAlgebra.rev_sum]
    let e : Fin (A.width m) ≃ Fin (A.reverse.width (d - (m + 1) + 1)) :=
      (Fin.castOrderIso (show A.width m = A.reverse.width (d - (m + 1) + 1) by
        dsimp [NoncommABP.reverse]
        exact congrArg A.width (by omega))).toEquiv
    rw [← Fintype.sum_equiv e.symm
      (fun j => A.reverse.edge (d - (m + 1)) i j * A.reverse.suf (d - (m + 1) + 1) m j)
      (fun j => (A.pre m j * A.edge m j i').rev)
      (fun j => ?_)]
    rw [FreeAlgebra.rev_mul, rev_edge]
    have ihj : A.reverse.suf (d - (m + 1) + 1) m j = (A.pre m (e.symm j)).rev := by
      rw [suf_cast A.reverse hstep j]
      exact ih (Nat.le_of_lt hm_lt) _ (e.symm j) (by simp [e])
    have hedg : A.reverse.edge (d - (m + 1)) i j = A.edge m (e.symm j) i' :=
      reverse_edge_rev A (by omega : d - (m + 1) < d) (by omega) i j i' (e.symm j) hi
        (by simp [e])
    rw [ihj, hedg]

theorem polynomial_reverse {R : Type*} [CommRing R] {X : Type*} [Fintype X] {d : ℕ}
    (A : NoncommABP R X d) :
    A.reverse.polynomial = A.polynomial.rev := by
  let sinkR : Fin (A.reverse.width d) := ⟨0, A.reverse.width_deg.symm ▸ Nat.zero_lt_one⟩
  let srcA : Fin (A.width 0) := ⟨0, A.width_zero.symm ▸ Nat.zero_lt_one⟩
  rw [polynomial_eq_pre_deg A.reverse, polynomial_eq_suf_zero A]
  have hpre := reverse_pre_eq_rev_suf A d le_rfl sinkR
    (Fin.cast (congrArg A.width (Nat.sub_self d).symm) srcA) rfl
  have hsuf_eq : A.suf (d - d) d (Fin.cast (congrArg A.width (Nat.sub_self d).symm) srcA) =
      A.suf 0 d srcA := by
    rw [suf_cast A (Nat.sub_self d)]
    congr 1
  rwa [hsuf_eq] at hpre

/-- Layer width schedule for forward spanning-basis compression `forwardCompress`. -/
@[expose] def forwardWidth [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = d then 1 else (razShpilkaLayerAt A k).1.length

/-- Target vertex index in `A` for layer `m` of `forwardCompress`. -/
@[expose] def forwardTarget [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (m : ℕ) (j : ℕ) : ℕ :=
  if m = 0 ∨ m = d then 0 else (razShpilkaLayerAt A m).1.getD j 0

/-- Edge weight helper for `forwardCompress`. -/
@[expose] def forwardWeight [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k : ℕ) (x : Fin n) (i : Fin (forwardWidth A k)) (j : Fin (forwardWidth A (k + 1))) : K :=
  if _hk : k < d then
    let tgt := forwardTarget A (k + 1) j.val
    if htgt : tgt < A.width (k + 1) then
      if hk0 : k = 0 then
        if hw0 : 0 < A.width 0 then
          A.weight 0 x ⟨0, hw0⟩ ⟨tgt, hk0 ▸ htgt⟩
        else 0
      else
        ∑ l : Fin (A.width k),
          ((razShpilkaLayerAt A k).2.getD l.val []).getD i.val 0 *
            A.weight k x l ⟨tgt, htgt⟩
    else 0
  else 0

/-- Forward spanning-basis compression of `A`: eliminates redundant prefix states layer by layer
using `razShpilkaLayerAt`, preserving `polynomial` while making every layer `k < d` linearly
independent. -/
@[expose] def forwardCompress [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    NoncommABP K (Fin n) d where
  width := forwardWidth A
  width_zero := by simp [forwardWidth]
  width_deg := by
    by_cases hd : d = 0 <;> simp [forwardWidth, hd]
  weight k x := Matrix.of (forwardWeight A k x)

private theorem razShpilkaLayerAt_inv [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k : ℕ) (hk : k ≤ d) :
    LayerProp A k (razShpilkaLayerAt A k) :=
  razShpilka_inv A k hk

private theorem forwardTarget_lt [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {m : ℕ} (hm : m ≤ d) (j : Fin (forwardWidth A m)) :
    forwardTarget A m j.val < A.width m := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [forwardTarget, A.width_zero]
  · by_cases hmd : m = d
    · subst hmd
      simp [forwardTarget, hm0, A.width_deg]
    · have hinv := razShpilkaLayerAt_inv A m hm
      rcases hinv with ⟨_, hmem, _, _, _⟩
      have hj_lt : j.val < (razShpilkaLayerAt A m).1.length := by
        simpa [forwardWidth, hm0, hmd] using j.isLt
      simp only [forwardTarget, hm0, hmd, or_self, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj_lt, Option.getD_some]
      exact hmem _ (List.getElem_mem hj_lt)

private theorem forwardTarget_mid [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk0 : k ≠ 0) (hkd : k ≠ d) {j : ℕ}
    (hj : j < (razShpilkaLayerAt A k).1.length) :
    forwardTarget A k j = (razShpilkaLayerAt A k).1[j] := by
  simp [forwardTarget, hk0, hkd, List.getD_eq_getElem?_getD, hj]

private theorem forwardCompress_width_mid [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk0 : k ≠ 0) (hkd : k ≠ d) :
    (forwardCompress A).width k = (razShpilkaLayerAt A k).1.length := by
  change forwardWidth A k = _
  simp [forwardWidth, hk0, hkd]

private theorem razShpilkaLayerAt_bound [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk : k ≤ d) (a : Fin (razShpilkaLayerAt A k).1.length) :
    (razShpilkaLayerAt A k).1[a.val] < A.width k :=
  (razShpilkaLayerAt_inv A k hk).2.1 _ (List.getElem_mem a.isLt)

private theorem forwardCompress_pre_succ_pos [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk0 : k ≠ 0) (hk : k + 1 ≤ d)
    (hpre_k : ∀ i : Fin ((forwardCompress A).width k),
      (forwardCompress A).pre k i =
        A.pre k ⟨forwardTarget A k i.val, forwardTarget_lt A (by omega) i⟩)
    (j : Fin ((forwardCompress A).width (k + 1))) :
    (forwardCompress A).pre (k + 1) j =
      A.pre (k + 1) ⟨forwardTarget A (k + 1) j.val, forwardTarget_lt A hk j⟩ := by
  have hk_lt : k < d := Nat.lt_of_succ_le hk
  have hbound_k := razShpilkaLayerAt_bound A (Nat.le_of_lt hk_lt)
  obtain ⟨_, hspan_k, _⟩ := (razShpilkaLayerAt_inv A k (Nat.le_of_lt hk_lt)).2.2.2.2 hbound_k
  have htgt := forwardTarget_lt A hk j
  let e : Fin ((forwardCompress A).width k) ≃ Fin (razShpilkaLayerAt A k).1.length :=
    (Fin.castOrderIso (forwardCompress_width_mid A hk0 (Nat.ne_of_lt hk_lt))).toEquiv
  rw [NoncommABP.pre_succ, A.pre_succ, ← Fintype.sum_equiv e.symm
    (fun i => A.pre k ⟨(razShpilkaLayerAt A k).1[i.val], hbound_k i⟩ *
      (forwardCompress A).edge k (e.symm i) j) _
    (fun i => by
      rw [hpre_k (e.symm i)]
      exact congrArg (fun u => A.pre k u * _)
        (Fin.ext (forwardTarget_mid A hk0 (Nat.ne_of_lt hk_lt) i.isLt)).symm)]
  have hstep1 :
      ∑ i : Fin (razShpilkaLayerAt A k).1.length,
          A.pre k ⟨(razShpilkaLayerAt A k).1[i.val], hbound_k i⟩ *
            (forwardCompress A).edge k (e.symm i) j =
        ∑ i : Fin (razShpilkaLayerAt A k).1.length, ∑ x : Fin n, ∑ l : Fin (A.width k),
          A.pre k ⟨(razShpilkaLayerAt A k).1[i.val], hbound_k i⟩ *
            (((razShpilkaLayerAt A k).2.getD l.val []).getD i.val 0 *
              A.weight k x l ⟨forwardTarget A (k + 1) j.val, htgt⟩) • ι K x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [NoncommABP.edge]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hw : (forwardCompress A).weight k x (e.symm i) j =
        ∑ l : Fin (A.width k), ((razShpilkaLayerAt A k).2.getD l.val []).getD i.val 0 *
          A.weight k x l ⟨forwardTarget A (k + 1) j.val, htgt⟩ := by
      change forwardWeight A k x (e.symm i) j = _
      simp only [forwardWeight, hk_lt, htgt, hk0, ↓reduceDIte]
      rfl
    rw [hw, Finset.sum_smul, Finset.mul_sum]
  rw [hstep1, Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hspan_k l, NoncommABP.edge, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_smul, ← mul_smul_comm]

private theorem forwardCompress_pre_eq [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    ∀ (k : ℕ) (hk : k ≤ d) (i : Fin ((forwardCompress A).width k)),
      (forwardCompress A).pre k i =
        A.pre k ⟨forwardTarget A k i.val, forwardTarget_lt A hk i⟩ := by
  intro k
  induction k with
  | zero =>
    intro _ i
    rw [NoncommABP.pre_zero, A.pre_zero]
  | succ k ih =>
    intro hk j
    by_cases hk0 : k = 0
    · subst hk0
      have htgt := forwardTarget_lt A hk j
      let sF : Fin ((forwardCompress A).width 0) :=
        ⟨0, (forwardCompress A).width_zero.symm ▸ Nat.zero_lt_one⟩
      let sA : Fin (A.width 0) := ⟨0, A.width_zero.symm ▸ Nat.zero_lt_one⟩
      rw [NoncommABP.pre_succ, A.pre_succ, sum_fin_of_eq_one (forwardCompress A).width_zero,
        sum_fin_of_eq_one A.width_zero, NoncommABP.pre_zero, A.pre_zero, one_mul, one_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hw : (forwardCompress A).weight 0 x sF j =
          A.weight 0 x sA ⟨forwardTarget A 1 j.val, htgt⟩ := by
        change forwardWeight A 0 x sF j = _
        simp [forwardWeight, Nat.lt_of_succ_le hk, htgt, sA, A.width_zero]
      rw [hw]
    · exact forwardCompress_pre_succ_pos A hk0 hk (ih (by omega)) j

theorem forwardCompress_polynomial [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    (forwardCompress A).polynomial = A.polynomial := by
  rw [polynomial_eq_pre_deg (forwardCompress A), polynomial_eq_pre_deg A,
    forwardCompress_pre_eq A d le_rfl]
  congr 1
  ext
  simp [forwardTarget]

private theorem forwardCompress_linearIndependent_pre [DecidableEq K] {n d : ℕ}
    (A : NoncommABP K (Fin n) d) {k : ℕ} (hk : k < d) :
    LinearIndependent K ((forwardCompress A).pre k) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [Fintype.linearIndependent_iff]
    intro g hs i
    rw [sum_fin_of_eq_one (forwardCompress A).width_zero, NoncommABP.pre_zero, Algebra.smul_def,
      mul_one] at hs
    have h0 : g ⟨0, (forwardCompress A).width_zero.symm ▸ Nat.zero_lt_one⟩ = 0 := by
      simpa only [FreeAlgebra.coeff_algebraMap, Finsupp.single_eq_same, map_zero] using
        congrArg (coeff (1 : FreeMonoid (Fin n))) hs
    exact (Fin.ext (Nat.lt_one_iff.mp ((forwardCompress A).width_zero ▸ i.isLt)) :
      i = ⟨0, (forwardCompress A).width_zero.symm ▸ Nat.zero_lt_one⟩) ▸ h0
  · have hbound := razShpilkaLayerAt_bound A (Nat.le_of_lt hk)
    obtain ⟨hlin, _, _⟩ := (razShpilkaLayerAt_inv A k (Nat.le_of_lt hk)).2.2.2.2 hbound
    have hwk := forwardCompress_width_mid A hk0 (Nat.ne_of_lt hk)
    let e : Fin ((forwardCompress A).width k) ≃ Fin (razShpilkaLayerAt A k).1.length :=
      (Fin.castOrderIso hwk).toEquiv
    have hpre : (forwardCompress A).pre k =
        (fun a : Fin (razShpilkaLayerAt A k).1.length =>
          A.pre k ⟨(razShpilkaLayerAt A k).1[a.val], hbound a⟩) ∘ e := funext fun i => by
      rw [forwardCompress_pre_eq A k (Nat.le_of_lt hk) i]
      exact congrArg (A.pre k)
        (Fin.ext (forwardTarget_mid A hk0 (Nat.ne_of_lt hk) (hwk ▸ i.isLt)))
    rw [hpre]
    exact hlin.comp e e.injective

/-- Constructive Nisan-optimal minimization of a layered homogeneous `NoncommABP K (Fin n) d`:
runs forward spanning-basis compression, reverses, compresses prefixes (which are original
suffixes), and reverses back. -/
@[expose] def minimizeNoncommABP [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    NoncommABP K (Fin n) d :=
  if _ : 1 ≤ d then (forwardCompress (forwardCompress A).reverse).reverse else A

theorem minimizeNoncommABP_polynomial [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    (minimizeNoncommABP A).polynomial = A.polynomial := by
  dsimp only [minimizeNoncommABP]
  split_ifs
  · rw [polynomial_reverse, forwardCompress_polynomial, polynomial_reverse, FreeAlgebra.rev_rev,
      forwardCompress_polynomial]
  · rfl

theorem minimizeNoncommABP_width_le [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk : k ≤ d) : (minimizeNoncommABP A).width k ≤ A.width k := by
  have hfwd_le : ∀ {C : NoncommABP K (Fin n) d} {m : ℕ}, m ≤ d →
      (forwardCompress C).width m ≤ C.width m := by
    intro C m hm
    change forwardWidth C m ≤ C.width m
    by_cases hm0 : m = 0
    · subst hm0
      simp [forwardWidth, C.width_zero]
    · by_cases hmd : m = d
      · subst hmd
        simp [forwardWidth, hm0, C.width_deg]
      · have hinv := razShpilkaLayerAt_inv C m hm
        rcases hinv with ⟨hlen, _, _, _, _⟩
        simpa [forwardWidth, hm0, hmd] using hlen
  dsimp only [minimizeNoncommABP]
  split_ifs
  · change (forwardCompress (forwardCompress A).reverse).width (d - k) ≤ A.width k
    have h1 := hfwd_le (C := (forwardCompress A).reverse) (m := d - k) (by omega)
    have h2 : (forwardCompress A).reverse.width (d - k) = (forwardCompress A).width k := by
      simp [NoncommABP.reverse, show d - (d - k) = k by omega]
    exact h1.trans (h2 ▸ hfwd_le hk)
  · exact le_rfl

private theorem nisanMatrix_forwardCompress_rhs_eq [DecidableEq K] {n d : ℕ}
    (A : NoncommABP K (Fin n) d) {k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    (u : Fin k → Fin n) (v : Fin (d - k) → Fin n) :
    ∑ i : Fin ((forwardCompress A).width k),
        coeff (FreeMonoid.ofFn u) ((forwardCompress A).pre k i) *
          coeff (FreeMonoid.ofFn v) (∑ l : Fin (A.width k),
            ((razShpilkaLayerAt A k).2.getD l.val []).getD i.val 0 • A.suf k (d - k) l) =
      nisanMatrix k (d - k) A.polynomial u v := by
  have hbound := razShpilkaLayerAt_bound A (Nat.le_of_lt hkd)
  obtain ⟨_, hspan, _⟩ := (razShpilkaLayerAt_inv A k (Nat.le_of_lt hkd)).2.2.2.2 hbound
  have hwk := forwardCompress_width_mid A (Nat.ne_of_gt hk0) (Nat.ne_of_lt hkd)
  rw [A.nisanMatrix_eq_mul k (d - k) (by omega), Matrix.mul_apply]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hpre_l : coeff (FreeMonoid.ofFn u) (A.pre k l) =
      ∑ i : Fin ((forwardCompress A).width k),
        ((razShpilkaLayerAt A k).2.getD l.val []).getD i.val 0 *
          coeff (FreeMonoid.ofFn u) ((forwardCompress A).pre k i) := by
    let e : Fin ((forwardCompress A).width k) ≃ Fin (razShpilkaLayerAt A k).1.length :=
      (Fin.castOrderIso hwk).toEquiv
    rw [hspan l, map_sum, ← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, forwardCompress_pre_eq A k (Nat.le_of_lt hkd) (e.symm i)]
    have hidx_eq : (⟨forwardTarget A k (e.symm i).val,
        forwardTarget_lt A (Nat.le_of_lt hkd) (e.symm i)⟩ : Fin (A.width k)) =
        ⟨(razShpilkaLayerAt A k).1[i.val], hbound i⟩ :=
      Fin.ext (forwardTarget_mid A (Nat.ne_of_gt hk0) (Nat.ne_of_lt hkd) i.isLt)
    rw [hidx_eq]
    rfl
  change _ = coeff (FreeMonoid.ofFn u) (A.pre k l) * coeff (FreeMonoid.ofFn v) (A.suf k (d - k) l)
  rw [hpre_l, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem forwardCompress_suf_eq [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) (a : Fin ((forwardCompress A).width k)) :
    (forwardCompress A).suf k (d - k) a =
      ∑ l : Fin (A.width k),
        ((razShpilkaLayerAt A k).2.getD l.val []).getD a.val 0 • A.suf k (d - k) l := by
  have hlin := forwardCompress_linearIndependent_pre A hkd
  let rhsVec : Fin ((forwardCompress A).width k) → FreeAlgebra K (Fin n) := fun i =>
    ∑ l : Fin (A.width k),
      ((razShpilkaLayerAt A k).2.getD l.val []).getD i.val 0 • A.suf k (d - k) l
  have hrhs_hom : ∀ i, (rhsVec i).IsHomogeneous (d - k) := fun i =>
    FreeAlgebra.IsHomogeneous.sum _ _ fun l _ =>
      FreeAlgebra.IsHomogeneous.smul _ (A.isHomogeneous_suf k (d - k) l)
  have hcoeff_eq : ∀ (v : Fin (d - k) → Fin n) (i : Fin ((forwardCompress A).width k)),
      coeff (FreeMonoid.ofFn v) ((forwardCompress A).suf k (d - k) i) =
        coeff (FreeMonoid.ofFn v) (rhsVec i) := by
    intro v
    let δ : Fin ((forwardCompress A).width k) → K := fun i =>
      coeff (FreeMonoid.ofFn v) ((forwardCompress A).suf k (d - k) i) -
        coeff (FreeMonoid.ofFn v) (rhsVec i)
    have hdiff_hom : (∑ i : Fin ((forwardCompress A).width k),
        δ i • (forwardCompress A).pre k i).IsHomogeneous k :=
      FreeAlgebra.IsHomogeneous.sum _ _ fun i _ =>
        FreeAlgebra.IsHomogeneous.smul _ ((forwardCompress A).isHomogeneous_pre k i)
    have hdiff_coeff : ∀ u : Fin k → Fin n,
        coeff (FreeMonoid.ofFn u)
          (∑ i : Fin ((forwardCompress A).width k), δ i • (forwardCompress A).pre k i) = 0 := by
      intro u
      have h1 : ∑ i : Fin ((forwardCompress A).width k),
            coeff (FreeMonoid.ofFn u) ((forwardCompress A).pre k i) *
              coeff (FreeMonoid.ofFn v) ((forwardCompress A).suf k (d - k) i) =
          nisanMatrix k (d - k) (forwardCompress A).polynomial u v := by
        rw [(forwardCompress A).nisanMatrix_eq_mul k (d - k) (by omega), Matrix.mul_apply]
        rfl
      have h2 := nisanMatrix_forwardCompress_rhs_eq A hk0 hkd u v
      simp only [δ, map_sum, map_smul, smul_eq_mul]
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm _ (coeff (FreeMonoid.ofFn u) _)]
      rw [h1, h2, forwardCompress_polynomial, sub_self]
    have hzero := eq_zero_of_coeff_ofFn hdiff_hom hdiff_coeff
    intro i
    exact sub_eq_zero.mp
      ((linearIndependent_iff'.mp hlin) Finset.univ δ hzero i (Finset.mem_univ _))
  suffices hdiff : (forwardCompress A).suf k (d - k) a + (-1 : K) • rhsVec a = 0 by
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hdiff
    exact hdiff
  exact eq_zero_of_coeff_ofFn (k := d - k)
    (FreeAlgebra.IsHomogeneous.add ((forwardCompress A).isHomogeneous_suf k (d - k) a)
      (FreeAlgebra.IsHomogeneous.smul _ (hrhs_hom a)))
    fun v => by
      rw [map_add, map_smul, smul_eq_mul, hcoeff_eq v a]
      ring

private theorem rank_mul_eq_width_of_linearIndependent {K R C : Type*} [Field K]
    [Finite C] {r : ℕ}
    (P : Matrix R (Fin r) K) (S : Matrix (Fin r) C K)
    (hP : Function.Injective P.mulVecLin) (hST : Function.Injective Sᵀ.mulVecLin) :
    (P * S).rank = r := by
  have := Fintype.ofFinite C
  have hrP : P.rank = r := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hP,
      Module.finrank_fin_fun]
  have hrST : Sᵀ.rank = r := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hST,
      Module.finrank_fin_fun]
  have hrS : Module.finrank K (LinearMap.range S.mulVecLin) =
      Module.finrank K (Fin r → K) := by
    rw [Matrix.finrank_range_mulVecLin, ← Matrix.rank_transpose, hrST, Module.finrank_fin_fun]
  have hS_top : LinearMap.range S.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrS
  rw [← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_mul, LinearMap.range_comp, hS_top,
    Submodule.map_top, Matrix.finrank_range_mulVecLin]
  exact hrP

private theorem nisanMatrix_rank_eq_of_li {n d k : ℕ} {M : NoncommABP K (Fin n) d}
    (hkd : k + (d - k) = d) (hpre : LinearIndependent K (M.pre k))
    (hsuf : LinearIndependent K (M.suf k (d - k))) :
    (nisanMatrix k (d - k) M.polynomial).rank = M.width k := by
  rw [M.nisanMatrix_eq_mul k (d - k) hkd]
  refine rank_mul_eq_width_of_linearIndependent _ _ ?_ ?_
  · intro c₁ c₂ hc
    have hc0 : (Matrix.of fun (u : Fin k → Fin n) (l : Fin (M.width k)) =>
        coeff (FreeMonoid.ofFn u) (M.pre k l)).mulVecLin (c₁ - c₂) = 0 := by
      rw [map_sub, hc, sub_self]
    have hhom : (∑ l : Fin (M.width k), (c₁ - c₂) l • M.pre k l).IsHomogeneous k :=
      FreeAlgebra.IsHomogeneous.sum _ _ fun l _ =>
        FreeAlgebra.IsHomogeneous.smul _ (M.isHomogeneous_pre k l)
    have hcoeff : ∀ u : Fin k → Fin n,
        coeff (FreeMonoid.ofFn u) (∑ l : Fin (M.width k), (c₁ - c₂) l • M.pre k l) = 0 := by
      intro u
      have hu := congrFun hc0 u
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, map_sum, map_smul,
        smul_eq_mul, mul_comm] using hu
    have hzero := eq_zero_of_coeff_ofFn hhom hcoeff
    funext l
    exact sub_eq_zero.mp ((linearIndependent_iff'.mp hpre) Finset.univ (c₁ - c₂) hzero l
      (Finset.mem_univ _))
  · intro c₁ c₂ hc
    have hc0 : (Matrix.of fun (l : Fin (M.width k)) (v : Fin (d - k) → Fin n) =>
        coeff (FreeMonoid.ofFn v) (M.suf k (d - k) l))ᵀ.mulVecLin (c₁ - c₂) = 0 := by
      rw [map_sub, hc, sub_self]
    have hhom : (∑ l : Fin (M.width k), (c₁ - c₂) l • M.suf k (d - k) l).IsHomogeneous (d - k) :=
      FreeAlgebra.IsHomogeneous.sum _ _ fun l _ =>
        FreeAlgebra.IsHomogeneous.smul _ (M.isHomogeneous_suf k (d - k) l)
    have hcoeff : ∀ v : Fin (d - k) → Fin n,
        coeff (FreeMonoid.ofFn v) (∑ l : Fin (M.width k), (c₁ - c₂) l • M.suf k (d - k) l) = 0 := by
      intro v
      have hv := congrFun hc0 v
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        map_sum, map_smul, smul_eq_mul, mul_comm] using hv
    have hzero := eq_zero_of_coeff_ofFn hhom hcoeff
    funext l
    exact sub_eq_zero.mp ((linearIndependent_iff'.mp hsuf) Finset.univ (c₁ - c₂) hzero l
      (Finset.mem_univ _))

private theorem reverse_pre_rev {R X : Type*} [CommRing R] [Fintype X] {d k m : ℕ}
    (A : NoncommABP R X d) (hk : k ≤ d) (hdk : d - k = m)
    (i : Fin (A.reverse.width k)) (i' : Fin (A.width m)) (hi : i.val = i'.val) :
    A.reverse.pre k i = (A.suf m k i').rev := by
  subst hdk
  exact reverse_pre_eq_rev_suf A k hk i i' hi

private theorem reverse_suf_rev {R X : Type*} [CommRing R] [Fintype X] {d m k₂ : ℕ}
    (A : NoncommABP R X d) (hm : m ≤ d) (hk : d - m = k₂)
    (i : Fin (A.reverse.width k₂)) (i' : Fin (A.width m)) (hi : i.val = i'.val) :
    A.reverse.suf k₂ m i = (A.pre m i').rev := by
  subst hk
  exact reverse_suf_eq_rev_pre A m hm i i' hi

private theorem rank_pos_of_entry_ne_zero {K R C : Type*} [Field K]
    [Finite C] (M : Matrix R C K) (r : R) (c : C) (hrc : M r c ≠ 0) :
    0 < M.rank := by
  classical
  have := Fintype.ofFinite C
  have hnz : M.mulVecLin (Pi.single c 1) r ≠ 0 := by
    simp [hrc]
  have hnt : Nontrivial (LinearMap.range M.mulVecLin) :=
    ⟨⟨⟨M.mulVecLin (Pi.single c 1), LinearMap.mem_range_self _ _⟩, 0,
      fun h => hnz (congrFun (congrArg Subtype.val h) r)⟩⟩
  rw [← Matrix.finrank_range_mulVecLin]
  exact Module.finrank_pos_iff.mpr hnt

private theorem forwardCompress_linearIndependent_suf [DecidableEq K] {n d : ℕ}
    (B : NoncommABP K (Fin n) d) {m : ℕ} (hm0 : 0 < m) (hmd : m < d)
    (hB_suf : LinearIndependent K (B.suf m (d - m))) :
    LinearIndependent K ((forwardCompress B).suf m (d - m)) := by
  let B1 := forwardCompress B
  rw [Fintype.linearIndependent_iff]
  intro c hs a
  have hsum_eq : ∑ a' : Fin (B1.width m), c a' • B1.suf m (d - m) a' =
      ∑ l : Fin (B.width m),
        (∑ a' : Fin (B1.width m), c a' * ((razShpilkaLayerAt B m).2.getD l.val []).getD a'.val 0) •
          B.suf m (d - m) l := by
    dsimp only [B1]
    simp_rw [forwardCompress_suf_eq B hm0 hmd, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_smul ..).symm
  rw [hsum_eq] at hs
  have hl0 := Fintype.linearIndependent_iff.mp hB_suf _ hs
  have hbound := razShpilkaLayerAt_bound B (Nat.le_of_lt hmd)
  obtain ⟨_, _, hpiv⟩ := (razShpilkaLayerAt_inv B m (Nat.le_of_lt hmd)).2.2.2.2 hbound
  let e : Fin (B1.width m) ≃ Fin (razShpilkaLayerAt B m).1.length :=
    (Fin.castOrderIso (forwardCompress_width_mid B (Nat.ne_of_gt hm0) (Nat.ne_of_lt hmd))).toEquiv
  have hzero := hl0 ⟨(razShpilkaLayerAt B m).1[(e a).val], hbound (e a)⟩
  rw [Finset.sum_eq_single a] at hzero
  · have hdiag := hpiv (e a) (e a)
    change ((razShpilkaLayerAt B m).2.getD (razShpilkaLayerAt B m).1[(e a).val] []).getD a.val 0 =
      if a.val = a.val then 1 else 0 at hdiag
    simp only [↓reduceIte] at hdiag
    rw [hdiag, mul_one] at hzero
    exact hzero
  · intro a' _ hne
    have hp := hpiv (e a') (e a)
    have hval_ne : (e a').val ≠ (e a).val := fun h => hne (Fin.ext h)
    simp only [hval_ne, ↓reduceIte] at hp
    change c a' * ((razShpilkaLayerAt B m).2.getD _ []).getD (e a').val 0 = 0
    rw [hp, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem minimizeNoncommABP_width_eq_rank_mid [DecidableEq K] {n d : ℕ}
    (A : NoncommABP K (Fin n) d) (hd : 1 ≤ d) {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    (minimizeNoncommABP A).width k = (nisanMatrix k (d - k) A.polynomial).rank := by
  let A1 := forwardCompress A
  let B := A1.reverse
  let B1 := forwardCompress B
  let M := B1.reverse
  have hM : minimizeNoncommABP A = M := by simp [minimizeNoncommABP, hd, A1, B, B1, M]
  rw [hM, ← minimizeNoncommABP_polynomial A, hM]
  set m := d - k
  have hm0 : 0 < m := by omega
  have hmd : m < d := by omega
  have hB1_pre : LinearIndependent K (B1.pre m) := forwardCompress_linearIndependent_pre B hmd
  have hB_suf : LinearIndependent K (B.suf m (d - m)) := by
    have hdm : d - m = k := by omega
    have heq : B.suf m (d - m) = fun l : Fin (B.width m) =>
        (A1.pre k (Fin.cast (congrArg A1.width hdm) l)).rev := funext fun l =>
      (suf_cast_len B hdm l).trans
        (reverse_suf_rev A1 (Nat.le_of_lt hkd) rfl l (Fin.cast (congrArg A1.width hdm) l) rfl)
    rw [heq, linearIndependent_rev_iff]
    exact (forwardCompress_linearIndependent_pre A hkd).comp _ (Fin.cast_injective _)
  have hB1_suf : LinearIndependent K (B1.suf m (d - m)) :=
    forwardCompress_linearIndependent_suf B hm0 hmd hB_suf
  have hM_pre : LinearIndependent K (M.pre k) := by
    have heq : M.pre k = fun a : Fin (M.width k) => (B1.suf m (d - m) (Fin.cast rfl a)).rev :=
      funext fun a => by
        have h := reverse_pre_rev B1 (Nat.le_of_lt hkd) rfl a (Fin.cast rfl a) rfl
        rwa [suf_cast_len B1 (by omega : k = d - m)] at h
    rw [heq, linearIndependent_rev_iff]
    exact hB1_suf.comp _ (Fin.cast_injective _)
  have hM_suf : LinearIndependent K (M.suf k (d - k)) := by
    have heq : M.suf k (d - k) = fun a : Fin (M.width k) => (B1.pre m (Fin.cast rfl a)).rev :=
      funext fun a =>
        reverse_suf_rev B1 (Nat.le_of_lt hmd) (by omega : d - m = k) (Fin.cast rfl a)
          (Fin.cast rfl a) rfl
    rw [heq, linearIndependent_rev_iff]
    exact hB1_pre.comp _ (Fin.cast_injective _)
  exact (nisanMatrix_rank_eq_of_li (by omega) hM_pre hM_suf).symm

private theorem rank_nisanMatrix_boundary_eq_one {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (hne : A.polynomial ≠ 0) {k : ℕ} (hk : k = 0 ∨ k = d) :
    (nisanMatrix k (d - k) A.polynomial).rank = 1 := by
  have hne_coeff : ∃ u : Fin d → Fin n, coeff (FreeMonoid.ofFn u) A.polynomial ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (eq_zero_of_coeff_ofFn A.isHomogeneous_polynomial h0)
  obtain ⟨u, hu⟩ := hne_coeff
  rcases hk with rfl | rfl
  · rw [Nat.sub_zero]
    have hle : (nisanMatrix 0 d A.polynomial).rank ≤ 1 := by
      simpa [A.width_zero] using A.rank_nisanMatrix_le_width 0 d (zero_add d)
    have hpos : 0 < (nisanMatrix 0 d A.polynomial).rank := by
      have hu_eq : FreeMonoid.ofFn (Fin.elim0 : Fin 0 → Fin n) * FreeMonoid.ofFn u =
          FreeMonoid.ofFn u := by simp [FreeMonoid.ofFn]
      exact rank_pos_of_entry_ne_zero _ Fin.elim0 u (by simpa [nisanMatrix_apply, hu_eq] using hu)
    omega
  · rw [Nat.sub_self]
    have hle : (nisanMatrix k 0 A.polynomial).rank ≤ 1 := by
      simpa [A.width_deg] using A.rank_nisanMatrix_le_width k 0 (add_zero k)
    have hpos : 0 < (nisanMatrix k 0 A.polynomial).rank := by
      have hu_eq : FreeMonoid.ofFn u * FreeMonoid.ofFn (Fin.elim0 : Fin 0 → Fin n) =
          FreeMonoid.ofFn u := by simp [FreeMonoid.ofFn]
      exact rank_pos_of_entry_ne_zero _ u Fin.elim0 (by simpa [nisanMatrix_apply, hu_eq] using hu)
    omega

theorem minimizeNoncommABP_width_eq_rank [DecidableEq K] {n d : ℕ}
    (A : NoncommABP K (Fin n) d) (hne : A.polynomial ≠ 0) {k : ℕ} (hk : k ≤ d) :
    (minimizeNoncommABP A).width k = (nisanMatrix k (d - k) A.polynomial).rank := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [(minimizeNoncommABP A).width_zero, rank_nisanMatrix_boundary_eq_one A hne (Or.inl rfl)]
  · by_cases hkd : k = d
    · subst hkd
      rw [(minimizeNoncommABP A).width_deg, rank_nisanMatrix_boundary_eq_one A hne (Or.inr rfl)]
    · exact minimizeNoncommABP_width_eq_rank_mid A (by omega) (Nat.pos_of_ne_zero hk0) (by omega)

theorem minimizeNoncommABP_size_le [DecidableEq K] {n d : ℕ}
    (A B : NoncommABP K (Fin n) d) (hpoly : B.polynomial = A.polynomial) :
    (minimizeNoncommABP A).size ≤ B.size := by
  simp only [NoncommABP.size]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hne : A.polynomial = 0
  · by_cases hd0 : d = 0
    · subst hd0
      have hk0 : k = 0 := by omega
      subst hk0
      rw [(minimizeNoncommABP A).width_zero, B.width_zero]
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      by_cases hk0 : k = 0
      · subst hk0
        rw [(minimizeNoncommABP A).width_zero, B.width_zero]
      · by_cases hk_d : k = d
        · subst hk_d
          rw [(minimizeNoncommABP A).width_deg, B.width_deg]
        · have hmid := minimizeNoncommABP_width_eq_rank_mid A hd1 (Nat.pos_of_ne_zero hk0)
            (by omega)
          rw [hne] at hmid
          have h0 : nisanMatrix k (d - k) (0 : FreeAlgebra K (Fin n)) = 0 := by
            ext u v
            rw [nisanMatrix_apply, map_zero]
            rfl
          rw [h0, Matrix.rank_zero] at hmid
          omega
  · rw [minimizeNoncommABP_width_eq_rank A hne hkd, ← hpoly]
    exact B.rank_nisanMatrix_le_width k (d - k) (by omega)

/-- **Constructive Nisan optimality**: for every `A : NoncommABP K (Fin n) d` (whether nonzero or
identically zero), `(minimizeNoncommABP A).size` attains the exact minimum size among all
layered `NoncommABP K (Fin n) d` computing `A.polynomial`. -/
theorem minimizeNoncommABP_isLeast_size [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    IsLeast {s : ℕ | ∃ B : NoncommABP K (Fin n) d, B.polynomial = A.polynomial ∧ B.size = s}
      (minimizeNoncommABP A).size := by
  refine ⟨⟨minimizeNoncommABP A, minimizeNoncommABP_polynomial A, rfl⟩, ?_⟩
  rintro s ⟨B, hB, rfl⟩
  exact minimizeNoncommABP_size_le A B hB

end Minimization

/-! ### Part 5: Native `MultiTapeTM` polynomial-time PIT and equivalence certification -/

section PolyTimeCertification

open Turing.MultiTapeTM

/-- Encoding of a normalized basis element `BasisVec (ZMod p)` as its packed fields. -/
enc_structure encBasisVec (p : ℕ) : BasisVec (ZMod p) where
  pivCol : encUnary,
  rowIdx : encUnary,
  normRow : (encList (encZMod p)),
  invCoord : (encList (encZMod p))

/-- Encoding of a matrix over `ZMod p` as a list of row lists. -/
abbrev encZModMat (p : ℕ) : List (List (ZMod p)) ↪ List Bool :=
  encList (encList (encZMod p))

/-- Encoding of a list of matrices over `ZMod p`. -/
abbrev encZModMatList (p : ℕ) : List (List (List (ZMod p))) ↪ List Bool :=
  encList (encZModMat p)

/-- Encoding of a layer-indexed list of matrix tables over `ZMod p`. -/
abbrev encZModMatLayers (p : ℕ) : List (List (List (List (ZMod p)))) ↪ List Bool :=
  encList (encZModMatList p)

/-- Encoding of incremental basis-reduction state `BasisState (ZMod p)`. -/
enc_structure encBasisState (p : ℕ) : BasisState (ZMod p) where
  basis : (encList (encBasisVec p)),
  rowCoords : (encZModMat p)

/-- Serializable representation of a layered non-commutative ABP over `ZMod p`. -/
structure NoncommABPData (p : ℕ) where
  /-- Number of input variables `n`. -/
  numVars : ℕ
  /-- Homogeneous degree `d`. -/
  degree : ℕ
  /-- Layer widths `[w₀, ..., w_d]`. -/
  widths : List ℕ
  /-- Layer-major transition matrices `weights[k][x][i][j]`. -/
  weights : List (List (List (List (ZMod p))))
  deriving Repr

/-- Encoding of serialized layered ABP `NoncommABPData p` (structural `ℕ` fields `numVars`,
`degree`, `widths` in unary via `encUnary`; `ZMod p` matrix entries in binary via `encZMod p`). -/
enc_structure encNoncommABPData (p : ℕ) : NoncommABPData p where
  numVars : encUnary,
  degree : encUnary,
  widths : (encList encUnary),
  weights : (encZModMatLayers p)

/-- Serializable pair of layered non-commutative ABPs sharing `(numVars, degree)` over
`ZMod p`. -/
structure NoncommABPPairData (p : ℕ) where
  /-- Shared number of variables `n`. -/
  numVars : ℕ
  /-- Shared homogeneous degree `d`. -/
  degree : ℕ
  /-- Left ABP layer widths. -/
  lhsWidths : List ℕ
  /-- Left ABP transition matrices. -/
  lhsWeights : List (List (List (List (ZMod p))))
  /-- Right ABP layer widths. -/
  rhsWidths : List ℕ
  /-- Right ABP transition matrices. -/
  rhsWeights : List (List (List (List (ZMod p))))
  deriving Repr

/-- Encoding of serialized layered ABP pair `NoncommABPPairData p` (structural `ℕ` fields in unary
via `encUnary`; `ZMod p` entries in binary via `encZMod p`). -/
enc_structure encNoncommABPPairData (p : ℕ) : NoncommABPPairData p where
  numVars : encUnary,
  degree : encUnary,
  lhsWidths : (encList encUnary),
  lhsWeights : (encZModMatLayers p),
  rhsWidths : (encList encUnary),
  rhsWeights : (encZModMatLayers p)

/-- Serializable representation of a general (unlayered) non-commutative ABP over `ZMod p`. -/
structure GeneralNoncommABPData (p : ℕ) where
  /-- Number of input variables `n`. -/
  numVars : ℕ
  /-- Number of internal vertices (`inner + 2` total vertices). -/
  inner : ℕ
  /-- Constant-weight transition matrix of shape `(inner + 2) × (inner + 2)`. -/
  constRows : List (List (ZMod p))
  /-- Per-variable transition matrices `varMats[x][i][j]`. -/
  varMats : List (List (List (ZMod p)))
  deriving Repr

/-- Encoding of serialized general ABP `GeneralNoncommABPData p` (`numVars` and `inner` in unary
via `encUnary`; `ZMod p` entries in binary via `encZMod p`). -/
enc_structure encGeneralNoncommABPData (p : ℕ) : GeneralNoncommABPData p where
  numVars : encUnary,
  inner : encUnary,
  constRows : (encZModMat p),
  varMats : (encZModMatList p)

/-- Serializable pair of general non-commutative ABPs sharing `numVars` over `ZMod p`. -/
structure GeneralNoncommABPPairData (p : ℕ) where
  /-- Shared number of variables `n`. -/
  numVars : ℕ
  /-- Left ABP internal vertex count. -/
  lhsInner : ℕ
  /-- Left ABP constant-weight matrix. -/
  lhsConstRows : List (List (ZMod p))
  /-- Left ABP variable transition matrices. -/
  lhsVarMats : List (List (List (ZMod p)))
  /-- Right ABP internal vertex count. -/
  rhsInner : ℕ
  /-- Right ABP constant-weight matrix. -/
  rhsConstRows : List (List (ZMod p))
  /-- Right ABP variable transition matrices. -/
  rhsVarMats : List (List (List (ZMod p)))
  deriving Repr

/-- Encoding of serialized general ABP pair `GeneralNoncommABPPairData p` (`numVars`, `lhsInner`,
`rhsInner` in unary via `encUnary`; `ZMod p` entries in binary via `encZMod p`). -/
enc_structure encGeneralNoncommABPPairData (p : ℕ) : GeneralNoncommABPPairData p where
  numVars : encUnary,
  lhsInner : encUnary,
  lhsConstRows : (encZModMat p),
  lhsVarMats : (encZModMatList p),
  rhsInner : encUnary,
  rhsConstRows : (encZModMat p),
  rhsVarMats : (encZModMatList p)

/-- Reverse Polish notation (postfix) instruction token for `Formula (arithSignature (ZMod p)) n`.
`kind = 0` encodes `input varIdx`, `kind = 1` encodes `const coeff`, `kind = 2` encodes `add`,
and `kind = 3` encodes `mul`. -/
structure NoncommFormulaToken (p : ℕ) where
  /-- Instruction tag (`0 = var`, `1 = const`, `2 = add`, `3 = mul`). -/
  kind : ℕ
  /-- Variable index when `kind = 0` (set to `0` otherwise). -/
  varIdx : ℕ
  /-- Scalar constant when `kind = 1` (set to `0` otherwise). -/
  coeff : ZMod p
  deriving Repr, DecidableEq

/-- Encoding of a postfix formula token `NoncommFormulaToken p` (`kind` and `varIdx` in unary via
`encUnary`; `coeff` in binary via `encZMod p`). -/
enc_structure encNoncommFormulaToken (p : ℕ) : NoncommFormulaToken p where
  kind : encUnary,
  varIdx : encUnary,
  coeff : (encZMod p)

/-- Encoding of a reverse-Polish-notation token sequence for formulas over `ZMod p`. -/
abbrev encNoncommFormulaRPN (p : ℕ) : List (NoncommFormulaToken p) ↪ List Bool :=
  encList (encNoncommFormulaToken p)

section ZModPolyTime

variable {p : ℕ} [Fact p.Prime] {α : Type} {encIn : α ↪ List Bool}

@[local fun_prop]
private theorem zmod_add_polyTime {f g : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p))
    (hg : ComputableInPolyTime g encIn (encZMod p)) :
    ComputableInPolyTime (fun x => f x + g x) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun q : ZMod p × ZMod p => q.1 + q.2)).comp (hf.prod hg)

@[local fun_prop]
private theorem zmod_sub_polyTime {f g : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p))
    (hg : ComputableInPolyTime g encIn (encZMod p)) :
    ComputableInPolyTime (fun x => f x - g x) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun q : ZMod p × ZMod p => q.1 - q.2)).comp (hf.prod hg)

@[local fun_prop]
private theorem zmod_mul_polyTime {f g : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p))
    (hg : ComputableInPolyTime g encIn (encZMod p)) :
    ComputableInPolyTime (fun x => f x * g x) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun q : ZMod p × ZMod p => q.1 * q.2)).comp (hf.prod hg)

@[local fun_prop]
private theorem zmod_neg_polyTime {f : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p)) :
    ComputableInPolyTime (fun x => -f x) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun z : ZMod p => -z)).comp hf

@[local fun_prop]
private theorem zmod_inv_polyTime {f : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p)) :
    ComputableInPolyTime (fun x => (f x)⁻¹) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun z : ZMod p => z⁻¹)).comp hf

@[local fun_prop]
private theorem zmod_ne_zero_polyTime {f : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p)) :
    ComputableInPolyTime (fun x => decide (f x ≠ 0)) encIn encBool :=
  (ComputableInPolyTime.of_finite (fun z : ZMod p => decide (z ≠ 0))).comp hf

@[local fun_prop]
private theorem zmod_beq_zero_polyTime {f : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p)) :
    ComputableInPolyTime (fun x => f x == 0) encIn encBool :=
  (ComputableInPolyTime.of_finite (fun z : ZMod p => z == 0)).comp hf

@[local fun_prop]
private theorem polytime_ite {β : Type} {encOut : β ↪ List Bool}
    {c : α → Bool} {f g : α → β}
    (hc : ComputableInPolyTime c encIn encBool)
    (hf : ComputableInPolyTime f encIn encOut)
    (hg : ComputableInPolyTime g encIn encOut) :
    ComputableInPolyTime (fun x => if c x then f x else g x) encIn encOut :=
  ComputableInPolyTime.ite hc hf hg

@[local fun_prop]
private theorem polytime_ite_decide {β : Type} {encOut : β ↪ List Bool}
    {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hP : ComputableInPolyTime (fun x => decide (P x)) encIn encBool)
    (hf : ComputableInPolyTime f encIn encOut)
    (hg : ComputableInPolyTime g encIn encOut) :
    ComputableInPolyTime (fun x => if P x then f x else g x) encIn encOut :=
  ComputableInPolyTime.ite_decide hP hf hg

@[local fun_prop]
private theorem polytime_bool_not {f : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun x => !(f x)) encIn encBool :=
  ComputableInPolyTime.bool_not.comp hf

@[local fun_prop]
private theorem polytime_getElem?_getD {β : Type} {encB : β ↪ List Bool}
    {l : α → List β} {i : α → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encB))
    (hi : ComputableInPolyTime i encIn encUnary) (d : β) :
    ComputableInPolyTime (fun x => (l x)[i x]?.getD d) encIn encB := by
  simpa only [← List.getD_eq_getElem?_getD] using ComputableInPolyTime.listGetDWithInput hl hi d

@[local fun_prop]
private theorem polytime_unary_decide_eq {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool := by
  convert ComputableInPolyTime.unary_beq hf hg using 1

@[local fun_prop]
private theorem polytime_decide_or {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ComputableInPolyTime (fun x => decide (P x)) encIn encBool)
    (hQ : ComputableInPolyTime (fun x => decide (Q x)) encIn encBool) :
    ComputableInPolyTime (fun x => decide (P x ∨ Q x)) encIn encBool := by
  convert ComputableInPolyTime.bool_or' hP hQ using 1

@[local fun_prop]
private theorem polytime_list_decide_eq_nil {β : Type} {encB : β ↪ List Bool}
    {l : α → List β} (hl : ComputableInPolyTime l encIn (encList encB)) :
    ComputableInPolyTime (fun x => decide (l x = [])) encIn encBool := by
  convert (ComputableInPolyTime.listIsEmpty' encB).comp' hl using 1
  funext x
  cases l x <;> rfl

end ZModPolyTime

attribute [local fun_prop] zmod_add_polyTime zmod_sub_polyTime zmod_mul_polyTime
  zmod_neg_polyTime zmod_inv_polyTime zmod_ne_zero_polyTime zmod_beq_zero_polyTime
  polytime_ite polytime_ite_decide polytime_bool_not polytime_getElem?_getD
  polytime_unary_decide_eq polytime_decide_or polytime_list_decide_eq_nil
  ComputableInPolyTime.bool_and' ComputableInPolyTime.bool_or'

attribute [local aesop safe apply (rule_sets := [PolyTime])]
  encBasisVec_mk_polyTime encBasisState_mk_polyTime encNoncommABPData_mk_polyTime
  encGeneralNoncommABPData_mk_polyTime encGeneralNoncommABPPairData_mk_polyTime

section PolyTimeInternal

variable {p : ℕ} [Fact p.Prime]

private def zmodMaxLen (p : ℕ) [Fact p.Prime] : ℕ :=
  (Finset.univ : Finset (ZMod p)).sup (fun w => (encZMod p w).length)

private def zmodListUnitBound (p : ℕ) [Fact p.Prime] : ℕ :=
  2 * zmodMaxLen p + 1

private theorem length_encZMod_le (z : ZMod p) :
    (encZMod p z).length ≤ zmodMaxLen p := by
  dsimp only [zmodMaxLen]
  exact Finset.le_sup (f := fun w : ZMod p => (encZMod p w).length) (Finset.mem_univ z)

private theorem length_encList_zmod_le (l : List (ZMod p)) :
    ((encList (encZMod p)) l).length ≤ l.length * zmodListUnitBound p :=
  length_encList_le (encZMod p) l (fun z _ => length_encZMod_le z)

private theorem length_encList_list_zmod_le (ll : List (List (ZMod p))) {m : ℕ}
    (hm : ∀ l ∈ ll, l.length ≤ m) :
    ((encList (encList (encZMod p))) ll).length ≤
      ll.length * (2 * (m * zmodListUnitBound p) + 1) := by
  refine length_encList_le (encList (encZMod p)) ll fun l hl => ?_
  exact (length_encList_zmod_le l).trans (Nat.mul_le_mul_right _ (hm l hl))

private theorem length_encList_unary_le (l : List ℕ) {m : ℕ} (hm : ∀ k ∈ l, k ≤ m) :
    ((encList encUnary) l).length ≤ l.length * (2 * m + 1) := by
  refine length_encList_le encUnary l fun k hk => ?_
  simpa [encUnary_apply] using hm k hk

private theorem nat_le_length_encList_unary_of_mem {l : List ℕ} {k : ℕ} (hk : k ∈ l) :
    k ≤ ((encList encUnary) l).length := by
  have h := length_le_encList_of_mem encUnary hk
  simpa [encUnary_apply] using h

private theorem getD_nat_le_length_encList_unary (l : List ℕ) (idx : ℕ) :
    l.getD idx 0 ≤ ((encList encUnary) l).length := by
  by_cases h : idx < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact nat_le_length_encList_unary_of_mem (List.getElem_mem h)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

private theorem length_encBasisVec_le (b : BasisVec (ZMod p)) {m k normLen invLen : ℕ}
    (hpiv : b.pivCol ≤ m) (hrow : b.rowIdx ≤ k)
    (hnorm : b.normRow.length ≤ normLen) (hinv : b.invCoord.length ≤ invLen) :
    (encBasisVec p b).length ≤
      2 * m + 1 + (2 * k + 1 +
        (2 * (normLen * zmodListUnitBound p) + 1 + invLen * zmodListUnitBound p)) := by
  rw [encBasisVec_apply, encBasisVecFields]
  simp only [length_encProd, encUnary_apply, List.length_replicate]
  have h1 := (length_encList_zmod_le b.normRow).trans (Nat.mul_le_mul_right _ hnorm)
  have h2 := (length_encList_zmod_le b.invCoord).trans (Nat.mul_le_mul_right _ hinv)
  omega

private theorem length_encBasisState_le (st : BasisState (ZMod p))
    {m k normLen invLen rMax : ℕ}
    (hb : ∀ b ∈ st.basis, b.pivCol ≤ m ∧ b.rowIdx ≤ k ∧
      b.normRow.length ≤ normLen ∧ b.invCoord.length ≤ invLen)
    (hrc : ∀ c ∈ st.rowCoords, c.length ≤ rMax) :
    (encBasisState p st).length ≤
      2 * (st.basis.length * (2 * (2 * m + 1 + (2 * k + 1 +
        (2 * (normLen * zmodListUnitBound p) + 1 + invLen * zmodListUnitBound p))) + 1)) + 1 +
      st.rowCoords.length * (2 * (rMax * zmodListUnitBound p) + 1) := by
  rw [encBasisState_apply, encBasisStateFields, length_encProd, encZModMat]
  have hB : ((encList (encBasisVec p)) st.basis).length ≤
      st.basis.length * (2 * (2 * m + 1 + (2 * k + 1 +
        (2 * (normLen * zmodListUnitBound p) + 1 + invLen * zmodListUnitBound p))) + 1) := by
    refine length_encList_le (encBasisVec p) st.basis fun b hbmem => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hb b hbmem
    exact length_encBasisVec_le b h1 h2 h3 h4
  have hR := length_encList_list_zmod_le st.rowCoords hrc
  dsimp only
  omega

private theorem reduceOneRowStep_polyTime :
    ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List (ZMod p) × List (ZMod p))) × BasisVec (ZMod p) =>
        let α := x.1.2.1.getD x.2.pivCol 0
        (vecSubScale x.1.1.1 x.1.2.1 α x.2.normRow, vecAddScale x.1.1.2 x.1.2.2 α x.2.invCoord))
      (encProd (encProd (encProd encUnary encUnary)
        (encProd (encList (encZMod p)) (encList (encZMod p)))) (encBasisVec p))
      (encProd (encList (encZMod p)) (encList (encZMod p))) := by
  polytime [vecSubScale, vecAddScale]

private theorem reduceOneRow_spec :
    ComputableInPolyTime
      (fun q : (ℕ × List (BasisVec (ZMod p))) × List (ZMod p) =>
        reduceOneRow q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList (encBasisVec p))) (encList (encZMod p)))
      (encProd (encList (encZMod p)) (encList (encZMod p))) ∧
    ∀ (m : ℕ) (basis : List (BasisVec (ZMod p))) (v : List (ZMod p)),
      (reduceOneRow m basis v).1.length = m ∧
      (reduceOneRow m basis v).2.length = basis.length := by
  let encIn := encProd (encProd encUnary (encList (encBasisVec p))) (encList (encZMod p))
  let inv : (ℕ × List (BasisVec (ZMod p))) × List (ZMod p) →
      List (BasisVec (ZMod p)) → List (ZMod p) × List (ZMod p) → Prop :=
    fun q _ acc => acc.1.length = q.1.1 ∧ acc.2.length = q.1.2.length
  let sizeFn : (ℕ × List (BasisVec (ZMod p))) × List (ZMod p) → ℕ :=
    fun q =>
      let L := (encIn q).length
      2 * (L * zmodListUnitBound p) + 1 + L * zmodListUnitBound p
  have hres := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encProd encUnary encUnary)
    (encA := encBasisVec p) (encB := encProd (encList (encZMod p)) (encList (encZMod p)))
    (encL := encList (encBasisVec p))
    (par := fun q => (q.1.1, q.1.2.length)) (list := fun q => q.1.2)
    (init := fun q =>
      ((List.range q.1.1).map (fun col => q.2.getD col 0),
        List.replicate q.1.2.length (0 : ZMod p)))
    (step := fun (mr : ℕ × ℕ) (acc : List (ZMod p) × List (ZMod p)) (b : BasisVec (ZMod p)) =>
      let α := acc.1.getD b.pivCol 0
      (vecSubScale mr.1 acc.1 α b.normRow, vecAddScale mr.2 acc.2 α b.invCoord))
    (by polytime) (by polytime) (by polytime) reduceOneRowStep_polyTime inv
    (fun q => by simp [inv])
    (fun _ _ _ _ _ _ => ⟨vecSubScale_length .., vecAddScale_length ..⟩)
    (size := sizeFn) (by growth_poly)
    (fun q _ acc _ ⟨h1, h2⟩ => by
      have hm_le : q.1.1 ≤ (encIn q).length := by enc_len [encIn]
      have hlen_le : q.1.2.length ≤ (encIn q).length := by
        have hl := length_le_length_encList (encBasisVec p) q.1.2
        enc_len [encIn]
      have ha1 := (length_encList_zmod_le acc.1).trans (Nat.mul_le_mul_right _ (h1 ▸ hm_le))
      have ha2 := (length_encList_zmod_le acc.2).trans (Nat.mul_le_mul_right _ (h2 ▸ hlen_le))
      rw [length_encProd]
      dsimp only [sizeFn]
      omega)
  exact ⟨hres.1, fun m basis v => hres.2 ((m, basis), v)⟩

@[local fun_prop]
private theorem reduceOneRow_polyTime {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {basis : α → List (BasisVec (ZMod p))} {v : α → List (ZMod p)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hb : ComputableInPolyTime basis encIn (encList (encBasisVec p)))
    (hv : ComputableInPolyTime v encIn (encList (encZMod p))) :
    ComputableInPolyTime (fun x => reduceOneRow (m x) (basis x) (v x))
      encIn (encProd (encList (encZMod p)) (encList (encZMod p))) :=
  reduceOneRow_spec.1.comp ((hm.prod hb).prod hv)

private theorem reduceOneRow_lengths (m : ℕ) (basis : List (BasisVec (ZMod p)))
    (v : List (ZMod p)) :
    (reduceOneRow m basis v).1.length = m ∧
    (reduceOneRow m basis v).2.length = basis.length :=
  reduceOneRow_spec.2 m basis v

private theorem basisReduceStep_polyTime :
    ComputableInPolyTime
      (fun q : (ℕ × BasisState (ZMod p)) × (List (ZMod p) × ℕ) =>
        basisReduceStep q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encBasisState p))
        (encProd (encList (encZMod p)) encUnary))
      (encBasisState p) := by
  unfold basisReduceStep
  exact ComputableInPolyTime.optionElimWithInput (encB := encUnary)
    (by polytime) (by polytime) (by polytime)

private def BasisReduceSizeInv (q : ℕ × List (List (ZMod p)))
    (consumed : List (List (ZMod p) × ℕ)) (st : BasisState (ZMod p)) : Prop :=
  st.basis.length ≤ consumed.length ∧
  (∀ b ∈ st.basis, b.pivCol ≤ q.1 ∧ b.rowIdx ≤ q.2.length ∧
    b.normRow.length = q.1 ∧ b.invCoord.length ≤ consumed.length) ∧
  st.rowCoords.length = consumed.length ∧
  (∀ c ∈ st.rowCoords, c.length ≤ consumed.length)

private theorem basisReduceStep_preserves_sizeInv (q : ℕ × List (List (ZMod p)))
    (consumed : List (List (ZMod p) × ℕ)) (st : BasisState (ZMod p)) (vp : List (ZMod p) × ℕ)
    (hpref : consumed ++ [vp] <+: q.2.zipIdx) (hinv : BasisReduceSizeInv q consumed st) :
    BasisReduceSizeInv q (consumed ++ [vp]) (basisReduceStep q.1 st vp) := by
  rcases hinv with ⟨hlen, hb, hrcLen, hrc⟩
  have hvp_mem : vp ∈ q.2.zipIdx := hpref.subset (by simp)
  have hj_lt : vp.2 < q.2.length := by
    rcases List.mem_iff_getElem.mp hvp_mem with ⟨idx, hidx, hget⟩
    have hidx_len : idx < q.2.length := by simpa using hidx
    rw [List.getElem_zipIdx] at hget
    have hvp2 : vp.2 = idx := by simpa using congrArg Prod.snd hget.symm
    omega
  have hres_len := reduceOneRow_lengths q.1 st.basis vp.1
  dsimp only [basisReduceStep]
  cases hf : (List.range q.1).find?
      (fun col => decide ((reduceOneRow q.1 st.basis vp.1).1.getD col 0 ≠ 0)) with
  | none =>
    dsimp only [Option.elim]
    refine ⟨hlen.trans (by simp), fun b hbm => ?_, ?_, fun c hcm => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hb b hbm
      exact ⟨h1, h2, h3, h4.trans (by simp)⟩
    · simp [hrcLen]
    · simp only [List.mem_append, List.mem_singleton] at hcm
      rcases hcm with hcm | rfl
      · exact (hrc c hcm).trans (by simp)
      · rw [hres_len.2]
        simp
        omega
  | some pcol =>
    have hpcol_lt : pcol < q.1 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    dsimp only [Option.elim]
    refine ⟨by simp; omega, fun b hbm => ?_, ?_, fun c hcm => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hbm
      rcases hbm with hbm | rfl
      · obtain ⟨h1, h2, h3, h4⟩ := hb b hbm
        exact ⟨h1, h2, h3, h4.trans (by simp)⟩
      · exact ⟨Nat.le_of_lt hpcol_lt, Nat.le_of_lt hj_lt,
          by simpa using hres_len.1, by simp [hres_len.2]; omega⟩
    · simp [hrcLen]
    · simp only [List.mem_append, List.mem_singleton] at hcm
      rcases hcm with hcm | rfl
      · exact (hrc c hcm).trans (by simp)
      · simp
        omega

private theorem length_encBasisState_of_sizeInv (q : ℕ × List (List (ZMod p)))
    (consumed : List (List (ZMod p) × ℕ)) (st : BasisState (ZMod p))
    (hpref : consumed <+: q.2.zipIdx) (hinv : BasisReduceSizeInv q consumed st) :
    let encIn := encProd encUnary (encList (encList (encZMod p)))
    (encBasisState p st).length ≤
      (16 * zmodListUnitBound p + 32) * ((encIn q).length + 1) ^ 2 := by
  intro encIn
  rcases hinv with ⟨hlen, hb, hrcLen, hrc⟩
  set L := (encIn q).length
  have hcons_le : consumed.length ≤ q.2.length := by simpa using hpref.length_le
  have hm_le : q.1 ≤ L := by enc_len [L, encIn]
  have hrows_le : q.2.length ≤ L := by
    have h1 := length_le_length_encList (encList (encZMod p)) q.2
    enc_len [L, encIn]
  have hst_basis : st.basis.length ≤ L := hlen.trans (hcons_le.trans hrows_le)
  have hst_rc : st.rowCoords.length ≤ L := hrcLen ▸ hcons_le.trans hrows_le
  have hb' : ∀ b ∈ st.basis, b.pivCol ≤ L ∧ b.rowIdx ≤ L ∧
      b.normRow.length ≤ L ∧ b.invCoord.length ≤ L := fun b hbm => by
    obtain ⟨h1, h2, h3, h4⟩ := hb b hbm
    exact ⟨h1.trans hm_le, h2.trans hrows_le, h3 ▸ hm_le, h4.trans (hcons_le.trans hrows_le)⟩
  have hrc' : ∀ r ∈ st.rowCoords, r.length ≤ L := fun r hrm =>
    (hrc r hrm).trans (hcons_le.trans hrows_le)
  have hlen_st := length_encBasisState_le st hb' hrc'
  have hmul_b : st.basis.length * (2 * (2 * L + 1 + (2 * L + 1 +
      (2 * (L * zmodListUnitBound p) + 1 + L * zmodListUnitBound p))) + 1) ≤
      L * (2 * (2 * L + 1 + (2 * L + 1 +
        (2 * (L * zmodListUnitBound p) + 1 + L * zmodListUnitBound p))) + 1) :=
    Nat.mul_le_mul_right _ hst_basis
  have hmul_r : st.rowCoords.length * (2 * (L * zmodListUnitBound p) + 1) ≤
      L * (2 * (L * zmodListUnitBound p) + 1) :=
    Nat.mul_le_mul_right _ hst_rc
  have hcalc : 2 * (L * (2 * (2 * L + 1 + (2 * L + 1 +
      (2 * (L * zmodListUnitBound p) + 1 + L * zmodListUnitBound p))) + 1)) +
      1 + L * (2 * (L * zmodListUnitBound p) + 1) ≤
      (16 * zmodListUnitBound p + 32) * (L + 1) ^ 2 := by
    nlinarith
  exact hlen_st.trans (le_trans (by omega) hcalc)

private theorem basisReduce_polyTime :
    ComputableInPolyTime
      (fun q : ℕ × List (List (ZMod p)) => basisReduce q.1 q.2)
      (encProd encUnary (encZModMat p))
      (encProd (encList encUnary) (encZModMat p)) := by
  let encPair := encProd encUnary (encZModMat p)
  have hfold : ComputableInPolyTime
      (fun q : ℕ × List (List (ZMod p)) => q.2.zipIdx.foldl (basisReduceStep q.1) ⟨[], []⟩)
      encPair (encBasisState p) :=
    (ComputableInPolyTime.foldlWith_spec
      (encIn := encPair) (encP := encUnary) (encA := encProd (encList (encZMod p)) encUnary)
      (encB := encBasisState p) (encL := encList (encProd (encList (encZMod p)) encUnary))
      (par := fun q => q.1) (list := fun q => q.2.zipIdx)
      (init := fun _ => (⟨[], []⟩ : BasisState (ZMod p)))
      (by polytime) (by polytime) (by polytime) basisReduceStep_polyTime
      BasisReduceSizeInv (fun _ => by simp [BasisReduceSizeInv]) basisReduceStep_preserves_sizeInv
      (PolyBounded.of_forall_le _ 2 (fun _ => le_rfl))
      length_encBasisState_of_sizeInv).1
  exact ComputableInPolyTime.prod
    (ComputableInPolyTime.mapWithInput (encBasisState_basis_polyTime p hfold) (by polytime))
    (encBasisState_rowCoords_polyTime p hfold)

end PolyTimeInternal

/-! #### 5.3 Layered Non-Commutative ABP PIT and Equivalence in `P` -/

private theorem getD_ofFn_lt {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) {i : ℕ}
    (hi : i < n) : (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_range_map_lt {α : Type*} {n : ℕ} (f : ℕ → α) (d : α) {i : ℕ}
    (hi : i < n) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem range_map_congr {α : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂) {f₁ f₂ : ℕ → α}
    (hf : ∀ i < n₁, f₁ i = f₂ i) :
    (List.range n₁).map f₁ = (List.range n₂).map f₂ := by
  subst h
  exact List.map_congr_left fun i hi => hf i (List.mem_range.mp hi)

private theorem range_foldl_congr {β : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂) {f₁ f₂ : β → ℕ → β}
    (init : β) (hf : ∀ acc i, i < n₁ → f₁ acc i = f₂ acc i) :
    (List.range n₁).foldl f₁ init = (List.range n₂).foldl f₂ init := by
  subst h
  induction n₁ generalizing f₁ f₂ init with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih init (fun acc i hi => hf acc i (Nat.lt_succ_of_lt hi))]
    exact hf _ n (Nat.lt_succ_self n)

private theorem sum_range_eq_foldl_zmod {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).foldl (fun acc l => acc + f l) 0) = ∑ l ∈ Finset.range n, f l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]

/-- Layer width function of a serialized `NoncommABPData p`, forcing source and sink widths `1`. -/
@[expose] def NoncommABPData.widthAt {p : ℕ} (D : NoncommABPData p) (k : ℕ) : ℕ :=
  if k = 0 ∨ k = D.degree then 1 else D.widths.getD k 0

/-- Interpret a serialized `NoncommABPData p` as a formal `NoncommABP (ZMod p) (Fin D.numVars)
D.degree`. -/
@[expose] def NoncommABPData.toNoncommABP {p : ℕ} (D : NoncommABPData p) :
    NoncommABP (ZMod p) (Fin D.numVars) D.degree where
  width := D.widthAt
  width_zero := by simp [NoncommABPData.widthAt]
  width_deg := by simp [NoncommABPData.widthAt]
  weight k x := Matrix.of fun i j =>
    (((D.weights.getD k []).getD x.val []).getD i.val []).getD j.val 0

/-- Dimension and boundary well-formedness predicate for `NoncommABPData p`. -/
@[expose] def NoncommABPData.WellFormed {p : ℕ} (D : NoncommABPData p) : Prop :=
  D.widths.length = D.degree + 1 ∧
  D.widths.getD 0 0 = 1 ∧
  D.widths.getD D.degree 0 = 1 ∧
  D.weights.length = D.degree ∧
  ∀ k < D.degree,
    (D.weights.getD k []).length = D.numVars ∧
    ∀ x ∈ D.weights.getD k [],
      x.length = D.widths.getD k 0 ∧ ∀ r ∈ x, r.length = D.widths.getD (k + 1) 0

/-- Boolean well-formedness checker for `NoncommABPData p`. -/
@[expose] def NoncommABPData.checkWellFormed {p : ℕ} (D : NoncommABPData p) : Bool :=
  (D.widths.length == D.degree + 1) &&
  (D.widths.getD 0 0 == 1) &&
  (D.widths.getD D.degree 0 == 1) &&
  (D.weights.length == D.degree) &&
  (List.range D.degree).all fun k =>
    let wk := D.widths.getD k 0
    let wk1 := D.widths.getD (k + 1) 0
    let layer := D.weights.getD k []
    (layer.length == D.numVars) &&
    layer.all fun x => (x.length == wk) && x.all fun r => r.length == wk1

theorem NoncommABPData.checkWellFormed_eq_true_iff {p : ℕ} (D : NoncommABPData p) :
    D.checkWellFormed = true ↔ D.WellFormed := by
  simp only [NoncommABPData.checkWellFormed, NoncommABPData.WellFormed, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true, List.mem_range]
  tauto

theorem NoncommABPData.width_toNoncommABP_eq {p : ℕ} {D : NoncommABPData p}
    (hD : D.WellFormed) (k : ℕ) : D.toNoncommABP.width k = D.widths.getD k 0 := by
  dsimp only [NoncommABPData.toNoncommABP, NoncommABPData.widthAt]
  by_cases hk0 : k = 0
  · subst hk0
    simpa using hD.2.1.symm
  · by_cases hkd : k = D.degree
    · subst hkd
      simpa [hk0] using hD.2.2.1.symm
    · simp only [hk0, hkd, or_self, ↓reduceIte]

/-- Serialize any `NoncommABP (ZMod p) (Fin n) d` into a well-formed `NoncommABPData p`
computing the exact same polynomial. -/
@[expose] def NoncommABPData.ofNoncommABP {p n d : ℕ}
    (A : NoncommABP (ZMod p) (Fin n) d) : NoncommABPData p where
  numVars := n
  degree := d
  widths := List.ofFn fun k : Fin (d + 1) => A.width k.val
  weights := List.ofFn fun k : Fin d =>
    List.ofFn fun x : Fin n =>
      List.ofFn fun i : Fin (A.width k.val) =>
        List.ofFn fun j : Fin (A.width (k.val + 1)) => A.weight k.val x i j

theorem NoncommABPData.ofNoncommABP_wellFormed {p n d : ℕ}
    (A : NoncommABP (ZMod p) (Fin n) d) : (NoncommABPData.ofNoncommABP A).WellFormed := by
  refine ⟨by simp [ofNoncommABP], ?_, ?_, by simp [ofNoncommABP], fun k hk => ?_⟩
  · dsimp only [ofNoncommABP]
    rw [getD_ofFn_lt _ _ (Nat.zero_lt_succ d)]
    exact A.width_zero
  · dsimp only [ofNoncommABP]
    rw [getD_ofFn_lt _ _ (Nat.lt_succ_self d)]
    exact A.width_deg
  · have hk' : k < d := hk
    have hw_k : (ofNoncommABP A).widths.getD k 0 = A.width k := by
      dsimp only [ofNoncommABP]
      exact getD_ofFn_lt _ _ (Nat.lt_succ_of_le (Nat.le_of_lt hk'))
    have hw_k1 : (ofNoncommABP A).widths.getD (k + 1) 0 = A.width (k + 1) := by
      dsimp only [ofNoncommABP]
      exact getD_ofFn_lt _ _ (Nat.succ_lt_succ hk')
    have hlayer : (ofNoncommABP A).weights.getD k [] =
        List.ofFn fun x : Fin n => List.ofFn fun i : Fin (A.width k) =>
          List.ofFn fun j : Fin (A.width (k + 1)) => A.weight k x i j := by
      dsimp only [ofNoncommABP]
      exact getD_ofFn_lt _ _ hk'
    rw [hw_k, hw_k1, hlayer]
    refine ⟨by simp [ofNoncommABP], fun x hx => ?_⟩
    obtain ⟨v, _, rfl⟩ := List.mem_ofFn.mp hx
    refine ⟨by simp, fun r hr => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hr
    simp

private theorem noncommABP_polynomial_eq_of_eq_on {R : Type*} [CommRing R] {n d : ℕ}
    (A B : NoncommABP R (Fin n) d)
    (hw : ∀ k ≤ d, A.width k = B.width k)
    (hwt : ∀ (k : ℕ) (_hk : k < d) (x : Fin n) (i : ℕ)
      (hiA : i < A.width k) (hiB : i < B.width k) (j : ℕ)
      (hjA : j < A.width (k + 1)) (hjB : j < B.width (k + 1)),
      A.weight k x ⟨i, hiA⟩ ⟨j, hjA⟩ = B.weight k x ⟨i, hiB⟩ ⟨j, hjB⟩) :
    A.polynomial = B.polynomial := by
  have hpre : ∀ k ≤ d, ∀ (i : ℕ) (hiA : i < A.width k) (hiB : i < B.width k),
      A.pre k ⟨i, hiA⟩ = B.pre k ⟨i, hiB⟩ := by
    intro k hk
    induction k with
    | zero =>
      intro i hiA hiB
      have hi0 : i = 0 := Nat.lt_one_iff.mp (A.width_zero ▸ hiA)
      subst hi0
      rw [show (⟨0, hiA⟩ : Fin (A.width 0)) = ⟨0, A.width_zero ▸ Nat.zero_lt_one⟩ from rfl,
        show (⟨0, hiB⟩ : Fin (B.width 0)) = ⟨0, B.width_zero ▸ Nat.zero_lt_one⟩ from rfl,
        A.pre_zero, B.pre_zero]
    | succ k ih =>
      intro i hiA hiB
      rw [A.pre_succ, B.pre_succ]
      let e : Fin (A.width k) ≃ Fin (B.width k) := (Fin.castOrderIso (hw k (by omega))).toEquiv
      refine Fintype.sum_equiv e _ _ fun u => ?_
      rw [ih (by omega) u.val u.isLt (hw k (by omega) ▸ u.isLt)]
      congr 1
      simp only [NoncommABP.edge]
      exact Finset.sum_congr rfl fun x _ => by
        rw [hwt k hk x u.val u.isLt (hw k (by omega) ▸ u.isLt) i hiA hiB]
        rfl
  rw [NoncommABP.polynomial, NoncommABP.polynomial]
  exact Fintype.sum_equiv (Fin.castOrderIso (hw d le_rfl)).toEquiv _ _ fun u =>
    hpre d le_rfl u.val u.isLt (hw d le_rfl ▸ u.isLt)

theorem NoncommABPData.polynomial_toNoncommABP_ofNoncommABP {p n d : ℕ}
    (A : NoncommABP (ZMod p) (Fin n) d) :
    (NoncommABPData.ofNoncommABP A).toNoncommABP.polynomial = A.polynomial := by
  let D := NoncommABPData.ofNoncommABP A
  have hwf := ofNoncommABP_wellFormed A
  refine noncommABP_polynomial_eq_of_eq_on D.toNoncommABP A (fun k hk => ?_)
    (fun k hk x i _ hiA j _ hjA => ?_)
  · rw [D.width_toNoncommABP_eq hwf k]
    exact getD_ofFn_lt _ _ (Nat.lt_succ_of_le hk)
  · change (((D.weights.getD k []).getD x.val []).getD i []).getD j 0 = _
    have hk' : k < d := hk
    have hx' : x.val < n := x.isLt
    dsimp only [D, ofNoncommABP]
    rw [getD_ofFn_lt _ _ hk']
    dsimp only
    rw [getD_ofFn_lt _ _ hx', getD_ofFn_lt _ _ hiA, getD_ofFn_lt _ _ hjA]
    rfl

/-- Single dot-product transition entry `(k, C, j, a, x)` for `NoncommABPData p`. -/
@[expose] def NoncommABPData.transEntry {p : ℕ} [Fact p.Prime] (D : NoncommABPData p)
    (k : ℕ) (C : List (List (ZMod p))) (j a x : ℕ) : ZMod p :=
  (List.range (D.widths.getD k 0)).foldl
    (fun acc l =>
      acc + (C.getD l []).getD a 0 *
        ((((D.weights.getD k []).getD x []).getD l []).getD j 0))
    0

/-- Row of per-variable transition entries for `(j, a)` on `NoncommABPData p`. -/
@[expose] def NoncommABPData.transRowPair {p : ℕ} [Fact p.Prime] (D : NoncommABPData p)
    (k : ℕ) (C : List (List (ZMod p))) (j a : ℕ) : List (ZMod p) :=
  (List.range D.numVars).map fun x => D.transEntry k C j a x

/-- Transition row (flattened across active basis rows and variables) for sink vertex `j`. -/
@[expose] def NoncommABPData.transRowJ {p : ℕ} [Fact p.Prime] (D : NoncommABPData p)
    (k r : ℕ) (C : List (List (ZMod p))) (j : ℕ) : List (ZMod p) :=
  (List.range r).flatMap fun a => D.transRowPair k C j a

/-- List-level transition rows for `NoncommABPData p` at layer `k → k + 1`. -/
@[expose] def razShpilkaDataTransitionRows {p : ℕ} [Fact p.Prime] (D : NoncommABPData p)
    (k r : ℕ) (C : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range (D.widths.getD (k + 1) 0)).map fun j => D.transRowJ k r C j

/-- One Raz–Shpilka layer transition step on `NoncommABPData p`. -/
@[expose] def razShpilkaDataStep {p : ℕ} [Fact p.Prime] (D : NoncommABPData p)
    (st : List ℕ × List (List (ZMod p))) (k : ℕ) : List ℕ × List (List (ZMod p)) :=
  basisReduce (st.1.length * D.numVars) (razShpilkaDataTransitionRows D k st.1.length st.2)

/-- Raz–Shpilka PIT decision procedure directly on serialized `NoncommABPData p`. -/
@[expose] def razShpilkaDataIsZero {p : ℕ} [Fact p.Prime] (D : NoncommABPData p) : Bool :=
  D.checkWellFormed &&
    ((List.range D.degree).foldl (razShpilkaDataStep D) ([0], [[1]])).1.isEmpty

private theorem razShpilkaDataTransitionRows_eq {p : ℕ} [Fact p.Prime] {D : NoncommABPData p}
    (hD : D.WellFormed) {k : ℕ} (_hk : k < D.degree) (r : ℕ) (C : List (List (ZMod p))) :
    razShpilkaDataTransitionRows D k r C = razShpilkaTransitionRows D.toNoncommABP k r C := by
  dsimp only [razShpilkaDataTransitionRows, NoncommABPData.transRowJ,
    NoncommABPData.transRowPair, NoncommABPData.transEntry, razShpilkaTransitionRows]
  refine range_map_congr (D.width_toNoncommABP_eq hD (k + 1)).symm fun j hj_lt => ?_
  have hj' : j < D.toNoncommABP.width (k + 1) := (D.width_toNoncommABP_eq hD (k + 1)).symm ▸ hj_lt
  refine List.flatMap_congr fun a _ => List.map_congr_left fun x hx => ?_
  have hx_lt : x < D.numVars := List.mem_range.mp hx
  simp only [hj', hx_lt, ↓reduceDIte]
  refine range_foldl_congr (D.width_toNoncommABP_eq hD k).symm 0 fun acc l hl_lt => ?_
  have hl' : l < D.toNoncommABP.width k := (D.width_toNoncommABP_eq hD k).symm ▸ hl_lt
  simp only [hl', ↓reduceDIte]
  rfl

private theorem razShpilkaDataLayers_eq {p : ℕ} [Fact p.Prime] {D : NoncommABPData p}
    (hD : D.WellFormed) :
    (List.range D.degree).foldl (razShpilkaDataStep D) ([0], [[1]]) =
      razShpilkaLayers D.toNoncommABP := by
  have hprefix : ∀ t ≤ D.degree,
      (List.range t).foldl (razShpilkaDataStep D) ([0], [[1]]) =
        (List.range t).foldl (razShpilkaStep D.toNoncommABP) ([0], [[1]]) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (Nat.le_of_lt ht)]
      dsimp only [razShpilkaDataStep, razShpilkaStep]
      rw [razShpilkaDataTransitionRows_eq hD ht]
  exact hprefix D.degree le_rfl

theorem razShpilkaDataIsZero_eq_true_iff {p : ℕ} [Fact p.Prime] (D : NoncommABPData p) :
    razShpilkaDataIsZero D = true ↔ D.WellFormed ∧ D.toNoncommABP.polynomial = 0 := by
  dsimp only [razShpilkaDataIsZero]
  rw [Bool.and_eq_true, D.checkWellFormed_eq_true_iff]
  constructor
  · rintro ⟨hwf, his⟩
    refine ⟨hwf, ?_⟩
    rw [← razShpilkaIsZero_eq_true_iff D.toNoncommABP]
    simpa [razShpilkaIsZero, razShpilkaDataLayers_eq hwf] using his
  · rintro ⟨hwf, hzero⟩
    refine ⟨hwf, ?_⟩
    have h0 := (razShpilkaIsZero_eq_true_iff D.toNoncommABP).mpr hzero
    simpa [razShpilkaIsZero, razShpilkaDataLayers_eq hwf] using h0

/-- Language of well-formed layered non-commutative ABPs over `ZMod p` computing `0`. -/
@[expose] def NoncommABPPIT (p : ℕ) : Set (NoncommABPData p) :=
  { D | D.WellFormed ∧ D.toNoncommABP.polynomial = 0 }

section NoncommABPPolyTime

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
@[local fun_prop]
private theorem checkWellFormed_polyTime :
    ComputableInPolyTime (NoncommABPData.checkWellFormed (p := p))
      (encNoncommABPData p) encBool := by
  polytime [NoncommABPData.checkWellFormed]

@[local fun_prop]
private theorem abpTransEntry_polyTime {α : Type} {encIn : α ↪ List Bool}
    {D : α → NoncommABPData p} {k : α → ℕ} {C : α → List (List (ZMod p))}
    {j a x : α → ℕ}
    (hD : ComputableInPolyTime D encIn (encNoncommABPData p))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hC : ComputableInPolyTime C encIn (encZModMat p))
    (hj : ComputableInPolyTime j encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun q => (D q).transEntry (k q) (C q) (j q) (a q) (x q))
      encIn (encZMod p) := by
  let encL := encProd (encProd (encNoncommABPData p) encUnary) (encZModMat p)
  let encR := encProd (encProd encUnary encUnary) encUnary
  let encPair := encProd encL encR
  let encP := encProd (encProd (encZModMat p) encUnary) (encProd (encZModMat p) encUnary)
  have hbase : ComputableInPolyTime
      (fun q : ((NoncommABPData p × ℕ) × List (List (ZMod p))) × ((ℕ × ℕ) × ℕ) =>
        q.1.1.1.transEntry q.1.1.2 q.1.2 q.2.1.1 q.2.1.2 q.2.2)
      encPair (encZMod p) :=
    (ComputableInPolyTime.foldlWith_spec
      (encIn := encPair) (encP := encP) (encA := encUnary) (encB := encZMod p)
      (encL := encList encUnary)
      (par := fun q =>
        ((q.1.2, q.2.1.2), ((q.1.1.1.weights.getD q.1.1.2 []).getD q.2.2 [], q.2.1.1)))
      (list := fun q => List.range (q.1.1.1.widths.getD q.1.1.2 0))
      (init := fun _ => (0 : ZMod p))
      (step := fun pr acc l =>
        acc + (pr.1.1.getD l []).getD pr.1.2 0 * (pr.2.1.getD l []).getD pr.2.2 0)
      (by polytime) (by polytime) (by polytime) (by polytime)
      (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (PolyBounded.const (zmodMaxLen p)) (fun _ _ acc _ _ => length_encZMod_le acc)).1
  exact hbase.comp (((hD.prod hk).prod hC).prod ((hj.prod ha).prod hx))

private theorem razShpilkaDataStep_polyTime :
    ComputableInPolyTime
      (fun q : (NoncommABPData p × (List ℕ × List (List (ZMod p)))) × ℕ =>
        razShpilkaDataStep q.1.1 q.1.2 q.2)
      (encProd (encProd (encNoncommABPData p)
        (encProd (encList encUnary) (encList (encList (encZMod p))))) encUnary)
      (encProd (encList encUnary) (encList (encList (encZMod p)))) := by
  unfold razShpilkaDataStep
  have harg : ComputableInPolyTime
      (fun q : (NoncommABPData p × (List ℕ × List (List (ZMod p)))) × ℕ =>
        (q.1.2.1.length * q.1.1.numVars,
          razShpilkaDataTransitionRows q.1.1 q.2 q.1.2.1.length q.1.2.2))
      (encProd (encProd (encNoncommABPData p)
        (encProd (encList encUnary) (encList (encList (encZMod p))))) encUnary)
      (encProd encUnary (encZModMat p)) := by
    polytime [razShpilkaDataTransitionRows, NoncommABPData.transRowJ, NoncommABPData.transRowPair]
  have hres := (basisReduce_polyTime (p := p)).comp' harg
  exact hres

@[local fun_prop]
private theorem razShpilkaDataIsZero_polyTime :
    ComputableInPolyTime (razShpilkaDataIsZero (p := p))
      (encNoncommABPData p) encBool := by
  let encIn := encNoncommABPData p
  let encSt := encProd (encList encUnary) (encList (encList (encZMod p)))
  let inv : NoncommABPData p → List ℕ → List ℕ × List (List (ZMod p)) → Prop :=
    fun D _ st =>
      st.1.length ≤ (encIn D).length + 1 ∧
      (∀ i ∈ st.1, i ≤ (encIn D).length) ∧
      st.2.length ≤ (encIn D).length + 1 ∧
      (∀ r ∈ st.2, r.length ≤ (encIn D).length + 1)
  have hpreserve : ∀ (D : NoncommABPData p) (consumed : List ℕ)
      (st : List ℕ × List (List (ZMod p))) (k : ℕ),
      consumed ++ [k] <+: List.range D.degree →
      inv D consumed st →
      inv D (consumed ++ [k]) (razShpilkaDataStep D st k) := by
    intro D _ st k _ _
    set rows := razShpilkaDataTransitionRows D k st.1.length st.2
    have hspec := basisReduce_spec (st.1.length * D.numVars) rows
    have hrows_len : rows.length = D.widths.getD (k + 1) 0 := by
      simp [rows, razShpilkaDataTransitionRows]
    have hrows_le : rows.length ≤ (encIn D).length :=
      hrows_len ▸ (getD_nat_le_length_encList_unary D.widths (k + 1)).trans
        (encNoncommABPData_widths_length_le p D)
    dsimp only [inv, razShpilkaDataStep]
    exact ⟨hspec.1.trans (hrows_le.trans (Nat.le_succ _)),
      fun i hi => Nat.le_trans (Nat.le_of_lt (hspec.2.1 i hi)) hrows_le,
      hspec.2.2.1.le.trans (hrows_le.trans (Nat.le_succ _)),
      fun r hr => (hspec.2.2.2.1 r hr).trans (hspec.1.trans (hrows_le.trans (Nat.le_succ _)))⟩
  have hbound : ∀ (D : NoncommABPData p) (consumed : List ℕ)
      (st : List ℕ × List (List (ZMod p))),
      consumed <+: List.range D.degree → inv D consumed st →
        (encSt st).length ≤ (4 * zmodListUnitBound p + 12) * ((encIn D).length + 1) ^ 2 := by
    intro D _ st _ ⟨h1, h2, h3, h4⟩
    set L := (encIn D).length
    have hst1 := (length_encList_unary_le st.1 h2).trans (Nat.mul_le_mul_right _ h1)
    have hst2 := (length_encList_list_zmod_le st.2 h4).trans (Nat.mul_le_mul_right _ h3)
    have hpair : (encSt st).length = 2 * ((encList encUnary) st.1).length + 1 +
        ((encList (encList (encZMod p))) st.2).length := length_encProd _ _ st
    nlinarith
  have hfold : ComputableInPolyTime
      (fun D : NoncommABPData p => (List.range D.degree).foldl (razShpilkaDataStep D) ([0], [[1]]))
      encIn encSt :=
    (ComputableInPolyTime.foldlWith_spec
      (encIn := encIn) (encP := encIn) (encA := encUnary) (encB := encSt) (encL := encList encUnary)
      (par := id) (list := fun D => List.range D.degree) (init := fun _ => ([0], [[1]]))
      (by polytime) (by polytime) (by polytime)
      razShpilkaDataStep_polyTime inv (fun _ => by simp [inv]) hpreserve
      (PolyBounded.of_forall_le _ 2 (fun _ => le_rfl)) hbound).1
  polytime [razShpilkaDataIsZero]

@[local aesop safe apply (rule_sets := [PolyTime])]
private theorem razShpilkaDataIsZero_comp_polyTime {α : Type} {encIn : α ↪ List Bool}
    {D : α → NoncommABPData p} (hD : ComputableInPolyTime D encIn (encNoncommABPData p)) :
    ComputableInPolyTime (fun x => razShpilkaDataIsZero (D x)) encIn encBool :=
  razShpilkaDataIsZero_polyTime.comp' hD

/-- **Complexity certification for layered non-commutative ABP PIT**: for each fixed prime field
`ZMod p` (`[Fact p.Prime]`), `NoncommABPPIT p ∈ Cslib.Complexity.P (encNoncommABPData p)`. -/
theorem noncommABPPIT_mem_P (p : ℕ) [Fact p.Prime] :
    NoncommABPPIT p ∈ Cslib.Complexity.P (encNoncommABPData p) := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨razShpilkaDataIsZero, razShpilkaDataIsZero_polyTime, fun D => ?_⟩
  exact (razShpilkaDataIsZero_eq_true_iff D).symm

/-- Extract the left `NoncommABPData p` from a `NoncommABPPairData p`. -/
@[expose] def NoncommABPPairData.lhs {p : ℕ} (P : NoncommABPPairData p) : NoncommABPData p :=
  ⟨P.numVars, P.degree, P.lhsWidths, P.lhsWeights⟩

/-- Extract the right `NoncommABPData p` from a `NoncommABPPairData p`. -/
@[expose] def NoncommABPPairData.rhs {p : ℕ} (P : NoncommABPPairData p) : NoncommABPData p :=
  ⟨P.numVars, P.degree, P.rhsWidths, P.rhsWeights⟩

/-- Language of well-formed layered non-commutative ABP pairs over `ZMod p` computing identical
polynomials. -/
@[expose] def NoncommABPEquiv (p : ℕ) : Set (NoncommABPPairData p) :=
  { P | P.lhs.WellFormed ∧ P.rhs.WellFormed ∧
    P.lhs.toNoncommABP.polynomial = P.rhs.toNoncommABP.polynomial }

/-- Layer width function for the difference `P.lhs - P.rhs`. -/
@[expose] def NoncommABPPairData.subWidthAt {p : ℕ} (P : NoncommABPPairData p) (k : ℕ) : ℕ :=
  if (k == 0) || (k == P.degree) then 1 else P.lhsWidths.getD k 0 + P.rhsWidths.getD k 0

/-- `k = 0` case of `NoncommABPPairData.subEntry`. -/
@[expose] def NoncommABPPairData.subEntryZero {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData p)
    (x i j : ℕ) : ZMod p :=
  let wA1 := P.lhsWidths.getD 1 0
  let valA := (((P.lhsWeights.getD 0 []).getD x []).getD i []).getD j 0
  if P.degree == 1 then
    valA - (((P.rhsWeights.getD 0 []).getD x []).getD 0 []).getD 0 0
  else if j < wA1 then valA
  else -(((P.rhsWeights.getD 0 []).getD x []).getD 0 []).getD (j - wA1) 0

/-- `0 < k` case of `NoncommABPPairData.subEntry`. -/
@[expose] def NoncommABPPairData.subEntryPos {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData p)
    (k x i j : ℕ) : ZMod p :=
  let wA := P.lhsWidths.getD k 0
  let wA1 := P.lhsWidths.getD (k + 1) 0
  let valA := (((P.lhsWeights.getD k []).getD x []).getD i []).getD j 0
  let valB := (((P.rhsWeights.getD k []).getD x []).getD (i - wA) []).getD
    (if k + 1 == P.degree then 0 else j - wA1) 0
  if k + 1 == P.degree then if i < wA then valA else valB
  else if i < wA then if j < wA1 then valA else 0
  else if j < wA1 then 0 else valB

/-- Edge entry `(k, x, i, j)` for the difference `P.lhs - P.rhs` (`1 ≤ P.degree`). -/
@[expose] def NoncommABPPairData.subEntry {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData p)
    (k x i j : ℕ) : ZMod p :=
  if k == 0 then P.subEntryZero x i j else P.subEntryPos k x i j

/-- One row of difference weights `(k, x, i)` for `NoncommABPPairData.subData`. -/
@[expose] def NoncommABPPairData.subRow {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData p)
    (k x i : ℕ) : List (ZMod p) :=
  (List.range (P.subWidthAt (k + 1))).map fun j => P.subEntry k x i j

/-- One variable matrix of difference weights `(k, x)` for `NoncommABPPairData.subData`. -/
@[expose] def NoncommABPPairData.subMat {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData p)
    (k x : ℕ) : List (List (ZMod p)) :=
  (List.range (P.subWidthAt k)).map fun i => P.subRow k x i

/-- One layer of difference weights `k` for `NoncommABPPairData.subData`. -/
@[expose] def NoncommABPPairData.subLayer {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData p)
    (k : ℕ) : List (List (List (ZMod p))) :=
  (List.range P.numVars).map fun x => P.subMat k x

/-- Serialized difference ABP `P.lhs - P.rhs` for `1 ≤ P.degree`. -/
@[expose] def NoncommABPPairData.subData {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData p) :
    NoncommABPData p where
  numVars := P.numVars
  degree := P.degree
  widths := (List.range (P.degree + 1)).map P.subWidthAt
  weights := (List.range P.degree).map fun k => P.subLayer k

/-- Deterministic polynomial-time equivalence checker on `NoncommABPPairData p`. -/
@[expose] def razShpilkaDataEquiv {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData p) : Bool :=
  P.lhs.checkWellFormed && P.rhs.checkWellFormed &&
    if P.degree == 0 then true else razShpilkaDataIsZero P.subData

private theorem subData_wellFormed {p : ℕ} [Fact p.Prime] {P : NoncommABPPairData p}
    (_hd : 1 ≤ P.degree) (_hL : P.lhs.WellFormed) (_hR : P.rhs.WellFormed) :
    P.subData.WellFormed := by
  refine ⟨by simp [NoncommABPPairData.subData], ?_, ?_, by simp [NoncommABPPairData.subData],
    fun k hk => ?_⟩
  · dsimp only [NoncommABPPairData.subData]
    rw [getD_range_map_lt _ _ (Nat.zero_lt_succ P.degree)]
    simp [NoncommABPPairData.subWidthAt]
  · dsimp only [NoncommABPPairData.subData]
    rw [getD_range_map_lt _ _ (Nat.lt_succ_self P.degree)]
    simp [NoncommABPPairData.subWidthAt]
  · have hk' : k < P.degree := hk
    have hlayer : P.subData.weights.getD k [] = (List.range P.numVars).map fun x =>
        (List.range (P.subWidthAt k)).map fun i =>
          (List.range (P.subWidthAt (k + 1))).map fun j => P.subEntry k x i j := by
      dsimp only [NoncommABPPairData.subData, NoncommABPPairData.subLayer,
        NoncommABPPairData.subMat, NoncommABPPairData.subRow]
      exact getD_range_map_lt _ _ hk'
    have hwk : P.subData.widths.getD k 0 = P.subWidthAt k := by
      dsimp only [NoncommABPPairData.subData]
      exact getD_range_map_lt _ _ (Nat.lt_succ_of_le (Nat.le_of_lt hk'))
    have hwk1 : P.subData.widths.getD (k + 1) 0 = P.subWidthAt (k + 1) := by
      dsimp only [NoncommABPPairData.subData]
      exact getD_range_map_lt _ _ (Nat.succ_lt_succ hk')
    rw [hlayer, hwk, hwk1]
    refine ⟨by simp [NoncommABPPairData.subData], fun x hx => ?_⟩
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨by simp, fun r hr => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    simp

private theorem subData_step_eq {p : ℕ} [Fact p.Prime] {P : NoncommABPPairData p}
    (hd : 1 ≤ P.degree) (hL : P.lhs.WellFormed) (hR : P.rhs.WellFormed)
    {k : ℕ} (hk : k < P.degree) (st : List ℕ × List (List (ZMod p))) :
    razShpilkaDataStep P.subData st k =
      razShpilkaStep (P.lhs.toNoncommABP.sub P.rhs.toNoncommABP hd) st k := by
  have hsub_wf := subData_wellFormed hd hL hR
  dsimp only [razShpilkaDataStep, razShpilkaStep]
  congr 1
  rw [razShpilkaDataTransitionRows_eq hsub_wf hk]
  dsimp only [razShpilkaTransitionRows]
  have hw_dat : ∀ m ≤ P.degree, P.subData.toNoncommABP.width m = P.subWidthAt m := fun m hm => by
    rw [P.subData.width_toNoncommABP_eq hsub_wf m]
    exact getD_range_map_lt _ _ (Nat.lt_succ_of_le hm)
  have hw_sub : ∀ m ≤ P.degree,
      P.subData.toNoncommABP.width m = (P.lhs.toNoncommABP.sub P.rhs.toNoncommABP hd).width m := by
    intro m hm
    rw [hw_dat m hm]
    change P.subWidthAt m = subWidth P.lhs.toNoncommABP P.rhs.toNoncommABP m
    dsimp only [subWidth, NoncommABPPairData.subWidthAt]
    rw [P.lhs.width_toNoncommABP_eq hL m, P.rhs.width_toNoncommABP_eq hR m]
    by_cases hm0 : m = 0 <;> by_cases hmd : m = P.degree <;> simp [hm0, hmd, NoncommABPPairData.lhs,
      NoncommABPPairData.rhs]
  refine range_map_congr (hw_sub (k + 1) hk) fun j hj_sub => ?_
  have hj_lt : j < (P.lhs.toNoncommABP.sub P.rhs.toNoncommABP hd).width (k + 1) :=
    hw_sub (k + 1) hk ▸ hj_sub
  refine List.flatMap_congr fun a _ => List.map_congr_left fun x hx => ?_
  have hx_lt : x < P.numVars := List.mem_range.mp hx
  simp only [hj_lt, hj_sub, show x < P.lhs.numVars from hx_lt,
    show x < P.subData.numVars from hx_lt, ↓reduceDIte]
  refine range_foldl_congr (hw_sub k (Nat.le_of_lt hk)) 0 fun acc l hl_sub => ?_
  have hl_lt : l < (P.lhs.toNoncommABP.sub P.rhs.toNoncommABP hd).width k :=
    hw_sub k (Nat.le_of_lt hk) ▸ hl_sub
  simp only [hl_lt, hl_sub, ↓reduceDIte]
  congr 2
  have hk_w : P.subData.toNoncommABP.weight k ⟨x, hx_lt⟩ ⟨l, hl_sub⟩ ⟨j, hj_sub⟩ =
      P.subEntry k x l j := by
    change (((P.subData.weights.getD k []).getD x []).getD l []).getD j 0 = _
    dsimp only [NoncommABPPairData.subData, NoncommABPPairData.subLayer,
      NoncommABPPairData.subMat, NoncommABPPairData.subRow]
    rw [getD_range_map_lt _ _ hk, getD_range_map_lt _ _ hx_lt,
      getD_range_map_lt _ _ (hw_dat k (Nat.le_of_lt hk) ▸ hl_sub),
      getD_range_map_lt _ _ (hw_dat (k + 1) hk ▸ hj_sub)]
  rw [hk_w]
  change _ = subWeight P.lhs.toNoncommABP P.rhs.toNoncommABP hd k ⟨x, hx_lt⟩ ⟨l, hl_lt⟩ ⟨j, hj_lt⟩
  dsimp only [NoncommABPPairData.subEntry, NoncommABPPairData.subEntryZero,
    NoncommABPPairData.subEntryPos, subWeight, NoncommABPData.toNoncommABP, Matrix.of_apply]
  by_cases hk0 : k = 0
  · subst hk0
    have hl1 : l < P.subWidthAt 0 := hw_dat 0 (Nat.zero_le _) ▸ hl_sub
    have hl0 : l = 0 := Nat.lt_one_iff.mp (by simpa [NoncommABPPairData.subWidthAt] using hl1)
    subst hl0
    by_cases hd1 : P.degree = 1
    · have hj1 : j < P.subWidthAt 1 := hw_dat 1 hk ▸ hj_sub
      have hj0 : j = 0 := Nat.lt_one_iff.mp
        (by simpa [NoncommABPPairData.subWidthAt, hd1] using hj1)
      subst hj0
      simp [hd1, NoncommABPPairData.lhs, NoncommABPPairData.rhs]
    · simp [beq_false_of_ne hd1, hd1, Ne.symm hd1, NoncommABPData.widthAt,
        NoncommABPPairData.lhs, NoncommABPPairData.rhs]
  · by_cases hkd : k + 1 = P.degree
    · have hj1 : j < P.subWidthAt (k + 1) := hw_dat (k + 1) hk ▸ hj_sub
      have hj0 : j = 0 := Nat.lt_one_iff.mp
        (by simpa [NoncommABPPairData.subWidthAt, hkd] using hj1)
      subst hj0
      simp [hk0, beq_false_of_ne hk0, hkd, Nat.ne_of_lt hk, NoncommABPData.widthAt,
        NoncommABPPairData.lhs, NoncommABPPairData.rhs]
    · simp [hk0, beq_false_of_ne hk0, hkd, beq_false_of_ne hkd, Nat.ne_of_lt hk,
        Nat.lt_of_le_of_ne hk hkd, NoncommABPData.widthAt,
        NoncommABPPairData.lhs, NoncommABPPairData.rhs]

private theorem subData_layers_eq {p : ℕ} [Fact p.Prime] {P : NoncommABPPairData p}
    (hd : 1 ≤ P.degree) (hL : P.lhs.WellFormed) (hR : P.rhs.WellFormed) :
    (List.range P.degree).foldl (razShpilkaDataStep P.subData) ([0], [[1]]) =
      razShpilkaLayers (P.lhs.toNoncommABP.sub P.rhs.toNoncommABP hd) := by
  have hprefix : ∀ t ≤ P.degree,
      (List.range t).foldl (razShpilkaDataStep P.subData) ([0], [[1]]) =
        (List.range t).foldl (razShpilkaStep (P.lhs.toNoncommABP.sub P.rhs.toNoncommABP hd))
          ([0], [[1]]) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (Nat.le_of_lt ht)]
      exact subData_step_eq hd hL hR ht _
  exact hprefix P.degree le_rfl

theorem razShpilkaDataEquiv_eq_true_iff {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData p) :
    razShpilkaDataEquiv P = true ↔ P ∈ NoncommABPEquiv p := by
  dsimp only [razShpilkaDataEquiv, NoncommABPEquiv, Set.mem_ofPred_eq]
  rw [Bool.and_eq_true, Bool.and_eq_true, P.lhs.checkWellFormed_eq_true_iff,
    P.rhs.checkWellFormed_eq_true_iff]
  by_cases hd0 : P.degree = 0
  · simp only [hd0, beq_self_eq_true, ↓reduceIte, and_true]
    have hpoly : ∀ C : NoncommABPData p, C.degree = 0 → C.toNoncommABP.polynomial = 1 := by
      rintro ⟨n, d, ws, wts⟩ hC0
      dsimp only at hC0
      subst hC0
      rw [polynomial_eq_pre_deg, NoncommABP.pre_zero]
    exact ⟨fun ⟨hL, hR⟩ => ⟨hL, hR, (hpoly P.lhs hd0).trans (hpoly P.rhs hd0).symm⟩,
      fun ⟨hL, hR, _⟩ => ⟨hL, hR⟩⟩
  · have hd1 : 1 ≤ P.degree := Nat.pos_of_ne_zero hd0
    simp only [beq_false_of_ne hd0, Bool.false_eq_true, ↓reduceIte]
    have hfold_eq : ∀ (hL : P.lhs.WellFormed) (hR : P.rhs.WellFormed),
        razShpilkaDataIsZero P.subData =
          razShpilkaIsZero (P.lhs.toNoncommABP.sub P.rhs.toNoncommABP hd1) := fun hL hR => by
      have hwf := subData_wellFormed hd1 hL hR
      simp only [razShpilkaDataIsZero, P.subData.checkWellFormed_eq_true_iff.mpr hwf,
        Bool.true_and, razShpilkaIsZero]
      exact congrArg (fun st => st.1.isEmpty) (subData_layers_eq hd1 hL hR)
    constructor
    · rintro ⟨⟨hL, hR⟩, hzero⟩
      rw [hfold_eq hL hR, razShpilkaIsZero_eq_true_iff] at hzero
      erw [polynomial_sub, sub_eq_zero] at hzero
      exact ⟨hL, hR, hzero⟩
    · rintro ⟨hL, hR, heq⟩
      refine ⟨⟨hL, hR⟩, ?_⟩
      rw [hfold_eq hL hR, razShpilkaIsZero_eq_true_iff]
      erw [polynomial_sub, sub_eq_zero]
      exact heq

private theorem razShpilkaDataEquiv_polyTime :
    ComputableInPolyTime (razShpilkaDataEquiv (p := p))
      (encNoncommABPPairData p) encBool := by
  polytime [razShpilkaDataEquiv, NoncommABPPairData.lhs, NoncommABPPairData.rhs,
    NoncommABPPairData.subData, NoncommABPPairData.subLayer, NoncommABPPairData.subMat,
    NoncommABPPairData.subRow, NoncommABPPairData.subEntry, NoncommABPPairData.subEntryZero,
    NoncommABPPairData.subEntryPos, NoncommABPPairData.subWidthAt]

/-- **Complexity certification for layered non-commutative ABP equivalence**: for each fixed prime
field `ZMod p` (`[Fact p.Prime]`),
`NoncommABPEquiv p ∈ Cslib.Complexity.P (encNoncommABPPairData p)`. -/
theorem noncommABPEquiv_mem_P (p : ℕ) [Fact p.Prime] :
    NoncommABPEquiv p ∈ Cslib.Complexity.P (encNoncommABPPairData p) := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨razShpilkaDataEquiv, razShpilkaDataEquiv_polyTime, fun P => ?_⟩
  exact (razShpilkaDataEquiv_eq_true_iff P).symm

end NoncommABPPolyTime

attribute [local fun_prop] razShpilkaDataIsZero_polyTime
attribute [local aesop safe apply (rule_sets := [PolyTime])] razShpilkaDataIsZero_comp_polyTime

section GeneralNoncommABPPolyTime

open Cslib.Circuits

/-- Interpret a serialized `GeneralNoncommABPData p` as a formal `GeneralNoncommABP (ZMod p)
(Fin G.numVars)`. Off-upper-triangular entries in raw input are zeroed out so topological
ordering holds unconditionally and matches raw entries on every well-formed input. -/
@[expose] def GeneralNoncommABPData.toGeneralNoncommABP {p : ℕ}
    (G : GeneralNoncommABPData p) : GeneralNoncommABP (ZMod p) (Fin G.numVars) where
  inner := G.inner
  constWeight := Matrix.of fun i j =>
    if i.val < j.val then (G.constRows.getD i.val []).getD j.val 0 else 0
  varWeight x := Matrix.of fun i j =>
    if i.val < j.val then ((G.varMats.getD x.val []).getD i.val []).getD j.val 0 else 0
  constWeight_eq_zero i j hji := by simp [not_lt.mpr hji]
  varWeight_eq_zero x i j hji := by simp [not_lt.mpr hji]

/-- Dimension and strict upper triangularity predicate for an `m × m` matrix over `ZMod p`. -/
@[expose] def ZModUpperTriMat (p m : ℕ) (M : List (List (ZMod p))) : Prop :=
  M.length = m ∧
  (∀ r ∈ M, r.length = m) ∧
  ∀ i j, i < m → j ≤ i → (M.getD i []).getD j 0 = 0

/-- Dimension and strict upper triangularity well-formedness predicate for
`GeneralNoncommABPData p`. -/
@[expose] def GeneralNoncommABPData.WellFormed {p : ℕ} (G : GeneralNoncommABPData p) : Prop :=
  ZModUpperTriMat p (G.inner + 2) G.constRows ∧
  G.varMats.length = G.numVars ∧
  ∀ M ∈ G.varMats, ZModUpperTriMat p (G.inner + 2) M

/-- Boolean checker for strict upper triangularity and square `m × m` shape. -/
@[expose] def checkUpperTriMat {p : ℕ} [Fact p.Prime] (m : ℕ)
    (M : List (List (ZMod p))) : Bool :=
  (M.length == m) &&
  (List.range m).all fun i =>
    let row := M.getD i []
    (row.length == m) &&
    (List.range (i + 1)).all fun j => row.getD j 0 == 0

theorem checkUpperTriMat_eq_true_iff {p : ℕ} [Fact p.Prime] (m : ℕ)
    (M : List (List (ZMod p))) :
    checkUpperTriMat m M = true ↔ ZModUpperTriMat p m M := by
  dsimp only [checkUpperTriMat, ZModUpperTriMat]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun r hr => ?_, fun i j hi hji => ?_⟩
    · rw [List.mem_iff_getElem] at hr
      obtain ⟨i, hi, rfl⟩ := hr
      have hlt : i < m := by omega
      have hr' := (hall i hlt).1
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr'
    · exact (hall i hi).2 j (Nat.lt_succ_of_le hji)
  · rintro ⟨hm, hrows, htri⟩
    refine ⟨hm, fun i hi => ⟨?_, fun j hj => htri i j hi (Nat.lt_succ_iff.mp hj)⟩⟩
    have hi' : i < M.length := hm ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact hrows _ (List.getElem_mem hi')

/-- Boolean well-formedness checker for `GeneralNoncommABPData p`. -/
@[expose] def GeneralNoncommABPData.checkWellFormed {p : ℕ} [Fact p.Prime]
    (G : GeneralNoncommABPData p) : Bool :=
  checkUpperTriMat (G.inner + 2) G.constRows &&
  (G.varMats.length == G.numVars) &&
  G.varMats.all (checkUpperTriMat (G.inner + 2))

theorem GeneralNoncommABPData.checkWellFormed_eq_true_iff {p : ℕ} [Fact p.Prime]
    (G : GeneralNoncommABPData p) :
    G.checkWellFormed = true ↔ G.WellFormed := by
  dsimp only [GeneralNoncommABPData.checkWellFormed, GeneralNoncommABPData.WellFormed]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, checkUpperTriMat_eq_true_iff]
  tauto

/-- Language of well-formed general (unlayered) non-commutative ABPs over `ZMod p` computing
the zero polynomial. -/
@[expose] def GeneralNoncommABPPIT (p : ℕ) : Set (GeneralNoncommABPData p) :=
  { G | G.WellFormed ∧ G.toGeneralNoncommABP.polynomial = 0 }

private theorem GeneralNoncommABPData.constWeight_eq {p : ℕ} {G : GeneralNoncommABPData p}
    (hG : G.WellFormed) (i j : Fin (G.inner + 2)) :
    G.toGeneralNoncommABP.constWeight i j = (G.constRows.getD i.val []).getD j.val 0 := by
  dsimp only [GeneralNoncommABPData.toGeneralNoncommABP, Matrix.of_apply]
  split_ifs with hij
  · rfl
  · exact (hG.1.2.2 i.val j.val i.isLt (not_lt.mp hij)).symm

private theorem GeneralNoncommABPData.varWeight_eq {p : ℕ} {G : GeneralNoncommABPData p}
    (hG : G.WellFormed) (x : Fin G.numVars) (i j : Fin (G.inner + 2)) :
    G.toGeneralNoncommABP.varWeight x i j =
      ((G.varMats.getD x.val []).getD i.val []).getD j.val 0 := by
  dsimp only [GeneralNoncommABPData.toGeneralNoncommABP, Matrix.of_apply]
  split_ifs with hij
  · rfl
  · have hx' : x.val < G.varMats.length := hG.2.1.symm ▸ x.isLt
    have hM : ZModUpperTriMat p (G.inner + 2) (G.varMats.getD x.val []) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx', Option.getD_some]
      exact hG.2.2 _ (List.getElem_mem hx')
    exact (hM.2.2 i.val j.val i.isLt (not_lt.mp hij)).symm

section GeneralAlgorithms

variable {p : ℕ} [Fact p.Prime]

/-- Zero `m × m` matrix over `ZMod p`. -/
@[expose] def matZeroData (p : ℕ) [Fact p.Prime] (m : ℕ) : List (List (ZMod p)) :=
  List.replicate m (List.replicate m 0)

/-- Row `i` of the `m × m` identity matrix over `ZMod p`. -/
@[expose] def matIdRowData (p : ℕ) [Fact p.Prime] (m i : ℕ) : List (ZMod p) :=
  (List.range m).map fun j => if i == j then 1 else 0

/-- `m × m` identity matrix over `ZMod p`. -/
@[expose] def matIdData (p : ℕ) [Fact p.Prime] (m : ℕ) : List (List (ZMod p)) :=
  (List.range m).map fun i => matIdRowData p m i

/-- Entrywise sum of two length-`m` rows over `ZMod p`. -/
@[expose] def matAddRowData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (r₁ r₂ : List (ZMod p)) : List (ZMod p) :=
  (List.range m).map fun j => r₁.getD j 0 + r₂.getD j 0

/-- Entrywise sum of two `m × m` matrices over `ZMod p`. -/
@[expose] def matAddData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (A B : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range m).map fun i => matAddRowData p m (A.getD i []) (B.getD i [])

/-- Entry `(i, j)` of the `m × m` matrix product `A * B` over `ZMod p`. -/
@[expose] def matMulEntryData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (A B : List (List (ZMod p))) (i j : ℕ) : ZMod p :=
  (List.range m).foldl (fun acc k => acc + (A.getD i []).getD k 0 * (B.getD k []).getD j 0) 0

/-- Row `i` of the `m × m` matrix product `A * B` over `ZMod p`. -/
@[expose] def matMulRowData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (A B : List (List (ZMod p))) (i : ℕ) : List (ZMod p) :=
  (List.range m).map fun j => matMulEntryData p m A B i j

/-- `m × m` matrix product `A * B` over `ZMod p`. -/
@[expose] def matMulData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (A B : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range m).map fun i => matMulRowData p m A B i

/-- One Horner iteration `T ↦ I + C * T` for computing the nilpotent closure `∑ r < m, C^r`. -/
@[expose] def constClosureStep (p : ℕ) [Fact p.Prime] (m : ℕ)
    (C T : List (List (ZMod p))) (_k : ℕ) : List (List (ZMod p)) :=
  matAddData p m (matIdData p m) (matMulData p m C T)

/-- Concrete nilpotent closure `∑ r < m, C ^ r` for an `m × m` matrix `C` over `ZMod p`. -/
@[expose] def constClosureData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (C : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range m).foldl (constClosureStep p m C) (matZeroData p m)

/-- Row `0` (source layer transitions) of `A.toNoncommABP d` for `d ≥ 2`. -/
@[expose] def generalLayerDataZeroMat (p : ℕ) [Fact p.Prime] (inner : ℕ)
    (stepM : List (List (ZMod p))) : List (List (ZMod p)) :=
  [(List.range inner).map fun j => (stepM.getD 0 []).getD (j + 1) 0]

/-- Internal transition row `i` of `A.toNoncommABP d` for `1 ≤ k < d - 1`. -/
@[expose] def generalLayerDataMidRow (p : ℕ) [Fact p.Prime] (inner : ℕ)
    (stepM : List (List (ZMod p))) (i : ℕ) : List (ZMod p) :=
  (List.range inner).map fun j => (stepM.getD (i + 1) []).getD (j + 1) 0

/-- Internal transition matrix of `A.toNoncommABP d` for `1 ≤ k < d - 1`. -/
@[expose] def generalLayerDataMidMat (p : ℕ) [Fact p.Prime] (inner : ℕ)
    (stepM : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range inner).map fun i => generalLayerDataMidRow p inner stepM i

/-- Final transition matrix (layer `d - 1`) of `A.toNoncommABP d` for `d ≥ 2`. -/
@[expose] def generalLayerDataLastMat (p : ℕ) [Fact p.Prime] (inner : ℕ)
    (lastM : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range inner).map fun i => [(lastM.getD (i + 1) []).getD (inner + 1) 0]

/-- Transition matrix at layer `k` for variable `x` in the degree-`d` homogenization of a
general ABP with precomputed `stepM = T * V_x` and `lastM = T * V_x * T`. -/
@[expose] def generalLayerDataMat (p : ℕ) [Fact p.Prime] (inner d k : ℕ)
    (stepM lastM : List (List (ZMod p))) : List (List (ZMod p)) :=
  if d == 1 then
    [[(lastM.getD 0 []).getD (inner + 1) 0]]
  else if k == 0 then
    generalLayerDataZeroMat p inner stepM
  else if k + 1 == d then
    generalLayerDataLastMat p inner lastM
  else
    generalLayerDataMidMat p inner stepM

/-- Layer-`k` variable-indexed transition table for the degree-`d` homogenization of a
general ABP. -/
@[expose] def generalToLayeredDataLayer (p : ℕ) [Fact p.Prime] (n inner d : ℕ)
    (stepMats lastMats : List (List (List (ZMod p)))) (k : ℕ) : List (List (List (ZMod p))) :=
  (List.range n).map fun x =>
    generalLayerDataMat p inner d k (stepMats.getD x []) (lastMats.getD x [])

/-- Concrete degree-`d` layered homogenization (`1 ≤ d`) from precomputed `stepMats` and
`lastMats`. -/
@[expose] def generalToLayeredData (p : ℕ) [Fact p.Prime] (n inner d : ℕ)
    (stepMats lastMats : List (List (List (ZMod p)))) : NoncommABPData p where
  numVars := n
  degree := d
  widths := (List.range (d + 1)).map fun k => if (k == 0) || (k == d) then 1 else inner
  weights := (List.range d).map fun k =>
    generalToLayeredDataLayer p n inner d stepMats lastMats k

/-- **Native polynomial-time Raz–Shpilka PIT for general non-commutative ABPs** over
`ZMod p`: checks strict upper triangularity, zero constant term via the nilpotent closure
`T = ∑ r < N, C ^ r`, and layered Raz–Shpilka PIT for every positive degree `1 ≤ d ≤ inner + 1`. -/
@[expose] def razShpilkaGeneralDataIsZero {p : ℕ} [Fact p.Prime]
    (G : GeneralNoncommABPData p) : Bool :=
  let N := G.inner + 2
  let T := constClosureData p N G.constRows
  let stepMats := (List.range G.numVars).map fun x =>
    matMulData p N T (G.varMats.getD x [])
  let lastMats := (List.range G.numVars).map fun x =>
    matMulData p N (stepMats.getD x []) T
  G.checkWellFormed &&
  ((T.getD 0 []).getD (G.inner + 1) 0 == 0) &&
  (List.range (G.inner + 1)).all fun m =>
    razShpilkaDataIsZero (generalToLayeredData p G.numVars G.inner (m + 1) stepMats lastMats)

private theorem matZeroData_shape (m : ℕ) :
    (matZeroData p m).length = m ∧ ∀ r ∈ matZeroData p m, r.length = m := by
  dsimp only [matZeroData]
  refine ⟨List.length_replicate, fun r hr => ?_⟩
  rw [List.mem_replicate] at hr
  rw [hr.2, List.length_replicate]

private theorem matZeroData_entry {m i j : ℕ} :
    ((matZeroData p m).getD i []).getD j 0 = 0 := by
  dsimp only [matZeroData]
  by_cases hi : i < m
  · have hrow : (List.replicate m (List.replicate m (0 : ZMod p))).getD i [] =
        List.replicate m 0 := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hrow]
    by_cases hj : j < m
    · simp [List.getD_eq_getElem?_getD, hj]
    · simp [List.getD_eq_getElem?_getD, not_lt.mp hj]
  · simp [List.getD_eq_getElem?_getD, not_lt.mp hi]

private theorem matAddData_shape (m : ℕ) (A B : List (List (ZMod p))) :
    (matAddData p m A B).length = m ∧ ∀ r ∈ matAddData p m A B, r.length = m := by
  dsimp only [matAddData, matAddRowData]
  refine ⟨by simp, fun r hr => ?_⟩
  rw [List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp

private theorem matAddData_entry {m : ℕ} (A B : List (List (ZMod p)))
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    ((matAddData p m A B).getD i []).getD j 0 =
      (A.getD i []).getD j 0 + (B.getD i []).getD j 0 := by
  dsimp only [matAddData, matAddRowData]
  rw [getD_range_map_lt _ _ hi, getD_range_map_lt _ _ hj]

private theorem matIdData_entry {m i j : ℕ} (hi : i < m) (hj : j < m) :
    ((matIdData p m).getD i []).getD j 0 = if i = j then 1 else 0 := by
  dsimp only [matIdData, matIdRowData]
  rw [getD_range_map_lt _ _ hi, getD_range_map_lt _ _ hj]
  simp

private theorem matMulData_entry {m : ℕ} (A B : List (List (ZMod p)))
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    ((matMulData p m A B).getD i []).getD j 0 =
      ∑ k : Fin m, (A.getD i []).getD k.val 0 * (B.getD k.val []).getD j 0 := by
  dsimp only [matMulData, matMulRowData, matMulEntryData]
  rw [getD_range_map_lt _ _ hi, getD_range_map_lt _ _ hj, sum_range_eq_foldl_zmod]
  exact Fin.sum_univ_eq_sum_range
    (fun k => (A.getD i []).getD k 0 * (B.getD k []).getD j 0) m |>.symm

private theorem constClosureData_eq {G : GeneralNoncommABPData p} (hG : G.WellFormed) :
    ∀ (t : ℕ), t ≤ G.inner + 2 →
      ∀ i j : Fin (G.inner + 2),
        (((List.range t).foldl (constClosureStep p (G.inner + 2) G.constRows)
            (matZeroData p (G.inner + 2))).getD i.val []).getD j.val 0 =
          (∑ r ∈ Finset.range t, G.toGeneralNoncommABP.constWeight ^ r) i j := by
  intro t ht
  induction t with
  | zero =>
    intro i j
    rw [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty, matZeroData_entry]
    rfl
  | succ t ih =>
    intro i j
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ', pow_zero]
    erw [Matrix.add_apply, Matrix.one_apply]
    rw [add_comm ((∑ k ∈ Finset.range t, G.toGeneralNoncommABP.constWeight ^ (k + 1)) i j)]
    dsimp only [constClosureStep]
    rw [matAddData_entry _ _ i.isLt j.isLt, matIdData_entry i.isLt j.isLt,
        matMulData_entry _ _ i.isLt j.isLt]
    congr 1
    · by_cases hij : i = j
      · subst hij
        simp
      · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [hij, hval]
    · have hmul : (∑ k : Fin (G.inner + 2),
          (G.constRows.getD i.val []).getD k.val 0 *
            (((List.range t).foldl (constClosureStep p (G.inner + 2) G.constRows)
                (matZeroData p (G.inner + 2))).getD k.val []).getD j.val 0) =
          (G.toGeneralNoncommABP.constWeight *
            ∑ r ∈ Finset.range t, G.toGeneralNoncommABP.constWeight ^ r) i j := by
        erw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [G.constWeight_eq hG i k, ih (Nat.le_of_lt ht) k j]
      erw [hmul, Matrix.mul_sum, Matrix.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← pow_succ']

private theorem constClosureData_apply {G : GeneralNoncommABPData p} (hG : G.WellFormed)
    (i j : Fin (G.inner + 2)) :
    ((constClosureData p (G.inner + 2) G.constRows).getD i.val []).getD j.val 0 =
      G.toGeneralNoncommABP.constClosure i j := by
  exact constClosureData_eq hG (G.inner + 2) le_rfl i j

private theorem stepMats_apply {G : GeneralNoncommABPData p} (hG : G.WellFormed)
    (x : Fin G.numVars) (i j : Fin (G.inner + 2)) :
    let N := G.inner + 2
    let T := constClosureData p N G.constRows
    let stepMats := (List.range G.numVars).map fun y => matMulData p N T (G.varMats.getD y [])
    ((stepMats.getD x.val []).getD i.val []).getD j.val 0 =
      (G.toGeneralNoncommABP.constClosure * G.toGeneralNoncommABP.varWeight x) i j := by
  intro N T stepMats
  dsimp only [stepMats]
  have hmul : (G.toGeneralNoncommABP.constClosure * G.toGeneralNoncommABP.varWeight x) i j =
      ∑ k : Fin (G.inner + 2),
        G.toGeneralNoncommABP.constClosure i k * G.toGeneralNoncommABP.varWeight x k j :=
    Matrix.mul_apply
  rw [hmul, getD_range_map_lt _ _ x.isLt, matMulData_entry _ _ i.isLt j.isLt]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [constClosureData_apply hG i k, G.varWeight_eq hG x k j]

private theorem lastMats_apply {G : GeneralNoncommABPData p} (hG : G.WellFormed)
    (x : Fin G.numVars) (i j : Fin (G.inner + 2)) :
    let N := G.inner + 2
    let T := constClosureData p N G.constRows
    let stepMats := (List.range G.numVars).map fun y => matMulData p N T (G.varMats.getD y [])
    let lastMats := (List.range G.numVars).map fun y => matMulData p N (stepMats.getD y []) T
    ((lastMats.getD x.val []).getD i.val []).getD j.val 0 =
      (G.toGeneralNoncommABP.constClosure * G.toGeneralNoncommABP.varWeight x *
        G.toGeneralNoncommABP.constClosure) i j := by
  intro N T stepMats lastMats
  dsimp only [lastMats]
  have hmul : (G.toGeneralNoncommABP.constClosure * G.toGeneralNoncommABP.varWeight x *
      G.toGeneralNoncommABP.constClosure) i j =
      ∑ k : Fin (G.inner + 2),
        (G.toGeneralNoncommABP.constClosure * G.toGeneralNoncommABP.varWeight x) i k *
          G.toGeneralNoncommABP.constClosure k j :=
    Matrix.mul_apply
  rw [hmul, getD_range_map_lt _ _ x.isLt, matMulData_entry _ _ i.isLt j.isLt]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [stepMats_apply hG x i k, constClosureData_apply hG k j]

private theorem generalToLayeredData_wellFormed (n inner : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (stepMats lastMats : List (List (List (ZMod p)))) :
    (generalToLayeredData p n inner d stepMats lastMats).WellFormed := by
  refine ⟨by simp [generalToLayeredData], ?_, ?_, by simp [generalToLayeredData], ?_⟩
  · dsimp only [generalToLayeredData]
    rw [getD_range_map_lt _ _ (Nat.zero_lt_of_lt (by omega : 0 < d + 1))]
    simp
  · dsimp only [generalToLayeredData]
    rw [getD_range_map_lt _ _ (Nat.lt_succ_self d)]
    simp
  · intro k hk
    dsimp only [generalToLayeredData, generalToLayeredDataLayer] at hk ⊢
    rw [getD_range_map_lt _ _ hk]
    refine ⟨by simp, fun M hM => ?_⟩
    rw [List.mem_map] at hM
    obtain ⟨x, _, rfl⟩ := hM
    rw [getD_range_map_lt _ _ (by omega : k < d + 1),
      getD_range_map_lt _ _ (by omega : k + 1 < d + 1)]
    dsimp only [generalLayerDataMat, generalLayerDataZeroMat, generalLayerDataMidMat,
      generalLayerDataMidRow, generalLayerDataLastMat]
    by_cases hd1 : d = 1
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [hd1]
    · have hbd1 : (d == 1) = false := beq_false_of_ne hd1
      by_cases hk0 : k = 0
      · subst hk0
        have hk0d : (0 == d) = false := beq_false_of_ne (by omega)
        have h1d : (1 == d) = false := beq_false_of_ne (Ne.symm hd1)
        simp [hbd1, hk0d, h1d]
      · have hbk0 : (k == 0) = false := beq_false_of_ne hk0
        have hkd : (k == d) = false := beq_false_of_ne (by omega)
        by_cases hk1d : k + 1 = d
        · simp [hbd1, hbk0, hkd, hk1d]
        · have hbk1d : (k + 1 == d) = false := beq_false_of_ne hk1d
          simp [hbd1, hbk0, hkd, hbk1d]

private theorem generalToLayeredData_width_eq (G : GeneralNoncommABPData p)
    {d : ℕ} (hd : 1 ≤ d) :
    let N := G.inner + 2
    let T := constClosureData p N G.constRows
    let stepMats := (List.range G.numVars).map fun y => matMulData p N T (G.varMats.getD y [])
    let lastMats := (List.range G.numVars).map fun y => matMulData p N (stepMats.getD y []) T
    ∀ k ≤ d, (generalToLayeredData p G.numVars G.inner d stepMats lastMats).toNoncommABP.width k =
      (G.toGeneralNoncommABP.toNoncommABP d hd).width k := by
  intro N T stepMats lastMats k hk
  set D := generalToLayeredData p G.numVars G.inner d stepMats lastMats
  have hwf : D.WellFormed := generalToLayeredData_wellFormed G.numVars G.inner hd stepMats lastMats
  rw [D.width_toNoncommABP_eq hwf k]
  dsimp only [D, generalToLayeredData]
  rw [getD_range_map_lt _ _ (by omega : k < d + 1)]
  match d, hd with
  | 1, _ =>
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
  | m + 2, _ =>
    by_cases h0 : k = 0
    · subst h0
      rfl
    · by_cases hm : k = m + 2
      · subst hm
        simp [GeneralNoncommABP.toNoncommABP]
      · have hb0 : (k == 0) = false := beq_false_of_ne h0
        have hbm : (k == m + 2) = false := beq_false_of_ne hm
        simp only [GeneralNoncommABP.toNoncommABP, h0, hm, hb0, hbm, or_self,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rfl

private theorem generalToLayeredData_weight_eq_ge_two {G : GeneralNoncommABPData p}
    (hG : G.WellFormed) (m : ℕ) :
    let hd : 1 ≤ m + 2 := by omega
    let N := G.inner + 2
    let T := constClosureData p N G.constRows
    let stepMats := (List.range G.numVars).map fun y => matMulData p N T (G.varMats.getD y [])
    let lastMats := (List.range G.numVars).map fun y => matMulData p N (stepMats.getD y []) T
    let D := generalToLayeredData p G.numVars G.inner (m + 2) stepMats lastMats
    ∀ k < m + 2, ∀ (x : Fin G.numVars) (i : ℕ) (hiD : i < D.toNoncommABP.width k)
      (hiA : i < (G.toGeneralNoncommABP.toNoncommABP (m + 2) hd).width k)
      (j : ℕ) (hjD : j < D.toNoncommABP.width (k + 1))
      (hjA : j < (G.toGeneralNoncommABP.toNoncommABP (m + 2) hd).width (k + 1)),
      D.toNoncommABP.weight k x ⟨i, hiD⟩ ⟨j, hjD⟩ =
        (G.toGeneralNoncommABP.toNoncommABP (m + 2) hd).weight k x ⟨i, hiA⟩ ⟨j, hjA⟩ := by
  intro hd N T stepMats lastMats D k hk x i hiD hiA j hjD hjA
  change (((D.weights.getD k []).getD x.val []).getD i []).getD j 0 = _
  dsimp only [D, generalToLayeredData, generalToLayeredDataLayer]
  rw [getD_range_map_lt _ _ hk, getD_range_map_lt _ _ x.isLt]
  have hbd1 : (m + 2 == 1) = false := beq_false_of_ne (by omega)
  by_cases hk0 : k = 0
  · subst hk0
    have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa [GeneralNoncommABP.toNoncommABP] using hiA)
    subst hi0
    have hjlt : j < G.inner := by
      simpa [GeneralNoncommABP.toNoncommABP, GeneralNoncommABPData.toGeneralNoncommABP] using hjA
    dsimp only [generalLayerDataMat, generalLayerDataZeroMat, GeneralNoncommABP.toNoncommABP]
    simp only [hbd1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, ↓reduceDIte, Matrix.of_apply,
      List.getD_cons_zero]
    rw [getD_range_map_lt _ _ hjlt]
    exact (stepMats_apply hG x 0 ⟨j + 1, by omega⟩).trans
      (congrArg _ (Fin.ext (by simp [GeneralNoncommABP.midIdx])))
  · have hbk0 : (k == 0) = false := beq_false_of_ne hk0
    have hilt : i < G.inner := by
      simpa [GeneralNoncommABP.toNoncommABP, GeneralNoncommABPData.toGeneralNoncommABP, hk0,
        Nat.ne_of_lt hk] using hiA
    by_cases hkm : k = m + 1
    · subst hkm
      have hj0 : j = 0 := Nat.lt_one_iff.mp (by simpa [GeneralNoncommABP.toNoncommABP] using hjA)
      subst hj0
      dsimp only [generalLayerDataMat, generalLayerDataLastMat, GeneralNoncommABP.toNoncommABP]
      simp only [hbd1, hbk0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hk0,
        ↓reduceDIte, Matrix.of_apply]
      rw [getD_range_map_lt _ _ hilt, List.getD_cons_zero]
      exact (lastMats_apply hG x ⟨i + 1, by omega⟩ (Fin.last (G.inner + 1))).trans
        (congrArg₂ _ (Fin.ext (by simp [GeneralNoncommABP.midIdx])) rfl)
    · have hbk1d : (k + 1 == m + 2) = false := beq_false_of_ne (by omega)
      have hjlt : j < G.inner := by
        simpa [GeneralNoncommABP.toNoncommABP, GeneralNoncommABPData.toGeneralNoncommABP,
          hkm] using hjA
      dsimp only [generalLayerDataMat, generalLayerDataMidMat, generalLayerDataMidRow,
        GeneralNoncommABP.toNoncommABP]
      simp only [hbd1, hbk0, hbk1d, Bool.false_eq_true, ↓reduceIte, hk0, hkm,
        show k < m + 1 by omega, ↓reduceDIte, Matrix.of_apply]
      rw [getD_range_map_lt _ _ hilt, getD_range_map_lt _ _ hjlt]
      exact (stepMats_apply hG x ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩).trans
        (congrArg₂ _ (Fin.ext (by simp [GeneralNoncommABP.midIdx]))
          (Fin.ext (by simp [GeneralNoncommABP.midIdx])))

private theorem polynomial_generalToLayeredData {G : GeneralNoncommABPData p} (hG : G.WellFormed)
    {d : ℕ} (hd : 1 ≤ d) :
    let N := G.inner + 2
    let T := constClosureData p N G.constRows
    let stepMats := (List.range G.numVars).map fun y => matMulData p N T (G.varMats.getD y [])
    let lastMats := (List.range G.numVars).map fun y => matMulData p N (stepMats.getD y []) T
    (generalToLayeredData p G.numVars G.inner d stepMats lastMats).toNoncommABP.polynomial =
      (G.toGeneralNoncommABP.toNoncommABP d hd).polynomial := by
  intro N T stepMats lastMats
  set D := generalToLayeredData p G.numVars G.inner d stepMats lastMats
  have hwf : D.WellFormed := generalToLayeredData_wellFormed G.numVars G.inner hd stepMats lastMats
  refine noncommABP_polynomial_eq_of_eq_on D.toNoncommABP (G.toGeneralNoncommABP.toNoncommABP d hd)
    (generalToLayeredData_width_eq G hd) ?_
  obtain rfl | ⟨m, rfl⟩ : d = 1 ∨ ∃ m, d = m + 2 := by
    rcases eq_or_lt_of_le hd with h1 | hgt
    · exact Or.inl h1.symm
    · exact Or.inr ⟨d - 2, by omega⟩
  · intro k hk x i hiD hiA j hjD hjA
    have hk' : k < 1 := hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hi0 : i = 0 := by
      have := D.width_toNoncommABP_eq hwf 0 ▸ hiD
      dsimp only [D, generalToLayeredData] at this
      rw [getD_range_map_lt _ _ (by omega : 0 < 2)] at this
      simp at this
      omega
    have hj0 : j = 0 := by
      have := D.width_toNoncommABP_eq hwf 1 ▸ hjD
      dsimp only [D, generalToLayeredData] at this
      rw [getD_range_map_lt _ _ (by omega : 1 < 2)] at this
      simp at this
      omega
    subst hi0 hj0
    have hx' : x.val < G.numVars := x.isLt
    change (((D.weights.getD 0 []).getD x.val []).getD 0 []).getD 0 0 = _
    dsimp only [D, generalToLayeredData, generalToLayeredDataLayer, generalLayerDataMat,
      GeneralNoncommABP.toNoncommABP]
    rw [getD_range_map_lt _ _ (by omega : 0 < 1), getD_range_map_lt _ _ hx']
    simp only [beq_self_eq_true, ↓reduceIte]
    exact lastMats_apply hG ⟨x.val, hx'⟩ 0 (Fin.last (G.inner + 1))
  · exact generalToLayeredData_weight_eq_ge_two hG m

omit [Fact p.Prime] in
private theorem coeff_edgeMatrix_pow_eq_zero_of_gt {R X : Type*} [CommRing R] [Fintype X]
    (A : GeneralNoncommABP R X) :
    ∀ (r : ℕ) (i j : Fin (A.inner + 2)) (w : FreeMonoid X),
      r < w.toList.length → coeff w ((A.edgeMatrix ^ r) i j) = 0 := by
  intro r
  induction r with
  | zero =>
    intro i j w hw
    rw [pow_zero]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, FreeAlgebra.coeff_one, Finsupp.single_eq_of_ne]
      intro h
      subst h
      simp at hw
    · rw [Matrix.one_apply_ne hij, map_zero]
  | succ r ih =>
    intro i j w hw
    rw [pow_succ, Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [FreeAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ w.toList.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkl : w.toList.length - k ≤ 1
    · have hu : r < (FreeMonoid.ofList (w.toList.take k)).toList.length := by
        simp [List.length_take, Nat.min_eq_left hk_le]
        omega
      rw [ih i m _ hu, zero_mul]
    · have hv_len : 2 ≤ (FreeMonoid.ofList (w.toList.drop k)).toList.length := by
        simp [List.length_drop]
        omega
      set v := FreeMonoid.ofList (w.toList.drop k)
      have hv1 : (1 : FreeMonoid X) ≠ v := by
        intro h
        have hlen := congrArg (fun u : FreeMonoid X => u.toList.length) h
        simp only [FreeMonoid.toList_one, List.length_nil] at hlen
        omega
      have hvx : ∀ x : X, FreeMonoid.of x ≠ v := fun x h => by
        have hlen := congrArg (fun u : FreeMonoid X => u.toList.length) h
        simp only [FreeMonoid.toList_of, List.length_singleton] at hlen
        omega
      have he : coeff v (A.edgeMatrix m j) = 0 := by
        rw [GeneralNoncommABP.edgeMatrix.eq_1, Matrix.of_apply, GeneralNoncommABP.edge.eq_1,
          map_add, FreeAlgebra.coeff_algebraMap, Finsupp.single_eq_of_ne hv1.symm, zero_add,
          map_sum]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [map_smul, FreeAlgebra.coeff_ι, Finsupp.single_eq_of_ne (hvx x).symm, smul_zero]
      rw [he, mul_zero]

private theorem general_polynomial_eq_zero_iff {n : ℕ} (A : GeneralNoncommABP (ZMod p) (Fin n)) :
    A.polynomial = 0 ↔
      A.constClosure 0 (Fin.last (A.inner + 1)) = 0 ∧
        ∀ m < A.inner + 1, (A.toNoncommABP (m + 1) (by omega)).polynomial = 0 := by
  have hc1 : coeff (1 : FreeMonoid (Fin n)) A.polynomial =
      A.constClosure 0 (Fin.last (A.inner + 1)) := by
    rw [GeneralNoncommABP.polynomial.eq_1, GeneralNoncommABP.pathSum.eq_1,
      GeneralNoncommABP.constClosure.eq_1, Matrix.sum_apply, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact coeff_one_pow_entry A r 0 (Fin.last (A.inner + 1))
  constructor
  · intro hzero
    refine ⟨?_, fun m _ => ?_⟩
    · rw [← hc1, hzero, map_zero]
    · refine FreeAlgebra.ext_coeff fun w => ?_
      rw [map_zero]
      by_cases hw : w.toList.length = m + 1
      · rw [A.coeff_polynomial_toNoncommABP (by omega) w hw, hzero, map_zero]
      · exact (A.toNoncommABP (m + 1) (by omega)).isHomogeneous_polynomial.coeff_eq_zero hw
  · rintro ⟨hc0, hdeg⟩
    refine FreeAlgebra.ext_coeff fun w => ?_
    rw [map_zero]
    by_cases hw0 : w.toList.length = 0
    · have hwl : w.toList = [] := List.length_eq_zero_iff.mp hw0
      have hw1 : w = 1 := (FreeMonoid.ofList_toList w).symm.trans (congrArg FreeMonoid.ofList hwl)
      rw [hw1, hc1, hc0]
    · by_cases hwle : w.toList.length ≤ A.inner + 1
      · have hm : w.toList.length - 1 < A.inner + 1 := by omega
        have hlen : w.toList.length = (w.toList.length - 1) + 1 := by omega
        have hpoly := hdeg (w.toList.length - 1) hm
        rw [← A.coeff_polynomial_toNoncommABP (d := (w.toList.length - 1) + 1) (by omega) w hlen,
          hpoly, map_zero]
      · rw [GeneralNoncommABP.polynomial.eq_1, GeneralNoncommABP.pathSum.eq_1,
          Matrix.sum_apply, map_sum]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_lt : r < A.inner + 2 := Finset.mem_range.mp hr
        exact coeff_edgeMatrix_pow_eq_zero_of_gt A r 0 (Fin.last (A.inner + 1)) w (by omega)

/-- **Correctness of native general-ABP PIT**: `razShpilkaGeneralDataIsZero G = true` iff `G`
is well-formed and computes the zero polynomial. -/
theorem razShpilkaGeneralDataIsZero_eq_true_iff (G : GeneralNoncommABPData p) :
    razShpilkaGeneralDataIsZero G = true ↔ G ∈ GeneralNoncommABPPIT p := by
  dsimp only [razShpilkaGeneralDataIsZero, GeneralNoncommABPPIT, Set.mem_ofPred_eq]
  rw [Bool.and_eq_true, Bool.and_eq_true, G.checkWellFormed_eq_true_iff, beq_iff_eq,
    List.all_eq_true]
  simp only [List.mem_range]
  constructor
  · rintro ⟨⟨hG, hc0⟩, hall⟩
    refine ⟨hG, ?_⟩
    rw [general_polynomial_eq_zero_iff]
    refine ⟨?_, fun m hm => ?_⟩
    · erw [← constClosureData_apply hG 0 (Fin.last (G.inner + 1))]
      exact hc0
    · have hm' := (razShpilkaDataIsZero_eq_true_iff _).mp (hall m hm)
      rw [← polynomial_generalToLayeredData hG (d := m + 1) (by omega)]
      exact hm'.2
  · rintro ⟨hG, hzero⟩
    rw [general_polynomial_eq_zero_iff] at hzero
    refine ⟨⟨hG, ?_⟩, fun m hm => ?_⟩
    · have hc := constClosureData_apply hG 0 (Fin.last (G.inner + 1))
      have hz1 : G.toGeneralNoncommABP.constClosure 0 (Fin.last (G.inner + 1)) = 0 := hzero.1
      simpa using hc.trans hz1
    · rw [razShpilkaDataIsZero_eq_true_iff]
      refine ⟨generalToLayeredData_wellFormed _ _ (by omega) _ _, ?_⟩
      rw [polynomial_generalToLayeredData hG (d := m + 1) (by omega)]
      exact hzero.2 m hm

@[local fun_prop]
private theorem generalCheckWellFormed_polyTime :
    ComputableInPolyTime (GeneralNoncommABPData.checkWellFormed (p := p))
      (encGeneralNoncommABPData p) encBool := by
  polytime [GeneralNoncommABPData.checkWellFormed, checkUpperTriMat]

@[local fun_prop]
private theorem matMulEntryData_polyTime {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {A B : α → List (List (ZMod p))} {i j : α → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn (encZModMat p))
    (hB : ComputableInPolyTime B encIn (encZModMat p))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun q => matMulEntryData p (m q) (A q) (B q) (i q) (j q))
      encIn (encZMod p) := by
  let encL := encProd encUnary (encProd (encZModMat p) (encZModMat p))
  let encPair := encProd encL (encProd encUnary encUnary)
  have hbase : ComputableInPolyTime
      (fun q : (ℕ × (List (List (ZMod p)) × List (List (ZMod p)))) × (ℕ × ℕ) =>
        matMulEntryData p q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      encPair (encZMod p) :=
    (ComputableInPolyTime.foldlWith_spec
      (encIn := encPair) (encP := encPair) (encA := encUnary) (encB := encZMod p)
      (encL := encList encUnary)
      (par := id) (list := fun q => List.range q.1.1) (init := fun _ => (0 : ZMod p))
      (step := fun q acc k =>
        acc + (q.1.2.1.getD q.2.1 []).getD k 0 * (q.1.2.2.getD k []).getD q.2.2 0)
      (by polytime) (by polytime) (by polytime) (by polytime)
      (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (.const (zmodMaxLen p)) (fun _ _ z _ _ => length_encZMod_le z)).1
  exact hbase.comp ((hm.prod (hA.prod hB)).prod (hi.prod hj))

@[local fun_prop]
private theorem matMulData_polyTime {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {A B : α → List (List (ZMod p))}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn (encZModMat p))
    (hB : ComputableInPolyTime B encIn (encZModMat p)) :
    ComputableInPolyTime (fun q => matMulData p (m q) (A q) (B q))
      encIn (encZModMat p) := by
  polytime [matMulData, matMulRowData]

@[local fun_prop]
private theorem constClosureData_polyTime {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {C : α → List (List (ZMod p))}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hC : ComputableInPolyTime C encIn (encZModMat p)) :
    ComputableInPolyTime (fun q => constClosureData p (m q) (C q))
      encIn (encZModMat p) := by
  let encPair := encProd encUnary (encZModMat p)
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List (List (ZMod p))) × List (List (ZMod p))) × ℕ =>
        constClosureStep p q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd encPair (encZModMat p)) encUnary) (encZModMat p) := by
    polytime [constClosureStep, matAddData, matAddRowData, matIdData, matIdRowData]
  let inv : (ℕ × List (List (ZMod p))) → List ℕ → List (List (ZMod p)) → Prop :=
    fun q _ T => T.length = q.1 ∧ ∀ r ∈ T, r.length = q.1
  have hbase : ComputableInPolyTime
      (fun q : ℕ × List (List (ZMod p)) => constClosureData p q.1 q.2)
      encPair (encZModMat p) :=
    (ComputableInPolyTime.foldlWith_spec
      (encIn := encPair) (encP := encPair) (encA := encUnary) (encB := encZModMat p)
      (encL := encList encUnary)
      (par := id) (list := fun q => List.range q.1) (init := fun q => matZeroData p q.1)
      (step := fun q => constClosureStep p q.1 q.2)
      (by polytime) (by polytime) (by polytime [matZeroData]) hstep
      inv (fun q => matZeroData_shape q.1) (fun q _ _ _ _ _ => matAddData_shape q.1 _ _)
      (PolyBounded.of_forall_le (2 * zmodListUnitBound p + 2) 2 (fun _ => le_rfl))
      (fun q _ T _ ⟨hlen, hrows⟩ => by
        have hm_le : q.1 ≤ (encPair q).length := by enc_len [encPair]
        have hmat := (length_encList_list_zmod_le T (fun r hr =>
          (hrows r hr).le.trans hm_le)).trans (Nat.mul_le_mul_right _ (hlen.le.trans hm_le))
        nlinarith)).1
  exact hbase.comp (hm.prod hC)

@[local fun_prop]
private theorem generalToLayeredData_polyTime {α : Type} {encIn : α ↪ List Bool}
    {n inner d : α → ℕ} {stepMats lastMats : α → List (List (List (ZMod p)))}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hinner : ComputableInPolyTime inner encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hstep : ComputableInPolyTime stepMats encIn (encZModMatList p))
    (hlast : ComputableInPolyTime lastMats encIn (encZModMatList p)) :
    ComputableInPolyTime
      (fun q => generalToLayeredData p (n q) (inner q) (d q) (stepMats q) (lastMats q))
      encIn (encNoncommABPData p) := by
  polytime [generalToLayeredData, generalToLayeredDataLayer, generalLayerDataMat,
    generalLayerDataZeroMat, generalLayerDataMidMat, generalLayerDataMidRow,
    generalLayerDataLastMat]

@[local fun_prop]
private theorem razShpilkaGeneralDataIsZero_polyTime :
    ComputableInPolyTime (razShpilkaGeneralDataIsZero (p := p))
      (encGeneralNoncommABPData p) encBool := by
  polytime [razShpilkaGeneralDataIsZero]

/-- **Complexity certification for general (unlayered, non-homogeneous) non-commutative ABP PIT**:
for each fixed prime field `ZMod p` (`[Fact p.Prime]`),
`GeneralNoncommABPPIT p ∈ Cslib.Complexity.P (encGeneralNoncommABPData p)`. -/
theorem generalNoncommABPPIT_mem_P (p : ℕ) [Fact p.Prime] :
    GeneralNoncommABPPIT p ∈ Cslib.Complexity.P (encGeneralNoncommABPData p) := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨razShpilkaGeneralDataIsZero, razShpilkaGeneralDataIsZero_polyTime, fun G => ?_⟩
  exact (razShpilkaGeneralDataIsZero_eq_true_iff G).symm

/-- Extract the left component of a `GeneralNoncommABPPairData p`. -/
abbrev GeneralNoncommABPPairData.lhs {p : ℕ}
    (P : GeneralNoncommABPPairData p) : GeneralNoncommABPData p :=
  ⟨P.numVars, P.lhsInner, P.lhsConstRows, P.lhsVarMats⟩

/-- Extract the right component of a `GeneralNoncommABPPairData p`. -/
abbrev GeneralNoncommABPPairData.rhs {p : ℕ}
    (P : GeneralNoncommABPPairData p) : GeneralNoncommABPData p :=
  ⟨P.numVars, P.rhsInner, P.rhsConstRows, P.rhsVarMats⟩

/-- Language of well-formed general non-commutative ABP pairs `(A, B)` computing the same
polynomial over `ZMod p`. -/
@[expose] def GeneralNoncommABPEquiv (p : ℕ) : Set (GeneralNoncommABPPairData p) :=
  { P | P.lhs.WellFormed ∧ P.rhs.WellFormed ∧
    P.lhs.toGeneralNoncommABP.polynomial = P.rhs.toGeneralNoncommABP.polynomial }

/-- Negate row `i` inside `GeneralNoncommABPData.neg`. -/
@[expose] def negMatRow (p : ℕ) [Fact p.Prime] (m : ℕ)
    (M : List (List (ZMod p))) (i : ℕ) : List (ZMod p) :=
  (List.range m).map fun j =>
    if i < j then
      if i == 0 then -((M.getD 0 []).getD j 0) else (M.getD i []).getD j 0
    else 0

/-- Negate a `GeneralNoncommABPData p` by scaling row `0` by `-1`. -/
@[expose] def GeneralNoncommABPData.neg (p : ℕ) [Fact p.Prime]
    (G : GeneralNoncommABPData p) : GeneralNoncommABPData p where
  numVars := G.numVars
  inner := G.inner
  constRows := (List.range (G.inner + 2)).map fun i => negMatRow p (G.inner + 2) G.constRows i
  varMats := (List.range G.numVars).map fun x =>
    (List.range (G.inner + 2)).map fun i => negMatRow p (G.inner + 2) (G.varMats.getD x []) i

/-- Entry `(i, j)` of the direct-sum matrix for `GeneralNoncommABP.add`. -/
@[expose] def addMatEntry (p : ℕ) [Fact p.Prime] (n1 n2 : ℕ)
    (M₁ M₂ : List (List (ZMod p))) (i j : ℕ) : ZMod p :=
  if i < j then
    if i == 0 then
      if j < n1 + 1 then (M₁.getD 0 []).getD j 0
      else if j < n1 + n2 + 1 then (M₂.getD 0 []).getD (j - n1) 0
      else (M₁.getD 0 []).getD (n1 + 1) 0 + (M₂.getD 0 []).getD (n2 + 1) 0
    else if i < n1 + 1 then
      if j < n1 + 1 then (M₁.getD i []).getD j 0
      else if j < n1 + n2 + 1 then 0
      else (M₁.getD i []).getD (n1 + 1) 0
    else if i < n1 + n2 + 1 then
      if j < n1 + 1 then 0
      else if j < n1 + n2 + 1 then (M₂.getD (i - n1) []).getD (j - n1) 0
      else (M₂.getD (i - n1) []).getD (n2 + 1) 0
    else 0
  else 0

/-- Row `i` of `addMat`. -/
@[expose] def addMatRow (p : ℕ) [Fact p.Prime] (n1 n2 : ℕ)
    (M₁ M₂ : List (List (ZMod p))) (i : ℕ) : List (ZMod p) :=
  (List.range (n1 + n2 + 2)).map fun j => addMatEntry p n1 n2 M₁ M₂ i j

/-- Concrete direct-sum `(n1 + n2 + 2) × (n1 + n2 + 2)` matrix for `GeneralNoncommABP.add`. -/
@[expose] def addMat (p : ℕ) [Fact p.Prime] (n1 n2 : ℕ)
    (M₁ M₂ : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range (n1 + n2 + 2)).map fun i => addMatRow p n1 n2 M₁ M₂ i

/-- Concrete direct-sum addition `A + B` of two `GeneralNoncommABPData p` values. -/
@[expose] def GeneralNoncommABPData.add (p : ℕ) [Fact p.Prime]
    (A B : GeneralNoncommABPData p) : GeneralNoncommABPData p where
  numVars := A.numVars
  inner := A.inner + B.inner
  constRows := addMat p A.inner B.inner A.constRows B.constRows
  varMats := (List.range A.numVars).map fun x =>
    addMat p A.inner B.inner (A.varMats.getD x []) (B.varMats.getD x [])

/-- Concrete difference ABP `P.lhs + (-P.rhs)` for equivalence checking. -/
@[expose] def GeneralNoncommABPPairData.subData (p : ℕ) [Fact p.Prime]
    (P : GeneralNoncommABPPairData p) : GeneralNoncommABPData p :=
  GeneralNoncommABPData.add p P.lhs (GeneralNoncommABPData.neg p P.rhs)

/-- **Native polynomial-time Raz–Shpilka equivalence test for general non-commutative ABPs**
over `ZMod p`. -/
@[expose] def razShpilkaGeneralDataEquiv {p : ℕ} [Fact p.Prime]
    (P : GeneralNoncommABPPairData p) : Bool :=
  P.lhs.checkWellFormed && P.rhs.checkWellFormed &&
    razShpilkaGeneralDataIsZero (P.subData p)

private theorem negMat_upperTri (m : ℕ) (M : List (List (ZMod p))) :
    ZModUpperTriMat p m ((List.range m).map fun i => negMatRow p m M i) := by
  refine ⟨by simp, fun r hr => ?_, fun i j hi hji => ?_⟩
  · rw [List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp [negMatRow]
  · rw [getD_range_map_lt _ _ hi]
    dsimp only [negMatRow]
    rw [getD_range_map_lt _ _ (by omega : j < m)]
    simp [not_lt.mpr hji]

private theorem neg_wellFormed (G : GeneralNoncommABPData p) :
    (GeneralNoncommABPData.neg p G).WellFormed := by
  refine ⟨negMat_upperTri _ _, by simp [GeneralNoncommABPData.neg], fun M hM => ?_⟩
  dsimp only [GeneralNoncommABPData.neg] at hM
  rw [List.mem_map] at hM
  obtain ⟨_, _, rfl⟩ := hM
  exact negMat_upperTri _ _

private theorem addMat_upperTri (n1 n2 : ℕ) (M₁ M₂ : List (List (ZMod p))) :
    ZModUpperTriMat p (n1 + n2 + 2) (addMat p n1 n2 M₁ M₂) := by
  refine ⟨by simp [addMat], fun r hr => ?_, fun i j hi hji => ?_⟩
  · dsimp only [addMat, addMatRow] at hr
    rw [List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  · dsimp only [addMat, addMatRow]
    rw [getD_range_map_lt _ _ hi, getD_range_map_lt _ _ (by omega : j < n1 + n2 + 2)]
    dsimp only [addMatEntry]
    simp [not_lt.mpr hji]

private theorem add_wellFormed (A B : GeneralNoncommABPData p) :
    (GeneralNoncommABPData.add p A B).WellFormed := by
  refine ⟨addMat_upperTri _ _ _ _, by simp [GeneralNoncommABPData.add], fun M hM => ?_⟩
  dsimp only [GeneralNoncommABPData.add] at hM
  rw [List.mem_map] at hM
  obtain ⟨_, _, rfl⟩ := hM
  exact addMat_upperTri _ _ _ _

omit [Fact p.Prime] in
private theorem generalABP_eq_of_fields_eq {R : Type*} [CommSemiring R] {X : Type*}
    {A B : GeneralNoncommABP R X} (hi : A.inner = B.inner)
    (hc : ∀ i j : Fin (A.inner + 2),
      A.constWeight i j = B.constWeight ⟨i.val, hi ▸ i.isLt⟩ ⟨j.val, hi ▸ j.isLt⟩)
    (hv : ∀ x i j,
      A.varWeight x i j = B.varWeight x ⟨i.val, hi ▸ i.isLt⟩ ⟨j.val, hi ▸ j.isLt⟩) :
    A = B := by
  rcases A with ⟨nA, cA, vA, hAc, hAv⟩
  rcases B with ⟨nB, cB, vB, hBc, hBv⟩
  dsimp only at hi
  subst hi
  have hc' : cA = cB := Matrix.ext hc
  have hv' : vA = vB := funext fun x => Matrix.ext (hv x)
  subst hc' hv'
  rfl

private theorem toGeneralNoncommABP_binOp_eq {n iOut : ℕ}
    {cA cB : List (List (ZMod p))} {vA vB : List (List (List (ZMod p)))}
    {matOp : List (List (ZMod p)) → List (List (ZMod p)) → List (List (ZMod p))}
    {out : GeneralNoncommABP (ZMod p) (Fin n)} (hi : iOut = out.inner)
    (hc : ∀ i j : Fin (iOut + 2),
      (if i.val < j.val then ((matOp cA cB).getD i.val []).getD j.val 0 else 0) =
        out.constWeight ⟨i.val, hi ▸ i.isLt⟩ ⟨j.val, hi ▸ j.isLt⟩)
    (hv : ∀ (x : Fin n) (i j : Fin (iOut + 2)),
      (if i.val < j.val then
          ((matOp (vA.getD x.val []) (vB.getD x.val [])).getD i.val []).getD j.val 0 else 0) =
        out.varWeight x ⟨i.val, hi ▸ i.isLt⟩ ⟨j.val, hi ▸ j.isLt⟩) :
    (GeneralNoncommABPData.mk n iOut (matOp cA cB)
      ((List.range n).map fun x => matOp (vA.getD x []) (vB.getD x []))).toGeneralNoncommABP =
      out := by
  refine generalABP_eq_of_fields_eq hi hc fun x i j => ?_
  dsimp only [GeneralNoncommABPData.toGeneralNoncommABP, Matrix.of_apply]
  rw [getD_range_map_lt _ _ x.isLt]
  exact hv x i j

private theorem negMat_entry_eq {m : ℕ} (M : List (List (ZMod p))) (i j : Fin (m + 2)) :
    (if i.val < j.val then
        (((List.range (m + 2)).map fun r => negMatRow p (m + 2) M r).getD i.val []).getD j.val 0
      else 0) =
      if i = 0 then (-1 : ZMod p) * (if i.val < j.val then (M.getD i.val []).getD j.val 0 else 0)
      else if i.val < j.val then (M.getD i.val []).getD j.val 0 else 0 := by
  by_cases hij : i.val < j.val
  · rw [getD_range_map_lt _ _ i.isLt]
    dsimp only [negMatRow]
    rw [getD_range_map_lt _ _ j.isLt]
    by_cases hi0 : i.val = 0
    · have hi0R : i = 0 := Fin.ext hi0
      subst hi0R
      have hjpos : 0 < j.val := hij
      simp only [Fin.val_zero, hjpos, beq_self_eq_true, ↓reduceIte, neg_one_mul]
    · have hi0R : i ≠ 0 := fun h => hi0 (congrArg Fin.val h)
      have hbi0 : (i.val == 0) = false := beq_false_of_ne hi0
      simp only [hij, hi0R, hbi0, Bool.false_eq_true, ↓reduceIte]
  · simp only [hij, ↓reduceIte, mul_zero, ite_self]

private theorem toGeneralNoncommABP_neg {G : GeneralNoncommABPData p} (_hG : G.WellFormed) :
    (GeneralNoncommABPData.neg p G).toGeneralNoncommABP =
      G.toGeneralNoncommABP.smul (-1 : ZMod p) := by
  refine generalABP_eq_of_fields_eq rfl ?_ ?_
  · intro i j
    exact negMat_entry_eq G.constRows i j
  · intro x i j
    have hx' : x.val < G.numVars := x.isLt
    let i' : Fin (G.inner + 2) := ⟨i.val, i.isLt⟩
    let j' : Fin (G.inner + 2) := ⟨j.val, j.isLt⟩
    dsimp only [GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABPData.neg,
      GeneralNoncommABP.smul]
    erw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
    have hget : (((List.range G.numVars).map fun x =>
        (List.range (G.inner + 2)).map fun r => negMatRow p (G.inner + 2) (G.varMats.getD x []) r)
        |>.getD x.val []) =
        (List.range (G.inner + 2)).map fun r =>
          negMatRow p (G.inner + 2) (G.varMats.getD x.val []) r :=
      getD_range_map_lt _ _ hx'
    rw [hget]
    exact negMat_entry_eq (m := G.inner) (G.varMats.getD x.val []) i' j'

private theorem addMat_entry_eq {n1 n2 : ℕ}
    {M₁ M₂ : List (List (ZMod p))} {W₁ : Matrix (Fin (n1 + 2)) (Fin (n1 + 2)) (ZMod p)}
    {W₂ : Matrix (Fin (n2 + 2)) (Fin (n2 + 2)) (ZMod p)}
    (h1 : ∀ i j : Fin (n1 + 2), W₁ i j = (M₁.getD i.val []).getD j.val 0)
    (h2 : ∀ i j : Fin (n2 + 2), W₂ i j = (M₂.getD i.val []).getD j.val 0)
    (h1tri : ∀ i j : Fin (n1 + 2), j ≤ i → W₁ i j = 0)
    (h2tri : ∀ i j : Fin (n2 + 2), j ≤ i → W₂ i j = 0)
    (i j : Fin (n1 + n2 + 2)) :
    (if i.val < j.val then ((addMat p n1 n2 M₁ M₂).getD i.val []).getD j.val 0 else 0) =
      if i.val = 0 then
        if hj1 : j.val ≤ n1 then W₁ 0 ⟨j.val, by omega⟩
        else if j.val ≤ n1 + n2 then
          W₂ 0 ⟨j.val - n1, by omega⟩
        else W₁ 0 (Fin.last (n1 + 1)) + W₂ 0 (Fin.last (n2 + 1))
      else if hi1 : i.val ≤ n1 then
        if hj1 : j.val ≤ n1 then W₁ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        else if j.val ≤ n1 + n2 then 0
        else W₁ ⟨i.val, by omega⟩ (Fin.last (n1 + 1))
      else if i.val ≤ n1 + n2 then
        if j.val ≤ n1 then 0
        else if j.val ≤ n1 + n2 then
          W₂ ⟨i.val - n1, by omega⟩
            ⟨j.val - n1, by omega⟩
        else W₂ ⟨i.val - n1, by omega⟩ (Fin.last (n2 + 1))
      else 0 := by
  by_cases hij : i.val < j.val
  · simp only [hij, ↓reduceIte]
    dsimp only [addMat, addMatRow]
    rw [getD_range_map_lt _ _ i.isLt, getD_range_map_lt _ _ j.isLt]
    dsimp only [addMatEntry]
    simp only [hij, ↓reduceIte, beq_iff_eq, Nat.lt_succ_iff]
    split_ifs <;> first
      | omega
      | simp only [h1, h2, Fin.val_zero, Fin.val_last]
  · simp only [hij, ↓reduceIte]
    split_ifs <;> first
      | omega
      | rfl
      | exact (h1tri _ _ (Fin.mk_le_mk.mpr (by omega))).symm
      | exact (h2tri _ _ (Fin.mk_le_mk.mpr (by omega))).symm

private theorem toGeneralNoncommABP_add_eq (n iA iB : ℕ)
    (cA cB : List (List (ZMod p))) (vA vB : List (List (List (ZMod p))))
    (hA : (GeneralNoncommABPData.mk n iA cA vA).WellFormed)
    (hB : (GeneralNoncommABPData.mk n iB cB vB).WellFormed) :
    ((GeneralNoncommABPData.mk n iA cA vA).add p
        (GeneralNoncommABPData.mk n iB cB vB)).toGeneralNoncommABP =
      (GeneralNoncommABPData.mk n iA cA vA).toGeneralNoncommABP.add
        (GeneralNoncommABPData.mk n iB cB vB).toGeneralNoncommABP :=
  let A := GeneralNoncommABPData.mk n iA cA vA
  let B := GeneralNoncommABPData.mk n iB cB vB
  toGeneralNoncommABP_binOp_eq (cA := cA) (cB := cB) (vA := vA) (vB := vB) rfl
    (fun i j => addMat_entry_eq (A.constWeight_eq hA) (B.constWeight_eq hB)
      A.toGeneralNoncommABP.constWeight_eq_zero B.toGeneralNoncommABP.constWeight_eq_zero i j)
    (fun x i j => addMat_entry_eq (A.varWeight_eq hA x) (B.varWeight_eq hB x)
      (A.toGeneralNoncommABP.varWeight_eq_zero x) (B.toGeneralNoncommABP.varWeight_eq_zero x) i j)

theorem razShpilkaGeneralDataEquiv_eq_true_iff (P : GeneralNoncommABPPairData p) :
    razShpilkaGeneralDataEquiv P = true ↔ P ∈ GeneralNoncommABPEquiv p := by
  dsimp only [razShpilkaGeneralDataEquiv, GeneralNoncommABPEquiv, Set.mem_ofPred_eq]
  rw [Bool.and_eq_true, Bool.and_eq_true, P.lhs.checkWellFormed_eq_true_iff,
    P.rhs.checkWellFormed_eq_true_iff, razShpilkaGeneralDataIsZero_eq_true_iff]
  dsimp only [GeneralNoncommABPPIT, Set.mem_ofPred_eq, GeneralNoncommABPPairData.subData]
  have hwf : (GeneralNoncommABPData.add p P.lhs (GeneralNoncommABPData.neg p P.rhs)).WellFormed :=
    add_wellFormed _ _
  have hpoly : ∀ (hL : P.lhs.WellFormed) (hR : P.rhs.WellFormed),
      (GeneralNoncommABPData.add p P.lhs
        (GeneralNoncommABPData.neg p P.rhs)).toGeneralNoncommABP.polynomial =
        P.lhs.toGeneralNoncommABP.polynomial - P.rhs.toGeneralNoncommABP.polynomial := by
    intro hL hR
    have hadd := toGeneralNoncommABP_add_eq P.numVars P.lhsInner
      (GeneralNoncommABPData.neg p P.rhs).inner P.lhsConstRows
      (GeneralNoncommABPData.neg p P.rhs).constRows P.lhsVarMats
      (GeneralNoncommABPData.neg p P.rhs).varMats hL (neg_wellFormed P.rhs)
    change (GeneralNoncommABPData.add p P.lhs
        (GeneralNoncommABPData.neg p P.rhs)).toGeneralNoncommABP =
      P.lhs.toGeneralNoncommABP.add (GeneralNoncommABPData.neg p P.rhs).toGeneralNoncommABP at hadd
    rw [hadd]
    erw [GeneralNoncommABP.polynomial_add, toGeneralNoncommABP_neg hR,
      GeneralNoncommABP.polynomial_smul, neg_one_smul, sub_eq_add_neg]
    rfl
  constructor
  · rintro ⟨⟨hL, hR⟩, _, hzero⟩
    refine ⟨hL, hR, sub_eq_zero.mp ((hpoly hL hR).symm.trans hzero)⟩
  · rintro ⟨hL, hR, heq⟩
    refine ⟨⟨hL, hR⟩, hwf, ?_⟩
    rw [hpoly hL hR]
    erw [sub_eq_zero]
    exact heq

@[local fun_prop]
private theorem generalAdd_polyTime {α : Type} {encIn : α ↪ List Bool}
    {A B : α → GeneralNoncommABPData p}
    (hA : ComputableInPolyTime A encIn (encGeneralNoncommABPData p))
    (hB : ComputableInPolyTime B encIn (encGeneralNoncommABPData p)) :
    ComputableInPolyTime (fun q => GeneralNoncommABPData.add p (A q) (B q))
      encIn (encGeneralNoncommABPData p) := by
  polytime [GeneralNoncommABPData.add, addMat, addMatRow, addMatEntry]

@[local fun_prop]
private theorem razShpilkaGeneralDataEquiv_polyTime :
    ComputableInPolyTime (razShpilkaGeneralDataEquiv (p := p))
      (encGeneralNoncommABPPairData p) encBool := by
  polytime [razShpilkaGeneralDataEquiv, GeneralNoncommABPPairData.subData,
    GeneralNoncommABPPairData.lhs, GeneralNoncommABPPairData.rhs,
    GeneralNoncommABPData.neg, negMatRow]

/-- **Complexity certification for general non-commutative ABP equivalence**: for each fixed prime
field `ZMod p` (`[Fact p.Prime]`),
`GeneralNoncommABPEquiv p ∈ Cslib.Complexity.P (encGeneralNoncommABPPairData p)`. -/
theorem generalNoncommABPEquiv_mem_P (p : ℕ) [Fact p.Prime] :
    GeneralNoncommABPEquiv p ∈ Cslib.Complexity.P (encGeneralNoncommABPPairData p) := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨razShpilkaGeneralDataEquiv, razShpilkaGeneralDataEquiv_polyTime, fun P => ?_⟩
  exact (razShpilkaGeneralDataEquiv_eq_true_iff P).symm

end GeneralAlgorithms

end GeneralNoncommABPPolyTime

attribute [local fun_prop] generalAdd_polyTime razShpilkaGeneralDataIsZero_polyTime
  razShpilkaGeneralDataEquiv_polyTime

section NoncommFormulaPolyTime

/-- Convert a non-commutative arithmetic formula over `ZMod p` into a reverse-Polish stream of
`NoncommFormulaToken p`. -/
@[expose] def _root_.Cslib.Circuits.Formula.toRPN {p n : ℕ} :
    Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n →
      List (NoncommFormulaToken p)
  | .input x => [⟨0, x.val, 0⟩]
  | .gate (.const c) _ => [⟨1, 0, c⟩]
  | .gate .add args => (args 0).toRPN ++ (args 1).toRPN ++ [⟨2, 0, 0⟩]
  | .gate .mul args => (args 0).toRPN ++ (args 1).toRPN ++ [⟨3, 0, 0⟩]

private def rpnParseStep {p n : ℕ}
    (stk : List (Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n))
    (tok : NoncommFormulaToken p) :
    List (Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) :=
  if tok.kind = 0 then
    if h : tok.varIdx < n then Cslib.Circuits.Formula.input ⟨tok.varIdx, h⟩ :: stk else stk
  else if tok.kind = 1 then
    Cslib.Circuits.Formula.gate (Cslib.Circuits.ArithOp.const tok.coeff) Fin.elim0 :: stk
  else if tok.kind = 2 then
    match stk with
    | g :: f :: rest =>
      Cslib.Circuits.Formula.gate Cslib.Circuits.ArithOp.add ![f, g] :: rest
    | _ => stk
  else
    match stk with
    | g :: f :: rest =>
      Cslib.Circuits.Formula.gate Cslib.Circuits.ArithOp.mul ![f, g] :: rest
    | _ => stk

private theorem toRPN_foldl_parse {p n : ℕ}
    (f : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n)
    (stk : List (Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n)) :
    f.toRPN.foldl rpnParseStep stk = f :: stk := by
  induction f generalizing stk with
  | input x => simp [Cslib.Circuits.Formula.toRPN, rpnParseStep, x.isLt]
  | gate op args ih =>
    cases op with
    | const c =>
      rw [← show Fin.elim0 = args from funext fun k => Fin.elim0 k]
      simp [Cslib.Circuits.Formula.toRPN, rpnParseStep]
    | add | mul =>
      have hargs : ![args 0, args 1] = args := funext fun k => by fin_cases k <;> rfl
      simp [Cslib.Circuits.Formula.toRPN, List.foldl_append, ih, rpnParseStep, hargs]

/-- `Formula.toRPN` is injective: the reverse-Polish token stream uniquely determines the
formula. -/
theorem _root_.Cslib.Circuits.Formula.toRPN_injective {p n : ℕ} :
    Function.Injective (Cslib.Circuits.Formula.toRPN (p := p) (n := n)) := by
  intro f₁ f₂ h
  have h1 := toRPN_foldl_parse f₁ []
  have h2 := toRPN_foldl_parse f₂ []
  rw [h] at h1
  have h' := h1.symm.trans h2
  injection h'

/-- Framed encoding of a single `n`-variable non-commutative arithmetic formula over `ZMod p` via
its injective reverse-Polish token stream (`kind` and `varIdx` in unary via `encUnary`; `coeff` in
binary via `encZMod p`). -/
@[expose] def encNoncommFormulaAt (p n : ℕ) :
    Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n ↪ List Bool :=
  ⟨fun f => encNoncommFormulaRPN p f.toRPN, fun _ _ h =>
    Cslib.Circuits.Formula.toRPN_injective ((encNoncommFormulaRPN p).injective h)⟩

/-- Framed encoding of a non-commutative arithmetic formula `(n, f)` over `ZMod p` (`n` and token
structural `ℕ` fields in unary via `encUnary`; `ZMod p` scalars in binary via `encZMod p`). -/
abbrev encNoncommFormula (p : ℕ) :
    (Σ n : ℕ, Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) ↪ List Bool :=
  encSigma encUnary (encNoncommFormulaAt p)

/-- Framed encoding of a pair `(n, (f, g))` of `n`-variable non-commutative arithmetic formulas
over `ZMod p` (`n` and token structural `ℕ` fields in unary; `ZMod p` scalars in binary). -/
abbrev encNoncommFormulaPair (p : ℕ) :
    (Σ n : ℕ,
      Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n ×
      Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) ↪ List Bool :=
  encSigma encUnary (fun n => encProd (encNoncommFormulaAt p n) (encNoncommFormulaAt p n))

/-- Framed encoding of a unary variable bound paired with an RPN token list (`encUnary` structural
`ℕ` fields; `encZMod p` binary scalars). -/
abbrev encFormulaRPNInput (p : ℕ) :
    (ℕ × List (NoncommFormulaToken p)) ↪ List Bool :=
  encProd encUnary (encNoncommFormulaRPN p)

/-- Framed encoding of a pair of RPN formula token lists over `ZMod p` (`encUnary` token `ℕ`
fields; `encZMod p` binary scalars). -/
abbrev encFormulaRPNPair (p : ℕ) :
    (List (NoncommFormulaToken p) × List (NoncommFormulaToken p)) ↪ List Bool :=
  encProd (encNoncommFormulaRPN p) (encNoncommFormulaRPN p)

/-- Framed encoding of a unary variable bound paired with two RPN formula token lists (`encUnary`
structural `ℕ` fields; `encZMod p` binary scalars). -/
abbrev encFormulaPairRPNInput (p : ℕ) :
    (ℕ × (List (NoncommFormulaToken p) × List (NoncommFormulaToken p))) ↪ List Bool :=
  encProd encUnary (encFormulaRPNPair p)

/-- Framed encoding of a stack of `GeneralNoncommABPData p` values (`encUnary` structural `ℕ`
fields; `encZMod p` binary scalars). -/
abbrev encABPList (p : ℕ) : List (GeneralNoncommABPData p) ↪ List Bool :=
  encList (encGeneralNoncommABPData p)

/-- Language of non-commutative arithmetic formulas `(n, f)` over `ZMod p` whose polynomial is
identically zero. -/
@[expose] def NoncommFormulaPIT (p : ℕ) :
    Set (Σ n : ℕ, Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) :=
  { x | x.2.noncommPolynomial = 0 }

/-- Language of pairs `(n, (f, g))` of `n`-variable non-commutative arithmetic formulas over
`ZMod p` computing the same non-commutative polynomial. -/
@[expose] def NoncommFormulaEquiv (p : ℕ) :
    Set (Σ n : ℕ,
      Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n ×
      Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) :=
  { x | let ⟨_, (f, g)⟩ := x; f.noncommPolynomial = g.noncommPolynomial }

/-- Two-vertex data ABP representing the constant polynomial `c`. -/
@[expose] def GeneralNoncommABPData.ofConst (p : ℕ) [Fact p.Prime] (n : ℕ) (c : ZMod p) :
    GeneralNoncommABPData p where
  numVars := n
  inner := 0
  constRows := [[(0 : ZMod p), c], [(0 : ZMod p), (0 : ZMod p)]]
  varMats := List.replicate n [[(0 : ZMod p), (0 : ZMod p)], [(0 : ZMod p), (0 : ZMod p)]]

/-- Two-vertex data ABP representing variable `v` (or `0` when `v ≥ n`). -/
@[expose] def GeneralNoncommABPData.ofVar (p : ℕ) [Fact p.Prime] (n v : ℕ) :
    GeneralNoncommABPData p where
  numVars := n
  inner := 0
  constRows := [[(0 : ZMod p), (0 : ZMod p)], [(0 : ZMod p), (0 : ZMod p)]]
  varMats := (List.range n).map fun x =>
    if x == v then [[(0 : ZMod p), (1 : ZMod p)], [(0 : ZMod p), (0 : ZMod p)]]
    else [[(0 : ZMod p), (0 : ZMod p)], [(0 : ZMod p), (0 : ZMod p)]]

/-- Entry `(i, j)` of the series-composition matrix for `GeneralNoncommABP.mul`. -/
@[expose] def mulMatEntry (p : ℕ) [Fact p.Prime] (n1 : ℕ)
    (M₁ M₂ : List (List (ZMod p))) (i j : ℕ) : ZMod p :=
  if i < j then
    if i < n1 + 2 then
      if j < n1 + 2 then (M₁.getD i []).getD j 0
      else if i == n1 + 1 then (M₂.getD 0 []).getD (j - (n1 + 1)) 0
      else 0
    else (M₂.getD (i - (n1 + 1)) []).getD (j - (n1 + 1)) 0
  else 0

/-- Row `i` of `mulMat`. -/
@[expose] def mulMatRow (p : ℕ) [Fact p.Prime] (n1 n2 : ℕ)
    (M₁ M₂ : List (List (ZMod p))) (i : ℕ) : List (ZMod p) :=
  (List.range (n1 + n2 + 3)).map fun j => mulMatEntry p n1 M₁ M₂ i j

/-- Series-composition matrix of size `n1 + n2 + 3` combining `M₁` and `M₂`. -/
@[expose] def mulMat (p : ℕ) [Fact p.Prime] (n1 n2 : ℕ)
    (M₁ M₂ : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range (n1 + n2 + 3)).map fun i => mulMatRow p n1 n2 M₁ M₂ i

/-- Series multiplication of two `GeneralNoncommABPData p` values. -/
@[expose] def GeneralNoncommABPData.mul (p : ℕ) [Fact p.Prime]
    (A B : GeneralNoncommABPData p) : GeneralNoncommABPData p where
  numVars := A.numVars
  inner := A.inner + B.inner + 1
  constRows := mulMat p A.inner B.inner A.constRows B.constRows
  varMats := (List.range A.numVars).map fun x =>
    mulMat p A.inner B.inner (A.varMats.getD x []) (B.varMats.getD x [])

/-- One RPN stack-machine step constructing `GeneralNoncommABPData p` over `n` variables. -/
@[expose] def rpnDataStep (p : ℕ) [Fact p.Prime] (n : ℕ)
    (stk : List (GeneralNoncommABPData p)) (tok : NoncommFormulaToken p) :
    List (GeneralNoncommABPData p) :=
  let dummy := GeneralNoncommABPData.ofConst p n 0
  if tok.kind == 0 then
    GeneralNoncommABPData.ofVar p n tok.varIdx :: stk
  else if tok.kind == 1 then
    GeneralNoncommABPData.ofConst p n tok.coeff :: stk
  else if tok.kind == 2 then
    if !stk.isEmpty then
      if !stk.tail.isEmpty then
        GeneralNoncommABPData.add p (stk.tail.headD dummy) (stk.headD dummy) :: stk.tail.tail
      else stk
    else stk
  else
    if !stk.isEmpty then
      if !stk.tail.isEmpty then
        GeneralNoncommABPData.mul p (stk.tail.headD dummy) (stk.headD dummy) :: stk.tail.tail
      else stk
    else stk

/-- Evaluate an RPN token list into a stack of `GeneralNoncommABPData p`. -/
@[expose] def evalRPN (p : ℕ) [Fact p.Prime] (n : ℕ)
    (toks : List (NoncommFormulaToken p)) : List (GeneralNoncommABPData p) :=
  toks.foldl (rpnDataStep p n) []

/-- Polynomial-time decider for `NoncommFormulaPIT` on RPN token streams. -/
@[expose] def razShpilkaFormulaDataIsZero {p : ℕ} [Fact p.Prime]
    (x : ℕ × List (NoncommFormulaToken p)) : Bool :=
  let dummy := GeneralNoncommABPData.ofConst p x.1 0
  razShpilkaGeneralDataIsZero ((evalRPN p x.1 x.2).headD dummy)

/-- Polynomial-time decider for `NoncommFormulaEquiv` on RPN token-stream pairs. -/
@[expose] def razShpilkaFormulaDataEquiv {p : ℕ} [Fact p.Prime] :
    ℕ × (List (NoncommFormulaToken p) × List (NoncommFormulaToken p)) → Bool
  | (n, (toks₁, toks₂)) =>
    let dummy := GeneralNoncommABPData.ofConst p n 0
    let G₁ := (evalRPN p n toks₁).headD dummy
    let G₂ := (evalRPN p n toks₂).headD dummy
    razShpilkaGeneralDataEquiv
      ⟨n, G₁.inner, G₁.constRows, G₁.varMats, G₂.inner, G₂.constRows, G₂.varMats⟩

section FormulaCorrectness

variable {p : ℕ} [Fact p.Prime]

private def MatrixShapeOK (m : ℕ) (M : List (List (ZMod p))) : Prop :=
  M.length = m ∧ ∀ row ∈ M, row.length = m

private def DataShapeOK (n : ℕ) (G : GeneralNoncommABPData p) : Prop :=
  G.WellFormed ∧ G.numVars = n ∧
    MatrixShapeOK (G.inner + 2) G.constRows ∧
    ∀ M ∈ G.varMats, MatrixShapeOK (G.inner + 2) M

private theorem mat2_upperTri {a b c d : ZMod p} (ha : a = 0) (hc : c = 0) (hd : d = 0) :
    ZModUpperTriMat p 2 [[a, b], [c, d]] := by
  refine ⟨rfl, fun r hr => ?_, fun i j hi hj => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  · match i, j with
    | 0, 0 => exact ha
    | 0, _ + 1 => omega
    | 1, 0 => exact hc
    | 1, 1 => exact hd
    | 1, _ + 2 => omega
    | _ + 2, _ => omega

private theorem ofConst_shapeOK (n : ℕ) (c : ZMod p) :
    DataShapeOK n (GeneralNoncommABPData.ofConst p n c) := by
  refine ⟨⟨mat2_upperTri rfl rfl rfl, by simp [GeneralNoncommABPData.ofConst],
    fun M hM => ?_⟩, rfl, ⟨rfl, fun r hr => ?_⟩, fun M hM => ?_⟩
  · dsimp only [GeneralNoncommABPData.ofConst] at hM
    rw [List.mem_replicate] at hM
    rcases hM with ⟨_, rfl⟩
    exact mat2_upperTri rfl rfl rfl
  · dsimp only [GeneralNoncommABPData.ofConst] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  · dsimp only [GeneralNoncommABPData.ofConst] at hM
    rw [List.mem_replicate] at hM
    rcases hM with ⟨_, rfl⟩
    refine ⟨rfl, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl

private theorem ofVar_shapeOK (n v : ℕ) :
    DataShapeOK n (GeneralNoncommABPData.ofVar p n v) := by
  refine ⟨⟨mat2_upperTri rfl rfl rfl, by simp [GeneralNoncommABPData.ofVar],
    fun M hM => ?_⟩, rfl, ⟨rfl, fun r hr => ?_⟩, fun M hM => ?_⟩
  · dsimp only [GeneralNoncommABPData.ofVar] at hM
    rw [List.mem_map] at hM
    rcases hM with ⟨x, _, rfl⟩
    split_ifs <;> exact mat2_upperTri rfl rfl rfl
  · dsimp only [GeneralNoncommABPData.ofVar] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  · dsimp only [GeneralNoncommABPData.ofVar] at hM
    rw [List.mem_map] at hM
    rcases hM with ⟨x, _, rfl⟩
    split_ifs
    · refine ⟨rfl, fun r hr => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl
    · refine ⟨rfl, fun r hr => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl

private theorem addMat_shapeOK (n1 n2 : ℕ) (M₁ M₂ : List (List (ZMod p))) :
    MatrixShapeOK (n1 + n2 + 2) (addMat p n1 n2 M₁ M₂) := by
  refine ⟨by simp [addMat], fun r hr => ?_⟩
  dsimp only [addMat] at hr
  rw [List.mem_map] at hr
  rcases hr with ⟨i, _, rfl⟩
  simp [addMatRow]

private theorem add_shapeOK {n : ℕ} {A B : GeneralNoncommABPData p}
    (hA : DataShapeOK n A) (_hB : DataShapeOK n B) :
    DataShapeOK n (GeneralNoncommABPData.add p A B) := by
  refine ⟨add_wellFormed A B, hA.2.1, addMat_shapeOK _ _ _ _, fun M hM => ?_⟩
  dsimp only [GeneralNoncommABPData.add] at hM
  rw [List.mem_map] at hM
  obtain ⟨_, _, rfl⟩ := hM
  exact addMat_shapeOK _ _ _ _

private theorem mulMat_upperTri (n1 n2 : ℕ) (M₁ M₂ : List (List (ZMod p))) :
    ZModUpperTriMat p (n1 + n2 + 1 + 2) (mulMat p n1 n2 M₁ M₂) := by
  refine ⟨by simp [mulMat], fun r hr => ?_, fun i j hi hji => ?_⟩
  · dsimp only [mulMat, mulMatRow] at hr
    rw [List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  · have hi' : i < n1 + n2 + 3 := by omega
    have hj' : j < n1 + n2 + 3 := by omega
    dsimp only [mulMat, mulMatRow]
    rw [getD_range_map_lt _ _ hi', getD_range_map_lt _ _ hj']
    dsimp only [mulMatEntry]
    simp [not_lt.mpr hji]

private theorem mulMat_shapeOK (n1 n2 : ℕ) (M₁ M₂ : List (List (ZMod p))) :
    MatrixShapeOK (n1 + n2 + 1 + 2) (mulMat p n1 n2 M₁ M₂) := by
  refine ⟨by simp [mulMat], fun r hr => ?_⟩
  dsimp only [mulMat] at hr
  rw [List.mem_map] at hr
  rcases hr with ⟨i, _, rfl⟩
  simp [mulMatRow]

private theorem mul_wellFormed (A B : GeneralNoncommABPData p) :
    (GeneralNoncommABPData.mul p A B).WellFormed := by
  refine ⟨mulMat_upperTri _ _ _ _, by simp [GeneralNoncommABPData.mul], fun M hM => ?_⟩
  dsimp only [GeneralNoncommABPData.mul] at hM
  rw [List.mem_map] at hM
  obtain ⟨_, _, rfl⟩ := hM
  exact mulMat_upperTri _ _ _ _

private theorem mul_shapeOK {n : ℕ} {A B : GeneralNoncommABPData p}
    (hA : DataShapeOK n A) (_hB : DataShapeOK n B) :
    DataShapeOK n (GeneralNoncommABPData.mul p A B) := by
  refine ⟨mul_wellFormed A B, hA.2.1, mulMat_shapeOK _ _ _ _, fun M hM => ?_⟩
  dsimp only [GeneralNoncommABPData.mul] at hM
  rw [List.mem_map] at hM
  obtain ⟨_, _, rfl⟩ := hM
  exact mulMat_shapeOK _ _ _ _

private theorem toGeneralNoncommABP_ofConst_eq (n : ℕ) (c : ZMod p) :
    (GeneralNoncommABPData.ofConst p n c).toGeneralNoncommABP =
      GeneralNoncommABP.ofConst c := by
  refine generalABP_eq_of_fields_eq rfl ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABPData.ofConst,
        GeneralNoncommABP.ofConst]
  · intro x i j
    have hx : x.val < n := x.isLt
    fin_cases i <;> fin_cases j <;>
      simp [GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABPData.ofConst,
        GeneralNoncommABP.ofConst, hx]

private theorem toGeneralNoncommABP_ofVar_eq (n : ℕ) (x : Fin n) :
    (GeneralNoncommABPData.ofVar p n x.val).toGeneralNoncommABP =
      GeneralNoncommABP.ofVar x := by
  refine generalABP_eq_of_fields_eq rfl ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABPData.ofVar,
        GeneralNoncommABP.ofVar]
  · intro y i j
    change Fin n at y
    have hy : y.val < n := y.isLt
    fin_cases i <;> fin_cases j
    · simp [GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABPData.ofVar,
        GeneralNoncommABP.ofVar]
    · dsimp only [GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABPData.ofVar,
        GeneralNoncommABP.ofVar]
      erw [Matrix.of_apply, Matrix.of_apply]
      rw [getD_range_map_lt _ _ hy]
      by_cases hyx : y.val = x.val
      · simp [Fin.ext hyx]
      · have hbx : (y.val == x.val) = false := beq_false_of_ne hyx
        have hyx' : y ≠ x := fun h => hyx (congrArg Fin.val h)
        simp [hbx, hyx']
    · simp [GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABPData.ofVar,
        GeneralNoncommABP.ofVar]
    · simp [GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABPData.ofVar,
        GeneralNoncommABP.ofVar]

private theorem mulMat_entry_eq {n1 n2 : ℕ}
    {M₁ M₂ : List (List (ZMod p))} {W₁ : Matrix (Fin (n1 + 2)) (Fin (n1 + 2)) (ZMod p)}
    {W₂ : Matrix (Fin (n2 + 2)) (Fin (n2 + 2)) (ZMod p)}
    (h1 : ∀ i j : Fin (n1 + 2), W₁ i j = (M₁.getD i.val []).getD j.val 0)
    (h2 : ∀ i j : Fin (n2 + 2), W₂ i j = (M₂.getD i.val []).getD j.val 0)
    (h1tri : ∀ i j : Fin (n1 + 2), j ≤ i → W₁ i j = 0)
    (h2tri : ∀ i j : Fin (n2 + 2), j ≤ i → W₂ i j = 0)
    (i j : Fin (n1 + n2 + 1 + 2)) :
    (if i.val < j.val then ((mulMat p n1 n2 M₁ M₂).getD i.val []).getD j.val 0 else 0) =
      if hi : i.val ≤ n1 + 1 then
        if hj : j.val ≤ n1 + 1 then W₁ ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        else if hip : i.val = n1 + 1 then W₂ 0 ⟨j.val - (n1 + 1), by omega⟩
        else 0
      else if hj : n1 + 1 ≤ j.val then
        W₂ ⟨i.val - (n1 + 1), by omega⟩ ⟨j.val - (n1 + 1), by omega⟩
      else 0 := by
  by_cases hij : i.val < j.val
  · simp only [hij, ↓reduceIte]
    dsimp only [mulMat, mulMatRow]
    rw [getD_range_map_lt _ _ (by omega : i.val < n1 + n2 + 3),
      getD_range_map_lt _ _ (by omega : j.val < n1 + n2 + 3)]
    dsimp only [mulMatEntry]
    simp only [hij, ↓reduceIte, beq_iff_eq, Nat.lt_succ_iff]
    split_ifs <;> first
      | omega
      | simp only [h1, h2, Fin.val_zero]
  · simp only [hij, ↓reduceIte]
    split_ifs <;> first
      | omega
      | rfl
      | exact (h1tri _ _ (Fin.mk_le_mk.mpr (by omega))).symm
      | exact (h2tri _ _ (Fin.mk_le_mk.mpr (by omega))).symm

private theorem toGeneralNoncommABP_mul_eq (n iA iB : ℕ)
    (cA cB : List (List (ZMod p))) (vA vB : List (List (List (ZMod p))))
    (hA : (GeneralNoncommABPData.mk n iA cA vA).WellFormed)
    (hB : (GeneralNoncommABPData.mk n iB cB vB).WellFormed) :
    ((GeneralNoncommABPData.mk n iA cA vA).mul p
        (GeneralNoncommABPData.mk n iB cB vB)).toGeneralNoncommABP =
      (GeneralNoncommABPData.mk n iA cA vA).toGeneralNoncommABP.mul
        (GeneralNoncommABPData.mk n iB cB vB).toGeneralNoncommABP :=
  let A := GeneralNoncommABPData.mk n iA cA vA
  let B := GeneralNoncommABPData.mk n iB cB vB
  toGeneralNoncommABP_binOp_eq (cA := cA) (cB := cB) (vA := vA) (vB := vB) rfl
    (fun i j => mulMat_entry_eq (A.constWeight_eq hA) (B.constWeight_eq hB)
      A.toGeneralNoncommABP.constWeight_eq_zero B.toGeneralNoncommABP.constWeight_eq_zero i j)
    (fun x i j => mulMat_entry_eq (A.varWeight_eq hA x) (B.varWeight_eq hB x)
      (A.toGeneralNoncommABP.varWeight_eq_zero x) (B.toGeneralNoncommABP.varWeight_eq_zero x) i j)

private theorem toRPN_foldl_rpnDataStep {n : ℕ}
    (f : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n)
    (stk : List (GeneralNoncommABPData p)) :
    ∃ (i : ℕ) (c : List (List (ZMod p))) (v : List (List (List (ZMod p)))),
      let G := GeneralNoncommABPData.mk n i c v
      f.toRPN.foldl (rpnDataStep p n) stk = G :: stk ∧
      DataShapeOK n G ∧ G.toGeneralNoncommABP.polynomial = f.noncommPolynomial := by
  induction f generalizing stk with
  | input x =>
    refine ⟨(GeneralNoncommABPData.ofVar p n x.val).inner,
      (GeneralNoncommABPData.ofVar p n x.val).constRows,
      (GeneralNoncommABPData.ofVar p n x.val).varMats, rfl, ofVar_shapeOK n x.val, ?_⟩
    erw [toGeneralNoncommABP_ofVar_eq n x, GeneralNoncommABP.polynomial_ofVar,
      Cslib.Circuits.Formula.noncommPolynomial_input]
  | gate op args ih =>
    cases op with
    | const c =>
      rw [← show Fin.elim0 = args from funext fun k => Fin.elim0 k]
      refine ⟨(GeneralNoncommABPData.ofConst p n c).inner,
        (GeneralNoncommABPData.ofConst p n c).constRows,
        (GeneralNoncommABPData.ofConst p n c).varMats, rfl, ofConst_shapeOK n c, ?_⟩
      erw [toGeneralNoncommABP_ofConst_eq n c, GeneralNoncommABP.polynomial_ofConst,
        Cslib.Circuits.Formula.noncommPolynomial_const]
    | add =>
      obtain ⟨i1, c1, v1, h1, hok1, hp1⟩ := ih 0 stk
      obtain ⟨i2, c2, v2, h2, hok2, hp2⟩ := ih 1 (⟨n, i1, c1, v1⟩ :: stk)
      refine ⟨_, _, _, ?_, add_shapeOK hok1 hok2, ?_⟩
      · simp only [Cslib.Circuits.Formula.toRPN, List.foldl_append, h1, h2]
        rfl
      · erw [toGeneralNoncommABP_add_eq n i1 i2 c1 c2 v1 v2 hok1.1 hok2.1,
          GeneralNoncommABP.polynomial_add, hp1, hp2,
          ← Cslib.Circuits.Formula.noncommPolynomial_add]
    | mul =>
      obtain ⟨i1, c1, v1, h1, hok1, hp1⟩ := ih 0 stk
      obtain ⟨i2, c2, v2, h2, hok2, hp2⟩ := ih 1 (⟨n, i1, c1, v1⟩ :: stk)
      refine ⟨_, _, _, ?_, mul_shapeOK hok1 hok2, ?_⟩
      · simp only [Cslib.Circuits.Formula.toRPN, List.foldl_append, h1, h2]
        rfl
      · erw [toGeneralNoncommABP_mul_eq n i1 i2 c1 c2 v1 v2 hok1.1 hok2.1,
          GeneralNoncommABP.polynomial_mul, hp1, hp2,
          ← Cslib.Circuits.Formula.noncommPolynomial_mul]

theorem razShpilkaFormulaDataIsZero_eq_true_iff (n : ℕ)
    (f : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) :
    razShpilkaFormulaDataIsZero (p := p) (n, f.toRPN) = true ↔
      (⟨n, f⟩ : Sigma fun m =>
        Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) m) ∈
          NoncommFormulaPIT p := by
  obtain ⟨i, c, v, hfold, hok, hpoly⟩ := toRPN_foldl_rpnDataStep (p := p) f []
  let G := GeneralNoncommABPData.mk n i c v
  dsimp only [razShpilkaFormulaDataIsZero, evalRPN, NoncommFormulaPIT, Set.mem_ofPred_eq]
  rw [hfold]
  dsimp only [List.headD_cons]
  rw [razShpilkaGeneralDataIsZero_eq_true_iff]
  dsimp only [GeneralNoncommABPPIT, Set.mem_ofPred_eq]
  rw [hpoly]
  exact ⟨fun h => h.2, fun h => ⟨hok.1, h⟩⟩

theorem razShpilkaFormulaDataEquiv_eq_true_iff (n : ℕ)
    (f g : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) :
    razShpilkaFormulaDataEquiv (p := p) (n, (f.toRPN, g.toRPN)) = true ↔
      (⟨n, (f, g)⟩ : Sigma fun m =>
        Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) m ×
        Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) m) ∈
          NoncommFormulaEquiv p := by
  obtain ⟨i1, c1, v1, hfold1, hok1, hp1⟩ := toRPN_foldl_rpnDataStep (p := p) f []
  obtain ⟨i2, c2, v2, hfold2, hok2, hp2⟩ := toRPN_foldl_rpnDataStep (p := p) g []
  dsimp only [razShpilkaFormulaDataEquiv, evalRPN, NoncommFormulaEquiv, Set.mem_ofPred_eq]
  rw [hfold1, hfold2]
  dsimp only [List.headD_cons]
  rw [razShpilkaGeneralDataEquiv_eq_true_iff]
  dsimp only [GeneralNoncommABPEquiv, Set.mem_ofPred_eq]
  dsimp only [GeneralNoncommABPPairData.lhs, GeneralNoncommABPPairData.rhs] at *
  rw [hp1, hp2]
  exact ⟨fun h => h.2.2, fun h => ⟨hok1.1, hok2.1, h⟩⟩

end FormulaCorrectness

section FormulaPolyTime

open Turing.MultiTapeTM ComputableInPolyTime

variable {p : ℕ} [Fact p.Prime]

@[local fun_prop]
private theorem ofConst_polyTime {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {c : α → ZMod p}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hc : ComputableInPolyTime c encIn (encZMod p)) :
    ComputableInPolyTime (fun x => GeneralNoncommABPData.ofConst p (n x) (c x))
      encIn (encGeneralNoncommABPData p) := by
  polytime [GeneralNoncommABPData.ofConst]

@[local fun_prop]
private theorem generalMul_polyTime {α : Type} {encIn : α ↪ List Bool}
    {A B : α → GeneralNoncommABPData p}
    (hA : ComputableInPolyTime A encIn (encGeneralNoncommABPData p))
    (hB : ComputableInPolyTime B encIn (encGeneralNoncommABPData p)) :
    ComputableInPolyTime (fun x => GeneralNoncommABPData.mul p (A x) (B x))
      encIn (encGeneralNoncommABPData p) := by
  polytime [GeneralNoncommABPData.mul, mulMat, mulMatRow, mulMatEntry]

private theorem rpnDataStep_polyTime :
    ComputableInPolyTime
      (fun q : (ℕ × List (GeneralNoncommABPData p)) × NoncommFormulaToken p =>
        rpnDataStep p q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encABPList p)) (encNoncommFormulaToken p))
      (encABPList p) := by
  polytime [rpnDataStep, GeneralNoncommABPData.ofVar]

private theorem sum_sq_le_sq_sum (l : List ℕ) : (l.map (fun k => k ^ 2)).sum ≤ l.sum ^ 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    calc a ^ 2 + (t.map (fun k => k ^ 2)).sum
        ≤ a ^ 2 + t.sum ^ 2 := Nat.add_le_add_left ih _
      _ ≤ (a + t.sum) ^ 2 := by
        rw [add_sq]
        omega

private theorem list_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

private theorem list_enc_sum_le {α : Type*} (e : α ↪ List Bool) (f : α → ℕ) (l : List α)
    (hf : ∀ a ∈ l, 2 * (e a).length + 1 ≤ f a) :
    (encList e l).length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [encList_cons, List.length_append, length_delimit, List.map_cons, List.sum_cons]
    have ha := hf a (by simp)
    have iht := ih (fun x hx => hf x (by simp [hx]))
    omega

private theorem rpnDataStep_invariant_step {m n : ℕ}
    {stk : List (GeneralNoncommABPData p)} {tok : NoncommFormulaToken p}
    (hstk : (∀ G ∈ stk, DataShapeOK n G) ∧
      (stk.map fun G => G.inner + 2).sum ≤ 2 * m) :
    (∀ G ∈ rpnDataStep p n stk tok, DataShapeOK n G) ∧
      ((rpnDataStep p n stk tok).map fun G => G.inner + 2).sum ≤ 2 * (m + 1) := by
  rcases hstk with ⟨hold1, hold2⟩
  have hbin : ∀ (op : GeneralNoncommABPData p → GeneralNoncommABPData p → GeneralNoncommABPData p),
      (∀ {A B}, DataShapeOK n A → DataShapeOK n B → DataShapeOK n (op A B)) →
      (∀ A B, (op A B).inner ≤ A.inner + B.inner + 1) →
      ∀ b a rest', stk = b :: a :: rest' →
        (∀ G ∈ op a b :: rest', DataShapeOK n G) ∧
          ((op a b :: rest').map fun G => G.inner + 2).sum ≤ 2 * (m + 1) := by
    intro op hop_ok hop_in b a rest' hstk_eq
    subst hstk_eq
    refine ⟨fun G hG => ?_, ?_⟩
    · rcases List.mem_cons.mp hG with rfl | hG
      · exact hop_ok (hold1 a (by simp)) (hold1 b (by simp))
      · exact hold1 G (by simp [hG])
    · simp only [List.map_cons, List.sum_cons] at hold2 ⊢
      have := hop_in a b
      omega
  dsimp only [rpnDataStep]
  split_ifs
  · refine ⟨fun G hG => ?_, by simp only [List.map_cons, List.sum_cons,
      GeneralNoncommABPData.ofVar]; omega⟩
    rcases List.mem_cons.mp hG with rfl | hG
    · exact ofVar_shapeOK n tok.varIdx
    · exact hold1 G hG
  · refine ⟨fun G hG => ?_, by simp only [List.map_cons, List.sum_cons,
      GeneralNoncommABPData.ofConst]; omega⟩
    rcases List.mem_cons.mp hG with rfl | hG
    · exact ofConst_shapeOK n tok.coeff
    · exact hold1 G hG
  · cases stk with
    | nil => contradiction
    | cons b rest =>
      cases rest with
      | nil => simp at *
      | cons a rest' =>
        simpa using hbin (GeneralNoncommABPData.add p) (fun ha hb => add_shapeOK ha hb)
          (fun _ _ => by dsimp [GeneralNoncommABPData.add]; omega) b a rest' rfl
  · exact ⟨hold1, by omega⟩
  · exact ⟨hold1, by omega⟩
  · cases stk with
    | nil => contradiction
    | cons b rest =>
      cases rest with
      | nil => simp at *
      | cons a rest' =>
        simpa using hbin (GeneralNoncommABPData.mul p) (fun ha hb => mul_shapeOK ha hb)
          (fun _ _ => by dsimp [GeneralNoncommABPData.mul]; omega) b a rest' rfl
  · exact ⟨hold1, by omega⟩
  · exact ⟨hold1, by omega⟩

private theorem length_encZModMat_le {m : ℕ} {M : List (List (ZMod p))}
    (hM : MatrixShapeOK m M) :
    (encZModMat p M).length ≤ (2 * zmodListUnitBound p + 1) * m ^ 2 := by
  have hmat := length_encList_list_zmod_le M (fun r hr => (hM.2 r hr).le)
  rw [hM.1] at hmat
  have h1 : m ≤ m ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) m
  nlinarith

private theorem length_encGeneralNoncommABPData_le {n : ℕ} {G : GeneralNoncommABPData p}
    (hG : DataShapeOK n G) :
    let cm := 2 * zmodListUnitBound p + 1
    (encGeneralNoncommABPData p G).length ≤
      (2 * cm + 3) * (n + 1) * (G.inner + 2) ^ 2 + 2 * (n + 1) + 4 := by
  intro cm
  set m := G.inner + 2
  have hcLen : (encZModMat p G.constRows).length ≤ cm * m ^ 2 :=
    length_encZModMat_le hG.2.2.1
  have hvLen : (encZModMatList p G.varMats).length ≤ n * ((2 * cm + 1) * m ^ 2) := by
    have hvsum := list_enc_sum_le (encZModMat p) (fun _ => (2 * cm + 1) * m ^ 2) G.varMats
      fun M hM => by
        have hMl : (encZModMat p M).length ≤ cm * m ^ 2 := length_encZModMat_le (hG.2.2.2 M hM)
        have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
        nlinarith
    rwa [list_sum_map_const, hG.1.2.1, hG.2.1] at hvsum
  rw [encGeneralNoncommABPData_apply]
  simp only [length_encProd, encUnary_apply, List.length_replicate, hG.2.1]
  have hm_ge : G.inner ≤ m := by omega
  have hm_sq : m ≤ m ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) m
  nlinarith

private theorem length_encABPList_le {n : ℕ} {stk : List (GeneralNoncommABPData p)} {M : ℕ}
    (hstk : ∀ G ∈ stk, DataShapeOK n G)
    (hsum : (stk.map fun G => G.inner + 2).sum ≤ 2 * M) :
    let K := 2 * (2 * zmodListUnitBound p + 1) + 3
    (encABPList p stk).length ≤
      8 * K * (n + 1) * M ^ 2 + 8 * (n + 1) * M + 18 * M := by
  intro K
  have hstkLen : stk.length ≤ 2 * M := by
    have hs : stk.length ≤ (stk.map fun G => G.inner + 2).sum := by
      clear hsum hstk
      induction stk with
      | nil => simp
      | cons G t ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact hs.trans hsum
  have hsqSum : (stk.map fun G => (G.inner + 2) ^ 2).sum ≤ 4 * M ^ 2 := by
    have h1 := sum_sq_le_sq_sum (stk.map fun G => G.inner + 2)
    simp only [List.map_map, Function.comp_def] at h1
    have h2 : (stk.map fun G => G.inner + 2).sum ^ 2 ≤ (2 * M) ^ 2 :=
      Nat.pow_le_pow_left hsum 2
    nlinarith
  have hbound := list_enc_sum_le (encGeneralNoncommABPData p)
    (fun G => 2 * (K * (n + 1) * (G.inner + 2) ^ 2 + 2 * (n + 1) + 4) + 1)
    stk fun G hG => by
      have hGL := length_encGeneralNoncommABPData_le (hstk G hG)
      dsimp only [K] at hGL ⊢
      omega
  have hsplit :
      (stk.map fun G =>
        2 * (K * (n + 1) * (G.inner + 2) ^ 2 + 2 * (n + 1) + 4) + 1).sum =
        2 * K * (n + 1) * (stk.map fun G => (G.inner + 2) ^ 2).sum +
          (4 * (n + 1) + 9) * stk.length := by
    clear hbound hsum hstkLen hsqSum hstk
    induction stk with
    | nil => simp
    | cons G t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      ring
  rw [hsplit] at hbound
  have hmul1 := Nat.mul_le_mul_left (2 * K * (n + 1)) hsqSum
  have hmul2 := Nat.mul_le_mul_left (4 * (n + 1) + 9) hstkLen
  nlinarith

@[local fun_prop]
private theorem evalRPN_polyTime {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {toks : α → List (NoncommFormulaToken p)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (htoks : ComputableInPolyTime toks encIn (encNoncommFormulaRPN p)) :
    ComputableInPolyTime (fun x => evalRPN p (n x) (toks x)) encIn (encABPList p) := by
  let encPair := encFormulaRPNInput p
  let K := 2 * (2 * zmodListUnitBound p + 1) + 3
  let inv : (ℕ × List (NoncommFormulaToken p)) → List (NoncommFormulaToken p) →
      List (GeneralNoncommABPData p) → Prop :=
    fun x consumed stk =>
      (∀ G ∈ stk, DataShapeOK x.1 G) ∧
      (stk.map fun G => G.inner + 2).sum ≤ 2 * consumed.length
  have hbase : ComputableInPolyTime
      (fun x : ℕ × List (NoncommFormulaToken p) => evalRPN p x.1 x.2)
      encPair (encABPList p) :=
    (foldlWith_spec
      (encIn := encPair) (encP := encUnary) (encA := encNoncommFormulaToken p)
      (encB := encABPList p) (encL := encNoncommFormulaRPN p)
      (par := fun x => x.1) (list := fun x => x.2) (init := fun _ => [])
      (by polytime) (by polytime) (by polytime) rpnDataStep_polyTime inv
      (fun _ => ⟨fun _ h => by simp at h, by simp⟩)
      (fun _ _ _ tok _ hinv => by
        simpa only [inv, List.length_append, List.length_singleton] using
          rpnDataStep_invariant_step (tok := tok) hinv)
      (PolyBounded.of_forall_le (16 * K + 40) 4 fun _ => le_rfl)
      (fun x consumed stk hpref hinv => by
        have hn_le : x.1 ≤ (encPair x).length := by enc_len [encPair, encFormulaRPNInput]
        have htoks_le : x.2.length ≤ (encPair x).length :=
          (length_le_length_encList _ x.2).trans
            (length_le_encProd_right encUnary (encNoncommFormulaRPN p) x)
        have hstkLen := length_encABPList_le hinv.1
          (hinv.2.trans (Nat.mul_le_mul_left 2 (hpref.length_le.trans htoks_le)))
        dsimp only at hstkLen
        set M := (encPair x).length
        have h_xM : (x.1 + 1) * M ^ 2 ≤ (M + 1) ^ 4 := by
          have h1 := Nat.mul_le_mul (show x.1 + 1 ≤ M + 1 by omega)
            (Nat.pow_le_pow_left (show M ≤ M + 1 by omega) 2)
          nlinarith
        have h_xM1 : (x.1 + 1) * M ≤ (M + 1) ^ 4 := by
          have h1 := Nat.mul_le_mul (show x.1 + 1 ≤ M + 1 by omega) (show M ≤ M + 1 by omega)
          nlinarith
        have h_M : M ≤ (M + 1) ^ 4 := by nlinarith
        have h_t1 : 8 * K * (x.1 + 1) * M ^ 2 ≤ 8 * K * (M + 1) ^ 4 := by
          rw [Nat.mul_assoc (8 * K)]
          exact Nat.mul_le_mul_left _ h_xM
        dsimp only [K] at h_t1 ⊢
        nlinarith)).1
  exact hbase.comp (hn.prod htoks)

theorem razShpilkaFormulaDataIsZero_polyTime :
    ComputableInPolyTime (fun x => razShpilkaFormulaDataIsZero (p := p) x)
      (encFormulaRPNInput p) encBool := by
  polytime [razShpilkaFormulaDataIsZero, GeneralNoncommABPData.ofConst]

theorem razShpilkaFormulaDataEquiv_polyTime :
    ComputableInPolyTime (fun x => razShpilkaFormulaDataEquiv (p := p) x)
      (encFormulaPairRPNInput p) encBool := by
  have heq : (fun x => razShpilkaFormulaDataEquiv (p := p) x) =
      fun x =>
        let G₁ := (evalRPN p x.1 x.2.1).headD (GeneralNoncommABPData.ofConst p x.1 0)
        let G₂ := (evalRPN p x.1 x.2.2).headD (GeneralNoncommABPData.ofConst p x.1 0)
        razShpilkaGeneralDataEquiv
          ⟨x.1, G₁.inner, G₁.constRows, G₁.varMats, G₂.inner, G₂.constRows, G₂.varMats⟩ := by
    funext ⟨_, (_, _)⟩
    rfl
  rw [heq]
  polytime [GeneralNoncommABPData.ofConst]

end FormulaPolyTime

section FormulaAlgorithms

/-- Deterministic polynomial-time membership of `NoncommFormulaPIT p` in `P` for each fixed prime
field `ZMod p`. -/
theorem noncommFormulaPIT_mem_P (p : ℕ) [Fact p.Prime] :
    NoncommFormulaPIT p ∈ Cslib.Complexity.P (encNoncommFormula p) := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨fun x => razShpilkaFormulaDataIsZero (p := p) (x.1, x.2.toRPN), ?_, fun x => ?_⟩
  · have hview :
        ComputableInPolyTime
          (fun x : Σ n : ℕ,
              Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n =>
            (x.1, x.2.toRPN))
          (encNoncommFormula p) (encFormulaRPNInput p) :=
      ComputableInPolyTime.sigmaView encUnary (encNoncommFormulaRPN p)
        (fun n (f : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) =>
          f.toRPN)
        (fun _ _ => rfl)
    exact (razShpilkaFormulaDataIsZero_polyTime (p := p)).comp' hview
  · exact (razShpilkaFormulaDataIsZero_eq_true_iff x.1 x.2).symm

/-- Deterministic polynomial-time membership of `NoncommFormulaEquiv p` in `P` for each fixed prime
field `ZMod p`. -/
theorem noncommFormulaEquiv_mem_P (p : ℕ) [Fact p.Prime] :
    NoncommFormulaEquiv p ∈ Cslib.Complexity.P (encNoncommFormulaPair p) := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨fun x => razShpilkaFormulaDataEquiv (p := p) (x.1, (x.2.1.toRPN, x.2.2.toRPN)),
    ?_, fun x => ?_⟩
  · have hview :
        ComputableInPolyTime
          (fun x : Σ n : ℕ,
              Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n ×
              Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n =>
            (x.1, (x.2.1.toRPN, x.2.2.toRPN)))
          (encNoncommFormulaPair p) (encFormulaPairRPNInput p) :=
      ComputableInPolyTime.sigmaView encUnary (encFormulaRPNPair p)
        (fun n (fg :
            Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n ×
            Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) =>
          (fg.1.toRPN, fg.2.toRPN))
        (fun _ _ => rfl)
    exact (razShpilkaFormulaDataEquiv_polyTime (p := p)).comp' hview
  · exact (razShpilkaFormulaDataEquiv_eq_true_iff x.1 x.2.1 x.2.2).symm

end FormulaAlgorithms

end NoncommFormulaPolyTime

end PolyTimeCertification

end Cslib.Circuits.Arithmetic
