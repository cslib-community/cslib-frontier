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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
public import Mathlib.FieldTheory.Finite.Basic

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
    (vecAddScale r u α w).getD a 0 = 0 :=
  List.getD_eq_default _ _ (by simpa [vecAddScale_length] using ha)

private def rowVec (m : ℕ) (rows : List (List K)) (j : ℕ) : Fin m → K :=
  fun col => (rows.getD j []).getD col.val 0

private structure BasisInv (m : ℕ) (rows : List (List K)) (j : ℕ) (st : BasisState K) : Prop where
  rcLen : st.rowCoords.length = j
  rcLe : ∀ c ∈ st.rowCoords, c.length ≤ st.basis.length
  rowIdx_lt : ∀ a : Fin st.basis.length, (st.basis[a.val]).rowIdx < j
  pivCol_lt : ∀ a : Fin st.basis.length, (st.basis[a.val]).pivCol < m
  normLen : ∀ a : Fin st.basis.length, (st.basis[a.val]).normRow.length = m
  ech : ∀ t : Fin st.basis.length,
    (st.basis[t.val]).normRow.getD (st.basis[t.val]).pivCol 0 = 1 ∧
    ∀ s : Fin st.basis.length, s.val < t.val →
      (st.basis[t.val]).normRow.getD (st.basis[s.val]).pivCol 0 = 0
  invLen : ∀ t : Fin st.basis.length, (st.basis[t.val]).invCoord.length = t.val + 1
  normInv : ∀ t : Fin st.basis.length, ∀ col : Fin m,
    (st.basis[t.val]).normRow.getD col.val 0 =
      ∑ a : Fin st.basis.length, (st.basis[t.val]).invCoord.getD a.val 0 *
        rowVec m rows (st.basis[a.val]).rowIdx col
  coordSpan : ∀ l : ℕ, l < j → ∀ col : Fin m,
    rowVec m rows l col =
      ∑ a : Fin st.basis.length, (st.rowCoords.getD l []).getD a.val 0 *
        rowVec m rows (st.basis[a.val]).rowIdx col
  pivCoords : ∀ a b : Fin st.basis.length,
    (st.rowCoords.getD (st.basis[b.val]).rowIdx []).getD a.val 0 =
      if a.val = b.val then 1 else 0

private theorem basisInv_zero (m : ℕ) (rows : List (List K)) :
    BasisInv m rows 0 ⟨[], []⟩ where
  rcLen := rfl
  rcLe := by simp
  rowIdx_lt a := Fin.elim0 a
  pivCol_lt a := Fin.elim0 a
  normLen a := Fin.elim0 a
  ech a := Fin.elim0 a
  invLen a := Fin.elim0 a
  normInv a := Fin.elim0 a
  coordSpan _ hl := absurd hl (Nat.not_lt_zero _)
  pivCoords a := Fin.elim0 a

private theorem unitCoord_getD (r i : ℕ) (hi : i ≤ r) :
    (List.replicate r (0 : K) ++ [(1 : K)]).getD i 0 = if i = r then 1 else 0 := by
  rw [List.getD_append_singleton, List.length_replicate]
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · simp [hlt, Nat.ne_of_lt hlt, List.getD_eq_getElem?_getD]
  · simp

private theorem sum_fin_append_singleton {M : Type*} [AddCommMonoid M] {α : Type*}
    (l : List α) (x : α) (f : Fin (l ++ [x]).length → M) :
    ∑ a : Fin (l ++ [x]).length, f a =
      (∑ a : Fin l.length, f ⟨a.val, by simp⟩) + f ⟨l.length, by simp⟩ := by
  have hlen : (l ++ [x]).length = l.length + 1 := by simp
  rw [Fintype.sum_equiv (Fin.castOrderIso hlen).toEquiv f
      (fun a => f (Fin.cast hlen.symm a)) (fun _ => by simp), Fin.sum_univ_castSucc]
  rfl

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
  induction t with
  | zero =>
    refine ⟨by simp, by simp, fun a _ => ?_, fun _ hs => absurd hs (Nat.not_lt_zero _),
      fun col => ?_⟩
    · by_cases ha : a < st.basis.length
      · simp [List.getD_eq_getElem?_getD, ha]
      · exact List.getD_eq_default _ _ (by simp; omega)
    · simp only [List.take_zero, List.foldl_nil]
      rw [Finset.sum_eq_zero fun a _ => by simp [List.getD_eq_getElem?_getD, a.isLt], add_zero]
      simp [List.getD_eq_getElem?_getD, col.isLt]
  | succ t ih =>
    have ht' : t < st.basis.length := ht
    obtain ⟨_, _, htail0, hkill, hsum⟩ := ih (le_of_lt ht')
    rw [List.take_succ_eq_append_getElem ht', List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (st.basis.take t).foldl
      (fun acc b =>
        let α := acc.1.getD b.pivCol 0
        (vecSubScale m acc.1 α b.normRow, vecAddScale st.basis.length acc.2 α b.invCoord))
      ((List.range m).map (fun col => v.getD col 0), List.replicate st.basis.length 0)
    set b := st.basis[t]
    set α := acc.1.getD b.pivCol 0
    have hinvlen : b.invCoord.length = t + 1 := hst.invLen ⟨t, ht'⟩
    refine ⟨vecSubScale_length m _ _ _, vecAddScale_length st.basis.length _ _ _,
      fun a ha => ?_, fun s hs => ?_, fun col => ?_⟩
    · by_cases har : a < st.basis.length
      · rw [vecAddScale_getD _ _ _ har, htail0 a (by omega),
          List.getD_eq_default _ _ (by omega : b.invCoord.length ≤ a), mul_zero, add_zero]
      · exact vecAddScale_getD_ge _ _ _ (le_of_not_gt har)
    · have hslt : s < st.basis.length := lt_of_lt_of_le hs ht
      rw [vecSubScale_getD _ _ _ (hst.pivCol_lt ⟨s, hslt⟩)]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
      · rw [hkill s hlt, (hst.ech ⟨t, ht'⟩).2 ⟨s, hslt⟩ hlt, mul_zero, sub_zero]
      · have hpi : (st.basis[s]).pivCol = b.pivCol := by simp only [b, heq]
        rw [hpi, (hst.ech ⟨t, ht'⟩).1, mul_one, sub_self]
    · have hadd : ∑ a : Fin st.basis.length,
          (vecAddScale st.basis.length acc.2 α b.invCoord).getD a.val 0 *
            rowVec m rows (st.basis[a.val]).rowIdx col =
        (∑ a : Fin st.basis.length,
            acc.2.getD a.val 0 * rowVec m rows (st.basis[a.val]).rowIdx col) +
          α * b.normRow.getD col.val 0 := by
        rw [hst.normInv ⟨t, ht'⟩ col, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by
          rw [vecAddScale_getD _ _ _ a.isLt]
          ring
      rw [vecSubScale_getD _ _ _ col.isLt, hadd, ← hsum col]
      ring

private theorem basisInv_append_pivot (m : ℕ) (rows : List (List K)) (j : ℕ)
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
  set r := st.basis.length
  set inv := (cur.getD p 0)⁻¹
  set newB : BasisVec K :=
    ⟨p, j, cur.map (fun x => inv * x), coord.map (fun x => -(inv * x)) ++ [inv]⟩
  set unitCoord : List K := List.replicate r (0 : K) ++ [(1 : K)]
  set basis' := st.basis ++ [newB]
  have hlen' : basis'.length = r + 1 := by simp [basis', r]
  have hsplit : ∀ {i : ℕ}, i < basis'.length → i < r ∨ i = r :=
    fun hi => Nat.lt_succ_iff_lt_or_eq.mp (by omega)
  have hlt_eq : ∀ {i : ℕ} (hi : i < r) (hi' : i < basis'.length),
      basis'[i]'hi' = st.basis[i]'hi := fun hi _ => List.getElem_append_left hi
  have hlast_eq : ∀ {i : ℕ} (hi : i = r) (hi' : i < basis'.length),
      basis'[i]'hi' = newB := fun hi _ => by simp [basis', r, hi]
  have hidx_b : ∀ (P : ℕ → BasisVec K → Prop),
      (∀ a : Fin r, P a.val st.basis[a.val]) → P r newB →
      ∀ a : Fin basis'.length, P a.val basis'[a.val] := fun P hold hnew a => by
    rcases hsplit a.isLt with ha | ha
    · rw [hlt_eq ha a.isLt]
      exact hold ⟨a.val, ha⟩
    · rw [hlast_eq ha a.isLt, ha]
      exact hnew
  refine ⟨by simp [hst.rcLen], fun c hc => (List.mem_append.mp hc).elim
      (fun h => (hst.rcLe c h).trans (by simp [basis']))
      (fun h => by simp [List.mem_singleton.mp h, unitCoord, basis', r]),
    hidx_b (fun _ b => b.rowIdx < j + 1)
      (fun a => Nat.lt_succ_of_lt (hst.rowIdx_lt a)) (Nat.lt_succ_self j),
    hidx_b (fun _ b => b.pivCol < m) (fun a => hst.pivCol_lt a) hp_lt,
    hidx_b (fun _ b => b.normRow.length = m) (fun a => hst.normLen a) (by simpa [newB] using hlen1),
    ?_, hidx_b (fun i b => b.invCoord.length = i + 1) (fun t => hst.invLen t)
      (by simp [newB, hlen2, r]),
    ?_, ?_, ?_⟩
  · intro t
    rcases hsplit t.isLt with ht | ht
    · rw [hlt_eq ht t.isLt]
      exact ⟨(hst.ech ⟨t.val, ht⟩).1, fun s hst' => by
        rw [hlt_eq (lt_trans hst' ht) s.isLt]
        exact (hst.ech ⟨t.val, ht⟩).2 ⟨s.val, lt_trans hst' ht⟩ hst'⟩
    · rw [hlast_eq ht t.isLt]
      refine ⟨by rw [List.getD_map_of_lt _ cur 0 0 (hlen1.symm ▸ hp_lt), inv_mul_cancel₀ hp_ne],
        fun s hs => ?_⟩
      have hs' : s.val < r := by omega
      rw [hlt_eq hs' s.isLt,
        List.getD_map_of_lt _ cur 0 0 (hlen1.symm ▸ hst.pivCol_lt ⟨s.val, hs'⟩),
        hkill s.val hs', mul_zero]
  · intro t col
    rw [sum_fin_append_singleton st.basis newB]
    rcases hsplit t.isLt with ht | ht
    · rw [hlt_eq ht t.isLt, hst.normInv ⟨t.val, ht⟩ col,
        List.getD_eq_default _ _ (by simp only [hst.invLen ⟨t.val, ht⟩]; omega), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun a _ => by rw [hlt_eq a.isLt]
    · rw [hlast_eq ht t.isLt, List.getD_map_of_lt _ cur 0 0 (hlen1.symm ▸ col.isLt),
        hlast_eq rfl (by simp [basis', r]),
        show newB.invCoord.getD r 0 = inv by simp [newB, hlen2, r],
        Finset.sum_congr rfl fun a _ => by
          rw [hlt_eq a.isLt, show newB.invCoord.getD a.val 0 = -(inv * coord.getD a.val 0) by
            simp only [newB, List.getD_append_singleton, List.length_map, hlen2,
              show a.val < r from a.isLt, ↓reduceIte]
            exact List.getD_map_of_lt _ coord 0 0 (hlen2.symm ▸ a.isLt), neg_mul, mul_assoc],
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      dsimp only [newB]
      rw [← hsum col]
      ring
  · intro l hl col
    rw [sum_fin_append_singleton st.basis newB, List.getD_append_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl
    · have hl_len : l < st.rowCoords.length := hst.rcLen.symm ▸ hl'
      simp only [hl_len, ↓reduceIte]
      rw [hst.coordSpan l hl' col,
        List.getD_eq_default _ _ (hst.rcLe _ (List.getD_mem [] hl_len)), zero_mul, add_zero]
      exact Finset.sum_congr rfl fun a _ => by rw [hlt_eq a.isLt]
    · dsimp only [unitCoord]
      rw [hst.rcLen]
      simp only [lt_irrefl, ↓reduceIte]
      rw [Finset.sum_eq_zero fun a _ => by
        rw [unitCoord_getD r a.val a.isLt.le]
        simp [show a.val ≠ r from Nat.ne_of_lt a.isLt], zero_add, unitCoord_getD r r le_rfl]
      simp only [↓reduceIte, one_mul]
      rw [hlast_eq (rfl : st.basis.length = r)]
  · intro a b
    rcases hsplit b.isLt with hb | hb
    · have hbidx : (st.basis[b.val]'hb).rowIdx < st.rowCoords.length :=
        hst.rcLen.symm ▸ hst.rowIdx_lt ⟨b.val, hb⟩
      rw [hlt_eq hb b.isLt, List.getD_append_singleton]
      simp only [hbidx, ↓reduceIte]
      rcases hsplit a.isLt with ha | ha
      · exact hst.pivCoords ⟨a.val, ha⟩ ⟨b.val, hb⟩
      · simp only [show a.val ≠ b.val by omega, ↓reduceIte]
        exact List.getD_eq_default _ _ ((hst.rcLe _ (List.getD_mem [] hbidx)).trans ha.symm.le)
    · rw [hlast_eq hb b.isLt, List.getD_append_singleton, hst.rcLen]
      dsimp only [newB, unitCoord]
      simp only [lt_irrefl, ↓reduceIte]
      rw [unitCoord_getD r a.val (Nat.le_of_lt_succ (by simpa [basis', r] using a.isLt)), hb]

private theorem basisReduceStep_preserves [DecidableEq K] (m : ℕ) (rows : List (List K))
    (j : ℕ) (hj : j < rows.length) (st : BasisState K) (hst : BasisInv m rows j st) :
    BasisInv m rows (j + 1) (basisReduceStep m st (rows[j], j)) := by
  have hinv := reduceOneRow_inv m rows j st hst (rows[j]) st.basis.length le_rfl
  rw [List.take_length] at hinv
  rcases hinv with ⟨hlen1, hlen2, _, hkill, hsum⟩
  have hsum' : ∀ col : Fin m, (reduceOneRow m st.basis rows[j]).1.getD col.val 0 +
      ∑ a : Fin st.basis.length, (reduceOneRow m st.basis rows[j]).2.getD a.val 0 *
        rowVec m rows (st.basis[a.val]).rowIdx col = rowVec m rows j col := fun col => by
    simpa [reduceOneRow, rowVec, List.getD_eq_getElem?_getD, hj] using hsum col
  dsimp only [basisReduceStep]
  cases hfind : (List.range m).find?
      (fun col => decide ((reduceOneRow m st.basis (rows[j])).1.getD col 0 ≠ 0)) with
  | none =>
    simp only [Option.elim_none]
    have hcur0 : ∀ col : Fin m, (reduceOneRow m st.basis rows[j]).1.getD col.val 0 = 0 :=
      fun col => by
        simpa using List.find?_eq_none.mp hfind col.val (List.mem_range.mpr col.isLt)
    refine ⟨by simp [hst.rcLen], ?_, fun a => Nat.lt_succ_of_lt (hst.rowIdx_lt a),
      hst.pivCol_lt, hst.normLen, hst.ech, hst.invLen, hst.normInv, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hst.rcLe c hc
      · exact (List.mem_singleton.mp hc ▸ hlen2).le
    · intro l hl col
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl
      · rw [List.getD_append_singleton]
        simp only [show l < st.rowCoords.length from hst.rcLen.symm ▸ hl', ↓reduceIte]
        exact hst.coordSpan l hl' col
      · rw [List.getD_append_singleton, hst.rcLen]
        simp only [lt_irrefl, ↓reduceIte]
        have := hsum' col
        rw [hcur0 col, zero_add] at this
        exact this.symm
    · intro a b
      rw [List.getD_append_singleton]
      simp only [show (st.basis[b.val]).rowIdx < st.rowCoords.length from
        hst.rcLen.symm ▸ hst.rowIdx_lt b, ↓reduceIte]
      exact hst.pivCoords a b
  | some p =>
    simp only [Option.elim_some]
    exact basisInv_append_pivot m rows j st hst
      (reduceOneRow m st.basis rows[j]).1 (reduceOneRow m st.basis rows[j]).2
      hlen1 hlen2 hkill hsum' p (List.mem_range.mp (List.mem_of_find?_eq_some hfind))
      (by simpa using List.find?_some hfind)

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

private theorem linearIndependent_of_echelon {r m : ℕ}
    (p : Fin r → Fin m) (w : Fin r → Fin m → K)
    (hech : ∀ t : Fin r, w t (p t) = 1 ∧ ∀ s : Fin r, s.val < t.val → w t (p s) = 0) :
    LinearIndependent K w := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  have hind : ∀ k : ℕ, (hk : k < r) → g ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have h0 := congrFun hsum (p ⟨k, hk⟩)
      rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single ⟨k, hk⟩] at h0
      · simpa only [Pi.smul_apply, smul_eq_mul, (hech ⟨k, hk⟩).1, mul_one] using h0
      · intro s _ hsne
        simp only [Pi.smul_apply, smul_eq_mul]
        rcases lt_or_gt_of_ne (fun h => hsne (Fin.ext h)) with hlt | hgt
        · rw [ih s.val hlt s.isLt, zero_mul]
        · rw [(hech s).2 ⟨k, hk⟩ hgt, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
  exact fun s => hind s.val s.isLt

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
  dsimp only [basisReduce]
  set st := rows.zipIdx.foldl (basisReduceStep m) ⟨[], []⟩
  have hst_len : (st.basis.map BasisVec.rowIdx).length = st.basis.length := by simp
  have hlin : LinearIndependent K (fun a : Fin st.basis.length =>
      rowVec m rows (st.basis[a.val]).rowIdx) := by
    let normVec : Fin st.basis.length → Fin m → K := fun t col =>
      (st.basis[t.val]).normRow.getD col.val 0
    have hnorm_li : LinearIndependent K normVec :=
      linearIndependent_of_echelon (fun t => ⟨(st.basis[t.val]).pivCol, hinv.pivCol_lt t⟩)
        normVec hinv.ech
    let φ : (Fin st.basis.length → K) →ₗ[K] (Fin m → K) :=
      Fintype.linearCombination K (fun a : Fin st.basis.length =>
        rowVec m rows (st.basis[a.val]).rowIdx)
    have hsub : Submodule.span K (Set.range normVec) ≤ LinearMap.range φ := by
      refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun t =>
        ⟨fun a => (st.basis[t.val]).invCoord.getD a.val 0, funext fun col => ?_⟩)
      simpa [φ, Fintype.linearCombination_apply, Finset.sum_apply, normVec] using
        (hinv.normInv t col).symm
    have hle : st.basis.length ≤ Module.finrank K (LinearMap.range φ) := by
      simpa [finrank_span_eq_card hnorm_li] using Submodule.finrank_mono hsub
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_fin_fun] at hrn
    have hker : LinearMap.ker φ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact Fintype.linearIndependent_iff.mpr fun g hg => congrFun
      (LinearMap.ker_eq_bot.mp hker (by simpa [φ, Fintype.linearCombination_apply] using hg))
  refine ⟨?_, ?_, hinv.rcLen, fun c hc => by simpa [hst_len] using hinv.rcLe c hc, ?_, ?_, ?_⟩
  · have hnodup : (st.basis.map BasisVec.rowIdx).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      have h1 := hinv.pivCoords ⟨a.val, by simpa using a.isLt⟩ ⟨b.val, by simpa using b.isLt⟩
      have h2 := hinv.pivCoords ⟨a.val, by simpa using a.isLt⟩ ⟨a.val, by simpa using a.isLt⟩
      simp only [List.getElem_map] at hab
      simp only [hab, ↓reduceIte] at h2
      rw [h2] at h1
      by_contra hne
      simp only [show a.val ≠ b.val from fun h => hne (Fin.ext h), ↓reduceIte] at h1
      exact one_ne_zero h1
    refine (hnodup.length_le_card_of_subset (s := Finset.range rows.length) fun x hx => ?_).trans_eq
      (Finset.card_range _)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    exact Finset.mem_range.mpr (hinv.rowIdx_lt ⟨k, hk⟩)
  · intro i hi
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    exact hinv.rowIdx_lt ⟨k, hk⟩
  · intro j hj col
    rw [hinv.coordSpan j hj col]
    exact (Fintype.sum_equiv (Fin.castOrderIso hst_len).toEquiv _ _
      (fun a => by simp [Fin.castOrderIso, st])).symm
  · have heqv : (fun a : Fin (st.basis.map BasisVec.rowIdx).length =>
        rowVec m rows (st.basis.map BasisVec.rowIdx)[a.val]) =
      (fun a : Fin st.basis.length => rowVec m rows (st.basis[a.val]).rowIdx) ∘
        (Fin.castOrderIso hst_len).toEquiv := funext fun a => by simp [Fin.castOrderIso]
    rw [heqv]
    exact hlin.comp (Fin.castOrderIso hst_len).toEquiv (Fin.castOrderIso hst_len).toEquiv.injective
  · intro a b
    simpa using hinv.pivCoords ⟨a.val, by simpa using a.isLt⟩ ⟨b.val, by simpa using b.isLt⟩

end BasisReduce

/-! ### Part 2: Raz–Shpilka layered non-commutative ABP PIT and equivalence -/

section RazShpilkaPIT

variable {K : Type*} [Field K]

/-- Build the `wNext` transition coefficient rows for layer `k → k + 1` of a `NoncommABP`:
row `j` encodes `A.pre (k + 1) j` in the shifted basis `{ A.pre k (pivIdx[a]) * ι K x }`
with flattened columns `(a, x) ↦ a * n + x`. -/
private def razShpilkaTransitionRows {n d : ℕ} (A : NoncommABP K (Fin n) d)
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
private def razShpilkaStep [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (state : List ℕ × List (List K)) (k : ℕ) : List ℕ × List (List K) :=
  basisReduce (state.1.length * n) (razShpilkaTransitionRows A k state.1.length state.2)

/-- Run the Raz–Shpilka basis-maintenance loop for `k` layers of `A`, returning the pivot
vertex indices (`⊆ Fin (A.width k)`) and coordinate matrix at layer `k`. -/
private def razShpilkaLayerAt [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (k : ℕ) : List ℕ × List (List K) :=
  (List.range k).foldl (razShpilkaStep A) ([0], [[1]])

/-- Run the Raz–Shpilka basis-maintenance loop across all `d` layers of `A`, returning the
final pivot vertex indices (`⊆ Fin (A.width d)`) and coordinate matrix at layer `d`. -/
private def razShpilkaLayers [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    List ℕ × List (List K) :=
  razShpilkaLayerAt A d

/-- **Raz–Shpilka deterministic PIT** ([RazShpilka2005]) for a layered homogeneous
`NoncommABP K (Fin n) d`: returns `true` if and only if `A.polynomial = 0`. -/
def razShpilkaIsZero [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) : Bool :=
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
      simp [List.length_flatMap, List.map_const']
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
    rowVec (r * n) (razShpilkaTransitionRows A k r coords) j.val (finProdFinEquiv (a, x)) =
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
  have hidx : (finProdFinEquiv (a, x)).val = a.val * n + x.val := by
    simp [finProdFinEquiv]
    ring
  dsimp only [rowVec]
  rw [hidx, hrows_j, flatMap_getD_add _ a.isLt x.isLt]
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
    let e := finProdFinEquiv (m := basis.length) (n := n)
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
    (fun col => by simp only [shiftVec, Equiv.apply_symm_apply]), Fintype.sum_prod_type]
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
  let e := finProdFinEquiv (m := r) (n := n)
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
private def subWidth {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
    (A B : NoncommABP R X d) (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = d then 1 else A.width k + B.width k

private theorem subWidth_mid_lt {R : Type*} [CommRing R] {X : Type*} {d k j : ℕ}
    {A B : NoncommABP R X d} (hk0 : k ≠ 0) (hkd : k ≠ d)
    (hj : j < subWidth A B k) (hnot : ¬ j < A.width k) :
    j - A.width k < B.width k := by
  dsimp only [subWidth] at hj
  simp only [hk0, hkd, ↓reduceIte] at hj
  omega

/-- Edge-weight helper for `NoncommABP.sub`. -/
private def subWeight {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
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
def NoncommABP.sub {R : Type*} [CommRing R] {X : Type*} {d : ℕ}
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
def razShpilkaEquiv [DecidableEq K] {n d : ℕ} (A B : NoncommABP K (Fin n) d) : Bool :=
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

private theorem strictUpperTri_geomSum_eq_zero_of_lt {S : Type*} [Semiring S] {N : ℕ}
    {E : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0)
    {i j : Fin N} (hji : j < i) :
    (∑ r ∈ Finset.range N, E ^ r) i j = 0 := by
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun r _ => strictUpperTri_pow_eq_zero_of_lt hE r i j (by omega)

private theorem strictUpperTri_geomSum_diag {S : Type*} [Semiring S] {N : ℕ}
    {E : Matrix (Fin N) (Fin N) S} (hE : ∀ i j : Fin N, j ≤ i → E i j = 0) (i : Fin N) :
    (∑ r ∈ Finset.range N, E ^ r) i i = 1 := by
  rw [← strictUpperTri_geomSum_fix_left hE, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.mul_apply]
  have hsum : ∑ k : Fin N, E i k * (∑ r ∈ Finset.range N, E ^ r) k i = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k ≤ i
    · rw [hE i k hki, zero_mul]
    · rw [strictUpperTri_geomSum_eq_zero_of_lt hE (not_le.mp hki), mul_zero]
  rw [hsum, add_zero]

private theorem strictUpperTri_geomSum_add_of_mul_eq_zero {S : Type*} [Semiring S] {N : ℕ}
    (hN : 0 < N) {E₁ E₂ : Matrix (Fin N) (Fin N) S}
    (hE₁ : ∀ i j : Fin N, j ≤ i → E₁ i j = 0)
    (hE₂ : ∀ i j : Fin N, j ≤ i → E₂ i j = 0)
    (h21 : E₂ * E₁ = 0) :
    (∑ r ∈ Finset.range N, (E₁ + E₂) ^ r) =
      (∑ r ∈ Finset.range N, E₁ ^ r) * (∑ r ∈ Finset.range N, E₂ ^ r) := by
  set P₁ := ∑ r ∈ Finset.range N, E₁ ^ r
  set P₂ := ∑ r ∈ Finset.range N, E₂ ^ r
  have hE₂P₁ : E₂ * P₁ = E₂ := by
    rw [Matrix.mul_sum, Finset.sum_eq_single 0]
    · simp
    · intro r _ hr
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
      rw [pow_succ', ← Matrix.mul_assoc, h21, Matrix.zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr hN) h
  have hfix : (1 : Matrix (Fin N) (Fin N) S) + (E₁ + E₂) * (P₁ * P₂) = P₁ * P₂ := by
    calc (1 : Matrix (Fin N) (Fin N) S) + (E₁ + E₂) * (P₁ * P₂)
        = (1 + E₂ * P₂) + E₁ * P₁ * P₂ := by
          rw [Matrix.add_mul, ← Matrix.mul_assoc E₁, ← Matrix.mul_assoc E₂, hE₂P₁,
            add_comm (E₁ * P₁ * P₂), add_assoc]
      _ = P₂ + E₁ * P₁ * P₂ := by rw [strictUpperTri_geomSum_fix_left hE₂]
      _ = (1 + E₁ * P₁) * P₂ := by rw [Matrix.add_mul, Matrix.one_mul]
      _ = P₁ * P₂ := by rw [strictUpperTri_geomSum_fix_left hE₁]
  have hsum : ∀ i j : Fin N, j ≤ i → (E₁ + E₂) i j = 0 := fun i j h => by
    rw [Matrix.add_apply, hE₁ i j h, hE₂ i j h, add_zero]
  exact (Matrix.mul_one _).symm.trans (strictUpperTri_eq_geomSum_mul_of_fix hsum hfix).symm

private def indMat {S : Type*} [Semiring S] {M N : ℕ} (ι : Fin M → Fin N) :
    Matrix (Fin N) (Fin M) S :=
  Matrix.of fun i u => if ι u = i then 1 else 0

private def embedMat {S : Type*} [Semiring S] {M N : ℕ} (ι : Fin M → Fin N)
    (A : Matrix (Fin M) (Fin M) S) : Matrix (Fin N) (Fin N) S :=
  indMat ι * A * (indMat ι).transpose

private theorem indMat_transpose_mul_self {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (hι : Function.Injective ι) :
    (indMat (S := S) ι).transpose * indMat (S := S) ι = 1 := by
  ext u v
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (ι u)]
  · simp [indMat, hι.eq_iff, eq_comm]
  · intro i _ hi
    simp [indMat, Ne.symm hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem embedMat_apply {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (A : Matrix (Fin M) (Fin M) S) (i j : Fin N) :
    embedMat ι A i j =
      ∑ u : Fin M, if ι u = i then ∑ v : Fin M, if ι v = j then A u v else 0 else 0 := by
  simp only [embedMat, Matrix.mul_apply, Matrix.transpose_apply, indMat, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : ι u = i
  · simp only [hu, ↓reduceIte, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : ι v = j <;> simp [hv]
  · simp [hu]

private theorem embedMat_apply_eq {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (hι : Function.Injective ι)
    (A : Matrix (Fin M) (Fin M) S) (u v : Fin M) :
    embedMat ι A (ι u) (ι v) = A u v := by
  rw [embedMat_apply, Finset.sum_eq_single u]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hw
      simp [hι.ne hw]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    simp [hι.ne hw]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem embedMat_apply_of_not_mem_left {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (A : Matrix (Fin M) (Fin M) S) {i : Fin N} (hi : ∀ u, ι u ≠ i)
    (j : Fin N) : embedMat ι A i j = 0 := by
  rw [embedMat_apply]
  exact Finset.sum_eq_zero fun u _ => by simp [hi u]

private theorem embedMat_apply_of_not_mem_right {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (A : Matrix (Fin M) (Fin M) S) (i : Fin N) {j : Fin N}
    (hj : ∀ v, ι v ≠ j) : embedMat ι A i j = 0 := by
  rw [embedMat_apply]
  exact Finset.sum_eq_zero fun u _ => by
    split_ifs
    · exact Finset.sum_eq_zero fun v _ => by simp [hj v]
    · rfl

private theorem embedMat_strictUpperTri {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (hι : StrictMono ι) {A : Matrix (Fin M) (Fin M) S}
    (hA : ∀ u v : Fin M, v ≤ u → A u v = 0) (i j : Fin N) (hji : j ≤ i) :
    embedMat ι A i j = 0 := by
  rw [embedMat_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  split_ifs with hu
  · refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with hv
    · exact hA u v (hι.le_iff_le.mp (hv.trans_le (hji.trans_eq hu.symm)))
    · rfl
  · rfl

private theorem embedMat_pow_succ {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (hι : Function.Injective ι)
    (A : Matrix (Fin M) (Fin M) S) (r : ℕ) :
    (embedMat ι A) ^ (r + 1) = embedMat ι (A ^ (r + 1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, embedMat, embedMat]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (indMat ι).transpose (indMat ι), indMat_transpose_mul_self hι,
      Matrix.one_mul, ← Matrix.mul_assoc (A ^ (r + 1)) A, ← pow_succ, ← Matrix.mul_assoc]
    rfl

private theorem geomSum_embedMat_apply_eq {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (hι : Function.Injective ι) (hMN : M ≤ N)
    {A : Matrix (Fin M) (Fin M) S} (hA : ∀ u v : Fin M, v ≤ u → A u v = 0) (u v : Fin M) :
    (∑ r ∈ Finset.range N, (embedMat ι A) ^ r) (ι u) (ι v) =
      (∑ r ∈ Finset.range M, A ^ r) u v := by
  rw [Matrix.sum_apply, Matrix.sum_apply]
  have hsub : ∑ r ∈ Finset.range N, ((embedMat ι A) ^ r) (ι u) (ι v) =
      ∑ r ∈ Finset.range M, ((embedMat ι A) ^ r) (ι u) (ι v) := by
    symm
    refine Finset.sum_subset (Finset.range_mono hMN) fun r _ hr => ?_
    have hrM : M ≤ r := Nat.not_lt.mp (by simpa using hr)
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by
      have : 0 < M := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ u)
      omega)
    rw [embedMat_pow_succ hι, embedMat_apply_eq hι]
    exact strictUpperTri_pow_eq_zero_of_lt hA (r' + 1) u v (by omega)
  rw [hsub]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases r with
  | zero => simp [Matrix.one_apply, hι.eq_iff]
  | succ r => rw [embedMat_pow_succ hι, embedMat_apply_eq hι]

private theorem geomSum_embedMat_apply_ne_of_not_mem {S : Type*} [Semiring S] {M N : ℕ}
    {ι : Fin M → Fin N} (hι : Function.Injective ι)
    (A : Matrix (Fin M) (Fin M) S) {i j : Fin N} (hij : i ≠ j)
    (hmem : (∀ u, ι u ≠ i) ∨ (∀ v, ι v ≠ j)) :
    (∑ r ∈ Finset.range N, (embedMat ι A) ^ r) i j = 0 := by
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  cases r with
  | zero => simp [Matrix.one_apply_ne hij]
  | succ r =>
    rw [embedMat_pow_succ hι]
    rcases hmem with hi | hj
    · exact embedMat_apply_of_not_mem_left _ hi j
    · exact embedMat_apply_of_not_mem_right _ i hj

private theorem embedMat_edgeMatrix [Fintype X] {N : ℕ} (A : GeneralNoncommABP R X)
    (f : Fin (A.inner + 2) → Fin N) :
    embedMat f A.edgeMatrix = Matrix.of fun i j =>
      algebraMap R (FreeAlgebra R X) (embedMat f A.constWeight i j) +
        ∑ x : X, embedMat f (A.varWeight x) i j • ι R x := by
  ext i j
  simp only [embedMat_apply, Matrix.of_apply, edgeMatrix, edge, map_sum,
    apply_ite (algebraMap R (FreeAlgebra R X)), map_zero, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset X)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [Finset.sum_comm (s := (Finset.univ : Finset X)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  · simp

private theorem constClosure_eq_zero_of_lt (A : GeneralNoncommABP R X)
    {i j : Fin (A.inner + 2)} (hji : j < i) :
    A.constClosure i j = 0 :=
  strictUpperTri_geomSum_eq_zero_of_lt A.constWeight_eq_zero hji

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

theorem polynomial_smul [Fintype X] (A : GeneralNoncommABP R X) (c : R) :
    (A.smul c).polynomial = c • A.polynomial := by
  let D : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X) :=
    Matrix.diagonal fun i => if i = 0 then algebraMap R (FreeAlgebra R X) c else 1
  let E' : Matrix (Fin (A.inner + 2)) (Fin (A.inner + 2)) (FreeAlgebra R X) :=
    (A.smul c).edgeMatrix
  have hE : E' = D * A.edgeMatrix := by
    ext i j
    dsimp only [E', D]
    rw [Matrix.diagonal_mul]
    change algebraMap R (FreeAlgebra R X)
        (if i = 0 then c * A.constWeight i j else A.constWeight i j) +
      ∑ x : X, (if i = 0 then c * A.varWeight x i j else A.varWeight x i j) • ι R x =
      (if i = 0 then algebraMap R (FreeAlgebra R X) c else 1) * A.edgeMatrix i j
    rw [edgeMatrix, Matrix.of_apply, edge]
    split_ifs with hi
    · rw [map_mul, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by rw [mul_smul, Algebra.smul_def]
    · rw [one_mul]
  have hED : A.edgeMatrix * D = A.edgeMatrix := by
    ext i j
    dsimp only [D]
    rw [Matrix.mul_diagonal]
    split_ifs with hj
    · subst hj
      rw [edgeMatrix_eq_zero_of_le A i 0 (Fin.zero_le i), zero_mul]
    · rw [mul_one]
  have hpow : ∀ r : ℕ, (D * A.edgeMatrix) ^ (r + 1) = D * A.edgeMatrix ^ (r + 1) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ih, ← Matrix.mul_assoc, Matrix.mul_assoc D, hED, Matrix.mul_assoc, ← pow_succ']
  have hne : (0 : Fin (A.inner + 2)) ≠ Fin.last (A.inner + 1) := Fin.ne_of_lt Fin.last_pos
  change (∑ r ∈ Finset.range (A.inner + 2), E' ^ r) 0 (Fin.last (A.inner + 1)) =
    c • (∑ r ∈ Finset.range (A.inner + 2), A.edgeMatrix ^ r) 0 (Fin.last (A.inner + 1))
  rw [hE, Matrix.sum_apply, Matrix.sum_apply,
    Finset.sum_range_succ' (fun r => ((D * A.edgeMatrix) ^ r) 0 (Fin.last (A.inner + 1))),
    Finset.sum_range_succ' (fun r => (A.edgeMatrix ^ r) 0 (Fin.last (A.inner + 1))),
    pow_zero, pow_zero, Matrix.one_apply_ne hne, add_zero, add_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hpow]
  dsimp only [D]
  rw [Matrix.diagonal_mul]
  simp only [↓reduceIte, Algebra.smul_def]

private theorem sum_fin_inner_split {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Fin (n + 2) → M) :
    ∑ k : Fin (n + 2), f k =
      f 0 + (∑ k : Fin n, f ⟨k.val + 1, by omega⟩) + f (Fin.last (n + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, add_assoc]
  rfl

private def addLeftIdx (n1 n2 : ℕ) : Fin (n1 + 2) → Fin (n1 + n2 + 2) :=
  fun u => if u.val ≤ n1 then ⟨u.val, by omega⟩ else Fin.last (n1 + n2 + 1)

private def addRightIdx (n1 n2 : ℕ) : Fin (n2 + 2) → Fin (n1 + n2 + 2) :=
  fun v => if v.val = 0 then 0 else if v.val ≤ n2 then ⟨n1 + v.val, by omega⟩
    else Fin.last (n1 + n2 + 1)

private theorem addLeftIdx_strictMono (n1 n2 : ℕ) : StrictMono (addLeftIdx n1 n2) := by
  intro a b hab
  have hab' : a.val < b.val := hab
  change (addLeftIdx n1 n2 a).val < (addLeftIdx n1 n2 b).val
  dsimp only [addLeftIdx]
  split_ifs <;> simp only [Fin.val_last] <;> omega

private theorem addRightIdx_strictMono (n1 n2 : ℕ) : StrictMono (addRightIdx n1 n2) := by
  intro a b hab
  have hab' : a.val < b.val := hab
  change (addRightIdx n1 n2 a).val < (addRightIdx n1 n2 b).val
  dsimp only [addRightIdx]
  split_ifs <;> simp only [Fin.val_zero, Fin.val_last] <;> omega

private theorem addLeftIdx_not_mem (n1 n2 : ℕ) {k : Fin (n1 + n2 + 2)}
    (hk1 : ¬ k.val ≤ n1) (hk2 : k.val ≤ n1 + n2) (u : Fin (n1 + 2)) :
    addLeftIdx n1 n2 u ≠ k := by
  intro hu
  have hv := congrArg Fin.val hu
  dsimp only [addLeftIdx] at hv
  split_ifs at hv <;> simp only [Fin.val_last] at hv <;> omega

private theorem addRightIdx_not_mem (n1 n2 : ℕ) {k : Fin (n1 + n2 + 2)}
    (hk0 : k.val ≠ 0) (hk1 : k.val ≤ n1) (v : Fin (n2 + 2)) :
    addRightIdx n1 n2 v ≠ k := by
  intro hv
  have hv' := congrArg Fin.val hv
  dsimp only [addRightIdx] at hv'
  split_ifs at hv' <;> simp only [Fin.val_zero, Fin.val_last] at hv' <;> omega

/-- Direct-sum addition `A + B` of two `GeneralNoncommABP`s sharing the same source and sink. -/
def add (A B : GeneralNoncommABP R X) : GeneralNoncommABP R X where
  inner := A.inner + B.inner
  constWeight :=
    embedMat (addLeftIdx A.inner B.inner) A.constWeight +
      embedMat (addRightIdx A.inner B.inner) B.constWeight
  varWeight x :=
    embedMat (addLeftIdx A.inner B.inner) (A.varWeight x) +
      embedMat (addRightIdx A.inner B.inner) (B.varWeight x)
  constWeight_eq_zero i j hji := by
    rw [Matrix.add_apply,
      embedMat_strictUpperTri (addLeftIdx_strictMono A.inner B.inner)
        A.constWeight_eq_zero i j hji,
      embedMat_strictUpperTri (addRightIdx_strictMono A.inner B.inner)
        B.constWeight_eq_zero i j hji, add_zero]
  varWeight_eq_zero x i j hji := by
    rw [Matrix.add_apply,
      embedMat_strictUpperTri (addLeftIdx_strictMono A.inner B.inner)
        (A.varWeight_eq_zero x) i j hji,
      embedMat_strictUpperTri (addRightIdx_strictMono A.inner B.inner)
        (B.varWeight_eq_zero x) i j hji, add_zero]

private theorem edgeMatrix_combine [Fintype X]
    (A B C : GeneralNoncommABP R X)
    (ι₁ : Fin (A.inner + 2) → Fin (C.inner + 2)) (ι₂ : Fin (B.inner + 2) → Fin (C.inner + 2))
    (hc : C.constWeight = embedMat ι₁ A.constWeight + embedMat ι₂ B.constWeight)
    (hv : ∀ x, C.varWeight x = embedMat ι₁ (A.varWeight x) + embedMat ι₂ (B.varWeight x)) :
    C.edgeMatrix = embedMat ι₁ A.edgeMatrix + embedMat ι₂ B.edgeMatrix := by
  ext i j
  rw [edgeMatrix, Matrix.of_apply, edge, hc, Matrix.add_apply, embedMat_edgeMatrix A ι₁,
    embedMat_edgeMatrix B ι₂, Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, map_add]
  simp_rw [hv, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  ac_rfl

theorem polynomial_add [Fintype X] (A B : GeneralNoncommABP R X) :
    (A.add B).polynomial = A.polynomial + B.polynomial := by
  let ι₁ := addLeftIdx A.inner B.inner
  let ι₂ := addRightIdx A.inner B.inner
  have h1m := addLeftIdx_strictMono A.inner B.inner
  have h2m := addRightIdx_strictMono A.inner B.inner
  have hE₁ := embedMat_strictUpperTri h1m (edgeMatrix_eq_zero_of_le A)
  have hE₂ := embedMat_strictUpperTri h2m (edgeMatrix_eq_zero_of_le B)
  have h21 : embedMat ι₂ B.edgeMatrix * embedMat ι₁ A.edgeMatrix = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk0 : k.val = 0
    · obtain rfl : k = 0 := Fin.ext hk0
      rw [hE₂ i 0 (Fin.zero_le i), zero_mul]
    · by_cases hk1 : k.val ≤ A.inner
      · rw [embedMat_apply_of_not_mem_right B.edgeMatrix i (addRightIdx_not_mem _ _ hk0 hk1),
          zero_mul]
      · by_cases hk2 : k.val ≤ A.inner + B.inner
        · rw [embedMat_apply_of_not_mem_left A.edgeMatrix (addLeftIdx_not_mem _ _ hk1 hk2) j,
            mul_zero]
        · obtain rfl : k = Fin.last (A.inner + B.inner + 1) :=
            Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp k.isLt) (Nat.not_le.mp hk2))
          rw [hE₁ _ j (Fin.le_last j), mul_zero]
  have hpath : (A.add B).pathSum =
      (∑ r ∈ Finset.range (A.inner + B.inner + 2), (embedMat ι₁ A.edgeMatrix) ^ r) *
        (∑ r ∈ Finset.range (A.inner + B.inner + 2), (embedMat ι₂ B.edgeMatrix) ^ r) := by
    change ∑ r ∈ Finset.range (A.inner + B.inner + 2), (A.add B).edgeMatrix ^ r = _
    rw [edgeMatrix_combine A B (A.add B) ι₁ ι₂ rfl (fun _ => rfl)]
    exact strictUpperTri_geomSum_add_of_mul_eq_zero (by omega) hE₁ hE₂ h21
  have hA := geomSum_embedMat_apply_eq h1m.injective (by omega) (edgeMatrix_eq_zero_of_le A) 0
    (Fin.last (A.inner + 1))
  have hB := geomSum_embedMat_apply_eq h2m.injective (by omega) (edgeMatrix_eq_zero_of_le B) 0
    (Fin.last (B.inner + 1))
  rw [show addLeftIdx A.inner B.inner 0 = 0 from Fin.ext (by simp [addLeftIdx]),
    show addLeftIdx A.inner B.inner (Fin.last (A.inner + 1)) = Fin.last (A.inner + B.inner + 1) from
      Fin.ext (by simp [addLeftIdx])] at hA
  rw [show addRightIdx A.inner B.inner 0 = 0 from Fin.ext (by simp [addRightIdx]),
    show addRightIdx A.inner B.inner (Fin.last (B.inner + 1)) = Fin.last (A.inner + B.inner + 1)
      from Fin.ext (by simp [addRightIdx])] at hB
  change (A.add B).pathSum (0 : Fin (A.inner + B.inner + 2))
      (Fin.last (A.inner + B.inner + 1)) = _
  rw [hpath, Matrix.mul_apply,
    Finset.sum_eq_add (0 : Fin (A.inner + B.inner + 2)) (Fin.last (A.inner + B.inner + 1))]
  · rw [strictUpperTri_geomSum_diag hE₁ 0, one_mul, strictUpperTri_geomSum_diag hE₂ _, mul_one,
      hA, hB, add_comm]
    rfl
  · exact Fin.ne_of_lt Fin.last_pos
  · rintro k _ ⟨hk0, hklast⟩
    have hk0' : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
    have hklast' : k.val ≤ A.inner + B.inner :=
      Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt)
        (fun h => hklast (Fin.ext h)))
    by_cases hk1 : k.val ≤ A.inner
    · rw [geomSum_embedMat_apply_ne_of_not_mem h2m.injective _ hklast
        (Or.inl (addRightIdx_not_mem _ _ hk0' hk1)), mul_zero]
    · rw [geomSum_embedMat_apply_ne_of_not_mem h1m.injective _ (Ne.symm hk0)
        (Or.inr (addLeftIdx_not_mem _ _ hk1 hklast')), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

private def mulLeftIdx (n1 n2 : ℕ) : Fin (n1 + 2) → Fin (n1 + n2 + 1 + 2) :=
  fun u => ⟨u.val, by omega⟩

private def mulRightIdx (n1 n2 : ℕ) : Fin (n2 + 2) → Fin (n1 + n2 + 1 + 2) :=
  fun v => ⟨n1 + 1 + v.val, by omega⟩

private theorem mulLeftIdx_strictMono (n1 n2 : ℕ) : StrictMono (mulLeftIdx n1 n2) :=
  fun _ _ h => h

private theorem mulRightIdx_strictMono (n1 n2 : ℕ) : StrictMono (mulRightIdx n1 n2) :=
  fun _ _ h => Nat.add_lt_add_left h (n1 + 1)

private theorem mulLeftIdx_not_mem (n1 n2 : ℕ) {k : Fin (n1 + n2 + 1 + 2)}
    (hk : ¬ k.val ≤ n1 + 1) (u : Fin (n1 + 2)) : mulLeftIdx n1 n2 u ≠ k := by
  intro hu
  have := congrArg Fin.val hu
  dsimp only [mulLeftIdx] at this
  omega

private theorem mulRightIdx_not_mem (n1 n2 : ℕ) {k : Fin (n1 + n2 + 1 + 2)}
    (hk : k.val < n1 + 1) (v : Fin (n2 + 2)) : mulRightIdx n1 n2 v ≠ k := by
  intro hv
  have := congrArg Fin.val hv
  dsimp only [mulRightIdx] at this
  omega

/-- Series composition `A * B` of two `GeneralNoncommABP`s, identifying `A`'s sink with `B`'s
source at internal vertex `A.inner + 1`. -/
def mul (A B : GeneralNoncommABP R X) : GeneralNoncommABP R X where
  inner := A.inner + B.inner + 1
  constWeight :=
    embedMat (mulLeftIdx A.inner B.inner) A.constWeight +
      embedMat (mulRightIdx A.inner B.inner) B.constWeight
  varWeight x :=
    embedMat (mulLeftIdx A.inner B.inner) (A.varWeight x) +
      embedMat (mulRightIdx A.inner B.inner) (B.varWeight x)
  constWeight_eq_zero i j hji := by
    rw [Matrix.add_apply,
      embedMat_strictUpperTri (mulLeftIdx_strictMono A.inner B.inner)
        A.constWeight_eq_zero i j hji,
      embedMat_strictUpperTri (mulRightIdx_strictMono A.inner B.inner)
        B.constWeight_eq_zero i j hji, add_zero]
  varWeight_eq_zero x i j hji := by
    rw [Matrix.add_apply,
      embedMat_strictUpperTri (mulLeftIdx_strictMono A.inner B.inner)
        (A.varWeight_eq_zero x) i j hji,
      embedMat_strictUpperTri (mulRightIdx_strictMono A.inner B.inner)
        (B.varWeight_eq_zero x) i j hji, add_zero]

theorem polynomial_mul [Fintype X] (A B : GeneralNoncommABP R X) :
    (A.mul B).polynomial = A.polynomial * B.polynomial := by
  let ι₁ := mulLeftIdx A.inner B.inner
  let ι₂ := mulRightIdx A.inner B.inner
  have h1m := mulLeftIdx_strictMono A.inner B.inner
  have h2m := mulRightIdx_strictMono A.inner B.inner
  have hE₁ := embedMat_strictUpperTri h1m (edgeMatrix_eq_zero_of_le A)
  have hE₂ := embedMat_strictUpperTri h2m (edgeMatrix_eq_zero_of_le B)
  let p : Fin (A.inner + B.inner + 1 + 2) := ⟨A.inner + 1, by omega⟩
  have hpL : ι₁ (Fin.last (A.inner + 1)) = p := Fin.ext rfl
  have hpR : ι₂ 0 = p := Fin.ext (by simp [ι₂, mulRightIdx, p])
  have h21 : embedMat ι₂ B.edgeMatrix * embedMat ι₁ A.edgeMatrix = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.val < A.inner + 1
    · rw [embedMat_apply_of_not_mem_right B.edgeMatrix i (mulRightIdx_not_mem _ _ hk), zero_mul]
    · by_cases hkp : k.val = A.inner + 1
      · obtain rfl : k = p := Fin.ext hkp
        by_cases hj : j.val ≤ A.inner + 1
        · rw [hE₁ p j (Fin.mk_le_mk.mpr hj), mul_zero]
        · rw [embedMat_apply_of_not_mem_right A.edgeMatrix p (mulLeftIdx_not_mem _ _ hj), mul_zero]
      · rw [embedMat_apply_of_not_mem_left A.edgeMatrix (mulLeftIdx_not_mem _ _ (by omega)) j,
          mul_zero]
  have hpath : (A.mul B).pathSum =
      (∑ r ∈ Finset.range (A.inner + B.inner + 1 + 2), (embedMat ι₁ A.edgeMatrix) ^ r) *
        (∑ r ∈ Finset.range (A.inner + B.inner + 1 + 2), (embedMat ι₂ B.edgeMatrix) ^ r) := by
    change ∑ r ∈ Finset.range (A.inner + B.inner + 1 + 2), (A.mul B).edgeMatrix ^ r = _
    rw [edgeMatrix_combine A B (A.mul B) ι₁ ι₂ rfl (fun _ => rfl)]
    exact strictUpperTri_geomSum_add_of_mul_eq_zero (by omega) hE₁ hE₂ h21
  change (A.mul B).pathSum (0 : Fin (A.inner + B.inner + 1 + 2))
      (Fin.last (A.inner + B.inner + 1 + 1)) = _
  rw [hpath, Matrix.mul_apply, Finset.sum_eq_single p]
  · have hL0 : ι₁ 0 = 0 := Fin.ext rfl
    have hRlast : ι₂ (Fin.last (B.inner + 1)) = Fin.last (A.inner + B.inner + 1 + 1) :=
      Fin.ext (by simp only [ι₂, mulRightIdx, Fin.val_last]; omega)
    rw [← hL0, ← hpL, geomSum_embedMat_apply_eq h1m.injective (by omega)
        (edgeMatrix_eq_zero_of_le A),
      hpL, ← hpR, ← hRlast, geomSum_embedMat_apply_eq h2m.injective (by omega)
        (edgeMatrix_eq_zero_of_le B)]
    rfl
  · intro k _ hkp
    have hkp' : k.val ≠ A.inner + 1 := fun h => hkp (Fin.ext h)
    by_cases hk : k.val < A.inner + 1
    · rw [geomSum_embedMat_apply_ne_of_not_mem h2m.injective _
        (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by simp only [Fin.val_last]; omega)))
        (Or.inl (mulRightIdx_not_mem _ _ hk)), mul_zero]
    · rw [geomSum_embedMat_apply_ne_of_not_mem h1m.injective _
        (Fin.ne_of_lt (Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega)))
        (Or.inr (mulLeftIdx_not_mem _ _ (by omega))), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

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

private theorem coeff_generalPolynomial_one {R X : Type*} [CommSemiring R] [Fintype X]
    (A : GeneralNoncommABP R X) :
    coeff (1 : FreeMonoid X) A.polynomial = A.constClosure 0 (Fin.last (A.inner + 1)) := by
  have h := congrFun (congrFun (A.coeff_pathSum_eq_stepProd []) 0) (Fin.last (A.inner + 1))
  simpa [GeneralNoncommABP.polynomial, GeneralNoncommABP.stepProd] using h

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

private theorem eq_zero_of_coeff_ofFn {R X : Type*} [CommSemiring R] {k : ℕ}
    {f : FreeAlgebra R X} (hf : f.IsHomogeneous k)
    (hcoeff : ∀ u : Fin k → X, coeff (FreeMonoid.ofFn u) f = 0) : f = 0 :=
  FreeAlgebra.ext_coeff fun w => by
    rw [map_zero]
    by_cases hw : w.toList.length = k
    · obtain ⟨u, rfl⟩ := FreeMonoid.exists_ofFn_eq w hw
      exact hcoeff u
    · exact hf.coeff_eq_zero hw

private theorem general_polynomial_eq_zero_iff {R X : Type*} [CommRing R] [Fintype X]
    (A : GeneralNoncommABP R X) :
    A.polynomial = 0 ↔
      A.constClosure 0 (Fin.last (A.inner + 1)) = 0 ∧
        ∀ m < A.inner + 1, (A.toNoncommABP (m + 1) (Nat.succ_pos m)).polynomial = 0 := by
  constructor
  · intro hzero
    refine ⟨by rw [← coeff_generalPolynomial_one, hzero, map_zero], fun m _ =>
      FreeAlgebra.ext_coeff fun w => by
        rw [map_zero]
        by_cases hw : w.toList.length = m + 1
        · rw [A.coeff_polynomial_toNoncommABP (Nat.succ_pos m) w hw, hzero, map_zero]
        · exact (A.toNoncommABP (m + 1) (Nat.succ_pos m)).isHomogeneous_polynomial.coeff_eq_zero hw⟩
  · rintro ⟨hc0, hdeg⟩
    refine FreeAlgebra.ext_coeff fun w => ?_
    rw [map_zero]
    by_cases hw0 : w.toList.length = 0
    · have hw1 : w = 1 :=
        (FreeMonoid.ofList_toList w).symm.trans
          (congrArg FreeMonoid.ofList (List.length_eq_zero_iff.mp hw0))
      rw [hw1, coeff_generalPolynomial_one, hc0]
    · by_cases hwle : w.toList.length ≤ A.inner + 1
      · have hm : w.toList.length - 1 < A.inner + 1 := by omega
        rw [← A.coeff_polynomial_toNoncommABP (d := w.toList.length - 1 + 1)
          (Nat.succ_pos _) w (by omega), hdeg _ hm, map_zero]
      · exact coeff_generalPolynomial_eq_zero_of_gt A (by omega)

/-- **Raz–Shpilka deterministic PIT** for unlayered non-homogeneous `GeneralNoncommABP K (Fin n)`.
Checks constant-term vanishing and homogenized layered PIT across degrees `1 .. A.inner + 1`. -/
def razShpilkaGeneralIsZero [DecidableEq K] {n : ℕ}
    (A : GeneralNoncommABP K (Fin n)) : Bool :=
  decide (A.constClosure 0 (Fin.last (A.inner + 1)) = 0) &&
    (List.range (A.inner + 1)).all (fun m =>
      razShpilkaIsZero (A.toNoncommABP (m + 1) (Nat.succ_pos m)))

/-- **General non-commutative ABP PIT correctness**: `razShpilkaGeneralIsZero A = true` if and
only if `A.polynomial = 0`, over every field `[Field K] [DecidableEq K]`. -/
theorem razShpilkaGeneralIsZero_eq_true_iff [DecidableEq K] {n : ℕ}
    (A : GeneralNoncommABP K (Fin n)) :
    razShpilkaGeneralIsZero A = true ↔ A.polynomial = 0 := by
  rw [general_polynomial_eq_zero_iff]
  simp [razShpilkaGeneralIsZero, razShpilkaIsZero_eq_true_iff]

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
private def forwardWidth [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = d then 1 else (razShpilkaLayerAt A k).1.length

/-- Target vertex index in `A` for layer `m` of `forwardCompress`. -/
private def forwardTarget [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
    (m : ℕ) (j : ℕ) : ℕ :=
  if m = 0 ∨ m = d then 0 else (razShpilkaLayerAt A m).1.getD j 0

/-- Edge weight helper for `forwardCompress`. -/
private def forwardWeight [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d)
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
def forwardCompress [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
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
def minimizeNoncommABP [DecidableEq K] {n d : ℕ} (A : NoncommABP K (Fin n) d) :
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

private theorem injective_mulVecLin_coeff_of_li {n k w : ℕ}
    {f : Fin w → FreeAlgebra K (Fin n)} (hli : LinearIndependent K f)
    (hhom : ∀ l, (f l).IsHomogeneous k) :
    Function.Injective (Matrix.of fun (u : Fin k → Fin n) (l : Fin w) =>
      coeff (FreeMonoid.ofFn u) (f l)).mulVecLin := fun c₁ c₂ hc => by
  have hc0 : (Matrix.of fun (u : Fin k → Fin n) (l : Fin w) =>
      coeff (FreeMonoid.ofFn u) (f l)).mulVecLin (c₁ - c₂) = 0 := by
    rw [map_sub, hc, sub_self]
  have hzero := eq_zero_of_coeff_ofFn
    (FreeAlgebra.IsHomogeneous.sum _ _ fun l _ => FreeAlgebra.IsHomogeneous.smul _ (hhom l))
    fun u => by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, map_sum, map_smul,
        smul_eq_mul, mul_comm] using congrFun hc0 u
  funext l
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (c₁ - c₂) hzero l)

private theorem nisanMatrix_rank_eq_of_li {n d k : ℕ} {M : NoncommABP K (Fin n) d}
    (hkd : k + (d - k) = d) (hpre : LinearIndependent K (M.pre k))
    (hsuf : LinearIndependent K (M.suf k (d - k))) :
    (nisanMatrix k (d - k) M.polynomial).rank = M.width k := by
  rw [M.nisanMatrix_eq_mul k (d - k) hkd]
  exact rank_mul_eq_width_of_linearIndependent _ _
    (injective_mulVecLin_coeff_of_li hpre (M.isHomogeneous_pre k))
    (injective_mulVecLin_coeff_of_li hsuf (M.isHomogeneous_suf k (d - k)))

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

theorem minimizeNoncommABP_width_eq_rank [DecidableEq K] {n d : ℕ}
    (A : NoncommABP K (Fin n) d) (hne : A.polynomial ≠ 0) {k : ℕ} (hk : k ≤ d) :
    (minimizeNoncommABP A).width k = (nisanMatrix k (d - k) A.polynomial).rank := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [(minimizeNoncommABP A).width_zero, Nat.sub_zero,
      rank_nisanMatrix_zero_left A.isHomogeneous_polynomial hne]
  · by_cases hkd : k = d
    · subst hkd
      rw [(minimizeNoncommABP A).width_deg, Nat.sub_self,
        rank_nisanMatrix_zero_right A.isHomogeneous_polynomial hne]
    · exact minimizeNoncommABP_width_eq_rank_mid A (by omega) (Nat.pos_of_ne_zero hk0) (by omega)

theorem minimizeNoncommABP_size_le [DecidableEq K] {n d : ℕ}
    (A B : NoncommABP K (Fin n) d) (hpoly : B.polynomial = A.polynomial) :
    (minimizeNoncommABP A).size ≤ B.size := by
  refine Finset.sum_le_sum fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hk0 : k = 0
  · subst hk0
    rw [(minimizeNoncommABP A).width_zero, B.width_zero]
  · by_cases hk_d : k = d
    · subst hk_d
      rw [(minimizeNoncommABP A).width_deg, B.width_deg]
    · rw [minimizeNoncommABP_width_eq_rank_mid A (by omega) (Nat.pos_of_ne_zero hk0) (by omega),
        ← hpoly]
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

private theorem zmod_add_polyTime {f g : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p))
    (hg : ComputableInPolyTime g encIn (encZMod p)) :
    ComputableInPolyTime (fun x => f x + g x) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun q : ZMod p × ZMod p => q.1 + q.2)).comp (hf.prod hg)

private theorem zmod_sub_polyTime {f g : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p))
    (hg : ComputableInPolyTime g encIn (encZMod p)) :
    ComputableInPolyTime (fun x => f x - g x) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun q : ZMod p × ZMod p => q.1 - q.2)).comp (hf.prod hg)

private theorem zmod_mul_polyTime {f g : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p))
    (hg : ComputableInPolyTime g encIn (encZMod p)) :
    ComputableInPolyTime (fun x => f x * g x) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun q : ZMod p × ZMod p => q.1 * q.2)).comp (hf.prod hg)

private theorem zmod_neg_polyTime {f : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p)) :
    ComputableInPolyTime (fun x => -f x) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun z : ZMod p => -z)).comp hf

private theorem zmod_inv_polyTime {f : α → ZMod p}
    (hf : ComputableInPolyTime f encIn (encZMod p)) :
    ComputableInPolyTime (fun x => (f x)⁻¹) encIn (encZMod p) :=
  (ComputableInPolyTime.of_finite (fun z : ZMod p => z⁻¹)).comp hf

end ZModPolyTime

-- Post-`polytimeSimpFallback` specializations required by `fun_prop` on this file's goals:
-- 1. `polytimeSimpFallback` rewrites `List.getD` via `@[simp] List.getD_eq_getElem?_getD` to
--    `(l x)[i x]?.getD d`, which bypasses `@[fun_prop] listGetDWithInput` and otherwise forces
--    exponential Aesop search through `optionGetDWithInput` across nested `getD` conditionals
--    (`subEntryZero`/`subEntryPos` in `razShpilkaDataEquiv_polyTime`, `addMatEntry` in
--    `generalAdd_polyTime`).
-- 2. `polytimeSimpFallback` rewrites `(!stk.isEmpty) = true` to `stk = []` (`List.decidableEqNil`)
--    in `rpnDataStep_polyTime`; `ComputableInPolyTime.decide_eq'` cannot apply because
--    `GeneralNoncommABPData p` has no `DecidableEq` instance.

private theorem polytime_getElem?_getD {α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {l : α → List β} {i : α → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encB))
    (hi : ComputableInPolyTime i encIn encUnary) (d : β) :
    ComputableInPolyTime (fun x => (l x)[i x]?.getD d) encIn encB := by
  simpa only [← List.getD_eq_getElem?_getD] using ComputableInPolyTime.listGetDWithInput hl hi d

private theorem polytime_list_decide_eq_nil {α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {l : α → List β}
    (hl : ComputableInPolyTime l encIn (encList encB)) :
    ComputableInPolyTime (fun x => decide (l x = [])) encIn encBool := by
  convert (ComputableInPolyTime.listIsEmpty' encB).comp' hl using 1
  funext x
  cases l x <;> rfl

attribute [local fun_prop] zmod_add_polyTime zmod_sub_polyTime zmod_mul_polyTime
  zmod_neg_polyTime zmod_inv_polyTime polytime_getElem?_getD polytime_list_decide_eq_nil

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
      (fun q : ℕ × List (List (ZMod p)) =>
        q.2.zipIdx.foldl (basisReduceStep q.1) { basis := [], rowCoords := [] })
      encPair (encBasisState p) :=
    (ComputableInPolyTime.foldlWith_spec
      (encIn := encPair) (encP := encUnary) (encA := encProd (encList (encZMod p)) encUnary)
      (encB := encBasisState p) (encL := encList (encProd (encList (encZMod p)) encUnary))
      (par := fun q => q.1) (list := fun q => q.2.zipIdx)
      (init := fun _ => ({ basis := [], rowCoords := [] } : BasisState (ZMod p)))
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
private def NoncommABPData.transEntry {p : ℕ} [Fact p.Prime] (D : NoncommABPData p)
    (k : ℕ) (C : List (List (ZMod p))) (j a x : ℕ) : ZMod p :=
  (List.range (D.widths.getD k 0)).foldl
    (fun acc l =>
      acc + (C.getD l []).getD a 0 *
        ((((D.weights.getD k []).getD x []).getD l []).getD j 0))
    0

/-- List-level transition rows for `NoncommABPData p` at layer `k → k + 1`. -/
private def razShpilkaDataTransitionRows {p : ℕ} [Fact p.Prime] (D : NoncommABPData p)
    (k r : ℕ) (C : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range (D.widths.getD (k + 1) 0)).map fun j =>
    (List.range r).flatMap fun a =>
      (List.range D.numVars).map fun x => D.transEntry k C j a x

/-- One Raz–Shpilka layer transition step on `NoncommABPData p`. -/
private def razShpilkaDataStep {p : ℕ} [Fact p.Prime] (D : NoncommABPData p)
    (st : List ℕ × List (List (ZMod p))) (k : ℕ) : List ℕ × List (List (ZMod p)) :=
  basisReduce (st.1.length * D.numVars) (razShpilkaDataTransitionRows D k st.1.length st.2)

/-- Raz–Shpilka PIT decision procedure directly on serialized `NoncommABPData p`. -/
def razShpilkaDataIsZero {p : ℕ} [Fact p.Prime] (D : NoncommABPData p) : Bool :=
  D.checkWellFormed &&
    ((List.range D.degree).foldl (razShpilkaDataStep D) ([0], [[1]])).1.isEmpty

private theorem razShpilkaDataTransitionRows_eq {p : ℕ} [Fact p.Prime] {D : NoncommABPData p}
    (hD : D.WellFormed) {k : ℕ} (_hk : k < D.degree) (r : ℕ) (C : List (List (ZMod p))) :
    razShpilkaDataTransitionRows D k r C = razShpilkaTransitionRows D.toNoncommABP k r C := by
  dsimp only [razShpilkaDataTransitionRows, NoncommABPData.transEntry, razShpilkaTransitionRows]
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
    polytime [razShpilkaDataTransitionRows]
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
private def NoncommABPPairData.subWidthAt {p : ℕ} (P : NoncommABPPairData p) (k : ℕ) : ℕ :=
  if (k == 0) || (k == P.degree) then 1 else P.lhsWidths.getD k 0 + P.rhsWidths.getD k 0

/-- `k = 0` case of `NoncommABPPairData.subEntry`. -/
private def NoncommABPPairData.subEntryZero {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData p)
    (x i j : ℕ) : ZMod p :=
  let wA1 := P.lhsWidths.getD 1 0
  let valA := (((P.lhsWeights.getD 0 []).getD x []).getD i []).getD j 0
  if P.degree == 1 then
    valA - (((P.rhsWeights.getD 0 []).getD x []).getD 0 []).getD 0 0
  else if j < wA1 then valA
  else -(((P.rhsWeights.getD 0 []).getD x []).getD 0 []).getD (j - wA1) 0

/-- `0 < k` case of `NoncommABPPairData.subEntry`. -/
private def NoncommABPPairData.subEntryPos {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData p)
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
private def NoncommABPPairData.subEntry {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData p)
    (k x i j : ℕ) : ZMod p :=
  if k == 0 then P.subEntryZero x i j else P.subEntryPos k x i j

/-- Serialized difference ABP `P.lhs - P.rhs` for `1 ≤ P.degree`. -/
private def NoncommABPPairData.subData {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData p) :
    NoncommABPData p where
  numVars := P.numVars
  degree := P.degree
  widths := (List.range (P.degree + 1)).map P.subWidthAt
  weights := (List.range P.degree).map fun k =>
    (List.range P.numVars).map fun x =>
      (List.range (P.subWidthAt k)).map fun i =>
        (List.range (P.subWidthAt (k + 1))).map fun j => P.subEntry k x i j

/-- Deterministic polynomial-time equivalence checker on `NoncommABPPairData p`. -/
def razShpilkaDataEquiv {p : ℕ} [Fact p.Prime] (P : NoncommABPPairData p) : Bool :=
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
      dsimp only [NoncommABPPairData.subData]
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

private theorem polynomial_subData {p : ℕ} [Fact p.Prime] {P : NoncommABPPairData p}
    (hd : 1 ≤ P.degree) (hL : P.lhs.WellFormed) (hR : P.rhs.WellFormed) :
    P.subData.toNoncommABP.polynomial =
      (P.lhs.toNoncommABP.sub P.rhs.toNoncommABP hd).polynomial := by
  have hsub_wf := subData_wellFormed hd hL hR
  have hw_dat : ∀ m ≤ P.degree, P.subData.toNoncommABP.width m = P.subWidthAt m := fun m hm => by
    rw [P.subData.width_toNoncommABP_eq hsub_wf m]
    exact getD_range_map_lt _ _ (Nat.lt_succ_of_le hm)
  refine noncommABP_polynomial_eq_of_eq_on P.subData.toNoncommABP
    (P.lhs.toNoncommABP.sub P.rhs.toNoncommABP hd) (fun m hm => ?_)
    (fun k hk x l hlD hlS j hjD hjS => ?_)
  · rw [hw_dat m hm]
    change P.subWidthAt m = subWidth P.lhs.toNoncommABP P.rhs.toNoncommABP m
    dsimp only [subWidth, NoncommABPPairData.subWidthAt]
    rw [P.lhs.width_toNoncommABP_eq hL m, P.rhs.width_toNoncommABP_eq hR m]
    by_cases hm0 : m = 0 <;> by_cases hmd : m = P.degree <;>
      simp [hm0, hmd, NoncommABPPairData.lhs, NoncommABPPairData.rhs]
  · have hk' : k < P.degree := hk
    have hx' : x.val < P.numVars := x.isLt
    have hk_w : P.subData.toNoncommABP.weight k x ⟨l, hlD⟩ ⟨j, hjD⟩ = P.subEntry k x.val l j := by
      change (((P.subData.weights.getD k []).getD x.val []).getD l []).getD j 0 = _
      dsimp only [NoncommABPPairData.subData]
      rw [getD_range_map_lt _ _ hk', getD_range_map_lt _ _ hx',
        getD_range_map_lt _ _ (hw_dat k (Nat.le_of_lt hk') ▸ hlD),
        getD_range_map_lt _ _ (hw_dat (k + 1) hk' ▸ hjD)]
    rw [hk_w]
    change _ = subWeight P.lhs.toNoncommABP P.rhs.toNoncommABP hd k ⟨x.val, hx'⟩ ⟨l, hlS⟩ ⟨j, hjS⟩
    dsimp only [NoncommABPPairData.subEntry, NoncommABPPairData.subEntryZero,
      NoncommABPPairData.subEntryPos, subWeight, NoncommABPData.toNoncommABP, Matrix.of_apply]
    by_cases hk0 : k = 0
    · subst hk0
      have hl0 : l = 0 := Nat.lt_one_iff.mp
        (by simpa [NoncommABPPairData.subWidthAt, hw_dat 0 (Nat.zero_le _)] using hlD)
      subst hl0
      by_cases hd1 : P.degree = 1
      · have hj0 : j = 0 := Nat.lt_one_iff.mp
          (by simpa [NoncommABPPairData.subWidthAt, hd1, hw_dat 1 hk'] using hjD)
        subst hj0
        simp [hd1, NoncommABPPairData.lhs, NoncommABPPairData.rhs]
      · simp [beq_false_of_ne hd1, hd1, Ne.symm hd1, NoncommABPData.widthAt,
          NoncommABPPairData.lhs, NoncommABPPairData.rhs]
    · by_cases hkd : k + 1 = P.degree
      · have hj0 : j = 0 := Nat.lt_one_iff.mp
          (by rw [hw_dat (k + 1) hk'] at hjD; simpa [NoncommABPPairData.subWidthAt, hkd] using hjD)
        subst hj0
        simp [hk0, beq_false_of_ne hk0, hkd, Nat.ne_of_lt hk', NoncommABPData.widthAt,
          NoncommABPPairData.lhs, NoncommABPPairData.rhs]
      · simp [hk0, beq_false_of_ne hk0, hkd, beq_false_of_ne hkd, Nat.ne_of_lt hk',
          Nat.lt_of_le_of_ne hk' hkd, NoncommABPData.widthAt,
          NoncommABPPairData.lhs, NoncommABPPairData.rhs]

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
    simp only [beq_false_of_ne hd0, Bool.false_eq_true, ↓reduceIte,
      razShpilkaDataIsZero_eq_true_iff]
    constructor
    · rintro ⟨⟨hL, hR⟩, _, hzero⟩
      rw [polynomial_subData hd1 hL hR] at hzero
      erw [polynomial_sub, sub_eq_zero] at hzero
      exact ⟨hL, hR, hzero⟩
    · rintro ⟨hL, hR, heq⟩
      refine ⟨⟨hL, hR⟩, subData_wellFormed hd1 hL hR, ?_⟩
      rw [polynomial_subData hd1 hL hR]
      erw [polynomial_sub, sub_eq_zero]
      exact heq

private theorem razShpilkaDataEquiv_polyTime :
    ComputableInPolyTime (razShpilkaDataEquiv (p := p))
      (encNoncommABPPairData p) encBool := by
  polytime [razShpilkaDataEquiv, NoncommABPPairData.lhs, NoncommABPPairData.rhs,
    NoncommABPPairData.subData, NoncommABPPairData.subEntry, NoncommABPPairData.subEntryZero,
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
private def matZeroData (p : ℕ) [Fact p.Prime] (m : ℕ) : List (List (ZMod p)) :=
  List.replicate m (List.replicate m 0)

/-- `m × m` identity matrix over `ZMod p`. -/
private def matIdData (p : ℕ) [Fact p.Prime] (m : ℕ) : List (List (ZMod p)) :=
  (List.range m).map fun i => (List.range m).map fun j => if i == j then 1 else 0

/-- Entrywise sum of two `m × m` matrices over `ZMod p`. -/
private def matAddData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (A B : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range m).map fun i =>
    (List.range m).map fun j => (A.getD i []).getD j 0 + (B.getD i []).getD j 0

/-- Entry `(i, j)` of the `m × m` matrix product `A * B` over `ZMod p`. -/
private def matMulEntryData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (A B : List (List (ZMod p))) (i j : ℕ) : ZMod p :=
  (List.range m).foldl (fun acc k => acc + (A.getD i []).getD k 0 * (B.getD k []).getD j 0) 0

/-- `m × m` matrix product `A * B` over `ZMod p`. -/
private def matMulData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (A B : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range m).map fun i => (List.range m).map fun j => matMulEntryData p m A B i j

/-- One Horner iteration `T ↦ I + C * T` for computing the nilpotent closure `∑ r < m, C^r`. -/
private def constClosureStep (p : ℕ) [Fact p.Prime] (m : ℕ)
    (C T : List (List (ZMod p))) (_k : ℕ) : List (List (ZMod p)) :=
  matAddData p m (matIdData p m) (matMulData p m C T)

/-- Concrete nilpotent closure `∑ r < m, C ^ r` for an `m × m` matrix `C` over `ZMod p`. -/
private def constClosureData (p : ℕ) [Fact p.Prime] (m : ℕ)
    (C : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range m).foldl (constClosureStep p m C) (matZeroData p m)

/-- Transition matrix at layer `k` for variable `x` in the degree-`d` homogenization of a
general ABP with precomputed `stepM = T * V_x` and `lastM = T * V_x * T`. -/
private def generalLayerDataMat (p : ℕ) [Fact p.Prime] (inner d k : ℕ)
    (stepM lastM : List (List (ZMod p))) : List (List (ZMod p)) :=
  if d == 1 then
    [[(lastM.getD 0 []).getD (inner + 1) 0]]
  else if k == 0 then
    [(List.range inner).map fun j => (stepM.getD 0 []).getD (j + 1) 0]
  else if k + 1 == d then
    (List.range inner).map fun i => [(lastM.getD (i + 1) []).getD (inner + 1) 0]
  else
    (List.range inner).map fun i =>
      (List.range inner).map fun j => (stepM.getD (i + 1) []).getD (j + 1) 0

/-- Concrete degree-`d` layered homogenization (`1 ≤ d`) from precomputed `stepMats` and
`lastMats`. -/
private def generalToLayeredData (p : ℕ) [Fact p.Prime] (n inner d : ℕ)
    (stepMats lastMats : List (List (List (ZMod p)))) : NoncommABPData p where
  numVars := n
  degree := d
  widths := (List.range (d + 1)).map fun k => if (k == 0) || (k == d) then 1 else inner
  weights := (List.range d).map fun k =>
    (List.range n).map fun x =>
      generalLayerDataMat p inner d k (stepMats.getD x []) (lastMats.getD x [])

/-- **Native polynomial-time Raz–Shpilka PIT for general non-commutative ABPs** over
`ZMod p`: checks strict upper triangularity, zero constant term via the nilpotent closure
`T = ∑ r < N, C ^ r`, and layered Raz–Shpilka PIT for every positive degree `1 ≤ d ≤ inner + 1`. -/
def razShpilkaGeneralDataIsZero {p : ℕ} [Fact p.Prime]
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
  dsimp only [matAddData]
  refine ⟨by simp, fun r hr => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
  simp

private theorem matAddData_entry {m : ℕ} (A B : List (List (ZMod p)))
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    ((matAddData p m A B).getD i []).getD j 0 =
      (A.getD i []).getD j 0 + (B.getD i []).getD j 0 := by
  dsimp only [matAddData]
  rw [getD_range_map_lt _ _ hi, getD_range_map_lt _ _ hj]

private theorem matIdData_entry {m i j : ℕ} (hi : i < m) (hj : j < m) :
    ((matIdData p m).getD i []).getD j 0 = if i = j then 1 else 0 := by
  dsimp only [matIdData]
  rw [getD_range_map_lt _ _ hi, getD_range_map_lt _ _ hj]
  simp

private theorem matMulData_entry {m : ℕ} (A B : List (List (ZMod p)))
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    ((matMulData p m A B).getD i []).getD j 0 =
      ∑ k : Fin m, (A.getD i []).getD k.val 0 * (B.getD k.val []).getD j 0 := by
  dsimp only [matMulData, matMulEntryData]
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
    dsimp only [generalToLayeredData] at hk ⊢
    rw [getD_range_map_lt _ _ hk]
    refine ⟨by simp, fun M hM => ?_⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hM
    rw [getD_range_map_lt _ _ (by omega : k < d + 1),
      getD_range_map_lt _ _ (by omega : k + 1 < d + 1)]
    dsimp only [generalLayerDataMat]
    by_cases hd1 : d = 1
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [hd1]
    · have hbd1 : (d == 1) = false := beq_false_of_ne hd1
      by_cases hk0 : k = 0
      · subst hk0
        simp [hbd1, beq_false_of_ne (by omega : 0 ≠ d), beq_false_of_ne (Ne.symm hd1)]
      · have hbk0 : (k == 0) = false := beq_false_of_ne hk0
        have hkd : (k == d) = false := beq_false_of_ne (by omega)
        by_cases hk1d : k + 1 = d
        · simp [hbd1, hbk0, hkd, hk1d]
        · simp [hbd1, hbk0, hkd, beq_false_of_ne hk1d]

private theorem generalToLayeredData_width_eq (G : GeneralNoncommABPData p)
    (stepMats lastMats : List (List (List (ZMod p)))) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (hk : k ≤ d) :
    (generalToLayeredData p G.numVars G.inner d stepMats lastMats).toNoncommABP.width k =
      (G.toGeneralNoncommABP.toNoncommABP d hd).width k := by
  set D := generalToLayeredData p G.numVars G.inner d stepMats lastMats
  rw [D.width_toNoncommABP_eq (generalToLayeredData_wellFormed _ _ hd _ _) k]
  dsimp only [D, generalToLayeredData]
  rw [getD_range_map_lt _ _ (by omega : k < d + 1)]
  match d, hd with
  | 1, _ => rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
  | m + 2, _ =>
    by_cases h0 : k = 0
    · subst h0; rfl
    · by_cases hm : k = m + 2
      · subst hm; simp [GeneralNoncommABP.toNoncommABP]
      · simp [GeneralNoncommABP.toNoncommABP, GeneralNoncommABPData.toGeneralNoncommABP,
          h0, hm, beq_false_of_ne h0, beq_false_of_ne hm]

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
  dsimp only [D, generalToLayeredData]
  rw [getD_range_map_lt _ _ hk, getD_range_map_lt _ _ x.isLt]
  have hbd1 : (m + 2 == 1) = false := beq_false_of_ne (by omega)
  by_cases hk0 : k = 0
  · subst hk0
    have hi0 : i = 0 := Nat.lt_one_iff.mp (by simpa [GeneralNoncommABP.toNoncommABP] using hiA)
    subst hi0
    have hjlt : j < G.inner := by
      simpa [GeneralNoncommABP.toNoncommABP, GeneralNoncommABPData.toGeneralNoncommABP] using hjA
    dsimp only [generalLayerDataMat, GeneralNoncommABP.toNoncommABP]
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
      dsimp only [generalLayerDataMat, GeneralNoncommABP.toNoncommABP]
      simp only [hbd1, hbk0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hk0,
        ↓reduceDIte, Matrix.of_apply]
      rw [getD_range_map_lt _ _ hilt, List.getD_cons_zero]
      exact (lastMats_apply hG x ⟨i + 1, by omega⟩ (Fin.last (G.inner + 1))).trans
        (congrArg₂ _ (Fin.ext (by simp [GeneralNoncommABP.midIdx])) rfl)
    · have hbk1d : (k + 1 == m + 2) = false := beq_false_of_ne (by omega)
      have hjlt : j < G.inner := by
        simpa [GeneralNoncommABP.toNoncommABP, GeneralNoncommABPData.toGeneralNoncommABP,
          hkm] using hjA
      dsimp only [generalLayerDataMat, GeneralNoncommABP.toNoncommABP]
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
  refine noncommABP_polynomial_eq_of_eq_on D.toNoncommABP (G.toGeneralNoncommABP.toNoncommABP d hd)
    (generalToLayeredData_width_eq G stepMats lastMats hd) ?_
  obtain rfl | ⟨m, rfl⟩ : d = 1 ∨ ∃ m, d = m + 2 :=
    (eq_or_lt_of_le hd).elim (fun h => Or.inl h.symm) (fun _ => Or.inr ⟨d - 2, by omega⟩)
  · intro k hk x i _ hiA j _ hjA
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hiA
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hjA
    have hx' : x.val < G.numVars := x.isLt
    change (((D.weights.getD 0 []).getD x.val []).getD 0 []).getD 0 0 = _
    dsimp only [D, generalToLayeredData, generalLayerDataMat, GeneralNoncommABP.toNoncommABP]
    rw [getD_range_map_lt _ _ Nat.zero_lt_one, getD_range_map_lt _ _ hx']
    simp only [beq_self_eq_true, ↓reduceIte]
    exact lastMats_apply hG ⟨x.val, hx'⟩ 0 (Fin.last (G.inner + 1))
  · exact generalToLayeredData_weight_eq_ge_two hG m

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
  polytime [matMulData]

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
    polytime [constClosureStep, matAddData, matIdData]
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
  polytime [generalToLayeredData, generalLayerDataMat]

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

/-- Negate row `0` of an `m × m` strictly upper-triangular matrix over `ZMod p`. -/
private def negMat (p : ℕ) [Fact p.Prime] (m : ℕ)
    (M : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range m).map fun i => (List.range m).map fun j =>
    if i < j then
      if i == 0 then -((M.getD 0 []).getD j 0) else (M.getD i []).getD j 0
    else 0

/-- Negate a `GeneralNoncommABPData p` by scaling row `0` by `-1`. -/
private def GeneralNoncommABPData.neg (p : ℕ) [Fact p.Prime]
    (G : GeneralNoncommABPData p) : GeneralNoncommABPData p where
  numVars := G.numVars
  inner := G.inner
  constRows := negMat p (G.inner + 2) G.constRows
  varMats := (List.range G.numVars).map fun x => negMat p (G.inner + 2) (G.varMats.getD x [])

/-- Entry `(i, j)` of the direct-sum matrix for `GeneralNoncommABP.add`. -/
private def addMatEntry (p : ℕ) [Fact p.Prime] (n1 n2 : ℕ)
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

/-- Concrete direct-sum `(n1 + n2 + 2) × (n1 + n2 + 2)` matrix for `GeneralNoncommABP.add`. -/
private def addMat (p : ℕ) [Fact p.Prime] (n1 n2 : ℕ)
    (M₁ M₂ : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range (n1 + n2 + 2)).map fun i =>
    (List.range (n1 + n2 + 2)).map fun j => addMatEntry p n1 n2 M₁ M₂ i j

/-- Concrete direct-sum addition `A + B` of two `GeneralNoncommABPData p` values. -/
private def GeneralNoncommABPData.add (p : ℕ) [Fact p.Prime]
    (A B : GeneralNoncommABPData p) : GeneralNoncommABPData p where
  numVars := A.numVars
  inner := A.inner + B.inner
  constRows := addMat p A.inner B.inner A.constRows B.constRows
  varMats := (List.range A.numVars).map fun x =>
    addMat p A.inner B.inner (A.varMats.getD x []) (B.varMats.getD x [])

/-- Concrete difference ABP `P.lhs + (-P.rhs)` for equivalence checking. -/
private def GeneralNoncommABPPairData.subData (p : ℕ) [Fact p.Prime]
    (P : GeneralNoncommABPPairData p) : GeneralNoncommABPData p :=
  GeneralNoncommABPData.add p P.lhs (GeneralNoncommABPData.neg p P.rhs)

/-- **Native polynomial-time Raz–Shpilka equivalence test for general non-commutative ABPs**
over `ZMod p`. -/
def razShpilkaGeneralDataEquiv {p : ℕ} [Fact p.Prime]
    (P : GeneralNoncommABPPairData p) : Bool :=
  P.lhs.checkWellFormed && P.rhs.checkWellFormed &&
    razShpilkaGeneralDataIsZero (P.subData p)

private theorem upperTriMat_of_ite_lt (m : ℕ) (f : ℕ → ℕ → ZMod p)
    (hf : ∀ i j, i < m → j ≤ i → f i j = 0) :
    ZModUpperTriMat p m ((List.range m).map fun i => (List.range m).map fun j => f i j) := by
  refine ⟨by simp, fun r hr => ?_, fun i j hi hji => ?_⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    simp
  · rw [getD_range_map_lt _ _ hi, getD_range_map_lt _ _ (by omega : j < m)]
    exact hf i j hi hji

omit [Fact p.Prime] in
private theorem wellFormed_of_upperTri {n inner : ℕ} {c : List (List (ZMod p))}
    {v : ℕ → List (List (ZMod p))} (hc : ZModUpperTriMat p (inner + 2) c)
    (hv : ∀ x, ZModUpperTriMat p (inner + 2) (v x)) :
    (GeneralNoncommABPData.mk n inner c ((List.range n).map v)).WellFormed :=
  ⟨hc, by simp, fun _ hM => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hM
    exact hv x⟩

private theorem negMat_upperTri (m : ℕ) (M : List (List (ZMod p))) :
    ZModUpperTriMat p m (negMat p m M) :=
  upperTriMat_of_ite_lt m _ fun _ _ _ hji => by simp [not_lt.mpr hji]

private theorem neg_wellFormed (G : GeneralNoncommABPData p) :
    (GeneralNoncommABPData.neg p G).WellFormed :=
  wellFormed_of_upperTri (negMat_upperTri _ _) fun _ => negMat_upperTri _ _

private theorem addMat_upperTri (n1 n2 : ℕ) (M₁ M₂ : List (List (ZMod p))) :
    ZModUpperTriMat p (n1 + n2 + 2) (addMat p n1 n2 M₁ M₂) :=
  upperTriMat_of_ite_lt (n1 + n2 + 2) _ fun _ _ _ hji => by simp [addMatEntry, not_lt.mpr hji]

private theorem add_wellFormed (A B : GeneralNoncommABPData p) :
    (GeneralNoncommABPData.add p A B).WellFormed :=
  wellFormed_of_upperTri (addMat_upperTri _ _ _ _) fun _ => addMat_upperTri _ _ _ _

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
    (if i.val < j.val then ((negMat p (m + 2) M).getD i.val []).getD j.val 0 else 0) =
      if i = 0 then (-1 : ZMod p) * (if i.val < j.val then (M.getD i.val []).getD j.val 0 else 0)
      else if i.val < j.val then (M.getD i.val []).getD j.val 0 else 0 := by
  by_cases hij : i.val < j.val
  · dsimp only [negMat]
    rw [getD_range_map_lt _ _ i.isLt, getD_range_map_lt _ _ j.isLt]
    by_cases hi0 : i = 0
    · subst hi0
      have hjpos : 0 < j.val := hij
      simp only [Fin.val_zero, hjpos, beq_self_eq_true, ↓reduceIte, neg_one_mul]
    · have hi0v : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      simp only [hij, hi0, beq_false_of_ne hi0v, Bool.false_eq_true, ↓reduceIte]
  · simp only [hij, ↓reduceIte, mul_zero, ite_self]

private theorem toGeneralNoncommABP_neg {G : GeneralNoncommABPData p} (_hG : G.WellFormed) :
    (GeneralNoncommABPData.neg p G).toGeneralNoncommABP =
      G.toGeneralNoncommABP.smul (-1 : ZMod p) := by
  refine generalABP_eq_of_fields_eq rfl (fun i j => negMat_entry_eq G.constRows i j)
    (fun x i j => ?_)
  have hx' : x.val < G.numVars := x.isLt
  dsimp only [GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABPData.neg,
    GeneralNoncommABP.smul]
  erw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
  rw [getD_range_map_lt _ _ hx']
  exact negMat_entry_eq (m := G.inner) (G.varMats.getD x.val []) ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩

open GeneralNoncommABP in
private theorem addMat_entry_eq {n1 n2 : ℕ}
    {M₁ M₂ : List (List (ZMod p))} {W₁ : Matrix (Fin (n1 + 2)) (Fin (n1 + 2)) (ZMod p)}
    {W₂ : Matrix (Fin (n2 + 2)) (Fin (n2 + 2)) (ZMod p)}
    (h1 : ∀ i j : Fin (n1 + 2), W₁ i j = (M₁.getD i.val []).getD j.val 0)
    (h2 : ∀ i j : Fin (n2 + 2), W₂ i j = (M₂.getD i.val []).getD j.val 0)
    (h1tri : ∀ i j : Fin (n1 + 2), j ≤ i → W₁ i j = 0)
    (h2tri : ∀ i j : Fin (n2 + 2), j ≤ i → W₂ i j = 0)
    (i j : Fin (n1 + n2 + 2)) :
    (if i.val < j.val then ((addMat p n1 n2 M₁ M₂).getD i.val []).getD j.val 0 else 0) =
      (embedMat (addLeftIdx n1 n2) W₁ + embedMat (addRightIdx n1 n2) W₂) i j := by
  have h1m := addLeftIdx_strictMono n1 n2
  have h2m := addRightIdx_strictMono n1 n2
  rw [Matrix.add_apply]
  by_cases hij : i.val < j.val
  · dsimp only [addMat]
    rw [getD_range_map_lt _ _ i.isLt, getD_range_map_lt _ _ j.isLt]
    simp only [addMatEntry, hij, ↓reduceIte, beq_iff_eq, Nat.lt_succ_iff]
    have hjlt := j.isLt
    have hL : ∀ (k : Fin (n1 + n2 + 2)) (_ : k.val ≤ n1),
        addLeftIdx n1 n2 ⟨k.val, by omega⟩ = k := fun _ hk => Fin.ext (by simp [addLeftIdx, hk])
    have hR : ∀ (k : Fin (n1 + n2 + 2)) (_ : ¬ k.val ≤ n1) (_ : k.val ≤ n1 + n2),
        addRightIdx n1 n2 ⟨k.val - n1, by omega⟩ = k := fun k hk1 hk2 => Fin.ext (by
          simp only [addRightIdx, show k.val - n1 ≠ 0 by omega, show k.val - n1 ≤ n2 by omega,
            ↓reduceIte]
          omega)
    have hLl : ¬ j.val ≤ n1 + n2 → addLeftIdx n1 n2 (Fin.last (n1 + 1)) = j :=
      fun hj => Fin.ext (by simp [addLeftIdx]; omega)
    have hRl : ¬ j.val ≤ n1 + n2 → addRightIdx n1 n2 (Fin.last (n2 + 1)) = j :=
      fun hj => Fin.ext (by simp [addRightIdx]; omega)
    have hR0 : i.val = 0 → addRightIdx n1 n2 0 = i :=
      fun hi => Fin.ext (by simp [addRightIdx, hi])
    have hW1 : ∀ {u v : Fin (n1 + 2)} {a b}, addLeftIdx n1 n2 u = a → addLeftIdx n1 n2 v = b →
        embedMat (addLeftIdx n1 n2) W₁ a b = (M₁.getD u.val []).getD v.val 0 := fun ha hb => by
      rw [← ha, ← hb, embedMat_apply_eq h1m.injective, h1]
    have hW2 : ∀ {u v : Fin (n2 + 2)} {a b}, addRightIdx n1 n2 u = a → addRightIdx n1 n2 v = b →
        embedMat (addRightIdx n1 n2) W₂ a b = (M₂.getD u.val []).getD v.val 0 := fun ha hb => by
      rw [← ha, ← hb, embedMat_apply_eq h2m.injective, h2]
    split_ifs with hi0 hj1 hj2 hi1 hj1' hj2' hi2 hj1'' hj2''
    · rw [hW1 (hL i (by omega)) (hL j hj1),
        embedMat_apply_of_not_mem_right W₂ _ (addRightIdx_not_mem n1 n2 (by omega) hj1),
        add_zero, hi0]
    · rw [embedMat_apply_of_not_mem_right W₁ _ (addLeftIdx_not_mem n1 n2 hj1 hj2), zero_add,
        hW2 (hR0 hi0) (hR j hj1 hj2)]
      rfl
    · rw [hW1 (hL i (by omega)) (hLl hj2), hW2 (hR0 hi0) (hRl hj2)]
      simp [hi0]
    · rw [hW1 (hL i hi1) (hL j hj1'),
        embedMat_apply_of_not_mem_left W₂ (addRightIdx_not_mem n1 n2 hi0 hi1), add_zero]
    · rw [embedMat_apply_of_not_mem_right W₁ _ (addLeftIdx_not_mem n1 n2 hj1' hj2'),
        embedMat_apply_of_not_mem_left W₂ (addRightIdx_not_mem n1 n2 hi0 hi1), add_zero]
    · rw [hW1 (hL i hi1) (hLl hj2'),
        embedMat_apply_of_not_mem_left W₂ (addRightIdx_not_mem n1 n2 hi0 hi1), add_zero]
      rfl
    · omega
    · rw [embedMat_apply_of_not_mem_left W₁ (addLeftIdx_not_mem n1 n2 hi1 hi2), zero_add,
        hW2 (hR i hi1 hi2) (hR j hj1'' hj2'')]
    · rw [embedMat_apply_of_not_mem_left W₁ (addLeftIdx_not_mem n1 n2 hi1 hi2), zero_add,
        hW2 (hR i hi1 hi2) (hRl hj2'')]
      rfl
    · omega
  · simp only [hij, ↓reduceIte]
    have hji : j ≤ i := Fin.mk_le_mk.mpr (Nat.not_lt.mp hij)
    rw [embedMat_strictUpperTri h1m h1tri i j hji,
      embedMat_strictUpperTri h2m h2tri i j hji, add_zero]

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
  polytime [GeneralNoncommABPData.add, addMat, addMatEntry]

private theorem razShpilkaGeneralDataEquiv_polyTime :
    ComputableInPolyTime (razShpilkaGeneralDataEquiv (p := p))
      (encGeneralNoncommABPPairData p) encBool := by
  polytime [razShpilkaGeneralDataEquiv, GeneralNoncommABPPairData.subData,
    GeneralNoncommABPPairData.lhs, GeneralNoncommABPPairData.rhs,
    GeneralNoncommABPData.neg, negMat]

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
private abbrev encFormulaRPNInput (p : ℕ) :
    (ℕ × List (NoncommFormulaToken p)) ↪ List Bool :=
  encProd encUnary (encNoncommFormulaRPN p)

/-- Framed encoding of a pair of RPN formula token lists over `ZMod p` (`encUnary` token `ℕ`
fields; `encZMod p` binary scalars). -/
private abbrev encFormulaRPNPair (p : ℕ) :
    (List (NoncommFormulaToken p) × List (NoncommFormulaToken p)) ↪ List Bool :=
  encProd (encNoncommFormulaRPN p) (encNoncommFormulaRPN p)

/-- Framed encoding of a unary variable bound paired with two RPN formula token lists (`encUnary`
structural `ℕ` fields; `encZMod p` binary scalars). -/
private abbrev encFormulaPairRPNInput (p : ℕ) :
    (ℕ × (List (NoncommFormulaToken p) × List (NoncommFormulaToken p))) ↪ List Bool :=
  encProd encUnary (encFormulaRPNPair p)

/-- Framed encoding of a stack of `GeneralNoncommABPData p` values (`encUnary` structural `ℕ`
fields; `encZMod p` binary scalars). -/
private abbrev encABPList (p : ℕ) : List (GeneralNoncommABPData p) ↪ List Bool :=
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
private def GeneralNoncommABPData.ofConst (p : ℕ) [Fact p.Prime] (n : ℕ) (c : ZMod p) :
    GeneralNoncommABPData p where
  numVars := n
  inner := 0
  constRows := [[(0 : ZMod p), c], [(0 : ZMod p), (0 : ZMod p)]]
  varMats := List.replicate n [[(0 : ZMod p), (0 : ZMod p)], [(0 : ZMod p), (0 : ZMod p)]]

/-- Two-vertex data ABP representing variable `v` (or `0` when `v ≥ n`). -/
private def GeneralNoncommABPData.ofVar (p : ℕ) [Fact p.Prime] (n v : ℕ) :
    GeneralNoncommABPData p where
  numVars := n
  inner := 0
  constRows := [[(0 : ZMod p), (0 : ZMod p)], [(0 : ZMod p), (0 : ZMod p)]]
  varMats := (List.range n).map fun x =>
    if x == v then [[(0 : ZMod p), (1 : ZMod p)], [(0 : ZMod p), (0 : ZMod p)]]
    else [[(0 : ZMod p), (0 : ZMod p)], [(0 : ZMod p), (0 : ZMod p)]]

/-- Entry `(i, j)` of the series-composition matrix for `GeneralNoncommABP.mul`. -/
private def mulMatEntry (p : ℕ) [Fact p.Prime] (n1 : ℕ)
    (M₁ M₂ : List (List (ZMod p))) (i j : ℕ) : ZMod p :=
  if i < j then
    if i < n1 + 2 then
      if j < n1 + 2 then (M₁.getD i []).getD j 0
      else if i == n1 + 1 then (M₂.getD 0 []).getD (j - (n1 + 1)) 0
      else 0
    else (M₂.getD (i - (n1 + 1)) []).getD (j - (n1 + 1)) 0
  else 0

/-- Series-composition matrix of size `n1 + n2 + 3` combining `M₁` and `M₂`. -/
private def mulMat (p : ℕ) [Fact p.Prime] (n1 n2 : ℕ)
    (M₁ M₂ : List (List (ZMod p))) : List (List (ZMod p)) :=
  (List.range (n1 + n2 + 3)).map fun i =>
    (List.range (n1 + n2 + 3)).map fun j => mulMatEntry p n1 M₁ M₂ i j

/-- Series multiplication of two `GeneralNoncommABPData p` values. -/
private def GeneralNoncommABPData.mul (p : ℕ) [Fact p.Prime]
    (A B : GeneralNoncommABPData p) : GeneralNoncommABPData p where
  numVars := A.numVars
  inner := A.inner + B.inner + 1
  constRows := mulMat p A.inner B.inner A.constRows B.constRows
  varMats := (List.range A.numVars).map fun x =>
    mulMat p A.inner B.inner (A.varMats.getD x []) (B.varMats.getD x [])

/-- One RPN stack-machine step constructing `GeneralNoncommABPData p` over `n` variables. -/
private def rpnDataStep (p : ℕ) [Fact p.Prime] (n : ℕ)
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
private def evalRPN (p : ℕ) [Fact p.Prime] (n : ℕ)
    (toks : List (NoncommFormulaToken p)) : List (GeneralNoncommABPData p) :=
  toks.foldl (rpnDataStep p n) []

/-- Polynomial-time decider for `NoncommFormulaPIT` on RPN token streams. -/
def razShpilkaFormulaDataIsZero {p : ℕ} [Fact p.Prime]
    (x : ℕ × List (NoncommFormulaToken p)) : Bool :=
  let dummy := GeneralNoncommABPData.ofConst p x.1 0
  razShpilkaGeneralDataIsZero ((evalRPN p x.1 x.2).headD dummy)

/-- Polynomial-time decider for `NoncommFormulaEquiv` on RPN token-stream pairs. -/
def razShpilkaFormulaDataEquiv {p : ℕ} [Fact p.Prime] :
    ℕ × (List (NoncommFormulaToken p) × List (NoncommFormulaToken p)) → Bool
  | (n, (toks₁, toks₂)) =>
    let dummy := GeneralNoncommABPData.ofConst p n 0
    let G₁ := (evalRPN p n toks₁).headD dummy
    let G₂ := (evalRPN p n toks₂).headD dummy
    razShpilkaGeneralDataEquiv
      ⟨n, G₁.inner, G₁.constRows, G₁.varMats, G₂.inner, G₂.constRows, G₂.varMats⟩

section FormulaCorrectness

variable {p : ℕ} [Fact p.Prime]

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

private theorem ofConst_wellFormed (n : ℕ) (c : ZMod p) :
    (GeneralNoncommABPData.ofConst p n c).WellFormed :=
  ⟨mat2_upperTri rfl rfl rfl, by simp [GeneralNoncommABPData.ofConst], fun _ hM => by
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hM
    exact mat2_upperTri rfl rfl rfl⟩

private theorem ofVar_wellFormed (n v : ℕ) :
    (GeneralNoncommABPData.ofVar p n v).WellFormed :=
  wellFormed_of_upperTri (mat2_upperTri rfl rfl rfl) fun _ => by
    split_ifs <;> exact mat2_upperTri rfl rfl rfl

private theorem mulMat_upperTri (n1 n2 : ℕ) (M₁ M₂ : List (List (ZMod p))) :
    ZModUpperTriMat p (n1 + n2 + 1 + 2) (mulMat p n1 n2 M₁ M₂) :=
  upperTriMat_of_ite_lt (n1 + n2 + 3) _ fun _ _ _ hji => by simp [mulMatEntry, not_lt.mpr hji]

private theorem mul_wellFormed (A B : GeneralNoncommABPData p) :
    (GeneralNoncommABPData.mul p A B).WellFormed :=
  wellFormed_of_upperTri (mulMat_upperTri _ _ _ _) fun _ => mulMat_upperTri _ _ _ _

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

open GeneralNoncommABP in
private theorem mulMat_entry_eq {n1 n2 : ℕ}
    {M₁ M₂ : List (List (ZMod p))} {W₁ : Matrix (Fin (n1 + 2)) (Fin (n1 + 2)) (ZMod p)}
    {W₂ : Matrix (Fin (n2 + 2)) (Fin (n2 + 2)) (ZMod p)}
    (h1 : ∀ i j : Fin (n1 + 2), W₁ i j = (M₁.getD i.val []).getD j.val 0)
    (h2 : ∀ i j : Fin (n2 + 2), W₂ i j = (M₂.getD i.val []).getD j.val 0)
    (h1tri : ∀ i j : Fin (n1 + 2), j ≤ i → W₁ i j = 0)
    (h2tri : ∀ i j : Fin (n2 + 2), j ≤ i → W₂ i j = 0)
    (i j : Fin (n1 + n2 + 1 + 2)) :
    (if i.val < j.val then ((mulMat p n1 n2 M₁ M₂).getD i.val []).getD j.val 0 else 0) =
      (embedMat (mulLeftIdx n1 n2) W₁ + embedMat (mulRightIdx n1 n2) W₂) i j := by
  have h1m := mulLeftIdx_strictMono n1 n2
  have h2m := mulRightIdx_strictMono n1 n2
  rw [Matrix.add_apply]
  by_cases hij : i.val < j.val
  · simp only [hij, ↓reduceIte]
    dsimp only [mulMat]
    rw [getD_range_map_lt _ _ (by omega : i.val < n1 + n2 + 3),
      getD_range_map_lt _ _ (by omega : j.val < n1 + n2 + 3)]
    dsimp only [mulMatEntry]
    simp only [hij, ↓reduceIte, beq_iff_eq, Nat.lt_succ_iff]
    have hL : ∀ (k : Fin (n1 + n2 + 1 + 2)) (_ : k.val ≤ n1 + 1),
        mulLeftIdx n1 n2 ⟨k.val, by omega⟩ = k := fun _ _ => Fin.ext rfl
    have hR : ∀ (k : Fin (n1 + n2 + 1 + 2)) (_ : n1 + 1 ≤ k.val),
        mulRightIdx n1 n2 ⟨k.val - (n1 + 1), by
          have := k.isLt
          omega⟩ = k :=
      fun k hk => Fin.ext (by simp only [mulRightIdx]; omega)
    have hW1 : ∀ {u v : Fin (n1 + 2)} {a b}, mulLeftIdx n1 n2 u = a → mulLeftIdx n1 n2 v = b →
        embedMat (mulLeftIdx n1 n2) W₁ a b = (M₁.getD u.val []).getD v.val 0 := fun ha hb => by
      rw [← ha, ← hb, embedMat_apply_eq h1m.injective, h1]
    have hW2 : ∀ {u v : Fin (n2 + 2)} {a b}, mulRightIdx n1 n2 u = a → mulRightIdx n1 n2 v = b →
        embedMat (mulRightIdx n1 n2) W₂ a b = (M₂.getD u.val []).getD v.val 0 := fun ha hb => by
      rw [← ha, ← hb, embedMat_apply_eq h2m.injective, h2]
    split_ifs with hi hj hip
    · rw [hW1 (hL i hi) (hL j hj),
        embedMat_apply_of_not_mem_left W₂ (mulRightIdx_not_mem n1 n2 (by omega)), add_zero]
    · have hiR : mulRightIdx n1 n2 0 = i := Fin.ext (by simp [mulRightIdx, hip])
      rw [embedMat_apply_of_not_mem_right W₁ _ (mulLeftIdx_not_mem n1 n2 hj), zero_add,
        hW2 hiR (hR j (by omega))]
      simp
    · rw [embedMat_apply_of_not_mem_right W₁ _ (mulLeftIdx_not_mem n1 n2 hj),
        embedMat_apply_of_not_mem_left W₂ (mulRightIdx_not_mem n1 n2 (by omega)), add_zero]
    · rw [embedMat_apply_of_not_mem_left W₁ (mulLeftIdx_not_mem n1 n2 hi), zero_add,
        hW2 (hR i (by omega)) (hR j (by omega))]
  · simp only [hij, ↓reduceIte]
    have hji : j ≤ i := Fin.mk_le_mk.mpr (Nat.not_lt.mp hij)
    rw [embedMat_strictUpperTri h1m h1tri i j hji,
      embedMat_strictUpperTri h2m h2tri i j hji, add_zero]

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
      G.WellFormed ∧ G.toGeneralNoncommABP.polynomial = f.noncommPolynomial := by
  induction f generalizing stk with
  | input x =>
    refine ⟨(GeneralNoncommABPData.ofVar p n x.val).inner,
      (GeneralNoncommABPData.ofVar p n x.val).constRows,
      (GeneralNoncommABPData.ofVar p n x.val).varMats, rfl, ofVar_wellFormed n x.val, ?_⟩
    erw [toGeneralNoncommABP_ofVar_eq n x, GeneralNoncommABP.polynomial_ofVar,
      Cslib.Circuits.Formula.noncommPolynomial_input]
  | gate op args ih =>
    cases op with
    | const c =>
      rw [← show Fin.elim0 = args from funext fun k => Fin.elim0 k]
      refine ⟨(GeneralNoncommABPData.ofConst p n c).inner,
        (GeneralNoncommABPData.ofConst p n c).constRows,
        (GeneralNoncommABPData.ofConst p n c).varMats, rfl, ofConst_wellFormed n c, ?_⟩
      erw [toGeneralNoncommABP_ofConst_eq n c, GeneralNoncommABP.polynomial_ofConst,
        Cslib.Circuits.Formula.noncommPolynomial_const]
    | add =>
      obtain ⟨i1, c1, v1, h1, hok1, hp1⟩ := ih 0 stk
      obtain ⟨i2, c2, v2, h2, hok2, hp2⟩ := ih 1 (GeneralNoncommABPData.mk n i1 c1 v1 :: stk)
      refine ⟨_, _, _, ?_,
        add_wellFormed (GeneralNoncommABPData.mk n i1 c1 v1) (GeneralNoncommABPData.mk n i2 c2 v2),
        ?_⟩
      · simp only [Cslib.Circuits.Formula.toRPN, List.foldl_append, h1, h2]
        rfl
      · erw [toGeneralNoncommABP_add_eq n i1 i2 c1 c2 v1 v2 hok1 hok2,
          GeneralNoncommABP.polynomial_add, hp1, hp2,
          ← Cslib.Circuits.Formula.noncommPolynomial_add]
    | mul =>
      obtain ⟨i1, c1, v1, h1, hok1, hp1⟩ := ih 0 stk
      obtain ⟨i2, c2, v2, h2, hok2, hp2⟩ := ih 1 (GeneralNoncommABPData.mk n i1 c1 v1 :: stk)
      refine ⟨_, _, _, ?_,
        mul_wellFormed (GeneralNoncommABPData.mk n i1 c1 v1) (GeneralNoncommABPData.mk n i2 c2 v2),
        ?_⟩
      · simp only [Cslib.Circuits.Formula.toRPN, List.foldl_append, h1, h2]
        rfl
      · erw [toGeneralNoncommABP_mul_eq n i1 i2 c1 c2 v1 v2 hok1 hok2,
          GeneralNoncommABP.polynomial_mul, hp1, hp2,
          ← Cslib.Circuits.Formula.noncommPolynomial_mul]

theorem razShpilkaFormulaDataIsZero_eq_true_iff (n : ℕ)
    (f : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) :
    razShpilkaFormulaDataIsZero (p := p) (n, f.toRPN) = true ↔
      (⟨n, f⟩ : Sigma fun m =>
        Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) m) ∈
          NoncommFormulaPIT p := by
  obtain ⟨i, c, v, hfold, hok, hpoly⟩ := toRPN_foldl_rpnDataStep (p := p) f []
  dsimp only [razShpilkaFormulaDataIsZero, evalRPN, NoncommFormulaPIT, Set.mem_ofPred_eq]
  rw [hfold]
  dsimp only [List.headD_cons]
  rw [razShpilkaGeneralDataIsZero_eq_true_iff]
  dsimp only [GeneralNoncommABPPIT, Set.mem_ofPred_eq]
  rw [hpoly]
  exact ⟨fun h => h.2, fun h => ⟨hok, h⟩⟩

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
  dsimp only [GeneralNoncommABPEquiv, Set.mem_ofPred_eq,
    GeneralNoncommABPPairData.lhs, GeneralNoncommABPPairData.rhs]
  rw [hp1, hp2]
  exact ⟨fun h => h.2.2, fun h => ⟨hok1, hok2, h⟩⟩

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
  polytime [GeneralNoncommABPData.mul, mulMat, mulMatEntry]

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
    (hstk : (∀ G ∈ stk, G.WellFormed ∧ G.numVars = n) ∧
      (stk.map fun G => G.inner + 2).sum ≤ 2 * m) :
    (∀ G ∈ rpnDataStep p n stk tok, G.WellFormed ∧ G.numVars = n) ∧
      ((rpnDataStep p n stk tok).map fun G => G.inner + 2).sum ≤ 2 * (m + 1) := by
  rcases hstk with ⟨hold1, hold2⟩
  have hbin : ∀ (op : GeneralNoncommABPData p → GeneralNoncommABPData p → GeneralNoncommABPData p),
      (∀ A B, (op A B).WellFormed) → (∀ A B, (op A B).numVars = A.numVars) →
      (∀ A B, (op A B).inner ≤ A.inner + B.inner + 1) →
      ∀ b a rest', stk = b :: a :: rest' →
        (∀ G ∈ op a b :: rest', G.WellFormed ∧ G.numVars = n) ∧
          ((op a b :: rest').map fun G => G.inner + 2).sum ≤ 2 * (m + 1) := by
    intro op hop_wf hop_nv hop_in b a rest' hstk_eq
    subst hstk_eq
    refine ⟨fun G hG => (List.mem_cons.mp hG).elim
      (fun h => h ▸ ⟨hop_wf a b, (hop_nv a b).trans (hold1 a (by simp)).2⟩)
      (fun h => hold1 G (by simp [h])), ?_⟩
    simp only [List.map_cons, List.sum_cons] at hold2 ⊢
    have := hop_in a b
    omega
  dsimp only [rpnDataStep]
  split_ifs
  · refine ⟨fun G hG => (List.mem_cons.mp hG).elim
      (fun h => h ▸ ⟨ofVar_wellFormed n tok.varIdx, rfl⟩) (hold1 G),
      by simp only [List.map_cons, List.sum_cons, GeneralNoncommABPData.ofVar]; omega⟩
  · refine ⟨fun G hG => (List.mem_cons.mp hG).elim
      (fun h => h ▸ ⟨ofConst_wellFormed n tok.coeff, rfl⟩) (hold1 G),
      by simp only [List.map_cons, List.sum_cons, GeneralNoncommABPData.ofConst]; omega⟩
  · cases stk with
    | nil => contradiction
    | cons b rest =>
      cases rest with
      | nil => simp at *
      | cons a rest' =>
        simpa using hbin (GeneralNoncommABPData.add p) add_wellFormed (fun _ _ => rfl)
          (fun _ _ => by dsimp [GeneralNoncommABPData.add]; omega) b a rest' rfl
  · exact ⟨hold1, by omega⟩
  · exact ⟨hold1, by omega⟩
  · cases stk with
    | nil => contradiction
    | cons b rest =>
      cases rest with
      | nil => simp at *
      | cons a rest' =>
        simpa using hbin (GeneralNoncommABPData.mul p) mul_wellFormed (fun _ _ => rfl)
          (fun _ _ => by dsimp [GeneralNoncommABPData.mul]; omega) b a rest' rfl
  · exact ⟨hold1, by omega⟩
  · exact ⟨hold1, by omega⟩

private theorem length_encZModMat_le {m : ℕ} {M : List (List (ZMod p))}
    (hM : ZModUpperTriMat p m M) :
    (encZModMat p M).length ≤ (2 * zmodListUnitBound p + 1) * m ^ 2 := by
  have hmat := length_encList_list_zmod_le M (fun r hr => (hM.2.1 r hr).le)
  rw [hM.1] at hmat
  have h1 : m ≤ m ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) m
  nlinarith

private theorem length_encGeneralNoncommABPData_le {n : ℕ} {G : GeneralNoncommABPData p}
    (hG : G.WellFormed) (hn : G.numVars = n) :
    let cm := 2 * zmodListUnitBound p + 1
    (encGeneralNoncommABPData p G).length ≤
      (2 * cm + 3) * (n + 1) * (G.inner + 2) ^ 2 + 2 * (n + 1) + 4 := by
  intro cm
  set m := G.inner + 2
  have hcLen : (encZModMat p G.constRows).length ≤ cm * m ^ 2 :=
    length_encZModMat_le hG.1
  have hvLen : (encZModMatList p G.varMats).length ≤ n * ((2 * cm + 1) * m ^ 2) := by
    have hvsum := list_enc_sum_le (encZModMat p) (fun _ => (2 * cm + 1) * m ^ 2) G.varMats
      fun M hM => by
        have hMl : (encZModMat p M).length ≤ cm * m ^ 2 := length_encZModMat_le (hG.2.2 M hM)
        have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
        nlinarith
    simpa [List.map_const', hG.2.1, hn] using hvsum
  rw [encGeneralNoncommABPData_apply]
  simp only [length_encProd, encUnary_apply, List.length_replicate, hn]
  have hm_ge : G.inner ≤ m := by omega
  have hm_sq : m ≤ m ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) m
  nlinarith

private theorem length_encABPList_le {n : ℕ} {stk : List (GeneralNoncommABPData p)} {M : ℕ}
    (hstk : ∀ G ∈ stk, G.WellFormed ∧ G.numVars = n)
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
      have hGL := length_encGeneralNoncommABPData_le (hstk G hG).1 (hstk G hG).2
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
      (∀ G ∈ stk, G.WellFormed ∧ G.numVars = x.1) ∧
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

private theorem razShpilkaFormulaDataIsZero_polyTime :
    ComputableInPolyTime (fun x => razShpilkaFormulaDataIsZero (p := p) x)
      (encFormulaRPNInput p) encBool := by
  polytime [razShpilkaFormulaDataIsZero, GeneralNoncommABPData.ofConst]

private theorem razShpilkaFormulaDataEquiv_polyTime :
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
