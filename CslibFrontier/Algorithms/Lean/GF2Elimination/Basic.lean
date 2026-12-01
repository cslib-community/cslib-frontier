/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time `𝔽₂` Gaussian Elimination

This module implements deterministic polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`)
Gauss–Jordan elimination over `𝔽₂` represented as `List (List Bool)`, together with the
reduced row echelon form invariant (`RrefInv`, `gf2Rref_invariant`) and polynomial-time
certificates for:

- `gf2Rref`: reduced row echelon form with constant-growth state invariant,
- `gf2Solve`: linear-system solving (`A x = b`),
- `gf2KernelBasis`: spanning kernel-basis computation (`ker A`),
- `gf2PivotCols`: pivot-column (information-set / column-basis) extraction.

Exact algebraic specifications (`gf2Solve_spec`, `gf2KernelBasis_spec`, `gf2PivotCols_spec`) live in
`CslibFrontier.Algorithms.Lean.GF2Elimination.Spec`.

## Relation to existing `𝔽₂` elimination

`Cslib.Complexity.XORSAT.Dense` (`decide`), `XORSAT.solve`, and
`Cslib.Algorithms.WordRAM.XORSATDense` implement dense Gaussian elimination for XOR-SAT decision
only (checking satisfiability by eliminating and dropping columns in place). Meanwhile,
`Cslib.AffineDisperser.Li.kernelBasisBits` / `kernelVecBits` (in `Berlekamp.lean` and
`ShoupPolyTime.lean`) build an explicit `𝔽₂` kernel basis in a specialized finite-field setting.
This module retains a rectangular `List (List Bool)` row representation in order to compute full
reduced row echelon form (`gf2Rref`), extract pivot columns (`gf2PivotCols`), and construct
spanning kernel bases (`gf2KernelBasis`) in addition to linear-system search (`gf2Solve`).
`CslibFrontier.Algorithms.Lean.GF2Elimination.Spec` bridges `gf2Solve` to `XORSAT.Dense.decide`
via `gf2Solve_isSome_iff_xorsatDense_decide`.
-/

public section

namespace Cslib.Algorithms.Lean.GF2Elimination

open Finset Turing.MultiTapeTM Cslib.BitString
open scoped BigOperators

/-! ### Computable `𝔽₂` Gaussian Elimination (`gf2Rref`) -/

/-- Find the first row index `i ≥ startRow` whose `col`-th bit is `true`. -/
private def gf2FindPivot (rows : List (List Bool)) (startRow col : ℕ) : Option ℕ :=
  ((List.range rows.length).filter fun i =>
    decide (startRow ≤ i) && (rows.getD i []).getD col false).head?

/-- Swap rows `r` and `p` of a binary matrix `rows`. -/
private def gf2RowSwap (rows : List (List Bool)) (r p : ℕ) : List (List Bool) :=
  let piv := rows.getD p []
  let rowR := rows.getD r []
  (List.range rows.length).map fun i =>
    if i == r then piv else if i == p then rowR else rows.getD i []

/-- Single column elimination step of Gauss–Jordan elimination over `𝔽₂`.
State is `(pivotRow, rows)`. -/
@[expose] def gf2ElimCol (state : ℕ × List (List Bool)) (col : ℕ) : ℕ × List (List Bool) :=
  let r := state.1
  let rows := state.2
  match ((List.range rows.length).filter fun i =>
      decide (r ≤ i) && (rows.getD i []).getD col false).head? with
  | none => (r, rows)
  | some p =>
    let piv := rows.getD p []
    let rowR := rows.getD r []
    let swapped := (List.range rows.length).map fun i =>
      if i == r then piv else if i == p then rowR else rows.getD i []
    let elim := (List.range swapped.length).map fun i =>
      let row := swapped.getD i []
      if i != r && row.getD col false then row.zipWith Bool.xor piv else row
    (r + 1, elim)

private theorem gf2ElimCol_def (state : ℕ × List (List Bool)) (col : ℕ) :
    gf2ElimCol state col =
      match gf2FindPivot state.2 state.1 col with
      | none => (state.1, state.2)
      | some p =>
        let piv := state.2.getD p []
        let swapped := gf2RowSwap state.2 state.1 p
        let elim := (List.range swapped.length).map fun i =>
          let row := swapped.getD i []
          if i != state.1 && row.getD col false then row.zipWith Bool.xor piv else row
        (state.1 + 1, elim) :=
  rfl

/-- Reduced row echelon form over `𝔽₂` across columns `0, …, cols - 1`. -/
@[expose] def gf2Rref (cols : ℕ) (rows : List (List Bool)) : List (List Bool) :=
  ((List.range cols).foldl gf2ElimCol (0, rows)).2

/-- Index of the first `true` bit in a bit-row, or `none` if all `false`. -/
@[expose] def gf2LeadingCol (row : List Bool) : Option ℕ :=
  ((List.range row.length).filter fun j => row.getD j false).head?

/-- List of pivot column indices of a binary matrix `rows` of width `cols`. -/
@[expose] def gf2PivotCols (cols : ℕ) (rows : List (List Bool)) : List ℕ :=
  (gf2Rref cols rows).filterMap gf2LeadingCol

/-- Solve an `𝔽₂` linear system `A x = b` (`rows` of width `cols`), reading missing `rhs` entries
at indices `≥ rhs.length` as `false` (`rhs.getD i false`), returning `some x` of length `cols` iff
consistent. -/
@[expose] def gf2Solve (cols : ℕ) (rows : List (List Bool)) (rhs : List Bool) :
    Option (List Bool) :=
  let aug := (List.range rows.length).map fun i =>
    (rows.getD i []).take cols ++ [rhs.getD i false]
  let rref := gf2Rref cols aug
  let inconsistent := rref.any fun row =>
    !(row.take cols).any id && row.getD cols false
  if inconsistent then none
  else
    let sol := (List.range cols).map fun c =>
      match rref.find? (fun row => gf2LeadingCol (row.take cols) == some c) with
      | some row => row.getD cols false
      | none => false
    some sol

/-- Compute a spanning basis of `ker A = {x ∈ {0,1}^cols : A x = 0}` via `gf2Rref`. -/
@[expose] def gf2KernelBasis (cols : ℕ) (rows : List (List Bool)) : List (List Bool) :=
  let rref := gf2Rref cols rows
  let pivs := rref.filterMap gf2LeadingCol
  let freeCols := (List.range cols).filter fun f => !(pivs.any (· == f))
  freeCols.map fun f =>
    (List.range cols).map fun c =>
      if c == f then true
      else
        match rref.find? (fun row => gf2LeadingCol row == some c) with
        | some row => row.getD f false
        | none => false

/-- Linear independence of the rows of a binary matrix `rows` restricted to column indices `J`. -/
@[expose] def RowsLinIndepOn (J : List ℕ) (rows : List (List Bool)) : Prop :=
  ∀ a : Fin rows.length → ZMod 2,
    (∀ c ∈ J, ∑ i : Fin rows.length,
      a i * (if (rows.getD i.val []).getD c false then (1 : ZMod 2) else 0) = 0) →
    a = 0

/-! ### Shape and Encoding-Size Invariants for `gf2Rref` -/

private theorem length_encList_encBits (rows : List (List Bool)) :
    (encList encBits rows).length = (rows.map fun r => 2 * r.length + 1).sum := by
  induction rows with
  | nil => simp
  | cons a l ih =>
    rw [encList_cons, List.length_append, ih]
    simp only [List.map_cons, List.sum_cons, encBits_apply]
    have hframe : (Turing.MultiTapeTM.frame a).length = 2 * a.length + 1 := by
      simp [Turing.MultiTapeTM.frame]
    omega

private theorem gf2ElimCol_length_eq (state : ℕ × List (List Bool)) (col : ℕ) :
    (gf2ElimCol state col).2.length = state.2.length := by
  rw [gf2ElimCol_def]
  cases gf2FindPivot state.2 state.1 col <;> simp [gf2RowSwap]

private theorem gf2FindPivot_some_spec {rows : List (List Bool)} {r col p : ℕ}
    (hp : gf2FindPivot rows r col = some p) :
    r ≤ p ∧ p < rows.length ∧ r < rows.length ∧ (rows.getD p []).getD col false = true := by
  have hp_mem : p ∈ (List.range rows.length).filter
      (fun i => decide (r ≤ i) && (rows.getD i []).getD col false) :=
    List.mem_of_head? hp
  have hp_lt : p < rows.length := List.mem_range.mp (List.mem_filter.mp hp_mem).1
  have hcond := (List.mem_filter.mp hp_mem).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  exact ⟨hcond.1, hp_lt, lt_of_le_of_lt hcond.1 hp_lt, hcond.2⟩

@[simp] private theorem gf2RowSwap_length (rows : List (List Bool)) (r p : ℕ) :
    (gf2RowSwap rows r p).length = rows.length := by
  simp [gf2RowSwap]

private theorem gf2RowSwap_getD {rows : List (List Bool)} {r p i : ℕ} (hi : i < rows.length) :
    (gf2RowSwap rows r p).getD i [] =
      if i == r then rows.getD p [] else if i == p then rows.getD r [] else rows.getD i [] := by
  rw [List.getD_eq_getElem _ _ (by rw [gf2RowSwap_length]; exact hi)]
  simp [gf2RowSwap]

private theorem gf2RowSwap_getD_swap {rows : List (List Bool)} {r p : ℕ}
    (hr : r < rows.length) (hp : p < rows.length) (i : Fin (gf2RowSwap rows r p).length) :
    (gf2RowSwap rows r p).getD i.val [] =
      rows.getD (((finCongr (gf2RowSwap_length rows r p)).trans
        (Equiv.swap ⟨r, hr⟩ ⟨p, hp⟩)) i).val [] := by
  have hi : i.val < rows.length := (gf2RowSwap_length rows r p) ▸ i.isLt
  rw [gf2RowSwap_getD hi]
  simp only [Equiv.trans_apply, finCongr_apply]
  by_cases h1 : i.val = r
  · have hfc : Fin.cast (gf2RowSwap_length rows r p) i = ⟨r, hr⟩ := Fin.ext h1
    rw [hfc, Equiv.swap_apply_left]; simp [h1]
  · by_cases h2 : i.val = p
    · have hfc : Fin.cast (gf2RowSwap_length rows r p) i = ⟨p, hp⟩ := Fin.ext h2
      have hne : p ≠ r := h2 ▸ h1
      rw [hfc, Equiv.swap_apply_right]; simp [h2, hne]
    · have hfc1 : Fin.cast (gf2RowSwap_length rows r p) i ≠ ⟨r, hr⟩ :=
        fun h => h1 (congrArg Fin.val h)
      have hfc2 : Fin.cast (gf2RowSwap_length rows r p) i ≠ ⟨p, hp⟩ :=
        fun h => h2 (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hfc1 hfc2]; simp [h1, h2]

private theorem gf2RowSwap_row_length {W : ℕ} {rows : List (List Bool)} {r p : ℕ}
    (hW : ∀ row ∈ rows, row.length = W) (hr : r < rows.length) (hp : p < rows.length) :
    ∀ row ∈ gf2RowSwap rows r p, row.length = W := by
  intro row hrow
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
  rw [← List.getD_eq_getElem _ _ hi,
    gf2RowSwap_getD_swap hr hp ⟨i, hi⟩]
  have hj := (((finCongr (gf2RowSwap_length rows r p)).trans
    (Equiv.swap ⟨r, hr⟩ ⟨p, hp⟩)) ⟨i, hi⟩).isLt
  rw [List.getD_eq_getElem _ _ hj]
  exact hW _ (List.getElem_mem hj)

private theorem gf2ElimCol_row_length_eq {W : ℕ} {state : ℕ × List (List Bool)}
    (hW : ∀ row ∈ state.2, row.length = W) (col : ℕ) :
    ∀ row ∈ (gf2ElimCol state col).2, row.length = W := by
  rw [gf2ElimCol_def]
  cases hp : gf2FindPivot state.2 state.1 col with
  | none => exact hW
  | some p =>
    obtain ⟨_, hp_lt, hr_lt, _⟩ := gf2FindPivot_some_spec hp
    have hpiv_len : (state.2.getD p []).length = W := by
      rw [List.getD_eq_getElem _ _ hp_lt]
      exact hW _ (List.getElem_mem hp_lt)
    have hswap_len := gf2RowSwap_row_length hW hr_lt hp_lt
    intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
    have hi_lt : i < (gf2RowSwap state.2 state.1 p).length := List.mem_range.mp hi
    have hri_len : ((gf2RowSwap state.2 state.1 p).getD i []).length = W := by
      rw [List.getD_eq_getElem _ _ hi_lt]
      exact hswap_len _ (List.getElem_mem hi_lt)
    dsimp only
    split_ifs
    · rw [List.length_zipWith, hri_len, hpiv_len, min_self]
    · exact hri_len

private theorem length_enc_gf2ElimCol_le (state : ℕ × List (List Bool)) (col : ℕ) :
    (encPair encUnary (encList encBits) (gf2ElimCol state col)).length ≤
      (encPair encUnary (encList encBits) state).length + 2 := by
  have hpair_len : ∀ a b,
      (encPair encUnary (encList encBits) (a, b)).length =
        2 * a + 1 + (encList encBits b).length := fun a b => by
    simp [encPair, Turing.MultiTapeTM.frame, encUnary_apply]
  rw [hpair_len]
  conv_rhs => rw [hpair_len]
  rw [gf2ElimCol_def]
  cases hp : gf2FindPivot state.2 state.1 col with
  | none => dsimp only; omega
  | some p =>
    dsimp only
    obtain ⟨_, hp_lt, hr_lt, _⟩ := gf2FindPivot_some_spec hp
    set swapped := gf2RowSwap state.2 state.1 p
    set elim := (List.range swapped.length).map fun i =>
      let row := swapped.getD i []
      if i != state.1 && row.getD col false then row.zipWith Bool.xor (state.2.getD p []) else row
    have hsum_eq : ∀ L : List (List Bool),
        (L.map fun r => 2 * r.length + 1).sum =
          ∑ i : Fin L.length, (2 * (L.getD i.val []).length + 1) := fun L => by
      have : L.map (fun r => 2 * r.length + 1) =
          List.ofFn (fun i : Fin L.length => 2 * (L.getD i.val []).length + 1) := by
        apply List.ext_getElem (by simp)
        intro i hi1 _
        simp
      rw [this, List.sum_ofFn]
    have helim_le : (encList encBits elim).length ≤ (encList encBits swapped).length := by
      rw [length_encList_encBits, length_encList_encBits, hsum_eq elim, hsum_eq swapped]
      have heq_len : elim.length = swapped.length := by simp [elim]
      rw [← Fin.sum_congr' _ heq_len]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi_e : i.val < elim.length := i.isLt
      have hi_s : i.val < swapped.length := heq_len ▸ i.isLt
      simp only [Fin.val_cast, List.getD_eq_getElem _ _ hi_e, elim, List.getElem_map,
        List.getElem_range]
      split_ifs
      · rw [List.length_zipWith]; omega
      · exact le_rfl
    have hswap_eq : (encList encBits swapped).length = (encList encBits state.2).length := by
      rw [length_encList_encBits, length_encList_encBits, hsum_eq swapped, hsum_eq state.2]
      let π : Fin swapped.length ≃ Fin state.2.length :=
        (finCongr (gf2RowSwap_length state.2 state.1 p)).trans
          (Equiv.swap ⟨state.1, hr_lt⟩ ⟨p, hp_lt⟩)
      refine Fintype.sum_equiv π _ _ fun i => ?_
      rw [gf2RowSwap_getD_swap hr_lt hp_lt i]
    omega

/-! ### Polynomial-Time Certificates for `gf2Rref`, `gf2Solve`, `gf2KernelBasis`, `gf2PivotCols` -/

@[fun_prop]
private theorem gf2FindPivot_computableInPolyTime :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ × ℕ => gf2FindPivot p.1 p.2.1 p.2.2)
      (encPair (encList encBits) (encPair encUnary encUnary)) (encOption encUnary) := by
  unfold gf2FindPivot
  polytime

@[fun_prop]
private theorem gf2RowSwap_computableInPolyTime :
    ComputableInPolyTime (fun q : ((ℕ × List (List Bool)) × ℕ) × ℕ =>
        gf2RowSwap q.1.1.2 q.1.1.1 q.2)
      (encPair (encPair (encPair encUnary (encList encBits)) encUnary) encUnary)
      (encList encBits) := by
  unfold gf2RowSwap
  polytime

/-- Encoding of a column count (`encUnary`, framed by `encPair`) paired with a list of `𝔽₂`
bit-rows (`encList encBits`, each row framed as raw bits). -/
abbrev encGF2ColRows : (ℕ × List (List Bool)) ↪ List Bool :=
  encPair encUnary (encList encBits)

@[fun_prop]
private theorem gf2ElimCol_computableInPolyTime :
    ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × ℕ => gf2ElimCol p.1 p.2)
      (encPair encGF2ColRows encUnary)
      encGF2ColRows := by
  have h : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × ℕ =>
      (gf2FindPivot p.1.2 p.1.1 p.2).elim (p.1.1, p.1.2) fun pv =>
        let swapped := gf2RowSwap p.1.2 p.1.1 pv
        let piv := p.1.2.getD pv []
        let elim := (List.range swapped.length).map fun i =>
          let row := swapped.getD i []
          if i != p.1.1 && row.getD p.2 false then row.zipWith Bool.xor piv else row
        (p.1.1 + 1, elim))
      (encPair (encPair encUnary (encList encBits)) encUnary)
      (encPair encUnary (encList encBits)) := by fun_prop
  convert h using 1
  funext p
  simp only [gf2ElimCol_def, gf2RowSwap]
  cases gf2FindPivot p.1.2 p.1.1 p.2 <;> rfl

/-- Polynomial-time certificate for `gf2Rref` under `encGF2ColRows`. -/
@[fun_prop]
theorem gf2Rref_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => gf2Rref p.1 p.2)
      encGF2ColRows (encList encBits) := by
  unfold gf2Rref
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => (List.range p.1).foldl gf2ElimCol (0, p.2))
      (encPair encUnary (encList encBits)) (encPair encUnary (encList encBits)) := by
    refine ComputableInPolyTime.foldl_of_bounded_growth (encA := encUnary)
      (encL := encList encUnary) (growth := 2) (by fun_prop) (by fun_prop)
      gf2ElimCol_computableInPolyTime ?_
    intro state col
    exact length_enc_gf2ElimCol_le state col
  exact hfold.snd'

@[fun_prop]
private theorem gf2LeadingCol_computableInPolyTime :
    ComputableInPolyTime gf2LeadingCol encBits (encOption encUnary) := by
  unfold gf2LeadingCol
  polytime

/-- Polynomial-time certificate for `gf2PivotCols` under `encGF2ColRows`. -/
@[fun_prop]
theorem gf2PivotCols_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => gf2PivotCols p.1 p.2)
      encGF2ColRows (encList encUnary) := by
  have h : ComputableInPolyTime (fun p : ℕ × List (List Bool) =>
      (gf2Rref p.1 p.2).flatMap fun row => (gf2LeadingCol row).elim [] fun c => [c])
      (encPair encUnary (encList encBits)) (encList encUnary) := by polytime
  convert h using 1
  funext p
  unfold gf2PivotCols
  induction gf2Rref p.1 p.2 with
  | nil => rfl
  | cons a l ih => cases hlead : gf2LeadingCol a <;> simp [hlead, ih]

private def gf2AugRows (cols : ℕ) (rows : List (List Bool)) (rhs : List Bool) :
    List (List Bool) :=
  (List.range rows.length).map fun i =>
    (rows.getD i []).take cols ++ [rhs.getD i false]

@[fun_prop]
private theorem gf2AugRows_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) × List Bool =>
        gf2AugRows p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encBits) encBits)) (encList encBits) := by
  unfold gf2AugRows
  polytime

private def gf2AugRref (cols : ℕ) (rows : List (List Bool)) (rhs : List Bool) :
    List (List Bool) :=
  gf2Rref cols (gf2AugRows cols rows rhs)

@[fun_prop]
private theorem gf2AugRref_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) × List Bool =>
        gf2AugRref p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encBits) encBits)) (encList encBits) := by
  unfold gf2AugRref
  fun_prop

private def gf2AugInconsistent (cols : ℕ) (rref : List (List Bool)) : Bool :=
  rref.any fun row => !(row.take cols).any id && row.getD cols false

@[fun_prop]
private theorem gf2AugInconsistent_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => gf2AugInconsistent p.1 p.2)
      (encPair encUnary (encList encBits)) encBool := by
  unfold gf2AugInconsistent
  polytime

private def gf2AugExtractSol (cols : ℕ) (rref : List (List Bool)) : List Bool :=
  (List.range cols).map fun c =>
    (rref.find? fun row => gf2LeadingCol (row.take cols) == some c).elim false
      fun row => row.getD cols false

@[fun_prop]
private theorem gf2AugExtractSol_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => gf2AugExtractSol p.1 p.2)
      (encPair encUnary (encList encBits)) encBits := by
  unfold gf2AugExtractSol
  polytime

/-- Polynomial-time certificate for `gf2Solve`. -/
@[fun_prop]
theorem gf2Solve_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) × List Bool => gf2Solve p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encBits) encBits)) (encOption encBits) := by
  have h : ComputableInPolyTime (fun p : ℕ × List (List Bool) × List Bool =>
      if gf2AugInconsistent p.1 (gf2AugRref p.1 p.2.1 p.2.2) then none
      else some (gf2AugExtractSol p.1 (gf2AugRref p.1 p.2.1 p.2.2)))
      (encPair encUnary (encPair (encList encBits) encBits)) (encOption encBits) := by polytime
  convert h using 1
  funext p
  dsimp only [gf2Solve, gf2AugInconsistent, gf2AugExtractSol, gf2AugRref, gf2AugRows]
  split_ifs with hc
  · simp only [hc, ↓reduceIte]
  · simp only [hc]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    cases (gf2Rref p.1 _).find? (fun row => gf2LeadingCol (row.take p.1) == some c) <;> rfl

/-- Polynomial-time certificate for `gf2KernelBasis` under `encGF2ColRows`. -/
@[fun_prop]
theorem gf2KernelBasis_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => gf2KernelBasis p.1 p.2)
      encGF2ColRows (encList encBits) := by
  have h : ComputableInPolyTime (fun p : ℕ × List (List Bool) =>
      let rref := gf2Rref p.1 p.2
      let pivs := gf2PivotCols p.1 p.2
      let freeCols := (List.range p.1).filter fun f => !(pivs.any (· == f))
      freeCols.map fun f =>
        (List.range p.1).map fun c =>
          if c == f then true
          else (rref.find? fun row => gf2LeadingCol row == some c).elim false
            fun row => row.getD f false)
      (encPair encUnary (encList encBits)) (encList encBits) := by polytime
  convert h using 1
  funext p
  simp only [gf2KernelBasis, gf2PivotCols]
  refine List.map_congr_left fun f _ => List.map_congr_left fun c _ => ?_
  split_ifs
  · rfl
  · cases (gf2Rref p.1 p.2).find? (fun row => gf2LeadingCol row == some c) <;> rfl

/-! ### Shared Leading-Column Helpers -/

private theorem gf2LeadingCol_eq_some_of_first_true {row : List Bool} {col : ℕ}
    (hcol : col < row.length) (h1 : row.getD col false = true)
    (h2 : ∀ j < col, row.getD j false = false) :
    gf2LeadingCol row = some col := by
  unfold gf2LeadingCol
  have hfilt : ∀ n ≤ row.length,
      ((List.range n).filter fun j => row.getD j false) =
      if col < n then col :: ((List.range n).filter fun j =>
        decide (col < j) && row.getD j false)
      else [] := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [List.range_succ, List.filter_append, ihn (by omega)]
      simp only [List.filter_cons, List.filter_nil]
      by_cases hnc : n < col
      · have hnc1 : ¬ col < n := by omega
        have hnc2 : ¬ col < n + 1 := by omega
        simp only [hnc1, hnc2, ↓reduceIte, h2 n hnc, List.nil_append]
        rfl
      · by_cases heq : n = col
        · subst n
          have hnc1 : ¬ col < col := by omega
          have hnc2 : col < col + 1 := by omega
          have hempty : ((List.range col).filter fun j =>
              decide (col < j) && row.getD j false) = [] := by
            rw [List.filter_eq_nil_iff]; intro j hj
            have := List.mem_range.mp hj; simp [show ¬ col < j by omega]
          rw [List.filter_append, hempty]
          simp only [List.filter_cons, List.filter_nil, hnc1, hnc2, h1, ↓reduceIte,
            decide_false, Bool.false_and, Bool.false_eq_true, List.nil_append]
        · have hnc1 : col < n := by omega
          have hnc2 : col < n + 1 := by omega
          rw [List.filter_append]
          simp only [List.filter_cons, List.filter_nil, hnc1, hnc2, ↓reduceIte,
            decide_true, Bool.true_and, List.cons_append]
  rw [hfilt row.length le_rfl]
  simp [hcol]

private theorem gf2LeadingCol_take_eq_some {row : List Bool} {W k col : ℕ}
    (hlen : row.length = W) (hck : col < k) (hkW : k ≤ W)
    (h1 : row.getD col false = true) (h2 : ∀ j < col, row.getD j false = false) :
    gf2LeadingCol (row.take k) = some col := by
  refine gf2LeadingCol_eq_some_of_first_true (by simp [hlen, hck, hkW]) ?_ ?_
  · rw [List.getD_eq_getElem _ _ (by simp [hlen, hck, hkW]), List.getElem_take]
    rwa [← List.getD_eq_getElem _ _ (by omega)]
  · intro j hj
    rw [List.getD_eq_getElem _ _ (by simp [hlen, hkW]; omega), List.getElem_take,
      ← List.getD_eq_getElem _ _ (by omega)]
    exact h2 j hj

/-! ### Exact RREF Invariant and Preservation of Solution Sets and Row Independence -/

private theorem gf2ElimCol_dot_eq_false_iff {W : ℕ} {state : ℕ × List (List Bool)}
    (hW : ∀ row ∈ state.2, row.length = W) (col : ℕ) {x : List Bool} :
    (∀ row ∈ (gf2ElimCol state col).2, listDot row x = false) ↔
      (∀ row ∈ state.2, listDot row x = false) := by
  rw [gf2ElimCol_def]
  cases hp : gf2FindPivot state.2 state.1 col with
  | none => dsimp only; rfl
  | some p =>
    dsimp only
    obtain ⟨_, hp_lt, hr_lt, _⟩ := gf2FindPivot_some_spec hp
    set piv := state.2.getD p []
    set rowR := state.2.getD state.1 []
    set swapped := gf2RowSwap state.2 state.1 p
    set elim := (List.range swapped.length).map fun i =>
      let row := swapped.getD i []
      if i != state.1 && row.getD col false then row.zipWith Bool.xor piv else row
    have hpiv_mem : piv ∈ state.2 := by
      simp only [piv, List.getD_eq_getElem _ _ hp_lt]; exact List.getElem_mem hp_lt
    have hrowR_mem : rowR ∈ state.2 := by
      simp only [rowR, List.getD_eq_getElem _ _ hr_lt]; exact List.getElem_mem hr_lt
    have hpiv_len : piv.length = W := hW piv hpiv_mem
    have hswap_iff : (∀ row ∈ swapped, listDot row x = false) ↔
        (∀ row ∈ state.2, listDot row x = false) := by
      let π : Fin swapped.length ≃ Fin state.2.length :=
        (finCongr (gf2RowSwap_length state.2 state.1 p)).trans
          (Equiv.swap ⟨state.1, hr_lt⟩ ⟨p, hp_lt⟩)
      constructor
      · intro h row hrow
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hrow
        have hi := (π.symm ⟨j, hj⟩).isLt
        have hget := gf2RowSwap_getD_swap hr_lt hp_lt (π.symm ⟨j, hj⟩)
        change swapped.getD (π.symm ⟨j, hj⟩).val [] =
          state.2.getD (π (π.symm ⟨j, hj⟩)).val [] at hget
        rw [Equiv.apply_symm_apply, List.getD_eq_getElem _ _ hi,
          List.getD_eq_getElem _ _ hj] at hget
        exact hget ▸ h _ (List.getElem_mem hi)
      · intro h row hrow
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
        have hj := (π ⟨i, hi⟩).isLt
        have hget := gf2RowSwap_getD_swap hr_lt hp_lt ⟨i, hi⟩
        change swapped.getD i [] = state.2.getD (π ⟨i, hi⟩).val [] at hget
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hget
        exact hget ▸ h _ (List.getElem_mem hj)
    rw [← hswap_iff]
    have hswap_r : swapped.getD state.1 [] = piv := by
      rw [List.getD_eq_getElem _ _ (by simp [swapped, hr_lt])]; simp [swapped, gf2RowSwap, piv]
    have hswap_W : ∀ row ∈ swapped, row.length = W := gf2RowSwap_row_length hW hr_lt hp_lt
    constructor
    · intro helim row hrow
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
      have hpiv_dot : listDot piv x = false :=
        helim piv (List.mem_map.mpr ⟨state.1, List.mem_range.mpr (by simp [swapped, hr_lt]), by
          dsimp only; rw [hswap_r]; simp⟩)
      have hget : swapped.getD i [] = swapped[i] := List.getD_eq_getElem _ _ hi
      have hdi := helim _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      dsimp only at hdi
      rw [hget] at hdi
      by_cases hcond : (i != state.1 && swapped[i].getD col false) = true
      · simp only [hcond, ↓reduceIte] at hdi
        rw [Cslib.BitString.listDot_zipWith_xor
          ((hswap_W _ (List.getElem_mem hi)).trans hpiv_len.symm),
          hpiv_dot, Bool.add_eq_xor, Bool.xor_false] at hdi
        exact hdi
      · simp only [hcond] at hdi
        exact hdi
    · intro hswap row hrow
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
      have hi_lt : i < swapped.length := List.mem_range.mp hi
      have hrow_mem : swapped.getD i [] ∈ swapped := by
        rw [List.getD_eq_getElem _ _ hi_lt]; exact List.getElem_mem hi_lt
      have hpiv_sw : piv ∈ swapped := by
        rw [← hswap_r, List.getD_eq_getElem _ _ (by simp [swapped, hr_lt])]
        exact List.getElem_mem _
      dsimp only
      split_ifs
      · rw [Cslib.BitString.listDot_zipWith_xor
          ((hswap_W _ hrow_mem).trans hpiv_len.symm),
          hswap _ hrow_mem, hswap piv hpiv_sw]
        rfl
      · exact hswap _ hrow_mem

private theorem rowsLinIndepOn_of_equiv {J : List ℕ} {rows₁ rows₂ : List (List Bool)}
    (π : Fin rows₁.length ≃ Fin rows₂.length)
    (hrow : ∀ i : Fin rows₁.length, rows₁.getD i.val [] = rows₂.getD (π i).val [])
    (h : RowsLinIndepOn J rows₁) : RowsLinIndepOn J rows₂ := by
  intro a ha
  have h0 : a ∘ π = 0 := h (a ∘ π) fun c hc => by
    have hsum := Fintype.sum_equiv π
      (fun i => (a ∘ π) i * (if (rows₁.getD i.val []).getD c false then (1 : ZMod 2) else 0))
      (fun j => a j * (if (rows₂.getD j.val []).getD c false then (1 : ZMod 2) else 0))
      (fun i => by simp only [Function.comp_apply, hrow i])
    rw [hsum]; exact ha c hc
  ext j
  simpa using congr_fun h0 (π.symm j)

/-- `gf2ElimCol` preserves `RowsLinIndepOn J` for ANY column list `J` with entries `< W`! -/
private theorem gf2ElimCol_rowsLinIndepOn_iff {W : ℕ} {J : List ℕ} (hJ : ∀ c ∈ J, c < W)
    {state : ℕ × List (List Bool)} (hW : ∀ row ∈ state.2, row.length = W) (col : ℕ) :
    RowsLinIndepOn J (gf2ElimCol state col).2 ↔ RowsLinIndepOn J state.2 := by
  rw [gf2ElimCol_def]
  cases hp : gf2FindPivot state.2 state.1 col with
  | none => dsimp only; rfl
  | some p =>
    dsimp only
    obtain ⟨_, hp_lt, hr_lt, _⟩ := gf2FindPivot_some_spec hp
    set piv := state.2.getD p []
    set rowR := state.2.getD state.1 []
    set swapped := gf2RowSwap state.2 state.1 p
    set elim := (List.range swapped.length).map fun i =>
      let row := swapped.getD i []
      if i != state.1 && row.getD col false then row.zipWith Bool.xor piv else row
    have hlen_s : swapped.length = state.2.length := by simp [swapped, gf2RowSwap]
    have hlen_e : elim.length = swapped.length := by simp [elim]
    have hpiv_len : piv.length = W := by
      simp only [piv, List.getD_eq_getElem _ _ hp_lt]; exact hW _ (List.getElem_mem hp_lt)
    have hsw_get : ∀ i < state.2.length, swapped.getD i [] =
        if i == state.1 then piv else if i == p then rowR else state.2.getD i [] := fun i hi => by
      exact gf2RowSwap_getD hi
    have hsw_len : ∀ i < swapped.length, (swapped.getD i []).length = W := fun i hi => by
      rw [List.getD_eq_getElem _ _ hi]
      exact gf2RowSwap_row_length hW hr_lt hp_lt _ (List.getElem_mem hi)
    -- Step 1: `RowsLinIndepOn J swapped ↔ RowsLinIndepOn J state.2` via `Equiv.swap r p`.
    have hswap_iff : RowsLinIndepOn J swapped ↔ RowsLinIndepOn J state.2 := by
      let π : Fin swapped.length ≃ Fin state.2.length :=
        (finCongr (gf2RowSwap_length state.2 state.1 p)).trans
          (Equiv.swap ⟨state.1, hr_lt⟩ ⟨p, hp_lt⟩)
      have hsw_π : ∀ i : Fin swapped.length, swapped.getD i.val [] = state.2.getD (π i).val [] :=
        gf2RowSwap_getD_swap hr_lt hp_lt
      refine ⟨rowsLinIndepOn_of_equiv π hsw_π, rowsLinIndepOn_of_equiv π.symm fun j => ?_⟩
      simpa using (hsw_π (π.symm j)).symm
    rw [← hswap_iff]
    -- Step 2: `RowsLinIndepOn J elim ↔ RowsLinIndepOn J swapped` via invertible shear on row `r`.
    let rFin : Fin swapped.length := ⟨state.1, by omega⟩
    let S : Finset (Fin swapped.length) :=
      Finset.univ.filter fun i => i ≠ rFin ∧ (swapped.getD i.val []).getD col false = true
    have hr_notS : rFin ∉ S := by simp [S]
    let shear : (Fin swapped.length → ZMod 2) → (Fin swapped.length → ZMod 2) := fun a i =>
      if i = rFin then a rFin + ∑ j ∈ S, a j else a i
    have hshear_invol : ∀ a, shear (shear a) = a := by
      intro a; ext i
      by_cases hi : i = rFin
      · subst hi
        have hS_eq : ∑ j ∈ S, shear a j = ∑ j ∈ S, a j :=
          Finset.sum_congr rfl fun j hj => by simp [shear, (Finset.mem_filter.mp hj).2.1]
        simp only [shear, ↓reduceIte, hS_eq, add_assoc]
        have h2 : ∑ j ∈ S, a j + ∑ j ∈ S, a j = 0 := CharTwo.add_self_eq_zero _
        rw [h2, add_zero]
      · simp [shear, hi]
    have hshear_zero : ∀ a, shear a = 0 ↔ a = 0 := fun a =>
      ⟨fun h => by rw [← hshear_invol a, h]; ext i; simp [shear],
       fun h => by subst h; ext i; simp [shear]⟩
    have hsw_r : swapped.getD rFin.val [] = piv := by
      rw [hsw_get state.1 hr_lt]; simp
    have hbit_xor : ∀ b₁ b₂ : Bool,
        (if xor b₁ b₂ then (1 : ZMod 2) else 0) =
          (if b₁ then 1 else 0) + (if b₂ then 1 else 0) := by
      intro b₁ b₂; cases b₁ <;> cases b₂ <;> decide
    have helim_sum : ∀ (a : Fin swapped.length → ZMod 2) (c : ℕ), c < W →
        ∑ i : Fin elim.length,
          a (finCongr hlen_e i) * (if (elim.getD i.val []).getD c false then (1 : ZMod 2) else 0) =
        ∑ i : Fin swapped.length,
          shear a i * (if (swapped.getD i.val []).getD c false then (1 : ZMod 2) else 0) := by
      intro a c hc
      rw [Fintype.sum_equiv (finCongr hlen_e) _ (fun i : Fin swapped.length =>
        a i * (if (elim.getD i.val []).getD c false then (1 : ZMod 2) else 0))
        (fun i => by simp [finCongr_apply])]
      have hterm : ∀ i : Fin swapped.length,
          a i * (if (elim.getD i.val []).getD c false then (1 : ZMod 2) else 0) =
            a i * (if (swapped.getD i.val []).getD c false then 1 else 0) +
            if i ∈ S then a i * (if piv.getD c false then 1 else 0) else 0 := by
        intro i
        have hi_e : i.val < elim.length := by omega
        rw [List.getD_eq_getElem _ _ hi_e]
        simp only [elim, List.getElem_map, List.getElem_range]
        by_cases hiS : i ∈ S
        · have hcond : i.val ≠ state.1 ∧ (swapped.getD i.val []).getD col false = true := by
            have hm := (Finset.mem_filter.mp hiS).2
            exact ⟨fun h => hm.1 (Fin.ext h), hm.2⟩
          have hcond_b : (i.val != state.1 && (swapped.getD i.val []).getD col false) = true := by
            rw [hcond.2]; simp [hcond.1]
          simp only [hcond_b, hiS, ↓reduceIte]
          have hli : (swapped.getD i.val []).length = W := hsw_len i.val i.isLt
          have hcz : c < ((swapped.getD i.val []).zipWith Bool.xor piv).length := by
            rw [List.length_zipWith, hli, hpiv_len, min_self]; exact hc
          rw [List.getD_eq_getElem _ _ hcz, List.getElem_zipWith,
            ← List.getD_eq_getElem _ _ (by omega), ← List.getD_eq_getElem _ _ (by omega),
            hbit_xor, mul_add]
        · have hnc : (i.val != state.1 && (swapped.getD i.val []).getD col false) = false := by
            rw [Bool.eq_false_iff]; intro h; apply hiS
            simp only [Bool.and_eq_true, bne_iff_ne] at h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h' => h.1 (congrArg Fin.val h'),
              h.2⟩
          simp only [hnc, hiS, Bool.false_eq_true, ↓reduceIte, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        ← Finset.sum_mul]
      have hfilt : Finset.univ.filter (fun i : Fin swapped.length => i ∈ S) = S := by
        ext i; simp
      rw [hfilt, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rFin),
        ← Finset.add_sum_erase Finset.univ
          (fun i => shear a i * (if (swapped.getD i.val []).getD c false then (1 : ZMod 2) else 0))
          (Finset.mem_univ rFin)]
      have hrest : ∑ i ∈ Finset.univ.erase rFin,
          shear a i * (if (swapped.getD i.val []).getD c false then (1 : ZMod 2) else 0) =
          ∑ i ∈ Finset.univ.erase rFin,
          a i * (if (swapped.getD i.val []).getD c false then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl fun i hi => by simp [shear, Finset.ne_of_mem_erase hi]
      rw [hrest, hsw_r]
      simp only [shear, ↓reduceIte, add_mul]
      ring
    constructor
    · intro hel a ha
      have h0 : (shear a) ∘ finCongr hlen_e = 0 := hel ((shear a) ∘ finCongr hlen_e) fun c hc => by
        have h := helim_sum (shear a) c (hJ c hc)
        rw [hshear_invol] at h
        simp only [Function.comp_apply]
        rw [h]; exact ha c hc
      have hs0 : shear a = 0 := by
        ext i; exact congr_fun h0 ((finCongr hlen_e).symm i)
      exact (hshear_zero a).mp hs0
    · intro hsw a ha
      have h0 : shear (a ∘ (finCongr hlen_e).symm) = 0 := hsw _ fun c hc => by
        rw [← helim_sum (a ∘ (finCongr hlen_e).symm) c (hJ c hc)]
        simpa using ha c hc
      have ha0 := (hshear_zero _).mp h0
      ext i
      have := congr_fun ha0 (finCongr hlen_e i)
      simpa using this

/-- Loop invariant maintained by `gf2ElimCol` after processing the first `c` columns of a width-`W`
binary matrix: uniform row length, pivot-row bound, unique pivot column per processed row with
column clearance, strict monotonicity of pivot columns, and all-zero prefix below `state.1`. -/
structure RrefInv (W c : ℕ) (state : ℕ × List (List Bool)) : Prop where
  rowLen : ∀ row ∈ state.2, row.length = W
  r_le : state.1 ≤ state.2.length
  pivot_exists : ∀ i < state.1, ∃ col < c,
    (state.2.getD i []).getD col false = true ∧
    (∀ j < col, (state.2.getD i []).getD j false = false) ∧
    (∀ i' < state.2.length, i' ≠ i → (state.2.getD i' []).getD col false = false)
  pivot_mono : ∀ i₁ i₂, i₁ < i₂ → i₂ < state.1 →
    ∀ c₁ c₂, gf2LeadingCol ((state.2.getD i₁ []).take c) = some c₁ →
      gf2LeadingCol ((state.2.getD i₂ []).take c) = some c₂ → c₁ < c₂
  below_zero : ∀ i, state.1 ≤ i → i < state.2.length →
    ∀ j < c, (state.2.getD i []).getD j false = false

private theorem gf2ElimCol_rrefInv {W c : ℕ} (hc : c < W) {state : ℕ × List (List Bool)}
    (hinv : RrefInv W c state) : RrefInv W (c + 1) (gf2ElimCol state c) := by
  have hrowLen := gf2ElimCol_row_length_eq hinv.rowLen c
  rw [gf2ElimCol_def]
  cases hp : gf2FindPivot state.2 state.1 c with
  | none =>
    dsimp only
    refine ⟨hinv.rowLen, hinv.r_le, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨col, hcol, h1, h2, h3⟩ := hinv.pivot_exists i hi
      exact ⟨col, Nat.lt_succ_of_lt hcol, h1, h2, h3⟩
    · intro i₁ i₂ h12 hi₂ c₁ c₂ hc₁ hc₂
      have hsame : ∀ i < state.1, gf2LeadingCol ((state.2.getD i []).take (c + 1)) =
          gf2LeadingCol ((state.2.getD i []).take c) := by
        intro i hi
        obtain ⟨col, hcol, h1, h2, _⟩ := hinv.pivot_exists i hi
        have hlen : (state.2.getD i []).length = W := by
          have hi' : i < state.2.length := lt_of_lt_of_le hi hinv.r_le
          rw [List.getD_eq_getElem _ _ hi']; exact hinv.rowLen _ (List.getElem_mem hi')
        rw [gf2LeadingCol_take_eq_some hlen (by omega) (by omega) h1 h2,
          gf2LeadingCol_take_eq_some hlen hcol (by omega) h1 h2]
      rw [hsame i₁ (lt_trans h12 hi₂)] at hc₁
      rw [hsame i₂ hi₂] at hc₂
      exact hinv.pivot_mono i₁ i₂ h12 hi₂ c₁ c₂ hc₁ hc₂
    · intro i hir hi j hj
      by_cases hjc : j < c
      · exact hinv.below_zero i hir hi j hjc
      · have hjeq : j = c := by omega
        subst j
        by_contra htrue
        have htr : (state.2.getD i []).getD c false = true := by
          cases h : (state.2.getD i []).getD c false <;> simp_all
        have hmem : i ∈ (List.range state.2.length).filter
            (fun r => decide (state.1 ≤ r) && (state.2.getD r []).getD c false) := by
          simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, hi, hir,
            htr, and_self]
        unfold gf2FindPivot at hp
        exact List.ne_nil_of_mem hmem (List.head?_eq_none_iff.mp hp)
  | some p =>
    dsimp only
    obtain ⟨hr_le, hp_lt, hr_lt, hp_true⟩ := gf2FindPivot_some_spec hp
    set piv := state.2.getD p []
    set rowR := state.2.getD state.1 []
    set swapped := gf2RowSwap state.2 state.1 p
    set elim := (List.range swapped.length).map fun i =>
      let row := swapped.getD i []
      if i != state.1 && row.getD c false then row.zipWith Bool.xor piv else row
    have hrowLen' : ∀ row ∈ elim, row.length = W := by
      simpa only [gf2ElimCol_def, hp, piv, elim] using hrowLen
    have hpiv_zero_lt : ∀ j < c, piv.getD j false = false := hinv.below_zero p hr_le hp_lt
    have hsw_len : swapped.length = state.2.length := gf2RowSwap_length state.2 state.1 p
    have hel_len : elim.length = state.2.length := by simp [elim, hsw_len]
    have hpiv_len : piv.length = W := by
      simp only [piv, List.getD_eq_getElem _ _ hp_lt]; exact hinv.rowLen _ (List.getElem_mem hp_lt)
    have hsw_get : ∀ i < state.2.length, swapped.getD i [] =
        if i == state.1 then piv else if i == p then rowR else state.2.getD i [] :=
      fun _ hi => gf2RowSwap_getD hi
    change RrefInv W (c + 1) (state.1 + 1, elim)
    have hsw_rowLen : ∀ i < state.2.length, (swapped.getD i []).length = W := fun i hi => by
      have hi' : i < swapped.length := hsw_len.symm ▸ hi
      rw [List.getD_eq_getElem _ _ hi']
      exact gf2RowSwap_row_length hinv.rowLen hr_lt hp_lt _ (List.getElem_mem hi')
    have hel_get_bit : ∀ i < state.2.length, ∀ j < W,
        (elim.getD i []).getD j false =
          if i ≠ state.1 ∧ (swapped.getD i []).getD c false = true then
            xor ((swapped.getD i []).getD j false) (piv.getD j false)
          else (swapped.getD i []).getD j false := by
      intro i hi j hj
      have hel_i : elim.getD i [] =
          if (i != state.1 && (swapped.getD i []).getD c false) = true then
            (swapped.getD i []).zipWith Bool.xor piv
          else swapped.getD i [] := by
        rw [List.getD_eq_getElem _ _ (hel_len.symm ▸ hi)]
        simp only [elim, List.getElem_map, List.getElem_range]
      rw [hel_i]
      by_cases hcond : i ≠ state.1 ∧ (swapped.getD i []).getD c false = true
      · have hcond_b : (i != state.1 && (swapped.getD i []).getD c false) = true := by
          rw [hcond.2]; simp [hcond.1]
        simp only [hcond_b, eq_true hcond, ↓reduceIte]
        have hlen1 : (swapped.getD i []).length = W := hsw_rowLen i hi
        have hjz : j < ((swapped.getD i []).zipWith Bool.xor piv).length := by
          rw [List.length_zipWith, hlen1, hpiv_len, min_self]; exact hj
        rw [List.getD_eq_getElem _ _ hjz, List.getElem_zipWith]
        congr 1
        · exact (List.getD_eq_getElem _ _ (by omega)).symm
        · exact (List.getD_eq_getElem _ _ (by omega)).symm
      · have hnc : (i != state.1 && (swapped.getD i []).getD c false) = false := by
          rw [Bool.eq_false_iff]; intro h; apply hcond
          simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h
        simp only [hcond, hnc, Bool.false_eq_true, ↓reduceIte]
    have hel_lt_c : ∀ i < state.2.length, ∀ j < c,
        (elim.getD i []).getD j false = (swapped.getD i []).getD j false := by
      intro i hi j hj
      rw [hel_get_bit i hi j (lt_trans hj hc), hpiv_zero_lt j hj]
      split_ifs <;> simp
    have hel_col_zero : ∀ i < state.2.length, i ≠ state.1 →
        (elim.getD i []).getD c false = false := by
      intro i hi hne
      rw [hel_get_bit i hi c hc, hp_true]
      by_cases htr : (swapped.getD i []).getD c false = true
      · have hboth : i ≠ state.1 ∧ (swapped.getD i []).getD c false = true := ⟨hne, htr⟩
        simp only [eq_true hboth, ↓reduceIte]
        rw [htr, Bool.xor_self]
      · have hfc : ¬ (i ≠ state.1 ∧ (swapped.getD i []).getD c false = true) := by tauto
        simp only [hfc, ↓reduceIte]
        cases h : (swapped.getD i []).getD c false <;> simp_all
    have hsw_lt_r : ∀ i < state.1, swapped.getD i [] = state.2.getD i [] := fun i hi => by
      rw [hsw_get i (lt_of_lt_of_le hi hinv.r_le)]
      have h1 : i ≠ state.1 := by omega
      have h2 : i ≠ p := by omega
      simp [h1, h2]
    refine ⟨hrowLen', by dsimp only; rw [hel_len]; omega, ?_, ?_, ?_⟩
    · intro i hi
      dsimp only at hi ⊢
      by_cases hir : i < state.1
      · obtain ⟨col, hcol, h1, h2, h3⟩ := hinv.pivot_exists i hir
        refine ⟨col, Nat.lt_succ_of_lt hcol, ?_, ?_, ?_⟩
        · rw [hel_lt_c i (lt_of_lt_of_le hir hinv.r_le) col hcol, hsw_lt_r i hir]; exact h1
        · intro j hj
          rw [hel_lt_c i (lt_of_lt_of_le hir hinv.r_le) j (lt_trans hj hcol), hsw_lt_r i hir]
          exact h2 j hj
        · intro i' hi' hne
          rw [hel_len] at hi'
          rw [hel_lt_c i' hi' col hcol, hsw_get i' hi']
          split_ifs
          · exact hpiv_zero_lt col hcol
          · exact hinv.below_zero state.1 le_rfl hr_lt col hcol
          · exact h3 i' hi' hne
      · have hieq : i = state.1 := by omega
        subst hieq
        refine ⟨c, Nat.lt_succ_self c, ?_, ?_, ?_⟩
        · rw [hel_get_bit state.1 hr_lt c hc, hsw_get state.1 hr_lt]
          simpa using hp_true
        · intro j hj
          rw [hel_lt_c state.1 hr_lt j hj, hsw_get state.1 hr_lt]
          simpa using hpiv_zero_lt j hj
        · intro i' hi' hne
          rw [hel_len] at hi'
          exact hel_col_zero i' hi' hne
    · intro i₁ i₂ h12 hi₂ c₁ c₂ hc₁ hc₂
      dsimp only at hi₂ hc₁ hc₂
      have hi₁ : i₁ < state.1 := by omega
      obtain ⟨col₁, hcol₁, h1₁, h2₁, _⟩ := hinv.pivot_exists i₁ hi₁
      have hlen_e : ∀ i < state.2.length, (elim.getD i []).length = W := fun i hi => by
        rw [List.getD_eq_getElem _ _ (hel_len.symm ▸ hi)]
        exact hrowLen' _ (List.getElem_mem (hel_len.symm ▸ hi))
      have heq₁ : c₁ = col₁ := by
        have hl := gf2LeadingCol_take_eq_some (hlen_e i₁ (lt_of_lt_of_le hi₁ hinv.r_le))
          (Nat.lt_succ_of_lt hcol₁) (by omega)
          (by rw [hel_lt_c i₁ (lt_of_lt_of_le hi₁ hinv.r_le) col₁ hcol₁,
            hsw_lt_r i₁ hi₁]; exact h1₁)
          (fun j hj => by
            rw [hel_lt_c i₁ (lt_of_lt_of_le hi₁ hinv.r_le) j (lt_trans hj hcol₁), hsw_lt_r i₁ hi₁]
            exact h2₁ j hj)
        rw [hl] at hc₁; exact (Option.some.inj hc₁).symm
      subst heq₁
      by_cases hi₂_lt : i₂ < state.1
      · obtain ⟨col₂, hcol₂, h1₂, h2₂, _⟩ := hinv.pivot_exists i₂ hi₂_lt
        have heq₂ : c₂ = col₂ := by
          have hl := gf2LeadingCol_take_eq_some (hlen_e i₂ (lt_of_lt_of_le hi₂_lt hinv.r_le))
            (Nat.lt_succ_of_lt hcol₂) (by omega)
            (by rw [hel_lt_c i₂ (lt_of_lt_of_le hi₂_lt hinv.r_le) col₂ hcol₂, hsw_lt_r i₂ hi₂_lt]
                exact h1₂)
            (fun j hj => by
              rw [hel_lt_c i₂ (lt_of_lt_of_le hi₂_lt hinv.r_le) j (lt_trans hj hcol₂),
                hsw_lt_r i₂ hi₂_lt]
              exact h2₂ j hj)
          rw [hl] at hc₂; exact (Option.some.inj hc₂).symm
        subst heq₂
        have hlen_old : ∀ i < state.1, (state.2.getD i []).length = W := fun i hi => by
          have hi' : i < state.2.length := lt_of_lt_of_le hi hinv.r_le
          rw [List.getD_eq_getElem _ _ hi']; exact hinv.rowLen _ (List.getElem_mem hi')
        exact hinv.pivot_mono i₁ i₂ h12 hi₂_lt c₁ c₂
          (gf2LeadingCol_take_eq_some (hlen_old i₁ hi₁) hcol₁ (by omega) h1₁ h2₁)
          (gf2LeadingCol_take_eq_some (hlen_old i₂ hi₂_lt) hcol₂ (by omega) h1₂ h2₂)
      · have hi₂eq : i₂ = state.1 := by omega
        subst hi₂eq
        have hl := gf2LeadingCol_take_eq_some (hlen_e state.1 hr_lt) (Nat.lt_succ_self c)
          (by omega)
          (by rw [hel_get_bit state.1 hr_lt c hc, hsw_get state.1 hr_lt]; simpa using hp_true)
          (fun j hj => by
            rw [hel_lt_c state.1 hr_lt j hj, hsw_get state.1 hr_lt]; simpa using hpiv_zero_lt j hj)
        rw [hl] at hc₂
        have hc₂eq : c₂ = c := (Option.some.inj hc₂).symm
        omega
    · intro i hir hi j hj
      dsimp only at hir hi ⊢
      rw [hel_len] at hi
      by_cases hjc : j < c
      · rw [hel_lt_c i hi j hjc, hsw_get i hi]
        split_ifs with h1 _
        · simp only [beq_iff_eq] at h1; omega
        · exact hinv.below_zero state.1 le_rfl hr_lt j hjc
        · exact hinv.below_zero i (by omega) hi j hjc
      · have hjeq : j = c := by omega
        subst j
        exact hel_col_zero i hi (by omega)

/-- After processing the first `cols ≤ W` columns of a width-`W` binary matrix, `gf2Rref` maintains
`RrefInv W cols`, preserves row count, preserves the orthogonal-complement / homogeneous solution
set for arbitrary bit lists `x`, and preserves `RowsLinIndepOn J` for every column list `J` with
entries `< W`. -/
theorem gf2Rref_invariant {W cols : ℕ} (hcols : cols ≤ W) {rows : List (List Bool)}
    (hW : ∀ row ∈ rows, row.length = W) :
    let st := (List.range cols).foldl gf2ElimCol (0, rows)
    RrefInv W cols st ∧
    st.2.length = rows.length ∧
    (∀ x : List Bool,
      ((∀ row ∈ st.2, listDot row x = false) ↔ (∀ row ∈ rows, listDot row x = false))) ∧
    (∀ J : List ℕ, (∀ c ∈ J, c < W) → (RowsLinIndepOn J st.2 ↔ RowsLinIndepOn J rows)) := by
  induction cols with
  | zero =>
    refine ⟨⟨hW, Nat.zero_le _, fun i hi => (Nat.not_lt_zero i hi).elim,
      fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ _ j hj => (Nat.not_lt_zero j hj).elim⟩,
      rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | succ c ih =>
    have hprev := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨gf2ElimCol_rrefInv (by omega) hprev.1,
      (gf2ElimCol_length_eq _ c).trans hprev.2.1,
      fun x => (gf2ElimCol_dot_eq_false_iff hprev.1.rowLen c).trans (hprev.2.2.1 x),
      fun J hJ => (gf2ElimCol_rowsLinIndepOn_iff hJ hprev.1.rowLen c).trans (hprev.2.2.2 J hJ)⟩

/-- Helper characterizing each row of an `RrefInv W cols` state: rows above `st.1` have a unique
pivot column `< cols` with leading column `gf2LeadingCol ((st.2.getD i []).take cols) = some col`,
and rows at or below `st.1` vanish on columns `< cols`. -/
theorem rref_lead_row {W cols : ℕ} (hcols : cols ≤ W) {st : ℕ × List (List Bool)}
    (hinv : RrefInv W cols st) (i : ℕ) (hi : i < st.2.length) :
    (i < st.1 → ∃ col < cols,
      gf2LeadingCol ((st.2.getD i []).take cols) = some col ∧
      (st.2.getD i []).getD col false = true ∧
      ∀ i' < st.2.length, i' ≠ i → (st.2.getD i' []).getD col false = false) ∧
    (st.1 ≤ i → ∀ j < cols, (st.2.getD i []).getD j false = false) := by
  refine ⟨fun hir => ?_, fun hir j hj => hinv.below_zero i hir hi j hj⟩
  obtain ⟨col, hcol, h1, h2, h3⟩ := hinv.pivot_exists i hir
  have hlen : (st.2.getD i []).length = W := by
    rw [List.getD_eq_getElem _ _ hi]; exact hinv.rowLen _ (List.getElem_mem hi)
  exact ⟨col, hcol, gf2LeadingCol_take_eq_some hlen hcol hcols h1 h2, h1, h3⟩


end Cslib.Algorithms.Lean.GF2Elimination
