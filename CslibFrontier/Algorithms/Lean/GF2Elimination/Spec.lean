/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.GF2Elimination.Basic
public import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD

/-!
# Exact Algebraic Specifications for Polynomial-Time `𝔽₂` Gaussian Elimination

This module proves exact specifications for `gf2Solve`, `gf2KernelBasis`, and `gf2PivotCols`
from `Cslib.Algorithms.Lean.GF2Elimination.Basic`, and bridges `gf2Solve` to
`Cslib.Complexity.XORSAT.Dense.decide` via `toXORSATDenseInput` and
`gf2Solve_isSome_iff_xorsatDense_decide`.
-/

public section

namespace Cslib.Algorithms.Lean.GF2Elimination

open Finset Cslib.BitString
open scoped BigOperators

/-! ### Private RREF Lookup and Sum Helpers -/

private theorem listDot_eq_sum_of_length {u x : List Bool} {W : ℕ} (hu : u.length = W) :
    listDot u x = ∑ j : Fin W, (u.getD j.val false && x.getD j.val false) := by
  rw [listDot_eq_sum_getD]
  exact Fintype.sum_equiv (finCongr hu) _ _ fun j => by simp [Bool.mul_eq_and]

private theorem rref_take_eq {cols : ℕ} {st : ℕ × List (List Bool)}
    (hinv : RrefInv cols cols st) {i : ℕ} (hi : i < st.2.length) :
    (st.2.getD i []).take cols = st.2.getD i [] := by
  have hlen : (st.2.getD i []).length = cols := by
    rw [List.getD_eq_getElem _ _ hi]; exact hinv.rowLen _ (List.getElem_mem hi)
  exact List.take_of_length_le hlen.le

private theorem rref_find?_take_eq {cols : ℕ} {st : ℕ × List (List Bool)}
    (hinv : RrefInv cols cols st) (c : ℕ) :
    st.2.find? (fun row => gf2LeadingCol (row.take cols) == some c) =
      st.2.find? (fun row => gf2LeadingCol row == some c) := by
  suffices ∀ l : List (List Bool), (∀ row ∈ l, row.length = cols) →
      l.find? (fun row => gf2LeadingCol (row.take cols) == some c) =
        l.find? (fun row => gf2LeadingCol row == some c) from this st.2 hinv.rowLen
  intro l hl
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.find?_cons, List.take_of_length_le (hl a List.mem_cons_self).le]
    cases gf2LeadingCol a == some c
    · exact ih fun r hr => hl r (List.mem_cons_of_mem a hr)
    · rfl

private theorem rref_find?_some_spec {W cols : ℕ} (hcols : cols ≤ W) {st : ℕ × List (List Bool)}
    (hinv : RrefInv W cols st) {col : ℕ} (hcol : col < cols) {r0 : List Bool}
    (hr0 : st.2.find? (fun row => gf2LeadingCol (row.take cols) == some col) = some r0) :
    ∃ (i : ℕ) (hi : i < st.2.length), st.2[i] = r0 ∧ i < st.1 ∧
      gf2LeadingCol ((st.2.getD i []).take cols) = some col ∧
      (st.2.getD i []).getD col false = true ∧
      (∀ i' < st.2.length, i' ≠ i → (st.2.getD i' []).getD col false = false) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hr0)
  have hl : gf2LeadingCol (st.2[i].take cols) = some col := by
    simpa using List.find?_some hr0
  have hir : i < st.1 := by
    by_contra hge; push Not at hge
    have hzero := (rref_lead_row hcols hinv i hi).2 hge col hcol
    unfold gf2LeadingCol at hl
    have hcond := (List.mem_filter.mp (List.mem_of_head? hl)).2
    have hri_len : st.2[i].length = W := hinv.rowLen _ (List.getElem_mem hi)
    have hget : (st.2[i].take cols).getD col false = (st.2.getD i []).getD col false := by
      rw [List.getD_eq_getElem _ _ (by simp [hri_len, hcol, hcols]),
        List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega), List.getElem_take]
    rw [hget, hzero] at hcond; cases hcond
  obtain ⟨col', _, hlead', hbit', huniq'⟩ := (rref_lead_row hcols hinv i hi).1 hir
  have hceq : col = col' := by
    rw [List.getD_eq_getElem _ _ hi] at hlead'
    rw [hlead'] at hl; exact (Option.some.inj hl).symm
  subst hceq
  exact ⟨i, hi, rfl, hir, hlead', hbit', huniq'⟩

private theorem rref_find?_eq_some {W cols : ℕ} (hcols : cols ≤ W) {st : ℕ × List (List Bool)}
    (hinv : RrefInv W cols st) {i col : ℕ} (hir : i < st.1)
    (hlead : gf2LeadingCol ((st.2.getD i []).take cols) = some col) :
    st.2.find? (fun row => gf2LeadingCol (row.take cols) == some col) =
      some (st.2[i]'(lt_of_lt_of_le hir hinv.r_le)) := by
  have hi : i < st.2.length := lt_of_lt_of_le hir hinv.r_le
  obtain ⟨col', hcol', hlead', _, huniq'⟩ := (rref_lead_row hcols hinv i hi).1 hir
  have hceq : col = col' := by rw [hlead'] at hlead; exact (Option.some.inj hlead).symm
  subst hceq
  have hpred : (gf2LeadingCol (st.2[i].take cols) == some col) = true := by
    rw [List.getD_eq_getElem _ _ hi] at hlead; simpa using hlead
  cases hf : st.2.find? (fun row => gf2LeadingCol (row.take cols) == some col) with
  | none => exact ((List.find?_eq_none.mp hf st.2[i] (List.getElem_mem hi)) hpred).elim
  | some r0 =>
    obtain ⟨i', hi', rfl, _, _, hbit_i', _⟩ := rref_find?_some_spec hcols hinv hcol' hf
    have hi'_eq : i' = i := by
      by_contra hne
      rw [huniq' i' hi' hne] at hbit_i'; cases hbit_i'
    subst hi'_eq; rfl

private theorem rref_entry_eq_false_of_find?_some {W cols : ℕ} (hcols : cols ≤ W)
    {st : ℕ × List (List Bool)} (hinv : RrefInv W cols st) {i col j : ℕ} (hi : i < st.2.length)
    (hlead : gf2LeadingCol ((st.2.getD i []).take cols) = some col) (hj : j < cols) (hjne : j ≠ col)
    {r0 : List Bool}
    (hr0 : st.2.find? (fun row => gf2LeadingCol (row.take cols) == some j) = some r0) :
    (st.2[i]'hi).getD j false = false := by
  obtain ⟨i', hi', rfl, _, hlead', _, huniq'⟩ := rref_find?_some_spec hcols hinv hj hr0
  have hi'ne : i ≠ i' := by
    intro heq; subst heq; rw [hlead] at hlead'; exact hjne (Option.some.inj hlead').symm
  have h0 := huniq' i hi hi'ne
  rwa [List.getD_eq_getElem _ _ hi] at h0

/-! ### Exact Specifications: `gf2Solve_spec`, `gf2KernelBasis_spec`, `gf2PivotCols_spec` -/

/-- **Exact correctness of `gf2Solve`**: on any rectangular binary matrix `rows` (width `cols`)
and right-hand side `rhs` (with missing entries at indices `≥ rhs.length` read as `false` via
`rhs.getD i false`), `gf2Solve cols rows rhs` returns `some x` (`x.length = cols`) satisfying
`∀ i < rows.length, listDot (rows.getD i []) x = rhs.getD i false` iff consistent. -/
theorem gf2Solve_spec {cols : ℕ} {rows : List (List Bool)} {rhs : List Bool}
    (hW : ∀ row ∈ rows, row.length = cols) :
    (∀ x, gf2Solve cols rows rhs = some x →
      x.length = cols ∧ ∀ i < rows.length, listDot (rows.getD i []) x = rhs.getD i false) ∧
    (gf2Solve cols rows rhs = none →
      ∀ x : List Bool, x.length = cols →
        ∃ i < rows.length, listDot (rows.getD i []) x ≠ rhs.getD i false) := by
  set aug := (List.range rows.length).map fun i => (rows.getD i []).take cols ++ [rhs.getD i false]
  have haug_W : ∀ row ∈ aug, row.length = cols + 1 := by
    intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
    have hi_lt : i < rows.length := List.mem_range.mp hi
    have hri : (rows.getD i []).length = cols := by
      rw [List.getD_eq_getElem _ _ hi_lt]; exact hW _ (List.getElem_mem hi_lt)
    rw [List.length_append, List.length_take, hri, min_self]
    rfl
  have hinv := gf2Rref_invariant (W := cols + 1) (cols := cols) (by omega) haug_W
  set st := (List.range cols).foldl gf2ElimCol (0, aug)
  set rref := st.2
  have haug_dot : ∀ (r x : List Bool) (b : Bool), r.length = cols → x.length = cols →
      (listDot (r ++ [b]) (x ++ [true]) = false ↔ listDot r x = b) := by
    intro r x b hr hx
    have h1 : listDot (r ++ [b]) (x ++ [true]) = listDot r x + b := by
      rw [listDot_eq_sum_of_length (W := cols + 1) (by simp [hr]),
        listDot_eq_sum_of_length (W := cols) hr]
      rw [Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc]
      have hlast : ((r ++ [b]).getD cols false && (x ++ [true]).getD cols false) = b := by
        rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getD_eq_getElem _ _ (by simp [hx]),
          List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp [hr, hx]
      have hrest : (∑ j : Fin cols,
            ((r ++ [b]).getD j.val false && (x ++ [true]).getD j.val false)) =
          ∑ j : Fin cols, (r.getD j.val false && x.getD j.val false) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [List.getD_eq_getElem _ _ (by simp [hr]),
          List.getD_eq_getElem _ _ (by simp [hx]),
          List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
          List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      rw [Fin.val_last, hlast, hrest]
    rw [h1, Bool.add_eq_xor]; cases listDot r x <;> cases b <;> decide
  have hsol_iff : ∀ x : List Bool, x.length = cols →
      ((∀ row ∈ rref, listDot row (x ++ [true]) = false) ↔
        ∀ i < rows.length, listDot (rows.getD i []) x = rhs.getD i false) := by
    intro x hx
    rw [hinv.2.2.1 (x ++ [true])]
    constructor
    · intro h i hi
      have hri : (rows.getD i []).length = cols := by
        rw [List.getD_eq_getElem _ _ hi]; exact hW _ (List.getElem_mem hi)
      have hd := h _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      rw [List.take_of_length_le hri.le] at hd
      exact (haug_dot _ x _ hri hx).mp hd
    · intro h row hrow
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
      have hi_lt : i < rows.length := List.mem_range.mp hi
      have hri : (rows.getD i []).length = cols := by
        rw [List.getD_eq_getElem _ _ hi_lt]; exact hW _ (List.getElem_mem hi_lt)
      rw [List.take_of_length_le hri.le]
      exact (haug_dot _ x _ hri hx).mpr (h i hi_lt)
  have hlead_row := fun i hi => rref_lead_row (by omega : cols ≤ cols + 1) hinv.1 i hi
  simp only [gf2Solve]
  set cond := rref.any (fun row => !(row.take cols).any id && row.getD cols false)
  change (∀ x, (if cond then none else some _) = some x → _) ∧
    ((if cond then none else some _) = none → _)
  by_cases hinc : cond = true
  · simp only [hinc, ↓reduceIte]
    refine ⟨fun _ h => (nomatch h), fun _ x hx => ?_⟩
    by_contra hall
    push Not at hall
    have hrref_ok := (hsol_iff x hx).mpr hall
    obtain ⟨row, hrow_mem, hrow_bad⟩ := List.any_eq_true.mp hinc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hrow_bad
    have hrow_len : row.length = cols + 1 := hinv.1.rowLen row hrow_mem
    have hrow_zero : ∀ j < cols, row.getD j false = false := by
      intro j hj
      have hnf := hrow_bad.1 _ (List.getElem_mem (l := row.take cols) (n :=
        j) (by simp [hrow_len, hj]))
      simp only [id_eq, Bool.not_eq_true] at hnf
      rw [List.getD_eq_getElem _ _ (by omega)]
      simpa using hnf
    have hdot := hrref_ok row hrow_mem
    rw [listDot_eq_sum_of_length (W := cols + 1) hrow_len] at hdot
    rw [Fin.sum_univ_castSucc] at hdot
    dsimp only [Fin.val_castSucc] at hdot
    have hfold0 : (∑ j : Fin cols,
        (row.getD j.val false && (x ++ [true]).getD j.val false)) = false :=
      Finset.sum_eq_zero fun j _ => by rw [hrow_zero j.val j.isLt]; rfl
    have hlast : (row.getD cols false && (x ++ [true]).getD cols false) = true := by
      rw [hrow_bad.2, List.getD_eq_getElem _ _ (by simp [hx]),
        List.getElem_append_right (by omega)]
      simp [hx]
    rw [Fin.val_last, hlast, hfold0] at hdot
    simp at hdot
  · have hincF : cond = false := Bool.eq_false_iff.mpr hinc
    simp only [hincF, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun x hx_eq => ?_, fun h => (nomatch h)⟩
    injection hx_eq with hx_def
    subst hx_def
    have hx_len : ((List.range cols).map fun c =>
        match rref.find? (fun row => gf2LeadingCol (row.take cols) == some c) with
        | some row => row.getD cols false
        | none => false).length = cols := by simp
    refine ⟨hx_len, (hsol_iff _ hx_len).mp fun row hrow_mem => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow_mem
    set x := (List.range cols).map fun c =>
      match rref.find? (fun row => gf2LeadingCol (row.take cols) == some c) with
      | some row => row.getD cols false
      | none => false
    have hrow_len : rref[i].length = cols + 1 := hinv.1.rowLen _ (List.getElem_mem hi)
    rw [listDot_eq_sum_of_length (W := cols + 1) hrow_len]
    rw [Fin.sum_univ_castSucc]
    dsimp only [Fin.val_castSucc]
    have hlast_x : (x ++ [true]).getD cols false = true := by
      rw [List.getD_eq_getElem _ _ (by simp [hx_len]), List.getElem_append_right (by omega)]
      simp [hx_len]
    by_cases hir : i < st.1
    · obtain ⟨col, hcol, hlead_i, hbit_i, _⟩ := (hlead_row i hi).1 hir
      have hfind_col : rref.find? (fun row => gf2LeadingCol (row.take cols) == some col) =
          some rref[i] :=
        rref_find?_eq_some (by omega) hinv.1 hir hlead_i
      have hx_col : (x ++ [true]).getD col false = rref[i].getD cols false := by
        rw [List.getD_eq_getElem _ _ (by simp [hx_len]; omega),
          List.getElem_append_left (by omega)]
        simp [x, hfind_col]
      have hother_zero : ∀ j : Fin cols, j.val ≠ col →
          (rref[i].getD j.val false && (x ++ [true]).getD j.val false) = false := by
        intro j hjne
        have hxj : (x ++ [true]).getD j.val false =
            x[j.val]'(by rw [hx_len]; exact j.isLt) := by
          rw [List.getD_eq_getElem _ _ (by simp [hx_len]), List.getElem_append_left (by omega)]
        rw [hxj]
        simp only [x, List.getElem_map, List.getElem_range]
        cases hf : rref.find? (fun row => gf2LeadingCol (row.take cols) == some j.val) with
        | none => simp
        | some r0 =>
          rw [rref_entry_eq_false_of_find?_some (by omega) hinv.1 hi hlead_i j.isLt hjne hf]
          rfl
      have hfold_single : (∑ j : Fin cols,
            (rref[i].getD j.val false && (x ++ [true]).getD j.val false)) =
          rref[i].getD cols false := by
        rw [← Finset.insert_erase (Finset.mem_univ (⟨col, hcol⟩ : Fin cols)),
          Finset.sum_insert (Finset.notMem_erase _ _)]
        rw [Finset.sum_eq_zero (fun j hj => hother_zero j (fun h =>
          (Finset.ne_of_mem_erase hj) (Fin.ext h))), add_zero]
        rw [List.getD_eq_getElem _ _ hi] at hbit_i
        rw [hbit_i, hx_col]; rfl
      rw [Fin.val_last, hlast_x, hfold_single, Bool.and_true, Bool.add_eq_xor, Bool.xor_self]
    · have hir' : st.1 ≤ i := by omega
      have hzero_c : ∀ j < cols, rref[i].getD j false = false := fun j hj => by
        have h := (hlead_row i hi).2 hir' j hj
        rwa [List.getD_eq_getElem _ _ hi] at h
      have hlast0 : rref[i].getD cols false = false := by
        have hnot_bad : (!(rref[i].take cols).any id && rref[i].getD cols false) = false :=
          Bool.eq_false_iff.mpr
            (List.any_eq_false.mp (Bool.eq_false_iff.mpr hinc) rref[i] (List.getElem_mem hi))
        have hall_false : (rref[i].take cols).any id = false := by
          rw [List.any_eq_false]
          intro b hb
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
          have hjc : j < cols := by simp [hrow_len] at hj; omega
          have hget := hzero_c j hjc
          rw [List.getD_eq_getElem _ _ (by omega)] at hget
          simp [hget]
        rw [hall_false] at hnot_bad
        simpa using hnot_bad
      rw [Fin.val_last, hlast0, hlast_x, Bool.false_and, Bool.add_eq_xor, Bool.xor_false]
      exact Finset.sum_eq_zero (fun j _ => by rw [hzero_c j.val j.isLt]; rfl)

/-- **Exact basis specification of `gf2KernelBasis`**: on any rectangular binary matrix `rows`
of width `cols`, every returned vector lies in `ker rows`, the returned vectors span `ker rows`
(any `u` orthogonal to all of them is orthogonal to all of `ker rows`), and they are linearly
independent over `𝔽₂` (`RowsLinIndepOn (List.range cols) (gf2KernelBasis cols rows)`). -/
theorem gf2KernelBasis_spec {cols : ℕ} {rows : List (List Bool)}
    (hW : ∀ row ∈ rows, row.length = cols) :
    (∀ v ∈ gf2KernelBasis cols rows,
      v.length = cols ∧ ∀ row ∈ rows, listDot row v = false) ∧
    (∀ u : List Bool, u.length = cols →
      (∀ v ∈ gf2KernelBasis cols rows, listDot u v = false) →
      ∀ w : List Bool, w.length = cols →
        (∀ row ∈ rows, listDot row w = false) → listDot u w = false) ∧
    RowsLinIndepOn (List.range cols) (gf2KernelBasis cols rows) := by
  have hinv := gf2Rref_invariant (W := cols) (cols := cols) le_rfl hW
  set st := (List.range cols).foldl gf2ElimCol (0, rows)
  set rref := st.2
  have hlead_row : ∀ i < rref.length,
      (i < st.1 → ∃ col < cols,
        gf2LeadingCol (rref.getD i []) = some col ∧
        (rref.getD i []).getD col false = true ∧
        ∀ i' < rref.length, i' ≠ i → (rref.getD i' []).getD col false = false) ∧
      (st.1 ≤ i → ∀ j < cols, (rref.getD i []).getD j false = false) := fun i hi => by
    have h := rref_lead_row le_rfl hinv.1 i hi
    rwa [rref_take_eq hinv.1 hi] at h
  have hfind_piv : ∀ i (hir : i < st.1) (col : ℕ),
      gf2LeadingCol (rref[i]'(lt_of_lt_of_le hir hinv.1.r_le)) = some col →
      rref.find? (fun row => gf2LeadingCol row == some col) =
        some (rref[i]'(lt_of_lt_of_le hir hinv.1.r_le)) := by
    intro i hir col hlead
    have hi_lt : i < rref.length := lt_of_lt_of_le hir hinv.1.r_le
    rw [← rref_find?_take_eq hinv.1]
    exact rref_find?_eq_some le_rfl hinv.1 hir (by
      rwa [rref_take_eq hinv.1 hi_lt, List.getD_eq_getElem _ _ hi_lt])
  have hfree_find : ∀ f < cols,
      (!(rref.filterMap gf2LeadingCol).any (· == f)) = true ↔
        rref.find? (fun row => gf2LeadingCol row == some f) = none := by
    intro f _
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_filterMap, List.find?_eq_none,
      beq_iff_eq]
    constructor
    · intro h row hrow hlead; exact h f ⟨row, hrow, hlead⟩ rfl
    · intro h c ⟨row, hrow, hlead⟩ hcf; subst hcf; exact h row hrow hlead
  let mkVec : ℕ → List Bool := fun f =>
    (List.range cols).map fun c =>
      if c == f then true
      else match rref.find? (fun row => gf2LeadingCol row == some c) with
        | some row => row.getD f false
        | none => false
  have hpart1 : ∀ v ∈ gf2KernelBasis cols rows,
      v.length = cols ∧ ∀ row ∈ rows, listDot row v = false := by
    intro v hv
    simp only [gf2KernelBasis, gf2Rref, List.mem_map, List.mem_filter, List.mem_range] at hv
    obtain ⟨f, ⟨hf_lt, hf_free⟩, rfl⟩ := hv
    have hv_len : (mkVec f).length = cols := by simp [mkVec]
    refine ⟨hv_len, (hinv.2.2.1 (mkVec f)).mp fun row hrow => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    have hri_len : rref[i].length = cols := hinv.1.rowLen _ (List.getElem_mem hi)
    rw [listDot_eq_sum_of_length hri_len]
    by_cases hir : i < st.1
    · obtain ⟨col, hcol, hlead, hbit, _⟩ := (hlead_row i hi).1 hir
      have hlead_take : gf2LeadingCol ((rref.getD i []).take cols) = some col := by
        rwa [rref_take_eq hinv.1 hi]
      rw [List.getD_eq_getElem _ _ hi] at hlead hbit
      have hf_ne_col : f ≠ col := by
        intro heq; subst heq
        have hnone := (hfree_find f hf_lt).mp hf_free
        have hsome := hfind_piv i hir f hlead
        rw [hnone] at hsome; cases hsome
      have hvf_get : ∀ c : Fin cols, (mkVec f).getD c.val false =
          if c.val = f then true
          else match rref.find? (fun row => gf2LeadingCol row == some c.val) with
            | some r0 => r0.getD f false
            | none => false := fun c => by
        rw [List.getD_eq_getElem _ _ (by simp [mkVec, c.isLt])]; simp [mkVec]
      have hother : ∀ c : Fin cols, c.val ≠ col → c.val ≠ f →
          (rref[i].getD c.val false && (mkVec f).getD c.val false) = false := by
        intro c hc1 hc2
        rw [hvf_get c]
        simp only [hc2, ↓reduceIte]
        cases hfc : rref.find? (fun row => gf2LeadingCol row == some c.val) with
        | none => simp
        | some r0 =>
          rw [← rref_find?_take_eq hinv.1] at hfc
          rw [rref_entry_eq_false_of_find?_some le_rfl hinv.1 hi hlead_take c.isLt hc1 hfc]
          rfl
      have hcol_term : (rref[i].getD col false && (mkVec f).getD col false) =
          rref[i].getD f false := by
        rw [hbit, Bool.true_and, hvf_get ⟨col, hcol⟩]
        simp only [hf_ne_col.symm, ↓reduceIte, hfind_piv i hir col hlead]
      have hf_term : (rref[i].getD f false && (mkVec f).getD f false) = rref[i].getD f false := by
        rw [hvf_get ⟨f, hf_lt⟩]
        simp only [↓reduceIte, Bool.and_true]
      have hsplit : (Finset.univ : Finset (Fin cols)) =
          insert ⟨col, hcol⟩ (insert ⟨f, hf_lt⟩
            (((Finset.univ : Finset (Fin cols)).erase ⟨col, hcol⟩).erase ⟨f, hf_lt⟩)) := by
        ext c
        by_cases h1 : c = ⟨col, hcol⟩
        · subst h1; simp
        · by_cases h2 : c = ⟨f, hf_lt⟩
          · subst h2; simp
          · simp [h1, h2]
      have hnot1 : (⟨col, hcol⟩ : Fin cols) ∉ insert (⟨f, hf_lt⟩ : Fin cols)
          (((Finset.univ : Finset (Fin cols)).erase ⟨col, hcol⟩).erase ⟨f, hf_lt⟩) := by
        simp [Fin.ext_iff, hf_ne_col.symm]
      rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert (Finset.notMem_erase _ _),
        Finset.sum_eq_zero (fun c hc => hother c
          (fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Fin.ext h))
          (fun h => (Finset.ne_of_mem_erase hc) (Fin.ext h))),
        hcol_term, hf_term, add_zero, Bool.add_eq_xor, Bool.xor_self]
    · exact Finset.sum_eq_zero fun c _ => by
        have hz := (hlead_row i hi).2 (by omega) c.val c.isLt
        rw [List.getD_eq_getElem _ _ hi] at hz; rw [hz]; rfl
  have hpart3 : RowsLinIndepOn (List.range cols) (gf2KernelBasis cols rows) := by
    intro a ha
    ext k
    let freeCols := (List.range cols).filter fun f => !(rref.filterMap gf2LeadingCol).any (· == f)
    have hbasis_eq : gf2KernelBasis cols rows = freeCols.map mkVec := rfl
    have hk_fc : k.val < freeCols.length := by simpa [hbasis_eq] using k.isLt
    have hf_mem := List.getElem_mem hk_fc
    have hf_lt : freeCols[k.val] < cols := List.mem_range.mp (List.mem_filter.mp hf_mem).1
    have hf_free : !(rref.filterMap gf2LeadingCol).any (· == freeCols[k.val]) = true :=
      (List.mem_filter.mp hf_mem).2
    have hnd : freeCols.Nodup := List.nodup_range.filter _
    have hsum := ha freeCols[k.val] (List.mem_range.mpr hf_lt)
    rw [Finset.sum_eq_single k] at hsum
    · have hget : ((gf2KernelBasis cols rows).getD k.val []).getD freeCols[k.val] false =
          true := by
        rw [List.getD_eq_getElem _ _ k.isLt]
        simp only [hbasis_eq, List.getElem_map, mkVec]
        rw [List.getD_eq_getElem _ _ (by simp [hf_lt])]
        simp
      rw [hget] at hsum; simpa using hsum
    · intro k' _ hne
      have hk'_fc : k'.val < freeCols.length := by simpa [hbasis_eq] using k'.isLt
      have hne_col : freeCols[k'.val] ≠ freeCols[k.val] := fun heq =>
        hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq))
      have hget : ((gf2KernelBasis cols rows).getD k'.val []).getD freeCols[k.val] false =
          false := by
        rw [List.getD_eq_getElem _ _ k'.isLt]
        simp only [hbasis_eq, List.getElem_map, mkVec]
        rw [List.getD_eq_getElem _ _ (by simp [hf_lt])]
        simp [Ne.symm hne_col, (hfree_find _ hf_lt).mp hf_free]
      rw [hget]; simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨hpart1, ⟨fun u hu hbasis w hw hw_ker => ?_, hpart3⟩⟩
  have hw_rref := (hinv.2.2.1 w).mpr hw_ker
  let freeFin : Finset (Fin cols) := Finset.univ.filter fun f =>
    !(rref.filterMap gf2LeadingCol).any (· == f.val)
  have hw_coord : ∀ c : Fin cols,
      w.getD c.val false =
        ∑ f ∈ freeFin, (w.getD f.val false && (mkVec f.val).getD c.val false) := by
    intro c
    by_cases hcf : c ∈ freeFin
    · rw [← Finset.insert_erase hcf, Finset.sum_insert (Finset.notMem_erase _ _)]
      have hself : (mkVec c.val).getD c.val false = true := by
        rw [List.getD_eq_getElem _ _ (by simp [mkVec, c.isLt])]; simp [mkVec]
      have hrest0 : (∑ f ∈ freeFin.erase c,
            (w.getD f.val false && (mkVec f.val).getD c.val false)) = 0 :=
        Finset.sum_eq_zero fun f hf => by
          have hfc : f ≠ c := Finset.ne_of_mem_erase hf
          have hnone := (hfree_find c.val c.isLt).mp (Finset.mem_filter.mp hcf).2
          have hmk0 : (mkVec f.val).getD c.val false = false := by
            rw [List.getD_eq_getElem _ _ (by simp [mkVec, c.isLt])]
            simp [mkVec, Fin.val_ne_of_ne hfc.symm, hnone]
          rw [hmk0, Bool.and_false]; rfl
      rw [hself, Bool.and_true, hrest0, add_zero]
    · have hnotfree : ¬ (!(rref.filterMap gf2LeadingCol).any (· == c.val)) = true := by
        simpa [freeFin] using hcf
      have hsome : ∃ r0, rref.find? (fun row => gf2LeadingCol row == some c.val) = some r0 := by
        cases hf : rref.find? (fun row => gf2LeadingCol row == some c.val) with
        | none => exact (hnotfree ((hfree_find c.val c.isLt).mpr hf)).elim
        | some r0 => exact ⟨r0, rfl⟩
      obtain ⟨r0, hr0⟩ := hsome
      have hr0_take := (rref_find?_take_eq hinv.1 c.val).trans hr0
      obtain ⟨i, hi, rfl, _, hlead, hbit, _⟩ :=
        rref_find?_some_spec le_rfl hinv.1 c.isLt hr0_take
      have hdot := hw_rref rref[i] (List.getElem_mem hi)
      rw [listDot_eq_sum_of_length (hinv.1.rowLen _ (List.getElem_mem hi)),
        ← Finset.insert_erase (Finset.mem_univ c),
          Finset.sum_insert (Finset.notMem_erase _ _)] at hdot
      have hri_c : rref[i].getD c.val false = true := by rwa [← List.getD_eq_getElem _ _ hi]
      rw [hri_c, Bool.true_and] at hdot
      have hnonfree_zero : ∀ j : Fin cols, j ≠ c → j ∉ freeFin →
          (rref[i].getD j.val false && w.getD j.val false) = false := by
        intro j hjne hjnf
        have hsome_j : ∃ r1, rref.find? (fun row => gf2LeadingCol row == some j.val) = some r1 := by
          cases hf : rref.find? (fun row => gf2LeadingCol row == some j.val) with
          | none =>
            exact (hjnf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hfree_find j.val j.isLt).mpr hf⟩)).elim
          | some r1 => exact ⟨r1, rfl⟩
        obtain ⟨r1, hr1⟩ := hsome_j
        rw [← rref_find?_take_eq hinv.1] at hr1
        rw [rref_entry_eq_false_of_find?_some le_rfl hinv.1 hi hlead j.isLt
          (Fin.val_ne_of_ne hjne) hr1]
        rfl
      have hsub : freeFin ⊆ (Finset.univ : Finset (Fin cols)).erase c := fun f hf =>
        Finset.mem_erase.mpr ⟨fun h => hcf (h ▸ hf), Finset.mem_univ _⟩
      have hfold_restrict : (∑ j ∈ (Finset.univ : Finset (Fin cols)).erase c,
            (rref[i].getD j.val false && w.getD j.val false)) =
          ∑ f ∈ freeFin, (rref[i].getD f.val false && w.getD f.val false) := by
        have hzero_sdiff : (∑ j ∈ (Finset.univ : Finset (Fin cols)).erase c \ freeFin,
            (rref[i].getD j.val false && w.getD j.val false)) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [hnonfree_zero j (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hj).1)
              (Finset.mem_sdiff.mp hj).2]; rfl
        rw [← Finset.union_sdiff_of_subset hsub, Finset.sum_union Finset.disjoint_sdiff,
          hzero_sdiff, add_zero]
      rw [hfold_restrict] at hdot
      have hEq_xor : w.getD c.val false =
          ∑ f ∈ freeFin, (rref[i].getD f.val false && w.getD f.val false) := by
        cases h1 : w.getD c.val false <;>
          cases h2 : ∑ f ∈ freeFin, (rref[i].getD f.val false && w.getD f.val false) <;>
          simp_all
      rw [hEq_xor]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hfc : c.val ≠ f.val := fun h => hcf (Fin.ext h ▸ hf)
      have hmk : (mkVec f.val).getD c.val false = rref[i].getD f.val false := by
        rw [List.getD_eq_getElem _ _ (by simp [mkVec, c.isLt])]
        simp [mkVec, hfc, hr0]; rfl
      rw [hmk, Bool.and_comm]
  rw [listDot_eq_sum_of_length hu]
  have hcomm : (∑ c : Fin cols, (u.getD c.val false && w.getD c.val false)) =
      ∑ f ∈ freeFin, (w.getD f.val false && listDot u (mkVec f.val)) := by
    have hpt : ∀ c : Fin cols,
        (u.getD c.val false && w.getD c.val false) =
          ∑ f ∈ freeFin,
            (u.getD c.val false && (w.getD f.val false && (mkVec f.val).getD c.val false)) := by
      intro c; rw [hw_coord c, ← Bool.mul_eq_and, Finset.mul_sum]; simp only [Bool.mul_eq_and]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [listDot_eq_sum_of_length hu, ← Bool.mul_eq_and, Finset.mul_sum]
    simp only [Bool.mul_eq_and]
    refine Finset.sum_congr rfl fun c _ => ?_
    cases u.getD c.val false <;> cases w.getD f.val false <;>
      cases (mkVec f.val).getD c.val false <;> rfl
  rw [hcomm]
  refine Finset.sum_eq_zero fun f hf => ?_
  have hv_mem : mkVec f.val ∈ gf2KernelBasis cols rows := by
    simp only [gf2KernelBasis, gf2Rref, List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨f.val, ⟨f.isLt, (Finset.mem_filter.mp hf).2⟩, rfl⟩
  rw [hbasis _ hv_mem, Bool.and_false]; rfl

/-- **Exact specification of `gf2PivotCols`**: whenever a rectangular binary matrix `rows` of width
`cols` has linearly independent rows (`RowsLinIndepOn (List.range cols) rows`), the pivot-column
list `pivs = gf2PivotCols cols rows` has length `rows.length`, no duplicates, all entries `< cols`,
and `rows` restricted to `pivs` remains linearly independent (`RowsLinIndepOn pivs rows`)! -/
theorem gf2PivotCols_spec {cols : ℕ} {rows : List (List Bool)}
    (hW : ∀ row ∈ rows, row.length = cols) (hli : RowsLinIndepOn (List.range cols) rows) :
    let pivs := gf2PivotCols cols rows
    pivs.length = rows.length ∧
    pivs.Nodup ∧
    (∀ c ∈ pivs, c < cols) ∧
    RowsLinIndepOn pivs rows := by
  have hinv := gf2Rref_invariant (W := cols) (cols := cols) le_rfl hW
  set st := (List.range cols).foldl gf2ElimCol (0, rows)
  set rref := st.2
  have hrref_len : rref.length = rows.length := hinv.2.1
  have hli_rref : RowsLinIndepOn (List.range cols) rref :=
    (hinv.2.2.2 (List.range cols) fun c hc => List.mem_range.mp hc).mpr hli
  -- First show `st.1 = rref.length` (no zero rows in `rref`!).
  have hr_eq : st.1 = rref.length := by
    apply le_antisymm hinv.1.r_le
    by_contra hlt
    push Not at hlt
    let e : Fin rref.length → ZMod 2 := Pi.single ⟨st.1, hlt⟩ 1
    have he0 : e = 0 := hli_rref e fun c hc => by
      have hc_lt : c < cols := List.mem_range.mp hc
      have hzero := hinv.1.below_zero st.1 le_rfl hlt c hc_lt
      rw [Finset.sum_eq_single ⟨st.1, hlt⟩]
      · dsimp only [e]
        rw [Pi.single_eq_same, one_mul]
        change (if (st.2.getD st.1 []).getD c false then (1 : ZMod 2) else 0) = 0
        rw [hzero]
        rfl
      · intro i _ hi; simp [e, Pi.single_eq_of_ne hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h1 := congr_fun he0 ⟨st.1, hlt⟩
    simp [e] at h1
  -- Every row `i < rref.length` has a unique pivot column `pivFn i < cols`.
  have hpiv_row : ∀ i : Fin rref.length, ∃ col < cols,
      gf2LeadingCol rref[i.val] = some col ∧
      rref[i.val].getD col false = true ∧
      ∀ i' : Fin rref.length, i' ≠ i → rref[i'.val].getD col false = false := by
    intro i
    have hi_r : i.val < st.1 := by omega
    have h := (rref_lead_row le_rfl hinv.1 i.val i.isLt).1 hi_r
    rw [rref_take_eq hinv.1 i.isLt, List.getD_eq_getElem _ _ i.isLt] at h
    obtain ⟨col, hcol, hlead, hbit, huniq⟩ := h
    refine ⟨col, hcol, hlead, hbit, fun i' hne => ?_⟩
    have hu := huniq i'.val i'.isLt (fun h => hne (Fin.ext h))
    rwa [List.getD_eq_getElem _ _ i'.isLt] at hu
  choose pivFn hpiv_lt hpiv_lead hpiv_bit hpiv_zero using hpiv_row
  -- Show `gf2PivotCols cols rows = (List.finRange rref.length).map pivFn`!
  have hpivs_eq : gf2PivotCols cols rows = (List.finRange rref.length).map pivFn := by
    unfold gf2PivotCols gf2Rref
    change rref.filterMap gf2LeadingCol = (List.finRange rref.length).map pivFn
    have hfm : rref = (List.finRange rref.length).map (fun i => rref[i.val]) := by
      apply List.ext_getElem (by simp)
      intro i hi1 _; simp
    conv_lhs => rw [hfm]
    rw [List.filterMap_map]
    have hcomp : gf2LeadingCol ∘ (fun i : Fin rref.length => rref[i.val]) =
        Option.some ∘ pivFn := by
      funext i; exact hpiv_lead i
    rw [hcomp, ← List.filterMap_map, List.filterMap_some]
  have hpiv_inj : Function.Injective pivFn := by
    intro i₁ i₂ heq
    by_contra hne
    have h1 := hpiv_bit i₁
    have h0 := hpiv_zero i₂ i₁ hne
    rw [← heq] at h0
    rw [h0] at h1; cases h1
  have hpivs_lt : ∀ c ∈ gf2PivotCols cols rows, c < cols := by
    rw [hpivs_eq]
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact hpiv_lt i
  refine ⟨?_, ?_, hpivs_lt, ?_⟩
  · rw [hpivs_eq, List.length_map, List.length_finRange, hrref_len]
  · rw [hpivs_eq]
    exact (List.nodup_finRange rref.length).map hpiv_inj
  · rw [← hinv.2.2.2 _ hpivs_lt]
    intro a ha
    ext i
    have hmem : pivFn i ∈ gf2PivotCols cols rows := by
      rw [hpivs_eq]; exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hsum := ha (pivFn i) hmem
    rw [Finset.sum_eq_single i] at hsum
    · rw [List.getD_eq_getElem _ _ i.isLt, hpiv_bit i] at hsum
      simpa using hsum
    · intro i' _ hne
      rw [List.getD_eq_getElem _ _ i'.isLt, hpiv_zero i i' hne]
      simp
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Convert a `(cols, rows, rhs)` linear system into a `Cslib.Complexity.XORSAT.Dense.Input`,
using the same zero-fill convention for missing RHS entries (`rhs.getD i false`). -/
@[expose] def toXORSATDenseInput (cols : ℕ) (rows : List (List Bool)) (rhs : List Bool) :
    Cslib.Complexity.XORSAT.Dense.Input :=
  ⟨cols, (List.range rows.length).map fun i => ⟨rows.getD i [], rhs.getD i false⟩⟩

/-- Bridge to `Cslib.Complexity.XORSAT.Dense.decide`: `gf2Solve` returns a solution iff
`XORSAT.Dense.decide` accepts the corresponding dense XOR-SAT system. -/
theorem gf2Solve_isSome_iff_xorsatDense_decide {cols : ℕ} {rows : List (List Bool)}
    {rhs : List Bool} (hW : ∀ row ∈ rows, row.length = cols) :
    (gf2Solve cols rows rhs).isSome ↔
      Cslib.Complexity.XORSAT.Dense.decide (toXORSATDenseInput cols rows rhs) = true := by
  rw [Cslib.Complexity.XORSAT.Dense.decide_eq_true_iff]
  have hwidth : Cslib.Complexity.XORSAT.Dense.Width cols
      (toXORSATDenseInput cols rows rhs).rows := by
    intro e he
    simp only [toXORSATDenseInput, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    rw [List.getD_eq_getElem _ _ hi]
    exact hW _ (List.getElem_mem hi)
  have hspec := gf2Solve_spec (rhs := rhs) hW
  constructor
  · intro hsome
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hlen, hsol⟩ := hspec.1 x hx
    refine ⟨hwidth, x, hlen, fun e he => ?_⟩
    simp only [toXORSATDenseInput, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact hsol i hi
  · rintro ⟨_, x, hlen, hholds⟩
    cases hsol : gf2Solve cols rows rhs with
    | some _ => rfl
    | none =>
      obtain ⟨i, hi, hne⟩ := hspec.2 hsol x hlen
      have he : ⟨rows.getD i [], rhs.getD i false⟩ ∈
          (toXORSATDenseInput cols rows rhs).rows := by
        simp only [toXORSATDenseInput, List.mem_map, List.mem_range]
        exact ⟨i, hi, rfl⟩
      have heq := hholds _ he
      exact absurd heq hne

end Cslib.Algorithms.Lean.GF2Elimination
