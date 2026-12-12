/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Schensted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Range
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Defs.LinearOrder

import CslibFrontier.Foundations.Algebra.MvPolynomial.MonomialProd
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Computable Robinson–Schensted–Knuth Bijection, Viennot Symmetry, and Cauchy Identities

Pure-Mathlib, strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) development of the computable Robinson–Schensted–Knuth (RSK) and
dual RSK correspondences, Viennot shadow-line transpose symmetry, Frobenius–Young and involution
identities, and all-`CommRing` Cauchy and dual Cauchy identities on the shared
`YoungTableaux.Basic` (`YoungDiagram`, `FinSSYT`, `SYT`, `schurPoly`) and
`YoungTableaux.Schensted` row-bumping stack:

1. **Matrix, contingency, dual, and permutation RSK bijections:**
   `matrixBiword`, `rskMatrixEquiv` (with cell-for-cell agreement `rskMatrixEquiv_eq_foldl_insert`
   and weight preservation `rskMatrixEquiv_weights`), `rskContingencyEquiv`
   (`rskContingencyEquiv_eq_rskMatrixEquiv`), `dualRskMatrixEquiv`
   (`dualRskMatrixEquiv_weights`), and `rskPermEquiv`.
2. **Knuth–Viennot transpose symmetry, Frobenius–Young, involutions, and Cauchy identities:**
   Proves `rskMatrixEquiv_transpose`, `rskPermEquiv_eq_foldl_and_inv`,
   `frobenius_young_and_involution_card`, and all-`CommRing` `cauchy_schur_identity` and
   `dual_cauchy_schur_identity` directly on `YoungTableaux.schurPoly`.

## References

* [D. E. Knuth, *The Art of Computer Programming*, Vol. 3][Knuth1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
* G. de B. Robinson (1938); C. Schensted (1961); D. E. Knuth (1970); G. Viennot (1977)
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.RSK

open scoped BigOperators
open YoungTableaux

universe u

/-! ### 1. Matrix biwords, Q-tableau recording, and biword ↔ list-tableau bijection -/

/-- Row-major lexicographically sorted biword of a nonnegative integer matrix `A`. -/
@[expose] def matrixBiword {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun i =>
    (List.finRange n).flatMap fun j => List.replicate (A i j) (i, j)

section RskEngine

private def QMaxColLt {β : Type*} [LinearOrder β] (Q : List (List β)) (q : β) (cNew : ℕ) : Prop :=
  (∀ r ∈ Q, ∀ x ∈ r, x ≤ q) ∧
  ∀ (i : ℕ) (hi : i < Q.length) (c : ℕ) (hc : c < Q[i].length), Q[i][c] = q → c < cNew

private theorem appendAtRow_map_length {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hr : r ≤ Q.length) :
    (appendAtRow r q Q).map List.length =
      if h : r < Q.length then (Q.map List.length).set r (Q[r].length + 1)
      else Q.map List.length ++ [1] := by
  induction Q generalizing r with
  | nil =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    simp [appendAtRow]
  | cons rQ restQ ih =>
    cases r with
    | zero => simp [appendAtRow]
    | succ r' =>
      simp only [appendAtRow, List.map_cons, ih r' (Nat.le_of_succ_le_succ hr)]
      by_cases hlt : r' < restQ.length <;> simp [hlt]

private theorem appendAtRow_length {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hr : r ≤ Q.length) :
    (appendAtRow r q Q).length = if r < Q.length then Q.length else Q.length + 1 := by
  have h := congrArg List.length (appendAtRow_map_length r q Q hr)
  simp only [List.length_map] at h
  split_ifs at h ⊢ <;> simp at h <;> omega

private theorem appendAtRow_count {β : Type*} [DecidableEq β] (r : ℕ) (q : β) (Q : List (List β))
    (hr : r ≤ Q.length) (a : β) :
    ((appendAtRow r q Q).map (·.count a)).sum =
      (Q.map (·.count a)).sum + (if q = a then 1 else 0) := by
  induction Q generalizing r with
  | nil =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    by_cases h : q = a <;> simp [appendAtRow, h]
  | cons rQ restQ ih =>
    cases r with
    | zero =>
      simp only [appendAtRow, List.map_cons, List.sum_cons, List.count_append,
        List.count_singleton, beq_iff_eq]
      split_ifs <;> omega
    | succ r' =>
      simp only [appendAtRow, List.map_cons, List.sum_cons, ih r' (Nat.le_of_succ_le_succ hr)]
      omega

private theorem appendAtRow_getElem_of_ne {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hr : r ≤ Q.length) {i : ℕ} (hi : i < Q.length) (hne : i ≠ r) :
    (appendAtRow r q Q)[i]'(by rw [appendAtRow_length r q Q hr]; split_ifs <;> omega) = Q[i] := by
  induction Q generalizing r i with
  | nil => simp at hi
  | cons rQ restQ ih =>
    cases r with
    | zero =>
      cases i with
      | zero => exact absurd rfl hne
      | succ i' => rfl
    | succ r' =>
      cases i with
      | zero => rfl
      | succ i' =>
        exact ih r' (Nat.le_of_succ_le_succ hr) (Nat.lt_of_succ_lt_succ hi)
          (fun h => hne (congrArg Nat.succ h))

private theorem appendAtRow_getElem_eq_lt {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hr : r < Q.length) :
    (appendAtRow r q Q)[r]'(by
      rw [appendAtRow_length r q Q (le_of_lt hr), ite_eq_left hr]
      exact hr) = Q[r] ++ [q] := by
  induction Q generalizing r with
  | nil => simp at hr
  | cons rQ restQ ih =>
    cases r with
    | zero => rfl
    | succ r' => exact ih r' (Nat.lt_of_succ_lt_succ hr)

private theorem appendAtRow_getElem_eq_len {β : Type*} (q : β) (Q : List (List β)) :
    (appendAtRow Q.length q Q)[Q.length]'(by
      rw [appendAtRow_length Q.length q Q le_rfl, ite_eq_right (lt_irrefl _)]
      exact Nat.lt_succ_self _) = [q] := by
  induction Q with
  | nil => rfl
  | cons rQ restQ ih => exact ih

private theorem mem_appendAtRow {β : Type*} {r : ℕ} {q x : β} {Q : List (List β)}
    (hr : r ≤ Q.length) {row : List β} (hrow : row ∈ appendAtRow r q Q) (hx : x ∈ row) :
    x = q ∨ ∃ row' ∈ Q, x ∈ row' := by
  induction Q generalizing r row with
  | nil =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    simp only [appendAtRow, List.mem_singleton] at hrow
    subst hrow
    exact Or.inl (List.mem_singleton.mp hx)
  | cons rQ restQ ih =>
    cases r with
    | zero =>
      simp only [appendAtRow, List.mem_cons] at hrow
      rcases hrow with rfl | hrow'
      · rcases List.mem_append.mp hx with hx1 | hx2
        · exact Or.inr ⟨rQ, List.mem_cons_self, hx1⟩
        · exact Or.inl (List.mem_singleton.mp hx2)
      · exact Or.inr ⟨row, List.mem_cons_of_mem _ hrow', hx⟩
    | succ r' =>
      simp only [appendAtRow, List.mem_cons] at hrow
      rcases hrow with rfl | hrow'
      · exact Or.inr ⟨row, List.mem_cons_self, hx⟩
      · rcases ih (Nat.le_of_succ_le_succ hr) hrow' hx with rfl | ⟨row', hmem', hx'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨row', List.mem_cons_of_mem _ hmem', hx'⟩

private theorem appendAtRow_validTab {β : Type*} [LinearOrder β] {r cNew : ℕ} {q : β}
    {Q : List (List β)} (hQ : ValidTab true Q) (hr : r ≤ Q.length)
    (hsh : IsPartitionList ((appendAtRow r q Q).map List.length))
    (hcNew : cNew = if h : r < Q.length then Q[r].length else 0)
    (hmax : QMaxColLt Q q cNew) :
    ValidTab true (appendAtRow r q Q) := by
  have hQ'_len := appendAtRow_length r q Q hr
  refine ⟨hsh, ?_, ?_⟩
  · intro row hrow
    rw [List.mem_iff_getElem] at hrow
    obtain ⟨i, hi, rfl⟩ := hrow
    by_cases hir : i = r
    · subst hir
      by_cases hlt : i < Q.length
      · rw [appendAtRow_getElem_eq_lt i q Q hlt, List.pairwise_append]
        refine ⟨hQ.right.left Q[i] (List.getElem_mem _), by simp, fun x hx y hy => ?_⟩
        rw [List.mem_singleton.mp hy]
        exact hmax.left Q[i] (List.getElem_mem _) x hx
      · have heq : i = Q.length := by omega
        subst heq
        rw [appendAtRow_getElem_eq_len]
        simp
    · have hiQ : i < Q.length := by split_ifs at hQ'_len <;> omega
      rw [appendAtRow_getElem_of_ne r q Q hr hiQ hir]
      exact hQ.right.left Q[i] (List.getElem_mem _)
  · intro i hi1 hi2 c hc1 hc2
    by_cases hi1r : i + 1 = r
    · have hiQ : i < Q.length := by omega
      have htop : (appendAtRow r q Q)[i]'hi1 = Q[i] :=
        appendAtRow_getElem_of_ne r q Q hr hiQ (by omega)
      have hcol_new_q : (appendAtRow r q Q)[i + 1][c]'hc2 = q → c = cNew →
          colRel true ((appendAtRow r q Q)[i][c]'hc1) ((appendAtRow r q Q)[i + 1][c]'hc2) := by
        intro hbot_c hceq
        have htop_le : (Q[i][c]'(htop ▸ hc1)) ≤ q :=
          hmax.left Q[i] (List.getElem_mem _) _ (List.getElem_mem _)
        have htop_ne : (Q[i][c]'(htop ▸ hc1)) ≠ q := fun heq => by
          have := hmax.right i hiQ c (htop ▸ hc1) heq
          omega
        simpa only [colRel, ↓reduceIte, hbot_c, htop] using lt_of_le_of_ne htop_le htop_ne
      by_cases hlt : r < Q.length
      · have hbot : (appendAtRow r q Q)[i + 1]'hi2 = Q[r] ++ [q] := by
          subst hi1r
          exact appendAtRow_getElem_eq_lt (i + 1) q Q hlt
        have hc_le : c ≤ Q[r].length := by
          rw [hbot, List.length_append, List.length_singleton] at hc2
          omega
        have hcNew_eq : cNew = Q[r].length := by simpa [hlt] using hcNew
        rcases eq_or_lt_of_le hc_le with hceq | hclt
        · exact hcol_new_q (by simp [hbot, hceq]) (by omega)
        · have hbot_c : (appendAtRow r q Q)[i + 1][c]'hc2 = Q[r][c]'hclt := by
            simp [hbot, List.getElem_append_left hclt]
          have hcol : colRel true (Q[i][c]'(htop ▸ hc1)) (Q[r][c]'hclt) := by
            subst hi1r
            exact hQ.right.right i hiQ hlt c (htop ▸ hc1) hclt
          simpa only [hbot_c, htop] using hcol
      · have hreq : r = Q.length := by omega
        have hbot : (appendAtRow r q Q)[i + 1]'hi2 = [q] := by
          subst hi1r
          simpa only [hreq] using appendAtRow_getElem_eq_len q Q
        have hc0 : c = 0 := by
          rw [hbot, List.length_singleton] at hc2
          omega
        have hcNew_eq : cNew = 0 := by simpa [hlt] using hcNew
        exact hcol_new_q (by simp [hbot, hc0]) (by omega)
    · have hi2Q : i + 1 < Q.length := by split_ifs at hQ'_len <;> omega
      have hbot : (appendAtRow r q Q)[i + 1]'hi2 = Q[i + 1] :=
        appendAtRow_getElem_of_ne r q Q hr hi2Q hi1r
      have hc_bot : c < Q[i + 1].length := hbot ▸ hc2
      have hc_topQ : c < Q[i].length :=
        lt_of_lt_of_le hc_bot (validTab_row_len_ge hQ (Nat.le_succ i) hi2Q)
      have hcol := hQ.right.right i (by omega) hi2Q c hc_topQ hc_bot
      by_cases hir : i = r
      · have htop : (appendAtRow r q Q)[i]'hi1 = Q[i] ++ [q] := by
          subst hir
          exact appendAtRow_getElem_eq_lt i q Q (by omega)
        have htop_c : (appendAtRow r q Q)[i][c]'hc1 = Q[i][c]'hc_topQ := by
          simp [htop, List.getElem_append_left hc_topQ]
        simpa only [htop_c, hbot] using hcol
      · have htop : (appendAtRow r q Q)[i]'hi1 = Q[i] :=
          appendAtRow_getElem_of_ne r q Q hr (by omega) hir
        simpa only [htop, hbot] using hcol

private def maxRowIdx {β : Type*} [LinearOrder β] : List (List β) → Option (ℕ × β)
  | [] => none
  | r :: rest =>
    match r.getLast?, maxRowIdx rest with
    | none, m => m.map fun p => (p.fst + 1, p.snd)
    | some x, none => some (0, x)
    | some x, some (idx, y) =>
      if y ≤ x then some (0, x) else some (idx + 1, y)

private theorem maxRowIdx_spec {β : Type*} [LinearOrder β] (Q : List (List β))
    (hQ : ValidTab true Q) (hne : Q ≠ []) :
    ∃ r q, maxRowIdx Q = some (r, q) ∧
      ∃ hr : r < Q.length,
        (Q[r]'hr).getLast? = some q ∧
        (∀ row ∈ Q, ∀ x ∈ row, x ≤ q) ∧
        (∀ (i : ℕ) (hi : i < r), ∀ x ∈ Q[i]'(lt_trans hi hr), x < q) ∧
        (∀ h : r + 1 < Q.length, Q[r + 1].length < (Q[r]'hr).length) := by
  have hcore : ∀ (L : List (List β)),
      (∀ row ∈ L, row ≠ [] ∧ row.Pairwise (· ≤ ·)) → L ≠ [] →
      ∃ r q, maxRowIdx L = some (r, q) ∧
        ∃ hr : r < L.length,
          (L[r]'hr).getLast? = some q ∧
          (∀ row ∈ L, ∀ x ∈ row, x ≤ q) ∧
          (∀ (i : ℕ) (hi : i < r), ∀ x ∈ L[i]'(lt_trans hi hr), x < q) := by
    intro L
    induction L with
    | nil => exact fun _ h => absurd rfl h
    | cons r0 rest ih =>
      intro hall _
      obtain ⟨hr0_ne, hr0_pw⟩ := hall r0 List.mem_cons_self
      let x0 := r0.getLast hr0_ne
      have hx0_last : r0.getLast? = some x0 := List.getLast?_eq_some_getLast hr0_ne
      have hr0_le : ∀ x ∈ r0, x ≤ x0 := by
        intro x hx
        rw [← List.dropLast_append_getLast hr0_ne] at hr0_pw hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact (List.pairwise_append.mp hr0_pw).right.right x hx1 x0 List.mem_cons_self
        · exact le_of_eq (List.mem_singleton.mp hx2)
      cases rest with
      | nil =>
        refine ⟨0, x0, by simp [maxRowIdx, hx0_last], by simp, hx0_last, fun row hrow x hx => ?_,
          fun _ hi => by omega⟩
        rw [List.mem_singleton.mp hrow] at hx
        exact hr0_le x hx
      | cons r1 rest1 =>
        obtain ⟨r', q', hmax', hr', hlast', hle', hlt'⟩ :=
          ih (fun row hrow => hall row (List.mem_cons_of_mem _ hrow)) (List.cons_ne_nil _ _)
        have hmax_step : maxRowIdx (r0 :: r1 :: rest1) =
            if q' ≤ x0 then some (0, x0) else some (r' + 1, q') := by
          unfold maxRowIdx
          rw [hx0_last, hmax']
        by_cases hqx : q' ≤ x0
        · refine ⟨0, x0, by simp [hmax_step, hqx], by simp, hx0_last,
            fun row hrow x hx => ?_, fun _ hi => by omega⟩
          rcases List.mem_cons.mp hrow with rfl | hrow'
          · exact hr0_le x hx
          · exact (hle' row hrow' x hx).trans hqx
        · have hxq : x0 < q' := lt_of_not_ge hqx
          refine ⟨r' + 1, q', by simp [hmax_step, hqx],
            Nat.succ_lt_succ hr', hlast', fun row hrow x hx => ?_, fun i hi x hx => ?_⟩
          · rcases List.mem_cons.mp hrow with rfl | hrow'
            · exact (hr0_le x hx).trans (le_of_lt hxq)
            · exact hle' row hrow' x hx
          · cases i with
            | zero => exact lt_of_le_of_lt (hr0_le x hx) hxq
            | succ i' => exact hlt' i' (Nat.lt_of_succ_lt_succ hi) x hx
  have hall : ∀ row ∈ Q, row ≠ [] ∧ row.Pairwise (· ≤ ·) := fun row hrow =>
    ⟨List.ne_nil_of_length_pos (hQ.left.right row.length (List.mem_map_of_mem hrow)),
     hQ.right.left row hrow⟩
  obtain ⟨r, q, hmax, hr, hlast, hle, hlt⟩ := hcore Q hall hne
  refine ⟨r, q, hmax, hr, hlast, hle, hlt, fun hr1 => ?_⟩
  rcases eq_or_lt_of_le (validTab_row_len_ge hQ (Nat.le_succ r) hr1) with heq | hlt_len
  · exfalso
    have hr_pos : 1 ≤ (Q[r]'hr).length :=
      hQ.left.right _ (List.mem_map_of_mem (List.getElem_mem hr))
    have hc : (Q[r]'hr).length - 1 < (Q[r]'hr).length := by omega
    have hc1 : (Q[r]'hr).length - 1 < (Q[r + 1]'hr1).length := by
      rw [heq]
      omega
    have hqr : (Q[r]'hr)[(Q[r]'hr).length - 1]'hc = q := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hc] at hlast
      exact Option.some.inj hlast
    have hcol := hQ.right.right r hr hr1 ((Q[r]'hr).length - 1) hc hc1
    have hle_q := hle (Q[r + 1]'hr1) (List.getElem_mem hr1) _ (List.getElem_mem hc1)
    exact not_lt_of_ge hle_q (hqr ▸ hcol)
  · exact hlt_len

private theorem maxRowIdx_appendAtRow {β : Type*} [LinearOrder β] (r cNew : ℕ) (q : β)
    (Q : List (List β)) (hQ : ValidTab true Q) (hr : r ≤ Q.length)
    (hsh : IsPartitionList ((appendAtRow r q Q).map List.length))
    (hcNew : cNew = if h : r < Q.length then Q[r].length else 0)
    (hmax : QMaxColLt Q q cNew) :
    maxRowIdx (appendAtRow r q Q) = some (r, q) := by
  have hQ' := appendAtRow_validTab hQ hr hsh hcNew hmax
  have hlen' := appendAtRow_length r q Q hr
  have hne' : appendAtRow r q Q ≠ [] := List.ne_nil_of_length_pos (by split_ifs at hlen' <;> omega)
  obtain ⟨r', q', hmax', hr', hlast', hle', hlt', _⟩ := maxRowIdx_spec (appendAtRow r q Q) hQ' hne'
  have hr_lt' : r < (appendAtRow r q Q).length := by split_ifs at hlen' <;> omega
  have hr_last : ((appendAtRow r q Q)[r]'hr_lt').getLast? = some q := by
    by_cases hltQ : r < Q.length
    · rw [appendAtRow_getElem_eq_lt r q Q hltQ]
      simp
    · have hreq : r = Q.length := by omega
      subst hreq
      rw [appendAtRow_getElem_eq_len]
      simp
  have hq_mem : q ∈ (appendAtRow r q Q)[r]'hr_lt' := List.mem_of_getLast? hr_last
  have hq'_mem : q' ∈ (appendAtRow r q Q)[r']'hr' := List.mem_of_getLast? hlast'
  have hq'_le : q' ≤ q := by
    rcases mem_appendAtRow hr (List.getElem_mem hr') hq'_mem with rfl | ⟨row', hrow', hq'_in⟩
    · exact le_rfl
    · exact hmax.left row' hrow' q' hq'_in
  have hq_eq : q' = q := le_antisymm hq'_le (hle' _ (List.getElem_mem hr_lt') q hq_mem)
  subst q'
  have hr_eq : r' = r := by
    rcases lt_trichotomy r' r with hlt1 | heq1 | hgt1
    · exfalso
      have hr'Q : r' < Q.length := by omega
      have hr'_eq : (appendAtRow r q Q)[r']'hr' = Q[r'] :=
        appendAtRow_getElem_of_ne r q Q hr hr'Q (ne_of_lt hlt1)
      have hr'_pos : 1 ≤ Q[r'].length := hQ.left.right _ (List.mem_map_of_mem (List.getElem_mem _))
      have hc : Q[r'].length - 1 < Q[r'].length := by omega
      have hlast_val : Q[r'][Q[r'].length - 1]'hc = q := by
        rw [hr'_eq, List.getLast?_eq_getElem?, List.getElem?_eq_getElem hc] at hlast'
        exact Option.some.inj hlast'
      have hlt_c := hmax.right r' hr'Q (Q[r'].length - 1) hc hlast_val
      have hle_sh := validTab_row_len_ge hQ' (le_of_lt hlt1) hr_lt'
      have hlen_r : ((appendAtRow r q Q)[r]'hr_lt').length = cNew + 1 := by
        by_cases hltQ : r < Q.length
        · rw [appendAtRow_getElem_eq_lt r q Q hltQ, List.length_append, List.length_singleton]
          simp [hcNew, hltQ]
        · have hreq : r = Q.length := by omega
          subst hreq
          rw [appendAtRow_getElem_eq_len, List.length_singleton]
          simp [hcNew]
      rw [hr'_eq, hlen_r] at hle_sh
      omega
    · exact heq1
    · exact absurd (hlt' r hgt1 q hq_mem) (lt_irrefl q)
  subst r'
  exact hmax'

private def popCornerRow {α : Type*} : ℕ → List (List α) → List (List α)
  | _, [] => []
  | 0, r :: rest => if r.length ≤ 1 then rest else r.dropLast :: rest
  | k + 1, r :: rest => r :: popCornerRow k rest

private theorem popCornerRow_appendAtRow {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hpos : ∀ row ∈ Q, 1 ≤ row.length) (hr : r ≤ Q.length) :
    popCornerRow r (appendAtRow r q Q) = Q := by
  induction Q generalizing r with
  | nil =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    simp [appendAtRow, popCornerRow]
  | cons rQ restQ ih =>
    cases r with
    | zero =>
      have hrQ : 1 ≤ rQ.length := hpos rQ List.mem_cons_self
      have hnot : ¬ (rQ ++ [q]).length ≤ 1 := by
        simp only [List.length_append, List.length_singleton]
        omega
      simp only [appendAtRow, popCornerRow, hnot, ↓reduceIte,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil q []), List.dropLast_singleton,
        List.append_nil]
    | succ r' =>
      simp only [appendAtRow, popCornerRow]
      rw [ih r' (fun row h => hpos row (List.mem_cons_of_mem _ h)) (Nat.le_of_succ_le_succ hr)]

/-! #### Biword ↔ valid list-tableau pair bijection -/

private def biwordRel {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (x y : β × α) : Prop :=
  x.fst < y.fst ∨ (x.fst = y.fst ∧ rowRel strict x.snd y.snd)

private theorem biwordRel_fst_le {α β : Type*} [LinearOrder α] [LinearOrder β] {strict : Bool}
    {x y : β × α} (h : biwordRel strict x y) : x.fst ≤ y.fst :=
  h.elim le_of_lt fun h => le_of_eq h.left

private theorem biwordRel_trans {α β : Type*} [LinearOrder α] [LinearOrder β] {strict : Bool}
    {x y z : β × α} (h1 : biwordRel strict x y) (h2 : biwordRel strict y z) :
    biwordRel strict x z := by
  rcases h1 with hlt1 | ⟨heq1, hr1⟩ <;> rcases h2 with hlt2 | ⟨heq2, hr2⟩
  · exact Or.inl (lt_trans hlt1 hlt2)
  · exact Or.inl (heq2 ▸ hlt1)
  · exact Or.inl (heq1.symm ▸ hlt2)
  · exact Or.inr ⟨heq1.trans heq2, rowRel_trans hr1 hr2⟩

private def foldRsk {α β : Type*} [LinearOrder α] (strict : Bool) (bw : List (β × α)) :
    List (List α) × List (List β) :=
  bw.foldl (fun (acc : List (List α) × List (List β)) qp =>
    rskInsertStep strict acc.fst acc.snd qp.fst qp.snd) ([], [])

private def rskUninsertStep {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (P : List (List α)) (Q : List (List β)) :
    Option ((List (List α) × List (List β)) × (β × α)) :=
  match maxRowIdx Q with
  | none => none
  | some (r, q) =>
    match unbumpFromRow strict r P with
    | none => none
    | some (P₀, p) => some ((P₀, popCornerRow r Q), (q, p))

private def unfoldRskAux {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool) :
    ℕ → List (List α) → List (List β) → List (β × α)
  | 0, _, _ => []
  | k + 1, P, Q =>
    match rskUninsertStep strict P Q with
    | none => []
    | some ((P₀, Q₀), qp) => unfoldRskAux strict k P₀ Q₀ ++ [qp]

private theorem foldRsk_append_singleton {α β : Type*} [LinearOrder α] (strict : Bool)
    (bw : List (β × α)) (qp : β × α) :
    foldRsk strict (bw ++ [qp]) =
      rskInsertStep strict (foldRsk strict bw).fst (foldRsk strict bw).snd qp.fst qp.snd := by
  simp [foldRsk, List.foldl_append]

private theorem popCornerRow_spec {β : Type*} [LinearOrder β] (r : ℕ) (Q : List (List β))
    (hQ : ValidTab true Q) (hr : r < Q.length)
    (hcorn : ∀ h : r + 1 < Q.length, Q[r + 1].length < (Q[r]'hr).length)
    {q : β} (hlast : (Q[r]'hr).getLast? = some q) :
    ValidTab true (popCornerRow r Q) ∧
    appendAtRow r q (popCornerRow r Q) = Q ∧
    ((popCornerRow r Q).map List.length =
      if (Q[r]'hr).length ≤ 1 then Q.dropLast.map List.length
      else (Q.map List.length).set r ((Q[r]'hr).length - 1)) ∧
    (∀ row ∈ popCornerRow r Q, ∀ x ∈ row, ∃ row' ∈ Q, x ∈ row') ∧
    (∀ (i : ℕ) (hi : i < r) (hi' : i < (popCornerRow r Q).length),
      (popCornerRow r Q)[i]'hi' = Q[i]'(lt_trans hi hr)) := by
  induction r generalizing Q with
  | zero =>
    cases Q with
    | nil => simp at hr
    | cons rQ restQ =>
      have hrQ_pos : 1 ≤ rQ.length := hQ.left.right rQ.length (by simp)
      have hrQ_ne : rQ ≠ [] := List.ne_nil_of_length_pos hrQ_pos
      have hlast_eq : rQ.getLast hrQ_ne = q := by
        simp only [List.getElem_cons_zero] at hlast
        rw [List.getLast?_eq_some_getLast hrQ_ne] at hlast
        exact Option.some.inj hlast
      have hsplit : rQ.dropLast ++ [q] = rQ := hlast_eq ▸ List.dropLast_append_getLast hrQ_ne
      by_cases hlen1 : rQ.length ≤ 1
      · have hrest_nil : restQ = [] := validTab_tail_eq_nil_of_corner hQ hlen1 hcorn
        have hrQ_eq : rQ = [q] := by
          have : rQ.dropLast = [] :=
            List.eq_nil_of_length_eq_zero (List.length_dropLast.trans (Nat.sub_eq_zero_of_le hlen1))
          simpa [this] using hsplit.symm
        subst hrest_nil
        exact ⟨by simpa [popCornerRow, hlen1] using validTab_nil (α := β) true,
          by simp [popCornerRow, appendAtRow, hrQ_eq], by simp [popCornerRow, hlen1],
          fun _ h => by simp [popCornerRow, hlen1] at h, fun _ hi => by omega⟩
      · have hrestQ : ValidTab true restQ := validTab_tail hQ
        have hdl_pw : rQ.dropLast.Pairwise (rowRel true) :=
          (List.pairwise_append.mp (hsplit.symm ▸ hQ.right.left rQ List.mem_cons_self)).left
        refine ⟨?_, by simp [popCornerRow, hlen1, appendAtRow, hsplit],
          by simp [popCornerRow, hlen1], fun row hrow x hx => ?_, fun _ hi => by omega⟩
        · simp only [popCornerRow, hlen1, ↓reduceIte]
          refine validTab_cons hrestQ (List.length_dropLast.symm ▸ by omega) hdl_pw (fun h0 => ?_)
            (fun h0 c hc1 hc2 => ?_)
          · have hlt := hcorn (Nat.succ_lt_succ h0)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_dropLast]
              at hlt ⊢
            omega
          · have hclt' : c < rQ.length := by
              simp only [List.length_dropLast] at hc1
              omega
            have h01 := hQ.right.right 0 (by simp) (Nat.succ_lt_succ h0) c hclt' hc2
            simpa only [List.getElem_dropLast, List.getElem_cons_zero,
              List.getElem_cons_succ] using h01
        · simp only [popCornerRow, hlen1, ↓reduceIte, List.mem_cons] at hrow
          rcases hrow with rfl | hrow'
          · exact ⟨rQ, List.mem_cons_self, hsplit ▸ List.mem_append_left _ hx⟩
          · exact ⟨row, List.mem_cons_of_mem _ hrow', hx⟩
  | succ r' ih =>
    cases Q with
    | nil => simp at hr
    | cons rQ restQ =>
      have hr' : r' < restQ.length := Nat.lt_of_succ_lt_succ hr
      have hrestQ : ValidTab true restQ := validTab_tail hQ
      have hcorn' : ∀ h : r' + 1 < restQ.length, restQ[r' + 1].length < (restQ[r']'hr').length :=
        fun h => hcorn (Nat.succ_lt_succ h)
      obtain ⟨hval', happ', hsh', hmem', hlt'⟩ := ih restQ hrestQ hr' hcorn' hlast
      have h0_lt : 0 < restQ.length := Nat.zero_lt_of_lt hr'
      have hhead_sub : ∀ h0' : 0 < (popCornerRow r' restQ).length,
          (popCornerRow r' restQ)[0]'h0' =
            if r' = 0 then (restQ[0]'h0_lt).dropLast else restQ[0]'h0_lt := fun h0' => by
        cases r' with
        | zero =>
          cases restQ with
          | nil => simp at h0_lt
          | cons r1 rest1 =>
            simp only [popCornerRow] at h0' ⊢
            split_ifs with h1
            · exfalso
              have hnil : rest1 = [] := validTab_tail_eq_nil_of_corner hrestQ h1 hcorn'
              subst hnil
              simp [h1] at h0'
            · rfl
        | succ r'' =>
          simpa using hlt' 0 (Nat.zero_lt_succ r'') h0'
      refine ⟨?_, by simp [popCornerRow, appendAtRow, happ'], ?_, fun row hrow x hx => ?_,
        fun i hi hi' => ?_⟩
      · simp only [popCornerRow]
        refine validTab_cons hval' (hQ.left.right rQ.length (by simp))
          (hQ.right.left rQ List.mem_cons_self) (fun h0' => ?_) (fun h0' c hc1 hc2 => ?_)
        · rw [hhead_sub h0']
          have hle01 := validTab_row_len_ge hQ (Nat.zero_le 1) (Nat.succ_lt_succ h0_lt)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hle01
          split_ifs
          · simp only [List.length_dropLast]
            omega
          · exact hle01
        · have hc_r0 : c < (restQ[0]'h0_lt).length := by
            rw [hhead_sub h0'] at hc2
            split_ifs at hc2
            · simp only [List.length_dropLast] at hc2
              omega
            · exact hc2
          have hrow0 : ((popCornerRow r' restQ)[0]'h0')[c]'hc2 = (restQ[0]'h0_lt)[c]'hc_r0 := by
            simp only [hhead_sub h0']
            split_ifs
            · exact List.getElem_dropLast _
            · rfl
          have h01 := hQ.right.right 0 (by simp) (Nat.succ_lt_succ h0_lt) c hc1 hc_r0
          simpa only [List.getElem_cons_zero, List.getElem_cons_succ, hrow0] using h01
      · simp only [popCornerRow, List.map_cons, hsh', List.getElem_cons_succ]
        by_cases h1 : (restQ[r']'hr').length ≤ 1
        · simp [h1, List.dropLast_cons_of_ne_nil (List.ne_nil_of_length_pos h0_lt)]
        · simp [h1]
      · simp only [popCornerRow, List.mem_cons] at hrow
        rcases hrow with rfl | hrow'
        · exact ⟨row, List.mem_cons_self, hx⟩
        · obtain ⟨row', hrow'_in, hx'⟩ := hmem' row hrow' x hx
          exact ⟨row', List.mem_cons_of_mem _ hrow'_in, hx'⟩
      · cases i with
        | zero => rfl
        | succ i' => exact hlt' i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

private theorem getElem_length_of_map_length_eq {α β : Type*} {Q : List (List β)}
    {P : List (List α)} (hsh : Q.map List.length = P.map List.length)
    {k : ℕ} (hkQ : k < Q.length) (hkP : k < P.length) :
    (Q[k]'hkQ).length = (P[k]'hkP).length := by
  have h := congrArg (fun L => L[k]?) hsh
  simp only [List.getElem?_map, List.getElem?_eq_getElem hkQ, List.getElem?_eq_getElem hkP,
    Option.map_some, Option.some.injEq] at h
  exact h

private theorem foldRsk_spec {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (bw : List (β × α)) (hbw : bw.Pairwise (biwordRel strict)) :
    let pq := foldRsk strict bw
    ValidTab strict pq.fst ∧ ValidTab true pq.snd ∧
    pq.snd.map List.length = pq.fst.map List.length ∧
    (pq.fst.map List.length).sum = bw.length ∧
    (∀ a : α, (pq.fst.map (·.count a)).sum = (bw.map Prod.snd).count a) ∧
    (∀ b : β, (pq.snd.map (·.count b)).sum = (bw.map Prod.fst).count b) ∧
    (∀ (q : β) (p : α), (∀ qp ∈ bw, biwordRel strict qp (q, p)) →
      QMaxColLt pq.snd q (insertPos strict pq.fst p).snd) ∧
    unfoldRskAux strict bw.length pq.fst pq.snd = bw := by
  induction bw using List.reverseRecOn with
  | nil =>
    exact ⟨validTab_nil strict, validTab_nil true, rfl, rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ _ => ⟨fun _ h => by simp [foldRsk] at h, fun _ hi => by simp [foldRsk] at hi⟩, rfl⟩
  | append_singleton bw₀ qp ih =>
    rcases qp with ⟨q, p⟩
    have hbw_split := List.pairwise_append.mp hbw
    have hall_qp : ∀ x ∈ bw₀, biwordRel strict x (q, p) :=
      fun x hx => hbw_split.right.right x hx (q, p) List.mem_cons_self
    obtain ⟨hP, hQ, hsh, hlen_sum, hcntP, hcntQ, hmax_fn, hunfold⟩ := ih hbw_split.left
    let P := (foldRsk strict bw₀).fst
    let Q := (foldRsk strict bw₀).snd
    have hsh_PQ : Q.map List.length = P.map List.length := hsh
    have hlen_PQ : Q.length = P.length := by
      have := congrArg List.length hsh_PQ
      simpa using this
    have hstep : foldRsk strict (bw₀ ++ [(q, p)]) =
        (insertP strict P p, appendAtRow (insertPos strict P p).fst q Q) := by
      rw [foldRsk_append_singleton, rskInsertStep_eq strict P Q hlen_PQ q p]
    obtain ⟨hP', hr_le, hr_lt, hr_eq, hcntP'⟩ := insertP_spec strict P p hP
    let rIns := (insertPos strict P p).fst
    have hsh' : (appendAtRow rIns q Q).map List.length = (insertP strict P p).map List.length := by
      rw [appendAtRow_map_length rIns q Q (by omega)]
      by_cases hlt : rIns < P.length
      · have hltQ : rIns < Q.length := by omega
        obtain ⟨hc_eq, hmap_eq⟩ := hr_lt hlt
        have hlen_row : (Q[rIns]'hltQ).length = (P[rIns]'hlt).length :=
          getElem_length_of_map_length_eq hsh_PQ hltQ hlt
        rw [dite_eq_left hltQ, hsh_PQ, hlen_row, hmap_eq, hc_eq]
      · have hltQ : ¬ rIns < Q.length := by omega
        rw [dite_eq_right hltQ, hsh_PQ, (hr_eq (by omega)).right]
    have hcNew : (insertPos strict P p).snd =
        if h : rIns < Q.length then Q[rIns].length else 0 := by
      by_cases hlt : rIns < P.length
      · have hltQ : rIns < Q.length := by omega
        rw [dite_eq_left hltQ, getElem_length_of_map_length_eq hsh_PQ hltQ hlt]
        exact (hr_lt hlt).left
      · have hltQ : ¬ rIns < Q.length := by omega
        rw [dite_eq_right hltQ]
        exact (hr_eq (by omega)).left
    have hmaxQ : QMaxColLt Q q (insertPos strict P p).snd := hmax_fn q p hall_qp
    have hQ' : ValidTab true (appendAtRow rIns q Q) :=
      appendAtRow_validTab hQ (by omega) (hsh'.symm ▸ hP'.left) hcNew hmaxQ
    have hsum' : ((insertP strict P p).map List.length).sum = (bw₀ ++ [(q, p)]).length := by
      rw [insertP_sum_length strict P p, hlen_sum, List.length_append, List.length_singleton]
    have hmax_next : ∀ (q' : β) (p' : α),
        (∀ x ∈ bw₀ ++ [(q, p)], biwordRel strict x (q', p')) →
        QMaxColLt (appendAtRow rIns q Q) q' (insertPos strict (insertP strict P p) p').snd := by
      intro q' p' hall'
      have hrel_last : biwordRel strict (q, p) (q', p') :=
        hall' (q, p) (List.mem_append_right _ List.mem_cons_self)
      have hQ'_len := appendAtRow_length rIns q Q (by omega)
      have hle_q : ∀ row ∈ appendAtRow rIns q Q, ∀ x ∈ row, x ≤ q := by
        intro row hrow x hx
        rcases mem_appendAtRow (by omega) hrow hx with rfl | ⟨row', hrow', hx'⟩
        · exact le_rfl
        · exact hmaxQ.left row' hrow' x hx'
      have hq_le_q' : q ≤ q' := biwordRel_fst_le hrel_last
      refine ⟨fun row hrow x hx => (hle_q row hrow x hx).trans hq_le_q', fun i hi c hc hval => ?_⟩
      rcases hrel_last with hq_lt | ⟨rfl, hp_rel⟩
      · exact absurd hq_lt
          (not_lt_of_ge (hval ▸ hle_q _ (List.getElem_mem hi) _ (List.getElem_mem hc)))
      · have hc_lt_c' := (insertPos_path_comparison strict P p p' hP hp_rel).right
        by_cases hir : i = rIns
        · subst i
          by_cases hltQ : rIns < Q.length
          · rw [appendAtRow_getElem_eq_lt rIns q Q hltQ, List.length_append,
              List.length_singleton] at hc
            simp only [hltQ, ↓reduceDIte] at hcNew
            omega
          · have heqQ : rIns = Q.length := by omega
            have hrow_s : (appendAtRow rIns q Q)[rIns]'hi = [q] := by
              simpa only [heqQ] using appendAtRow_getElem_eq_len q Q
            rw [hrow_s, List.length_singleton] at hc
            simp only [hltQ, ↓reduceDIte] at hcNew
            omega
        · have hiQ : i < Q.length := by split_ifs at hQ'_len <;> omega
          have hrow_eq : (appendAtRow rIns q Q)[i]'hi = Q[i] :=
            appendAtRow_getElem_of_ne rIns q Q (by omega) hiQ hir
          have hvalQ : (Q[i]'hiQ)[c]'(hrow_eq ▸ hc) = q := by
            simpa [hrow_eq] using hval
          exact lt_trans (hmaxQ.right i hiQ c (hrow_eq ▸ hc) hvalQ) hc_lt_c'
    have hunstep : rskUninsertStep strict (insertP strict P p) (appendAtRow rIns q Q) =
        some ((P, Q), (q, p)) := by
      unfold rskUninsertStep
      rw [maxRowIdx_appendAtRow _ _ q Q hQ (by omega) (hsh'.symm ▸ hP'.left) hcNew hmaxQ]
      dsimp only
      rw [unbumpFromRow_insertP strict P p hP]
      dsimp only
      rw [popCornerRow_appendAtRow _ q Q (fun r hr => hQ.left.right _ (List.mem_map_of_mem hr))
        (by omega)]
    rw [hstep]
    refine ⟨hP', hQ', hsh', hsum', fun a => ?_, fun b => ?_, hmax_next, ?_⟩
    · rw [hcntP' a, hcntP a, List.map_append, List.map_singleton, List.count_append,
        List.count_singleton]
      simp [beq_iff_eq]
    · rw [appendAtRow_count _ q Q (by omega) b, hcntQ b, List.map_append, List.map_singleton,
        List.count_append, List.count_singleton]
      simp [beq_iff_eq]
    · rw [List.length_append, List.length_singleton]
      unfold unfoldRskAux
      rw [hunstep]
      exact congrArg (· ++ [(q, p)]) hunfold

private theorem unfoldRsk_spec {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (N : ℕ) (P : List (List α)) (Q : List (List β))
    (hP : ValidTab strict P) (hQ : ValidTab true Q)
    (hsh : Q.map List.length = P.map List.length) (hN : (P.map List.length).sum = N) :
    let bw := unfoldRskAux strict N P Q
    bw.length = N ∧ bw.Pairwise (biwordRel strict) ∧ foldRsk strict bw = (P, Q) := by
  have hcorn_trans : ∀ {P1 : List (List α)} {Q1 : List (List β)} {r1 : ℕ}
      (hsh1 : Q1.map List.length = P1.map List.length) (hrQ1 : r1 < Q1.length)
      (hrP1 : r1 < P1.length),
      (∀ h : r1 + 1 < Q1.length, Q1[r1 + 1].length < (Q1[r1]'hrQ1).length) →
      ∀ h : r1 + 1 < P1.length, P1[r1 + 1].length < (P1[r1]'hrP1).length := by
    intro P1 Q1 r1 hsh1 hrQ1 hrP1 hcorn1 h
    have hlen1 : Q1.length = P1.length := by
      have := congrArg List.length hsh1
      simpa using this
    have hlt := hcorn1 (by omega)
    rw [getElem_length_of_map_length_eq hsh1 (by omega) h,
      getElem_length_of_map_length_eq hsh1 hrQ1 hrP1] at hlt
    exact hlt
  induction N generalizing P Q with
  | zero =>
    have hP_nil : P = [] := by
      cases P with
      | nil => rfl
      | cons rP restP =>
        have hrP := hP.left.right rP.length (by simp)
        simp only [List.map_cons, List.sum_cons] at hN
        omega
    have hQ_nil : Q = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hsh
      simpa [hP_nil] using this)
    subst hP_nil hQ_nil
    exact ⟨rfl, List.Pairwise.nil, rfl⟩
  | succ N ih =>
    have hP_ne : P ≠ [] := fun h0 => by
      subst h0
      simp at hN
    have hlen_QP : Q.length = P.length := by
      have := congrArg List.length hsh
      simpa using this
    have hQ_ne : Q ≠ [] := fun h0 =>
      hP_ne (List.eq_nil_of_length_eq_zero (by simpa [h0] using hlen_QP.symm))
    obtain ⟨r, q, hmax, hrQ, hlast, hleQ, hltQ, hcornQ⟩ := maxRowIdx_spec Q hQ hQ_ne
    have hrP : r < P.length := by omega
    have hcornP := hcorn_trans hsh hrQ hrP hcornQ
    obtain ⟨P₀, p, hubP, hP₀_val, hinsP, hposP, hrelP⟩ :=
      unbumpFromRow_spec strict r P hP hrP hcornP
    obtain ⟨hQ₀_val, happQ, hshQ₀, hmemQ₀, hltQ₀⟩ :=
      popCornerRow_spec r Q hQ hrQ hcornQ hlast
    let Q₀ := popCornerRow r Q
    have hsh₀ : Q₀.map List.length = P₀.map List.length := by
      have hshP := insertP_spec strict P₀ p hP₀_val
      rw [hinsP, hposP] at hshP
      have hrP_len := getElem_length_of_map_length_eq hsh hrQ hrP
      rw [hshQ₀]
      by_cases hlen1 : (Q[r]'hrQ).length ≤ 1
      · simp only [hlen1, ↓reduceIte]
        have hlen1P : (P[r]'hrP).length = 1 := by
          have := hP.left.right _ (List.mem_map_of_mem (List.getElem_mem hrP))
          omega
        have hr_eq_P₀ : r = P₀.length := by
          by_contra hne
          have hlt_P₀ : r < P₀.length := lt_of_le_of_ne hshP.right.left hne
          have hlen_set : (P[r]'hrP).length - 1 = (P₀[r]'hlt_P₀).length :=
            (hshP.right.right.left hlt_P₀).left
          have hpos_P₀ : 1 ≤ (P₀[r]'hlt_P₀).length :=
            hP₀_val.left.right _ (List.mem_map_of_mem (List.getElem_mem hlt_P₀))
          omega
        have hmap_P := (hshP.right.right.right.left hr_eq_P₀).right
        have hdrop : (P.map List.length).dropLast = P₀.map List.length := by
          rw [hmap_P, List.dropLast_append_of_ne_nil (List.cons_ne_nil 1 []),
            List.dropLast_singleton, List.append_nil]
        rw [← hdrop, ← hsh, List.map_dropLast]
      · simp only [hlen1, ↓reduceIte]
        have hr_lt_P₀ : r < P₀.length := by
          by_contra hge
          have h0 :=
            (hshP.right.right.right.left (le_antisymm hshP.right.left (not_lt.mp hge))).left
          omega
        obtain ⟨hc_eq, hmap_P⟩ := hshP.right.right.left hr_lt_P₀
        rw [hsh, hmap_P, List.set_set, hrP_len]
        have hP₀_r : (P₀.map List.length)[r]'(by simpa using hr_lt_P₀) = (P[r]'hrP).length - 1 := by
          simp [← hc_eq]
        rw [← hP₀_r, List.set_getElem_self]
    have hN₀ : (P₀.map List.length).sum = N := by
      have h1 := insertP_sum_length strict P₀ p
      rw [hinsP, hN] at h1
      omega
    obtain ⟨hbw₀_len, hbw₀_pw, hbw₀_fold⟩ := ih P₀ Q₀ hP₀_val hQ₀_val hsh₀ hN₀
    have hunfold_eq : unfoldRskAux strict (N + 1) P Q =
        unfoldRskAux strict N P₀ Q₀ ++ [(q, p)] := by
      simp [unfoldRskAux, rskUninsertStep, hmax, hubP, Q₀]
    have hlen_Q₀P₀ : Q₀.length = P₀.length := by
      have := congrArg List.length hsh₀
      simpa using this
    refine ⟨by rw [hunfold_eq, List.length_append, List.length_singleton, hbw₀_len], ?_, by
      rw [hunfold_eq, foldRsk_append_singleton, hbw₀_fold,
        rskInsertStep_eq strict P₀ Q₀ hlen_Q₀P₀ q p, hinsP, hposP, happQ]⟩
    rw [hunfold_eq, List.pairwise_append]
    refine ⟨hbw₀_pw, by simp, fun qp₁ hqp₁ qp₂ hqp₂ => ?_⟩
    rw [List.mem_singleton.mp hqp₂]
    cases hN_cases : N with
    | zero =>
      subst hN_cases
      simp [unfoldRskAux] at hqp₁
    | succ N' =>
      have hP₀_ne : P₀ ≠ [] := fun h0 => by
        subst h0
        simp [hN_cases] at hN₀
      have hQ₀_ne : Q₀ ≠ [] := fun h0 =>
        hP₀_ne (List.eq_nil_of_length_eq_zero (by simpa [h0] using hlen_Q₀P₀.symm))
      obtain ⟨r₁, q₁, hmax₁, hrQ₁, hlast₁, _, _, hcornQ₁⟩ := maxRowIdx_spec Q₀ hQ₀_val hQ₀_ne
      have hrP₁ : r₁ < P₀.length := by omega
      obtain ⟨P₁, p₁, hubP₁, _, _, _, _⟩ :=
        unbumpFromRow_spec strict r₁ P₀ hP₀_val hrP₁ (hcorn_trans hsh₀ hrQ₁ hrP₁ hcornQ₁)
      have hbw₀_split : unfoldRskAux strict N P₀ Q₀ =
          unfoldRskAux strict N' P₁ (popCornerRow r₁ Q₀) ++ [(q₁, p₁)] := by
        simp [hN_cases, unfoldRskAux, rskUninsertStep, hmax₁, hubP₁]
      have hrel_last : biwordRel strict (q₁, p₁) (q, p) := by
        have hq₁_mem : q₁ ∈ Q₀[r₁]'hrQ₁ := List.mem_of_getLast? hlast₁
        obtain ⟨row', hrow', hq₁_in⟩ := hmemQ₀ (Q₀[r₁]'hrQ₁) (List.getElem_mem hrQ₁) q₁ hq₁_mem
        rcases lt_or_eq_of_le (hleQ row' hrow' q₁ hq₁_in) with hlt | rfl
        · exact Or.inl hlt
        · refine Or.inr ⟨rfl, hrelP r₁ P₁ p₁ ?_ hubP₁⟩
          by_contra hlt_r
          have hr₁_lt : r₁ < r := not_le.mp hlt_r
          rw [hltQ₀ r₁ hr₁_lt hrQ₁] at hq₁_mem
          exact lt_irrefl q₁ (hltQ r₁ hr₁_lt q₁ hq₁_mem)
      rw [hbw₀_split] at hqp₁ hbw₀_pw
      rcases List.mem_append.mp hqp₁ with h1 | h2
      · exact biwordRel_trans
          ((List.pairwise_append.mp hbw₀_pw).right.right qp₁ h1 (q₁, p₁) List.mem_cons_self)
          hrel_last
      · rw [List.mem_singleton.mp h2]
        exact hrel_last

private abbrev ValidTabPair (strict : Bool) (m n N : ℕ) : Type :=
  { pq : List (List (Fin n)) × List (List (Fin m)) //
      ValidTab strict pq.fst ∧ ValidTab true pq.snd ∧
      pq.snd.map List.length = pq.fst.map List.length ∧
      (pq.fst.map List.length).sum = N }

private def biwordToTabEquiv (strict : Bool) (m n N : ℕ) :
    { bw : List (Fin m × Fin n) // bw.length = N ∧ bw.Pairwise (biwordRel strict) } ≃
      ValidTabPair strict m n N where
  toFun bw :=
    let h := foldRsk_spec strict bw.val bw.property.right
    ⟨foldRsk strict bw.val, h.left, h.right.left, h.right.right.left,
      h.right.right.right.left.trans bw.property.left⟩
  invFun pq :=
    let h := unfoldRsk_spec strict N pq.val.fst pq.val.snd
      pq.property.left pq.property.right.left pq.property.right.right.left
      pq.property.right.right.right
    ⟨unfoldRskAux strict N pq.val.fst pq.val.snd, h.left, h.right.left⟩
  left_inv bw := by
    apply Subtype.ext
    have h :=
      (foldRsk_spec strict bw.val bw.property.right).right.right.right.right.right.right.right
    simpa [bw.property.left] using h
  right_inv pq := by
    apply Subtype.ext
    exact (unfoldRsk_spec strict N pq.val.fst pq.val.snd
      pq.property.left pq.property.right.left pq.property.right.right.left
      pq.property.right.right.right).right.right

/-! #### Matrix ↔ biword and list-tableau ↔ SSYT equivalences -/

private theorem list_eq_of_pairwise_biwordRel_true_of_count_eq {m n : ℕ}
    {l₁ l₂ : List (Fin m × Fin n)}
    (h₁ : l₁.Pairwise (biwordRel true)) (h₂ : l₂.Pairwise (biwordRel true))
    (hcnt : ∀ p : Fin m × Fin n, l₁.count p = l₂.count p) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have hc := hcnt b
      simp at hc
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have hc := hcnt a
      simp at hc
    | cons b bs =>
      have ha_in : a ∈ b :: bs := List.count_pos_iff.mp (by rw [← hcnt a]; simp)
      have hb_in : b ∈ a :: as := List.count_pos_iff.mp (by rw [hcnt b]; simp)
      have hab : a = b := by
        have hle1 : biwordRel true a b := by
          rcases List.mem_cons.mp hb_in with rfl | hb'
          · exact Or.inr ⟨rfl, le_rfl⟩
          · exact (List.pairwise_cons.mp h₁).left b hb'
        have hle2 : biwordRel true b a := by
          rcases List.mem_cons.mp ha_in with rfl | ha'
          · exact Or.inr ⟨rfl, le_rfl⟩
          · exact (List.pairwise_cons.mp h₂).left a ha'
        rcases hle1 with h1 | ⟨hf1, hs1⟩ <;> rcases hle2 with h2 | ⟨hf2, hs2⟩
        · exact absurd (lt_trans h1 h2) (lt_irrefl _)
        · exact absurd (hf2 ▸ h1) (lt_irrefl _)
        · exact absurd (hf1 ▸ h2) (lt_irrefl _)
        · exact Prod.ext hf1 (le_antisymm hs1 hs2)
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp h₁).right (List.pairwise_cons.mp h₂).right fun p => ?_
      have hc := hcnt p
      simp only [List.count_cons] at hc
      omega

private theorem list_eq_of_pairwise_biwordRel_false_of_mem_iff {m n : ℕ}
    {l₁ l₂ : List (Fin m × Fin n)}
    (h₁ : l₁.Pairwise (biwordRel false)) (h₂ : l₂.Pairwise (biwordRel false))
    (hmem : ∀ p : Fin m × Fin n, p ∈ l₁ ↔ p ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b bs =>
      have ha_in : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
      have hb_in : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
      have hab : a = b := by
        by_contra hne
        have h1 : biwordRel false a b :=
          (List.pairwise_cons.mp h₁).left b ((List.mem_cons.mp hb_in).resolve_left (Ne.symm hne))
        have h2 : biwordRel false b a :=
          (List.pairwise_cons.mp h₂).left a ((List.mem_cons.mp ha_in).resolve_left hne)
        rcases h1 with hlt1 | ⟨hf1, hs1⟩ <;> rcases h2 with hlt2 | ⟨hf2, hs2⟩
        · exact lt_irrefl _ (lt_trans hlt1 hlt2)
        · exact lt_irrefl _ (hf2 ▸ hlt1)
        · exact lt_irrefl _ (hf1 ▸ hlt2)
        · exact lt_irrefl _ (lt_trans hs1 hs2)
      subst hab
      congr 1
      have ha_not_as : a ∉ as := fun h => by
        rcases (List.pairwise_cons.mp h₁).left a h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
      have ha_not_bs : a ∉ bs := fun h => by
        rcases (List.pairwise_cons.mp h₂).left a h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
      refine ih (List.pairwise_cons.mp h₁).right (List.pairwise_cons.mp h₂).right fun p => ?_
      by_cases hpa : p = a
      · subst hpa
        exact ⟨fun h => absurd h ha_not_as, fun h => absurd h ha_not_bs⟩
      · simpa only [List.mem_cons, hpa, false_or] using hmem p

private theorem list_sum_map_finRange {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (fun i : Fin m => f i.succ))

private theorem matrixBiword_count {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (j : Fin n) :
    (matrixBiword A).count (i, j) = A i j := by
  unfold matrixBiword
  rw [List.count_flatMap, list_sum_map_finRange, Finset.sum_eq_single i]
  · dsimp only [Function.comp_def]
    rw [List.count_flatMap, list_sum_map_finRange, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      have hne : (i, j') ≠ (i, j) := fun h => hj' (Prod.ext_iff.mp h).right
      simp [List.count_replicate, hne]
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro i' _ hi'
    dsimp only [Function.comp_def]
    rw [List.count_flatMap, list_sum_map_finRange]
    refine Finset.sum_eq_zero fun j' _ => ?_
    have hne : (i', j') ≠ (i, j) := fun h => hi' (Prod.ext_iff.mp h).left
    simp [List.count_replicate, hne]
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem matrixBiword_length {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    (matrixBiword A).length = ∑ i : Fin m, ∑ j : Fin n, A i j := by
  unfold matrixBiword
  rw [List.length_flatMap, list_sum_map_finRange]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.length_flatMap, list_sum_map_finRange]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private theorem matrixBiword_pairwise {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    (matrixBiword A).Pairwise (biwordRel true) := by
  unfold matrixBiword
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, (List.pairwise_lt_finRange m).imp fun {i₁ i₂} hi x hx y hy => ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun j _ => List.pairwise_replicate.mpr (Or.inr (Or.inr ⟨rfl, le_rfl⟩)),
      (List.pairwise_lt_finRange n).imp fun {j₁ j₂} hj x hx y hy => ?_⟩
    rw [(List.mem_replicate.mp hx).right, (List.mem_replicate.mp hy).right]
    exact Or.inr ⟨rfl, le_of_lt hj⟩
  · rcases List.mem_flatMap.mp hx with ⟨j₁, _, hx⟩
    rcases List.mem_flatMap.mp hy with ⟨j₂, _, hy⟩
    rw [(List.mem_replicate.mp hx).right, (List.mem_replicate.mp hy).right]
    exact Or.inl hi

private theorem list_count_eq_sum_fin {m n : ℕ} (bw : List (Fin m × Fin n)) :
    ∑ i : Fin m, ∑ j : Fin n, bw.count (i, j) = bw.length := by
  induction bw with
  | nil => simp
  | cons p rest ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih]
    have h1 : ∑ i : Fin m, ∑ j : Fin n, (if (p == (i, j)) = true then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single p.fst]
      · rw [Finset.sum_eq_single p.snd]
        · simp
        · intro j _ hj
          simp [beq_iff_eq, Prod.ext_iff, Ne.symm hj]
        · exact fun h => absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [beq_iff_eq, Prod.ext_iff, Ne.symm hi]
      · exact fun h => absurd (Finset.mem_univ _) h
    omega

private theorem list_map_count_eq_sum {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype γ] (e : α ≃ γ × β) (bw : List α) (b : β) :
    (bw.map (fun x => (e x).snd)).count b = ∑ c : γ, bw.count (e.symm (c, b)) := by
  induction bw with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.count_cons, Finset.sum_add_distrib, ih]
    congr 1
    by_cases hpb : (e p).snd = b
    · rw [Finset.sum_eq_single (e p).fst]
      · have hp : e.symm ((e p).fst, b) = p := hpb ▸ e.symm_apply_apply p
        simp [hp, hpb]
      · intro c _ hc
        have hne : p ≠ e.symm (c, b) := fun h => hc (by
          have := congrArg (fun x => (e x).fst) h
          simpa using this.symm)
        simp [beq_iff_eq, hne]
      · exact fun h => absurd (Finset.mem_univ _) h
    · have h0 : ∑ c : γ, (if (p == e.symm (c, b)) = true then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => by
          have hne : p ≠ e.symm (c, b) := fun h => hpb (by
            have := congrArg (fun x => (e x).snd) h
            simpa using this)
          simp [beq_iff_eq, hne]
      rw [h0]
      simp [beq_iff_eq, hpb]

private theorem matrixBiword_map_snd_count {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) :
    ((matrixBiword A).map Prod.snd).count j = ∑ i : Fin m, A i j := by
  have h := list_map_count_eq_sum (Equiv.refl (Fin m × Fin n)) (matrixBiword A) j
  simpa only [Equiv.refl_apply, Equiv.refl_symm] using
    h.trans (Finset.sum_congr rfl fun i _ => matrixBiword_count A i j)

private theorem matrixBiword_map_fst_count {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) :
    ((matrixBiword A).map Prod.fst).count i = ∑ j : Fin n, A i j := by
  have h := list_map_count_eq_sum (Equiv.prodComm (Fin m) (Fin n)) (matrixBiword A) i
  simpa only [Equiv.prodComm_apply, Prod.snd_swap, Equiv.prodComm_symm, Prod.swap_prod_mk] using
    h.trans (Finset.sum_congr rfl fun j _ => matrixBiword_count A i j)

private def matrixBiwordEquiv (m n N : ℕ) :
    { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N } ≃
      { bw : List (Fin m × Fin n) // bw.length = N ∧ bw.Pairwise (biwordRel true) } where
  toFun A := ⟨matrixBiword A.val, (matrixBiword_length A.val).trans A.property,
    matrixBiword_pairwise A.val⟩
  invFun bw := ⟨fun i j => bw.val.count (i, j),
    (list_count_eq_sum_fin bw.val).trans bw.property.left⟩
  left_inv A := Subtype.ext (funext fun i => funext fun j => matrixBiword_count A.val i j)
  right_inv bw := Subtype.ext (list_eq_of_pairwise_biwordRel_true_of_count_eq
    (matrixBiword_pairwise _) bw.property.right fun ⟨i, j⟩ => matrixBiword_count _ i j)

private def boolMatrixBiword {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun i =>
    (List.finRange n).filterMap fun j => if B i j then some (i, j) else none

private theorem mem_boolMatrixBiword_iff {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) :
    (i, j) ∈ boolMatrixBiword B ↔ B i j = true := by
  unfold boolMatrixBiword
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  refine ⟨?_, fun hb => ⟨i, j, by simp [hb]⟩⟩
  rintro ⟨i', j', h⟩
  split_ifs at h with hb
  rcases Prod.ext_iff.mp (Option.some.inj h) with ⟨rfl, rfl⟩
  exact hb

private theorem boolMatrixBiword_pairwise {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool) :
    (boolMatrixBiword B).Pairwise (biwordRel false) := by
  unfold boolMatrixBiword
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, (List.pairwise_lt_finRange m).imp fun {i₁ i₂} hi x hx y hy => ?_⟩
  · rw [List.pairwise_filterMap]
    exact (List.pairwise_lt_finRange n).imp fun {j₁ j₂} hj x hx y hy => by
      split_ifs at hx hy
      rw [← Option.some.inj hx, ← Option.some.inj hy]
      exact Or.inr ⟨rfl, hj⟩
  · rcases List.mem_filterMap.mp hx with ⟨j₁, _, hx⟩
    rcases List.mem_filterMap.mp hy with ⟨j₂, _, hy⟩
    split_ifs at hx hy
    rw [← Option.some.inj hx, ← Option.some.inj hy]
    exact Or.inl hi

private theorem boolMatrixBiword_nodup {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool) :
    (boolMatrixBiword B).Nodup :=
  (boolMatrixBiword_pairwise B).imp fun {x y} h hxy => by
    subst hxy
    rcases h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt

private theorem boolMatrixBiword_length {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool) :
    (boolMatrixBiword B).length =
      (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card := by
  have h1 : (boolMatrixBiword B).toFinset =
      Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true := by
    ext ⟨i, j⟩
    simp [mem_boolMatrixBiword_iff]
  rw [← h1, List.toFinset_card_of_nodup (boolMatrixBiword_nodup B)]

private theorem boolMatrixBiword_map_snd_count {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool)
    (j : Fin n) :
    ((boolMatrixBiword B).map Prod.snd).count j =
      (Finset.univ.filter fun i : Fin m => B i j = true).card := by
  have h := list_map_count_eq_sum (Equiv.refl (Fin m × Fin n)) (boolMatrixBiword B) j
  simp only [Equiv.refl_apply, Equiv.refl_symm] at h
  rw [h, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(boolMatrixBiword_nodup B).count]
  simp [mem_boolMatrixBiword_iff]

private theorem boolMatrixBiword_map_fst_count {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) :
    ((boolMatrixBiword B).map Prod.fst).count i =
      (Finset.univ.filter fun j : Fin n => B i j = true).card := by
  have h := list_map_count_eq_sum (Equiv.prodComm (Fin m) (Fin n)) (boolMatrixBiword B) i
  simp only [Equiv.prodComm_apply, Prod.snd_swap, Equiv.prodComm_symm, Prod.swap_prod_mk] at h
  rw [h, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(boolMatrixBiword_nodup B).count]
  simp [mem_boolMatrixBiword_iff]

private def boolMatrixBiwordEquiv (m n N : ℕ) :
    { B : Matrix (Fin m) (Fin n) Bool //
        (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = N } ≃
      { bw : List (Fin m × Fin n) // bw.length = N ∧ bw.Pairwise (biwordRel false) } where
  toFun B := ⟨boolMatrixBiword B.val, (boolMatrixBiword_length B.val).trans B.property,
    boolMatrixBiword_pairwise B.val⟩
  invFun bw := ⟨fun i j => decide ((i, j) ∈ bw.val), by
    have hnd : bw.val.Nodup := bw.property.right.imp fun {x y} h hxy => by
      subst hxy
      rcases h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
    have h1 : bw.val.toFinset =
        Finset.univ.filter fun p : Fin m × Fin n => decide ((p.fst, p.snd) ∈ bw.val) = true := by
      ext ⟨i, j⟩
      simp
    rw [← h1, List.toFinset_card_of_nodup hnd, bw.property.left]⟩
  left_inv B := Subtype.ext (funext fun i => funext fun j => by simp [mem_boolMatrixBiword_iff])
  right_inv bw := Subtype.ext (list_eq_of_pairwise_biwordRel_false_of_mem_iff
    (boolMatrixBiword_pairwise _) bw.property.right fun ⟨i, j⟩ => by
      rw [mem_boolMatrixBiword_iff]
      simp)

private theorem sigma_finSSYTPair_ext {N m n : ℕ} {f : YoungDiagram → YoungDiagram}
    {lam₁ lam₂ : { lam : YoungDiagram // lam.card = N }} (hlam : lam₁ = lam₂)
    {P₁ : FinSSYT (f lam₁.val) n} {Q₁ : FinSSYT lam₁.val m}
    {P₂ : FinSSYT (f lam₂.val) n} {Q₂ : FinSSYT lam₂.val m}
    (hP : ∀ c : YoungBox (f lam₁.val),
      P₁.val c = P₂.val ⟨c.val, by rw [← congrArg Subtype.val hlam]; exact c.prop⟩)
    (hQ : ∀ c : YoungBox lam₁.val,
      Q₁.val c = Q₂.val ⟨c.val, by rw [← congrArg Subtype.val hlam]; exact c.prop⟩) :
    (⟨lam₁, (P₁, Q₁)⟩ : Σ lam : { lam : YoungDiagram // lam.card = N },
        FinSSYT (f lam.val) n × FinSSYT lam.val m) =
      ⟨lam₂, (P₂, Q₂)⟩ := by
  subst hlam
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (funext hP)) (Subtype.ext (funext hQ))))

private def listTabPairToSSYTEquiv (m n N : ℕ) :
    ValidTabPair true m n N ≃
      Σ lam : { lam : YoungDiagram // lam.card = N }, FinSSYT lam.val n × FinSSYT lam.val m where
  toFun pq :=
    let lam : { lam : YoungDiagram // lam.card = N } :=
      ⟨rowsToYoungDiagram pq.val.fst pq.property.left,
        (rowsToYoungDiagram_card _ _).trans pq.property.right.right.right⟩
    ⟨lam,
      (rowsToSSYT pq.val.fst pq.property.left
          (rowsToYoungDiagram_rowLens pq.val.fst pq.property.left).symm,
       rowsToSSYT pq.val.snd pq.property.right.left
         (pq.property.right.right.left.trans
           (rowsToYoungDiagram_rowLens pq.val.fst pq.property.left).symm))⟩
  invFun s :=
    ⟨(ssytToRows s.snd.fst, ssytToRows s.snd.snd),
      ssytToRows_valid s.snd.fst, ssytToRows_valid s.snd.snd,
      by rw [ssytToRows_map_length, ssytToRows_map_length],
      by rw [ssytToRows_map_length, YoungDiagram.sum_rowLens_eq_card, s.fst.prop]⟩
  left_inv pq := by
    dsimp only
    exact Subtype.ext (Prod.ext
      (ssytToRows_rowsToSSYT pq.val.fst pq.property.left
        (rowsToYoungDiagram_rowLens pq.val.fst pq.property.left).symm)
      (ssytToRows_rowsToSSYT pq.val.snd pq.property.right.left
        (pq.property.right.right.left.trans
          (rowsToYoungDiagram_rowLens pq.val.fst pq.property.left).symm)))
  right_inv := fun ⟨lam, (P, Q)⟩ => by
    refine sigma_finSSYTPair_ext (f := id) (Subtype.ext (rowsToYoungDiagram_ssytToRows P))
      (fun c => ?_) (fun c => ?_)
    · dsimp only [rowsToSSYT]
      rw [ssytToRows_getElem]
    · dsimp only [rowsToSSYT]
      rw [ssytToRows_getElem]

private def dualListTabPairToSSYTEquiv (m n N : ℕ) :
    ValidTabPair false m n N ≃
      Σ lam : { lam : YoungDiagram // lam.card = N },
        FinSSYT lam.val.transpose n × FinSSYT lam.val m where
  toFun pq :=
    let lam : { lam : YoungDiagram // lam.card = N } :=
      ⟨rowsToYoungDiagram pq.val.fst pq.property.left,
        (rowsToYoungDiagram_card _ _).trans pq.property.right.right.right⟩
    ⟨lam,
      (rowsToConjSSYT pq.val.fst pq.property.left
          (rowsToYoungDiagram_rowLens pq.val.fst pq.property.left).symm,
       rowsToSSYT pq.val.snd pq.property.right.left
         (pq.property.right.right.left.trans
           (rowsToYoungDiagram_rowLens pq.val.fst pq.property.left).symm))⟩
  invFun s :=
    ⟨(conjSSYTToRows s.snd.fst, ssytToRows s.snd.snd),
      conjSSYTToRows_valid s.snd.fst, ssytToRows_valid s.snd.snd,
      by rw [ssytToRows_map_length, conjSSYTToRows_map_length],
      by rw [conjSSYTToRows_map_length, YoungDiagram.sum_rowLens_eq_card, s.fst.prop]⟩
  left_inv pq := by
    dsimp only
    exact Subtype.ext (Prod.ext
      (conjSSYTToRows_rowsToConjSSYT pq.val.fst pq.property.left
        (rowsToYoungDiagram_rowLens pq.val.fst pq.property.left).symm)
      (ssytToRows_rowsToSSYT pq.val.snd pq.property.right.left
        (pq.property.right.right.left.trans
          (rowsToYoungDiagram_rowLens pq.val.fst pq.property.left).symm)))
  right_inv := fun ⟨lam, (P, Q)⟩ => by
    have hlam : rowsToYoungDiagram (conjSSYTToRows P) (conjSSYTToRows_valid P) = lam.val := by
      apply ext_rowLen
      intro i
      rw [rowLen_eq_getD_rowLens, rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens,
        conjSSYTToRows_map_length]
    refine sigma_finSSYTPair_ext (f := YoungDiagram.transpose) (Subtype.ext hlam)
      (fun c => ?_) (fun c => ?_)
    · simp only [rowsToConjSSYT, conjSSYTToRows, List.getElem_map, List.getElem_finRange,
        Fin.val_cast, Prod.fst_swap, Prod.snd_swap]
    · dsimp only [rowsToSSYT]
      rw [ssytToRows_getElem]

end RskEngine

/-- **Robinson–Schensted–Knuth (RSK) bijection** between `m × n` nonnegative integer matrices of
total sum `N` and same-shape pairs `(P, Q) ∈ FinSSYT λ n × FinSSYT λ m` (`|λ| = N`). -/
def rskMatrixEquiv (m n N : ℕ) :
    { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N } ≃
      Σ lam : { lam : YoungDiagram // lam.card = N }, FinSSYT lam.val n × FinSSYT lam.val m :=
  (matrixBiwordEquiv m n N).trans ((biwordToTabEquiv true m n N).trans (listTabPairToSSYTEquiv m n
    N))

instance instFintypeBoundedSumMatrix (m n N : ℕ) :
    Fintype { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N } :=
  Fintype.ofEquiv _ (rskMatrixEquiv m n N).symm

/-- Cell-for-cell agreement between `rskMatrixEquiv` and folding `rskInsertStep true` along
`matrixBiword A`. -/
theorem rskMatrixEquiv_eq_foldl_insert {m n N : ℕ}
    (A : { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N }) :
    let pq := (matrixBiword A.val).foldl
      (fun (acc : List (List (Fin n)) × List (List (Fin m))) p =>
        rskInsertStep true acc.fst acc.snd p.fst p.snd) ([], [])
    let ⟨lam, (P, Q)⟩ := rskMatrixEquiv m n N A
    lam.val.rowLens = pq.fst.map List.length ∧
    (∀ c : YoungBox lam.val,
      some (P.val c) =
        (pq.fst[c.val.fst]?).bind (fun row => row[c.val.snd]?) ∧
      some (Q.val c) =
        (pq.snd[c.val.fst]?).bind (fun row => row[c.val.snd]?)) := by
  intro pq
  dsimp only
  have hspec := foldRsk_spec true (matrixBiword A.val) (matrixBiword_pairwise A.val)
  have hsh : pq.snd.map List.length = pq.fst.map List.length := hspec.right.right.left
  have hsh1 : pq.fst.map List.length = (rowsToYoungDiagram pq.fst hspec.left).rowLens :=
    (rowsToYoungDiagram_rowLens pq.fst hspec.left).symm
  have hsh2 : pq.snd.map List.length = (rowsToYoungDiagram pq.fst hspec.left).rowLens :=
    hsh.trans hsh1
  refine ⟨rowsToYoungDiagram_rowLens pq.fst hspec.left, fun c => ?_⟩
  have hi1 : c.val.fst < pq.fst.length := youngBox_fst_lt_rows_length hsh1 c
  have hi2 : c.val.fst < pq.snd.length := youngBox_fst_lt_rows_length hsh2 c
  have hj1 : c.val.snd < pq.fst[c.val.fst].length :=
    rowLen_eq_row_length hsh1 hi1 ▸ YoungDiagram.mem_iff_lt_rowLen.mp c.prop
  have hj2 : c.val.snd < pq.snd[c.val.fst].length :=
    rowLen_eq_row_length hsh2 hi2 ▸ YoungDiagram.mem_iff_lt_rowLen.mp c.prop
  refine ⟨?_, ?_⟩
  · rw [List.getElem?_eq_getElem hi1, Option.bind_some, List.getElem?_eq_getElem hj1]
    rfl
  · rw [List.getElem?_eq_getElem hi2, Option.bind_some, List.getElem?_eq_getElem hj2]
    rfl

/-- Content weights of the RSK tableaux equal the column sums and row sums of `A`. -/
theorem rskMatrixEquiv_weights {m n N : ℕ}
    (A : { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N }) :
    let ⟨_, (P, Q)⟩ := rskMatrixEquiv m n N A
    (∀ j : Fin n, finSSYTCount P.val j =
      ∑ i : Fin m, A.val i j) ∧
    (∀ i : Fin m, finSSYTCount Q.val i =
      ∑ j : Fin n, A.val i j) := by
  have hspec := foldRsk_spec true (matrixBiword A.val) (matrixBiword_pairwise A.val)
  dsimp only [rskMatrixEquiv, Equiv.trans_apply, matrixBiwordEquiv, biwordToTabEquiv,
    listTabPairToSSYTEquiv, Equiv.coe_fn_mk]
  exact ⟨fun j => by
      rw [rowsToSSYT_count, hspec.right.right.right.right.left j, matrixBiword_map_snd_count],
    fun i => by
      rw [rowsToSSYT_count, hspec.right.right.right.right.right.left i,
        matrixBiword_map_fst_count]⟩

/-- RSK restriction to contingency tables with prescribed row and column marginals. -/
def rskContingencyEquiv {m n : ℕ} (rowWt : Fin m → ℕ) (colWt : Fin n → ℕ) :
    { A : Matrix (Fin m) (Fin n) ℕ //
        (∀ i : Fin m, ∑ j : Fin n, A i j = rowWt i) ∧
        (∀ j : Fin n, ∑ i : Fin m, A i j = colWt j) } ≃
      Σ lam : { lam : YoungDiagram // lam.card = ∑ i : Fin m, rowWt i },
        { P : FinSSYT lam.val n // finSSYTCount P.val = colWt } ×
        { Q : FinSSYT lam.val m // finSSYTCount Q.val = rowWt } where
  toFun A :=
    let hsum : ∑ i : Fin m, ∑ j : Fin n, A.val i j = ∑ i : Fin m, rowWt i :=
      Finset.sum_congr rfl fun i _ => A.property.left i
    match hres : rskMatrixEquiv m n (∑ i : Fin m, rowWt i) ⟨A.val, hsum⟩ with
    | ⟨lam, (P, Q)⟩ =>
      ⟨lam,
        (⟨P, funext fun j => by
          have hwt := rskMatrixEquiv_weights ⟨A.val, hsum⟩
          rw [hres] at hwt
          exact (hwt.left j).trans (A.property.right j)⟩,
         ⟨Q, funext fun i => by
          have hwt := rskMatrixEquiv_weights ⟨A.val, hsum⟩
          rw [hres] at hwt
          exact (hwt.right i).trans (A.property.left i)⟩)⟩
  invFun := fun ⟨lam, (P, Q)⟩ =>
    let A := (rskMatrixEquiv m n (∑ i : Fin m, rowWt i)).symm ⟨lam, (P.val, Q.val)⟩
    have hback := (rskMatrixEquiv m n (∑ i : Fin m, rowWt i)).apply_symm_apply
      ⟨lam, (P.val, Q.val)⟩
    ⟨A.val,
      ⟨fun i => by
        have hwt := rskMatrixEquiv_weights A
        rw [hback] at hwt
        exact (hwt.right i).symm.trans (congrFun Q.property i),
       fun j => by
        have hwt := rskMatrixEquiv_weights A
        rw [hback] at hwt
        exact (hwt.left j).symm.trans (congrFun P.property j)⟩⟩
  left_inv A := by
    apply Subtype.ext
    have hsum : ∑ i : Fin m, ∑ j : Fin n, A.val i j = ∑ i : Fin m, rowWt i :=
      Finset.sum_congr rfl fun i _ => A.property.left i
    have hinv := congrArg Subtype.val ((rskMatrixEquiv m n (∑ i : Fin m, rowWt i)).symm_apply_apply
      ⟨A.val, hsum⟩)
    rcases hres : rskMatrixEquiv m n (∑ i : Fin m, rowWt i) ⟨A.val, hsum⟩ with ⟨lam, P, Q⟩
    simpa [hres] using hinv
  right_inv := fun ⟨lam, ⟨P, hP⟩, ⟨Q, hQ⟩⟩ => by
    have hback := (rskMatrixEquiv m n (∑ i : Fin m, rowWt i)).apply_symm_apply ⟨lam, (P, Q)⟩
    have hpack : ∀ (x y : Σ lam : { lam : YoungDiagram // lam.card = ∑ i : Fin m, rowWt i },
        FinSSYT lam.val n × FinSSYT lam.val m) (hxy : x = y)
        (hxP : finSSYTCount x.snd.fst.val = colWt)
        (hxQ : finSSYTCount x.snd.snd.val = rowWt)
        (hyP : finSSYTCount y.snd.fst.val = colWt)
        (hyQ : finSSYTCount y.snd.snd.val = rowWt),
        (⟨x.fst, (⟨x.snd.fst, hxP⟩, ⟨x.snd.snd, hxQ⟩)⟩ :
          Σ lam : { lam : YoungDiagram // lam.card = ∑ i : Fin m, rowWt i },
            { P : FinSSYT lam.val n // finSSYTCount P.val = colWt } ×
            { Q : FinSSYT lam.val m // finSSYTCount Q.val = rowWt }) =
        ⟨y.fst, (⟨y.snd.fst, hyP⟩, ⟨y.snd.snd, hyQ⟩)⟩ := by
      rintro _ _ rfl _ _ _ _
      rfl
    exact hpack _ _ hback _ _ hP hQ

/-- `rskContingencyEquiv` agrees with `rskMatrixEquiv` on the underlying shape and tableaux. -/
theorem rskContingencyEquiv_eq_rskMatrixEquiv {m n : ℕ} (rowWt : Fin m → ℕ) (colWt : Fin n → ℕ)
    (A : { A : Matrix (Fin m) (Fin n) ℕ //
        (∀ i : Fin m, ∑ j : Fin n, A i j = rowWt i) ∧
        (∀ j : Fin n, ∑ i : Fin m, A i j = colWt j) }) :
    let hsum : ∑ i : Fin m, ∑ j : Fin n, A.val i j = ∑ i : Fin m, rowWt i :=
      Finset.sum_congr rfl fun i _ => A.property.left i
    let ⟨lam, (P, Q)⟩ := rskContingencyEquiv rowWt colWt A
    (⟨lam, (P.val, Q.val)⟩ :
      Σ lam : { lam : YoungDiagram // lam.card = ∑ i : Fin m, rowWt i },
        FinSSYT lam.val n × FinSSYT lam.val m) =
      rskMatrixEquiv m n (∑ i : Fin m, rowWt i) ⟨A.val, hsum⟩ := by
  dsimp only [rskContingencyEquiv, Equiv.coe_fn_mk]

/-- **Dual RSK bijection** between `m × n` Boolean matrices of Hamming weight `N` and conjugate
pairs `(P, Q) ∈ FinSSYT λ' n × FinSSYT λ m` (`|λ| = N`). -/
def dualRskMatrixEquiv (m n N : ℕ) :
    { B : Matrix (Fin m) (Fin n) Bool //
        (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = N } ≃
      Σ lam : { lam : YoungDiagram // lam.card = N },
        FinSSYT lam.val.transpose n × FinSSYT lam.val m :=
  (boolMatrixBiwordEquiv m n N).trans
    ((biwordToTabEquiv false m n N).trans (dualListTabPairToSSYTEquiv m n N))

/-- Content weights of the dual RSK tableaux equal the Boolean column and row Hamming weights. -/
theorem dualRskMatrixEquiv_weights {m n N : ℕ}
    (B : { B : Matrix (Fin m) (Fin n) Bool //
        (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = N }) :
    let ⟨_, (P, Q)⟩ := dualRskMatrixEquiv m n N B
    (∀ j : Fin n, finSSYTCount P.val j =
      (Finset.univ.filter fun i : Fin m => B.val i j = true).card) ∧
    (∀ i : Fin m, finSSYTCount Q.val i =
      (Finset.univ.filter fun j : Fin n => B.val i j = true).card) := by
  have hspec := foldRsk_spec false (boolMatrixBiword B.val) (boolMatrixBiword_pairwise B.val)
  dsimp only [dualRskMatrixEquiv, Equiv.trans_apply, boolMatrixBiwordEquiv, biwordToTabEquiv,
    dualListTabPairToSSYTEquiv, Equiv.coe_fn_mk]
  refine ⟨fun j => ?_, fun i => ?_⟩
  · rw [rowsToConjSSYT_count, hspec.right.right.right.right.left j,
      boolMatrixBiword_map_snd_count]
  · rw [rowsToSSYT_count, hspec.right.right.right.right.right.left i,
      boolMatrixBiword_map_fst_count]

section PermRskHelpers

private def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => if σ i = j then 1 else 0

private theorem permMatrix_rowSum {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ j : Fin n, permMatrix σ i j = 1 := by
  rw [Finset.sum_eq_single (σ i)]
  · simp [permMatrix]
  · intro j _ hj
    simp [permMatrix, Ne.symm hj]
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem permMatrix_colSum {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ i : Fin n, permMatrix σ i j = 1 := by
  rw [Finset.sum_eq_single (σ⁻¹ j)]
  · simp [permMatrix]
  · intro i _ hi
    have hne : σ i ≠ j := fun h => hi (h ▸ (Equiv.symm_apply_apply σ i).symm)
    simp [permMatrix, hne]
  · exact fun h => absurd (Finset.mem_univ _) h

private def permToContingencyEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃
      { A : Matrix (Fin n) (Fin n) ℕ //
          (∀ i : Fin n, ∑ j : Fin n, A i j = 1) ∧
          (∀ j : Fin n, ∑ i : Fin n, A i j = 1) } :=
  have hspec : ∀ (v : Fin n → ℕ), ∑ k : Fin n, v k = 1 →
      ∃ k₀, (∀ k, v k = if k = k₀ then 1 else 0) ∧
        (List.finRange n).find? (fun k => decide (v k = 1)) = some k₀ := fun v hv => by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : Fin n, v k ≠ 0)
    have hle := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀)
    have he := Finset.add_sum_erase Finset.univ v (Finset.mem_univ k₀)
    have hval : ∀ k, v k = if k = k₀ then 1 else 0 := fun k => by
      split_ifs with hk
      · exact hk ▸ by omega
      · exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ j ∈ Finset.univ.erase k₀, v j = 0)) k
          (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    refine ⟨k₀, hval, ?_⟩
    cases h : (List.finRange n).find? (fun k => decide (v k = 1)) with
    | none => simpa [hval k₀] using List.find?_eq_none.mp h k₀ (List.mem_finRange _)
    | some k' =>
      have hs : v k' = 1 := by simpa using List.find?_some h
      exact congrArg some (by_contra fun hne => by simp [hval k', hne] at hs)
  { toFun := fun σ => ⟨permMatrix σ, permMatrix_rowSum σ, permMatrix_colSum σ⟩
    invFun := fun A =>
      ⟨fun i => ((List.finRange n).find? (fun j => decide (A.val i j = 1))).getD i,
       fun j => ((List.finRange n).find? (fun i => decide (A.val i j = 1))).getD j,
       fun i => by
         obtain ⟨j₀, hj₀, hfj⟩ := hspec (A.val i) (A.property.left i)
         obtain ⟨i₀, hi₀, hfi⟩ := hspec (fun r => A.val r j₀) (A.property.right j₀)
         have heq : i = i₀ := by_contra fun hne => by simpa [hj₀ j₀, hne] using hi₀ i
         simpa only [hfj, Option.getD_some, hfi] using heq.symm,
       fun j => by
         obtain ⟨i₀, hi₀, hfi⟩ := hspec (fun i => A.val i j) (A.property.right j)
         obtain ⟨j₀, hj₀, hfj⟩ := hspec (A.val i₀) (A.property.left i₀)
         have heq : j = j₀ := by_contra fun hne => by simpa [hi₀ i₀, hne] using hj₀ j
         simpa only [hfi, Option.getD_some, hfj] using heq.symm⟩
    left_inv := fun σ => Equiv.ext fun i => by
      obtain ⟨j₀, hj₀, hfj⟩ := hspec (permMatrix σ i) (permMatrix_rowSum σ i)
      have heq : σ i = j₀ := by_contra fun hne => by simpa [permMatrix, hne] using hj₀ (σ i)
      simpa only [Equiv.coe_fn_mk, hfj, Option.getD_some] using heq.symm
    right_inv := fun A => Subtype.ext (funext fun i => funext fun j => by
      obtain ⟨j₀, hj₀, hfj⟩ := hspec (A.val i) (A.property.left i)
      simp only [permMatrix, Equiv.coe_fn_mk, hfj, Option.getD_some, hj₀ j]
      simp [eq_comm]) }

private def ssytOneWeightEquivSYT {n : ℕ} (lam : { lam : YoungDiagram // lam.card = n }) :
    { T : FinSSYT lam.val n // finSSYTCount T.val = fun _ => 1 } ≃ SYT lam.val :=
  let hsum : lam.val.card = n := lam.property
  { toFun := fun ⟨T, hwt⟩ =>
      ⟨fun c => Fin.cast hsum.symm (T.val c), by
        rw [sytFinset, Finset.mem_filter]
        have hT := (mem_finSSYTFinset_iff _).mp T.property
        have hbij : Function.Bijective T.val :=
          ⟨fun c₁ c₂ heq => by
            obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (congrFun hwt (T.val c₁))
            have hm : ∀ c, T.val c = T.val c₁ → c = c₀ := fun c hc =>
              Finset.mem_singleton.mp (hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
            exact (hm c₁ rfl).trans (hm c₂ heq.symm).symm,
          fun k => by
            have hc1 : (Finset.univ.filter fun c : YoungBox lam.val => T.val c = k).card = 1 :=
              congrFun hwt k
            obtain ⟨c, hc⟩ := Finset.card_pos.mp (hc1.symm ▸ Nat.zero_lt_one)
            exact ⟨c, (Finset.mem_filter.mp hc).right⟩⟩
        refine ⟨Finset.mem_univ _, (finCongr hsum.symm).bijective.comp hbij,
          fun a b hrow hcol => Fin.lt_def.mpr (lt_of_le_of_ne (hT.left a b hrow (le_of_lt hcol))
            fun h => ne_of_lt hcol
              (congrArg (fun c : YoungBox lam.val => c.val.snd) (hbij.injective (Fin.ext h)))),
          hT.right⟩⟩
    invFun := fun T =>
      have hT := (Finset.mem_filter.mp T.property).right
      ⟨⟨fun c => Fin.cast hsum (T.val c),
        (mem_finSSYTFinset_iff _).mpr
          ⟨fun a b hrow hcol => (eq_or_lt_of_le hcol).elim
              (fun h => by rw [Subtype.ext (Prod.ext hrow h)])
              (fun h => le_of_lt (hT.right.left a b hrow h)),
           hT.right.right⟩⟩,
        funext fun a => by
          obtain ⟨c₀, hc₀⟩ := hT.left.surjective (Fin.cast hsum.symm a)
          refine Finset.card_eq_one.mpr ⟨c₀, Finset.ext fun c => ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => hT.left.injective (hc₀ ▸ Fin.ext (by simpa using congrArg Fin.val h)),
            fun h => h ▸ Fin.ext (by simpa using congrArg Fin.val hc₀)⟩⟩
    left_inv := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Subtype.ext (funext fun _ => Fin.ext rfl))
    right_inv := fun ⟨_, _⟩ => Subtype.ext (funext fun _ => Fin.ext rfl) }

private def sigmaSSYTOneWeightToSYT {m n : ℕ} :
    m = n →
    (Σ lam : { lam : YoungDiagram // lam.card = m },
        { P : FinSSYT lam.val n // finSSYTCount P.val = fun _ => 1 } ×
        { Q : FinSSYT lam.val n // finSSYTCount Q.val = fun _ => 1 }) ≃
      Σ lam : { lam : YoungDiagram // lam.card = n }, SYT lam.val × SYT lam.val
  | rfl => Equiv.sigmaCongrRight fun lam =>
      Equiv.prodCongr (ssytOneWeightEquivSYT lam) (ssytOneWeightEquivSYT lam)

end PermRskHelpers

/-- **Robinson–Schensted permutation bijection** between `Equiv.Perm (Fin n)` and same-shape pairs
of standard Young tableaux. -/
def rskPermEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃
      Σ lam : { lam : YoungDiagram // lam.card = n }, SYT lam.val × SYT lam.val :=
  (permToContingencyEquiv n).trans
    ((rskContingencyEquiv (fun _ : Fin n => 1) (fun _ : Fin n => 1)).trans
      (sigmaSSYTOneWeightToSYT (by simp)))

/-! ### 3. Knuth transpose symmetry, involutions, Frobenius–Young, & Cauchy / dual Cauchy -/

section ViennotShadowLines

private def rowPass {α β : Type*} [LinearOrder α] (bw : List (β × α)) :
    List α × List β × List (β × α) :=
  bw.foldl (fun (acc : List α × List β × List (β × α)) qp =>
    let b := bumpRow true qp.snd acc.fst
    match b.snd with
    | none => (b.fst, acc.snd.fst ++ [qp.fst], acc.snd.snd)
    | some p' => (b.fst, acc.snd.fst, acc.snd.snd ++ [(qp.fst, p')])) ([], [], [])

private theorem rowPass_append_singleton {α β : Type*} [LinearOrder α] (bw : List (β × α))
    (qp : β × α) :
    rowPass (bw ++ [qp]) =
      let st := rowPass bw
      let b := bumpRow true qp.snd st.fst
      match b.snd with
      | none => (b.fst, st.snd.fst ++ [qp.fst], st.snd.snd)
      | some p' => (b.fst, st.snd.fst, st.snd.snd ++ [(qp.fst, p')]) := by
  simp [rowPass, List.foldl_append]

private theorem foldRsk_eq_rowPass {α β : Type*} [LinearOrder α] (bw : List (β × α))
    (hne : bw ≠ []) :
    let rp := rowPass bw
    foldRsk true bw =
      (rp.fst :: (foldRsk true rp.snd.snd).fst,
       rp.snd.fst :: (foldRsk true rp.snd.snd).snd) := by
  induction bw using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton bw₀ qp ih =>
    cases bw₀ with
    | nil =>
      simp [foldRsk, rowPass, rskInsertStep, bumpRow]
    | cons x xs =>
      have hne₀ : x :: xs ≠ [] := List.cons_ne_nil x xs
      have hih := ih hne₀
      rw [foldRsk_append_singleton, hih, rowPass_append_singleton]
      dsimp only
      simp only [rskInsertStep]
      cases hb : bumpRow true qp.snd (rowPass (x :: xs)).fst with
      | mk r0' out =>
        cases out with
        | none => rfl
        | some p' =>
          simp only [foldRsk_append_singleton]

private def shadowClass {m n : ℕ} (bw : List (Fin m × Fin n)) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if hk : k < bw.length then
      1 + (Finset.range k).attach.sup (fun l =>
        have : l.val < k := Finset.mem_range.mp l.property
        if hl : l.val < bw.length then
          if bw[l.val].snd ≤ bw[k].snd then shadowClass bw (l.val + 1) else 0
        else 0)
    else 0

private theorem shadowClass_unfold {m n : ℕ} (bw : List (Fin m × Fin n)) (k : ℕ) :
    shadowClass bw (k + 1) =
      if hk : k < bw.length then
        1 + (Finset.range k).sup (fun l =>
          if hl : l < bw.length then
            if bw[l].snd ≤ bw[k].snd then shadowClass bw (l + 1) else 0
          else 0)
      else 0 := by
  rw [shadowClass]
  split_ifs with hk
  · congr 1
    refine le_antisymm (Finset.sup_le fun l _ => Finset.le_sup (f := fun l =>
        if hl : l < bw.length then
          if bw[l].snd ≤ bw[k].snd then shadowClass bw (l + 1) else 0
        else 0) l.property)
      (Finset.sup_le fun l hl => Finset.le_sup (f := fun l : { x // x ∈ Finset.range k } =>
        if hl : l.val < bw.length then
          if bw[l.val].snd ≤ bw[k].snd then shadowClass bw (l.val + 1) else 0
        else 0) (Finset.mem_attach _ ⟨l, hl⟩))
  · rfl

private theorem shadowClass_pos {m n : ℕ} (bw : List (Fin m × Fin n)) {k : ℕ}
    (hk : k < bw.length) : 1 ≤ shadowClass bw (k + 1) := by
  rw [shadowClass_unfold]
  simp only [hk, ↓reduceDIte]
  omega

private theorem shadowClass_gt_of_lt_le {m n : ℕ} (bw : List (Fin m × Fin n)) {l k : ℕ}
    (hlk : l < k) (hk : k < bw.length) (hle : (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd) :
    shadowClass bw (l + 1) < shadowClass bw (k + 1) := by
  rw [shadowClass_unfold bw k]
  simp only [hk, ↓reduceDIte]
  have hle_sup := Finset.le_sup (f := fun l =>
    if hl : l < bw.length then
      if bw[l].snd ≤ bw[k].snd then shadowClass bw (l + 1) else 0
    else 0) (Finset.mem_range.mpr hlk)
  simp only [lt_trans hlk hk, ↓reduceDIte, hle, ↓reduceIte] at hle_sup
  omega

private theorem shadowClass_eq_succ_iff {m n : ℕ} (bw : List (Fin m × Fin n)) {k c : ℕ}
    (hk : k < bw.length) :
    shadowClass bw (k + 1) = c + 1 ↔
      (∀ l (hlk : l < k), (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd →
        shadowClass bw (l + 1) ≤ c) ∧
      (c = 0 ∨ ∃ l, ∃ hlk : l < k,
        (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd ∧ shadowClass bw (l + 1) = c) := by
  rw [shadowClass_unfold bw k]
  simp only [hk, ↓reduceDIte]
  set f : ℕ → ℕ := fun l =>
    if hl : l < bw.length then
      if bw[l].snd ≤ bw[k].snd then shadowClass bw (l + 1) else 0
    else 0
  have hadd : (1 + (Finset.range k).sup f = c + 1) ↔ (Finset.range k).sup f = c := by omega
  rw [hadd]
  constructor
  · intro hsup
    refine ⟨fun l hlk hle => ?_, ?_⟩
    · have hle_sup := Finset.le_sup (f := f) (Finset.mem_range.mpr hlk)
      rw [hsup] at hle_sup
      simpa only [f, lt_trans hlk hk, ↓reduceDIte, hle, ↓reduceIte] using hle_sup
    · by_cases hc0 : c = 0
      · exact Or.inl hc0
      · right
        have hne : (Finset.range k).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.sup_empty] at hsup
          exact hc0 hsup.symm
        obtain ⟨l, hl_mem, hl_max⟩ := Finset.exists_mem_eq_sup (Finset.range k) hne f
        have hlk : l < k := Finset.mem_range.mp hl_mem
        rw [hsup] at hl_max
        simp only [f, lt_trans hlk hk, ↓reduceDIte] at hl_max
        split_ifs at hl_max with hle
        · exact ⟨l, hlk, hle, hl_max.symm⟩
        · exact absurd hl_max hc0
  · have hsup_le : ∀ b, (∀ l (hlk : l < k), (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd →
        shadowClass bw (l + 1) ≤ b) → (Finset.range k).sup f ≤ b := fun b hall =>
      Finset.sup_le fun l hl_mem => by
        have hlk : l < k := Finset.mem_range.mp hl_mem
        simp only [f, lt_trans hlk hk, ↓reduceDIte]
        split_ifs with hle
        · exact hall l hlk hle
        · exact Nat.zero_le _
    rintro ⟨hall, rfl | ⟨l, hlk, hle, hcl⟩⟩
    · exact le_antisymm (hsup_le 0 hall) (Nat.zero_le _)
    · refine le_antisymm (hsup_le c hall) ?_
      have hle_sup := Finset.le_sup (f := f) (Finset.mem_range.mpr hlk)
      simpa only [f, lt_trans hlk hk, ↓reduceDIte, hle, ↓reduceIte, hcl] using hle_sup

private def shadowSet {m n : ℕ} (bw : List (Fin m × Fin n)) (k c : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun l => shadowClass bw (l + 1) = c + 1

private theorem shadowSet_strict_order {m n : ℕ} {bw : List (Fin m × Fin n)}
    (hbw : bw.Pairwise (biwordRel true)) {k c l₁ l₂ : ℕ} (hk : k ≤ bw.length)
    (h1 : l₁ ∈ shadowSet bw k c) (h2 : l₂ ∈ shadowSet bw k c) (hlt : l₁ < l₂) :
    (bw[l₁]'(lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp h1).left) hk)).fst <
      (bw[l₂]'(lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp h2).left) hk)).fst ∧
    (bw[l₂]'(lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp h2).left) hk)).snd <
      (bw[l₁]'(lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp h1).left) hk)).snd := by
  have hl1 : l₁ < bw.length :=
    lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp h1).left) hk
  have hl2 : l₂ < bw.length :=
    lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp h2).left) hk
  have hc1 := (Finset.mem_filter.mp h1).right
  have hc2 := (Finset.mem_filter.mp h2).right
  have hsnd : bw[l₂].snd < bw[l₁].snd := by
    by_contra hle
    have hgt := shadowClass_gt_of_lt_le bw hlt hl2 (not_lt.mp hle)
    omega
  have hrel := List.pairwise_iff_getElem.mp hbw l₁ l₂ hl1 hl2 hlt
  rcases hrel with hfst | ⟨_, hle_snd⟩
  · exact ⟨hfst, hsnd⟩
  · exact absurd hsnd (not_lt_of_ge hle_snd)

private def shadowPred {m n : ℕ} (bw : List (Fin m × Fin n)) (l : ℕ) : Option ℕ :=
  let s := (Finset.range l).filter fun l' => shadowClass bw (l' + 1) = shadowClass bw (l + 1)
  if h : s.Nonempty then some (s.max' h) else none

private theorem shadowPred_eq_some_iff {m n : ℕ} (bw : List (Fin m × Fin n)) (a b : ℕ) :
    shadowPred bw b = some a ↔
      a < b ∧ shadowClass bw (a + 1) = shadowClass bw (b + 1) ∧
      ∀ t, a < t → t < b → shadowClass bw (t + 1) ≠ shadowClass bw (b + 1) := by
  unfold shadowPred
  dsimp only
  set S := (Finset.range b).filter fun l' => shadowClass bw (l' + 1) = shadowClass bw (b + 1)
  constructor
  · intro h
    by_cases hne : S.Nonempty
    · simp only [hne, ↓reduceDIte, Option.some.injEq] at h
      have hmem := Finset.mem_filter.mp (h ▸ Finset.max'_mem S hne)
      refine ⟨Finset.mem_range.mp hmem.left, hmem.right, fun t hat htb hcl => ?_⟩
      have hle := Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htb, hcl⟩)
      omega
    · simp only [hne, ↓reduceDIte] at h
      cases h
  · rintro ⟨hab, hcl, hnone⟩
    have hmem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, hcl⟩
    have hne : S.Nonempty := ⟨a, hmem⟩
    simp only [hne, ↓reduceDIte, Option.some.injEq]
    refine le_antisymm (Finset.max'_le S _ _ fun t ht => by_contra fun hgt => ?_)
      (Finset.le_max' S a hmem)
    exact hnone t (not_le.mp hgt) (Finset.mem_range.mp (Finset.mem_filter.mp ht).left)
      (Finset.mem_filter.mp ht).right

private theorem rowPass_shadow_inv {m n : ℕ} (bw : List (Fin m × Fin n))
    (hbw : bw.Pairwise (biwordRel true)) (k : ℕ) (hk : k ≤ bw.length) :
    let rp := rowPass (bw.take k)
    rp.fst.Pairwise (· ≤ ·) ∧
    rp.fst.length = rp.snd.fst.length ∧
    rp.fst.length = (Finset.range k).sup (fun l => shadowClass bw (l + 1)) ∧
    (∀ (c : ℕ) (hc1 : c < rp.fst.length) (hc2 : c < rp.snd.fst.length),
      ∃ hne : (shadowSet bw k c).Nonempty,
        rp.fst[c]'hc1 = (bw[(shadowSet bw k c).max' hne]'(by
          exact lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp
            (Finset.max'_mem _ hne)).left) hk)).snd ∧
        rp.snd.fst[c]'hc2 = (bw[(shadowSet bw k c).min' hne]'(by
          exact lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp
            (Finset.min'_mem _ hne)).left) hk)).fst) ∧
    rp.snd.snd.Pairwise (biwordRel true) ∧
    (∀ p : Fin m × Fin n,
      rp.snd.snd.count p =
        ((Finset.range k).filter fun l =>
          ∃ hl : l < bw.length, ∃ l' : ℕ, ∃ hl' : l' < bw.length,
            shadowPred bw l = some l' ∧ bw[l].fst = p.fst ∧ bw[l'].snd = p.snd).card) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨by simp [rowPass], rfl, by simp [rowPass], fun c hc1 _ => by simp [rowPass] at hc1,
        by simp [rowPass], fun p => by simp [rowPass]⟩
    | succ k =>
      have hk' : k < bw.length := hk
      obtain ⟨hpw, hlen_eq, hlen_sup, hcells, hbw'_pw, hbw'_cnt⟩ :=
        ih k (Nat.lt_succ_self k) (le_of_lt hk')
      rw [List.take_succ_eq_append_getElem hk', rowPass_append_singleton]
      dsimp only
      set st := rowPass (bw.take k)
      set p := bw[k]'hk'
      have hck_pos : 1 ≤ shadowClass bw (k + 1) := shadowClass_pos bw hk'
      obtain ⟨c₀, hc₀⟩ : ∃ c₀, shadowClass bw (k + 1) = c₀ + 1 :=
        ⟨shadowClass bw (k + 1) - 1, by omega⟩
      have hck_iff := (shadowClass_eq_succ_iff bw hk').mp hc₀
      have hcol_ge : ∀ c (hc : c < st.fst.length), c < c₀ → st.fst[c]'hc ≤ p.snd := by
        intro c hc hlt
        obtain ⟨l, hlk, hle_lp, hcl⟩ := hck_iff.right.resolve_left (by omega)
        have hc0_lt : c₀ - 1 < st.fst.length := by
          rw [hlen_sup]
          have := Finset.le_sup (f := fun t => shadowClass bw (t + 1)) (Finset.mem_range.mpr hlk)
          omega
        obtain ⟨hne0, hmax0, _⟩ := hcells (c₀ - 1) hc0_lt (by omega)
        have hl_mem : l ∈ shadowSet bw k (c₀ - 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlk, by omega⟩
        have hmax_le_l : (bw[(shadowSet bw k (c₀ - 1)).max' hne0]'(lt_of_lt_of_le
            (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne0)).left)
            (le_of_lt hk'))).snd ≤ (bw[l]'(lt_trans hlk hk')).snd := by
          rcases eq_or_lt_of_le (Finset.le_max' _ l hl_mem) with heq | hlt_m
          · simp [heq]
          · exact le_of_lt (shadowSet_strict_order hbw (le_of_lt hk') hl_mem
              (Finset.max'_mem _ hne0) hlt_m).right
        have hc_le_c0 : st.fst[c]'hc ≤ st.fst[c₀ - 1]'hc0_lt := by
          rcases eq_or_lt_of_le (by omega : c ≤ c₀ - 1) with rfl | hlt_c
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp hpw c (c₀ - 1) hc hc0_lt hlt_c
        exact hc_le_c0.trans (hmax0 ▸ hmax_le_l.trans hle_lp)
      have hcol_gt : ∀ hc : c₀ < st.fst.length, p.snd < st.fst[c₀]'hc := fun hc => by
        obtain ⟨hne, hmax, _⟩ := hcells c₀ hc (by omega)
        by_contra hle
        have hm := Finset.mem_filter.mp (Finset.max'_mem _ hne)
        have hbound := hck_iff.left _ (Finset.mem_range.mp hm.left) (hmax ▸ not_lt.mp hle)
        omega
      have hspec_bm := bumpRow_spec true p.snd st.fst hpw
      have hbm_idx : bumpIdx true p.snd st.fst = c₀ := by
        have hnot_lt : bumpIdx true p.snd st.fst < c₀ →
            bumpIdx true p.snd st.fst < st.fst.length → False := fun hlt1 hlt_len => by
          cases hbm : bumpRow true p.snd st.fst with
          | mk r' out =>
            rw [hbm] at hspec_bm
            dsimp only at hspec_bm
            cases out with
            | none =>
              have := hspec_bm.right.right.right.left
              omega
            | some y =>
              obtain ⟨pre, suf, heq, _, hplen, hpy, _, _⟩ := hspec_bm.right.right
              have hy : st.fst[bumpIdx true p.snd st.fst]'hlt_len = y :=
                list_getElem_split_eq heq hlt_len hplen.symm
              exact not_lt_of_ge (hcol_ge _ hlt_len hlt1) (hy ▸ hpy)
        by_cases hlt : c₀ < st.fst.length
        · have hle1 : bumpIdx true p.snd st.fst ≤ c₀ := bumpIdx_le_of_colRel hlt (hcol_gt hlt)
          by_contra hne
          exact hnot_lt (lt_of_le_of_ne hle1 hne) (lt_trans (lt_of_le_of_ne hle1 hne) hlt)
        · have hle_c0 : c₀ ≤ st.fst.length := by
            by_cases hc0 : c₀ = 0
            · omega
            · obtain ⟨l, hlk, _, hcl⟩ := hck_iff.right.resolve_left hc0
              rw [hlen_sup]
              have := Finset.le_sup (f := fun t => shadowClass bw (t + 1))
                (Finset.mem_range.mpr hlk)
              omega
          have hle1 := bumpIdx_le_length true p.snd st.fst
          by_contra hne
          exact hnot_lt (by omega) (by omega)
      have hsup_succ : (Finset.range (k + 1)).sup (fun l => shadowClass bw (l + 1)) =
          max st.fst.length (c₀ + 1) := by
        rw [Finset.range_add_one, Finset.sup_insert, ← hlen_sup, hc₀, max_comm]
      have hset_succ : ∀ c, shadowSet bw (k + 1) c =
          if c = c₀ then insert k (shadowSet bw k c) else shadowSet bw k c := fun c => by
        unfold shadowSet
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs <;> first | rfl | omega
      have hpred_k : shadowPred bw k =
          if h : (shadowSet bw k c₀).Nonempty then some ((shadowSet bw k c₀).max' h) else none := by
        unfold shadowPred shadowSet
        simp only [hc₀]
      cases hbm : bumpRow true p.snd st.fst with
      | mk r0' out =>
        rw [hbm] at hspec_bm
        dsimp only at hspec_bm
        cases out with
        | none =>
          obtain ⟨hr0'_eq, hidx_eq, _⟩ := hspec_bm.right.right
          have hc0_eq : c₀ = st.fst.length := hbm_idx.symm.trans hidx_eq
          have hsh_emp : shadowSet bw k c₀ = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun l hl => by
              have hm := Finset.mem_filter.mp hl
              have hle := Finset.le_sup (f := fun t => shadowClass bw (t + 1)) hm.left
              omega
          have hpred_none : shadowPred bw k = none := by
            rw [hpred_k, hsh_emp]
            simp
          refine ⟨hspec_bm.left, by simp [hr0'_eq, hlen_eq], ?_, ?_, hbw'_pw, ?_⟩
          · rw [hsup_succ, hr0'_eq, List.length_append, List.length_singleton, hc0_eq]
            omega
          · intro c hc1 hc2
            have hc_le : c ≤ c₀ := by
              rw [hr0'_eq, List.length_append, List.length_singleton] at hc1
              omega
            rcases eq_or_lt_of_le hc_le with rfl | hclt
            · have hs_sing : shadowSet bw (k + 1) c = {k} := by
                simp [hset_succ, hsh_emp]
              have hne_s : (shadowSet bw (k + 1) c).Nonempty :=
                hs_sing ▸ Finset.singleton_nonempty k
              have hmax_s : (shadowSet bw (k + 1) c).max' hne_s = k := by
                simp only [hs_sing, Finset.max'_singleton]
              have hmin_s : (shadowSet bw (k + 1) c).min' hne_s = k := by
                simp only [hs_sing, Finset.min'_singleton]
              refine ⟨hne_s, ?_, ?_⟩
              · simp only [hmax_s]
                simp only [hr0'_eq, hc0_eq, List.getElem_append_right le_rfl, Nat.sub_self,
                  List.getElem_cons_zero, p]
              · simp only [hmin_s]
                simp only [hlen_eq.symm ▸ hc0_eq, List.getElem_append_right le_rfl, Nat.sub_self,
                  List.getElem_cons_zero, p]
            · have hc_old : c < st.fst.length := by omega
              obtain ⟨hne, hmax, hmin⟩ := hcells c hc_old (by omega)
              have hs_eq : shadowSet bw (k + 1) c = shadowSet bw k c := by
                rw [hset_succ, ite_eq_right (ne_of_lt hclt)]
              refine ⟨hs_eq ▸ hne, ?_, ?_⟩
              · simp only [hs_eq, hr0'_eq, List.getElem_append_left hc_old]
                exact hmax
              · simp only [hs_eq, List.getElem_append_left (by omega : c < st.snd.fst.length)]
                exact hmin
          · intro q
            rw [hbw'_cnt q, Finset.range_add_one, Finset.filter_insert]
            have hnot : ¬ ∃ hl : k < bw.length, ∃ l' : ℕ, ∃ _ : l' < bw.length,
                shadowPred bw k = some l' ∧ (bw[k]'hl).fst = q.fst ∧ bw[l'].snd = q.snd := by
              rintro ⟨_, _, _, hp, _, _⟩
              rw [hpred_none] at hp
              cases hp
            simp only [hnot, ↓reduceIte]
        | some p' =>
          dsimp only
          obtain ⟨pre, suf, hst_eq, hr0'_eq, hplen, hpp', _, _⟩ := hspec_bm.right.right
          have hr0'_len : r0'.length = st.fst.length := by
            have := bumpRow_fst_length true p.snd st.fst
            rw [hbm] at this
            simpa using this
          have hc0_lt : c₀ < st.fst.length := by
            rw [← hbm_idx, ← hplen, hst_eq]
            simp
          obtain ⟨hne0, hmax0, hmin0⟩ := hcells c₀ hc0_lt (by omega)
          let l₀ := (shadowSet bw k c₀).max' hne0
          have hl₀_mem := Finset.max'_mem _ hne0
          have hl₀_lt : l₀ < k := Finset.mem_range.mp (Finset.mem_filter.mp hl₀_mem).left
          have hp'_eq : p' = (bw[l₀]'(lt_trans hl₀_lt hk')).snd :=
            (list_getElem_split_eq hst_eq hc0_lt (hplen.trans hbm_idx).symm).symm.trans hmax0
          have hpred_some : shadowPred bw k = some l₀ := by
            rw [hpred_k]
            simp [hne0, l₀]
          refine ⟨hspec_bm.left, by omega, ?_, ?_, ?_, ?_⟩
          · rw [hsup_succ, hr0'_len]
            omega
          · intro c hc1 hc2
            have hc_old : c < st.fst.length := by omega
            by_cases hcc : c = c₀
            · subst hcc
              have hs_eq : shadowSet bw (k + 1) c = insert k (shadowSet bw k c) := by
                rw [hset_succ, ite_eq_left rfl]
              have hne' : (shadowSet bw (k + 1) c).Nonempty :=
                ⟨k, hs_eq.symm ▸ Finset.mem_insert_self _ _⟩
              have hmax' : (shadowSet bw (k + 1) c).max' hne' = k :=
                le_antisymm (Finset.max'_le _ _ _ fun l hl =>
                  Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hl).left))
                  (Finset.le_max' _ k (hs_eq.symm ▸ Finset.mem_insert_self _ _))
              have hmin' : (shadowSet bw (k + 1) c).min' hne' = (shadowSet bw k c).min' hne0 := by
                have hmin_lt : (shadowSet bw k c).min' hne0 < k :=
                  Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne0)).left
                refine le_antisymm
                  (Finset.min'_le _ _ (hs_eq ▸ Finset.mem_insert_of_mem (Finset.min'_mem _ hne0)))
                  (Finset.le_min' _ _ _ fun l hl => ?_)
                rcases Finset.mem_insert.mp (hs_eq ▸ hl) with rfl | hl'
                · exact le_of_lt hmin_lt
                · exact Finset.min'_le _ l hl'
              refine ⟨hne', ?_, ?_⟩
              · have h1 : r0'[c]'hc1 = p.snd :=
                  list_getElem_split_eq hr0'_eq hc1 (hplen.trans hbm_idx).symm
                simp only [h1, hmax', p]
              · simp only [hmin']
                exact hmin0
            · obtain ⟨hne, hmax, hmin⟩ := hcells c hc_old (by omega)
              have hs_eq : shadowSet bw (k + 1) c = shadowSet bw k c := by
                rw [hset_succ, ite_eq_right hcc]
              refine ⟨hs_eq ▸ hne, ?_, ?_⟩
              · have h1 : r0'[c]'hc1 = st.fst[c]'hc_old := by
                  have := bumpRow_fst_getElem_ne true p.snd st.fst hc_old (by simpa [hbm] using hc1)
                    (hbm_idx.symm ▸ hcc)
                  simpa [hbm] using this
                simp only [hs_eq, h1]
                exact hmax
              · simp only [hs_eq]
                exact hmin
          · rw [List.pairwise_append]
            refine ⟨hbw'_pw, by simp, fun q₁ hq₁ q₂ hq₂ => ?_⟩
            rw [List.mem_singleton] at hq₂
            subst hq₂
            have hcnt_pos : 0 < st.snd.snd.count q₁ := List.count_pos_iff.mpr hq₁
            rw [hbw'_cnt q₁, Finset.card_pos] at hcnt_pos
            obtain ⟨l₁, hl₁_mem⟩ := hcnt_pos
            obtain ⟨hl₁_k, hl₁_len, l₁', hl₁'_len, hpred₁, hq1_f, hq1_s⟩ :=
              Finset.mem_filter.mp hl₁_mem
            have hl₁_lt : l₁ < k := Finset.mem_range.mp hl₁_k
            rcases List.pairwise_iff_getElem.mp hbw l₁ k hl₁_len hk' hl₁_lt
              with hfst_lt | ⟨hfst_eq, hsnd_le⟩
            · exact Or.inl (hq1_f ▸ hfst_lt)
            · refine Or.inr ⟨hq1_f.symm.trans hfst_eq, ?_⟩
              have hc1_lt_ck := shadowClass_gt_of_lt_le bw hl₁_lt hk' hsnd_le
              have hc1_pos := shadowClass_pos bw hl₁_len
              let c₁ := shadowClass bw (l₁ + 1) - 1
              have hc1_lt_c0 : c₁ < c₀ := by omega
              have hcl_l0 : shadowClass bw (l₀ + 1) = c₀ + 1 := (Finset.mem_filter.mp hl₀_mem).right
              have hl₀_lt_l₁ : l₀ < l₁ := by
                by_contra hge
                have hrel_0k :=
                  List.pairwise_iff_getElem.mp hbw l₀ k (lt_trans hl₀_lt hk') hk' hl₀_lt
                have h1 : (bw[l₁]'hl₁_len).fst ≤ (bw[l₀]'(lt_trans hl₀_lt hk')).fst :=
                  (eq_or_lt_of_le (not_lt.mp hge)).elim (fun h => h ▸ le_rfl) fun hlt =>
                    biwordRel_fst_le (List.pairwise_iff_getElem.mp hbw l₁ l₀ hl₁_len
                      (lt_trans hl₀_lt hk') hlt)
                have hf_l0 : (bw[l₀]'(lt_trans hl₀_lt hk')).fst = p.fst :=
                  le_antisymm (biwordRel_fst_le hrel_0k) (hfst_eq ▸ h1)
                have hs_l0 : (bw[l₀]'(lt_trans hl₀_lt hk')).snd ≤ p.snd :=
                  hrel_0k.elim (fun h => absurd hf_l0 (ne_of_lt h)) And.right
                have hgt := shadowClass_gt_of_lt_le bw hl₀_lt hk' hs_l0
                omega
              obtain ⟨hpw₁, hlen_eq₁, hlen_sup₁, hcells₁, _, _⟩ :=
                ih l₁ (Nat.lt_succ_of_lt hl₁_lt) (le_of_lt hl₁_len)
              have hc0_lt₁ : c₀ < (rowPass (bw.take l₁)).fst.length := by
                rw [hlen_sup₁]
                have := Finset.le_sup (f := fun t => shadowClass bw (t + 1))
                  (Finset.mem_range.mpr hl₀_lt_l₁)
                omega
              have hc1_lt₁ : c₁ < (rowPass (bw.take l₁)).fst.length := lt_trans hc1_lt_c0 hc0_lt₁
              obtain ⟨hne_c1, hmax_c1, _⟩ := hcells₁ c₁ hc1_lt₁ (by omega)
              obtain ⟨hne_c0, hmax_c0, _⟩ := hcells₁ c₀ hc0_lt₁ (by omega)
              have hmax_c1_eq : (shadowSet bw l₁ c₁).max' hne_c1 = l₁' := by
                obtain ⟨hl1'_lt, hcl1', hnone⟩ := (shadowPred_eq_some_iff bw l₁' l₁).mp hpred₁
                exact le_antisymm (Finset.max'_le _ _ _ fun t ht => by_contra fun hgt =>
                    hnone t (not_le.mp hgt) (Finset.mem_range.mp (Finset.mem_filter.mp ht).left)
                      ((Finset.mem_filter.mp ht).right.trans (by omega)))
                  (Finset.le_max' _ l₁' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl1'_lt,
                    by omega⟩))
              have hmax_c0_eq : (shadowSet bw l₁ c₀).max' hne_c0 = l₀ :=
                le_antisymm (Finset.max'_le _ _ _ fun l hl => Finset.le_max' _ l
                    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
                      (lt_trans (Finset.mem_range.mp (Finset.mem_filter.mp hl).left) hl₁_lt),
                      (Finset.mem_filter.mp hl).right⟩))
                  (Finset.le_max' _ l₀ (Finset.mem_filter.mpr
                    ⟨Finset.mem_range.mpr hl₀_lt_l₁, hcl_l0⟩))
              have hle_row := List.pairwise_iff_getElem.mp hpw₁ c₁ c₀ hc1_lt₁ hc0_lt₁ hc1_lt_c0
              rw [hmax_c1, hmax_c0] at hle_row
              simp only [hmax_c1_eq, hmax_c0_eq] at hle_row
              rw [← hq1_s, hp'_eq]
              exact hle_row
          · intro q
            rw [List.count_append, List.count_singleton, hbw'_cnt q, Finset.range_add_one,
              Finset.filter_insert]
            have hiff : (∃ hl : k < bw.length, ∃ l' : ℕ, ∃ _ : l' < bw.length,
                  shadowPred bw k = some l' ∧ (bw[k]'hl).fst = q.fst ∧ bw[l'].snd = q.snd) ↔
                (p.fst, p') = q :=
              ⟨fun ⟨_, l', _, hp, hf, hs⟩ => by
                cases Option.some.inj (hpred_some.symm.trans hp)
                exact Prod.ext hf (hp'_eq.trans hs),
               fun hq => ⟨hk', l₀, lt_trans hl₀_lt hk', hpred_some, (Prod.ext_iff.mp hq).left,
                hp'_eq ▸ (Prod.ext_iff.mp hq).right⟩⟩
            have hnotMem : k ∉ (Finset.range k).filter fun l =>
                ∃ hl : l < bw.length, ∃ l' : ℕ, ∃ _ : l' < bw.length,
                  shadowPred bw l = some l' ∧ (bw[l]'hl).fst = q.fst ∧ bw[l'].snd = q.snd := by
              simp
            by_cases hq : (p.fst, p') = q
            · simp only [hq, beq_self_eq_true, ↓reduceIte, hiff.mpr hq,
                Finset.card_insert_of_notMem hnotMem]
            · simp only [beq_eq_false_iff_ne.mpr hq, Bool.false_eq_true, ↓reduceIte, add_zero,
                mt hiff.mp hq]

private theorem list_count_take_lt {α : Type*} [DecidableEq α] (l : List α) {k : ℕ}
    (hk : k < l.length) :
    (l.take k).count (l[k]'hk) < l.count (l[k]'hk) := by
  have h1 : l.take k ++ l[k]'hk :: l.drop (k + 1) = l := by
    rw [List.cons_getElem_drop_succ (h := hk), List.take_append_drop]
  have hc := congrArg (List.count (l[k]'hk)) h1
  rw [List.count_append, List.count_cons_self] at hc
  omega

private theorem list_count_take_strictMono {α : Type*} [DecidableEq α] (l : List α) {k₁ k₂ : ℕ}
    (hk1 : k₁ < l.length) (hk2 : k₂ < l.length) (hlt : k₁ < k₂) (heq : l[k₁]'hk1 = l[k₂]'hk2) :
    (l.take k₁).count (l[k₁]'hk1) < (l.take k₂).count (l[k₂]'hk2) := by
  have htake : (l.take k₂).take k₁ = l.take k₁ :=
    by rw [List.take_take, Nat.min_eq_left (le_of_lt hlt)]
  have hk1' : k₁ < (l.take k₂).length := by simp; omega
  have hget : (l.take k₂)[k₁]'hk1' = l[k₁]'hk1 := List.getElem_take
  have hlt' := list_count_take_lt (l.take k₂) hk1'
  simpa [htake, hget, heq] using hlt'

private theorem list_exists_index_of_lt_count {α : Type*} [DecidableEq α] (l : List α) (a : α)
    {t : ℕ} (ht : t < l.count a) :
    ∃ k : Fin l.length, l[k.val] = a ∧ (l.take k.val).count a = t := by
  induction l generalizing t with
  | nil => simp at ht
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      cases t with
      | zero => exact ⟨⟨0, by simp⟩, rfl, rfl⟩
      | succ t' =>
        simp only [List.count_cons_self] at ht
        obtain ⟨k, hk_eq, hk_cnt⟩ := ih (by omega : t' < xs.count x)
        refine ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, hk_eq, ?_⟩
        simp [List.take_succ_cons, List.count_cons_self, hk_cnt]
    · simp only [List.count_cons, beq_eq_false_iff_ne.mpr hxa] at ht
      obtain ⟨k, hk_eq, hk_cnt⟩ := ih ht
      refine ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, hk_eq, ?_⟩
      simp [List.take_succ_cons, List.count_cons, beq_eq_false_iff_ne.mpr hxa, hk_cnt]

private noncomputable def matrixBiwordIdxEquiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    Fin (matrixBiword A).length ≃ { x : (Fin m × Fin n) × ℕ // x.snd < A x.fst.fst x.fst.snd } :=
  let bw := matrixBiword A
  Equiv.ofBijective
    (fun k => ⟨(bw[k.val], (bw.take k.val).count bw[k.val]), by
      have hlt := list_count_take_lt bw k.isLt
      have hcnt := matrixBiword_count A bw[k.val].fst bw[k.val].snd
      simpa [bw] using hlt.trans_eq hcnt⟩)
    ⟨fun k₁ k₂ h => by
      have h1 : bw[k₁.val] = bw[k₂.val] := (Prod.ext_iff.mp (congrArg Subtype.val h)).left
      have h2 : (bw.take k₁.val).count bw[k₁.val] = (bw.take k₂.val).count bw[k₂.val] :=
        (Prod.ext_iff.mp (congrArg Subtype.val h)).right
      rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
      · exact absurd h2 (ne_of_lt (list_count_take_strictMono bw k₁.isLt k₂.isLt hlt h1))
      · exact Fin.ext heq
      · exact absurd h2.symm (ne_of_lt (list_count_take_strictMono bw k₂.isLt k₁.isLt hgt h1.symm)),
     fun ⟨⟨⟨i, j⟩, t⟩, ht⟩ => by
      have ht' : t < bw.count (i, j) := by simpa [bw, matrixBiword_count] using ht
      obtain ⟨k, hk1, hk2⟩ := list_exists_index_of_lt_count bw (i, j) ht'
      exact ⟨k, Subtype.ext (Prod.ext hk1 (by simpa [hk1] using hk2))⟩⟩

private theorem exists_transpose_biword_equiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    let bw := matrixBiword A
    let bwT := matrixBiword A.transpose
    ∃ π : Fin bw.length ≃ Fin bwT.length,
      (∀ k : Fin bw.length, bwT[(π k).val] = (bw[k.val].snd, bw[k.val].fst)) ∧
      (∀ l k : Fin bw.length,
        (l.val < k.val ∧ bw[l.val].snd ≤ bw[k.val].snd) ↔
          ((π l).val < (π k).val ∧ bwT[(π l).val].snd ≤ bwT[(π k).val].snd)) := by
  intro bw bwT
  have hbw : bw.Pairwise (biwordRel true) := matrixBiword_pairwise A
  have hbwT : bwT.Pairwise (biwordRel true) := matrixBiword_pairwise A.transpose
  let S := { x : (Fin m × Fin n) × ℕ // x.snd < A x.fst.fst x.fst.snd }
  let ST := { x : (Fin n × Fin m) × ℕ // x.snd < A.transpose x.fst.fst x.fst.snd }
  let e1 : Fin bw.length ≃ S := matrixBiwordIdxEquiv A
  let e2 : Fin bwT.length ≃ ST := matrixBiwordIdxEquiv A.transpose
  let eswap : S ≃ ST :=
    { toFun := fun ⟨⟨⟨i, j⟩, t⟩, ht⟩ => ⟨((j, i), t), ht⟩
      invFun := fun ⟨⟨⟨j, i⟩, t⟩, ht⟩ => ⟨((i, j), t), ht⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl }
  let π : Fin bw.length ≃ Fin bwT.length := e1.trans (eswap.trans e2.symm)
  have hπ_val : ∀ k : Fin bw.length,
      bwT[(π k).val] = (bw[k.val].snd, bw[k.val].fst) ∧
      (bwT.take (π k).val).count bwT[(π k).val] = (bw.take k.val).count bw[k.val] := fun k => by
    have h := e2.apply_symm_apply (eswap (e1 k))
    have hval := congrArg Subtype.val h
    exact ⟨(Prod.ext_iff.mp hval).left, (Prod.ext_iff.mp hval).right⟩
  refine ⟨π, fun k => (hπ_val k).left, fun l k => ?_⟩
  have hno_cross : ∀ (a b : Fin bw.length), a.val < b.val → (π b).val < (π a).val →
      bw[a.val] = bw[b.val] → False := by
    intro a b hab hba hsame
    have hsameT : bwT[(π b).val] = bwT[(π a).val] := by
      rw [(hπ_val b).left, (hπ_val a).left, hsame]
    have hc1 := list_count_take_strictMono bw a.isLt b.isLt hab hsame
    have hc2 := list_count_take_strictMono bwT (π b).isLt (π a).isLt hba hsameT
    rw [(hπ_val b).right, (hπ_val a).right] at hc2
    omega
  have hrel_iff : ∀ (l k : Fin bw.length),
      (l.val < k.val ∧ bw[l.val].snd ≤ bw[k.val].snd) →
        (π l).val < (π k).val ∧ bwT[(π l).val].snd ≤ bwT[(π k).val].snd := by
    intro l k ⟨hlk, hsnd⟩
    have hfst : bw[l.val].fst ≤ bw[k.val].fst :=
      biwordRel_fst_le (List.pairwise_iff_getElem.mp hbw l.val k.val l.isLt k.isLt hlk)
    have hsnd' : bwT[(π l).val].snd ≤ bwT[(π k).val].snd := by
      rw [(hπ_val l).left, (hπ_val k).left]
      exact hfst
    refine ⟨?_, hsnd'⟩
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · have := π.injective (Fin.ext heq.symm)
      omega
    · rcases List.pairwise_iff_getElem.mp hbwT (π k).val (π l).val (π k).isLt (π l).isLt hgt
        with h1 | ⟨h1, h2⟩
      · rw [(hπ_val k).left, (hπ_val l).left] at h1
        exact not_lt_of_ge hsnd h1
      · rw [(hπ_val k).left, (hπ_val l).left] at h1 h2
        dsimp only at h1 h2
        exact hno_cross l k hlk hgt
          (Prod.ext (le_antisymm hfst h2) (le_antisymm hsnd (le_of_eq h1)))
  refine ⟨hrel_iff l k, fun ⟨hlkT, hsndT⟩ => ?_⟩
  have hfstT : bwT[(π l).val].fst ≤ bwT[(π k).val].fst :=
    biwordRel_fst_le (List.pairwise_iff_getElem.mp hbwT (π l).val (π k).val (π l).isLt (π k).isLt
      hlkT)
  have hsnd : bw[l.val].snd ≤ bw[k.val].snd := by
    rw [(hπ_val l).left, (hπ_val k).left] at hfstT
    exact hfstT
  have hfst : bw[l.val].fst ≤ bw[k.val].fst := by
    rw [(hπ_val l).left, (hπ_val k).left] at hsndT
    exact hsndT
  refine ⟨?_, hsnd⟩
  by_contra hge
  rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
  · have := congrArg (fun x => (π x).val) (Fin.ext heq)
    omega
  · rcases List.pairwise_iff_getElem.mp hbw k.val l.val k.isLt l.isLt hgt with h1 | ⟨h1, h2⟩
    · exact not_lt_of_ge hfst h1
    · exact hno_cross k l hgt hlkT (Prod.ext h1 (le_antisymm h2 hsnd))

private theorem foldRsk_matrixBiword_transpose {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∑ i : Fin m, ∑ j : Fin n, A i j = N) :
    foldRsk true (matrixBiword A.transpose) = (foldRsk true (matrixBiword A)).swap := by
  induction N using Nat.strong_induction_on generalizing A with
  | ind N ih =>
    cases N with
    | zero =>
      have h1 : (matrixBiword A).length = 0 := (matrixBiword_length A).trans hA
      have h2 : (matrixBiword A.transpose).length = 0 := by
        rw [matrixBiword_length]
        simp only [Matrix.transpose_apply]
        rw [Finset.sum_comm]
        exact hA
      rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
      rfl
    | succ N' =>
      set bw := matrixBiword A
      set bwT := matrixBiword A.transpose
      have hlen_bw : bw.length = N' + 1 := (matrixBiword_length A).trans hA
      have hlen_bwT : bwT.length = N' + 1 := by
        rw [matrixBiword_length]
        simp only [Matrix.transpose_apply]
        rw [Finset.sum_comm]
        exact hA
      have hne_bw : bw ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hne_bwT : bwT ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hbw_pw : bw.Pairwise (biwordRel true) := matrixBiword_pairwise A
      have hbwT_pw : bwT.Pairwise (biwordRel true) := matrixBiword_pairwise A.transpose
      obtain ⟨π, hπ_swap, hπ_ord⟩ := exists_transpose_biword_equiv A
      have hcls_eq : ∀ k : Fin bw.length,
          shadowClass bwT ((π k).val + 1) = shadowClass bw (k.val + 1) := by
        suffices ∀ r : ℕ, ∀ k : Fin bw.length, k.val = r →
            shadowClass bwT ((π k).val + 1) = shadowClass bw (k.val + 1) from
          fun k => this k.val k rfl
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ihr =>
          rintro k rfl
          obtain ⟨c, hc⟩ : ∃ c, shadowClass bw (k.val + 1) = c + 1 :=
            ⟨shadowClass bw (k.val + 1) - 1, (Nat.sub_add_cancel (shadowClass_pos bw k.isLt)).symm⟩
          rw [hc, shadowClass_eq_succ_iff bwT (π k).isLt]
          obtain ⟨hall, hbot⟩ := (shadowClass_eq_succ_iff bw k.isLt).mp hc
          refine ⟨fun l' hl' hle' => ?_, ?_⟩
          · let l := π.symm ⟨l', lt_trans hl' (π k).isLt⟩
            have hπl : π l = ⟨l', lt_trans hl' (π k).isLt⟩ := π.apply_symm_apply _
            have hord := (hπ_ord l k).mpr ⟨by simpa [hπl] using hl', by simpa [hπl] using hle'⟩
            have hih := ihr l.val hord.left l rfl
            rw [hπl] at hih
            rw [hih]
            exact hall l.val hord.left hord.right
          · rcases hbot with rfl | ⟨l, hlk, hle, hcl⟩
            · exact Or.inl rfl
            · let lFin : Fin bw.length := ⟨l, lt_trans hlk k.isLt⟩
              have hord := (hπ_ord lFin k).mp ⟨hlk, hle⟩
              exact Or.inr ⟨(π lFin).val, hord.left, hord.right, (ihr l hlk lFin rfl).trans hcl⟩
      have hinv_A := rowPass_shadow_inv bw hbw_pw bw.length le_rfl
      have hinv_AT := rowPass_shadow_inv bwT hbwT_pw bwT.length le_rfl
      simp only [List.take_length] at hinv_A hinv_AT
      obtain ⟨_, hlen_eq_A, hlen_sup_A, hcells_A, hbw'_pw_A, hbw'_cnt_A⟩ := hinv_A
      obtain ⟨_, hlen_eq_AT, hlen_sup_AT, hcells_AT, hbw'_pw_AT, hbw'_cnt_AT⟩ := hinv_AT
      have hlen_r0 : (rowPass bwT).fst.length = (rowPass bw).fst.length := by
        rw [hlen_sup_AT, hlen_sup_A]
        refine le_antisymm (Finset.sup_le fun l' hl' => ?_) (Finset.sup_le fun l hl => ?_)
        · let k := π.symm ⟨l', Finset.mem_range.mp hl'⟩
          have hπk : π k = ⟨l', Finset.mem_range.mp hl'⟩ := π.apply_symm_apply _
          have h := hcls_eq k
          rw [hπk] at h
          rw [h]
          exact Finset.le_sup (f := fun l => shadowClass bw (l + 1)) (Finset.mem_range.mpr k.isLt)
        · let k : Fin bw.length := ⟨l, Finset.mem_range.mp hl⟩
          rw [← hcls_eq k]
          exact Finset.le_sup (f := fun l' => shadowClass bwT (l' + 1))
            (Finset.mem_range.mpr (π k).isLt)
      have hπ_mem_class : ∀ c (k : Fin bw.length),
          k.val ∈ shadowSet bw bw.length c ↔ (π k).val ∈ shadowSet bwT bwT.length c := fun c k => by
        simp only [shadowSet, Finset.mem_filter, Finset.mem_range, hcls_eq k]
        exact ⟨fun ⟨_, h⟩ => ⟨(π k).isLt, h⟩, fun ⟨_, h⟩ => ⟨k.isLt, h⟩⟩
      have hπ_rev_class : ∀ c (k₁ k₂ : Fin bw.length),
          k₁.val ∈ shadowSet bw bw.length c → k₂.val ∈ shadowSet bw bw.length c →
          (k₁.val < k₂.val ↔ (π k₂).val < (π k₁).val) := fun c k₁ k₂ h1 h2 => by
        have h1T := (hπ_mem_class c k₁).mp h1
        have h2T := (hπ_mem_class c k₂).mp h2
        constructor
        · intro hlt
          have hst := shadowSet_strict_order hbw_pw le_rfl h1 h2 hlt
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hltT
          · have := π.injective (Fin.ext heq)
            omega
          · have hstT := shadowSet_strict_order hbwT_pw le_rfl h1T h2T hltT
            rw [hπ_swap k₁, hπ_swap k₂] at hstT
            exact not_lt_of_gt hst.right hstT.left
        · intro hltT
          have hstT := shadowSet_strict_order hbwT_pw le_rfl h2T h1T hltT
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
          · have := congrArg (fun x => (π x).val) (Fin.ext heq)
            omega
          · have hst := shadowSet_strict_order hbw_pw le_rfl h2 h1 hlt
            rw [hπ_swap k₁, hπ_swap k₂] at hstT
            exact not_lt_of_gt hst.left hstT.right
      have hπ_rev_le : ∀ c (k₁ k₂ : Fin bw.length),
          k₁.val ∈ shadowSet bw bw.length c → k₂.val ∈ shadowSet bw bw.length c →
          k₁.val ≤ k₂.val → (π k₂).val ≤ (π k₁).val := fun c k₁ k₂ h1 h2 hle =>
        (eq_or_lt_of_le hle).elim (fun heq => by rw [Fin.ext heq])
          fun hlt => le_of_lt ((hπ_rev_class c k₁ k₂ h1 h2).mp hlt)
      have hπ_pull : ∀ c l' (hl' : l' ∈ shadowSet bwT bwT.length c),
          ∃ k : Fin bw.length, k.val ∈ shadowSet bw bw.length c ∧ (π k).val = l' := by
        intro c l' hl'
        let k := π.symm ⟨l', Finset.mem_range.mp (Finset.mem_filter.mp hl').left⟩
        have hπk : π k = ⟨l', Finset.mem_range.mp (Finset.mem_filter.mp hl').left⟩ :=
          π.apply_symm_apply _
        exact ⟨k, (hπ_mem_class c k).mpr (by simpa [hπk] using hl'), congrArg Fin.val hπk⟩
      have hr0P_eq : (rowPass bwT).fst = (rowPass bw).snd.fst := by
        refine List.ext_getElem (by omega) fun c hc1 hc2 => ?_
        obtain ⟨hneT, hmaxT, _⟩ := hcells_AT c hc1 (by omega)
        obtain ⟨hneA, _, hminA⟩ := hcells_A c (by omega) hc2
        rw [hmaxT, hminA]
        let kMin : Fin bw.length := ⟨(shadowSet bw bw.length c).min' hneA,
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hneA)).left⟩
        have hmaxT_eq : (shadowSet bwT bwT.length c).max' hneT = (π kMin).val :=
          le_antisymm (Finset.max'_le _ _ _ fun l' hl' => by
              obtain ⟨k, hk_in, rfl⟩ := hπ_pull c l' hl'
              exact hπ_rev_le c kMin k (Finset.min'_mem _ hneA) hk_in (Finset.min'_le _ _ hk_in))
            (Finset.le_max' _ _ ((hπ_mem_class c kMin).mp (Finset.min'_mem _ hneA)))
        have hsw := hπ_swap kMin
        change bwT[(π kMin).val] = (bw[kMin.val].snd, bw[kMin.val].fst) at hsw
        simp only [hmaxT_eq, hsw]
        rfl
      have hr0Q_eq : (rowPass bwT).snd.fst = (rowPass bw).fst := by
        refine List.ext_getElem (by omega) fun c hc1 hc2 => ?_
        obtain ⟨hneT, _, hminT⟩ := hcells_AT c (by omega) hc1
        obtain ⟨hneA, hmaxA, _⟩ := hcells_A c hc2 (by omega)
        rw [hminT, hmaxA]
        let kMax : Fin bw.length := ⟨(shadowSet bw bw.length c).max' hneA,
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hneA)).left⟩
        have hminT_eq : (shadowSet bwT bwT.length c).min' hneT = (π kMax).val :=
          le_antisymm (Finset.min'_le _ _ ((hπ_mem_class c kMax).mp (Finset.max'_mem _ hneA)))
            (Finset.le_min' _ _ _ fun l' hl' => by
              obtain ⟨k, hk_in, rfl⟩ := hπ_pull c l' hl'
              exact hπ_rev_le c k kMax hk_in (Finset.max'_mem _ hneA) (Finset.le_max' _ _ hk_in))
        have hsw := hπ_swap kMax
        change bwT[(π kMax).val] = (bw[kMax.val].snd, bw[kMax.val].fst) at hsw
        simp only [hminT_eq, hsw]
        rfl
      have hbw'_cnt_swap : ∀ (i : Fin m) (j : Fin n),
          (rowPass bwT).snd.snd.count (j, i) = (rowPass bw).snd.snd.count (i, j) := by
        intro i j
        rw [hbw'_cnt_AT (j, i), hbw'_cnt_A (i, j)]
        have hpred_swap : ∀ (k₁ k₂ : Fin bw.length),
            shadowPred bw k₂.val = some k₁.val ↔
              shadowPred bwT (π k₁).val = some (π k₂).val := fun k₁ k₂ => by
          rw [shadowPred_eq_some_iff, shadowPred_eq_some_iff, hcls_eq k₁, hcls_eq k₂]
          let c := shadowClass bw (k₂.val + 1) - 1
          have hpos2 := shadowClass_pos bw k₂.isLt
          have hmem_c : ∀ k : Fin bw.length,
              shadowClass bw (k.val + 1) = shadowClass bw (k₂.val + 1) →
              k.val ∈ shadowSet bw bw.length c := fun k hk =>
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, by omega⟩
          have hc2 := hmem_c k₂ rfl
          constructor
          · rintro ⟨hlt, hcl, hnone⟩
            have hc1 := hmem_c k₁ hcl
            refine ⟨(hπ_rev_class c k₁ k₂ hc1 hc2).mp hlt, hcl.symm, fun t' ht1 ht2 hct => ?_⟩
            let kt := π.symm ⟨t', lt_trans ht2 (π k₁).isLt⟩
            have hπkt : π kt = ⟨t', lt_trans ht2 (π k₁).isLt⟩ := π.apply_symm_apply _
            have hckt : shadowClass bw (kt.val + 1) = shadowClass bw (k₂.val + 1) := by
              have hclt := hcls_eq kt
              rw [hπkt] at hclt
              dsimp only at hclt
              omega
            have hct_mem := hmem_c kt hckt
            exact hnone kt.val
              ((hπ_rev_class c k₁ kt hc1 hct_mem).mpr (by simpa [hπkt] using ht2))
              ((hπ_rev_class c kt k₂ hct_mem hc2).mpr (by simpa [hπkt] using ht1)) hckt
          · rintro ⟨hltT, hcl, hnoneT⟩
            have hc1 := hmem_c k₁ hcl.symm
            refine ⟨(hπ_rev_class c k₁ k₂ hc1 hc2).mpr hltT, hcl.symm, fun t ht1 ht2 hct => ?_⟩
            let kt : Fin bw.length := ⟨t, lt_trans ht2 k₂.isLt⟩
            have hct_mem := hmem_c kt hct
            exact hnoneT (π kt).val ((hπ_rev_class c kt k₂ hct_mem hc2).mp ht2)
              ((hπ_rev_class c k₁ kt hc1 hct_mem).mp ht1) ((hcls_eq kt).trans (hct.trans hcl))
        symm
        refine Finset.card_bij
          (fun l _ => match shadowPred bw l with
            | none => 0
            | some l₁ => if hl₁ : l₁ < bw.length then (π ⟨l₁, hl₁⟩).val else 0)
          (fun l hl => by
            obtain ⟨_, hl_len, l₁, hl₁_len, hpred, hf, hs⟩ := Finset.mem_filter.mp hl
            simp only [hpred, hl₁_len, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (π ⟨l₁, hl₁_len⟩).isLt,
              (π ⟨l₁, hl₁_len⟩).isLt, (π ⟨l, hl_len⟩).val, (π ⟨l, hl_len⟩).isLt,
              (hpred_swap ⟨l₁, hl₁_len⟩ ⟨l, hl_len⟩).mp hpred,
              (congrArg Prod.fst (hπ_swap ⟨l₁, hl₁_len⟩)).trans hs,
              (congrArg Prod.snd (hπ_swap ⟨l, hl_len⟩)).trans hf⟩)
          (fun l₁ hl₁ l₂ hl₂ heq => by
            obtain ⟨_, hl1_len, p₁, hp1_len, hpred1, _, _⟩ := Finset.mem_filter.mp hl₁
            obtain ⟨_, hl2_len, p₂, hp2_len, hpred2, _, _⟩ := Finset.mem_filter.mp hl₂
            simp only [hpred1, hpred2, hp1_len, hp2_len, ↓reduceDIte] at heq
            have hp_eq : (⟨p₁, hp1_len⟩ : Fin bw.length) = ⟨p₂, hp2_len⟩ :=
              π.injective (Fin.ext heq)
            have h1T := (hpred_swap ⟨p₁, hp1_len⟩ ⟨l₁, hl1_len⟩).mp hpred1
            have h2T := (hpred_swap ⟨p₂, hp2_len⟩ ⟨l₂, hl2_len⟩).mp hpred2
            rw [hp_eq] at h1T
            rw [h1T] at h2T
            exact congrArg Fin.val (π.injective (Fin.ext (Option.some.inj h2T))))
          (fun lT hlT => by
            obtain ⟨_, hlT_len, pT, hpT_len, hpredT, hfT, hsT⟩ := Finset.mem_filter.mp hlT
            let k₁ := π.symm ⟨lT, hlT_len⟩
            let k₂ := π.symm ⟨pT, hpT_len⟩
            have hπ1 : π k₁ = ⟨lT, hlT_len⟩ := π.apply_symm_apply _
            have hπ2 : π k₂ = ⟨pT, hpT_len⟩ := π.apply_symm_apply _
            have hpred : shadowPred bw k₂.val = some k₁.val :=
              (hpred_swap k₁ k₂).mpr (by simpa [hπ1, hπ2] using hpredT)
            refine ⟨k₂.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k₂.isLt, k₂.isLt,
              k₁.val, k₁.isLt, hpred, ?_, ?_⟩, ?_⟩
            · have h2 : bwT[pT]'hpT_len = (bw[k₂.val].snd, bw[k₂.val].fst) := by
                simpa only [hπ2] using hπ_swap k₂
              exact (Prod.ext_iff.mp h2).right.symm.trans hsT
            · have h1 : bwT[lT]'hlT_len = (bw[k₁.val].snd, bw[k₁.val].fst) := by
                simpa only [hπ1] using hπ_swap k₁
              exact (Prod.ext_iff.mp h1).left.symm.trans hfT
            · have hk1_lt : k₁.val < bw.length := k₁.isLt
              simp only [hpred, hk1_lt, ↓reduceDIte, Fin.eta]
              exact congrArg Fin.val hπ1)
      let A' : Matrix (Fin m) (Fin n) ℕ := fun i j => (rowPass bw).snd.snd.count (i, j)
      have hbw'_eq : (rowPass bw).snd.snd = matrixBiword A' :=
        list_eq_of_pairwise_biwordRel_true_of_count_eq hbw'_pw_A (matrixBiword_pairwise A')
          fun ⟨i, j⟩ => (matrixBiword_count A' i j).symm
      have hbwT'_eq : (rowPass bwT).snd.snd = matrixBiword A'.transpose :=
        list_eq_of_pairwise_biwordRel_true_of_count_eq hbw'_pw_AT
          (matrixBiword_pairwise A'.transpose) fun ⟨j, i⟩ => by
            rw [matrixBiword_count, Matrix.transpose_apply]
            exact hbw'_cnt_swap i j
      have hsum_A' : ∑ i : Fin m, ∑ j : Fin n, A' i j = (rowPass bw).snd.snd.length :=
        list_count_eq_sum_fin (rowPass bw).snd.snd
      have hlen_lt : (rowPass bw).snd.snd.length < N' + 1 := by
        have hsum_fold := (foldRsk_spec true bw hbw_pw).right.right.right.left
        rw [foldRsk_eq_rowPass bw hne_bw, List.map_cons, List.sum_cons] at hsum_fold
        have hsum_tail := (foldRsk_spec true (rowPass bw).snd.snd hbw'_pw_A).right.right.right.left
        have hr0_pos : 1 ≤ (rowPass bw).fst.length := by
          rw [hlen_sup_A]
          have h0 : 0 < bw.length := by omega
          have := Finset.le_sup (f := fun l => shadowClass bw (l + 1)) (Finset.mem_range.mpr h0)
          have := shadowClass_pos bw h0
          omega
        omega
      have hih_tail := ih (rowPass bw).snd.snd.length hlen_lt A' hsum_A'
      rw [foldRsk_eq_rowPass bw hne_bw, foldRsk_eq_rowPass bwT hne_bwT,
        hr0P_eq, hr0Q_eq, hbw'_eq, hbwT'_eq, hih_tail]
      rfl

end ViennotShadowLines

/-- **Knuth–Viennot transpose symmetry:** transposing `A` swaps `P` and `Q`. -/
theorem rskMatrixEquiv_transpose {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∑ i : Fin m, ∑ j : Fin n, A i j = N) :
    rskMatrixEquiv n m N ⟨A.transpose, by
        simp only [Matrix.transpose_apply]; rw [Finset.sum_comm]; exact hA⟩ =
      ⟨(rskMatrixEquiv m n N ⟨A, hA⟩).fst, (rskMatrixEquiv m n N ⟨A, hA⟩).snd.swap⟩ := by
  have hfold := foldRsk_matrixBiword_transpose A hA
  have hspecA := foldRsk_spec true (matrixBiword A) (matrixBiword_pairwise A)
  have hspecAT := foldRsk_spec true (matrixBiword A.transpose) (matrixBiword_pairwise A.transpose)
  let pqA := foldRsk true (matrixBiword A)
  let pqAT := foldRsk true (matrixBiword A.transpose)
  have hP_eq : pqAT.fst = pqA.snd := congrArg Prod.fst hfold
  have hQ_eq : pqAT.snd = pqA.fst := congrArg Prod.snd hfold
  have hshA : pqA.snd.map List.length = pqA.fst.map List.length := hspecA.right.right.left
  have hAT : ∑ j : Fin n, ∑ i : Fin m, A.transpose j i = N := by
    simp only [Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact hA
  have hlam : (rskMatrixEquiv n m N ⟨A.transpose, hAT⟩).fst =
      (rskMatrixEquiv m n N ⟨A, hA⟩).fst := by
    apply Subtype.ext
    apply ext_rowLen
    intro i
    dsimp only [rskMatrixEquiv, Equiv.trans_apply, matrixBiwordEquiv, biwordToTabEquiv,
      listTabPairToSSYTEquiv, Equiv.coe_fn_mk]
    rw [rowLen_eq_getD_rowLens, rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens,
      rowsToYoungDiagram_rowLens]
    change (pqAT.fst.map List.length).getD i 0 = (pqA.fst.map List.length).getD i 0
    rw [hP_eq, hshA]
  refine sigma_finSSYTPair_ext (f := id) hlam (fun c => ?_) (fun c => ?_)
  · dsimp only [rskMatrixEquiv, Equiv.trans_apply, matrixBiwordEquiv, biwordToTabEquiv,
      listTabPairToSSYTEquiv, Equiv.coe_fn_mk, rowsToSSYT]
    simp only [show (foldRsk true (matrixBiword A.transpose)).fst =
      (foldRsk true (matrixBiword A)).snd from hP_eq]
    rfl
  · dsimp only [rskMatrixEquiv, Equiv.trans_apply, matrixBiwordEquiv, biwordToTabEquiv,
      listTabPairToSSYTEquiv, Equiv.coe_fn_mk, rowsToSSYT]
    simp only [show (foldRsk true (matrixBiword A.transpose)).snd =
      (foldRsk true (matrixBiword A)).fst from hQ_eq]
    rfl

private theorem matrixBiword_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    matrixBiword (permMatrix σ) = (List.finRange n).map fun i => (i, σ i) := by
  have hrow : ∀ (L : List (Fin n)) (i a : Fin n), L.Nodup → a ∈ L →
      (L.flatMap fun j => List.replicate (if a = j then 1 else 0) (i, j)) = [(i, a)] := by
    intro L i a hnd hmem
    induction L with
    | nil => simp at hmem
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hnil : (xs.flatMap fun j => List.replicate (if a = j then 1 else 0) (i, j)) = [] :=
          List.flatMap_eq_nil_iff.mpr fun j hj => by
            have hne : a ≠ j := fun h => hnd.left (h ▸ hj)
            simp [hne]
        simp [hnil]
      · have hne : a ≠ x := fun h => hnd.left (h ▸ hmem')
        simp [hne, ih hnd.right hmem']
  unfold matrixBiword permMatrix
  trans (List.finRange n).flatMap fun i => [(i, σ i)]
  · exact List.flatMap_congr fun i _ =>
      hrow _ i (σ i) (List.nodup_finRange n) (List.mem_finRange _)
  · induction List.finRange n with
    | nil => rfl
    | cons a as ih => simp [ih]

private theorem permMatrix_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ).transpose = permMatrix σ⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, permMatrix]
  by_cases h : σ j = i
  · have h' : σ⁻¹ i = j := h ▸ Equiv.symm_apply_apply σ j
    simp only [h, h', ↓reduceIte]
  · have h' : σ⁻¹ i ≠ j := fun h2 => h (h2 ▸ Equiv.apply_symm_apply σ i)
    simp only [h, h', ↓reduceIte]

/-- Cell-for-cell foldl pin, inversion symmetry, and involution characterization for `rskPermEquiv`.
-/
theorem rskPermEquiv_eq_foldl_and_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    let pq := ((List.finRange n).map fun i => (i, σ i)).foldl
      (fun (acc : List (List (Fin n)) × List (List (Fin n))) p =>
        rskInsertStep true acc.fst acc.snd p.fst p.snd) ([], [])
    let ⟨lam, (P, Q)⟩ := rskPermEquiv n σ
    lam.val.rowLens = pq.fst.map List.length ∧
    (∀ c : YoungBox lam.val,
      some (Fin.cast lam.property (P.val c)) =
        (pq.fst[c.val.fst]?).bind (fun row => row[c.val.snd]?) ∧
      some (Fin.cast lam.property (Q.val c)) =
        (pq.snd[c.val.fst]?).bind (fun row => row[c.val.snd]?)) ∧
    rskPermEquiv n σ⁻¹ = ⟨lam, (Q, P)⟩ ∧
    (σ * σ = 1 ↔ P = Q) := by
  dsimp only
  have hsum_ones : (∑ _i : Fin n, (1 : ℕ)) = n := by simp
  have hsum_perm : ∑ i : Fin n, ∑ j : Fin n, permMatrix σ i j = n := by
    simp [permMatrix_rowSum]
  have hperm_eq_mat : ∀ (τ : Equiv.Perm (Fin n)),
      let hτ : ∑ i : Fin n, ∑ j : Fin n, permMatrix τ i j = n := by simp [permMatrix_rowSum]
      (rskPermEquiv n τ).fst = (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).fst ∧
      ∀ (heq : (rskPermEquiv n τ).fst.val = (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).fst.val)
        (c : YoungBox (rskPermEquiv n τ).fst.val),
        Fin.cast (rskPermEquiv n τ).fst.property ((rskPermEquiv n τ).snd.fst.val c) =
          (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).snd.fst.val ⟨c.val, heq ▸ c.prop⟩ ∧
        Fin.cast (rskPermEquiv n τ).fst.property ((rskPermEquiv n τ).snd.snd.val c) =
          (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).snd.snd.val ⟨c.val, heq ▸ c.prop⟩ := by
    intro τ hτ
    have haux : ∀ (m : ℕ) (hm : m = n)
        (x : Σ lam : { lam : YoungDiagram // lam.card = m },
          { P : FinSSYT lam.val n // finSSYTCount P.val = fun _ => 1 } ×
          { Q : FinSSYT lam.val n // finSSYTCount Q.val = fun _ => 1 }),
        (sigmaSSYTOneWeightToSYT hm x).fst.val = x.fst.val ∧
        ∀ (heq : (sigmaSSYTOneWeightToSYT hm x).fst.val = x.fst.val)
          (c : YoungBox (sigmaSSYTOneWeightToSYT hm x).fst.val),
          Fin.cast (sigmaSSYTOneWeightToSYT hm x).fst.property
            ((sigmaSSYTOneWeightToSYT hm x).snd.fst.val c) =
            x.snd.fst.val.val ⟨c.val, heq ▸ c.prop⟩ ∧
          Fin.cast (sigmaSSYTOneWeightToSYT hm x).fst.property
            ((sigmaSSYTOneWeightToSYT hm x).snd.snd.val c) =
            x.snd.snd.val.val ⟨c.val, heq ▸ c.prop⟩ := by
      rintro m rfl ⟨lam, ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩⟩
      exact ⟨rfl, fun _ _ => ⟨Fin.ext rfl, Fin.ext rfl⟩⟩
    have hgen : ∀ (m : ℕ) (hm : m = n) (hsum : ∑ i : Fin n, ∑ j : Fin n, permMatrix τ i j = m),
        (rskMatrixEquiv n n m ⟨permMatrix τ, hsum⟩).fst.val =
          (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).fst.val ∧
        ∀ (hyz : (rskMatrixEquiv n n m ⟨permMatrix τ, hsum⟩).fst.val =
            (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).fst.val)
          (c : YoungBox (rskMatrixEquiv n n m ⟨permMatrix τ, hsum⟩).fst.val),
          (rskMatrixEquiv n n m ⟨permMatrix τ, hsum⟩).snd.fst.val c =
            (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).snd.fst.val
              ⟨c.val, by rw [← hyz]; exact c.prop⟩ ∧
          (rskMatrixEquiv n n m ⟨permMatrix τ, hsum⟩).snd.snd.val c =
            (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).snd.snd.val
              ⟨c.val, by rw [← hyz]; exact c.prop⟩ := by
      rintro m rfl _
      exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    have h1 := haux (∑ _ : Fin n, 1) hsum_ones
      (rskContingencyEquiv (fun _ => 1) (fun _ => 1) (permToContingencyEquiv n τ))
    have h2 := hgen (∑ _ : Fin n, 1) hsum_ones
      (Finset.sum_congr rfl fun i _ => permMatrix_rowSum τ i)
    refine ⟨Subtype.ext (h1.left.trans h2.left), fun heq c => ?_⟩
    have hc1 := h1.right h1.left c
    have hc2 := h2.right h2.left ⟨c.val, h1.left ▸ c.prop⟩
    exact ⟨hc1.left.trans hc2.left, hc1.right.trans hc2.right⟩
  have hσ := hperm_eq_mat σ
  have hfold := rskMatrixEquiv_eq_foldl_insert ⟨permMatrix σ, hsum_perm⟩
  rw [matrixBiword_permMatrix σ] at hfold
  have hinv_eq : rskPermEquiv n σ⁻¹ =
      ⟨(rskPermEquiv n σ).fst, (rskPermEquiv n σ).snd.swap⟩ := by
    have hσi := hperm_eq_mat σ⁻¹
    have htr := rskMatrixEquiv_transpose (permMatrix σ) hsum_perm
    have htr' : rskMatrixEquiv n n n ⟨permMatrix σ⁻¹, by simp [permMatrix_rowSum]⟩ =
        ⟨(rskMatrixEquiv n n n ⟨permMatrix σ, hsum_perm⟩).fst,
          (rskMatrixEquiv n n n ⟨permMatrix σ, hsum_perm⟩).snd.swap⟩ := by
      convert htr using 2
      exact Subtype.ext (permMatrix_transpose σ).symm
    have hfst_inv : (rskPermEquiv n σ⁻¹).fst = (rskPermEquiv n σ).fst := by
      rw [hσi.left, congrArg Sigma.fst htr', ← hσ.left]
    refine Sigma.ext hfst_inv ?_
    have hSYT_heq : ∀ (lam₁ lam₂ : { lam : YoungDiagram // lam.card = n }) (hl : lam₁ = lam₂)
        (p₁ : SYT lam₁.val × SYT lam₁.val) (p₂ : SYT lam₂.val × SYT lam₂.val),
        (∀ c : YoungBox lam₁.val,
          (p₁.fst.val c).val = (p₂.fst.val ⟨c.val, congrArg Subtype.val hl ▸ c.prop⟩).val) →
        (∀ c : YoungBox lam₁.val,
          (p₁.snd.val c).val = (p₂.snd.val ⟨c.val, congrArg Subtype.val hl ▸ c.prop⟩).val) →
        HEq p₁ p₂ := by
      rintro _ _ rfl p₁ p₂ h1 h2
      exact heq_of_eq (Prod.ext (Subtype.ext (funext fun c => Fin.ext (h1 c)))
        (Subtype.ext (funext fun c => Fin.ext (h2 c))))
    have hsw : ∀ (x y : Σ lam : { lam : YoungDiagram // lam.card = n },
          FinSSYT lam.val n × FinSSYT lam.val n)
        (hxy : x = y) (c₁ : YoungBox x.fst.val) (c₂ : YoungBox y.fst.val),
        c₁.val = c₂.val →
        (x.snd.fst.val c₁).val = (y.snd.fst.val c₂).val ∧
        (x.snd.snd.val c₁).val = (y.snd.snd.val c₂).val := by
      rintro _ _ rfl c₁ c₂ heq
      rw [Subtype.ext heq]
      exact ⟨rfl, rfl⟩
    refine hSYT_heq _ _ hfst_inv _ _ (fun c => ?_) (fun c => ?_)
    · dsimp only [Prod.swap]
      have h1 := congrArg Fin.val (hσi.right (congrArg Subtype.val hσi.left) c).left
      have h2 := congrArg Fin.val (hσ.right (congrArg Subtype.val hσ.left)
        ⟨c.val, congrArg Subtype.val hfst_inv ▸ c.prop⟩).right
      simp only [Fin.val_cast] at h1 h2
      rw [h1, h2]
      exact (hsw _ _ htr' _ _ rfl).left
    · dsimp only [Prod.swap]
      have h1 := congrArg Fin.val (hσi.right (congrArg Subtype.val hσi.left) c).right
      have h2 := congrArg Fin.val (hσ.right (congrArg Subtype.val hσ.left)
        ⟨c.val, congrArg Subtype.val hfst_inv ▸ c.prop⟩).left
      simp only [Fin.val_cast] at h1 h2
      rw [h1, h2]
      exact (hsw _ _ htr' _ _ rfl).right
  refine ⟨(congrArg (fun x : { lam : YoungDiagram // lam.card = n } => x.val.rowLens)
      hσ.left).trans hfold.left, fun c => ?_, hinv_eq, ?_⟩
  · have hc := hσ.right (congrArg Subtype.val hσ.left) c
    rw [hc.left, hc.right]
    exact hfold.right ⟨c.val, congrArg Subtype.val hσ.left ▸ c.prop⟩
  · have hmul_iff : σ * σ = 1 ↔ σ⁻¹ = σ :=
      ⟨inv_eq_of_mul_eq_one_right, fun h => (congrArg (· * σ) h.symm).trans (inv_mul_cancel σ)⟩
    rw [hmul_iff, ← (rskPermEquiv n).injective.eq_iff, hinv_eq]
    exact ⟨fun h => (Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp h).right)).left.symm,
      fun h => Sigma.ext rfl (heq_of_eq (Prod.ext h.symm h))⟩

/-- **Frobenius–Young degree-square identity** and **involution enumeration identity**. -/
theorem frobenius_young_and_involution_card (n : ℕ) :
    (∑ lam : { lam : YoungDiagram // lam.card = n }, (sytFinset lam.val).card ^ 2 = n.factorial) ∧
    (∑ lam : { lam : YoungDiagram // lam.card = n }, (sytFinset lam.val).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ * σ = 1).card) := by
  constructor
  · have hcard := Fintype.card_congr (rskPermEquiv n)
    rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_sigma] at hcard
    rw [hcard]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [Fintype.card_prod, Fintype.card_coe, sq]
  · have hbij : (∑ lam : { lam : YoungDiagram // lam.card = n }, (sytFinset lam.val).card) =
        Fintype.card (Σ lam : { lam : YoungDiagram // lam.card = n }, SYT lam.val) := by
      rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl fun lam _ => (Fintype.card_coe _).symm
    rw [hbij, ← Finset.card_univ]
    refine Finset.card_bij
      (fun x _ => (rskPermEquiv n).symm ⟨x.fst, (x.snd, x.snd)⟩)
      (fun x _ => by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hp := rskPermEquiv_eq_foldl_and_inv ((rskPermEquiv n).symm ⟨x.fst, (x.snd, x.snd)⟩)
        rw [(rskPermEquiv n).apply_symm_apply] at hp
        exact hp.right.right.right.mpr rfl)
      (fun ⟨l₁, t₁⟩ _ ⟨l₂, t₂⟩ _ h => by
        have h1 := congrArg (rskPermEquiv n) h
        rw [(rskPermEquiv n).apply_symm_apply, (rskPermEquiv n).apply_symm_apply] at h1
        have hf : l₁ = l₂ := congrArg Sigma.fst h1
        subst hf
        exact Sigma.ext rfl
          (heq_of_eq (Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp h1).right)).left))
      (fun σ hσ => by
        have heq := (rskPermEquiv_eq_foldl_and_inv σ).right.right.right.mp
          (Finset.mem_filter.mp hσ).right
        refine ⟨⟨(rskPermEquiv n σ).fst, (rskPermEquiv n σ).snd.fst⟩, Finset.mem_univ _, ?_⟩
        apply (rskPermEquiv n).injective
        rw [(rskPermEquiv n).apply_symm_apply]
        exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl heq)))

private theorem rename_schurPoly_mul {R : Type u} [CommRing R] (m n : ℕ)
    (lam₁ lam₂ : YoungDiagram) :
    MvPolynomial.rename Sum.inl (schurPoly R n lam₁) *
      MvPolynomial.rename Sum.inr (schurPoly R m lam₂) =
    ∑ p : FinSSYT lam₁ n × FinSSYT lam₂ m,
      (∏ j : Fin n, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
          finSSYTCount p.fst.val j) *
        ∏ i : Fin m, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
          finSSYTCount p.snd.val i := by
  rw [schurPoly_eq_sum_monomial, schurPoly_eq_sum_monomial, map_sum, map_sum,
    Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm : ∀ (T₁ : FinSSYT lam₁ n) (T₂ : FinSSYT lam₂ m),
      (MvPolynomial.rename Sum.inl
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (finSSYTCount T₁.val)) (1 : R))) *
        (MvPolynomial.rename Sum.inr
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (finSSYTCount T₂.val)) (1 : R))) =
      (∏ j : Fin n, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
          finSSYTCount T₁.val j) *
        ∏ i : Fin m, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
          finSSYTCount T₂.val i := by
    intro T₁ T₂
    rw [Cslib.MvPolynomial.monomial_equivFunOnFinite_eq_prod,
      Cslib.MvPolynomial.monomial_equivFunOnFinite_eq_prod, map_prod, map_prod]
    congr 1 <;> refine Finset.prod_congr rfl fun _ _ => by rw [map_pow, MvPolynomial.rename_X]
  rw [Finset.sum_congr rfl fun x _ => hterm x.fst x.snd]
  rfl

private theorem sum_schur_eq_sum_equiv {R : Type u} [CommRing R] {α : Type*} [Fintype α]
    (m n d : ℕ) (fShape : YoungDiagram → YoungDiagram)
    (e : α ≃ Σ lam : { lam : YoungDiagram // lam.card = d },
      FinSSYT (fShape lam.val) n × FinSSYT lam.val m)
    (wCol : α → Fin n → ℕ) (wRow : α → Fin m → ℕ)
    (hwt : ∀ a : α,
      (∀ j : Fin n, finSSYTCount (e a).snd.fst.val j = wCol a j) ∧
      (∀ i : Fin m, finSSYTCount (e a).snd.snd.val i = wRow a i)) :
    ∑ lam : { lam : YoungDiagram // lam.card = d },
        MvPolynomial.rename Sum.inl (schurPoly R n (fShape lam.val)) *
          MvPolynomial.rename Sum.inr (schurPoly R m lam.val) =
      ∑ a : α,
        ((∏ j : Fin n,
            (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^ wCol a j) *
          ∏ i : Fin m,
            (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^ wRow a i) := by
  have h1 : (∑ lam : { lam : YoungDiagram // lam.card = d },
        MvPolynomial.rename Sum.inl (schurPoly R n (fShape lam.val)) *
          MvPolynomial.rename Sum.inr (schurPoly R m lam.val)) =
      ∑ x : Σ lam : { lam : YoungDiagram // lam.card = d },
          FinSSYT (fShape lam.val) n × FinSSYT lam.val m,
        (∏ j : Fin n, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
            finSSYTCount x.snd.fst.val j) *
          ∏ i : Fin m, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
            finSSYTCount x.snd.snd.val i := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun lam _ => rename_schurPoly_mul m n (fShape lam.val) lam.val
  rw [h1]
  refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
  obtain ⟨hwc, hwr⟩ := hwt a
  congr 1
  · refine Finset.prod_congr rfl fun j _ => by rw [hwc j]
  · refine Finset.prod_congr rfl fun i _ => by rw [hwr i]

/-- **Cauchy Schur identity** in degree `N` over every commutative ring `R`. -/
theorem cauchy_schur_identity (R : Type u) [CommRing R] (m n N : ℕ) :
    ∑ lam : { lam : YoungDiagram // lam.card = N },
        MvPolynomial.rename Sum.inl (schurPoly R n lam.val) *
          MvPolynomial.rename Sum.inr (schurPoly R m lam.val) =
      ∑ A : { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N },
        ((∏ j : Fin n,
            (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (∑ i : Fin m, A.val i j)) *
          ∏ i : Fin m,
            (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (∑ j : Fin n, A.val i j)) :=
  sum_schur_eq_sum_equiv m n N id (rskMatrixEquiv m n N)
    (fun A j => ∑ i : Fin m, A.val i j) (fun A i => ∑ j : Fin n, A.val i j)
    fun A => by
      have hw := rskMatrixEquiv_weights A
      rcases hres : rskMatrixEquiv m n N A with ⟨lam, P, Q⟩
      rw [hres] at hw
      exact hw

private theorem prod_bool_matrix_fiber {M : Type*} [CommMonoid M] {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ]
    (e : ι × κ ≃ σ) (P : σ → Prop) [DecidablePred P] (v : ι → M) :
    ∏ i : ι, v i ^ (Finset.univ.filter fun k : κ => P (e (i, k))).card =
      ∏ p ∈ Finset.univ.filter (fun s : σ => P s), v (e.symm p).fst := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ.filter fun s : σ => P s)
    (t := Finset.univ) (g := fun s => (e.symm s).fst) (f := fun s => v (e.symm s).fst)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl fun s hs => congrArg v (Finset.mem_filter.mp hs).right,
    Finset.prod_const]
  congr 1
  refine Finset.card_bij (fun k _ => e (i, k))
    (fun k hk => Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).right⟩, by simp⟩)
    (fun _ _ _ _ h => (Prod.ext_iff.mp (e.injective h)).right)
    (fun s hs => by
      obtain ⟨h1, hi⟩ := Finset.mem_filter.mp hs
      have heq : e (i, (e.symm s).snd) = s := by
        rw [← hi, Prod.mk.eta, e.apply_symm_apply]
      exact ⟨(e.symm s).snd, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        heq.symm ▸ (Finset.mem_filter.mp h1).right⟩, heq⟩)

/-- **Dual Cauchy Schur identity** (both degree-`N` and full product `∏ (1 + X_j Y_i)`) over every
commutative ring `R`. -/
theorem dual_cauchy_schur_identity (R : Type u) [CommRing R] (m n N : ℕ) :
    (∑ lam : { lam : YoungDiagram // lam.card = N },
        MvPolynomial.rename Sum.inl (schurPoly R n lam.val.transpose) *
          MvPolynomial.rename Sum.inr (schurPoly R m lam.val) =
      ∑ B : { B : Matrix (Fin m) (Fin n) Bool //
          (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = N },
        ((∏ j : Fin n,
            (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (Finset.univ.filter fun i : Fin m => B.val i j = true).card) *
          ∏ i : Fin m,
            (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (Finset.univ.filter fun j : Fin n => B.val i j = true).card)) ∧
    (∑ d ∈ Finset.range (m * n + 1), ∑ lam : { lam : YoungDiagram // lam.card = d },
        MvPolynomial.rename Sum.inl (schurPoly R n lam.val.transpose) *
          MvPolynomial.rename Sum.inr (schurPoly R m lam.val) =
      ∏ i : Fin m, ∏ j : Fin n,
        (1 + (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) *
          MvPolynomial.X (Sum.inr i))) := by
  have hdeg : ∀ d : ℕ,
      (∑ lam : { lam : YoungDiagram // lam.card = d },
          MvPolynomial.rename Sum.inl (schurPoly R n lam.val.transpose) *
            MvPolynomial.rename Sum.inr (schurPoly R m lam.val)) =
      ∑ B : { B : Matrix (Fin m) (Fin n) Bool //
          (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = d },
        ((∏ j : Fin n,
            (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (Finset.univ.filter fun i : Fin m => B.val i j = true).card) *
          ∏ i : Fin m,
            (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (Finset.univ.filter fun j : Fin n => B.val i j = true).card) := fun d =>
    sum_schur_eq_sum_equiv m n d YoungDiagram.transpose (dualRskMatrixEquiv m n d)
      (fun B j => (Finset.univ.filter fun i : Fin m => B.val i j = true).card)
      (fun B i => (Finset.univ.filter fun j : Fin n => B.val i j = true).card)
      fun B => by
        have hw := dualRskMatrixEquiv_weights B
        rcases hres : dualRskMatrixEquiv m n d B with ⟨lam, P, Q⟩
        rw [hres] at hw
        exact hw
  refine ⟨hdeg N, ?_⟩
  rw [Finset.sum_congr rfl fun d _ => hdeg d]
  let wt : Matrix (Fin m) (Fin n) Bool → ℕ :=
    fun B => (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card
  let term : Matrix (Fin m) (Fin n) Bool → MvPolynomial (Fin n ⊕ Fin m) R := fun B =>
    (∏ j : Fin n, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
        (Finset.univ.filter fun i : Fin m => B i j = true).card) *
      ∏ i : Fin m, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
        (Finset.univ.filter fun j : Fin n => B i j = true).card
  have hsum_all :
      (∑ d ∈ Finset.range (m * n + 1),
        ∑ B : { B : Matrix (Fin m) (Fin n) Bool // wt B = d }, term B.val) =
      ∑ B : Matrix (Fin m) (Fin n) Bool, term B := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := wt) (t := Finset.range (m * n + 1)) fun B _ => by
      have hle : wt B ≤ Fintype.card (Fin m × Fin n) := Finset.card_le_univ _
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
      exact Finset.mem_range.mpr (by omega)]
    exact Finset.sum_congr rfl fun d _ =>
      Finset.sum_bij (fun B _ => B.val)
        (fun B _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.property⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun B hB => ⟨⟨B, (Finset.mem_filter.mp hB).right⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
  change (∑ d ∈ Finset.range (m * n + 1),
      ∑ B : { B : Matrix (Fin m) (Fin n) Bool // wt B = d }, term B.val) = _
  rw [hsum_all]
  have hrhs : (∏ i : Fin m, ∏ j : Fin n,
        (1 + (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) *
          MvPolynomial.X (Sum.inr i))) =
      ∑ S : Finset (Fin m × Fin n),
        ∏ p ∈ S, ((MvPolynomial.X (Sum.inl p.snd) : MvPolynomial (Fin n ⊕ Fin m) R) *
          MvPolynomial.X (Sum.inr p.fst)) := by
    rw [← Fintype.prod_prod_type', Finset.prod_congr rfl fun _ _ => add_comm _ _, Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin m × Fin n)).powerset = Finset.univ := by
      ext S
      simp
    rw [hpow]
    exact Finset.sum_congr rfl fun S _ => by simp
  rw [hrhs]
  refine Finset.sum_bij
    (fun B _ => Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true)
    (fun _ _ => Finset.mem_univ _)
    (fun B₁ _ B₂ _ h => by
      ext i j
      have hm := Finset.ext_iff.mp h (i, j)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact Bool.eq_iff_iff.mpr hm)
    (fun S _ => ⟨fun i j => decide ((i, j) ∈ S), Finset.mem_univ _, by
      ext ⟨i, j⟩
      simp⟩)
    (fun B _ => ?_)
  dsimp only [term]
  rw [Finset.prod_mul_distrib]
  congr 1
  · exact prod_bool_matrix_fiber (Equiv.prodComm (Fin n) (Fin m))
      (fun p : Fin m × Fin n => B p.fst p.snd = true)
      (fun j => (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R))
  · exact prod_bool_matrix_fiber (Equiv.refl (Fin m × Fin n))
      (fun p : Fin m × Fin n => B p.fst p.snd = true)
      (fun i => (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R))


end Cslib.Combinatorics.RSK
