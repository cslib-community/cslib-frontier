/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Pairwise
public import Mathlib.Order.Defs.LinearOrder

/-!
# Parametric Schensted Row-Bumping and Reverse-Bumping Engine

Pure-Mathlib, strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) `strict : Bool`-parameterized Schensted row-bumping and reverse-bumping
engine shared by `YoungTableaux.RSK` (standard and dual RSK) and
`SymmetricFunctions.BenderKnuthPieriRulesAndKostkaSchurBasis` (horizontal and vertical Pieri
bijections):

* **Single-row bumping and unbumping:** `bumpRow`, `unbumpRow`, `bumpIdx`, `bumpRow_spec`.
* **Multi-row tableau insertion and reverse-bumping:** `insertP`, `insertPos`, `rskInsertStep`,
  `schenstedP`, `unbumpFromRow`, `insertP_spec`, `insertP_sum_length`, `unbumpFromRow_insertP`,
  and `unbumpFromRow_spec`.
* **Path-comparison lemmas (for Pieri and Q-tableau invariants):** `insertPos_path_comparison`
  (horizontal) and `insertPos_colRel_comparison` (vertical).

## References

* C. Schensted, *Longest increasing and decreasing subsequences*, Canad. J. Math. 13 (1961),
  179–191.
* [D. E. Knuth, *The Art of Computer Programming*, Vol. 3][Knuth1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.YoungTableaux

/-! ### 1. Single-row bumping, unbumping, and `rskInsertStep` -/

/-- Single-row Schensted bumping (`strict = true` bumps leftmost `y > x`; `strict = false` bumps
leftmost `y ≥ x`). -/
@[expose] def bumpRow {α : Type*} [LinearOrder α] (strict : Bool) (x : α) :
    List α → List α × Option α
  | [] => ([x], none)
  | y :: ys =>
    if (if strict then decide (x < y) else decide (x ≤ y)) then
      (x :: ys, some y)
    else
      let res := bumpRow strict x ys
      (y :: res.fst, res.snd)

/-- Single-row inverse Schensted unbumping (replaces rightmost `z < y` resp. `z ≤ y`). -/
@[expose] def unbumpRow {α : Type*} [LinearOrder α] (strict : Bool) (y : α) :
    List α → Option (List α × α)
  | [] => none
  | z :: zs =>
    match unbumpRow strict y zs with
    | some res => some (z :: res.fst, res.snd)
    | none =>
      if (if strict then decide (z < y) else decide (z ≤ y)) then
        some (y :: zs, z)
      else
        none

/-- Single RSK insertion step updating the `(P, Q)` list-tableau pair with `(q, p)`. -/
@[expose] def rskInsertStep {α β : Type*} [LinearOrder α] (strict : Bool) :
    List (List α) → List (List β) → β → α → List (List α) × List (List β)
  | [], _, q, p => ([[p]], [[q]])
  | rP :: restP, [], q, p =>
    let b := bumpRow strict p rP
    match b.snd with
    | none => (b.fst :: restP, [[q]])
    | some p' =>
      let recRes := rskInsertStep strict restP [] q p'
      (b.fst :: recRes.fst, [] :: recRes.snd)
  | rP :: restP, rQ :: restQ, q, p =>
    let b := bumpRow strict p rP
    match b.snd with
    | none => (b.fst :: restP, (rQ ++ [q]) :: restQ)
    | some p' =>
      let recRes := rskInsertStep strict restP restQ q p'
      (b.fst :: recRes.fst, rQ :: recRes.snd)

/-- Schensted insertion tableau `P(w)` of a word `w`. -/
@[expose] def schenstedP {α : Type*} [LinearOrder α] (w : List α) : List (List α) :=
  (w.foldl (fun (acc : List (List α) × List (List ℕ)) x =>
    rskInsertStep true acc.fst acc.snd 0 x) ([], [])).fst

/-- Transitivity of `rowRel strict`. -/
theorem rowRel_trans {α : Type*} [LinearOrder α] {strict : Bool} {a b c : α}
    (h1 : rowRel strict a b) (h2 : rowRel strict b c) : rowRel strict a c := by
  cases strict <;> simp only [rowRel, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  · exact lt_trans h1 h2
  · exact le_trans h1 h2

private theorem decide_colRel_eq {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) :
    (if strict then decide (a < b) else decide (a ≤ b)) = decide (colRel strict a b) := by
  cases strict <;> simp [colRel]

private theorem not_colRel_iff {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) :
    ¬ colRel strict a b ↔ rowRel strict b a := by
  cases strict <;> simp [colRel, rowRel]

private theorem colRel_of_rowRel_colRel {α : Type*} [LinearOrder α] {strict : Bool} {a b c : α}
    (h1 : rowRel strict a b) (h2 : colRel strict b c) : colRel strict a c := by
  cases strict <;> simp only [rowRel, colRel, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  · exact le_of_lt (lt_of_lt_of_le h1 h2)
  · exact lt_of_le_of_lt h1 h2

private theorem colRel_of_colRel_rowRel {α : Type*} [LinearOrder α] {strict : Bool} {a b c : α}
    (h1 : colRel strict a b) (h2 : rowRel strict b c) : colRel strict a c := by
  cases strict <;> simp only [rowRel, colRel, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  · exact le_of_lt (lt_of_le_of_lt h1 h2)
  · exact lt_of_lt_of_le h1 h2

private theorem le_of_colRel {α : Type*} [LinearOrder α] {strict : Bool} {a b : α}
    (h : colRel strict a b) : a ≤ b := by
  cases strict <;> simp only [colRel, Bool.false_eq_true, ↓reduceIte] at h
  · exact h
  · exact le_of_lt h

private theorem colRel_of_le {α : Type*} [LinearOrder α] {strict : Bool} {a' a b b' : α}
    (ha : a' ≤ a) (h : colRel strict a b) (hb : b ≤ b') : colRel strict a' b' := by
  cases strict <;> simp only [colRel, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact ha.trans (h.trans hb)
  · exact lt_of_le_of_lt ha (lt_of_lt_of_le h hb)

/-- Index at which `bumpRow strict x row` inserts or bumps `x`. -/
@[expose] def bumpIdx {α : Type*} [LinearOrder α] (strict : Bool) (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if colRel strict x y then 0 else 1 + bumpIdx strict x ys

/-- `bumpIdx strict x row` is bounded by `row.length`. -/
theorem bumpIdx_le_length {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) : bumpIdx strict x row ≤ row.length := by
  induction row with
  | nil => simp [bumpIdx]
  | cons y ys ih =>
    simp only [bumpIdx, List.length_cons]
    split_ifs <;> omega

/-- Length of the updated row after `bumpRow`. -/
theorem bumpRow_fst_length {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) :
    (bumpRow strict x row).fst.length =
      if (bumpRow strict x row).snd.isNone then row.length + 1 else row.length := by
  induction row with
  | nil => rfl
  | cons y ys ih =>
    simp only [bumpRow, decide_colRel_eq]
    by_cases hxy : colRel strict x y
    · simp [hxy]
    · cases h : (bumpRow strict x ys).snd <;> simp [hxy, ih, h]

private theorem bumpRow_fst_getElem_bumpIdx {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) :
    ∃ h : bumpIdx strict x row < (bumpRow strict x row).fst.length,
      (bumpRow strict x row).fst[bumpIdx strict x row]'h = x := by
  induction row with
  | nil => exact ⟨by simp [bumpRow, bumpIdx], rfl⟩
  | cons y ys ih =>
    simp only [bumpRow, bumpIdx, decide_colRel_eq]
    by_cases hxy : colRel strict x y
    · exact ⟨by simp [hxy], by simp [hxy]⟩
    · obtain ⟨h, hget⟩ := ih
      refine ⟨?_, ?_⟩
      · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_comm 1,
          List.getElem_cons_succ]
        exact hget

/-- Entries of `(bumpRow strict x row).fst` outside `bumpIdx strict x row` are unchanged. -/
theorem bumpRow_fst_getElem_ne {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) {c : ℕ} (hc : c < row.length) (hc' : c < (bumpRow strict x row).fst.length)
    (hne : c ≠ bumpIdx strict x row) :
    (bumpRow strict x row).fst[c]'hc' = row[c]'hc := by
  induction row generalizing c with
  | nil => simp at hc
  | cons y ys ih =>
    simp only [bumpRow, bumpIdx, decide_colRel_eq] at hc' hne ⊢
    by_cases hxy : colRel strict x y
    · simp only [hxy, decide_true, ↓reduceIte] at hc' hne ⊢
      cases c with
      | zero => exact absurd rfl hne
      | succ c' => rfl
    · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte] at hc' hne ⊢
      cases c with
      | zero => rfl
      | succ c' =>
        exact ih (Nat.lt_of_succ_lt_succ hc) (Nat.lt_of_succ_lt_succ hc') (by omega)

private theorem bumpRow_fst_getElem_le {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) {c : ℕ} (hc : c < row.length) (hc' : c < (bumpRow strict x row).fst.length) :
    (bumpRow strict x row).fst[c]'hc' ≤ row[c]'hc := by
  induction row generalizing c with
  | nil => simp at hc
  | cons y ys ih =>
    simp only [bumpRow, decide_colRel_eq] at hc' ⊢
    by_cases hxy : colRel strict x y
    · simp only [hxy, decide_true, ↓reduceIte] at hc' ⊢
      cases c with
      | zero => exact le_of_colRel hxy
      | succ c' => exact le_rfl
    · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte] at hc' ⊢
      cases c with
      | zero => exact le_rfl
      | succ c' => exact ih (Nat.lt_of_succ_lt_succ hc) (Nat.lt_of_succ_lt_succ hc')

/-- Complete specification of single-row `bumpRow`: preserves `rowRel`-sortedness, conserves
multiset counts, and characterizes the append vs bump split. -/
theorem bumpRow_spec {α : Type*} [LinearOrder α] (strict : Bool) (x : α) (row : List α)
    (hrow : row.Pairwise (rowRel strict)) :
    let res := bumpRow strict x row
    res.fst.Pairwise (rowRel strict) ∧
    (∀ a : α, res.fst.count a +
      (match res.snd with | none => 0 | some y => if y = a then 1 else 0) =
      row.count a + (if x = a then 1 else 0)) ∧
    (match res.snd with
    | none =>
      res.fst = row ++ [x] ∧ bumpIdx strict x row = row.length ∧ ∀ z ∈ row, rowRel strict z x
    | some y =>
      ∃ pre suf : List α,
        row = pre ++ y :: suf ∧ res.fst = pre ++ x :: suf ∧
        pre.length = bumpIdx strict x row ∧
        colRel strict x y ∧
        (∀ z ∈ pre, rowRel strict z x) ∧
        (∀ w ∈ suf, rowRel strict y w)) := by
  induction row with
  | nil =>
    refine ⟨by simp [bumpRow], fun a => by by_cases h : x = a <;> simp [bumpRow, h], by
      simp [bumpRow, bumpIdx]⟩
  | cons y ys ih =>
    rw [List.pairwise_cons] at hrow
    obtain ⟨ih_pw, ih_cnt, ih_match⟩ := ih hrow.right
    simp only [bumpRow, decide_colRel_eq, bumpIdx]
    by_cases hxy : colRel strict x y
    · simp only [hxy, decide_true, ↓reduceIte]
      refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, hrow.right⟩, fun a => ?_,
        ⟨[], ys, rfl, rfl, rfl, trivial, fun _ h => by simp at h, hrow.left⟩⟩
      · have hyz := hrow.left z hz
        cases strict <;> simp only [rowRel, colRel, Bool.false_eq_true, ↓reduceIte] at hxy hyz ⊢
        · exact lt_of_le_of_lt hxy hyz
        · exact le_of_lt (lt_of_lt_of_le hxy hyz)
      · simp only [List.count_cons, beq_iff_eq]
        omega
    · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hyx : rowRel strict y x := (not_colRel_iff strict x y).mp hxy
      cases hrec : bumpRow strict x ys with
      | mk row' out =>
        rw [hrec] at ih_pw ih_cnt ih_match
        cases out with
        | none =>
          obtain ⟨rfl, hidx, hall⟩ := ih_match
          refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, ih_pw⟩, fun a => ?_,
            ⟨rfl, by simp [List.length_cons, hidx, Nat.add_comm], fun z hz => ?_⟩⟩
          · rcases List.mem_append.mp hz with hz1 | hz2
            · exact hrow.left z hz1
            · rw [List.mem_singleton.mp hz2]
              exact hyx
          · have hc := ih_cnt a
            simp only [List.count_cons] at hc ⊢
            omega
          · rcases List.mem_cons.mp hz with rfl | hz'
            · exact hyx
            · exact hall z hz'
        | some b =>
          obtain ⟨pre, suf, hys_eq, hrow'_eq, hpre_len, hxb, hpre_rel, hsuf_rel⟩ := ih_match
          refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, ih_pw⟩, fun a => ?_,
            ⟨y :: pre, suf, by simp [hys_eq], congrArg (y :: ·) hrow'_eq,
              by simp [hpre_len, Nat.add_comm], hxb, fun z hz => ?_, hsuf_rel⟩⟩
          · rw [hrow'_eq] at hz
            rcases List.mem_append.mp hz with hz1 | hz2
            · exact hrow.left z (hys_eq ▸ List.mem_append_left _ hz1)
            · rcases List.mem_cons.mp hz2 with rfl | hz3
              · exact hyx
              · exact hrow.left z (hys_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem b hz3))
          · have hc := ih_cnt a
            simp only [List.count_cons] at hc ⊢
            omega
          · rcases List.mem_cons.mp hz with rfl | hz'
            · exact hyx
            · exact hpre_rel z hz'

private theorem unbumpRow_eq_none_of_forall {α : Type*} [LinearOrder α] (strict : Bool) (y : α)
    (l : List α) (hl : ∀ w ∈ l, ¬ colRel strict w y) :
    unbumpRow strict y l = none := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    simp only [unbumpRow, decide_colRel_eq]
    rw [ih (fun w hw => hl w (List.mem_cons_of_mem z hw))]
    have hz : ¬ colRel strict z y := hl z List.mem_cons_self
    simp [hz]

private theorem unbumpRow_of_split {α : Type*} [LinearOrder α] (strict : Bool) (y x : α)
    (pre suf : List α) (hxy : colRel strict x y) (hsuf : ∀ w ∈ suf, rowRel strict y w) :
    unbumpRow strict y (pre ++ x :: suf) = some (pre ++ y :: suf, x) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, unbumpRow, decide_colRel_eq]
    rw [unbumpRow_eq_none_of_forall strict y suf
      (fun w hw => (not_colRel_iff strict w y).mpr (hsuf w hw))]
    simp [hxy]
  | cons a rest ih =>
    simp only [List.cons_append, unbumpRow]
    rw [ih]

private theorem unbumpRow_bumpRow {α : Type*} [LinearOrder α] (strict : Bool) (x y : α)
    (row row' : List α) (hrow : row.Pairwise (rowRel strict))
    (hb : bumpRow strict x row = (row', some y)) :
    unbumpRow strict y row' = some (row, x) := by
  have hspec := (bumpRow_spec strict x row hrow).right.right
  rw [hb] at hspec
  obtain ⟨pre, suf, rfl, rfl, _, hxy, _, hsuf⟩ := hspec
  exact unbumpRow_of_split strict y x pre suf hxy hsuf

private theorem unbumpRow_spec {α : Type*} [LinearOrder α] (strict : Bool) (y : α) (row' : List α)
    (hrow' : row'.Pairwise (rowRel strict)) (hex : ∃ z ∈ row', colRel strict z y) :
    ∃ pre suf x,
      row' = pre ++ x :: suf ∧
      unbumpRow strict y row' = some (pre ++ y :: suf, x) ∧
      colRel strict x y ∧
      (∀ z ∈ pre, rowRel strict z x) ∧
      (∀ w ∈ suf, rowRel strict y w) ∧
      (pre ++ y :: suf).Pairwise (rowRel strict) ∧
      bumpRow strict x (pre ++ y :: suf) = (row', some y) := by
  induction row' with
  | nil =>
    rcases hex with ⟨_, h, _⟩
    simp at h
  | cons z zs ih =>
    rw [List.pairwise_cons] at hrow'
    by_cases hzs : ∃ w ∈ zs, colRel strict w y
    · obtain ⟨pre, suf, x, hzs_eq, hunb, hxy, hpre, hsuf, hpw_new, hbm⟩ := ih hrow'.right hzs
      have hzx : rowRel strict z x :=
        hrow'.left x (hzs_eq ▸ List.mem_append_right _ List.mem_cons_self)
      refine ⟨z :: pre, suf, x, by simp [hzs_eq], by simp [unbumpRow, hunb], hxy, fun a ha => ?_,
        hsuf, List.pairwise_cons.mpr ⟨fun a ha => ?_, hpw_new⟩, ?_⟩
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact hzx
        · exact hpre a ha'
      · rcases List.mem_append.mp ha with ha1 | ha2
        · exact hrow'.left a (hzs_eq ▸ List.mem_append_left _ ha1)
        · rcases List.mem_cons.mp ha2 with rfl | ha3
          · cases strict <;> simp only [rowRel, colRel, Bool.false_eq_true, ↓reduceIte] at hzx hxy ⊢
            · exact lt_of_lt_of_le hzx hxy
            · exact le_of_lt (lt_of_le_of_lt hzx hxy)
          · exact hrow'.left a (hzs_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem x ha3))
      · have hnot : ¬ colRel strict x z := (not_colRel_iff strict x z).mpr hzx
        simp only [List.cons_append, bumpRow, decide_colRel_eq, hnot, decide_false,
          Bool.false_eq_true, ↓reduceIte, hbm, hzs_eq]
    · have hz_col : colRel strict z y := by
        rcases hex with ⟨w, hw, hwy⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hwy
        · exact absurd ⟨w, hw', hwy⟩ hzs
      have hsuf_not : ∀ w ∈ zs, ¬ colRel strict w y := fun w hw h => hzs ⟨w, hw, h⟩
      have hsuf_rel : ∀ w ∈ zs, rowRel strict y w :=
        fun w hw => (not_colRel_iff strict w y).mp (hsuf_not w hw)
      refine ⟨[], zs, z, rfl, ?_, hz_col, fun _ h => by simp at h, hsuf_rel,
        List.pairwise_cons.mpr ⟨hsuf_rel, hrow'.right⟩,
        by simp only [List.nil_append, bumpRow, decide_colRel_eq, hz_col, decide_true, ↓reduceIte]⟩
      unfold unbumpRow
      rw [unbumpRow_eq_none_of_forall strict y zs hsuf_not, decide_colRel_eq]
      simp [hz_col]

private theorem exists_colRel_of_unbumpRow_eq_some {α : Type*} [LinearOrder α] {strict : Bool}
    {y x : α} {row row' : List α} (hu : unbumpRow strict y row = some (row', x)) :
    ∃ z ∈ row, colRel strict z y := by
  by_contra hnot
  push Not at hnot
  rw [unbumpRow_eq_none_of_forall strict y row hnot] at hu
  cases hu

private theorem bumpRow_col_lt_of_rowRel {α : Type*} [LinearOrder α] (strict : Bool)
    (x₁ x₂ : α) (row : List α) (hrow : row.Pairwise (rowRel strict)) (h12 : rowRel strict x₁ x₂) :
    let r₁ := bumpRow strict x₁ row
    let r₂ := bumpRow strict x₂ r₁.fst
    bumpIdx strict x₁ row < bumpIdx strict x₂ r₁.fst ∧
    (r₁.snd = none → r₂.snd = none) ∧
    (∀ y₁ y₂, r₁.snd = some y₁ → r₂.snd = some y₂ → rowRel strict y₁ y₂) := by
  induction row with
  | nil =>
    have hnot : ¬ colRel strict x₂ x₁ := (not_colRel_iff strict x₂ x₁).mpr h12
    simp [bumpRow, bumpIdx, decide_colRel_eq, hnot]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hrow
    simp only [bumpRow, bumpIdx, decide_colRel_eq]
    by_cases hx1y : colRel strict x₁ y
    · have hnot : ¬ colRel strict x₂ x₁ := (not_colRel_iff strict x₂ x₁).mpr h12
      simp only [hx1y, decide_true, ↓reduceIte, bumpRow, bumpIdx, decide_colRel_eq, hnot,
        decide_false, Bool.false_eq_true]
      refine ⟨by omega, (fun h => by cases h), fun y₁ y₂ h1 h2 => ?_⟩
      cases h1
      have hspec := (bumpRow_spec strict x₂ ys hrow.right).right.right
      rw [h2] at hspec
      obtain ⟨pre, suf, hys_eq, _, _, _, _, _⟩ := hspec
      exact hrow.left y₂ (hys_eq ▸ List.mem_append_right _ List.mem_cons_self)
    · have hyx2 : rowRel strict y x₂ := rowRel_trans ((not_colRel_iff strict x₁ y).mp hx1y) h12
      have hnot2 : ¬ colRel strict x₂ y := (not_colRel_iff strict x₂ y).mpr hyx2
      simp only [hx1y, decide_false, Bool.false_eq_true, ↓reduceIte, bumpRow, bumpIdx,
        decide_colRel_eq, hnot2]
      obtain ⟨hlt, hnone, hsome⟩ := ih hrow.right
      exact ⟨by omega, hnone, hsome⟩

private theorem unbumpRow_rowRel_of_rowRel {α : Type*} [LinearOrder α] (strict : Bool)
    (y₁ y₂ x₁ x₂ : α) (row' row₁ row₀ : List α)
    (hrow' : row'.Pairwise (rowRel strict))
    (h12 : rowRel strict y₁ y₂)
    (hu2 : unbumpRow strict y₂ row' = some (row₁, x₂))
    (hu1 : unbumpRow strict y₁ row₁ = some (row₀, x₁)) :
    rowRel strict x₁ x₂ := by
  obtain ⟨pre2, suf2, x2', _, hu2', _, hpre2, hsuf2, hpw1, _⟩ :=
    unbumpRow_spec strict y₂ row' hrow' (exists_colRel_of_unbumpRow_eq_some hu2)
  rw [hu2'] at hu2
  cases hu2
  obtain ⟨pre1, suf1, x1', hrow1_eq, hu1', hxy1, _, _, _, _⟩ :=
    unbumpRow_spec strict y₁ (pre2 ++ y₂ :: suf2) hpw1 (exists_colRel_of_unbumpRow_eq_some hu1)
  rw [hu1'] at hu1
  cases hu1
  have hlt_len : pre1.length < (pre2 ++ y₂ :: suf2).length := by
    rw [hrow1_eq]
    simp
  have hx1_eq : (pre2 ++ y₂ :: suf2)[pre1.length]'hlt_len = x₁ := by
    simp [hrow1_eq]
  have hlen_lt : pre1.length < pre2.length := by
    by_contra hge
    rw [List.getElem_append_right (not_lt.mp hge)] at hx1_eq
    have hx1_in : x₁ ∈ y₂ :: suf2 := hx1_eq ▸ List.getElem_mem _
    rcases List.mem_cons.mp hx1_in with rfl | hx1_suf
    · exact (not_colRel_iff strict x₁ y₁).mpr h12 hxy1
    · exact (not_colRel_iff strict x₁ y₁).mpr (rowRel_trans h12 (hsuf2 x₁ hx1_suf)) hxy1
  rw [List.getElem_append_left hlen_lt] at hx1_eq
  exact hpre2 x₁ (hx1_eq ▸ List.getElem_mem _)

/-! ### 2. Multi-row tableau insertion, path comparisons, and reverse-bumping -/

/-- Row-insertion of an element into the `P`-tableau (list-of-lists form). -/
@[expose] def insertP {α : Type*} [LinearOrder α] (strict : Bool) :
    List (List α) → α → List (List α)
  | [], p => [[p]]
  | rP :: restP, p =>
    let b := bumpRow strict p rP
    match b.snd with
    | none => b.fst :: restP
    | some p' => b.fst :: insertP strict restP p'

/-- New cell coordinates `(row, col)` created by `insertP strict P p`. -/
@[expose] def insertPos {α : Type*} [LinearOrder α] (strict : Bool) :
    List (List α) → α → ℕ × ℕ
  | [], _ => (0, 0)
  | rP :: restP, p =>
    match (bumpRow strict p rP).snd with
    | none => (0, rP.length)
    | some p' =>
      let pos := insertPos strict restP p'
      (pos.fst + 1, pos.snd)

/-- Append an entry `q` to the end of row `r` of a list-of-lists tableau `Q`, creating a new
singleton row when `r = Q.length`. -/
@[expose] def appendAtRow {β : Type*} : ℕ → β → List (List β) → List (List β)
  | 0, q, [] => [[q]]
  | 0, q, r :: rest => (r ++ [q]) :: rest
  | k + 1, q, [] => [] :: appendAtRow k q []
  | k + 1, q, r :: rest => r :: appendAtRow k q rest

/-- The first projection of `rskInsertStep` agrees with `insertP`. -/
theorem rskInsertStep_fst {α β : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (Q : List (List β)) (q : β) (p : α) :
    (rskInsertStep strict P Q q p).fst = insertP strict P p := by
  induction P generalizing Q p with
  | nil => rfl
  | cons rP restP ih =>
    cases Q with
    | nil =>
      simp only [rskInsertStep, insertP]
      cases hb : (bumpRow strict p rP).snd with
      | none => rfl
      | some p' => simp [ih [] p']
    | cons rQ restQ =>
      simp only [rskInsertStep, insertP]
      cases hb : (bumpRow strict p rP).snd with
      | none => rfl
      | some p' => simp [ih restQ p']

/-- When `Q.length = P.length`, `rskInsertStep` splits into `insertP` and `appendAtRow`. -/
theorem rskInsertStep_eq {α β : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (Q : List (List β)) (hlen : Q.length = P.length) (q : β) (p : α) :
    rskInsertStep strict P Q q p =
      (insertP strict P p, appendAtRow (insertPos strict P p).fst q Q) := by
  induction P generalizing Q p with
  | nil =>
    cases Q with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons rP restP ih =>
    cases Q with
    | nil => simp at hlen
    | cons rQ restQ =>
      have hlen' : restQ.length = restP.length := Nat.succ.inj hlen
      simp only [rskInsertStep, insertP, insertPos]
      cases hb : (bumpRow strict p rP).snd with
      | none => rfl
      | some p' =>
        simp only [ih restQ hlen' p', appendAtRow]

/-- `bumpIdx strict x row ≤ c` whenever `colRel strict x row[c]`. -/
theorem bumpIdx_le_of_colRel {α : Type*} [LinearOrder α] {strict : Bool}
    {x : α} {row : List α} {c : ℕ} (hc : c < row.length) (hrel : colRel strict x row[c]) :
    bumpIdx strict x row ≤ c := by
  induction row generalizing c with
  | nil => simp at hc
  | cons y ys ih =>
    simp only [bumpIdx]
    by_cases hxy : colRel strict x y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      cases c with
      | zero => exact absurd hrel hxy
      | succ c' =>
        have hlt := ih (Nat.lt_of_succ_lt_succ hc) hrel
        omega

/-- Indexing at the pivot of a list split `row = pre ++ x :: suf`. -/
theorem list_getElem_split_eq {α : Type*} {row pre suf : List α} {x : α}
    (h : row = pre ++ x :: suf) {c : ℕ} (hc : c < row.length) (hcp : c = pre.length) :
    row[c]'hc = x := by
  subst h hcp
  simp

private theorem list_getElem_split_ne {α : Type*} {row row' pre suf : List α} {x y : α}
    (h1 : row = pre ++ y :: suf) (h2 : row' = pre ++ x :: suf)
    {c : ℕ} (hc : c < row.length) (hc' : c < row'.length) (hne : c ≠ pre.length) :
    row'[c]'hc' = row[c]'hc := by
  subst h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [List.getElem_append_left hlt]
  · have hge : pre.length ≤ c := le_of_lt hgt
    rw [List.getElem_append_right hge, List.getElem_append_right hge]
    obtain ⟨d, hd⟩ : ∃ d, c - pre.length = d + 1 := ⟨c - pre.length - 1, by omega⟩
    simp [hd]

private theorem insertP_head_spec {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p : α) (hP : ValidTab strict P) :
    match P with
    | [] => insertP strict [] p = [[p]] ∧ insertPos strict [] p = (0, 0)
    | rP :: restP =>
      (insertPos strict (rP :: restP) p).snd ≤ bumpIdx strict p rP ∧
      (insertP strict (rP :: restP) p).headD [] = (bumpRow strict p rP).fst ∧
      ValidTab strict (insertP strict (rP :: restP) p) ∧
      (∀ hlt : (insertPos strict (rP :: restP) p).fst < (rP :: restP).length,
        (insertPos strict (rP :: restP) p).snd =
          ((rP :: restP)[(insertPos strict (rP :: restP) p).fst]'hlt).length ∧
        (insertP strict (rP :: restP) p).map List.length =
          ((rP :: restP).map List.length).set (insertPos strict (rP :: restP) p).fst
            ((insertPos strict (rP :: restP) p).snd + 1)) ∧
      ((insertPos strict (rP :: restP) p).fst = (rP :: restP).length →
        (insertPos strict (rP :: restP) p).snd = 0 ∧
        (insertP strict (rP :: restP) p).map List.length =
          (rP :: restP).map List.length ++ [1]) ∧
      (insertPos strict (rP :: restP) p).fst ≤ (rP :: restP).length ∧
      (∀ a : α, ((insertP strict (rP :: restP) p).map (·.count a)).sum =
        ((rP :: restP).map (·.count a)).sum + (if p = a then 1 else 0)) := by
  induction P generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons rP restP ih =>
    have hrP_pw : rP.Pairwise (rowRel strict) := hP.right.left rP List.mem_cons_self
    have hrP_pos : 1 ≤ rP.length := hP.left.right rP.length (by simp)
    have hrestP : ValidTab strict restP := validTab_tail hP
    obtain ⟨hb_pw, hb_cnt, hb_match⟩ := bumpRow_spec strict p rP hrP_pw
    cases hbm : bumpRow strict p rP with
    | mk rP' out =>
      rw [hbm] at hb_pw hb_cnt hb_match
      dsimp only at hb_pw hb_cnt hb_match
      cases out with
      | none =>
        obtain ⟨hrP'_eq, hidx, _⟩ := hb_match
        simp only [insertP, insertPos, hbm]
        refine ⟨by omega, rfl, ?_, fun _ => ⟨rfl, by simp [hrP'_eq]⟩, fun h => by simp at h,
          by simp, fun a => ?_⟩
        · refine validTab_cons hrestP (by simp [hrP'_eq]) hb_pw (fun h0 => ?_)
            (fun h0 c hc1 hc2 => ?_)
          · have hle := validTab_row_len_ge hP (Nat.zero_le 1) (Nat.succ_lt_succ h0)
            rw [hrP'_eq, List.length_append, List.length_singleton]
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hle
            omega
          · have hclt : c < rP.length := lt_of_lt_of_le hc2
              (by simpa using validTab_row_len_ge hP (Nat.zero_le 1) (Nat.succ_lt_succ h0))
            have h01 := hP.right.right 0 (by simp) (Nat.succ_lt_succ h0) c hclt hc2
            simpa only [hrP'_eq, List.getElem_append_left hclt, List.getElem_cons_zero,
              List.getElem_cons_succ] using h01
        · have hc := hb_cnt a
          simp only [List.map_cons, List.sum_cons] at hc ⊢
          omega
      | some p' =>
        obtain ⟨pre, suf, hrP_eq, hrP'_eq, hpre_len, hpp', hpre_rel, _⟩ := hb_match
        have hrP'_len : rP'.length = rP.length := by simp [hrP_eq, hrP'_eq]
        have hidx_lt : bumpIdx strict p rP < rP.length := by
          rw [← hpre_len, hrP_eq]
          simp
        have hrP_at : rP[bumpIdx strict p rP]'hidx_lt = p' :=
          list_getElem_split_eq hrP_eq hidx_lt hpre_len.symm
        have hcol_at_p' : ∀ (c : ℕ) (hc1 : c < rP'.length),
            c ≤ bumpIdx strict p rP → colRel strict (rP'[c]'hc1) p' := by
          intro c hc1 hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · have hget : rP'[bumpIdx strict p rP]'hc1 = p :=
              list_getElem_split_eq hrP'_eq hc1 hpre_len.symm
            simpa [hget] using hpp'
          · have hget : rP'[c]'hc1 = pre[c]'(by omega) := by
              simp [hrP'_eq, List.getElem_append_left (by omega : c < pre.length)]
            rw [hget]
            exact colRel_of_rowRel_colRel (hpre_rel _ (List.getElem_mem _)) hpp'
        simp only [insertP, insertPos, hbm]
        cases restP with
        | nil =>
          refine ⟨by simp [insertPos], rfl, ?_, fun h => by simp [insertPos] at h,
            fun _ => by simp [insertP, insertPos, hrP'_len], by simp [insertPos], fun a => ?_⟩
          · refine validTab_cons (validTab_cons (validTab_nil strict) (by simp) (by simp)
                (fun h => by simp at h) (fun h => by simp at h))
              (by omega) hb_pw (fun _ => hrP'_len ▸ hrP_pos) (fun _ c hc1 hc2 => ?_)
            have hc0 : c = 0 := by
              simp only [insertP, List.getElem_cons_zero, List.length_singleton] at hc2
              omega
            subst hc0
            exact hcol_at_p' 0 hc1 (Nat.zero_le _)
          · have hc := hb_cnt a
            simp only [insertP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              List.count_singleton, beq_iff_eq] at hc ⊢
            split_ifs at hc ⊢ <;> omega
        | cons r1 rest1 =>
          obtain ⟨hih_col, hih_head, hih_val, hih_lt, hih_eq, hih_le, hih_cnt⟩ := ih p' hrestP
          have hb1_le : bumpIdx strict p' r1 ≤ bumpIdx strict p rP := by
            by_cases hlen1 : bumpIdx strict p rP < r1.length
            · have hcol01 := hP.right.right 0 (by simp) (by simp) (bumpIdx strict p rP) hidx_lt
                hlen1
              exact bumpIdx_le_of_colRel hlen1 (by simpa [hrP_at] using hcol01)
            · exact (bumpIdx_le_length strict p' r1).trans (not_lt.mp hlen1)
          have h0_eq : ∀ h0 : 0 < (insertP strict (r1 :: rest1) p').length,
              (insertP strict (r1 :: rest1) p')[0]'h0 = (bumpRow strict p' r1).fst := fun h0 => by
            have hget_hd : ∀ (L : List (List α)) (h : 0 < L.length), L[0]'h = L.headD [] :=
              fun L h => by cases L with | nil => simp at h | cons _ _ => rfl
            exact (hget_hd _ h0).trans hih_head
          have hbm1_len := bumpRow_fst_length strict p' r1
          refine ⟨hih_col.trans hb1_le, rfl, ?_, fun hlt => ?_, fun heq => ?_,
            Nat.succ_le_succ hih_le, fun a => ?_⟩
          · refine validTab_cons hih_val (by omega) hb_pw (fun h0 => ?_) (fun h0 c hc1 hc2 => ?_)
            · rw [h0_eq h0, hbm1_len, hrP'_len]
              cases hbm1 : (bumpRow strict p' r1).snd with
              | none =>
                have hspec1 := (bumpRow_spec strict p' r1 (hP.right.left r1 (by simp))).right.right
                rw [hbm1] at hspec1
                have hidx1 : bumpIdx strict p' r1 = r1.length := hspec1.right.left
                simp only [Option.isNone_none, ↓reduceIte]
                omega
              | some _ =>
                have hle01 := validTab_row_len_ge hP (Nat.zero_le 1) (by simp)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hle01
                simpa using hle01
            · have hc2' : c < (bumpRow strict p' r1).fst.length := h0_eq h0 ▸ hc2
              have hget2 : ((insertP strict (r1 :: rest1) p')[0]'h0)[c]'hc2 =
                  (bumpRow strict p' r1).fst[c]'hc2' := by
                simp only [h0_eq h0]
              rw [hget2]
              by_cases hceq : c = bumpIdx strict p' r1
              · obtain ⟨hb1_lt, hb1_get⟩ := bumpRow_fst_getElem_bumpIdx strict p' r1
                have hval : (bumpRow strict p' r1).fst[c]'hc2' = p' := by
                  subst hceq
                  exact hb1_get
                rw [hval]
                exact hcol_at_p' c hc1 (hceq ▸ hb1_le)
              · have hc_r1 : c < r1.length := by
                  cases hbm1 : (bumpRow strict p' r1).snd with
                  | none =>
                    have hspec1 :=
                      (bumpRow_spec strict p' r1 (hP.right.left r1 (by simp))).right.right
                    rw [hbm1] at hspec1
                    have hidx1 : bumpIdx strict p' r1 = r1.length := hspec1.right.left
                    rw [hbm1_len, hbm1] at hc2'
                    simp only [Option.isNone_none, ↓reduceIte] at hc2'
                    omega
                  | some _ =>
                    rw [hbm1_len, hbm1] at hc2'
                    simpa using hc2'
                rw [bumpRow_fst_getElem_ne strict p' r1 hc_r1 hc2' hceq]
                have hc1' : c < rP.length := hrP'_len ▸ hc1
                have hle_rP : rP'[c]'hc1 ≤ rP[c]'hc1' := by
                  have hbm_le := bumpRow_fst_getElem_le strict p rP hc1' (by simpa [hbm] using hc1)
                  simpa [hbm] using hbm_le
                exact colRel_of_le hle_rP (hP.right.right 0 (by simp) (by simp) c hc1' hc_r1) le_rfl
          · obtain ⟨h1, h2⟩ := hih_lt (Nat.lt_of_succ_lt_succ hlt)
            exact ⟨h1, by simp only [List.map_cons, List.set_cons_succ, hrP'_len, h2]⟩
          · obtain ⟨h1, h2⟩ := hih_eq (Nat.succ.inj heq)
            exact ⟨h1, by simp only [List.map_cons, List.cons_append, hrP'_len, h2]⟩
          · have hc := hb_cnt a
            have hihc := hih_cnt a
            simp only [List.map_cons, List.sum_cons] at hc hihc ⊢
            omega

/-- Specification of `insertP`: preserves `ValidTab`, grows the shape at `insertPos`, and
increments the count of `p` by `1`. -/
theorem insertP_spec {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p : α) (hP : ValidTab strict P) :
    ValidTab strict (insertP strict P p) ∧
    (insertPos strict P p).fst ≤ P.length ∧
    (∀ hlt : (insertPos strict P p).fst < P.length,
      (insertPos strict P p).snd = (P[(insertPos strict P p).fst]'hlt).length ∧
      (insertP strict P p).map List.length =
        (P.map List.length).set (insertPos strict P p).fst ((insertPos strict P p).snd + 1)) ∧
    ((insertPos strict P p).fst = P.length →
      (insertPos strict P p).snd = 0 ∧
      (insertP strict P p).map List.length = P.map List.length ++ [1]) ∧
    (∀ a : α, ((insertP strict P p).map (·.count a)).sum =
      (P.map (·.count a)).sum + (if p = a then 1 else 0)) := by
  have h := insertP_head_spec strict P p hP
  cases P with
  | nil =>
    refine ⟨validTab_cons (validTab_nil strict) (by simp) (by simp)
        (fun h => by simp at h) (fun h => by simp at h),
      by simp [insertPos], fun h => by simp [insertPos] at h,
      fun _ => by simp [insertP, insertPos],
      fun a => by by_cases ha : p = a <;> simp [insertP, ha]⟩
  | cons rP restP =>
    obtain ⟨_, _, hval, hlt, heq, hle, hcnt⟩ := h
    exact ⟨hval, hle, hlt, heq, hcnt⟩

/-- Inserting an entry into a list-of-lists tableau increases its total box count by `1`. -/
theorem insertP_sum_length {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p : α) :
    ((insertP strict P p).map List.length).sum = (P.map List.length).sum + 1 := by
  induction P generalizing p with
  | nil => rfl
  | cons rP restP ih =>
    simp only [insertP]
    have hlen := bumpRow_fst_length strict p rP
    cases hbm : (bumpRow strict p rP).snd with
    | none =>
      simp only [hbm, Option.isNone_none, ↓reduceIte] at hlen
      simp only [List.map_cons, List.sum_cons, hlen]
      omega
    | some p' =>
      simp only [hbm, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hlen
      simp only [List.map_cons, List.sum_cons, hlen, ih p']
      omega

/-- Horizontal row-bumping comparison: inserting `p₁` then `p₂` with `rowRel strict p₁ p₂`
creates the second new box weakly above and strictly to the right of the first. -/
theorem insertPos_path_comparison {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p₁ p₂ : α) (hP : ValidTab strict P) (h12 : rowRel strict p₁ p₂) :
    let pos₁ := insertPos strict P p₁
    let pos₂ := insertPos strict (insertP strict P p₁) p₂
    pos₂.fst ≤ pos₁.fst ∧ pos₁.snd < pos₂.snd := by
  induction P generalizing p₁ p₂ with
  | nil =>
    have hnot : ¬ colRel strict p₂ p₁ := (not_colRel_iff strict p₂ p₁).mpr h12
    simp [insertP, insertPos, bumpRow, decide_colRel_eq, hnot]
  | cons rP restP ih =>
    have hrP_pw : rP.Pairwise (rowRel strict) := hP.right.left rP List.mem_cons_self
    have hrestP : ValidTab strict restP := validTab_tail hP
    obtain ⟨hcol_lt, hnone, hsome⟩ := bumpRow_col_lt_of_rowRel strict p₁ p₂ rP hrP_pw h12
    have hspec1 := bumpRow_spec strict p₁ rP hrP_pw
    cases hbm1 : bumpRow strict p₁ rP with
    | mk rP₁ out₁ =>
      rw [hbm1] at hnone hsome hspec1
      dsimp only at hnone hsome hspec1
      cases out₁ with
      | none =>
        have hnone2 : (bumpRow strict p₂ rP₁).snd = none := hnone rfl
        have hrP1_eq : rP₁ = rP ++ [p₁] := hspec1.right.right.left
        rw [hrP1_eq] at hnone2
        simp only [insertP, insertPos, hbm1, hrP1_eq, hnone2, List.length_append,
          List.length_singleton]
        exact ⟨le_rfl, by omega⟩
      | some y₁ =>
        obtain ⟨pre, suf, hrP_eq, hrP1_eq, hpre_len, _, _, _⟩ := hspec1.right.right
        have hrP1_len : rP₁.length = rP.length := by simp [hrP_eq, hrP1_eq]
        have hidx1_lt : bumpIdx strict p₁ rP < rP.length := by
          rw [← hpre_len, hrP_eq]
          simp
        simp only [insertP, insertPos, hbm1]
        cases hbm2 : bumpRow strict p₂ rP₁ with
        | mk rP₂ out₂ =>
          cases out₂ with
          | none =>
            have hcol1_le : (insertPos strict restP y₁).snd ≤ bumpIdx strict p₁ rP := by
              have hh := (insertP_head_spec strict (rP :: restP) p₁ hP).left
              simpa [insertPos, hbm1] using hh
            dsimp only
            exact ⟨Nat.zero_le _, by omega⟩
          | some y₂ =>
            have hy12 : rowRel strict y₁ y₂ := hsome y₁ y₂ rfl (congrArg Prod.snd hbm2)
            obtain ⟨hr_le, hc_lt⟩ := ih y₁ y₂ hrestP hy12
            exact ⟨Nat.succ_le_succ hr_le, hc_lt⟩

private theorem colRel_of_bumpRow_eq_some {α : Type*} [LinearOrder α] {strict : Bool}
    {x y : α} {row : List α} (h : (bumpRow strict x row).snd = some y) :
    colRel strict x y := by
  induction row with
  | nil => simp [bumpRow] at h
  | cons z zs ih =>
    simp only [bumpRow, decide_colRel_eq] at h
    split_ifs at h with hxz
    · exact Option.some.inj h ▸ of_decide_eq_true hxz
    · exact ih h

private theorem bumpRow_some_of_colRel {α : Type*} [LinearOrder α] (strict : Bool)
    (x₁ x₂ : α) (row : List α) (h21 : colRel strict x₂ x₁) :
    let r₁ := bumpRow strict x₁ row
    ∃ y₂, (bumpRow strict x₂ r₁.fst).snd = some y₂ ∧
      (∀ y₁, r₁.snd = some y₁ → colRel strict y₂ y₁) := by
  induction row with
  | nil =>
    exact ⟨x₁, by simp [bumpRow, decide_colRel_eq, h21], fun _ h => by simp [bumpRow] at h⟩
  | cons y ys ih =>
    simp only [bumpRow, decide_colRel_eq]
    by_cases hx1y : colRel strict x₁ y
    · refine ⟨x₁, by simp [bumpRow, decide_colRel_eq, hx1y, h21], fun y₁ h => ?_⟩
      simp only [hx1y, decide_true, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hx1y
    · simp only [hx1y, decide_false, Bool.false_eq_true, ↓reduceIte, bumpRow, decide_colRel_eq]
      by_cases hx2y : colRel strict x₂ y
      · exact ⟨y, by simp [hx2y], fun y₁ h =>
          colRel_of_rowRel_colRel ((not_colRel_iff strict x₁ y).mp hx1y)
            (colRel_of_bumpRow_eq_some h)⟩
      · simpa [hx2y] using ih

/-- Vertical row-bumping comparison: on a list of rows with weakly decreasing lengths,
inserting `p₁` then `p₂` with `colRel strict p₂ p₁` creates the second new box strictly
below and weakly to the left of the first. -/
theorem insertPos_colRel_comparison {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p₁ p₂ : α)
    (hP : (P.map List.length).Pairwise (fun a b => b ≤ a)) (h21 : colRel strict p₂ p₁) :
    let pos₁ := insertPos strict P p₁
    let pos₂ := insertPos strict (insertP strict P p₁) p₂
    pos₁.fst < pos₂.fst ∧ pos₂.snd ≤ pos₁.snd := by
  induction P generalizing p₁ p₂ with
  | nil =>
    simp [insertP, insertPos, bumpRow, decide_colRel_eq, h21]
  | cons rP restP ih =>
    obtain ⟨hrP_ge, hrestP⟩ := List.pairwise_cons.mp hP
    obtain ⟨y₂, hy₂, hsome⟩ := bumpRow_some_of_colRel strict p₁ p₂ rP h21
    cases hbm1 : bumpRow strict p₁ rP with
    | mk rP₁ out₁ =>
      rw [hbm1] at hy₂ hsome
      dsimp only at hy₂ hsome
      cases out₁ with
      | none =>
        simp only [insertP, insertPos, hbm1, hy₂]
        refine ⟨Nat.zero_lt_succ _, ?_⟩
        clear hP hrestP ih hy₂ hsome
        induction restP generalizing y₂ with
        | nil => exact Nat.zero_le _
        | cons r1 rest1 ih1 =>
          simp only [insertPos]
          cases (bumpRow strict y₂ r1).snd with
          | none => exact hrP_ge r1.length List.mem_cons_self
          | some y₃ => exact ih1 (fun l hl => hrP_ge l (List.mem_cons_of_mem _ hl)) y₃
      | some y₁ =>
        simp only [insertP, insertPos, hbm1, hy₂]
        obtain ⟨hr_lt, hc_le⟩ := ih y₁ y₂ hrestP (hsome y₁ rfl)
        exact ⟨Nat.succ_lt_succ hr_lt, hc_le⟩

/-- Reverse-bumps the corner entry at row `r` upwards through `P`, returning the predecessor
tableau and the ejected entry when successful. -/
@[expose] def unbumpFromRow {α : Type*} [LinearOrder α] (strict : Bool) :
    ℕ → List (List α) → Option (List (List α) × α)
  | _, [] => none
  | 0, r :: rest =>
    match r.getLast? with
    | none => none
    | some x => some (if r.length ≤ 1 then rest else r.dropLast :: rest, x)
  | k + 1, r :: rest =>
    match unbumpFromRow strict k rest with
    | none => none
    | some (rest', y) =>
      match unbumpRow strict y r with
      | none => none
      | some (r', x) => some (r' :: rest', x)

/-- Reverse-bumping at the new row created by `insertP` recovers `(P, p)`. -/
theorem unbumpFromRow_insertP {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p : α) (hP : ValidTab strict P) :
    unbumpFromRow strict (insertPos strict P p).fst (insertP strict P p) = some (P, p) := by
  induction P generalizing p with
  | nil => simp [insertP, insertPos, unbumpFromRow]
  | cons rP restP ih =>
    have hrP_pw : rP.Pairwise (rowRel strict) := hP.right.left rP List.mem_cons_self
    have hrP_pos : 1 ≤ rP.length := hP.left.right rP.length (by simp)
    have hspec := bumpRow_spec strict p rP hrP_pw
    cases hbm : bumpRow strict p rP with
    | mk rP' out =>
      rw [hbm] at hspec
      dsimp only at hspec
      cases out with
      | none =>
        have hrP'_eq : rP' = rP ++ [p] := hspec.right.right.left
        have hnot : ¬ (rP ++ [p]).length ≤ 1 := by
          simp only [List.length_append, List.length_singleton]
          omega
        simp only [insertP, insertPos, hbm, unbumpFromRow, hrP'_eq, hnot, ↓reduceIte,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil p []), List.getLast?_singleton,
          List.dropLast_append_of_ne_nil (List.cons_ne_nil p []), List.dropLast_singleton,
          List.append_nil]
      | some p' =>
        simp only [insertP, insertPos, hbm, unbumpFromRow]
        rw [ih p' (validTab_tail hP)]
        simp only [unbumpRow_bumpRow strict p p' rP rP' hrP_pw hbm]

private theorem unbumpFromRow_succ_eq_some {α : Type*} [LinearOrder α] {strict : Bool}
    {r' : ℕ} {r0 : List α} {rest P₁ : List (List α)} {p₁ : α}
    (hu : unbumpFromRow strict (r' + 1) (r0 :: rest) = some (P₁, p₁)) :
    ∃ (rest1' : List (List α)) (y1 : α) (r1' : List α),
      unbumpFromRow strict r' rest = some (rest1', y1) ∧
      unbumpRow strict y1 r0 = some (r1', p₁) ∧
      P₁ = r1' :: rest1' := by
  simp only [unbumpFromRow] at hu
  cases hu_rest : unbumpFromRow strict r' rest with
  | none =>
    rw [hu_rest] at hu
    cases hu
  | some q =>
    rcases q with ⟨rest1', y1⟩
    rw [hu_rest] at hu
    dsimp only at hu
    cases hub : unbumpRow strict y1 r0 with
    | none =>
      rw [hub] at hu
      cases hu
    | some res =>
      rcases res with ⟨r1', x1⟩
      rw [hub] at hu
      dsimp only at hu
      cases hu
      exact ⟨rest1', y1, r1', rfl, hub, rfl⟩

/-- Reverse-bumping from a valid removable corner row `r` of `P` succeeds, yields a valid
predecessor tableau `P₀` with `insertP strict P₀ p₀ = P` and
`insertPos strict P₀ p₀ = (r, P[r].length - 1)`, and any further reverse-bump from a row `r₁ ≥ r`
ejects an entry `p₁` satisfying `rowRel strict p₁ p₀`. -/
theorem unbumpFromRow_spec {α : Type*} [LinearOrder α] (strict : Bool)
    (r : ℕ) (P : List (List α)) (hP : ValidTab strict P) (hr : r < P.length)
    (hcorn : ∀ h : r + 1 < P.length, P[r + 1].length < P[r].length) :
    ∃ P₀ p₀,
      unbumpFromRow strict r P = some (P₀, p₀) ∧
      ValidTab strict P₀ ∧
      insertP strict P₀ p₀ = P ∧
      insertPos strict P₀ p₀ = (r, P[r].length - 1) ∧
      (∀ (r₁ : ℕ) (P₁ : List (List α)) (p₁ : α),
        r ≤ r₁ → unbumpFromRow strict r₁ P₀ = some (P₁, p₁) → rowRel strict p₁ p₀) := by
  induction r generalizing P with
  | zero =>
    cases P with
    | nil => simp at hr
    | cons rP restP =>
      have hrP_pw : rP.Pairwise (rowRel strict) := hP.right.left rP List.mem_cons_self
      have hrP_pos : 1 ≤ rP.length := hP.left.right rP.length (by simp)
      have hrP_ne : rP ≠ [] := List.ne_nil_of_length_pos hrP_pos
      let p₀ := rP.getLast hrP_ne
      have hlast : rP.getLast? = some p₀ := List.getLast?_eq_some_getLast hrP_ne
      have hsplit : rP.dropLast ++ [p₀] = rP := List.dropLast_append_getLast hrP_ne
      by_cases hlen1 : rP.length ≤ 1
      · have hrP_eq : rP = [p₀] := by
          have : rP.dropLast = [] :=
            List.eq_nil_of_length_eq_zero (List.length_dropLast.trans (Nat.sub_eq_zero_of_le hlen1))
          simpa [this] using hsplit.symm
        have hrest_nil : restP = [] := validTab_tail_eq_nil_of_corner hP hlen1 hcorn
        subst hrest_nil
        exact ⟨[], p₀, by simp [unbumpFromRow, hlast, hlen1], validTab_nil strict,
          by simp [insertP, hrP_eq], by simp [insertPos, hrP_eq],
          fun _ _ _ _ hu => by simp [unbumpFromRow] at hu⟩
      · have hrestP : ValidTab strict restP := validTab_tail hP
        have hdl_pw : rP.dropLast.Pairwise (rowRel strict) :=
          (List.pairwise_append.mp (hsplit.symm ▸ hrP_pw)).left
        have hdl_rel : ∀ z ∈ rP.dropLast, rowRel strict z p₀ := fun z hz =>
          (List.pairwise_append.mp (hsplit.symm ▸ hrP_pw)).right.right z hz p₀ List.mem_cons_self
        have hbm : bumpRow strict p₀ rP.dropLast = (rP, none) := by
          have hspec := bumpRow_spec strict p₀ rP.dropLast hdl_pw
          cases h : bumpRow strict p₀ rP.dropLast with
          | mk row' out =>
            rw [h] at hspec
            dsimp only at hspec
            cases out with
            | none => rw [hspec.right.right.left, hsplit]
            | some y =>
              obtain ⟨pre, suf, hdl_eq, _, _, hpy, _, _⟩ := hspec.right.right
              have hy_in : y ∈ rP.dropLast := hdl_eq ▸ List.mem_append_right _ List.mem_cons_self
              exact absurd hpy ((not_colRel_iff strict p₀ y).mpr (hdl_rel y hy_in))
        refine ⟨rP.dropLast :: restP, p₀, by simp [unbumpFromRow, hlast, hlen1], ?_,
          by simp [insertP, hbm], by simp [insertPos, hbm], fun r₁ P₁ p₁ _ hu1 => ?_⟩
        · refine validTab_cons hrestP (List.length_dropLast.symm ▸ by omega) hdl_pw (fun h0 => ?_)
            (fun h0 c hc1 hc2 => ?_)
          · have hlt := hcorn (Nat.succ_lt_succ h0)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_dropLast]
              at hlt ⊢
            omega
          · have hclt' : c < rP.length := by
              simp only [List.length_dropLast] at hc1
              omega
            have h01 := hP.right.right 0 (by simp) (Nat.succ_lt_succ h0) c hclt' hc2
            simpa only [List.getElem_dropLast, List.getElem_cons_zero,
              List.getElem_cons_succ] using h01
        · cases r₁ with
          | zero =>
            simp only [unbumpFromRow] at hu1
            cases hgl : rP.dropLast.getLast? with
            | none =>
              rw [hgl] at hu1
              cases hu1
            | some x =>
              rw [hgl] at hu1
              cases hu1
              exact hdl_rel p₁ (List.mem_of_getLast? hgl)
          | succ r₁' =>
            obtain ⟨_, y1, _, _, hub, _⟩ := unbumpFromRow_succ_eq_some hu1
            obtain ⟨pre, suf, x, hdl_eq, hub', _, _, _, _, _⟩ :=
              unbumpRow_spec strict y1 rP.dropLast hdl_pw (exists_colRel_of_unbumpRow_eq_some hub)
            rw [hub'] at hub
            cases hub
            exact hdl_rel p₁ (hdl_eq ▸ List.mem_append_right _ List.mem_cons_self)
  | succ r' ih =>
    cases P with
    | nil => simp at hr
    | cons rP restP =>
      have hr' : r' < restP.length := Nat.lt_of_succ_lt_succ hr
      have hrestP : ValidTab strict restP := validTab_tail hP
      obtain ⟨restP₀, y₀, hu_rest, hrestP₀_val, hins_rest, hpos_rest, hrel_rest⟩ :=
        ih restP hrestP hr' fun h => hcorn (Nat.succ_lt_succ h)
      have hrP_pw : rP.Pairwise (rowRel strict) := hP.right.left rP List.mem_cons_self
      have h0_lt : 0 < restP.length := Nat.zero_lt_of_lt hr'
      have hrest0_eq : ∀ h0 : 0 < restP₀.length,
          restP[0]'h0_lt = (bumpRow strict y₀ (restP₀[0]'h0)).fst := fun h0 => by
        cases restP₀ with
        | nil => simp at h0
        | cons r1 rest1 =>
          have hhd := (insertP_head_spec strict (r1 :: rest1) y₀ hrestP₀_val).right.left
          rw [hins_rest] at hhd
          cases restP with
          | nil => simp at h0_lt
          | cons _ _ => exact hhd
      have hex_y₀ : ∃ z ∈ rP, colRel strict z y₀ := by
        have hy₀_in : y₀ ∈ restP[0]'h0_lt := by
          cases hrest0 : restP₀ with
          | nil =>
            rw [hrest0] at hins_rest
            simp [← hins_rest, insertP]
          | cons r1 rest1 =>
            have h0 : 0 < restP₀.length := by simp [hrest0]
            rw [hrest0_eq h0]
            obtain ⟨hb_lt, hb_get⟩ := bumpRow_fst_getElem_bumpIdx strict y₀ (restP₀[0]'h0)
            exact (congrArg (· ∈ (bumpRow strict y₀ (restP₀[0]'h0)).fst) hb_get).mp
              (List.getElem_mem hb_lt)
        obtain ⟨c, hc, hcy⟩ := List.mem_iff_getElem.mp hy₀_in
        have hc_rP : c < rP.length := lt_of_lt_of_le hc
          (by simpa using validTab_row_len_ge hP (Nat.zero_le 1) (Nat.succ_lt_succ h0_lt))
        exact ⟨rP[c]'hc_rP, List.getElem_mem _,
          hcy ▸ hP.right.right 0 (by simp) (Nat.succ_lt_succ h0_lt) c hc_rP hc⟩
      obtain ⟨pre, suf, x₀, hrP_eq, hub, _, _, hsuf_rel, hrP₀_pw, hbm_x₀⟩ :=
        unbumpRow_spec strict y₀ rP hrP_pw hex_y₀
      let rP₀ := pre ++ y₀ :: suf
      have hrP₀_len : rP₀.length = rP.length := by simp [rP₀, hrP_eq]
      refine ⟨rP₀ :: restP₀, x₀, by simp [unbumpFromRow, hu_rest, hub, rP₀], ?_,
        by simp [insertP, hbm_x₀, hins_rest, rP₀], by simp [insertPos, hbm_x₀, hpos_rest, rP₀],
        fun r₁ P₁ p₁ hle_r hu1 => ?_⟩
      · refine validTab_cons hrestP₀_val
            (hrP₀_len.symm ▸ hP.left.right rP.length (by simp)) hrP₀_pw
            (fun h0 => ?_) (fun h0 c hc1 hc2 => ?_)
        · have hle_rest : (restP₀[0]'h0).length ≤ (restP[0]'h0_lt).length := by
            rw [hrest0_eq h0, bumpRow_fst_length]
            split_ifs <;> omega
          have hle_rP := validTab_row_len_ge hP (Nat.zero_le 1) (Nat.succ_lt_succ h0_lt)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hle_rP
          omega
        · have hpw_r1 := hrestP₀_val.right.left (restP₀[0]'h0) (List.getElem_mem _)
          have hc_rest0 : c < (restP[0]'h0_lt).length := by
            rw [hrest0_eq h0, bumpRow_fst_length]
            split_ifs <;> omega
          have hle_rest0 : (restP[0]'h0_lt)[c]'hc_rest0 ≤ (restP₀[0]'h0)[c]'hc2 := by
            have hle := bumpRow_fst_getElem_le strict y₀ (restP₀[0]'h0) hc2
              (hrest0_eq h0 ▸ hc_rest0)
            simpa only [hrest0_eq h0] using hle
          have hc_rP : c < rP.length := hrP₀_len ▸ hc1
          by_cases hcp : c = pre.length
          · have hrP₀_c : rP₀[c]'hc1 = y₀ := by
              subst hcp
              simp [rP₀]
            rw [hrP₀_c]
            by_contra hnot
            let c₁ := bumpIdx strict y₀ (restP₀[0]'h0)
            have hc_lt_c₁ : c < c₁ := by
              by_contra hge
              have hble : c₁ ≤ c := not_lt.mp hge
              have hspec1 := (bumpRow_spec strict y₀ (restP₀[0]'h0) hpw_r1).right.right
              cases hbm1 : (bumpRow strict y₀ (restP₀[0]'h0)).snd with
              | none =>
                rw [hbm1] at hspec1
                have := hspec1.right.left
                omega
              | some b =>
                rw [hbm1] at hspec1
                obtain ⟨p1, s1, heq1, _, hp1_len, hyb, _, _⟩ := hspec1
                have hb_lt : c₁ < (restP₀[0]'h0).length := lt_of_le_of_lt hble hc2
                have hb_val : (restP₀[0]'h0)[c₁]'hb_lt = b :=
                  list_getElem_split_eq heq1 hb_lt hp1_len.symm
                rcases eq_or_lt_of_le hble with rfl | hlt
                · exact hnot (hb_val.symm ▸ hyb)
                · have hbc := List.pairwise_iff_getElem.mp hpw_r1 c₁ c hb_lt hc2 hlt
                  exact hnot (colRel_of_colRel_rowRel hyb (hb_val ▸ hbc))
            obtain ⟨hc₁_lt_bm, hbm_at_c₁⟩ := bumpRow_fst_getElem_bumpIdx strict y₀ (restP₀[0]'h0)
            have hc₁_lt_rest0 : c₁ < (restP[0]'h0_lt).length := (hrest0_eq h0).symm ▸ hc₁_lt_bm
            have hrest0_at_c₁ : (restP[0]'h0_lt)[c₁]'hc₁_lt_rest0 = y₀ := by
              simpa only [hrest0_eq h0] using hbm_at_c₁
            have hc₁_lt_rP : c₁ < rP.length := lt_of_lt_of_le hc₁_lt_rest0
              (by simpa using validTab_row_len_ge hP (Nat.zero_le 1) (Nat.succ_lt_succ h0_lt))
            have hcol_c₁ : colRel strict (rP[c₁]'hc₁_lt_rP) y₀ :=
              hrest0_at_c₁ ▸ hP.right.right 0 (by simp) (Nat.succ_lt_succ h0_lt) c₁ hc₁_lt_rP
                hc₁_lt_rest0
            have hrP_c₁_in_suf : rP[c₁]'hc₁_lt_rP ∈ suf := by
              have hlen_eq : pre.length + (suf.length + 1) = rP.length := by
                have := congrArg List.length hrP_eq
                simp only [List.length_append, List.length_cons] at this
                omega
              obtain ⟨d, hd⟩ : ∃ d, c₁ - pre.length = d + 1 := ⟨c₁ - pre.length - 1, by omega⟩
              have hget : rP[c₁]'hc₁_lt_rP = suf[d]'(by omega) := by
                simp only [hrP_eq]
                rw [List.getElem_append_right (by omega)]
                simp [hd]
              exact hget ▸ List.getElem_mem _
            exact (not_colRel_iff strict _ y₀).mpr (hsuf_rel _ hrP_c₁_in_suf) hcol_c₁
          · rw [list_getElem_split_ne hrP_eq rfl hc_rP hc1 hcp]
            exact colRel_of_le le_rfl
              (hP.right.right 0 (by simp) (Nat.succ_lt_succ h0_lt) c hc_rP hc_rest0) hle_rest0
      · cases r₁ with
        | zero => omega
        | succ r₁' =>
          obtain ⟨rest1', y1, r1', hu_r1, hub1, _⟩ := unbumpFromRow_succ_eq_some hu1
          have hy_rel := hrel_rest r₁' rest1' y1
            (Nat.le_of_succ_le_succ hle_r) hu_r1
          exact unbumpRow_rowRel_of_rowRel strict y1 y₀ p₁ x₀ rP rP₀ r1' hrP_pw hy_rel hub hub1

end Cslib.Combinatorics.YoungTableaux
