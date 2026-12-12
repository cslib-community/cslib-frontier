/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Picture.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.SetNotation
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-!
# Picture Operations and Closure Properties of `LOC` and `REC`

This module equips `Cslib.Picture` (defined over `Σ^{**} = Σ^{++} ∪ {Λ}` in
`CslibFrontier.Computability.Languages.Picture.Basic`) with standard rectangular picture
operations—dihedral symmetries (`transpose`, `reverseRows`, `reverseCols`, `rotate90`), horizontal
and vertical concatenation (`colConcat`, `rowConcat`), and positive closures (`colPlus`,
`rowPlus`)—and establishes the classical closure properties of local (`LOC`) and recognizable
(`REC`) picture languages [Giammarresi and Restivo][GiammarresiRestivo1997]:

* `LOC` (`Picture.IsLocalLanguage`) is closed under intersection, all dihedral symmetries, and
  arbitrary adjustment of the empty picture `Picture.empty α`.
* `REC` (`Picture.IsRecognizable`) is closed under alphabetic projections (proved in `Basic`),
  binary and finite unions, intersections, singletons and all finite languages, all dihedral
  symmetries, horizontal and vertical concatenation, and horizontal and vertical positive closure.
* Both `Set.univ` and `nonemptyUniv α` (`α⁺⁺`) belong to `REC` if and only if `α` is finite.

Vertical operations (`rowConcatLang`, `rowPlus`) and horizontal reflection (`reverseCols`) are
derived from their horizontal counterparts by transposition duality.

## Main definitions

* `Cslib.Picture.single`, `Cslib.Picture.const`: `1 × 1` and constant `m × n` pictures.
* `Cslib.Picture.transpose`, `Cslib.Picture.reverseRows`, `Cslib.Picture.reverseCols`,
  `Cslib.Picture.rotate90`: dihedral symmetries of pictures.
* `Cslib.Picture.colConcat`, `Cslib.Picture.rowConcat`: horizontal (`⊘`) and vertical (`⊖`)
  concatenation of pictures with matching row or column counts.
* `Cslib.Picture.nonemptyUniv`, `Cslib.Picture.complInNonempty`: the nonempty universe `α⁺⁺` and
  complementation relative to `α⁺⁺`.
* `Cslib.Picture.colConcatLang`, `Cslib.Picture.rowConcatLang`, `Cslib.Picture.ColPlus`,
  `Cslib.Picture.RowPlus`, `Cslib.Picture.colPlus`, `Cslib.Picture.rowPlus`: language-level
  concatenations and positive closures.

## Main results

* `Cslib.Picture.IsLocalLanguage.inter`, `IsLocalLanguage.transpose`,
  `IsLocalLanguage.reverseRows`, `IsLocalLanguage.reverseCols`, `IsLocalLanguage.rotate90`:
  closure of `LOC` under intersection and dihedral symmetries.
* `Cslib.Picture.isRecognizable_nonemptyUniv_iff`, `Cslib.Picture.isRecognizable_univ_iff`:
  `α⁺⁺` and `α**` are recognizable iff `α` is finite.
* `Cslib.Picture.IsRecognizable.union`, `IsRecognizable.inter`, `IsRecognizable.iUnion`,
  `IsRecognizable.singleton`, `IsRecognizable.of_finite`: boolean and finite-language closure of
  `REC`.
* `Cslib.Picture.IsRecognizable.transpose`, `IsRecognizable.reverseRows`,
  `IsRecognizable.reverseCols`, `IsRecognizable.rotate90`: dihedral symmetry closures of `REC`.
* `Cslib.Picture.IsRecognizable.colConcat`, `IsRecognizable.rowConcat`,
  `IsRecognizable.colPlus`, `IsRecognizable.rowPlus`: horizontal and vertical concatenation and
  positive closure of `REC`.

## References

* [D. Giammarresi and A. Restivo, *Two-Dimensional Languages*][GiammarresiRestivo1997]
-/

public section

universe u v w

namespace Cslib.Picture

variable {α : Type u} {Γ : Type v} {Δ : Type w}

/-! ### Picture constructors, symmetries, and concatenation -/

/-- Two pictures with equal dimensions and equal entries at every natural-number coordinate are
equal. -/
theorem ext_nat {p q : Picture α} (hrows : p.rows = q.rows) (hcols : p.cols = q.cols)
    (hentry : ∀ (r c : ℕ) (hr : r < p.rows) (hc : c < p.cols),
      p.entry ⟨r, hr⟩ ⟨c, hc⟩ = q.entry ⟨r, hrows ▸ hr⟩ ⟨c, hcols ▸ hc⟩) : p = q :=
  Picture.ext hrows hcols fun r c => hentry r.val c.val r.isLt c.isLt

/-- Equal pictures have equal entries at corresponding coordinates. -/
theorem entry_eq_of_eq {p q : Picture α} (h : p = q) (r : Fin p.rows) (c : Fin p.cols) :
    p.entry r c = q.entry (Fin.cast (congrArg rows h) r) (Fin.cast (congrArg cols h) c) := by
  subst h; rfl

/-- Equal pictures have equal bordered entries at corresponding coordinates. -/
theorem bordered_eq_of_eq {p q : Picture α} (h : p = q)
    (r : Fin (p.rows + 2)) (c : Fin (p.cols + 2)) :
    p.bordered r c = q.bordered (r.cast (by rw [h])) (c.cast (by rw [h])) := by
  subst h; rfl

/-- Equal pictures have equal `2 × 2` windows at corresponding coordinates. -/
theorem window_eq_of_eq {p q : Picture α} (h : p = q)
    (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)) :
    p.window r c = q.window (r.cast (by rw [h])) (c.cast (by rw [h])) := by
  subst h; rfl

/-- A `1 × 1` picture containing a single symbol `a`. -/
@[expose] def single (a : α) : Picture α where
  rows := 1
  cols := 1
  empty_iff := by decide
  entry _ _ := a

/-- A constant `m × n` picture filled with `a`, for valid picture dimensions `m = 0 ↔ n = 0`. -/
@[expose] def const (m n : ℕ) (hdim : m = 0 ↔ n = 0) (a : α) : Picture α where
  rows := m
  cols := n
  empty_iff := hdim
  entry _ _ := a

/-- Transpose a picture, swapping rows and columns. -/
@[expose] def transpose (p : Picture α) : Picture α where
  rows := p.cols
  cols := p.rows
  empty_iff := p.empty_iff.symm
  entry r c := p.entry c r

/-- Reflect a picture vertically (reversing the order of rows). -/
@[expose] def reverseRows (p : Picture α) : Picture α where
  rows := p.rows
  cols := p.cols
  empty_iff := p.empty_iff
  entry r c := p.entry r.rev c

/-- Reflect a picture horizontally (reversing the order of columns). -/
@[expose] def reverseCols (p : Picture α) : Picture α where
  rows := p.rows
  cols := p.cols
  empty_iff := p.empty_iff
  entry r c := p.entry r c.rev

/-- Rotate a picture 90 degrees clockwise: bottom-left moves to top-left. -/
@[expose] def rotate90 (p : Picture α) : Picture α :=
  p.reverseRows.transpose

/-- Horizontal (column) concatenation `p ⊘ q` of two pictures with the same number of rows. -/
@[expose] def colConcat (p q : Picture α) (h : p.rows = q.rows) : Picture α where
  rows := p.rows
  cols := p.cols + q.cols
  empty_iff := by have hp := p.empty_iff; have hq := q.empty_iff; omega
  entry r c :=
    if hc : c.val < p.cols then
      p.entry r ⟨c.val, hc⟩
    else
      q.entry (r.cast h) ⟨c.val - p.cols, by omega⟩

/-- Vertical (row) concatenation `p ⊖ q` of two pictures with the same number of columns. -/
@[expose] def rowConcat (p q : Picture α) (h : p.cols = q.cols) : Picture α where
  rows := p.rows + q.rows
  cols := p.cols
  empty_iff := by have hp := p.empty_iff; have hq := q.empty_iff; omega
  entry r c :=
    if hr : r.val < p.rows then
      p.entry ⟨r.val, hr⟩ c
    else
      q.entry ⟨r.val - p.rows, by omega⟩ (c.cast h)

@[simp] theorem single_rows (a : α) : (single a).rows = 1 := rfl
@[simp] theorem single_cols (a : α) : (single a).cols = 1 := rfl
@[simp] theorem single_entry (a : α) (r : Fin 1) (c : Fin 1) : (single a).entry r c = a := rfl
@[simp] theorem isNonempty_single (a : α) : (single a).IsNonempty :=
  ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩

@[simp] theorem const_rows (m n : ℕ) (hdim : m = 0 ↔ n = 0) (a : α) :
    (const m n hdim a).rows = m := rfl
@[simp] theorem const_cols (m n : ℕ) (hdim : m = 0 ↔ n = 0) (a : α) :
    (const m n hdim a).cols = n := rfl
@[simp] theorem const_entry (m n : ℕ) (hdim : m = 0 ↔ n = 0) (a : α) (r : Fin m) (c : Fin n) :
    (const m n hdim a).entry r c = a := rfl
@[simp] theorem isNonempty_const {m n : ℕ} (hdim : m = 0 ↔ n = 0) (a : α) :
    (const m n hdim a).IsNonempty ↔ 0 < m ∧ 0 < n := Iff.rfl

@[simp] theorem transpose_rows (p : Picture α) : p.transpose.rows = p.cols := rfl
@[simp] theorem transpose_cols (p : Picture α) : p.transpose.cols = p.rows := rfl
@[simp] theorem transpose_entry (p : Picture α) (r : Fin p.cols) (c : Fin p.rows) :
    p.transpose.entry r c = p.entry c r := rfl
@[simp] theorem transpose_transpose (p : Picture α) : p.transpose.transpose = p := rfl
@[simp] theorem transpose_empty : (empty α).transpose = empty α :=
  Picture.ext rfl rfl fun r => Fin.elim0 r
@[simp] theorem isNonempty_transpose (p : Picture α) : p.transpose.IsNonempty ↔ p.IsNonempty :=
  and_comm
@[simp] theorem map_transpose (f : α → Γ) (p : Picture α) :
    (p.map f).transpose = p.transpose.map f := rfl

@[simp] theorem reverseRows_rows (p : Picture α) : p.reverseRows.rows = p.rows := rfl
@[simp] theorem reverseRows_cols (p : Picture α) : p.reverseRows.cols = p.cols := rfl
@[simp] theorem reverseRows_entry (p : Picture α) (r : Fin p.rows) (c : Fin p.cols) :
    p.reverseRows.entry r c = p.entry r.rev c := rfl
@[simp] theorem reverseRows_reverseRows (p : Picture α) : p.reverseRows.reverseRows = p :=
  Picture.ext rfl rfl fun r c => by
    change p.entry r.rev.rev c = p.entry r c
    rw [Fin.rev_rev]
@[simp] theorem reverseRows_empty : (empty α).reverseRows = empty α :=
  Picture.ext rfl rfl fun r => Fin.elim0 r
@[simp] theorem isNonempty_reverseRows (p : Picture α) :
    p.reverseRows.IsNonempty ↔ p.IsNonempty := Iff.rfl
@[simp] theorem map_reverseRows (f : α → Γ) (p : Picture α) :
    (p.map f).reverseRows = p.reverseRows.map f := rfl

@[simp] theorem reverseCols_rows (p : Picture α) : p.reverseCols.rows = p.rows := rfl
@[simp] theorem reverseCols_cols (p : Picture α) : p.reverseCols.cols = p.cols := rfl
@[simp] theorem reverseCols_entry (p : Picture α) (r : Fin p.rows) (c : Fin p.cols) :
    p.reverseCols.entry r c = p.entry r c.rev := rfl
@[simp] theorem reverseCols_reverseCols (p : Picture α) : p.reverseCols.reverseCols = p :=
  Picture.ext rfl rfl fun r c => by
    change p.entry r c.rev.rev = p.entry r c
    rw [Fin.rev_rev]
@[simp] theorem isNonempty_reverseCols (p : Picture α) :
    p.reverseCols.IsNonempty ↔ p.IsNonempty := Iff.rfl
@[simp] theorem map_reverseCols (f : α → Γ) (p : Picture α) :
    (p.map f).reverseCols = p.reverseCols.map f := rfl

/-- Horizontal reflection is vertical reflection conjugated by transposition. -/
theorem reverseCols_eq_transpose_reverseRows_transpose (p : Picture α) :
    p.reverseCols = p.transpose.reverseRows.transpose := rfl

@[simp] theorem rotate90_rows (p : Picture α) : p.rotate90.rows = p.cols := rfl
@[simp] theorem rotate90_cols (p : Picture α) : p.rotate90.cols = p.rows := rfl
@[simp] theorem isNonempty_rotate90 (p : Picture α) : p.rotate90.IsNonempty ↔ p.IsNonempty :=
  and_comm
@[simp] theorem map_rotate90 (f : α → Γ) (p : Picture α) :
    (p.map f).rotate90 = p.rotate90.map f := rfl

/-- Four clockwise quarter turns return the original picture. -/
theorem rotate90_four (p : Picture α) : p.rotate90.rotate90.rotate90.rotate90 = p :=
  Picture.ext rfl rfl fun r c => by
    change p.entry r.rev.rev c.rev.rev = p.entry r c
    rw [Fin.rev_rev, Fin.rev_rev]

@[simp] theorem colConcat_rows (p q : Picture α) (h : p.rows = q.rows) :
    (p.colConcat q h).rows = p.rows := rfl
@[simp] theorem colConcat_cols (p q : Picture α) (h : p.rows = q.rows) :
    (p.colConcat q h).cols = p.cols + q.cols := rfl
@[simp] theorem rowConcat_rows (p q : Picture α) (h : p.cols = q.cols) :
    (p.rowConcat q h).rows = p.rows + q.rows := rfl
@[simp] theorem rowConcat_cols (p q : Picture α) (h : p.cols = q.cols) :
    (p.rowConcat q h).cols = p.cols := rfl

theorem colConcat_congr {p₁ p₂ q₁ q₂ : Picture α} {h₁ : p₁.rows = q₁.rows}
    {h₂ : p₂.rows = q₂.rows} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    p₁.colConcat q₁ h₁ = p₂.colConcat q₂ h₂ := by
  subst hp; subst hq; rfl

theorem rowConcat_congr {p₁ p₂ q₁ q₂ : Picture α} {h₁ : p₁.cols = q₁.cols}
    {h₂ : p₂.cols = q₂.cols} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    p₁.rowConcat q₁ h₁ = p₂.rowConcat q₂ h₂ := by
  subst hp; subst hq; rfl

theorem map_colConcat (f : α → Γ) (p q : Picture α) (h : p.rows = q.rows) :
    (p.colConcat q h).map f = (p.map f).colConcat (q.map f) h := by
  refine ext_nat rfl rfl fun r c hr hc => ?_
  by_cases hlt : c < p.cols <;> simp [map, colConcat, hlt]

theorem map_rowConcat (f : α → Γ) (p q : Picture α) (h : p.cols = q.cols) :
    (p.rowConcat q h).map f = (p.map f).rowConcat (q.map f) h := by
  refine ext_nat rfl rfl fun r c hr hc => ?_
  by_cases hlt : r < p.rows <;> simp [map, rowConcat, hlt]

theorem isNonempty_colConcat_iff {p q : Picture α} (h : p.rows = q.rows) :
    (p.colConcat q h).IsNonempty ↔ p.IsNonempty := by
  have hp := p.empty_iff
  have hq := q.empty_iff
  simp only [IsNonempty, colConcat_rows, colConcat_cols]
  omega

theorem isNonempty_colConcat {p q : Picture α} (h : p.rows = q.rows) (hp : p.IsNonempty) :
    (p.colConcat q h).IsNonempty :=
  (isNonempty_colConcat_iff h).2 hp

theorem isNonempty_rowConcat_iff {p q : Picture α} (h : p.cols = q.cols) :
    (p.rowConcat q h).IsNonempty ↔ p.IsNonempty := by
  have hp := p.empty_iff
  have hq := q.empty_iff
  simp only [IsNonempty, rowConcat_rows, rowConcat_cols]
  omega

theorem isNonempty_rowConcat {p q : Picture α} (h : p.cols = q.cols) (hp : p.IsNonempty) :
    (p.rowConcat q h).IsNonempty :=
  (isNonempty_rowConcat_iff h).2 hp

theorem colConcat_transpose (p q : Picture α) (h : p.rows = q.rows) :
    (p.colConcat q h).transpose = p.transpose.rowConcat q.transpose h := by
  refine ext_nat rfl rfl fun r c hr hc => ?_
  by_cases hlt : r < p.cols <;> simp [transpose, colConcat, rowConcat, hlt]

theorem rowConcat_transpose (p q : Picture α) (h : p.cols = q.cols) :
    (p.rowConcat q h).transpose = p.transpose.colConcat q.transpose h := by
  refine ext_nat rfl rfl fun r c hr hc => ?_
  by_cases hlt : c < p.rows <;> simp [transpose, colConcat, rowConcat, hlt]

/-- Equal column concatenations of equal-width left halves have equal left and right halves. -/
theorem colConcat_inj_of_cols_eq {p₁ q₁ p₂ q₂ : Picture α}
    (h₁ : p₁.rows = q₁.rows) (h₂ : p₂.rows = q₂.rows)
    (hc : p₁.cols = p₂.cols) (heq : p₁.colConcat q₁ h₁ = p₂.colConcat q₂ h₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  cases p₁ with | mk r₁ c₁ he₁ f₁ =>
  cases p₂ with | mk r₂ c₂ he₂ f₂ =>
  cases q₁ with | mk r₁' c₁' he₁' g₁ =>
  cases q₂ with | mk r₂' c₂' he₂' g₂ =>
  have hr : r₁ = r₂ := by simpa only [colConcat_rows] using congrArg Picture.rows heq
  have hctot : c₁ + c₁' = c₂ + c₂' := by simpa only [colConcat_cols] using congrArg Picture.cols heq
  dsimp only at hc h₁ h₂
  subst hr; subst hc
  have hqc : c₁' = c₂' := by omega
  subst h₁; subst h₂; subst hqc
  constructor
  · refine ext_nat rfl rfl fun r c hr' hc' => ?_
    dsimp only at hr' hc'
    have h := entry_eq_of_eq heq ⟨r, hr'⟩ ⟨c, by dsimp only [colConcat]; omega⟩
    simpa [colConcat, hc'] using h
  · refine ext_nat rfl rfl fun r c hr' hc' => ?_
    dsimp only at hr' hc'
    have h := entry_eq_of_eq heq ⟨r, hr'⟩ ⟨c₁ + c, by dsimp only [colConcat]; omega⟩
    have hnlt : ¬ (c₁ + c < c₁) := by omega
    simpa [colConcat, hnlt] using h

/-! ### Tile symmetries and bordered-window lemmas -/

namespace Tile

/-- Two tiles with equal entries at all four corners are equal. -/
theorem ext {t₁ t₂ : Tile Γ}
    (htl : t₁.topLeft = t₂.topLeft) (htr : t₁.topRight = t₂.topRight)
    (hbl : t₁.bottomLeft = t₂.bottomLeft) (hbr : t₁.bottomRight = t₂.bottomRight) :
    t₁ = t₂ := by
  cases t₁; cases t₂; simp only [mk.injEq]; exact ⟨htl, htr, hbl, hbr⟩

/-- Transpose a `2 × 2` tile across its main diagonal. -/
@[expose] def transpose (t : Tile Γ) : Tile Γ where
  topLeft := t.topLeft
  topRight := t.bottomLeft
  bottomLeft := t.topRight
  bottomRight := t.bottomRight

/-- Reflect a `2 × 2` tile vertically (swapping top and bottom rows). -/
@[expose] def reverseRows (t : Tile Γ) : Tile Γ where
  topLeft := t.bottomLeft
  topRight := t.bottomRight
  bottomLeft := t.topLeft
  bottomRight := t.topRight

/-- Reflect a `2 × 2` tile horizontally (swapping left and right columns). -/
@[expose] def reverseCols (t : Tile Γ) : Tile Γ where
  topLeft := t.topRight
  topRight := t.topLeft
  bottomLeft := t.bottomRight
  bottomRight := t.bottomLeft

@[simp] theorem transpose_transpose (t : Tile Γ) : t.transpose.transpose = t := rfl
@[simp] theorem reverseRows_reverseRows (t : Tile Γ) : t.reverseRows.reverseRows = t := rfl
@[simp] theorem reverseCols_reverseCols (t : Tile Γ) : t.reverseCols.reverseCols = t := rfl

end Tile

/-- Interior value of `p.bordered` given bounds `0 < r ≤ p.rows` and `0 < c ≤ p.cols`. -/
theorem bordered_of_mem (p : Picture α) {r : Fin (p.rows + 2)} {c : Fin (p.cols + 2)}
    (hr1 : 0 < r.val) (hr2 : r.val ≤ p.rows) (hc1 : 0 < c.val) (hc2 : c.val ≤ p.cols) :
    p.bordered r c = some (p.entry ⟨r.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩) :=
  bordered_eq_some_iff.2 ⟨⟨hr1, hr2⟩, ⟨hc1, hc2⟩, rfl⟩

@[simp] theorem bordered_transpose (p : Picture α)
    (r : Fin (p.cols + 2)) (c : Fin (p.rows + 2)) :
    p.transpose.bordered r c = p.bordered c r := by
  unfold bordered
  by_cases h1 : 0 < r.val <;> by_cases h2 : r.val ≤ p.cols <;>
    by_cases h3 : 0 < c.val <;> by_cases h4 : c.val ≤ p.rows <;>
    simp [transpose, h1, h2, h3, h4]

theorem bordered_reverseRows (p : Picture α)
    (r : Fin (p.rows + 2)) (c : Fin (p.cols + 2)) :
    p.reverseRows.bordered r c = p.bordered r.rev c := by
  have hrlt := r.isLt
  have hrv : r.rev.val = p.rows + 1 - r.val := by simp only [Fin.val_rev]; omega
  by_cases hr : 0 < r.val ∧ r.val ≤ p.rows
  · have hr' : 0 < r.rev.val ∧ r.rev.val ≤ p.rows := by omega
    by_cases hc : 0 < c.val ∧ c.val ≤ p.cols
    · rw [bordered_of_mem p.reverseRows hr.1 hr.2 hc.1 hc.2,
        bordered_of_mem p hr'.1 hr'.2 hc.1 hc.2]
      simp only [reverseRows, Option.some.injEq]
      congr 1; ext; simp only [Fin.val_rev]; omega
    · exact (bordered_eq_none_iff (p := p.reverseRows) |>.2 (fun h => hc ⟨h.2.2.1, h.2.2.2⟩)).trans
        (bordered_eq_none_iff (p := p) |>.2 (fun h => hc ⟨h.2.2.1, h.2.2.2⟩)).symm
  · have hr' : ¬ (0 < r.rev.val ∧ r.rev.val ≤ p.rows) := by omega
    exact (bordered_eq_none_iff (p := p.reverseRows) |>.2 (fun h => hr ⟨h.1, h.2.1⟩)).trans
      (bordered_eq_none_iff (p := p) |>.2 (fun h => hr' ⟨h.1, h.2.1⟩)).symm

theorem bordered_colConcat_left (p q : Picture α) (h : p.rows = q.rows)
    (r : Fin (p.rows + 2)) {c : Fin (p.cols + 2)} (hc_le : c.val ≤ p.cols) :
    (p.colConcat q h).bordered r ⟨c.val, by simp only [colConcat_cols]; omega⟩ =
      p.bordered r c := by
  unfold bordered
  by_cases h1 : 0 < r.val <;> by_cases h2 : r.val ≤ p.rows <;> by_cases h3 : 0 < c.val
  · have h4 : c.val ≤ p.cols := hc_le
    have h4' : c.val ≤ p.cols + q.cols := by omega
    have hlt : c.val - 1 < p.cols := by omega
    simp [colConcat, h1, h2, h3, h4, h4', hlt]
  · simp [colConcat, h1, h2, h3]
  · simp [colConcat, h1, h2]
  · simp [colConcat, h1, h2]
  · simp [colConcat, h1]
  · simp [colConcat, h1]
  · simp [colConcat, h1]
  · simp [colConcat, h1]

theorem bordered_colConcat_right (p q : Picture α) (h : p.rows = q.rows)
    (r : Fin (p.rows + 2)) {c : Fin (q.cols + 2)} (hc_pos : 0 < c.val) :
    (p.colConcat q h).bordered r ⟨p.cols + c.val, by
      have := c.isLt; simp only [colConcat_cols]; omega⟩ =
      q.bordered (r.cast (by omega)) c := by
  by_cases hr : 0 < r.val ∧ r.val ≤ p.rows
  · have hr2 : 0 < (r.cast (by omega : p.rows + 2 = q.rows + 2)).val ∧
        (r.cast (by omega : p.rows + 2 = q.rows + 2)).val ≤ q.rows := by
      simpa [h] using hr
    by_cases hc : c.val ≤ q.cols
    · have hc' : p.cols + c.val ≤ (p.colConcat q h).cols := by simp only [colConcat_cols]; omega
      rw [bordered_of_mem (p.colConcat q h) hr.1 hr.2 (by dsimp only; omega) hc',
        bordered_of_mem q hr2.1 hr2.2 hc_pos hc]
      have hnlt : ¬ (p.cols + c.val - 1 < p.cols) := by omega
      simp only [colConcat, hnlt, ↓reduceDIte, Option.some.injEq]
      congr 1; ext; dsimp only; omega
    · have hc' : ¬ (p.cols + c.val ≤ (p.colConcat q h).cols) := by simp only [colConcat_cols]; omega
      exact (bordered_eq_none_iff (p := p.colConcat q h) |>.2 (fun hh => hc' hh.2.2.2)).trans
        (bordered_eq_none_iff (p := q) |>.2 (fun hh => hc hh.2.2.2)).symm
  · have hr2 : ¬ (0 < (r.cast (by omega : p.rows + 2 = q.rows + 2)).val ∧
        (r.cast (by omega : p.rows + 2 = q.rows + 2)).val ≤ q.rows) := by
      simpa [h] using hr
    exact (bordered_eq_none_iff (p := p.colConcat q h) |>.2 (fun hh => hr ⟨hh.1, hh.2.1⟩)).trans
      (bordered_eq_none_iff (p := q) |>.2 (fun hh => hr2 ⟨hh.1, hh.2.1⟩)).symm

@[simp] theorem window_transpose (p : Picture α)
    (r : Fin (p.cols + 1)) (c : Fin (p.rows + 1)) :
    p.transpose.window r c = (p.window c r).transpose := by
  simp [window, Tile.transpose]

theorem window_reverseRows (p : Picture α)
    (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)) :
    p.reverseRows.window r c = (p.window r.rev c).reverseRows := by
  have hrlt := r.isLt
  have hrev1 : (⟨r.val, by omega⟩ : Fin (p.rows + 2)).rev = ⟨r.rev.val + 1, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  have hrev2 : (⟨r.val + 1, by omega⟩ : Fin (p.rows + 2)).rev = ⟨r.rev.val, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  simp [window, Tile.reverseRows, bordered_reverseRows, hrev1, hrev2]

theorem window_colConcat_left (p q : Picture α) (h : p.rows = q.rows)
    (r : Fin (p.rows + 1)) {c : Fin (p.cols + 1)} (hc : c.val < p.cols) :
    (p.colConcat q h).window r ⟨c.val, by simp only [colConcat_cols]; omega⟩ = p.window r c := by
  simp only [window]
  congr 1
  · exact bordered_colConcat_left p q h ⟨r.val, by omega⟩ (c := ⟨c.val, by omega⟩) (by dsimp; omega)
  · exact bordered_colConcat_left p q h ⟨r.val, by omega⟩
      (c := ⟨c.val + 1, by omega⟩) (by dsimp; omega)
  · exact bordered_colConcat_left p q h ⟨r.val + 1, by omega⟩
      (c := ⟨c.val, by omega⟩) (by dsimp; omega)
  · exact bordered_colConcat_left p q h ⟨r.val + 1, by omega⟩
      (c := ⟨c.val + 1, by omega⟩) (by dsimp; omega)

theorem window_colConcat_right (p q : Picture α) (h : p.rows = q.rows)
    (r : Fin (p.rows + 1)) {c : Fin (q.cols + 1)} (hc : 0 < c.val) :
    (p.colConcat q h).window r ⟨p.cols + c.val, by
      have := c.isLt; simp only [colConcat_cols]; omega⟩ =
      q.window (r.cast (by omega)) c := by
  have h1 : p.cols + c.val + 1 = p.cols + (c.val + 1) := by omega
  have hrlt := r.isLt
  refine Tile.ext ?_ ?_ ?_ ?_
  · exact (bordered_colConcat_right p q h ⟨r.val, by omega⟩ (c := ⟨c.val, by omega⟩) hc).trans
      (congrArg (fun x => q.bordered x ⟨c.val, by omega⟩) (Fin.ext rfl))
  · exact ((congrArg (fun j => (p.colConcat q h).bordered
          ⟨r.val, by simp only [colConcat_rows]; omega⟩ j)
        (Fin.ext h1)).trans
      (bordered_colConcat_right p q h ⟨r.val, by omega⟩
        (c := ⟨c.val + 1, by omega⟩) (by dsimp; omega))).trans
      (congrArg (fun x => q.bordered x ⟨c.val + 1, by omega⟩) (Fin.ext rfl))
  · exact (bordered_colConcat_right p q h ⟨r.val + 1, by omega⟩
        (c := ⟨c.val, by omega⟩) hc).trans
      (congrArg (fun x => q.bordered x ⟨c.val, by omega⟩) (Fin.ext rfl))
  · exact ((congrArg (fun j => (p.colConcat q h).bordered
          ⟨r.val + 1, by simp only [colConcat_rows]; omega⟩ j)
        (Fin.ext h1)).trans
      (bordered_colConcat_right p q h ⟨r.val + 1, by omega⟩
        (c := ⟨c.val + 1, by omega⟩) (by dsimp; omega))).trans
      (congrArg (fun x => q.bordered x ⟨c.val + 1, by omega⟩) (Fin.ext rfl))

theorem window_colConcat_seam (p q : Picture α) (h : p.rows = q.rows) (r : Fin (p.rows + 1)) :
    (p.colConcat q h).window r ⟨p.cols, by simp only [colConcat_cols]; omega⟩ =
      ⟨(p.window r ⟨p.cols, by omega⟩).topLeft,
       (q.window (r.cast (by omega)) ⟨0, by omega⟩).topRight,
       (p.window r ⟨p.cols, by omega⟩).bottomLeft,
       (q.window (r.cast (by omega)) ⟨0, by omega⟩).bottomRight⟩ := by
  refine Tile.ext ?_ ?_ ?_ ?_
  · exact bordered_colConcat_left p q h ⟨r.val, by omega⟩ (c := ⟨p.cols, by omega⟩) le_rfl
  · exact bordered_colConcat_right p q h ⟨r.val, by omega⟩ (c := ⟨1, by omega⟩) Nat.zero_lt_one
  · exact bordered_colConcat_left p q h ⟨r.val + 1, by omega⟩ (c := ⟨p.cols, by omega⟩) le_rfl
  · exact bordered_colConcat_right p q h ⟨r.val + 1, by omega⟩ (c := ⟨1, by omega⟩) Nat.zero_lt_one

/-- On a nonempty picture, every window with `c < p.cols` has an interior entry in its right
column. -/
theorem window_right_isSome {p : Picture α} (hp : p.IsNonempty)
    (r : Fin (p.rows + 1)) {c : Fin (p.cols + 1)} (hc : c.val < p.cols) :
    (p.window r c).topRight.isSome ∨ (p.window r c).bottomRight.isSome := by
  rcases hp with ⟨hrows, hcols⟩
  have hrlt := r.isLt
  by_cases hr0 : r.val = 0
  · right
    have h := bordered_of_mem p (r := ⟨r.val + 1, by omega⟩) (c := ⟨c.val + 1, by omega⟩)
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    simp [window, h]
  · left
    have h := bordered_of_mem p (r := ⟨r.val, by omega⟩) (c := ⟨c.val + 1, by omega⟩)
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    simp [window, h]

/-- On a nonempty picture, every window with `0 < c` has an interior entry in its left column. -/
theorem window_left_isSome {p : Picture α} (hp : p.IsNonempty)
    (r : Fin (p.rows + 1)) {c : Fin (p.cols + 1)} (hc : 0 < c.val) :
    (p.window r c).topLeft.isSome ∨ (p.window r c).bottomLeft.isSome := by
  rcases hp with ⟨hrows, hcols⟩
  have hrlt := r.isLt
  have hclt := c.isLt
  by_cases hr0 : r.val = 0
  · right
    have h := bordered_of_mem p (r := ⟨r.val + 1, by omega⟩) (c := ⟨c.val, by omega⟩)
      (by dsimp; omega) (by dsimp; omega) hc (by dsimp; omega)
    simp [window, h]
  · left
    have h := bordered_of_mem p (r := ⟨r.val, by omega⟩) (c := ⟨c.val, by omega⟩)
      (by dsimp; omega) (by dsimp; omega) hc (by dsimp; omega)
    simp [window, h]

/-! ### Picture language operations -/

/-- The universal language `α⁺⁺` of all nonempty finite pictures over `α`. -/
@[expose] def nonemptyUniv (α : Type u) : Set (Picture α) :=
  {p | p.IsNonempty}

/-- Complement of a picture language relative to the nonempty universe `α⁺⁺`. -/
@[expose] def complInNonempty (L : Set (Picture α)) : Set (Picture α) :=
  {p | p.IsNonempty ∧ p ∉ L}

theorem complInNonempty_complInNonempty_of_subset {L : Set (Picture α)}
    (hL : L ⊆ nonemptyUniv α) : complInNonempty (complInNonempty L) = L := by
  ext p
  simp only [complInNonempty, Set.mem_ofPred_eq, not_and, not_not]
  exact ⟨fun ⟨hp, h⟩ => h hp, fun hp => ⟨hL hp, fun _ => hp⟩⟩

/-- Horizontal (column) concatenation `L₁ ⊘ L₂` of two picture languages. -/
@[expose] def colConcatLang (L₁ L₂ : Set (Picture α)) : Set (Picture α) :=
  {p | ∃ p₁ ∈ L₁, ∃ p₂ ∈ L₂, ∃ h : p₁.rows = p₂.rows, p = p₁.colConcat p₂ h}

/-- Vertical (row) concatenation `L₁ ⊖ L₂` of two picture languages. -/
@[expose] def rowConcatLang (L₁ L₂ : Set (Picture α)) : Set (Picture α) :=
  {p | ∃ p₁ ∈ L₁, ∃ p₂ ∈ L₂, ∃ h : p₁.cols = p₂.cols, p = p₁.rowConcat p₂ h}

/-- Positive horizontal (column) closure `L⊘⁺`: column concatenation of one or more pictures
from `L` of equal row count. -/
inductive ColPlus (L : Set (Picture α)) : Picture α → Prop
  /-- A single picture from `L`. -/
  | single {p : Picture α} (hp : p ∈ L) : ColPlus L p
  /-- Prepending a picture from `L` to the left of an element of `ColPlus L` of the same height. -/
  | cons {p q : Picture α} (hp : p ∈ L) (hq : ColPlus L q) (h : p.rows = q.rows) :
      ColPlus L (p.colConcat q h)

/-- Positive vertical (row) closure `L⊖⁺`: row concatenation of one or more pictures from `L`
of equal column count. -/
inductive RowPlus (L : Set (Picture α)) : Picture α → Prop
  /-- A single picture from `L`. -/
  | single {p : Picture α} (hp : p ∈ L) : RowPlus L p
  /-- Prepending a picture from `L` above an element of `RowPlus L` of the same width. -/
  | cons {p q : Picture α} (hp : p ∈ L) (hq : RowPlus L q) (h : p.cols = q.cols) :
      RowPlus L (p.rowConcat q h)

/-- Positive horizontal (column) closure `L⊘⁺` as a set of pictures. -/
@[expose] def colPlus (L : Set (Picture α)) : Set (Picture α) :=
  {p | ColPlus L p}

/-- Positive vertical (row) closure `L⊖⁺` as a set of pictures. -/
@[expose] def rowPlus (L : Set (Picture α)) : Set (Picture α) :=
  {p | RowPlus L p}

/-! ### Closure of `LOC` under empty-picture adjustment, intersection, and symmetries -/

/-- Adjusting membership of the empty picture `Λ` preserves locality: adding or removing
`Tile.allBorder` affects only `Picture.empty α`. -/
theorem IsLocalLanguage.of_eq_on_isNonempty {L₁ L₂ : Set (Picture α)}
    (h₁ : IsLocalLanguage L₁) (hpos : ∀ p : Picture α, p.IsNonempty → (p ∈ L₁ ↔ p ∈ L₂)) :
    IsLocalLanguage L₂ := by
  classical
  obtain ⟨Θ, hΘ⟩ := h₁
  refine ⟨if empty α ∈ L₂ then insert Tile.allBorder Θ else Θ \ {Tile.allBorder},
    Set.ext fun p => ?_⟩
  by_cases hp : p.IsNonempty
  · rw [← hpos p hp, ← hΘ]
    simp only [localLanguage, Set.mem_ofPred_eq, IsLocal]
    refine forall₂_congr fun r c => ?_
    have hne := window_ne_allBorder_of_isNonempty hp r c
    by_cases hE : empty α ∈ L₂ <;> simp [hE, hne]
  · obtain rfl := not_isNonempty_iff_eq_empty.1 hp
    simp only [localLanguage, Set.mem_ofPred_eq, isLocal_empty_iff]
    by_cases hE : empty α ∈ L₂ <;> simp [hE]

theorem isLocalLanguage_empty : IsLocalLanguage (∅ : Set (Picture α)) := by
  refine ⟨∅, Set.ext fun p => ?_⟩
  simp only [localLanguage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  exact h ⟨0, by omega⟩ ⟨0, by omega⟩

theorem isLocalLanguage_univ : IsLocalLanguage (Set.univ : Set (Picture α)) :=
  ⟨Set.univ, by ext p; simp [localLanguage, IsLocal]⟩

theorem isLocalLanguage_nonemptyUniv : IsLocalLanguage (nonemptyUniv α) := by
  refine ⟨{t | t ≠ Tile.allBorder}, Set.ext fun p => ?_⟩
  simp only [localLanguage, nonemptyUniv, Set.mem_ofPred_eq, IsLocal]
  constructor
  · intro h
    by_contra hne
    obtain rfl := not_isNonempty_iff_eq_empty.1 hne
    exact h ⟨0, by omega⟩ ⟨0, by omega⟩ (window_empty _ _)
  · intro hp r c
    exact window_ne_allBorder_of_isNonempty hp r c

/-- Local picture languages are closed under intersection [GiammarresiRestivo1997]. -/
theorem IsLocalLanguage.inter {L₁ L₂ : Set (Picture α)}
    (h₁ : IsLocalLanguage L₁) (h₂ : IsLocalLanguage L₂) :
    IsLocalLanguage (L₁ ∩ L₂) := by
  rcases h₁ with ⟨Θ₁, rfl⟩
  rcases h₂ with ⟨Θ₂, rfl⟩
  refine ⟨Θ₁ ∩ Θ₂, Set.ext fun p => ?_⟩
  simp only [Set.mem_inter_iff, localLanguage, Set.mem_ofPred_eq, IsLocal]
  exact ⟨fun h => ⟨fun r c => (h r c).1, fun r c => (h r c).2⟩,
    fun ⟨h1, h2⟩ r c => ⟨h1 r c, h2 r c⟩⟩

private theorem localLanguage_image_invol
    (f : Picture α → Picture α) (g : Tile α → Tile α)
    (hf_invol : ∀ p, f (f p) = p)
    (hg_invol : ∀ t, g (g t) = t)
    (hwin : ∀ (p : Picture α) (r : Fin ((f p).rows + 1)) (c : Fin ((f p).cols + 1)),
      ∃ (r' : Fin (p.rows + 1)) (c' : Fin (p.cols + 1)), (f p).window r c = g (p.window r' c'))
    (Θ : Set (Tile α)) :
    localLanguage (g '' Θ) = f '' localLanguage Θ := by
  ext p
  constructor
  · intro hpw
    refine ⟨f p, fun r c => ?_, hf_invol p⟩
    obtain ⟨r', c', heq⟩ := hwin p r c
    obtain ⟨t, ht, hgt⟩ := hpw r' c'
    have hwin_eq : (f p).window r c = t := by rw [heq, ← hgt, hg_invol]
    rwa [hwin_eq]
  · rintro ⟨q, hqw, rfl⟩ r c
    obtain ⟨r', c', heq⟩ := hwin q r c
    exact ⟨q.window r' c', hqw r' c', heq.symm⟩

/-- Local picture languages are closed under transposition. -/
theorem IsLocalLanguage.transpose {L : Set (Picture α)} (hL : IsLocalLanguage L) :
    IsLocalLanguage (Picture.transpose '' L) := by
  rcases hL with ⟨Θ, rfl⟩
  exact ⟨Tile.transpose '' Θ,
    localLanguage_image_invol Picture.transpose Tile.transpose
      Picture.transpose_transpose Tile.transpose_transpose
      (fun p r c => ⟨c, r, window_transpose p r c⟩) Θ⟩

/-- Local picture languages are closed under vertical reflection. -/
theorem IsLocalLanguage.reverseRows {L : Set (Picture α)} (hL : IsLocalLanguage L) :
    IsLocalLanguage (Picture.reverseRows '' L) := by
  rcases hL with ⟨Θ, rfl⟩
  exact ⟨Tile.reverseRows '' Θ,
    localLanguage_image_invol Picture.reverseRows Tile.reverseRows
      Picture.reverseRows_reverseRows Tile.reverseRows_reverseRows
      (fun p r c => ⟨r.rev, c, window_reverseRows p r c⟩) Θ⟩

/-- Local picture languages are closed under horizontal reflection. -/
theorem IsLocalLanguage.reverseCols {L : Set (Picture α)} (hL : IsLocalLanguage L) :
    IsLocalLanguage (Picture.reverseCols '' L) := by
  have hEq : Picture.reverseCols '' L =
      Picture.transpose '' (Picture.reverseRows '' (Picture.transpose '' L)) := by
    simp only [Set.image_image]; rfl
  rw [hEq]
  exact hL.transpose.reverseRows.transpose

/-- Local picture languages are closed under 90-degree clockwise rotation. -/
theorem IsLocalLanguage.rotate90 {L : Set (Picture α)} (hL : IsLocalLanguage L) :
    IsLocalLanguage (Picture.rotate90 '' L) := by
  have hEq : Picture.rotate90 '' L = Picture.transpose '' (Picture.reverseRows '' L) := by
    simp only [Set.image_image]; rfl
  rw [hEq]
  exact hL.reverseRows.transpose

/-! ### Closure of `REC` under symmetries, boolean operations, and finite languages -/

theorem isRecognizable_empty : IsRecognizable (∅ : Set (Picture α)) := by
  refine ⟨Empty, { tiles := ∅, proj := Empty.elim }, Set.ext fun p => ?_⟩
  simp only [TilingSystem.mem_language, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro q hq _
  exact hq ⟨0, by omega⟩ ⟨0, by omega⟩

/-- The universal nonempty picture language `α⁺⁺` is recognizable if and only if `α` is finite. -/
theorem isRecognizable_nonemptyUniv_iff : IsRecognizable (nonemptyUniv α) ↔ Finite α := by
  constructor
  · rintro ⟨Γ, T, hT⟩
    have := T.finite
    have hsurj : Function.Surjective T.proj := by
      intro a
      have ha : single a ∈ T.language := by rw [hT]; exact isNonempty_single a
      obtain ⟨q, _, hq⟩ := ha
      have hr : (q.map T.proj).rows = 1 := congrArg Picture.rows hq
      have hc : (q.map T.proj).cols = 1 := congrArg Picture.cols hq
      have hqr : q.rows = 1 := hr
      have hqc : q.cols = 1 := hc
      refine ⟨q.entry ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
      simpa [single] using entry_eq_of_eq hq ⟨0, by omega⟩ ⟨0, by omega⟩
    exact Finite.of_surjective T.proj hsurj
  · intro _
    exact IsRecognizable.of_local isLocalLanguage_nonemptyUniv

/-- The universal picture language `α**` is recognizable if and only if `α` is finite. -/
theorem isRecognizable_univ_iff : IsRecognizable (Set.univ : Set (Picture α)) ↔ Finite α := by
  constructor
  · intro h
    exact isRecognizable_nonemptyUniv_iff.1
      (h.of_eq_on_isNonempty fun p hp => by simp [nonemptyUniv, hp])
  · intro _
    exact IsRecognizable.of_local isLocalLanguage_univ

private theorem isRecognizable_image_of_local
    (fα : Picture α → Picture α) (f₀ : ∀ {γ : Type}, Picture γ → Picture γ)
    (hf_map : ∀ {γ : Type} (π : γ → α) (p : Picture γ), fα (p.map π) = (f₀ p).map π)
    (hf_local : ∀ {γ : Type} (Θ : Set (Tile γ)),
      ∃ Θ', localLanguage Θ' = f₀ '' localLanguage Θ)
    {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (fα '' L) := by
  rcases hL with ⟨Γ, T, rfl⟩
  obtain ⟨Θ', hΘ'⟩ := hf_local T.tiles
  refine ⟨Γ, { finite := T.finite, tiles := Θ', proj := T.proj }, ?_⟩
  rw [TilingSystem.language, hΘ', TilingSystem.language, Set.image_image, Set.image_image]
  congr 1; funext q; exact (hf_map T.proj q).symm

/-- Recognizable picture languages are closed under transposition [GiammarresiRestivo1997]. -/
theorem IsRecognizable.transpose {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (Picture.transpose '' L) :=
  isRecognizable_image_of_local Picture.transpose Picture.transpose
    (fun π p => (map_transpose π p).symm)
    (fun Θ => ⟨Tile.transpose '' Θ,
      localLanguage_image_invol Picture.transpose Tile.transpose
        Picture.transpose_transpose Tile.transpose_transpose
        (fun p r c => ⟨c, r, window_transpose p r c⟩) Θ⟩)
    hL

/-- Recognizable picture languages are closed under vertical reflection
[GiammarresiRestivo1997]. -/
theorem IsRecognizable.reverseRows {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (Picture.reverseRows '' L) :=
  isRecognizable_image_of_local Picture.reverseRows Picture.reverseRows
    (fun π p => (map_reverseRows π p).symm)
    (fun Θ => ⟨Tile.reverseRows '' Θ,
      localLanguage_image_invol Picture.reverseRows Tile.reverseRows
        Picture.reverseRows_reverseRows Tile.reverseRows_reverseRows
        (fun p r c => ⟨r.rev, c, window_reverseRows p r c⟩) Θ⟩)
    hL

/-- Recognizable picture languages are closed under horizontal reflection
[GiammarresiRestivo1997]. -/
theorem IsRecognizable.reverseCols {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (Picture.reverseCols '' L) := by
  have hEq : Picture.reverseCols '' L =
      Picture.transpose '' (Picture.reverseRows '' (Picture.transpose '' L)) := by
    simp only [Set.image_image]; rfl
  rw [hEq]
  exact hL.transpose.reverseRows.transpose

/-- Recognizable picture languages are closed under 90-degree clockwise rotation
[GiammarresiRestivo1997]. -/
theorem IsRecognizable.rotate90 {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (Picture.rotate90 '' L) := by
  have hEq : Picture.rotate90 '' L = Picture.transpose '' (Picture.reverseRows '' L) := by
    simp only [Set.image_image]; rfl
  rw [hEq]
  exact hL.reverseRows.transpose

private theorem option_map_disjoint {γ₁ γ₂ Γ : Type*} {f₁ : γ₁ → Γ} {f₂ : γ₂ → Γ}
    (hdisj : ∀ x y, f₁ x ≠ f₂ y) {a : Option γ₁} {b : Option γ₂}
    (h : a.map f₁ = b.map f₂) : a = none ∧ b = none := by
  cases a with
  | none => cases b with | none => exact ⟨rfl, rfl⟩ | some _ => cases h
  | some x =>
    cases b with
    | none => cases h
    | some y => exact (hdisj x y (Option.some.inj h)).elim

private theorem tile_map_disjoint {γ₁ γ₂ Γ : Type*} {f₁ : γ₁ → Γ} {f₂ : γ₂ → Γ}
    (hdisj : ∀ x y, f₁ x ≠ f₂ y) {t₁ : Tile γ₁} {t₂ : Tile γ₂}
    (hne : t₁ ≠ Tile.allBorder) : t₁.map f₁ ≠ t₂.map f₂ := by
  intro h
  exact hne (Tile.ext
    (option_map_disjoint hdisj (congrArg Tile.topLeft h)).1
    (option_map_disjoint hdisj (congrArg Tile.topRight h)).1
    (option_map_disjoint hdisj (congrArg Tile.bottomLeft h)).1
    (option_map_disjoint hdisj (congrArg Tile.bottomRight h)).1)

private theorem tile_map_injective {γ δ : Type*} {f : γ → δ} (hf : Function.Injective f) :
    Function.Injective (Tile.map f) := fun _ _ h =>
  Tile.ext
    (Option.map_injective hf (congrArg Tile.topLeft h))
    (Option.map_injective hf (congrArg Tile.topRight h))
    (Option.map_injective hf (congrArg Tile.bottomLeft h))
    (Option.map_injective hf (congrArg Tile.bottomRight h))

private theorem tag_eq_of_option_map {γ Γ δ : Type*} (f : γ → Γ) {tag : Γ → δ} {d : δ}
    (h : ∀ a, tag (f a) = d) {x : Γ} {o : Option γ} (ho : o.map f = some x) :
    tag x = d := by
  cases o with
  | none => cases ho
  | some a => cases ho; exact h a

private theorem const_along_fin {n : ℕ} {δ : Type*} (hn : 0 < n) (f : Fin n → δ)
    (hstep : ∀ i (hi : i + 1 < n), f ⟨i, by omega⟩ = f ⟨i + 1, hi⟩) (i : Fin n) :
    f i = f ⟨0, hn⟩ := by
  have h : ∀ k (hk : k < n), f ⟨k, hk⟩ = f ⟨0, hn⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [← hstep k hk, ih (by omega)]
  exact h i.val i.isLt

/-- Recognizable picture languages are closed under union [GiammarresiRestivo1997]. -/
theorem IsRecognizable.union {L₁ L₂ : Set (Picture α)}
    (h₁ : IsRecognizable L₁) (h₂ : IsRecognizable L₂) :
    IsRecognizable (L₁ ∪ L₂) := by
  rcases h₁ with ⟨Γ₁, T₁, rfl⟩
  rcases h₂ with ⟨Γ₂, T₂, rfl⟩
  have := T₁.finite; have := T₂.finite
  let Θ : Set (Tile (Γ₁ ⊕ Γ₂)) :=
    (Tile.map Sum.inl '' T₁.tiles) ∪ (Tile.map Sum.inr '' T₂.tiles)
  let T : TilingSystem α (Γ₁ ⊕ Γ₂) := { tiles := Θ, proj := Sum.elim T₁.proj T₂.proj }
  refine T.isRecognizable.of_eq_on_isNonempty fun p hp => ?_
  constructor
  · rintro ⟨q, hqw, rfl⟩
    obtain ⟨hqr, hqc⟩ : q.IsNonempty := hp
    have htag_eq (r : Fin (q.rows + 1)) (c : Fin (q.cols + 1)) :
        ∀ {x y : Γ₁ ⊕ Γ₂},
          (q.window r c).topLeft = some x ∨ (q.window r c).topRight = some x ∨
            (q.window r c).bottomLeft = some x ∨ (q.window r c).bottomRight = some x →
          (q.window r c).topLeft = some y ∨ (q.window r c).topRight = some y ∨
            (q.window r c).bottomLeft = some y ∨ (q.window r c).bottomRight = some y →
          x.isLeft = y.isLeft := by
      intro x y hx hy
      have hside {γ : Type} (inj : γ → Γ₁ ⊕ Γ₂) (b : Bool) (hb : ∀ a, (inj a).isLeft = b)
          (t : Tile γ) (ht : t.map inj = q.window r c) : x.isLeft = y.isLeft := by
        have hval {z : Γ₁ ⊕ Γ₂}
            (hz : (q.window r c).topLeft = some z ∨ (q.window r c).topRight = some z ∨
              (q.window r c).bottomLeft = some z ∨ (q.window r c).bottomRight = some z) :
            z.isLeft = b := by
          rw [← ht] at hz
          rcases hz with h | h | h | h <;> exact tag_eq_of_option_map inj hb h
        exact (hval hx).trans (hval hy).symm
      rcases hqw r c with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
      · exact hside Sum.inl true (fun _ => rfl) t ht
      · exact hside Sum.inr false (fun _ => rfl) t ht
    have hrow_eq (r : Fin q.rows) (c : Fin q.cols) :
        (q.entry r c).isLeft = (q.entry r ⟨0, hqc⟩).isLeft :=
      const_along_fin hqc (fun j => (q.entry r j).isLeft) (fun j hj =>
        htag_eq ⟨r.val, by omega⟩ ⟨j + 1, by omega⟩
          (Or.inr (Or.inr (Or.inl (q.bordered_interior r ⟨j, by omega⟩))))
          (Or.inr (Or.inr (Or.inr (q.bordered_interior r ⟨j + 1, hj⟩))))) c
    have hcol_eq (r : Fin q.rows) :
        (q.entry r ⟨0, hqc⟩).isLeft = (q.entry ⟨0, hqr⟩ ⟨0, hqc⟩).isLeft :=
      const_along_fin hqr (fun i => (q.entry i ⟨0, hqc⟩).isLeft) (fun i hi =>
        htag_eq ⟨i + 1, by omega⟩ ⟨0, by omega⟩
          (Or.inr (Or.inl (q.bordered_interior ⟨i, by omega⟩ ⟨0, hqc⟩)))
          (Or.inr (Or.inr (Or.inr (q.bordered_interior ⟨i + 1, hi⟩ ⟨0, hqc⟩))))) r
    have hextract {γ : Type} (inj : γ → Γ₁ ⊕ Γ₂)
        (T' : TilingSystem α γ) (hproj : ∀ x, T.proj (inj x) = T'.proj x)
        (hmem : ∀ t : Tile γ, t ≠ Tile.allBorder → t.map inj ∈ T.tiles → t ∈ T'.tiles)
        (hex : ∀ (r : Fin q.rows) (c : Fin q.cols), ∃ x : γ, q.entry r c = inj x) :
        q.map T.proj ∈ T'.language := by
      choose f hf using hex
      let q' : Picture γ := ⟨q.rows, q.cols, q.empty_iff, f⟩
      have hq : q = q'.map inj := Picture.ext rfl rfl fun r c => hf r c
      refine ⟨q', fun r c => hmem _ (window_ne_allBorder_of_isNonempty (p := q') ⟨hqr, hqc⟩ r c) ?_,
        by rw [hq, Picture.map_comp]; exact Picture.ext rfl rfl fun r c => (hproj _).symm⟩
      have h1 : q.window r c = (q'.map inj).window r c := window_eq_of_eq hq r c
      rw [← window_map inj q' r c, ← h1]; exact hqw r c
    cases h0 : (q.entry ⟨0, hqr⟩ ⟨0, hqc⟩).isLeft
    · right
      refine hextract Sum.inr T₂ (fun _ => rfl) (fun t hne hw => ?_) fun r c => ?_
      · rcases hw with ⟨_, _, hteq⟩ | ⟨t₂, ht₂, hteq⟩
        · exact (tile_map_disjoint (fun _ _ => Sum.inl_ne_inr.symm) hne hteq.symm).elim
        · exact tile_map_injective Sum.inr_injective hteq ▸ ht₂
      · have h : (q.entry r c).isLeft = false := (hrow_eq r c).trans ((hcol_eq r).trans h0)
        cases hc : q.entry r c with | inl _ => simp [hc] at h | inr b => exact ⟨b, rfl⟩
    · left
      refine hextract Sum.inl T₁ (fun _ => rfl) (fun t hne hw => ?_) fun r c => ?_
      · rcases hw with ⟨t₁, ht₁, hteq⟩ | ⟨_, _, hteq⟩
        · exact tile_map_injective Sum.inl_injective hteq ▸ ht₁
        · exact (tile_map_disjoint (fun _ _ => Sum.inl_ne_inr) hne hteq.symm).elim
      · have h : (q.entry r c).isLeft = true := (hrow_eq r c).trans ((hcol_eq r).trans h0)
        cases hc : q.entry r c with | inl a => exact ⟨a, rfl⟩ | inr _ => simp [hc] at h
  · rintro (⟨q₁, hqw, rfl⟩ | ⟨q₂, hqw, rfl⟩)
    · exact ⟨q₁.map Sum.inl, fun r c => Or.inl ⟨q₁.window r c, hqw r c, (window_map _ _ _ _).symm⟩,
        by rw [Picture.map_comp]; rfl⟩
    · exact ⟨q₂.map Sum.inr, fun r c => Or.inr ⟨q₂.window r c, hqw r c, (window_map _ _ _ _).symm⟩,
        by rw [Picture.map_comp]; rfl⟩

/-- Recognizable picture languages are closed under intersection [GiammarresiRestivo1997]. -/
theorem IsRecognizable.inter {L₁ L₂ : Set (Picture α)}
    (h₁ : IsRecognizable L₁) (h₂ : IsRecognizable L₂) :
    IsRecognizable (L₁ ∩ L₂) := by
  rcases h₁ with ⟨Γ₁, T₁, rfl⟩
  rcases h₂ with ⟨Γ₂, T₂, rfl⟩
  have := T₁.finite; have := T₂.finite
  let Γ := {ab : Γ₁ × Γ₂ // T₁.proj ab.1 = T₂.proj ab.2}
  let Θ : Set (Tile Γ) :=
    {t | t.map (fun x => x.val.1) ∈ T₁.tiles ∧ t.map (fun x => x.val.2) ∈ T₂.tiles}
  refine ⟨Γ, { tiles := Θ, proj := fun x => T₁.proj x.val.1 }, Set.ext fun p => ?_⟩
  constructor
  · rintro ⟨q, hqw, rfl⟩
    refine ⟨⟨q.map (fun x => x.val.1), fun r c => ?_, by rw [Picture.map_comp]; rfl⟩,
      ⟨q.map (fun x => x.val.2), fun r c => ?_,
        ext_nat rfl rfl fun r c hr hc => by
          simpa [Picture.map] using (q.entry ⟨r, hr⟩ ⟨c, hc⟩).property.symm⟩⟩
    · exact (window_map (fun x : Γ => x.val.1) q r c).symm ▸ (hqw r c).1
    · exact (window_map (fun x : Γ => x.val.2) q r c).symm ▸ (hqw r c).2
  · rintro ⟨⟨q₁, hq₁w, hq₁p⟩, ⟨q₂, hq₂w, hq₂p⟩⟩
    have heq : q₁.map T₁.proj = q₂.map T₂.proj := hq₁p.trans hq₂p.symm
    have hr : q₁.rows = q₂.rows := congrArg Picture.rows heq
    have hc : q₁.cols = q₂.cols := congrArg Picture.cols heq
    have hproj (r : Fin q₁.rows) (c : Fin q₁.cols) :
        T₁.proj (q₁.entry r c) = T₂.proj (q₂.entry (r.cast hr) (c.cast hc)) :=
      entry_eq_of_eq heq r c
    let q : Picture Γ :=
      ⟨q₁.rows, q₁.cols, q₁.empty_iff, fun r c =>
        ⟨(q₁.entry r c, q₂.entry (r.cast hr) (c.cast hc)), hproj r c⟩⟩
    have hq₁ : q.map (fun x => x.val.1) = q₁ := rfl
    have hq₂ : q.map (fun x => x.val.2) = q₂ := Picture.ext hr hc fun _ _ => rfl
    refine ⟨q, fun r c => ⟨?_, ?_⟩, hq₁p⟩
    · rw [← window_map, window_eq_of_eq hq₁ r c]; exact hq₁w _ _
    · rw [← window_map, window_eq_of_eq hq₂ r c]; exact hq₂w _ _

/-- Recognizable picture languages are closed under finite unions. -/
theorem IsRecognizable.iUnion {ι : Type*} [Finite ι] {L : ι → Set (Picture α)}
    (h : ∀ i, IsRecognizable (L i)) : IsRecognizable (⋃ i, L i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, IsRecognizable (⋃ i ∈ s, L i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (⋃ i ∈ (∅ : Finset ι), L i) = ∅ := by ext p; simp
      rw [h0]; exact isRecognizable_empty
    | @insert a s _ ih =>
      have h1 : (⋃ i ∈ insert a s, L i) = L a ∪ ⋃ i ∈ s, L i := by ext p; simp
      rw [h1]; exact (h a).union ih
  have huniv : (⋃ i, L i) = ⋃ i ∈ (Finset.univ : Finset ι), L i := by ext p; simp
  rw [huniv]; exact hfin Finset.univ

/-- Every singleton language `{p}` is recognizable (for both nonempty pictures and `empty α`). -/
theorem IsRecognizable.singleton (p : Picture α) : IsRecognizable ({p} : Set (Picture α)) := by
  by_cases hp : p.IsNonempty
  · rcases hp with ⟨hpr, hpc⟩
    let Γ := Fin p.rows × Fin p.cols
    let q₀ : Picture Γ := ⟨p.rows, p.cols, p.empty_iff, fun r c => (r, c)⟩
    let T : TilingSystem α Γ := { tiles := q₀.tileSet, proj := fun rc => p.entry rc.1 rc.2 }
    refine T.isRecognizable.of_eq_on_isNonempty fun x hx => ?_
    constructor
    · rintro ⟨q, hqw, rfl⟩
      obtain ⟨hqr, hqc⟩ : q.IsNonempty := hx
      have h00 : q.entry ⟨0, hqr⟩ ⟨0, hqc⟩ = (⟨0, hpr⟩, ⟨0, hpc⟩) := by
        obtain ⟨r₀, c₀, hw⟩ := hqw ⟨0, by omega⟩ ⟨0, by omega⟩
        have htr := congrArg Tile.topRight hw
        have hbl := congrArg Tile.bottomLeft hw
        have hbr := congrArg Tile.bottomRight hw
        have hqtr : (q.window ⟨0, by omega⟩ ⟨0, by omega⟩).topRight = none :=
          q.bordered_top ⟨1, by omega⟩
        have hqbl : (q.window ⟨0, by omega⟩ ⟨0, by omega⟩).bottomLeft = none :=
          q.bordered_left ⟨1, by omega⟩
        have hqbr : (q.window ⟨0, by omega⟩ ⟨0, by omega⟩).bottomRight =
            some (q.entry ⟨0, hqr⟩ ⟨0, hqc⟩) := q.bordered_interior ⟨0, hqr⟩ ⟨0, hqc⟩
        rw [hqtr] at htr; rw [hqbl] at hbl; rw [hqbr] at hbr
        simp only [window] at htr hbl hbr
        obtain ⟨hr_in, hc_in, hval⟩ := bordered_eq_some_iff.1 hbr
        rw [bordered_eq_none_iff] at htr hbl
        dsimp only [q₀] at htr hbl hr_in hc_in hval
        have hr0 : r₀.val = 0 := by omega
        have hc0 : c₀.val = 0 := by omega
        simpa [hr0, hc0] using hval.symm
      have hstep_c (r : Fin q.rows) (c : ℕ) (hc : c + 1 < q.cols) :
          (q.entry r ⟨c + 1, hc⟩).1 = (q.entry r ⟨c, by omega⟩).1 ∧
          (q.entry r ⟨c + 1, hc⟩).2.val = (q.entry r ⟨c, by omega⟩).2.val + 1 := by
        obtain ⟨r₀, c₀, hw⟩ := hqw ⟨r.val, by omega⟩ ⟨c + 1, by omega⟩
        have hbl := congrArg Tile.bottomLeft hw
        have hbr := congrArg Tile.bottomRight hw
        have hqbl : (q.window ⟨r.val, by omega⟩ ⟨c + 1, by omega⟩).bottomLeft =
            some (q.entry r ⟨c, by omega⟩) := q.bordered_interior r ⟨c, by omega⟩
        have hqbr : (q.window ⟨r.val, by omega⟩ ⟨c + 1, by omega⟩).bottomRight =
            some (q.entry r ⟨c + 1, hc⟩) := q.bordered_interior r ⟨c + 1, hc⟩
        rw [hqbl] at hbl; rw [hqbr] at hbr
        simp only [window] at hbl hbr
        obtain ⟨hr1, hc1, hv1⟩ := bordered_eq_some_iff.1 hbl
        obtain ⟨_, hc2, hv2⟩ := bordered_eq_some_iff.1 hbr
        dsimp only [q₀] at hr1 hc1 hc2 hv1 hv2
        rw [← hv1, ← hv2]; exact ⟨rfl, by dsimp only; omega⟩
      have hstep_r (r : ℕ) (hr : r + 1 < q.rows) (c : Fin q.cols) :
          (q.entry ⟨r + 1, hr⟩ c).1.val = (q.entry ⟨r, by omega⟩ c).1.val + 1 ∧
          (q.entry ⟨r + 1, hr⟩ c).2 = (q.entry ⟨r, by omega⟩ c).2 := by
        obtain ⟨r₀, c₀, hw⟩ := hqw ⟨r + 1, by omega⟩ ⟨c.val, by omega⟩
        have htr := congrArg Tile.topRight hw
        have hbr := congrArg Tile.bottomRight hw
        have hqtr : (q.window ⟨r + 1, by omega⟩ ⟨c.val, by omega⟩).topRight =
            some (q.entry ⟨r, by omega⟩ c) := q.bordered_interior ⟨r, by omega⟩ c
        have hqbr : (q.window ⟨r + 1, by omega⟩ ⟨c.val, by omega⟩).bottomRight =
            some (q.entry ⟨r + 1, hr⟩ c) := q.bordered_interior ⟨r + 1, hr⟩ c
        rw [hqtr] at htr; rw [hqbr] at hbr
        simp only [window] at htr hbr
        obtain ⟨hr1, hc1, hv1⟩ := bordered_eq_some_iff.1 htr
        obtain ⟨hr2, _, hv2⟩ := bordered_eq_some_iff.1 hbr
        dsimp only [q₀] at hr1 hr2 hc1 hv1 hv2
        rw [← hv1, ← hv2]; exact ⟨by dsimp only; omega, rfl⟩
      have hcoord (r : Fin q.rows) (c : Fin q.cols) :
          (q.entry r c).1.val = r.val ∧ (q.entry r c).2.val = c.val := by
        have hcol : ∀ k (hk : k < q.cols),
            (q.entry r ⟨k, hk⟩).1 = (q.entry r ⟨0, hqc⟩).1 ∧
            (q.entry r ⟨k, hk⟩).2.val = (q.entry r ⟨0, hqc⟩).2.val + k := by
          intro k
          induction k with
          | zero => intro _; exact ⟨rfl, by simp⟩
          | succ k ih =>
            intro hk
            obtain ⟨h1, h2⟩ := hstep_c r k hk
            obtain ⟨ih1, ih2⟩ := ih (by omega)
            exact ⟨h1.trans ih1, by omega⟩
        have hrow : ∀ i (hi : i < q.rows),
            (q.entry ⟨i, hi⟩ ⟨0, hqc⟩).1.val = i ∧ (q.entry ⟨i, hi⟩ ⟨0, hqc⟩).2.val = 0 := by
          intro i
          induction i with
          | zero => intro _; rw [h00]; exact ⟨rfl, rfl⟩
          | succ i ih =>
            intro hi
            obtain ⟨h1, h2⟩ := hstep_r i hi ⟨0, hqc⟩
            obtain ⟨ih1, ih2⟩ := ih (by omega)
            exact ⟨by omega, (congrArg Fin.val h2).trans ih2⟩
        obtain ⟨hc1, hc2⟩ := hcol c.val c.isLt
        obtain ⟨hr1, hr2⟩ := hrow r.val r.isLt
        exact ⟨by rw [hc1]; exact hr1, by rw [hc2, hr2, Nat.zero_add]⟩
      have hrows_eq : q.rows = p.rows := by
        have hqval := (hcoord ⟨q.rows - 1, by omega⟩ ⟨0, hqc⟩).1
        have hlt := (q.entry ⟨q.rows - 1, by omega⟩ ⟨0, hqc⟩).1.isLt
        obtain ⟨r₀, c₀, hw⟩ := hqw ⟨q.rows, by omega⟩ ⟨0, by omega⟩
        have htr := congrArg Tile.topRight hw
        have hbr := congrArg Tile.bottomRight hw
        have hqtr : (q.window ⟨q.rows, by omega⟩ ⟨0, by omega⟩).topRight =
            some (q.entry ⟨q.rows - 1, by omega⟩ ⟨0, hqc⟩) :=
          bordered_of_mem q (r := ⟨q.rows, by omega⟩) (c := ⟨1, by omega⟩)
            hqr le_rfl Nat.zero_lt_one hqc
        have hqbr : (q.window ⟨q.rows, by omega⟩ ⟨0, by omega⟩).bottomRight = none :=
          q.bordered_bottom ⟨1, by omega⟩
        rw [hqtr] at htr; rw [hqbr] at hbr
        simp only [window] at htr hbr
        obtain ⟨hr_in, hc_in, hval⟩ := bordered_eq_some_iff.1 htr
        rw [bordered_eq_none_iff] at hbr
        dsimp only [q₀] at hr_in hc_in hval hbr
        have h1 : (q.entry ⟨q.rows - 1, by omega⟩ ⟨0, hqc⟩).1.val = r₀.val - 1 := by rw [← hval]
        dsimp only at hqval; omega
      have hcols_eq : q.cols = p.cols := by
        have hqval := (hcoord ⟨0, hqr⟩ ⟨q.cols - 1, by omega⟩).2
        have hlt := (q.entry ⟨0, hqr⟩ ⟨q.cols - 1, by omega⟩).2.isLt
        obtain ⟨r₀, c₀, hw⟩ := hqw ⟨0, by omega⟩ ⟨q.cols, by omega⟩
        have hbl := congrArg Tile.bottomLeft hw
        have hbr := congrArg Tile.bottomRight hw
        have hqbl : (q.window ⟨0, by omega⟩ ⟨q.cols, by omega⟩).bottomLeft =
            some (q.entry ⟨0, hqr⟩ ⟨q.cols - 1, by omega⟩) :=
          bordered_of_mem q (r := ⟨1, by omega⟩) (c := ⟨q.cols, by omega⟩)
            Nat.zero_lt_one hqr hqc le_rfl
        have hqbr : (q.window ⟨0, by omega⟩ ⟨q.cols, by omega⟩).bottomRight = none :=
          q.bordered_right ⟨1, by omega⟩
        rw [hqbl] at hbl; rw [hqbr] at hbr
        simp only [window] at hbl hbr
        obtain ⟨hr_in, hc_in, hval⟩ := bordered_eq_some_iff.1 hbl
        rw [bordered_eq_none_iff] at hbr
        dsimp only [q₀] at hr_in hc_in hval hbr
        have h1 : (q.entry ⟨0, hqr⟩ ⟨q.cols - 1, by omega⟩).2.val = c₀.val - 1 := by rw [← hval]
        dsimp only at hqval; omega
      simp only [Set.mem_singleton_iff]
      refine Picture.ext hrows_eq hcols_eq fun r c => ?_
      obtain ⟨h1, h2⟩ := hcoord r c
      have hrc : q.entry r c = (r.cast hrows_eq, c.cast hcols_eq) :=
        Prod.ext (Fin.ext h1) (Fin.ext h2)
      simp [Picture.map, T, hrc]
    · rintro rfl
      exact ⟨q₀, fun r c => ⟨r, c, rfl⟩, rfl⟩
  · obtain rfl := not_isNonempty_iff_eq_empty.1 hp
    exact isRecognizable_empty.of_eq_on_isNonempty fun x hx => by
      simp [show x ≠ empty α from fun h => not_isNonempty_empty (h ▸ hx)]

/-- Every finite picture language is recognizable. -/
theorem IsRecognizable.of_finite {L : Set (Picture α)} (hfin : L.Finite) :
    IsRecognizable L := by
  have : Finite L := hfin.to_subtype
  have hEq : L = ⋃ p : L, ({p.val} : Set (Picture α)) := by ext x; simp
  rw [hEq]
  exact IsRecognizable.iUnion fun p => IsRecognizable.singleton p.val

/-! ### Shared horizontal slicing and seam-tile helpers -/

private def sliceCols {Γ : Type*} (q : Picture Γ) (hqr : 0 < q.rows)
    (a b : ℕ) (hab : a < b) (hb : b ≤ q.cols) : Picture Γ where
  rows := q.rows
  cols := b - a
  empty_iff := by omega
  entry r c := q.entry r ⟨a + c.val, by omega⟩

private theorem sliceCols_zero_cols {Γ : Type*} (q : Picture Γ) (hq : q.IsNonempty) :
    sliceCols q hq.1 0 q.cols hq.2 le_rfl = q :=
  Picture.ext rfl (Nat.sub_zero _) fun r c => by
    change q.entry r ⟨0 + c.val, _⟩ = q.entry r ⟨c.val, _⟩
    simp

private theorem colConcat_sliceCols {Γ : Type*} (q : Picture Γ) (hqr : 0 < q.rows)
    {a k b : ℕ} (hak : a < k) (hkb : k < b) (hb : b ≤ q.cols) :
    (sliceCols q hqr a k hak (by omega)).colConcat (sliceCols q hqr k b hkb hb) rfl =
      sliceCols q hqr a b (by omega) hb := by
  refine ext_nat rfl (by simp only [colConcat_cols, sliceCols]; omega) fun r c hr hc => ?_
  by_cases hlt : c < k - a
  · simp [colConcat, sliceCols, hlt]
  · simp only [colConcat, sliceCols, hlt, ↓reduceDIte]
    congr 1; ext; dsimp only; omega

private theorem sliceCols_bordered_interior {Γ : Type*} (q : Picture Γ) (hqr : 0 < q.rows)
    {a b : ℕ} (hab : a < b) (hb : b ≤ q.cols)
    (r : Fin (q.rows + 2)) {c : Fin (b - a + 2)} (hc1 : 0 < c.val) (hc2 : c.val ≤ b - a) :
    (sliceCols q hqr a b hab hb).bordered r c = q.bordered r ⟨a + c.val, by omega⟩ := by
  by_cases hr : 0 < r.val ∧ r.val ≤ q.rows
  · rw [bordered_of_mem (sliceCols q hqr a b hab hb) hr.1 hr.2 hc1 hc2,
      bordered_of_mem q hr.1 hr.2 (by dsimp; omega) (by dsimp; omega)]
    simp only [sliceCols, Option.some.injEq]
    congr 1; ext; dsimp only; omega
  · exact (bordered_eq_none_iff (p := sliceCols q hqr a b hab hb) |>.2
        (fun h => hr ⟨h.1, h.2.1⟩)).trans
      (bordered_eq_none_iff (p := q) |>.2 (fun h => hr ⟨h.1, h.2.1⟩)).symm

private def ColSeam {γ₁ γ₂ Γ : Type*} (f₁ : γ₁ → Γ) (f₂ : γ₂ → Γ)
    (Θ₁ : Set (Tile γ₁)) (Θ₂ : Set (Tile γ₂)) (t : Tile Γ) : Prop :=
  ∃ (tl₁ bl₁ : Option γ₁) (tr₂ br₂ : Option γ₂),
    t = ⟨tl₁.map f₁, tr₂.map f₂, bl₁.map f₁, br₂.map f₂⟩ ∧
    (tl₁.isSome ∨ bl₁.isSome) ∧
    (tl₁.isNone ↔ tr₂.isNone) ∧ (bl₁.isNone ↔ br₂.isNone) ∧
    (⟨tl₁, none, bl₁, none⟩ : Tile γ₁) ∈ Θ₁ ∧
    (⟨none, tr₂, none, br₂⟩ : Tile γ₂) ∈ Θ₂

private theorem colSeam_ne_left_border {γ₁ γ₂ Γ : Type*} {f₁ : γ₁ → Γ} {f₂ : γ₂ → Γ}
    {Θ₁ : Set (Tile γ₁)} {Θ₂ : Set (Tile γ₂)} {t : Tile Γ}
    (h : ColSeam f₁ f₂ Θ₁ Θ₂ t) (htl : t.topLeft = none) (hbl : t.bottomLeft = none) : False := by
  rcases h with ⟨tl₁, bl₁, _, _, rfl, hsome, _, _, _, _⟩
  cases tl₁ <;> cases bl₁ <;> simp at htl hbl hsome

private theorem colSeam_ne_right_border {γ₁ γ₂ Γ : Type*} {f₁ : γ₁ → Γ} {f₂ : γ₂ → Γ}
    {Θ₁ : Set (Tile γ₁)} {Θ₂ : Set (Tile γ₂)} {t : Tile Γ}
    (h : ColSeam f₁ f₂ Θ₁ Θ₂ t) (htr : t.topRight = none) (hbr : t.bottomRight = none) :
    False := by
  rcases h with ⟨tl₁, bl₁, tr₂, br₂, rfl, hsome, htop, hbot, _, _⟩
  cases tr₂ <;> cases br₂ <;> simp at htr hbr htop hbot
  cases tl₁ <;> cases bl₁ <;> simp at hsome htop hbot

private theorem colSeam_ne_map_left {γ₁ γ₂ Γ : Type*} {f₁ : γ₁ → Γ} {f₂ : γ₂ → Γ}
    (hdisj : ∀ x y, f₁ x ≠ f₂ y) {Θ₁ : Set (Tile γ₁)} {Θ₂ : Set (Tile γ₂)} {t₀ : Tile γ₁} :
    ¬ ColSeam f₁ f₂ Θ₁ Θ₂ (t₀.map f₁) := by
  rintro ⟨tl₁, bl₁, tr₂, br₂, ht, hsome, htop, hbot, _, _⟩
  have htr := (option_map_disjoint hdisj (congrArg Tile.topRight ht)).2
  have hbr := (option_map_disjoint hdisj (congrArg Tile.bottomRight ht)).2
  subst htr; subst hbr
  cases tl₁ <;> cases bl₁ <;> simp at hsome htop hbot

private theorem colSeam_ne_map_right {γ₁ γ₂ Γ : Type*} {f₁ : γ₁ → Γ} {f₂ : γ₂ → Γ}
    (hdisj : ∀ x y, f₁ x ≠ f₂ y) {Θ₁ : Set (Tile γ₁)} {Θ₂ : Set (Tile γ₂)} {t₀ : Tile γ₂} :
    ¬ ColSeam f₁ f₂ Θ₁ Θ₂ (t₀.map f₂) := by
  rintro ⟨tl₁, bl₁, _, _, ht, hsome, _, _, _, _⟩
  have htl := (option_map_disjoint hdisj (congrArg Tile.topLeft ht).symm).1
  have hbl := (option_map_disjoint hdisj (congrArg Tile.bottomLeft ht).symm).1
  subst htl; subst hbl
  simp at hsome

private theorem colSeam_extract_left {γ₁ γ₂ Γ : Type*} {f₁ f₁' : γ₁ → Γ} {f₂ : γ₂ → Γ}
    {Θ₁ : Set (Tile γ₁)} {Θ₂ : Set (Tile γ₂)} {t : Tile Γ}
    (h : ColSeam f₁ f₂ Θ₁ Θ₂ t) (q₁ : Picture γ₁) (r : Fin (q₁.rows + 1))
    (hcancel : ∀ o₁ o₂ : Option γ₁, o₁.map f₁' = o₂.map f₁ → o₁ = o₂)
    (htl : t.topLeft = (q₁.window r ⟨q₁.cols, by omega⟩).topLeft.map f₁')
    (hbl : t.bottomLeft = (q₁.window r ⟨q₁.cols, by omega⟩).bottomLeft.map f₁') :
    q₁.window r ⟨q₁.cols, by omega⟩ ∈ Θ₁ := by
  rcases h with ⟨tl₁, bl₁, _, _, rfl, _, _, _, hT₁, _⟩
  have h1 : (q₁.window r ⟨q₁.cols, by omega⟩).topLeft = tl₁ := hcancel _ _ htl.symm
  have h2 : (q₁.window r ⟨q₁.cols, by omega⟩).bottomLeft = bl₁ := hcancel _ _ hbl.symm
  have hwin : q₁.window r ⟨q₁.cols, by omega⟩ = ⟨tl₁, none, bl₁, none⟩ :=
    Tile.ext h1 (q₁.bordered_right ⟨r.val, by omega⟩) h2 (q₁.bordered_right ⟨r.val + 1, by omega⟩)
  rwa [hwin]

private theorem colSeam_extract_right {γ₁ γ₂ Γ : Type*} {f₁ : γ₁ → Γ} {f₂ f₂' : γ₂ → Γ}
    {Θ₁ : Set (Tile γ₁)} {Θ₂ : Set (Tile γ₂)} {t : Tile Γ}
    (h : ColSeam f₁ f₂ Θ₁ Θ₂ t) (q₂ : Picture γ₂) (r : Fin (q₂.rows + 1))
    (hcancel : ∀ o₁ o₂ : Option γ₂, o₁.map f₂' = o₂.map f₂ → o₁ = o₂)
    (htr : t.topRight = (q₂.window r ⟨0, by omega⟩).topRight.map f₂')
    (hbr : t.bottomRight = (q₂.window r ⟨0, by omega⟩).bottomRight.map f₂') :
    q₂.window r ⟨0, by omega⟩ ∈ Θ₂ := by
  rcases h with ⟨_, _, tr₂, br₂, rfl, _, _, _, _, hT₂⟩
  have h1 : (q₂.window r ⟨0, by omega⟩).topRight = tr₂ := hcancel _ _ htr.symm
  have h2 : (q₂.window r ⟨0, by omega⟩).bottomRight = br₂ := hcancel _ _ hbr.symm
  have hwin : q₂.window r ⟨0, by omega⟩ = ⟨none, tr₂, none, br₂⟩ :=
    Tile.ext (q₂.bordered_left ⟨r.val, by omega⟩) h1 (q₂.bordered_left ⟨r.val + 1, by omega⟩) h2
  rwa [hwin]

private theorem colSeam_of_window {γ₁ γ₂ Γ : Type*} (f₁ : γ₁ → Γ) (f₂ : γ₂ → Γ)
    {Θ₁ : Set (Tile γ₁)} {Θ₂ : Set (Tile γ₂)}
    {q₁ : Picture γ₁} {q₂ : Picture γ₂} (hq₁ne : q₁.IsNonempty) (hq₂ne : q₂.IsNonempty)
    (hrows : q₁.rows = q₂.rows) (r : Fin (q₁.rows + 1))
    (h1 : q₁.window r ⟨q₁.cols, by omega⟩ ∈ Θ₁)
    (h2 : q₂.window (r.cast (by omega)) ⟨0, by omega⟩ ∈ Θ₂) :
    ColSeam f₁ f₂ Θ₁ Θ₂
      ⟨(q₁.window r ⟨q₁.cols, by omega⟩).topLeft.map f₁,
       (q₂.window (r.cast (by omega)) ⟨0, by omega⟩).topRight.map f₂,
       (q₁.window r ⟨q₁.cols, by omega⟩).bottomLeft.map f₁,
       (q₂.window (r.cast (by omega)) ⟨0, by omega⟩).bottomRight.map f₂⟩ := by
  refine ⟨(q₁.window r ⟨q₁.cols, by omega⟩).topLeft,
    (q₁.window r ⟨q₁.cols, by omega⟩).bottomLeft,
    (q₂.window (r.cast (by omega)) ⟨0, by omega⟩).topRight,
    (q₂.window (r.cast (by omega)) ⟨0, by omega⟩).bottomRight, rfl,
    window_left_isSome hq₁ne r hq₁ne.2, ?_, ?_, ?_, ?_⟩
  · simp only [Option.isNone_iff_eq_none, window, bordered_eq_none_iff, Fin.val_cast]
    have := hq₁ne.2; have := hq₂ne.2; omega
  · simp only [Option.isNone_iff_eq_none, window, bordered_eq_none_iff, Fin.val_cast]
    have := hq₁ne.2; have := hq₂ne.2; omega
  · have hEq : (⟨(q₁.window r ⟨q₁.cols, by omega⟩).topLeft, none,
        (q₁.window r ⟨q₁.cols, by omega⟩).bottomLeft, none⟩ : Tile γ₁) =
        q₁.window r ⟨q₁.cols, by omega⟩ :=
      Tile.ext rfl (q₁.bordered_right ⟨r.val, by omega⟩).symm rfl
        (q₁.bordered_right ⟨r.val + 1, by omega⟩).symm
    rwa [hEq]
  · have hEq : (⟨none, (q₂.window (r.cast (by omega)) ⟨0, by omega⟩).topRight, none,
        (q₂.window (r.cast (by omega)) ⟨0, by omega⟩).bottomRight⟩ : Tile γ₂) =
        q₂.window (r.cast (by omega)) ⟨0, by omega⟩ :=
      Tile.ext (q₂.bordered_left ⟨(r.cast (by omega)).val, by omega⟩).symm rfl
        (q₂.bordered_left ⟨(r.cast (by omega)).val + 1, by omega⟩).symm rfl
    rwa [hEq]

/-- A constant-tag column slice `[a, b)` of `q` whose left and right boundaries each sit either on
an outer border of `q` or on a valid `ColSeam` forms a valid local picture for its component tile
set `Θ`. Shared by both `IsRecognizable.colConcat` and `IsRecognizable.colPlus`. -/
private theorem sliceCols_isLocal_of_seam {γ Γ : Type} {q : Picture Γ} (hqne : q.IsNonempty)
    {a b : ℕ} (hab : a < b) (hb : b ≤ q.cols)
    {q_sub : Picture γ} (f : γ → Γ) (Θ : Set (Tile γ))
    (hsub_eq : q_sub.map f = sliceCols q hqne.1 a b hab hb)
    (hmap : ∀ (r : Fin (q.rows + 1)) (c : Fin (q.cols + 1)) (t : Tile γ),
      q.window r c = t.map f → t ∈ Θ)
    (hleft : a = 0 ∨ ∀ r : Fin (q.rows + 1),
      ∃ (γ₁ : Type) (f₁ : γ₁ → Γ) (f₂ : γ → Γ) (Θ₁ : Set (Tile γ₁)),
        ColSeam f₁ f₂ Θ₁ Θ (q.window r ⟨a, by omega⟩) ∧
        ∀ o₁ o₂ : Option γ, o₁.map f = o₂.map f₂ → o₁ = o₂)
    (hright : b = q.cols ∨ ∀ r : Fin (q.rows + 1),
      ∃ (γ₂ : Type) (f₁ : γ → Γ) (f₂ : γ₂ → Γ) (Θ₂ : Set (Tile γ₂)),
        ColSeam f₁ f₂ Θ Θ₂ (q.window r ⟨b, by omega⟩) ∧
        ∀ o₁ o₂ : Option γ, o₁.map f = o₂.map f₁ → o₁ = o₂) :
    q_sub.IsLocal Θ := by
  have hrows : q_sub.rows = q.rows := congrArg Picture.rows hsub_eq
  have hcols : q_sub.cols = b - a := congrArg Picture.cols hsub_eq
  have hb_in (i : Fin (q_sub.rows + 2)) {j : Fin (q_sub.cols + 2)}
      (hj1 : 0 < j.val) (hj2 : j.val ≤ q_sub.cols) :
      q.bordered ⟨i.val, by omega⟩ ⟨a + j.val, by omega⟩ = (q_sub.bordered i j).map f := by
    rw [← bordered_map, bordered_eq_of_eq hsub_eq i j]
    exact (sliceCols_bordered_interior q hqne.1 hab hb ⟨i.val, by omega⟩
      (c := ⟨j.val, by omega⟩) hj1 (by dsimp only; omega)).symm
  intro r c
  let rq : Fin (q.rows + 1) := ⟨r.val, by omega⟩
  by_cases hc0 : c.val = 0
  · have hc_eq : c = ⟨0, by omega⟩ := Fin.ext hc0
    rw [hc_eq]
    have h1_le : (⟨1, by omega⟩ : Fin (q_sub.cols + 2)).val ≤ q_sub.cols := by
      change 1 ≤ q_sub.cols; omega
    rcases hleft with rfl | hseam
    · refine hmap rq ⟨0, by omega⟩ (q_sub.window r ⟨0, by omega⟩) ?_
      refine Tile.ext ?_ ?_ ?_ ?_
      · exact (q.bordered_left ⟨rq.val, by omega⟩).trans
          (congrArg (Option.map f) (q_sub.bordered_left ⟨r.val, by omega⟩)).symm
      · simpa only [window, Tile.map, Nat.zero_add, rq] using
          hb_in ⟨r.val, by omega⟩ (j := ⟨1, by omega⟩) Nat.zero_lt_one h1_le
      · exact (q.bordered_left ⟨rq.val + 1, by omega⟩).trans
          (congrArg (Option.map f) (q_sub.bordered_left ⟨r.val + 1, by omega⟩)).symm
      · simpa only [window, Tile.map, Nat.zero_add, rq] using
          hb_in ⟨r.val + 1, by omega⟩ (j := ⟨1, by omega⟩) Nat.zero_lt_one h1_le
    · obtain ⟨_, _, _, _, hsm, hcancel⟩ := hseam rq
      exact colSeam_extract_right hsm q_sub r hcancel
        (hb_in ⟨r.val, by omega⟩ (j := ⟨1, by omega⟩) Nat.zero_lt_one h1_le)
        (hb_in ⟨r.val + 1, by omega⟩ (j := ⟨1, by omega⟩) Nat.zero_lt_one h1_le)
  · by_cases hclt : c.val < q_sub.cols
    · refine hmap rq ⟨a + c.val, by omega⟩ (q_sub.window r c) ?_
      have h1 : a + c.val + 1 = a + (c.val + 1) := by omega
      refine Tile.ext ?_ ?_ ?_ ?_
      · exact hb_in ⟨r.val, by omega⟩ (j := ⟨c.val, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)
      · simpa only [window, Tile.map, h1, rq] using
          hb_in ⟨r.val, by omega⟩ (j := ⟨c.val + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
      · exact hb_in ⟨r.val + 1, by omega⟩ (j := ⟨c.val, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)
      · simpa only [window, Tile.map, h1, rq] using
          hb_in ⟨r.val + 1, by omega⟩ (j := ⟨c.val + 1, by omega⟩)
            (by dsimp; omega) (by dsimp; omega)
    · have hclt' := c.isLt
      have hceq : c = ⟨q_sub.cols, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
      rw [hceq]
      have hsum : a + q_sub.cols = b := by omega
      rcases hright with hbq | hseam
      · refine hmap rq ⟨q.cols, by omega⟩ (q_sub.window r ⟨q_sub.cols, by omega⟩) ?_
        have hqcols : q.cols = a + q_sub.cols := by omega
        refine Tile.ext ?_ ?_ ?_ ?_
        · simpa only [window, Tile.map, hqcols, rq] using
            hb_in ⟨r.val, by omega⟩ (j := ⟨q_sub.cols, by omega⟩) (by dsimp; omega) le_rfl
        · simp only [window, Tile.map]
          rw [q.bordered_right ⟨rq.val, by omega⟩, q_sub.bordered_right ⟨r.val, by omega⟩]; rfl
        · simpa only [window, Tile.map, hqcols, rq] using
            hb_in ⟨r.val + 1, by omega⟩ (j := ⟨q_sub.cols, by omega⟩) (by dsimp; omega) le_rfl
        · simp only [window, Tile.map]
          rw [q.bordered_right ⟨rq.val + 1, by omega⟩,
            q_sub.bordered_right ⟨r.val + 1, by omega⟩]; rfl
      · obtain ⟨_, _, _, _, hsm, hcancel⟩ := hseam rq
        exact colSeam_extract_left hsm q_sub r hcancel
          (by simpa only [window, Tile.map, hsum, rq] using
            hb_in ⟨r.val, by omega⟩ (j := ⟨q_sub.cols, by omega⟩) (by dsimp; omega) le_rfl)
          (by simpa only [window, Tile.map, hsum, rq] using
            hb_in ⟨r.val + 1, by omega⟩ (j := ⟨q_sub.cols, by omega⟩) (by dsimp; omega) le_rfl)

/-! ### Closure of `REC` under column and row concatenation -/

/-- Recognizable picture languages are closed under horizontal (column) concatenation
`L₁ ⊘ L₂` [GiammarresiRestivo1997]. -/
theorem IsRecognizable.colConcat {L₁ L₂ : Set (Picture α)}
    (h₁ : IsRecognizable L₁) (h₂ : IsRecognizable L₂) :
    IsRecognizable (colConcatLang L₁ L₂) := by
  rcases h₁ with ⟨Γ₁, T₁, rfl⟩
  rcases h₂ with ⟨Γ₂, T₂, rfl⟩
  have := T₁.finite; have := T₂.finite
  let Γ := Γ₁ ⊕ Γ₂
  let LeftTile (t : Tile Γ) : Prop :=
    ∃ t₁ ∈ T₁.tiles, t = t₁.map Sum.inl ∧ (t₁.topRight.isSome ∨ t₁.bottomRight.isSome)
  let SeamTile (t : Tile Γ) : Prop := ColSeam Sum.inl Sum.inr T₁.tiles T₂.tiles t
  let RightTile (t : Tile Γ) : Prop :=
    ∃ t₂ ∈ T₂.tiles, t = t₂.map Sum.inr ∧ (t₂.topLeft.isSome ∨ t₂.bottomLeft.isSome)
  let Θ : Set (Tile Γ) := {t | LeftTile t ∨ SeamTile t ∨ RightTile t}
  let T : TilingSystem α Γ := { tiles := Θ, proj := Sum.elim T₁.proj T₂.proj }
  refine T.isRecognizable.of_eq_on_isNonempty fun p hp => ?_
  constructor
  · rintro ⟨q, hqw, rfl⟩
    obtain ⟨hqr, hqc⟩ : q.IsNonempty := hp
    have hcol0 : (q.entry ⟨0, hqr⟩ ⟨0, hqc⟩).isLeft = true := by
      have htl : (q.window ⟨0, by omega⟩ ⟨0, by omega⟩).topLeft = none :=
        q.bordered_top ⟨0, by omega⟩
      have hbl : (q.window ⟨0, by omega⟩ ⟨0, by omega⟩).bottomLeft = none :=
        q.bordered_left ⟨1, by omega⟩
      rcases hqw ⟨0, by omega⟩ ⟨0, by omega⟩ with ⟨t₁, _, ht, _⟩ | hsm | ⟨t₂, _, ht, hsome⟩
      · exact tag_eq_of_option_map Sum.inl (fun _ => rfl)
          ((congrArg Tile.bottomRight ht).symm.trans (q.bordered_interior ⟨0, hqr⟩ ⟨0, hqc⟩))
      · exact (colSeam_ne_left_border hsm htl hbl).elim
      · rcases t₂ with ⟨tl₂, _, bl₂, _⟩
        have h1 := (congrArg Tile.topLeft ht).symm.trans htl
        have h2 := (congrArg Tile.bottomLeft ht).symm.trans hbl
        cases tl₂ <;> cases bl₂ <;> simp [Tile.map] at h1 h2 hsome
    have hcolLast : (q.entry ⟨0, hqr⟩ ⟨q.cols - 1, by omega⟩).isLeft = false := by
      have htr : (q.window ⟨0, by omega⟩ ⟨q.cols, by omega⟩).topRight = none :=
        q.bordered_top ⟨q.cols + 1, by omega⟩
      have hbr : (q.window ⟨0, by omega⟩ ⟨q.cols, by omega⟩).bottomRight = none :=
        q.bordered_right ⟨1, by omega⟩
      rcases hqw ⟨0, by omega⟩ ⟨q.cols, by omega⟩ with ⟨t₁, _, ht, hsome⟩ | hsm | ⟨t₂, _, ht, _⟩
      · rcases t₁ with ⟨_, tr₁, _, br₁⟩
        have h1 := (congrArg Tile.topRight ht).symm.trans htr
        have h2 := (congrArg Tile.bottomRight ht).symm.trans hbr
        cases tr₁ <;> cases br₁ <;> simp [Tile.map] at h1 h2 hsome
      · exact (colSeam_ne_right_border hsm htr hbr).elim
      · exact tag_eq_of_option_map Sum.inr (fun _ => rfl)
          ((congrArg Tile.bottomLeft ht).symm.trans
            (bordered_of_mem q (r := ⟨1, by omega⟩) (c := ⟨q.cols, by omega⟩)
              Nat.zero_lt_one hqr hqc le_rfl))
    have hcol_const (r : Fin q.rows) (c : Fin q.cols) :
        (q.entry r c).isLeft = (q.entry ⟨0, hqr⟩ c).isLeft :=
      const_along_fin hqr (fun i => (q.entry i c).isLeft) (fun i hi => by
        have htr : (q.window ⟨i + 1, by omega⟩ ⟨c.val, by omega⟩).topRight =
            some (q.entry ⟨i, by omega⟩ c) := q.bordered_interior ⟨i, by omega⟩ c
        have hbr : (q.window ⟨i + 1, by omega⟩ ⟨c.val, by omega⟩).bottomRight =
            some (q.entry ⟨i + 1, hi⟩ c) := q.bordered_interior ⟨i + 1, hi⟩ c
        have hsame {γ : Type} (f : γ → Γ) (b : Bool) (hf : ∀ x, (f x).isLeft = b)
            {o₁ o₂ : Option γ} (h1 : o₁.map f = some (q.entry ⟨i, by omega⟩ c))
            (h2 : o₂.map f = some (q.entry ⟨i + 1, hi⟩ c)) :
            (q.entry ⟨i, by omega⟩ c).isLeft = (q.entry ⟨i + 1, hi⟩ c).isLeft :=
          (tag_eq_of_option_map f hf h1).trans (tag_eq_of_option_map f hf h2).symm
        rcases hqw ⟨i + 1, by omega⟩ ⟨c.val, by omega⟩ with
          ⟨_, _, ht, _⟩ | ⟨_, _, _, _, ht, _, _, _, _, _⟩ | ⟨_, _, ht, _⟩
        · exact hsame Sum.inl true (fun _ => rfl)
            ((congrArg Tile.topRight ht).symm.trans htr)
            ((congrArg Tile.bottomRight ht).symm.trans hbr)
        · exact hsame Sum.inr false (fun _ => rfl)
            ((congrArg Tile.topRight ht).symm.trans htr)
            ((congrArg Tile.bottomRight ht).symm.trans hbr)
        · exact hsame Sum.inr false (fun _ => rfl)
            ((congrArg Tile.topRight ht).symm.trans htr)
            ((congrArg Tile.bottomRight ht).symm.trans hbr)) r
    have hno_rl (c : ℕ) (hc : c + 1 < q.cols)
        (hf : (q.entry ⟨0, hqr⟩ ⟨c, by omega⟩).isLeft = false) :
        (q.entry ⟨0, hqr⟩ ⟨c + 1, hc⟩).isLeft = false := by
      have hbl : (q.window ⟨0, by omega⟩ ⟨c + 1, by omega⟩).bottomLeft =
          some (q.entry ⟨0, hqr⟩ ⟨c, by omega⟩) := q.bordered_interior ⟨0, hqr⟩ ⟨c, by omega⟩
      have hbr : (q.window ⟨0, by omega⟩ ⟨c + 1, by omega⟩).bottomRight =
          some (q.entry ⟨0, hqr⟩ ⟨c + 1, hc⟩) := q.bordered_interior ⟨0, hqr⟩ ⟨c + 1, hc⟩
      have hcontra {o : Option Γ₁} (h : o.map Sum.inl = some (q.entry ⟨0, hqr⟩ ⟨c, by omega⟩)) :
          False := by
        have ht : (q.entry ⟨0, hqr⟩ ⟨c, by omega⟩).isLeft = true :=
          tag_eq_of_option_map Sum.inl (fun _ => rfl) h
        simp [hf] at ht
      rcases hqw ⟨0, by omega⟩ ⟨c + 1, by omega⟩ with
        ⟨_, _, ht, _⟩ | ⟨_, _, _, _, ht, _, _, _, _, _⟩ | ⟨_, _, ht, _⟩
      · exact (hcontra ((congrArg Tile.bottomLeft ht).symm.trans hbl)).elim
      · exact (hcontra ((congrArg Tile.bottomLeft ht).symm.trans hbl)).elim
      · exact tag_eq_of_option_map Sum.inr (fun _ => rfl)
          ((congrArg Tile.bottomRight ht).symm.trans hbr)
    have hmono : ∀ c₁ c₂ (hc₁ : c₁ < q.cols) (hc₂ : c₂ < q.cols), c₁ ≤ c₂ →
        (q.entry ⟨0, hqr⟩ ⟨c₁, hc₁⟩).isLeft = false →
        (q.entry ⟨0, hqr⟩ ⟨c₂, hc₂⟩).isLeft = false := by
      intro c₁ c₂ hc₁ hc₂ hle hf
      induction hle with
      | refl => exact hf
      | @step m _ ih => exact hno_rl m hc₂ (ih (by omega))
    have hex_false : ∃ k, ∃ hk : k < q.cols, (q.entry ⟨0, hqr⟩ ⟨k, hk⟩).isLeft = false :=
      ⟨q.cols - 1, by omega, hcolLast⟩
    classical
    let k := Nat.find hex_false
    obtain ⟨hk_lt, hk_false⟩ := Nat.find_spec hex_false
    have hk_pos : 0 < k := by
      by_contra h0
      have hidx : (⟨k, hk_lt⟩ : Fin q.cols) = ⟨0, hqc⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx, hcol0] at hk_false; cases hk_false
    have hleft_ex (r : Fin q.rows) (c : Fin k) : ∃ a, q.entry r ⟨c.val, by omega⟩ = Sum.inl a := by
      have h : (q.entry r ⟨c.val, by omega⟩).isLeft = true := by
        rw [hcol_const]; by_contra hf
        exact Nat.find_min hex_false c.isLt ⟨by omega, by
          cases hval : (q.entry ⟨0, hqr⟩ ⟨c.val, by omega⟩).isLeft <;> simp_all⟩
      cases hc : q.entry r ⟨c.val, by omega⟩ with
      | inl a => exact ⟨a, rfl⟩
      | inr _ => simp [hc] at h
    have hright_ex (r : Fin q.rows) (c : Fin (q.cols - k)) :
        ∃ b, q.entry r ⟨k + c.val, by omega⟩ = Sum.inr b := by
      have h : (q.entry r ⟨k + c.val, by omega⟩).isLeft = false := by
        rw [hcol_const]; exact hmono k (k + c.val) hk_lt (by omega) (Nat.le_add_right _ _) hk_false
      cases hc : q.entry r ⟨k + c.val, by omega⟩ with
      | inl _ => simp [hc] at h
      | inr b => exact ⟨b, rfl⟩
    choose f₁ hf₁ using hleft_ex
    choose f₂ hf₂ using hright_ex
    let q₁ : Picture Γ₁ := ⟨q.rows, k, by omega, f₁⟩
    let q₂ : Picture Γ₂ := ⟨q.rows, q.cols - k, by omega, f₂⟩
    have hq₁_cols : q₁.cols = k := rfl
    have hq₁_slice : q₁.map Sum.inl = sliceCols q hqr 0 k hk_pos (by omega) :=
      ext_nat rfl (by simp [q₁, sliceCols]) fun r c hr hc => by
        simpa only [Picture.map, sliceCols, q₁, Nat.zero_add] using (hf₁ ⟨r, hr⟩ ⟨c, hc⟩).symm
    have hq₂_slice : q₂.map Sum.inr = sliceCols q hqr k q.cols hk_lt le_rfl :=
      ext_nat rfl (by simp [q₂, sliceCols]) fun r c hr hc => by
        simpa only [Picture.map, sliceCols, q₂] using (hf₂ ⟨r, hr⟩ ⟨c, hc⟩).symm
    have hq_eq : (q₁.map Sum.inl).colConcat (q₂.map Sum.inr) rfl = q :=
      (colConcat_congr hq₁_slice hq₂_slice).trans
        ((colConcat_sliceCols q hqr hk_pos hk_lt le_rfl).trans (sliceCols_zero_cols q ⟨hqr, hqc⟩))
    have hseam (r : Fin (q.rows + 1)) : SeamTile (q.window r ⟨k, by omega⟩) := by
      have hw := hqw r ⟨k, by omega⟩
      have hwin : q.window r ⟨k, by omega⟩ =
          ⟨(q₁.window r ⟨k, by omega⟩).topLeft.map Sum.inl,
           (q₂.window r ⟨0, by omega⟩).topRight.map Sum.inr,
           (q₁.window r ⟨k, by omega⟩).bottomLeft.map Sum.inl,
           (q₂.window r ⟨0, by omega⟩).bottomRight.map Sum.inr⟩ := by
        have hq' := window_eq_of_eq hq_eq.symm r ⟨k, by omega⟩
        have hs := window_colConcat_seam (q₁.map Sum.inl) (q₂.map Sum.inr) rfl r
        have h1 : (q₁.map Sum.inl).window r ⟨(q₁.map Sum.inl).cols, by omega⟩ =
            (q₁.window r ⟨k, by omega⟩).map Sum.inl := window_map Sum.inl q₁ r ⟨k, by omega⟩
        have h2 : (q₂.map Sum.inr).window r ⟨0, by omega⟩ =
            (q₂.window r ⟨0, by omega⟩).map Sum.inr := window_map Sum.inr q₂ r ⟨0, by omega⟩
        have htr : q.window r ⟨k, by omega⟩ =
            ((q₁.map (Sum.inl : Γ₁ → Γ)).colConcat (q₂.map (Sum.inr : Γ₂ → Γ)) rfl).window r
              ⟨(q₁.map (Sum.inl : Γ₁ → Γ)).cols, by change k < k + (q.cols - k) + 1; omega⟩ := hq'
        have hcast_r : ∀ (heq : (q₁.map (Sum.inl : Γ₁ → Γ)).rows + 1 =
            (q₂.map (Sum.inr : Γ₂ → Γ)).rows + 1), r.cast heq = r :=
          fun _ => Fin.ext rfl
        rw [htr, hs]
        simp only [hcast_r, h1, h2, Tile.map]
      rw [hwin] at hw
      rcases hw with ⟨_, _, ht, _⟩ | hsm | ⟨_, _, ht, _⟩
      · exfalso
        have htr := (option_map_disjoint (fun _ _ => Sum.inl_ne_inr)
          (congrArg Tile.topRight ht).symm).2
        have hbr := (option_map_disjoint (fun _ _ => Sum.inl_ne_inr)
          (congrArg Tile.bottomRight ht).symm).2
        have hR := window_right_isSome (p := q₂) ⟨hqr, by simp [q₂]; omega⟩ r (c := ⟨0, by omega⟩)
          (by simp [q₂]; omega)
        rcases hR with hR | hR
        · rw [htr] at hR; simp at hR
        · rw [hbr] at hR; simp at hR
      · rwa [hwin]
      · exfalso
        have htl := (option_map_disjoint (fun _ _ => Sum.inl_ne_inr)
          (congrArg Tile.topLeft ht)).1
        have hbl := (option_map_disjoint (fun _ _ => Sum.inl_ne_inr)
          (congrArg Tile.bottomLeft ht)).1
        have hL := window_left_isSome (p := q₁) ⟨hqr, hk_pos⟩ r (c := ⟨k, by omega⟩) hk_pos
        rcases hL with hL | hL
        · rw [htl] at hL; simp at hL
        · rw [hbl] at hL; simp at hL
    have hq₁_loc : q₁.IsLocal T₁.tiles :=
      sliceCols_isLocal_of_seam ⟨hqr, hqc⟩ hk_pos (by omega) Sum.inl T₁.tiles hq₁_slice
        (fun r c t hweq => by
          have hw := hqw r c; rw [hweq] at hw
          rcases hw with ⟨t₁, ht₁, hteq, _⟩ | hsm | ⟨_, _, hteq, _⟩
          · rwa [tile_map_injective Sum.inl_injective hteq]
          · exact (colSeam_ne_map_left (fun _ _ => Sum.inl_ne_inr) hsm).elim
          · exact (tile_map_disjoint (fun _ _ => Sum.inl_ne_inr) (by
              intro hall; rw [hall, Tile.map_allBorder] at hweq
              exact window_ne_allBorder_of_isNonempty ⟨hqr, hqc⟩ r c hweq) hteq).elim)
        (Or.inl rfl)
        (Or.inr fun r => ⟨Γ₂, Sum.inl, Sum.inr, T₂.tiles, hseam r,
          fun _ _ h => Option.map_injective Sum.inl_injective h⟩)
    have hq₂_loc : q₂.IsLocal T₂.tiles :=
      sliceCols_isLocal_of_seam ⟨hqr, hqc⟩ hk_lt le_rfl Sum.inr T₂.tiles hq₂_slice
        (fun r c t hweq => by
          have hw := hqw r c; rw [hweq] at hw
          rcases hw with ⟨_, _, hteq, _⟩ | hsm | ⟨t₂, ht₂, hteq, _⟩
          · exact (tile_map_disjoint (fun _ _ => Sum.inl_ne_inr.symm) (by
              intro hall; rw [hall, Tile.map_allBorder] at hweq
              exact window_ne_allBorder_of_isNonempty ⟨hqr, hqc⟩ r c hweq) hteq).elim
          · exact (colSeam_ne_map_right (fun _ _ => Sum.inl_ne_inr) hsm).elim
          · rwa [tile_map_injective Sum.inr_injective hteq])
        (Or.inr fun r => ⟨Γ₁, Sum.inl, Sum.inr, T₁.tiles, hseam r,
          fun _ _ h => Option.map_injective Sum.inr_injective h⟩)
        (Or.inl rfl)
    refine ⟨q₁.map T₁.proj, ⟨q₁, hq₁_loc, rfl⟩, q₂.map T₂.proj, ⟨q₂, hq₂_loc, rfl⟩, rfl, ?_⟩
    rw [← hq_eq]
    exact (map_colConcat (Sum.elim T₁.proj T₂.proj) (q₁.map Sum.inl) (q₂.map Sum.inr) rfl).trans
      (colConcat_congr (by rw [Picture.map_comp]; rfl) (by rw [Picture.map_comp]; rfl))
  · rintro ⟨_, ⟨q₁, hq₁w, rfl⟩, _, ⟨q₂, hq₂w, rfl⟩, hrows, rfl⟩
    simp only [map_rows] at hrows
    have hq₁ne : q₁.IsNonempty :=
      (isNonempty_map_iff T₁.proj q₁).1 ((isNonempty_colConcat_iff hrows).1 hp)
    have hq₂ne : q₂.IsNonempty :=
      ⟨hrows ▸ hq₁ne.1, by have := q₂.empty_iff; have := hq₁ne.1; omega⟩
    let q : Picture Γ := (q₁.map Sum.inl).colConcat (q₂.map Sum.inr) hrows
    have hq_rows : q.rows = q₁.rows := rfl
    have hq_cols : q.cols = q₁.cols + q₂.cols := rfl
    refine ⟨q, fun r c => ?_,
      (map_colConcat (Sum.elim T₁.proj T₂.proj) (q₁.map Sum.inl) (q₂.map Sum.inr) hrows).trans
        (colConcat_congr (by rw [Picture.map_comp]; rfl) (by rw [Picture.map_comp]; rfl))⟩
    by_cases hclt : c.val < q₁.cols
    · left
      refine ⟨q₁.window r ⟨c.val, by omega⟩, hq₁w _ _, ?_,
        window_right_isSome hq₁ne r (c := ⟨c.val, by omega⟩) hclt⟩
      exact (window_colConcat_left (q₁.map Sum.inl) (q₂.map Sum.inr) hrows r
        (c := ⟨c.val, by change c.val < q₁.cols + 1; omega⟩) hclt).trans
        (window_map Sum.inl q₁ r ⟨c.val, by omega⟩)
    · by_cases hceq : c.val = q₁.cols
      · right; left
        have hc_eq : c = ⟨q₁.cols, by omega⟩ := Fin.ext hceq
        rw [hc_eq]
        let r₁ : Fin (q₁.rows + 1) := r
        have hs := window_colConcat_seam (q₁.map (Sum.inl : Γ₁ → Γ))
          (q₂.map (Sum.inr : Γ₂ → Γ)) hrows r₁
        have h1 := window_map (Sum.inl : Γ₁ → Γ) q₁ r₁ ⟨q₁.cols, by omega⟩
        have h2 := window_map (Sum.inr : Γ₂ → Γ) q₂ (r₁.cast (by omega)) ⟨0, by omega⟩
        have heq_w : q.window r ⟨q₁.cols, by omega⟩ =
            ⟨(q₁.window r₁ ⟨q₁.cols, by omega⟩).topLeft.map Sum.inl,
             (q₂.window (r₁.cast (by omega)) ⟨0, by omega⟩).topRight.map Sum.inr,
             (q₁.window r₁ ⟨q₁.cols, by omega⟩).bottomLeft.map Sum.inl,
             (q₂.window (r₁.cast (by omega)) ⟨0, by omega⟩).bottomRight.map Sum.inr⟩ := by
          refine hs.trans (Tile.ext ?_ ?_ ?_ ?_)
          · dsimp only; exact congrArg Tile.topLeft h1
          · dsimp only; exact congrArg Tile.topRight h2
          · dsimp only; exact congrArg Tile.bottomLeft h1
          · dsimp only; exact congrArg Tile.bottomRight h2
        rw [heq_w]
        exact colSeam_of_window (Sum.inl : Γ₁ → Γ) (Sum.inr : Γ₂ → Γ)
          hq₁ne hq₂ne hrows r₁ (hq₁w _ _) (hq₂w _ _)
      · right; right
        have hclt' := c.isLt
        have hcle : c.val - q₁.cols < q₂.cols + 1 := by omega
        refine ⟨q₂.window (r.cast (by omega)) ⟨c.val - q₁.cols, hcle⟩, hq₂w _ _, ?_,
          window_left_isSome hq₂ne (r.cast (by omega))
            (c := ⟨c.val - q₁.cols, hcle⟩) (by dsimp; omega)⟩
        have h0 : q₁.cols + (c.val - q₁.cols) = c.val := by omega
        have h := window_colConcat_right (q₁.map (Sum.inl : Γ₁ → Γ))
          (q₂.map (Sum.inr : Γ₂ → Γ)) hrows r
          (c := ⟨c.val - q₁.cols, hcle⟩) (by dsimp; omega)
        have hc_eq : (⟨(q₁.map (Sum.inl : Γ₁ → Γ)).cols + (c.val - q₁.cols), by
          change q₁.cols + (c.val - q₁.cols) < q.cols + 1; omega⟩ : Fin (q.cols + 1)) = c :=
          Fin.ext (by simp only [map_cols]; exact h0)
        exact ((congrArg (q.window r) hc_eq.symm).trans h).trans
          (window_map (Sum.inr : Γ₂ → Γ) q₂ (r.cast (by omega)) ⟨c.val - q₁.cols, hcle⟩)

/-- Recognizable picture languages are closed under vertical (row) concatenation
`L₁ ⊖ L₂` [GiammarresiRestivo1997]. -/
theorem IsRecognizable.rowConcat {L₁ L₂ : Set (Picture α)}
    (h₁ : IsRecognizable L₁) (h₂ : IsRecognizable L₂) :
    IsRecognizable (rowConcatLang L₁ L₂) := by
  have hEq : rowConcatLang L₁ L₂ =
      Picture.transpose '' colConcatLang (Picture.transpose '' L₁) (Picture.transpose '' L₂) := by
    ext p
    constructor
    · rintro ⟨p₁, hp₁, p₂, hp₂, hcols, rfl⟩
      exact ⟨p₁.transpose.colConcat p₂.transpose hcols,
        ⟨p₁.transpose, ⟨p₁, hp₁, rfl⟩, p₂.transpose, ⟨p₂, hp₂, rfl⟩, hcols, rfl⟩,
        (colConcat_transpose p₁.transpose p₂.transpose hcols).trans
          (rowConcat_congr (transpose_transpose p₁) (transpose_transpose p₂))⟩
    · rintro ⟨_, ⟨_, ⟨p₁, hp₁, rfl⟩, _, ⟨p₂, hp₂, rfl⟩, hrows, rfl⟩, rfl⟩
      exact ⟨p₁, hp₁, p₂, hp₂, hrows,
        (colConcat_transpose p₁.transpose p₂.transpose hrows).trans
          (rowConcat_congr (transpose_transpose p₁) (transpose_transpose p₂))⟩
  rw [hEq]
  exact (h₁.transpose.colConcat h₂.transpose).transpose

/-! ### Closure of `REC` under positive horizontal and vertical closure -/

private theorem bool_tag_disjoint {γ : Type*} (b : Bool) (x y : γ) : (b, x) ≠ (!b, y) := by
  intro h; have := congrArg Prod.fst h; cases b <;> cases this

private theorem option_map_snd_cancel {γ : Type*} {b₁ b₂ : Bool} (o₁ o₂ : Option γ)
    (h : o₁.map (b₁, ·) = o₂.map (b₂, ·)) : o₁ = o₂ := by
  have h' := congrArg (Option.map Prod.snd) h
  simpa only [Option.map_map, Function.comp_def, Option.map_id'] using h'

/-- Recognizable picture languages are closed under positive horizontal (column) closure
`L⊘⁺` [GiammarresiRestivo1997]. -/
theorem IsRecognizable.colPlus {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (colPlus L) := by
  rcases hL with ⟨Γ₀, T, rfl⟩
  have := T.finite
  let Γ := Bool × Γ₀
  let SameBlock (t : Tile Γ) : Prop := ∃ b : Bool, ∃ t₀ ∈ T.tiles, t = t₀.map (b, ·)
  let SwitchSeam (t : Tile Γ) : Prop := ∃ b : Bool, ColSeam (b, ·) (!b, ·) T.tiles T.tiles t
  let Θ : Set (Tile Γ) := {t | SameBlock t ∨ SwitchSeam t}
  let T' : TilingSystem α Γ := { tiles := Θ, proj := fun x => T.proj x.2 }
  have hsame_mem {b₁ b₂ : Bool} {t₁ t₂ : Tile Γ₀} (ht₂ : t₂ ∈ T.tiles)
      (h : t₁.map (b₁, ·) = t₂.map (b₂, ·)) : t₁ ∈ T.tiles := by
    have hEq : t₁ = t₂ := Tile.ext
      (option_map_snd_cancel _ _ (congrArg Tile.topLeft h))
      (option_map_snd_cancel _ _ (congrArg Tile.topRight h))
      (option_map_snd_cancel _ _ (congrArg Tile.bottomLeft h))
      (option_map_snd_cancel _ _ (congrArg Tile.bottomRight h))
    rwa [hEq]
  have hnot_switch_map {b₀ : Bool} {t₀ : Tile Γ₀} : ¬ SwitchSeam (t₀.map (b₀, ·)) := by
    rintro ⟨b, hsm⟩
    cases b <;> cases b₀
    · exact colSeam_ne_map_left (bool_tag_disjoint false) hsm
    · exact colSeam_ne_map_right (bool_tag_disjoint false) hsm
    · exact colSeam_ne_map_right (bool_tag_disjoint true) hsm
    · exact colSeam_ne_map_left (bool_tag_disjoint true) hsm
  refine T'.isRecognizable.of_eq_on_isNonempty fun p hp => ?_
  constructor
  · rintro ⟨q, hqw, rfl⟩
    obtain ⟨hqr, hqc⟩ : q.IsNonempty := hp
    have hcol_const (r : Fin q.rows) (c : Fin q.cols) :
        (q.entry r c).1 = (q.entry ⟨0, hqr⟩ c).1 :=
      const_along_fin hqr (fun i => (q.entry i c).1) (fun i hi => by
        have htr : (q.window ⟨i + 1, by omega⟩ ⟨c.val, by omega⟩).topRight =
            some (q.entry ⟨i, by omega⟩ c) := q.bordered_interior ⟨i, by omega⟩ c
        have hbr : (q.window ⟨i + 1, by omega⟩ ⟨c.val, by omega⟩).bottomRight =
            some (q.entry ⟨i + 1, hi⟩ c) := q.bordered_interior ⟨i + 1, hi⟩ c
        rcases hqw ⟨i + 1, by omega⟩ ⟨c.val, by omega⟩ with
          ⟨b, _, _, ht⟩ | ⟨b, _, _, _, _, ht, _, _, _, _, _⟩
        · exact (tag_eq_of_option_map (b, ·) (fun _ => rfl)
            ((congrArg Tile.topRight ht).symm.trans htr)).trans
            (tag_eq_of_option_map (b, ·) (fun _ => rfl)
              ((congrArg Tile.bottomRight ht).symm.trans hbr)).symm
        · exact (tag_eq_of_option_map (!b, ·) (fun _ => rfl)
            ((congrArg Tile.topRight ht).symm.trans htr)).trans
            (tag_eq_of_option_map (!b, ·) (fun _ => rfl)
              ((congrArg Tile.bottomRight ht).symm.trans hbr)).symm) r
    let colTag (c : Fin q.cols) : Bool := (q.entry ⟨0, hqr⟩ c).1
    have hseam_at {c : ℕ} (hc1 : 0 < c) (hc2 : c < q.cols)
        (hflip : colTag ⟨c - 1, by omega⟩ = !colTag ⟨c, hc2⟩) (r : Fin (q.rows + 1)) :
        SwitchSeam (q.window r ⟨c, by omega⟩) := by
      rcases hqw r ⟨c, by omega⟩ with ⟨b, _, _, ht⟩ | hsm
      · exfalso
        have hcontra (i : ℕ) (hi : i < q.rows)
            (h1 : (q.entry ⟨i, hi⟩ ⟨c - 1, by omega⟩).1 = b)
            (h2 : (q.entry ⟨i, hi⟩ ⟨c, hc2⟩).1 = b) : False := by
          have hf : colTag ⟨c - 1, by omega⟩ = colTag ⟨c, hc2⟩ := by
            dsimp only [colTag]
            rw [← hcol_const ⟨i, hi⟩ ⟨c - 1, by omega⟩, ← hcol_const ⟨i, hi⟩ ⟨c, hc2⟩, h1, h2]
          rw [hflip] at hf
          cases hb : colTag ⟨c, hc2⟩ <;> simp [hb] at hf
        by_cases hr0 : r.val = 0
        · have hbl : (q.window r ⟨c, by omega⟩).bottomLeft =
              some (q.entry ⟨0, hqr⟩ ⟨c - 1, by omega⟩) := by
            simp only [window]; exact bordered_at (by dsimp; omega) (by dsimp; omega)
          have hbr : (q.window r ⟨c, by omega⟩).bottomRight =
              some (q.entry ⟨0, hqr⟩ ⟨c, hc2⟩) := by
            simp only [window]; exact bordered_at (by dsimp; omega) rfl
          exact hcontra 0 hqr
            (tag_eq_of_option_map (b, ·) (fun _ => rfl)
              ((congrArg Tile.bottomLeft ht).symm.trans hbl))
            (tag_eq_of_option_map (b, ·) (fun _ => rfl)
              ((congrArg Tile.bottomRight ht).symm.trans hbr))
        · have htl : (q.window r ⟨c, by omega⟩).topLeft =
              some (q.entry ⟨r.val - 1, by have := r.isLt; omega⟩ ⟨c - 1, by omega⟩) := by
            simp only [window]; exact bordered_at (by dsimp; omega) (by dsimp; omega)
          have htr : (q.window r ⟨c, by omega⟩).topRight =
              some (q.entry ⟨r.val - 1, by have := r.isLt; omega⟩ ⟨c, hc2⟩) := by
            simp only [window]; exact bordered_at (by dsimp; omega) rfl
          exact hcontra (r.val - 1) (by have := r.isLt; omega)
            (tag_eq_of_option_map (b, ·) (fun _ => rfl)
              ((congrArg Tile.topLeft ht).symm.trans htl))
            (tag_eq_of_option_map (b, ·) (fun _ => rfl)
              ((congrArg Tile.topRight ht).symm.trans htr))
      · exact hsm
    have hblock : ∀ a b (hab : a < b) (hb : b ≤ q.cols),
        (∀ c : Fin (b - a), colTag ⟨a + c.val, by omega⟩ = colTag ⟨a, by omega⟩) →
        (a = 0 ∨ ∃ ha_pos : 0 < a, colTag ⟨a - 1, by omega⟩ = !colTag ⟨a, by omega⟩) →
        (b = q.cols ∨ ∃ hb_lt : b < q.cols, colTag ⟨b - 1, by omega⟩ = !colTag ⟨b, hb_lt⟩) →
        (sliceCols q hqr a b hab hb).map (fun x => T.proj x.2) ∈ T.language := by
      intro a b hab hb hsame hleft hright
      let b₀ := colTag ⟨a, by omega⟩
      let q_sub : Picture Γ₀ := (sliceCols q hqr a b hab hb).map Prod.snd
      have hsub_eq : q_sub.map (b₀, ·) = sliceCols q hqr a b hab hb :=
        ext_nat rfl rfl fun r c hr hc => by
          have hr' : r < q.rows := hr
          have hc' : c < b - a := hc
          exact Prod.ext ((hcol_const ⟨r, hr'⟩ ⟨a + c, by omega⟩).trans (hsame ⟨c, hc'⟩)).symm rfl
      refine ⟨q_sub, sliceCols_isLocal_of_seam ⟨hqr, hqc⟩ hab hb (b₀, ·) T.tiles hsub_eq
        (fun r c t hweq => by
          have hw := hqw r c; rw [hweq] at hw
          rcases hw with ⟨_, _, ht₀, hteq⟩ | hsm
          · exact hsame_mem ht₀ hteq
          · exact (hnot_switch_map hsm).elim)
        (hleft.imp id fun ⟨ha_pos, haseam⟩ r => by
          obtain ⟨b', hsm⟩ := hseam_at ha_pos (by omega) haseam r
          exact ⟨Γ₀, (b', ·), (!b', ·), T.tiles, hsm, option_map_snd_cancel⟩)
        (hright.imp id fun ⟨hb_lt, hbseam⟩ r => by
          obtain ⟨b', hsm⟩ := hseam_at (by omega) hb_lt hbseam r
          exact ⟨Γ₀, (b', ·), (!b', ·), T.tiles, hsm, option_map_snd_cancel⟩),
        by rw [Picture.map_comp]; rfl⟩
    have hrun : ∀ m a (ha : a < q.cols), q.cols - a ≤ m →
        (a = 0 ∨ ∃ ha_pos : 0 < a, colTag ⟨a - 1, by omega⟩ = !colTag ⟨a, ha⟩) →
        ColPlus T.language ((sliceCols q hqr a q.cols ha le_rfl).map (fun x => T.proj x.2)) := by
      intro m
      induction m with
      | zero => intro a ha hm; omega
      | succ m ih =>
        intro a ha hm hleft
        by_cases hall : ∀ c : Fin (q.cols - a), colTag ⟨a + c.val, by omega⟩ = colTag ⟨a, ha⟩
        · exact ColPlus.single (hblock a q.cols ha le_rfl hall hleft (Or.inl rfl))
        · push Not at hall
          have hex : ∃ d, ∃ hd : a + d < q.cols, colTag ⟨a + d, hd⟩ ≠ colTag ⟨a, ha⟩ := by
            rcases hall with ⟨c, hc⟩; exact ⟨c.val, by omega, hc⟩
          classical
          let d := Nat.find hex
          obtain ⟨hd_lt, hd_ne⟩ := Nat.find_spec hex
          have hd_pos : 0 < d := by
            by_contra h0
            exact hd_ne (by rw [show (⟨a + d, hd_lt⟩ : Fin q.cols) = ⟨a, ha⟩ from
              Fin.ext (by dsimp only; omega)])
          have hsame : ∀ c : Fin (a + d - a), colTag ⟨a + c.val, by omega⟩ = colTag ⟨a, ha⟩ := by
            intro c; by_contra hne
            exact Nat.find_min hex (by omega : c.val < d) ⟨by omega, hne⟩
          have hflip : colTag ⟨a + d - 1, by omega⟩ = !colTag ⟨a + d, hd_lt⟩ := by
            have hprev : colTag ⟨a + d - 1, by omega⟩ = colTag ⟨a, ha⟩ := by
              have := hsame ⟨d - 1, by omega⟩
              rwa [show (⟨a + (d - 1), by omega⟩ : Fin q.cols) = ⟨a + d - 1, by omega⟩ from
                Fin.ext (by dsimp only; omega)] at this
            rw [hprev]
            have hne' : colTag ⟨a + d, hd_lt⟩ ≠ colTag ⟨a, ha⟩ := hd_ne
            cases h1 : colTag ⟨a + d, hd_lt⟩ <;> cases h2 : colTag ⟨a, ha⟩ <;> simp_all
          have hfirst := hblock a (a + d) (by omega) (by omega) hsame hleft (Or.inr ⟨hd_lt, hflip⟩)
          have hrest := ih (a + d) hd_lt (by omega) (Or.inr ⟨by omega, hflip⟩)
          have hcat :
              ((sliceCols q hqr a (a + d) (by omega) (by omega)).map
                (fun x => T.proj x.2)).colConcat
              ((sliceCols q hqr (a + d) q.cols hd_lt le_rfl).map (fun x => T.proj x.2)) rfl =
              (sliceCols q hqr a q.cols ha le_rfl).map (fun x => T.proj x.2) :=
            (map_colConcat (fun x : Γ => T.proj x.2)
              (sliceCols q hqr a (a + d) (by omega) (by omega))
              (sliceCols q hqr (a + d) q.cols hd_lt le_rfl) rfl).symm.trans
              (congrArg (Picture.map (fun x : Γ => T.proj x.2))
                (colConcat_sliceCols q hqr (by omega) hd_lt le_rfl))
          rw [← hcat]; exact ColPlus.cons hfirst hrest rfl
    simpa [Picture.colPlus, sliceCols_zero_cols q ⟨hqr, hqc⟩] using
      hrun q.cols 0 hqc le_rfl (Or.inl rfl)
  · intro hmem
    have hbuild : ∀ x, ColPlus T.language x → x.IsNonempty → ∀ b₀ : Bool,
        ∃ (q : Picture Γ) (hqne : q.IsNonempty), q.IsLocal Θ ∧
          q.map (fun z => T.proj z.2) = x ∧ ∀ r : Fin q.rows, (q.entry r ⟨0, hqne.2⟩).1 = b₀ := by
      intro x hx
      induction hx with
      | single hp' =>
        intro hxne b₀
        rcases hp' with ⟨q₀, hq₀w, rfl⟩
        exact ⟨q₀.map (b₀, ·), hxne,
          fun r c => Or.inl ⟨b₀, q₀.window r c, hq₀w r c, window_map _ _ _ _⟩,
          by rw [Picture.map_comp]; rfl, fun _ => rfl⟩
      | @cons p₁ p₂ hp₁ _ hrows ih =>
        intro hxne b₀
        have hp₁ne : p₁.IsNonempty := (isNonempty_colConcat_iff hrows).1 hxne
        have hp₂ne : p₂.IsNonempty :=
          ⟨hrows ▸ hp₁ne.1, by have := p₂.empty_iff; have := hp₁ne.1; omega⟩
        rcases hp₁ with ⟨q₁, hq₁w, rfl⟩
        have hq₁ne : q₁.IsNonempty := (isNonempty_map_iff T.proj q₁).1 hp₁ne
        obtain ⟨q₂, hq₂ne, hq₂w, hq₂p, hq₂col0⟩ := ih hp₂ne (!b₀)
        have hrows' : q₁.rows = q₂.rows := hrows.trans (congrArg Picture.rows hq₂p).symm
        let q : Picture Γ := (q₁.map (b₀, ·)).colConcat q₂ hrows'
        have hq_rows : q.rows = q₁.rows := rfl
        have hq_cols : q.cols = q₁.cols + q₂.cols := rfl
        have hqne : q.IsNonempty := isNonempty_colConcat hrows' hq₁ne
        refine ⟨q, hqne, fun r c => ?_,
          (map_colConcat (fun z => T.proj z.2) (q₁.map (b₀, ·)) q₂ hrows').trans
            (colConcat_congr (by rw [Picture.map_comp]; rfl) hq₂p),
          fun r => by
            change ((if hc : 0 < q₁.cols then (b₀, q₁.entry r ⟨0, hc⟩)
              else q₂.entry (r.cast hrows') ⟨0 - q₁.cols, by have := hq₂ne.2; omega⟩)).1 = b₀
            simp [hq₁ne.2]⟩
        by_cases hclt : c.val < q₁.cols
        · left
          exact ⟨b₀, q₁.window r ⟨c.val, by omega⟩, hq₁w _ _,
            (window_colConcat_left (q₁.map (b₀, ·)) q₂ hrows' r
              (c := ⟨c.val, by change c.val < q₁.cols + 1; omega⟩) hclt).trans
              (window_map (b₀, ·) q₁ r ⟨c.val, by omega⟩)⟩
        · by_cases hceq : c.val = q₁.cols
          · right
            have hc_eq : c = ⟨q₁.cols, by omega⟩ := Fin.ext hceq
            rw [hc_eq]
            let r₂ : Fin (q₂.rows + 1) := r.cast (by omega)
            rcases hq₂w r₂ ⟨0, by omega⟩ with ⟨b', t₀, ht₀, ht⟩ | ⟨_, hsm⟩
            · have hb'_eq : b' = !b₀ := by
                have hrlt := r.isLt
                by_cases hr0 : r.val = 0
                · have hbr : (q₂.window r₂ ⟨0, by omega⟩).bottomRight =
                      some (q₂.entry ⟨0, hq₂ne.1⟩ ⟨0, hq₂ne.2⟩) := by
                    simp only [window]
                    exact bordered_at (by dsimp only [r₂, Fin.val_cast]; omega) rfl
                  exact (tag_eq_of_option_map (b', ·) (fun _ => rfl)
                    ((congrArg Tile.bottomRight ht).symm.trans hbr)).symm.trans
                    (hq₂col0 ⟨0, hq₂ne.1⟩)
                · have htr : (q₂.window r₂ ⟨0, by omega⟩).topRight =
                      some (q₂.entry ⟨r.val - 1, by omega⟩ ⟨0, hq₂ne.2⟩) := by
                    simp only [window]
                    exact bordered_at (by dsimp only [r₂, Fin.val_cast]; omega) rfl
                  exact (tag_eq_of_option_map (b', ·) (fun _ => rfl)
                    ((congrArg Tile.topRight ht).symm.trans htr)).symm.trans
                    (hq₂col0 ⟨r.val - 1, by omega⟩)
              subst hb'_eq
              let q₂' : Picture Γ₀ := q₂.map Prod.snd
              have hq₂'_rows : q₂'.rows = q₂.rows := rfl
              have hq₂'_win : q₂'.window r₂ ⟨0, by omega⟩ =
                  (q₂.window r₂ ⟨0, by omega⟩).map Prod.snd :=
                window_map Prod.snd q₂ r₂ ⟨0, by omega⟩
              have htr' : (q₂.window r₂ ⟨0, by omega⟩).topRight =
                  (q₂'.window r₂ ⟨0, by omega⟩).topRight.map (!b₀, ·) := by
                rw [hq₂'_win, Tile.map, congrArg Tile.topRight ht, Tile.map,
                  Option.map_map, Option.map_map]; rfl
              have hbr' : (q₂.window r₂ ⟨0, by omega⟩).bottomRight =
                  (q₂'.window r₂ ⟨0, by omega⟩).bottomRight.map (!b₀, ·) := by
                rw [hq₂'_win, Tile.map, congrArg Tile.bottomRight ht, Tile.map,
                  Option.map_map, Option.map_map]; rfl
              have hwin' : q₂'.window r₂ ⟨0, by omega⟩ = t₀ := by
                refine Tile.ext ?_ ?_ ?_ ?_
                · have htl0 := (congrArg Tile.topLeft ht).symm.trans
                    (q₂.bordered_left ⟨r₂.val, by omega⟩)
                  have hq2'l : (q₂'.window r₂ ⟨0, by omega⟩).topLeft = none :=
                    q₂'.bordered_left ⟨r₂.val, by omega⟩
                  rw [hq2'l]
                  cases h : t₀.topLeft <;> simp [Tile.map, h] at htl0 ⊢
                · exact option_map_snd_cancel _ _ (htr'.symm.trans (congrArg Tile.topRight ht))
                · have hbl0 := (congrArg Tile.bottomLeft ht).symm.trans
                    (q₂.bordered_left ⟨r₂.val + 1, by omega⟩)
                  have hq2'l : (q₂'.window r₂ ⟨0, by omega⟩).bottomLeft = none :=
                    q₂'.bordered_left ⟨r₂.val + 1, by omega⟩
                  rw [hq2'l]
                  cases h : t₀.bottomLeft <;> simp [Tile.map, h] at hbl0 ⊢
                · exact option_map_snd_cancel _ _ (hbr'.symm.trans (congrArg Tile.bottomRight ht))
              have hs := window_colConcat_seam (q₁.map (b₀, ·)) q₂ hrows' r
              have h1 : (q₁.map (b₀, ·)).window r ⟨(q₁.map (b₀, ·)).cols, by omega⟩ =
                  (q₁.window r ⟨q₁.cols, by omega⟩).map (b₀, ·) := window_map (b₀, ·) q₁ _ _
              change SwitchSeam (((q₁.map (b₀, ·)).colConcat q₂ hrows').window r
                ⟨(q₁.map (b₀, ·)).cols, by change q₁.cols < q₁.cols + q₂.cols + 1; omega⟩)
              rw [hs, h1]
              change SwitchSeam ⟨((q₁.window r ⟨q₁.cols, by omega⟩).map (b₀, ·)).topLeft,
                (q₂.window r₂ ⟨0, by omega⟩).topRight,
                ((q₁.window r ⟨q₁.cols, by omega⟩).map (b₀, ·)).bottomLeft,
                (q₂.window r₂ ⟨0, by omega⟩).bottomRight⟩
              rw [htr', hbr']
              exact ⟨b₀, colSeam_of_window (b₀, ·) (!b₀, ·) hq₁ne hq₂ne hrows' r
                (hq₁w _ _) (hwin' ▸ ht₀)⟩
            · exact (colSeam_ne_left_border hsm (q₂.bordered_left ⟨r₂.val, by omega⟩)
                (q₂.bordered_left ⟨r₂.val + 1, by omega⟩)).elim
          · have hclt' := c.isLt
            have hcle : c.val - q₁.cols < q₂.cols + 1 := by omega
            have h := window_colConcat_right (q₁.map (b₀, ·)) q₂ hrows' r
              (c := ⟨c.val - q₁.cols, hcle⟩) (by dsimp; omega)
            have hc_eq : (⟨(q₁.map (b₀, ·)).cols + (c.val - q₁.cols), by
              change q₁.cols + (c.val - q₁.cols) < q.cols + 1; omega⟩ : Fin (q.cols + 1)) = c :=
              Fin.ext (by simp only [map_cols]; omega)
            rw [← hc_eq, h]; exact hq₂w _ _
    obtain ⟨q, _, hq, hqmap, _⟩ := hbuild p hmem hp false
    exact ⟨q, hq, hqmap⟩

/-- Recognizable picture languages are closed under positive vertical (row) closure
`L⊖⁺` [GiammarresiRestivo1997]. -/
theorem IsRecognizable.rowPlus {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (Picture.rowPlus L) := by
  have hmem : ∀ p, RowPlus L p ↔ ColPlus (Picture.transpose '' L) p.transpose := by
    intro p
    constructor
    · intro hp
      induction hp with
      | single h => exact ColPlus.single ⟨_, h, rfl⟩
      | @cons p₁ q₁ hp _ hcols ih =>
        rw [rowConcat_transpose]
        exact ColPlus.cons (Set.mem_image_of_mem Picture.transpose hp) ih hcols
    · intro hp
      have h : ∀ q, ColPlus (Picture.transpose '' L) q → RowPlus L q.transpose := by
        intro q hq
        induction hq with
        | single h =>
          rcases h with ⟨x, hx, rfl⟩
          rw [transpose_transpose]
          exact RowPlus.single hx
        | cons h _ hrows ih =>
          rcases h with ⟨x, hx, rfl⟩
          rw [colConcat_transpose]
          exact rowConcat_congr (transpose_transpose x) rfl ▸ RowPlus.cons hx ih hrows
      simpa [transpose_transpose] using h p.transpose hp
  have hEq : Picture.rowPlus L = Picture.transpose '' Picture.colPlus (Picture.transpose '' L) := by
    ext p
    constructor
    · intro hp; exact ⟨p.transpose, (hmem p).1 hp, transpose_transpose p⟩
    · rintro ⟨q, hq, rfl⟩
      exact (hmem q.transpose).2 (by rw [transpose_transpose]; exact hq)
  rw [hEq]
  exact hL.transpose.colPlus.transpose

end Cslib.Picture
