/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Picture.Closure
public import CslibFrontier.Computability.WangTile.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Bordered Wang Systems and Finite Picture Recognition

This module bridges finite two-dimensional picture recognition (`Cslib.Picture.IsRecognizable`)
with `Cslib.WangTile` and `Cslib.WangTile.Rectangle` while keeping finite bordered recognition
cleanly separate from global plane tiling (`Cslib.WangTile.TilesPlane`)
[Giammarresi and Restivo][GiammarresiRestivo1997].

## Coordinate and boundary comparison with `Computability/WangTile`

* `Cslib.WangTile.Rectangle τ w h` indexes cells by `(i : Fin w, j : Fin h)` from the southwest
  corner with no boundary constraints and allows zero dimensions (`w = 0` or `h = 0` is vacuously
  inhabited even for `τ = []`). In `Picture/Basic`, `WangTile.rectangleEquivLocalPicture` embeds
  unbordered `WangTile.Rectangle`s into local pictures over `WangTile`.
* A `Cslib.WangSystem α` equips a finite list of labelled `Cslib.WangTile`s with four directional
  border colours `(borderTop, borderBottom, borderLeft, borderRight)`. A `WangSystem.Tiling` of a
  picture `p` is a matching grid in `WangTile.Rectangle` orientation (carrying a direct forgetful
  map `WangSystem.Tiling.toRectangle`) whose outer edges match the four border colours and whose
  labels agree with `p` under the vertical reversal `r ↦ r.rev`.
* Because a Wang tiling assigns tiles to cells of a nonempty rectangle (`Σ⁺⁺`), `W.language` never
  contains `Picture.empty α` (`empty_not_mem_language`). Since `Picture.IsRecognizable` operates on
  `Σ^{**} = Σ^{++} ∪ {Λ}` and membership of `Picture.empty α` can be toggled freely
  (`Picture.IsRecognizable.of_eq_on_isNonempty`), a picture language `L` is recognizable if and only
  if some bordered Wang system matches `L` on all nonempty pictures
  (`Picture.isRecognizable_iff_exists_wangSystem`), with exact language equality `W.language = L`
  whenever `L ⊆ Picture.nonemptyUniv α`
  (`Picture.isRecognizable_iff_exists_wangSystem_of_subset_nonemptyUniv`).
* Distinct opposing border colours are mathematically necessary: if `borderLeft = borderRight`
  (resp. `borderTop = borderBottom`), the accepted language is closed under self-concatenation
  (`colConcat_self_mem_of_borderLeft_eq_borderRight`), so even `{Picture.single ()}` cannot be
  recognized.
* Finite bordered recognition is independent of global plane tileability: there exist Wang systems
  whose finite picture language is nonempty while their underlying palette does not tile the plane,
  and Wang systems whose palette tiles the plane while their finite picture language is empty.

## Main definitions

* `Cslib.LabeledWangTile`: a `Cslib.WangTile` paired with an alphabet symbol `label : α`.
* `Cslib.WangSystem`: a finite list of labelled Wang tiles and four directional border colours.
* `Cslib.WangSystem.Tiling`: a bordered finite matching tiling of a picture `p`, with
  `WangSystem.Tiling.toRectangle` projecting to `Cslib.WangTile.Rectangle`.
* `Cslib.WangSystem.language`: the nonempty pictures admitting a bordered `WangSystem.Tiling`.

## Main results

* `Cslib.Picture.isRecognizable_iff_exists_wangSystem`,
  `Cslib.Picture.isRecognizable_iff_exists_wangSystem_of_subset_nonemptyUniv`: exact equivalence
  between `2 × 2` tiling systems (`REC`) and finite bordered Wang systems.
* `Cslib.WangSystem.colConcat_self_mem_of_borderLeft_eq_borderRight`,
  `Cslib.WangSystem.rowConcat_self_mem_of_borderTop_eq_borderBottom`: single-colour horizontal
  or vertical borders force self-concatenation closure.
* `Cslib.WangSystem.exists_language_nonempty_not_tilesPlane`,
  `Cslib.WangSystem.exists_tilesPlane_language_empty`: separation between finite bordered picture
  recognition and `Cslib.WangTile.TilesPlane`.

## References

* [D. Giammarresi and A. Restivo, *Two-Dimensional Languages*][GiammarresiRestivo1997]
-/

public section

universe u

namespace Cslib

/-- A `Cslib.WangTile` carrying an output symbol from an alphabet `α`. -/
structure LabeledWangTile (α : Type u) where
  /-- The underlying four-edge Wang tile. -/
  tile : WangTile
  /-- The alphabet symbol projected from this tile. -/
  label : α
  deriving DecidableEq

/-- A finite bordered Wang system over alphabet `α`: a finite list of labelled Wang tiles together
with required colours on the four outer borders of a finite rectangle [GiammarresiRestivo1997]. -/
structure WangSystem (α : Type u) where
  /-- The finite palette of labelled Wang tiles. -/
  tiles : List (LabeledWangTile α)
  /-- Required top-edge colour along the top row of the rectangle. -/
  borderTop : ℕ
  /-- Required bottom-edge colour along the bottom row of the rectangle. -/
  borderBottom : ℕ
  /-- Required left-edge colour along the leftmost column of the rectangle. -/
  borderLeft : ℕ
  /-- Required right-edge colour along the rightmost column of the rectangle. -/
  borderRight : ℕ

namespace WangSystem

variable {α : Type u}

/-- The unlabelled `WangTile` palette underlying a `WangSystem`. -/
@[expose] def palette (W : WangSystem α) : List WangTile :=
  W.tiles.map LabeledWangTile.tile

/-- A bordered finite matching tiling of a picture `p` by a Wang system `W`. Coordinates follow
`Cslib.WangTile.Rectangle` (`i : Fin p.cols` west-to-east, `j : Fin p.rows` south-to-north), so
picture row `r` corresponds to vertical index `r.rev`. -/
structure Tiling (W : WangSystem α) (p : Picture α) where
  /-- The labelled Wang tile at column `i` (left to right) and height `j` (bottom to top). -/
  grid : Fin p.cols → Fin p.rows → LabeledWangTile α
  /-- Every tile belongs to `W.tiles`. -/
  mem : ∀ i j, grid i j ∈ W.tiles
  /-- Horizontally adjacent tiles match along their shared vertical edge. -/
  horizontal : ∀ (i : Fin p.cols) (j : Fin p.rows) (hi : i.val + 1 < p.cols),
    (grid i j).tile.right = (grid ⟨i.val + 1, hi⟩ j).tile.left
  /-- Vertically adjacent tiles match along their shared horizontal edge. -/
  vertical : ∀ (i : Fin p.cols) (j : Fin p.rows) (hj : j.val + 1 < p.rows),
    (grid i j).tile.top = (grid i ⟨j.val + 1, hj⟩).tile.bottom
  /-- The top row (`j = p.rows - 1`) matches `W.borderTop`. -/
  top_border : ∀ (i : Fin p.cols) (hr : 0 < p.rows),
    (grid i ⟨p.rows - 1, by omega⟩).tile.top = W.borderTop
  /-- The bottom row (`j = 0`) matches `W.borderBottom`. -/
  bottom_border : ∀ (i : Fin p.cols) (hr : 0 < p.rows),
    (grid i ⟨0, hr⟩).tile.bottom = W.borderBottom
  /-- The leftmost column (`i = 0`) matches `W.borderLeft`. -/
  left_border : ∀ (j : Fin p.rows) (hc : 0 < p.cols),
    (grid ⟨0, hc⟩ j).tile.left = W.borderLeft
  /-- The rightmost column (`i = p.cols - 1`) matches `W.borderRight`. -/
  right_border : ∀ (j : Fin p.rows) (hc : 0 < p.cols),
    (grid ⟨p.cols - 1, by omega⟩ j).tile.right = W.borderRight
  /-- Labels match the picture `p` under the south-to-north / top-to-bottom reversal `r ↦ r.rev`. -/
  label_eq : ∀ (r : Fin p.rows) (c : Fin p.cols), (grid c r.rev).label = p.entry r c

/-- Forgetting labels and border conditions yields an unbordered `Cslib.WangTile.Rectangle`. -/
@[expose] def Tiling.toRectangle {W : WangSystem α} {p : Picture α} (t : W.Tiling p) :
    WangTile.Rectangle W.palette p.cols p.rows where
  tile i j := (t.grid i j).tile
  mem i j := List.mem_map_of_mem (t.mem i j)
  horizontal := t.horizontal
  vertical := t.vertical

/-- The picture language recognized by a bordered Wang system `W`: the nonempty finite pictures
admitting a bordered matching tiling [GiammarresiRestivo1997]. -/
@[expose] def language (W : WangSystem α) : Set (Picture α) :=
  {p | p.IsNonempty ∧ Nonempty (W.Tiling p)}

theorem language_subset_nonemptyUniv (W : WangSystem α) :
    W.language ⊆ Picture.nonemptyUniv α :=
  fun _ hp => hp.1

theorem empty_not_mem_language (W : WangSystem α) : Picture.empty α ∉ W.language :=
  fun h => Picture.not_isNonempty_empty h.1

/-! ### Direction 1: every Wang system language is recognizable (`REC`) -/

private def Tiling.ofPictureMap {γ : Type*} {W : WangSystem α} {q : Picture γ} {f : γ → α}
    (grid : Fin q.cols → Fin q.rows → LabeledWangTile α)
    (mem : ∀ i j, grid i j ∈ W.tiles)
    (horizontal : ∀ (i : Fin q.cols) (j : Fin q.rows) (hi : i.val + 1 < q.cols),
      (grid i j).tile.right = (grid ⟨i.val + 1, hi⟩ j).tile.left)
    (vertical : ∀ (i : Fin q.cols) (j : Fin q.rows) (hj : j.val + 1 < q.rows),
      (grid i j).tile.top = (grid i ⟨j.val + 1, hj⟩).tile.bottom)
    (top_border : ∀ (i : Fin q.cols) (hr : 0 < q.rows),
      (grid i ⟨q.rows - 1, by omega⟩).tile.top = W.borderTop)
    (bottom_border : ∀ (i : Fin q.cols) (hr : 0 < q.rows),
      (grid i ⟨0, hr⟩).tile.bottom = W.borderBottom)
    (left_border : ∀ (j : Fin q.rows) (hc : 0 < q.cols),
      (grid ⟨0, hc⟩ j).tile.left = W.borderLeft)
    (right_border : ∀ (j : Fin q.rows) (hc : 0 < q.cols),
      (grid ⟨q.cols - 1, by omega⟩ j).tile.right = W.borderRight)
    (label_eq : ∀ (r : Fin q.rows) (c : Fin q.cols), (grid c r.rev).label = f (q.entry r c)) :
    W.Tiling (q.map f) :=
  ⟨grid, mem, horizontal, vertical, top_border, bottom_border, left_border, right_border, label_eq⟩

private def horizMatch (W : WangSystem α) :
    Option (Fin W.tiles.length) → Option (Fin W.tiles.length) → Prop
  | some a, some b => W.tiles[a].tile.right = W.tiles[b].tile.left
  | none, some b => W.tiles[b].tile.left = W.borderLeft
  | some a, none => W.tiles[a].tile.right = W.borderRight
  | none, none => True

private def vertMatch (W : WangSystem α) :
    Option (Fin W.tiles.length) → Option (Fin W.tiles.length) → Prop
  | some a, some b => W.tiles[a].tile.bottom = W.tiles[b].tile.top
  | none, some b => W.tiles[b].tile.top = W.borderTop
  | some a, none => W.tiles[a].tile.bottom = W.borderBottom
  | none, none => True

/-- Every language recognized by a finite bordered Wang system is recognizable by a `2 × 2`
tiling system [GiammarresiRestivo1997]. -/
theorem isRecognizable_language (W : WangSystem α) : Picture.IsRecognizable W.language := by
  let Γ := Fin W.tiles.length
  let Θ : Set (Picture.Tile Γ) :=
    {t | horizMatch W t.topLeft t.topRight ∧ horizMatch W t.bottomLeft t.bottomRight ∧
      vertMatch W t.topLeft t.bottomLeft ∧ vertMatch W t.topRight t.bottomRight}
  let T : Picture.TilingSystem α Γ := { tiles := Θ, proj := fun i => W.tiles[i].label }
  refine T.isRecognizable.of_eq_on_isNonempty fun p hp => ?_
  constructor
  · rintro ⟨q, hqw, rfl⟩
    obtain ⟨hqr, hqc⟩ : q.IsNonempty := hp
    refine ⟨⟨hqr, hqc⟩, ⟨Tiling.ofPictureMap
      (fun i j => W.tiles[q.entry j.rev i])
      (fun _ _ => List.getElem_mem _)
      (fun i j hi => by
        have hw := (hqw ⟨j.rev.val, by omega⟩ ⟨i.val + 1, by omega⟩).2.1
        have hbl : (q.window ⟨j.rev.val, by omega⟩ ⟨i.val + 1, by omega⟩).bottomLeft =
            some (q.entry j.rev i) := q.bordered_interior j.rev i
        have hbr : (q.window ⟨j.rev.val, by omega⟩ ⟨i.val + 1, by omega⟩).bottomRight =
            some (q.entry j.rev ⟨i.val + 1, hi⟩) := q.bordered_interior j.rev ⟨i.val + 1, hi⟩
        rw [hbl, hbr] at hw; exact hw)
      (fun i j hj => by
        let r : Fin q.rows := ⟨q.rows - 1 - (j.val + 1), by omega⟩
        have hr1 : r.val + 1 < q.rows := by dsimp only [r]; omega
        have hrev_j : j.rev = ⟨r.val + 1, hr1⟩ := by ext; simp only [r, Fin.val_rev]; omega
        have hrev_j1 : (⟨j.val + 1, hj⟩ : Fin q.rows).rev = r := by
          ext; simp only [r, Fin.val_rev]; omega
        have hw := (hqw ⟨r.val + 1, by omega⟩ ⟨i.val, by omega⟩).2.2.2
        have htr : (q.window ⟨r.val + 1, by omega⟩ ⟨i.val, by omega⟩).topRight =
            some (q.entry r i) := q.bordered_interior r i
        have hbr : (q.window ⟨r.val + 1, by omega⟩ ⟨i.val, by omega⟩).bottomRight =
            some (q.entry ⟨r.val + 1, hr1⟩ i) := q.bordered_interior ⟨r.val + 1, hr1⟩ i
        rw [htr, hbr] at hw
        simp only [hrev_j, hrev_j1]; exact hw.symm)
      (fun i hr => by
        have hw := (hqw ⟨0, by omega⟩ ⟨i.val, by omega⟩).2.2.2
        have htr : (q.window ⟨0, by omega⟩ ⟨i.val, by omega⟩).topRight = none :=
          q.bordered_top ⟨i.val + 1, by omega⟩
        have hbr : (q.window ⟨0, by omega⟩ ⟨i.val, by omega⟩).bottomRight =
            some (q.entry ⟨0, hr⟩ i) := q.bordered_interior ⟨0, hr⟩ i
        rw [htr, hbr] at hw
        have hrev : (⟨q.rows - 1, by omega⟩ : Fin q.rows).rev = ⟨0, hr⟩ := by
          ext; simp only [Fin.val_rev]; omega
        simp only [hrev]; exact hw)
      (fun i hr => by
        have hw := (hqw ⟨q.rows, by omega⟩ ⟨i.val, by omega⟩).2.2.2
        have htr : (q.window ⟨q.rows, by omega⟩ ⟨i.val, by omega⟩).topRight =
            some (q.entry ⟨q.rows - 1, by omega⟩ i) :=
          Picture.bordered_at (by dsimp; omega) rfl
        have hbr : (q.window ⟨q.rows, by omega⟩ ⟨i.val, by omega⟩).bottomRight = none :=
          q.bordered_bottom ⟨i.val + 1, by omega⟩
        rw [htr, hbr] at hw
        have hrev : (⟨0, hr⟩ : Fin q.rows).rev = ⟨q.rows - 1, by omega⟩ := by
          ext; simp only [Fin.val_rev]
        simp only [hrev]; exact hw)
      (fun j hc => by
        have hw := (hqw ⟨j.rev.val, by omega⟩ ⟨0, by omega⟩).2.1
        have hbl : (q.window ⟨j.rev.val, by omega⟩ ⟨0, by omega⟩).bottomLeft = none :=
          q.bordered_left ⟨j.rev.val + 1, by omega⟩
        have hbr : (q.window ⟨j.rev.val, by omega⟩ ⟨0, by omega⟩).bottomRight =
            some (q.entry j.rev ⟨0, hc⟩) := q.bordered_interior j.rev ⟨0, hc⟩
        rw [hbl, hbr] at hw; exact hw)
      (fun j hc => by
        have hw := (hqw ⟨j.rev.val, by omega⟩ ⟨q.cols, by omega⟩).2.1
        have hbl : (q.window ⟨j.rev.val, by omega⟩ ⟨q.cols, by omega⟩).bottomLeft =
            some (q.entry j.rev ⟨q.cols - 1, by omega⟩) := by
          simp only [Picture.window]
          exact Picture.bordered_at rfl (by dsimp; omega)
        have hbr : (q.window ⟨j.rev.val, by omega⟩ ⟨q.cols, by omega⟩).bottomRight = none :=
          q.bordered_right ⟨j.rev.val + 1, by omega⟩
        rw [hbl, hbr] at hw; exact hw)
      (fun r c => by simp only [Fin.rev_rev, T])⟩⟩
  · rintro ⟨⟨hpr, hpc⟩, ⟨t⟩⟩
    have hex (r : Fin p.rows) (c : Fin p.cols) : ∃ i : Γ, W.tiles[i] = t.grid c r.rev := by
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (t.mem c r.rev)
      exact ⟨⟨i, hi⟩, heq⟩
    choose f hf using hex
    let q : Picture Γ := ⟨p.rows, p.cols, p.empty_iff, f⟩
    have hq_rows : q.rows = p.rows := rfl
    have hq_cols : q.cols = p.cols := rfl
    have hhm (r : Fin (p.rows + 2)) (c : Fin (p.cols + 1)) :
        horizMatch W (q.bordered r ⟨c.val, Nat.lt_succ_of_lt c.isLt⟩)
          (q.bordered r ⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩) := by
      have hclt := c.isLt
      by_cases hr : 0 < r.val ∧ r.val ≤ p.rows
      · by_cases hc1 : 0 < c.val ∧ c.val ≤ p.cols
        · by_cases hc2 : c.val + 1 ≤ p.cols
          · rw [Picture.bordered_of_mem q hr.1 hr.2 hc1.1 hc1.2,
              Picture.bordered_of_mem q hr.1 hr.2 (by dsimp; omega) hc2]
            simp only [horizMatch, q, hf]
            have h := t.horizontal ⟨c.val - 1, by omega⟩ (⟨r.val - 1, by omega⟩ : Fin p.rows).rev
              (by dsimp only; omega)
            have hidx : (⟨c.val - 1 + 1, by omega⟩ : Fin p.cols) = ⟨c.val, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            simpa [hidx] using h
          · have hnone : q.bordered r ⟨c.val + 1, by omega⟩ = none :=
              Picture.bordered_eq_none_iff.2 (fun hh => hc2 hh.2.2.2)
            rw [Picture.bordered_of_mem q hr.1 hr.2 hc1.1 hc1.2, hnone]
            simp only [horizMatch, q, hf]
            have h := t.right_border (⟨r.val - 1, by omega⟩ : Fin p.rows).rev hpc
            have hidx : (⟨c.val - 1, by omega⟩ : Fin p.cols) = ⟨p.cols - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            simpa [hidx] using h
        · have hnone1 : q.bordered r ⟨c.val, by omega⟩ = none :=
            Picture.bordered_eq_none_iff.2 (fun hh => hc1 ⟨hh.2.2.1, hh.2.2.2⟩)
          by_cases hc2 : c.val + 1 ≤ p.cols
          · rw [hnone1, Picture.bordered_of_mem q hr.1 hr.2 (by dsimp; omega) hc2]
            simp only [horizMatch, q, hf]
            have h := t.left_border (⟨r.val - 1, by omega⟩ : Fin p.rows).rev hpc
            have hidx : (⟨c.val + 1 - 1, by omega⟩ : Fin p.cols) = ⟨0, hpc⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx]; exact h
          · have hnone2 : q.bordered r ⟨c.val + 1, by omega⟩ = none :=
              Picture.bordered_eq_none_iff.2 (fun hh => hc2 hh.2.2.2)
            rw [hnone1, hnone2]; trivial
      · have hnone1 : q.bordered r ⟨c.val, by omega⟩ = none :=
          Picture.bordered_eq_none_iff.2 (fun hh => hr ⟨hh.1, hh.2.1⟩)
        have hnone2 : q.bordered r ⟨c.val + 1, by omega⟩ = none :=
          Picture.bordered_eq_none_iff.2 (fun hh => hr ⟨hh.1, hh.2.1⟩)
        rw [hnone1, hnone2]; trivial
    have hvm (r : Fin (p.rows + 1)) (c : Fin (p.cols + 2)) :
        vertMatch W (q.bordered ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ c)
          (q.bordered ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ c) := by
      have hrlt := r.isLt
      by_cases hc : 0 < c.val ∧ c.val ≤ p.cols
      · by_cases hr1 : 0 < r.val ∧ r.val ≤ p.rows
        · by_cases hr2 : r.val + 1 ≤ p.rows
          · rw [Picture.bordered_of_mem q hr1.1 hr1.2 hc.1 hc.2,
              Picture.bordered_of_mem q (by dsimp; omega) hr2 hc.1 hc.2]
            simp only [vertMatch, q, hf]
            let j : Fin p.rows := (⟨r.val, by omega⟩ : Fin p.rows).rev
            have hj : j.val + 1 < p.rows := by simp only [j, Fin.val_rev]; omega
            have h := t.vertical ⟨c.val - 1, by omega⟩ j hj
            have hrev1 : (⟨r.val - 1, by omega⟩ : Fin p.rows).rev = ⟨j.val + 1, hj⟩ := by
              ext; simp only [j, Fin.val_rev]; omega
            rw [hrev1]; exact h.symm
          · have hnone : q.bordered ⟨r.val + 1, by omega⟩ c = none :=
              Picture.bordered_eq_none_iff.2 (fun hh => hr2 hh.2.1)
            rw [Picture.bordered_of_mem q hr1.1 hr1.2 hc.1 hc.2, hnone]
            simp only [vertMatch, q, hf]
            have h := t.bottom_border ⟨c.val - 1, by omega⟩ hpr
            have hrev : (⟨r.val - 1, by omega⟩ : Fin p.rows).rev = ⟨0, hpr⟩ := by
              ext; simp only [Fin.val_rev]; omega
            rw [hrev]; exact h
        · have hnone1 : q.bordered ⟨r.val, by omega⟩ c = none :=
            Picture.bordered_eq_none_iff.2 (fun hh => hr1 ⟨hh.1, hh.2.1⟩)
          by_cases hr2 : r.val + 1 ≤ p.rows
          · rw [hnone1, Picture.bordered_of_mem q (by dsimp; omega) hr2 hc.1 hc.2]
            simp only [vertMatch, q, hf]
            have h := t.top_border ⟨c.val - 1, by omega⟩ hpr
            have hrev : (⟨r.val + 1 - 1, by omega⟩ : Fin p.rows).rev = ⟨p.rows - 1, by omega⟩ := by
              ext; simp only [Fin.val_rev]; omega
            rw [hrev]; exact h
          · have hnone2 : q.bordered ⟨r.val + 1, by omega⟩ c = none :=
              Picture.bordered_eq_none_iff.2 (fun hh => hr2 hh.2.1)
            rw [hnone1, hnone2]; trivial
      · have hnone1 : q.bordered ⟨r.val, by omega⟩ c = none :=
          Picture.bordered_eq_none_iff.2 (fun hh => hc ⟨hh.2.2.1, hh.2.2.2⟩)
        have hnone2 : q.bordered ⟨r.val + 1, by omega⟩ c = none :=
          Picture.bordered_eq_none_iff.2 (fun hh => hc ⟨hh.2.2.1, hh.2.2.2⟩)
        rw [hnone1, hnone2]; trivial
    refine ⟨q, fun r c => ⟨hhm ⟨r.val, by omega⟩ c, hhm ⟨r.val + 1, by omega⟩ c,
        hvm r ⟨c.val, by omega⟩, hvm r ⟨c.val + 1, by omega⟩⟩,
      Picture.ext_nat rfl rfl fun r c hr hc => by
        simp only [Picture.map, T, q, hf]; exact t.label_eq _ _⟩

/-! ### Direction 2: every tiling system (`REC`) is equivalent to a bordered Wang system -/

private abbrev Patch (Γ : Type) := Fin 3 → Fin 3 → Option Γ

private def patchWindow {Γ : Type} (N : Patch Γ) (i j : Fin 2) : Picture.Tile Γ where
  topLeft := N i.castSucc j.castSucc
  topRight := N i.castSucc j.succ
  bottomLeft := N i.succ j.castSucc
  bottomRight := N i.succ j.succ

private def validPatch {Γ : Type} (T : Picture.TilingSystem α Γ) (N : Patch Γ) : Prop :=
  (N 1 1).isSome ∧
  (∀ i j : Fin 2, patchWindow N i j ∈ T.tiles) ∧
  (∀ i j : Fin 3, N i j = none ↔ N i 1 = none ∨ N 1 j = none)

private def hStrip {Γ : Type} (N : Patch Γ) (off : Fin 2) : Fin 2 → Fin 3 → Option Γ :=
  fun i j => N ⟨i.val + off.val, by omega⟩ j

private def vStrip {Γ : Type} (N : Patch Γ) (off : Fin 2) : Fin 3 → Fin 2 → Option Γ :=
  fun i j => N i ⟨j.val + off.val, by omega⟩

private def patchBorderedTile {Γ : Type}
    (encH : (Fin 2 → Fin 3 → Option Γ) → ℕ)
    (encV : (Fin 3 → Fin 2 → Option Γ) → ℕ)
    (N : Patch Γ) [Decidable (N 0 1 = none)] [Decidable (N 2 1 = none)]
    [Decidable (N 1 0 = none)] [Decidable (N 1 2 = none)] : WangTile where
  top := if N 0 1 = none then 0 else 4 + encH (hStrip N 0)
  bottom := if N 2 1 = none then 1 else 4 + encH (hStrip N 1)
  left := if N 1 0 = none then 2 else 4 + encV (vStrip N 0)
  right := if N 1 2 = none then 3 else 4 + encV (vStrip N 1)

private theorem patchBorderedTile_right_eq_left {Γ : Type}
    {encH : (Fin 2 → Fin 3 → Option Γ) → ℕ}
    {encV : (Fin 3 → Fin 2 → Option Γ) → ℕ}
    (hV : Function.Injective encV) (N₁ N₂ : Patch Γ)
    [Decidable (N₁ 0 1 = none)] [Decidable (N₁ 2 1 = none)]
    [Decidable (N₁ 1 0 = none)] [Decidable (N₁ 1 2 = none)]
    [Decidable (N₂ 0 1 = none)] [Decidable (N₂ 2 1 = none)]
    [Decidable (N₂ 1 0 = none)] [Decidable (N₂ 1 2 = none)]
    (h : (patchBorderedTile encH encV N₁).right = (patchBorderedTile encH encV N₂).left) :
    N₁ 1 2 ≠ none ∧ N₂ 1 0 ≠ none ∧ vStrip N₁ 1 = vStrip N₂ 0 := by
  simp only [patchBorderedTile] at h
  by_cases h1 : N₁ 1 2 = none <;> by_cases h2 : N₂ 1 0 = none <;>
    simp only [h1, h2, ↓reduceIte] at h
  · omega
  · omega
  · omega
  · exact ⟨h1, h2, hV (by omega)⟩

private theorem patchBorderedTile_top_eq_bottom {Γ : Type}
    {encH : (Fin 2 → Fin 3 → Option Γ) → ℕ}
    {encV : (Fin 3 → Fin 2 → Option Γ) → ℕ}
    (hH : Function.Injective encH) (N₁ N₂ : Patch Γ)
    [Decidable (N₁ 0 1 = none)] [Decidable (N₁ 2 1 = none)]
    [Decidable (N₁ 1 0 = none)] [Decidable (N₁ 1 2 = none)]
    [Decidable (N₂ 0 1 = none)] [Decidable (N₂ 2 1 = none)]
    [Decidable (N₂ 1 0 = none)] [Decidable (N₂ 1 2 = none)]
    (h : (patchBorderedTile encH encV N₁).top = (patchBorderedTile encH encV N₂).bottom) :
    N₁ 0 1 ≠ none ∧ N₂ 2 1 ≠ none ∧ hStrip N₁ 0 = hStrip N₂ 1 := by
  simp only [patchBorderedTile] at h
  by_cases h1 : N₁ 0 1 = none <;> by_cases h2 : N₂ 2 1 = none <;>
    simp only [h1, h2, ↓reduceIte] at h
  · omega
  · omega
  · omega
  · exact ⟨h1, h2, hH (by omega)⟩

/-- Every recognizable picture language (`REC`) agrees on all nonempty pictures with the language
of a finite bordered Wang system [GiammarresiRestivo1997]. -/
theorem _root_.Cslib.Picture.IsRecognizable.exists_wangSystem
    {L : Set (Picture α)} (hL : Picture.IsRecognizable L) :
    ∃ W : WangSystem α, ∀ p : Picture α, p.IsNonempty → (p ∈ W.language ↔ p ∈ L) := by
  classical
  rcases hL with ⟨Γ, T, rfl⟩
  have := T.finite
  have : Fintype Γ := Fintype.ofFinite Γ
  let encH : (Fin 2 → Fin 3 → Option Γ) → ℕ := fun s => (Fintype.equivFin _ s).val
  let encV : (Fin 3 → Fin 2 → Option Γ) → ℕ := fun s => (Fintype.equivFin _ s).val
  have hH_inj : Function.Injective encH := fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)
  have hV_inj : Function.Injective encV := fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)
  let mkTile (N : Patch Γ) (a : Γ) : LabeledWangTile α :=
    ⟨patchBorderedTile encH encV N, T.proj a⟩
  let validFinset : Finset (Patch Γ) := Finset.univ.filter (validPatch T)
  let labelOf (N : Patch Γ) (hN : validPatch T N) : Γ := (N 1 1).get hN.1
  let W : WangSystem α := {
    tiles := validFinset.attach.toList.map fun x =>
      mkTile x.val (labelOf x.val (Finset.mem_filter.mp x.property).2)
    borderTop := 0
    borderBottom := 1
    borderLeft := 2
    borderRight := 3 }
  have hmem_W (lt : LabeledWangTile α) :
      lt ∈ W.tiles ↔ ∃ (N : Patch Γ) (hN : validPatch T N),
        lt = mkTile N (labelOf N hN) := by
    simp only [W, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨N, hNm, rfl⟩; exact ⟨N, (Finset.mem_filter.mp hNm).2, rfl⟩
    · rintro ⟨N, hN, rfl⟩; exact ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN⟩, rfl⟩
  refine ⟨W, fun p hp => ?_⟩
  constructor
  · rintro ⟨⟨hpr, hpc⟩, ⟨t⟩⟩
    have hex (r : Fin p.rows) (c : Fin p.cols) :
        ∃ (N : Patch Γ) (hN : validPatch T N), t.grid c r.rev = mkTile N (labelOf N hN) :=
      (hmem_W (t.grid c r.rev)).mp (t.mem c r.rev)
    choose N hN htile using hex
    let q : Picture Γ := ⟨p.rows, p.cols, p.empty_iff, fun r c => labelOf (N r c) (hN r c)⟩
    have hq_rows : q.rows = p.rows := rfl
    have hq_cols : q.cols = p.cols := rfl
    have hcenter (r : Fin p.rows) (c : Fin p.cols) : N r c 1 1 = some (q.entry r c) :=
      (Option.some_get (hN r c).1).symm
    have hhoriz_strip (r : Fin p.rows) (c : ℕ) (hc : c + 1 < p.cols) :
        vStrip (N r ⟨c, by omega⟩) 1 = vStrip (N r ⟨c + 1, hc⟩) 0 := by
      have h := t.horizontal ⟨c, by omega⟩ r.rev hc
      rw [htile r ⟨c, by omega⟩, htile r ⟨c + 1, hc⟩] at h
      exact (patchBorderedTile_right_eq_left hV_inj _ _ h).2.2
    have hvert_strip (r : ℕ) (hr : r + 1 < p.rows) (c : Fin p.cols) :
        hStrip (N ⟨r + 1, hr⟩ c) 0 = hStrip (N ⟨r, by omega⟩ c) 1 := by
      let j : Fin p.rows := (⟨r + 1, hr⟩ : Fin p.rows).rev
      have hj : j.val + 1 < p.rows := by simp only [j, Fin.val_rev]; omega
      have h := t.vertical c j hj
      have hrev : (⟨r, by omega⟩ : Fin p.rows).rev = ⟨j.val + 1, hj⟩ := by
        ext; simp only [j, Fin.val_rev]; omega
      rw [← hrev, htile ⟨r + 1, hr⟩ c, htile ⟨r, by omega⟩ c] at h
      exact (patchBorderedTile_top_eq_bottom hH_inj _ _ h).2.2
    have htop0 (c : Fin p.cols) : N ⟨0, hpr⟩ c 0 1 = none := by
      have h := t.top_border c hpr
      have hrev : (⟨0, hpr⟩ : Fin p.rows).rev = ⟨p.rows - 1, by omega⟩ := Fin.ext (by simp)
      rw [← hrev, htile ⟨0, hpr⟩ c] at h
      simp only [mkTile, patchBorderedTile, W] at h
      split_ifs at h with h0 <;> first | exact h0 | omega
    have hbot0 (c : Fin p.cols) : N ⟨p.rows - 1, by omega⟩ c 2 1 = none := by
      have h := t.bottom_border c hpr
      have hrev : (⟨p.rows - 1, by omega⟩ : Fin p.rows).rev = ⟨0, hpr⟩ :=
        Fin.ext (by simp only [Fin.val_rev]; omega)
      rw [← hrev, htile ⟨p.rows - 1, by omega⟩ c] at h
      simp only [mkTile, patchBorderedTile, W] at h
      split_ifs at h with h0 <;> first | exact h0 | omega
    have hleft0 (r : Fin p.rows) : N r ⟨0, hpc⟩ 1 0 = none := by
      have h := t.left_border r.rev hpc; rw [htile r ⟨0, hpc⟩] at h
      simp only [mkTile, patchBorderedTile, W] at h
      split_ifs at h with h0 <;> first | exact h0 | omega
    have hright0 (r : Fin p.rows) : N r ⟨p.cols - 1, by omega⟩ 1 2 = none := by
      have h := t.right_border r.rev hpc; rw [htile r ⟨p.cols - 1, by omega⟩] at h
      simp only [mkTile, patchBorderedTile, W] at h
      split_ifs at h with h0 <;> first | exact h0 | omega
    have hmid (r : Fin p.rows) (c : Fin p.cols) (dj : Fin 3) :
        N r c 1 dj = q.bordered ⟨r.val + 1, by omega⟩ ⟨c.val + dj.val, by omega⟩ := by
      fin_cases dj <;> dsimp only
      · by_cases hc0 : c.val = 0
        · have hc_eq : c = ⟨0, hpc⟩ := Fin.ext hc0
          exact (congrArg (fun x => N r x 1 0) hc_eq).trans
            ((hleft0 r).trans (Picture.bordered_eq_none_iff.2 (by dsimp [q]; omega)).symm)
        · have hs := congrFun (congrFun (hhoriz_strip r (c.val - 1) (by omega)) 1) 0
          simp only [vStrip, Fin.val_zero, Fin.val_one, Nat.add_zero] at hs
          have hidx : (⟨c.val - 1 + 1, by omega⟩ : Fin p.cols) = c := Fin.ext (by dsimp only; omega)
          rw [hidx] at hs
          change N r ⟨c.val - 1, by omega⟩ 1 1 = N r c 1 0 at hs
          change N r c 1 0 = q.bordered ⟨r.val + 1, by omega⟩ ⟨c.val + 0, by omega⟩
          rw [← hs, hcenter r ⟨c.val - 1, by omega⟩]
          exact (Picture.bordered_at rfl (by dsimp; omega)).symm
      · change N r c 1 1 = q.bordered ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩
        rw [hcenter r c]; exact (q.bordered_interior r c).symm
      · by_cases hcl : c.val + 1 < p.cols
        · have hs := congrFun (congrFun (hhoriz_strip r c.val hcl) 1) 1
          simp only [vStrip, Fin.val_zero, Fin.val_one] at hs
          change N r c 1 2 = N r ⟨c.val + 1, hcl⟩ 1 1 at hs
          change N r c 1 2 = q.bordered ⟨r.val + 1, by omega⟩ ⟨c.val + 2, by omega⟩
          rw [hs, hcenter r ⟨c.val + 1, hcl⟩]
          exact (Picture.bordered_at rfl rfl).symm
        · have hc_eq : c = ⟨p.cols - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact (congrArg (fun x => N r x 1 2) hc_eq).trans
            ((hright0 r).trans (Picture.bordered_eq_none_iff.2 (by dsimp [q]; omega)).symm)
    have hpatch (r : Fin p.rows) (c : Fin p.cols) (di dj : Fin 3) :
        N r c di dj = q.bordered ⟨r.val + di.val, by omega⟩ ⟨c.val + dj.val, by omega⟩ := by
      fin_cases di <;> dsimp only
      · by_cases hr0 : r.val = 0
        · have hr_eq : r = ⟨0, hpr⟩ := Fin.ext hr0
          exact (congrArg (fun x => N x c 0 dj) hr_eq).trans
            ((((hN ⟨0, hpr⟩ c).2.2 0 dj).mpr (Or.inl (htop0 c))).trans
              (Picture.bordered_eq_none_iff.2 (by dsimp [q]; omega)).symm)
        · have hs := congrFun (congrFun (hvert_strip (r.val - 1) (by omega) c) 0) dj
          simp only [hStrip, Fin.val_zero, Fin.val_one, Nat.add_zero] at hs
          have hidx : (⟨r.val - 1 + 1, by omega⟩ : Fin p.rows) = r := Fin.ext (by dsimp only; omega)
          rw [hidx] at hs
          change N r c 0 dj = N ⟨r.val - 1, by omega⟩ c 1 dj at hs
          change N r c 0 dj = q.bordered ⟨r.val + 0, by omega⟩ ⟨c.val + dj.val, by omega⟩
          rw [hs, hmid ⟨r.val - 1, by omega⟩ c dj]
          congr 1; ext; dsimp only; omega
      · exact hmid r c dj
      · by_cases hrl : r.val + 1 < p.rows
        · have hs := congrFun (congrFun (hvert_strip r.val hrl c) 1) dj
          simp only [hStrip, Fin.val_zero, Fin.val_one] at hs
          change N ⟨r.val + 1, hrl⟩ c 1 dj = N r c 2 dj at hs
          change N r c 2 dj = q.bordered ⟨r.val + 2, by omega⟩ ⟨c.val + dj.val, by omega⟩
          rw [← hs, hmid ⟨r.val + 1, hrl⟩ c dj]
        · have hr_eq : r = ⟨p.rows - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact (congrArg (fun x => N x c 2 dj) hr_eq).trans
            ((((hN ⟨p.rows - 1, by omega⟩ c).2.2 2 dj).mpr (Or.inl (hbot0 c))).trans
              (Picture.bordered_eq_none_iff.2 (by dsimp [q]; omega)).symm)
    refine ⟨q, fun r c => ?_, Picture.ext_nat rfl rfl fun r c hr' hc' => ?_⟩
    · have hr' : r.val ≤ p.rows := by have := r.isLt; omega
      have hc' : c.val ≤ p.cols := by have := c.isLt; omega
      let rp : Fin p.rows := if h : r.val < p.rows then ⟨r.val, h⟩ else ⟨p.rows - 1, by omega⟩
      let cp : Fin p.cols := if h : c.val < p.cols then ⟨c.val, h⟩ else ⟨p.cols - 1, by omega⟩
      let di : Fin 2 := if r.val < p.rows then 0 else 1
      let dj : Fin 2 := if c.val < p.cols then 0 else 1
      have hri : rp.val + di.val = r.val := by
        dsimp only [rp, di]; split_ifs <;> (dsimp only; omega)
      have hcj : cp.val + dj.val = c.val := by
        dsimp only [cp, dj]; split_ifs <;> (dsimp only; omega)
      have hweq : q.window r c = patchWindow (N rp cp) di dj := by
        refine Picture.Tile.ext ?_ ?_ ?_ ?_ <;>
          simp only [Picture.window, patchWindow, hpatch, Fin.val_castSucc, Fin.val_succ] <;>
          (congr 1 <;> ext <;> dsimp only <;> omega)
      rw [hweq]; exact (hN rp cp).2.1 di dj
    · have hl := t.label_eq ⟨r, hr'⟩ ⟨c, hc'⟩
      rw [htile ⟨r, hr'⟩ ⟨c, hc'⟩] at hl
      exact hl
  · rintro ⟨q, hqw, rfl⟩
    have hqne : q.IsNonempty := hp
    let patchAt (r : Fin q.rows) (c : Fin q.cols) : Patch Γ :=
      fun di dj => q.bordered ⟨r.val + di.val, by omega⟩ ⟨c.val + dj.val, by omega⟩
    have hvalid (r : Fin q.rows) (c : Fin q.cols) : validPatch T (patchAt r c) := by
      refine ⟨?_, ?_, ?_⟩
      · have h : patchAt r c 1 1 = some (q.entry r c) := q.bordered_interior r c
        simp [h]
      · intro di dj
        have hweq : patchWindow (patchAt r c) di dj =
            q.window ⟨r.val + di.val, by omega⟩ ⟨c.val + dj.val, by omega⟩ := by
          refine Picture.Tile.ext ?_ ?_ ?_ ?_ <;>
            simp only [patchWindow, patchAt, Picture.window, Fin.val_castSucc, Fin.val_succ] <;>
            congr 1
        rw [hweq]; exact hqw _ _
      · intro di dj
        simp only [patchAt, Picture.bordered_eq_none_iff]; omega
    have hlabel (r : Fin q.rows) (c : Fin q.cols) :
        labelOf (patchAt r c) (hvalid r c) = q.entry r c := by
      have h : patchAt r c 1 1 = some (q.entry r c) := q.bordered_interior r c
      exact Option.some.inj ((Option.some_get (hvalid r c).1).trans h)
    refine ⟨hqne, ⟨Tiling.ofPictureMap
      (fun c j => mkTile (patchAt j.rev c) (labelOf (patchAt j.rev c) (hvalid j.rev c)))
      (fun c j => (hmem_W _).mpr ⟨patchAt j.rev c, hvalid j.rev c, rfl⟩)
      (fun c j hc => by
        have h1 : patchAt j.rev c 1 2 ≠ none := by
          simp only [patchAt, ne_eq, Picture.bordered_eq_none_iff]; omega
        have h2 : patchAt j.rev ⟨c.val + 1, hc⟩ 1 0 ≠ none := by
          simp only [patchAt, ne_eq, Picture.bordered_eq_none_iff]; omega
        simp only [mkTile, patchBorderedTile, h1, h2, ↓reduceIte]
        congr 2; funext di dj; simp only [vStrip, patchAt]
        congr 1; ext; dsimp only; omega)
      (fun c j hj => by
        have h1 : patchAt j.rev c 0 1 ≠ none := by
          simp only [patchAt, ne_eq, Picture.bordered_eq_none_iff, Fin.val_rev]; omega
        have h2 : patchAt (⟨j.val + 1, hj⟩ : Fin q.rows).rev c 2 1 ≠ none := by
          simp only [patchAt, ne_eq, Picture.bordered_eq_none_iff, Fin.val_rev]; omega
        simp only [mkTile, patchBorderedTile, h1, h2, ↓reduceIte]
        congr 2; funext di dj; simp only [hStrip, patchAt]
        congr 1; ext; simp only [Fin.val_rev]; omega)
      (fun c hr => by
        have h0 : patchAt (⟨q.rows - 1, by omega⟩ : Fin q.rows).rev c 0 1 = none := by
          simp only [patchAt, Picture.bordered_eq_none_iff, Fin.val_rev]; omega
        simp [mkTile, patchBorderedTile, h0, W])
      (fun c hr => by
        have h0 : patchAt (⟨0, hr⟩ : Fin q.rows).rev c 2 1 = none := by
          simp only [patchAt, Picture.bordered_eq_none_iff, Fin.val_rev]; omega
        simp [mkTile, patchBorderedTile, h0, W])
      (fun j hc => by
        have h0 : patchAt j.rev ⟨0, hc⟩ 1 0 = none := by
          simp only [patchAt, Picture.bordered_eq_none_iff]; omega
        simp [mkTile, patchBorderedTile, h0, W])
      (fun j hc => by
        have h0 : patchAt j.rev ⟨q.cols - 1, by omega⟩ 1 2 = none := by
          simp only [patchAt, Picture.bordered_eq_none_iff]; omega
        simp [mkTile, patchBorderedTile, h0, W])
      (fun r c => by simp only [mkTile, Fin.rev_rev, hlabel])⟩⟩

/-- A picture language is recognizable (`REC`) if and only if some finite bordered Wang system
accepts the exact same nonempty pictures [GiammarresiRestivo1997]. -/
theorem _root_.Cslib.Picture.isRecognizable_iff_exists_wangSystem (L : Set (Picture α)) :
    Picture.IsRecognizable L ↔
      ∃ W : WangSystem α, ∀ p : Picture α, p.IsNonempty → (p ∈ W.language ↔ p ∈ L) :=
  ⟨fun h => h.exists_wangSystem,
    fun ⟨W, hW⟩ => W.isRecognizable_language.of_eq_on_isNonempty hW⟩

/-- For languages of nonempty pictures (`L ⊆ α⁺⁺`), recognizability (`REC`) is equivalent to exact
recognition `W.language = L` by a finite bordered Wang system [GiammarresiRestivo1997]. -/
theorem _root_.Cslib.Picture.isRecognizable_iff_exists_wangSystem_of_subset_nonemptyUniv
    {L : Set (Picture α)} (hL : L ⊆ Picture.nonemptyUniv α) :
    Picture.IsRecognizable L ↔ ∃ W : WangSystem α, W.language = L := by
  rw [Picture.isRecognizable_iff_exists_wangSystem]
  refine exists_congr fun W => ⟨fun h => Set.ext fun p => ?_, fun h p _ => by rw [h]⟩
  by_cases hp : p.IsNonempty
  · exact h p hp
  · exact ⟨fun hw => (hp hw.1).elim, fun hl => (hp (hL hl)).elim⟩

/-! ### Why directional borders matter, zero dimensions, and separation from `TilesPlane` -/

/-- If a Wang system uses the same border colour on the left and right edges, then its recognized
language is closed under horizontal self-concatenation `p ⊘ p`. In particular, such a system
cannot recognize `{Picture.single a}`. -/
theorem colConcat_self_mem_of_borderLeft_eq_borderRight {W : WangSystem α}
    (hLR : W.borderLeft = W.borderRight) {p : Picture α} (hp : p ∈ W.language) :
    p.colConcat p rfl ∈ W.language := by
  rcases hp with ⟨⟨hpr, hpc⟩, ⟨t⟩⟩
  refine ⟨Picture.isNonempty_colConcat rfl ⟨hpr, hpc⟩, ⟨{
    grid := fun i j =>
      if hi : i.val < p.cols then t.grid ⟨i.val, hi⟩ j
      else t.grid ⟨i.val - p.cols, by
        have hi' := i.isLt; simp only [Picture.colConcat_cols] at hi'; omega⟩ j
    mem := fun i j => by split_ifs <;> exact t.mem _ _
    horizontal := fun i j hi => by
      by_cases h1 : i.val < p.cols
      · by_cases h2 : i.val + 1 < p.cols
        · simpa [h1, h2] using t.horizontal ⟨i.val, h1⟩ j h2
        · have hr : (t.grid ⟨i.val, h1⟩ j).tile.right = W.borderRight := by
            have := t.right_border j hpc
            have hidx : (⟨i.val, h1⟩ : Fin p.cols) = ⟨p.cols - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rwa [hidx]
          have hl : (t.grid ⟨i.val + 1 - p.cols, by omega⟩ j).tile.left = W.borderLeft := by
            have := t.left_border j hpc
            have hidx : (⟨i.val + 1 - p.cols, by omega⟩ : Fin p.cols) = ⟨0, hpc⟩ :=
              Fin.ext (by dsimp only; omega)
            rwa [hidx]
          simpa [h1, h2] using hr.trans (hLR.symm.trans hl.symm)
      · have h2 : ¬ (i.val + 1 < p.cols) := by omega
        have hlt : i.val - p.cols + 1 < p.cols := by
          simp only [Picture.colConcat_cols] at hi; omega
        have hidx : (⟨i.val - p.cols + 1, hlt⟩ : Fin p.cols) =
            ⟨i.val + 1 - p.cols, by omega⟩ := Fin.ext (by dsimp only; omega)
        simpa [h1, h2, hidx] using t.horizontal ⟨i.val - p.cols, by omega⟩ j hlt
    vertical := fun i j hj => by split_ifs <;> exact t.vertical _ j hj
    top_border := fun i hr => by split_ifs <;> exact t.top_border _ hr
    bottom_border := fun i hr => by split_ifs <;> exact t.bottom_border _ hr
    left_border := fun j hc => by simpa [hpc] using t.left_border j hpc
    right_border := fun j hc => by
      have h1 : ¬ (p.cols + p.cols - 1 < p.cols) := by omega
      have hidx : (⟨p.cols + p.cols - 1 - p.cols, by omega⟩ : Fin p.cols) =
          ⟨p.cols - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      simpa [Picture.colConcat, h1, hidx] using t.right_border j hpc
    label_eq := fun r c => by
      by_cases hc : c.val < p.cols
      · simpa [Picture.colConcat, hc] using t.label_eq r ⟨c.val, hc⟩
      · simpa [Picture.colConcat, hc] using t.label_eq r ⟨c.val - p.cols, by
          have hc' := c.isLt; simp only [Picture.colConcat_cols] at hc'; omega⟩ }⟩⟩

/-- If a Wang system uses the same border colour on the top and bottom edges, then its recognized
language is closed under vertical self-concatenation `p ⊖ p`. -/
theorem rowConcat_self_mem_of_borderTop_eq_borderBottom {W : WangSystem α}
    (hTB : W.borderTop = W.borderBottom) {p : Picture α} (hp : p ∈ W.language) :
    p.rowConcat p rfl ∈ W.language := by
  rcases hp with ⟨⟨hpr, hpc⟩, ⟨t⟩⟩
  let ic (i : Fin (p.rowConcat p rfl).cols) : Fin p.cols := i.cast (Picture.rowConcat_cols p p rfl)
  refine ⟨Picture.isNonempty_rowConcat rfl ⟨hpr, hpc⟩, ⟨{
    grid := fun i j =>
      if hj : j.val < p.rows then t.grid (ic i) ⟨j.val, hj⟩
      else t.grid (ic i) ⟨j.val - p.rows, by
        have hj' := j.isLt; simp only [Picture.rowConcat_rows] at hj'; omega⟩
    mem := fun i j => by split_ifs <;> exact t.mem _ _
    horizontal := fun i j hi => by split_ifs <;> exact t.horizontal (ic i) _ hi
    vertical := fun i j hj => by
      by_cases h1 : j.val < p.rows
      · by_cases h2 : j.val + 1 < p.rows
        · simpa [h1, h2] using t.vertical (ic i) ⟨j.val, h1⟩ h2
        · have ht : (t.grid (ic i) ⟨j.val, h1⟩).tile.top = W.borderTop := by
            have := t.top_border (ic i) hpr
            have hidx : (⟨j.val, h1⟩ : Fin p.rows) = ⟨p.rows - 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rwa [hidx]
          have hb : (t.grid (ic i) ⟨j.val + 1 - p.rows, by omega⟩).tile.bottom =
              W.borderBottom := by
            have := t.bottom_border (ic i) hpr
            have hidx : (⟨j.val + 1 - p.rows, by omega⟩ : Fin p.rows) = ⟨0, hpr⟩ :=
              Fin.ext (by dsimp only; omega)
            rwa [hidx]
          simpa [h1, h2] using ht.trans (hTB.trans hb.symm)
      · have h2 : ¬ (j.val + 1 < p.rows) := by omega
        have hlt : j.val - p.rows + 1 < p.rows := by
          simp only [Picture.rowConcat_rows] at hj; omega
        have hidx : (⟨j.val - p.rows + 1, hlt⟩ : Fin p.rows) =
            ⟨j.val + 1 - p.rows, by omega⟩ := Fin.ext (by dsimp only; omega)
        simpa [h1, h2, hidx] using t.vertical (ic i) ⟨j.val - p.rows, by omega⟩ hlt
    top_border := fun i hr => by
      have h1 : ¬ (p.rows + p.rows - 1 < p.rows) := by omega
      have hidx : (⟨p.rows + p.rows - 1 - p.rows, by omega⟩ : Fin p.rows) =
          ⟨p.rows - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      simpa [Picture.rowConcat, h1, hidx] using t.top_border (ic i) hpr
    bottom_border := fun i hr => by simpa [hpr] using t.bottom_border (ic i) hpr
    left_border := fun j hc => by split_ifs <;> exact t.left_border _ hc
    right_border := fun j hc => by split_ifs <;> exact t.right_border _ hc
    label_eq := fun r c => by
      have hrv : r.rev.val = p.rows + p.rows - (r.val + 1) := by
        simpa only [Picture.rowConcat_rows] using Fin.val_rev r
      have hr_lt : r.val < p.rows + p.rows := r.isLt
      split_ifs with hj
      · have hr : ¬ (r.val < p.rows) := by omega
        have hr_sub : r.val - p.rows < p.rows := by omega
        have hidx : (⟨r.rev.val, hj⟩ : Fin p.rows) =
            (⟨r.val - p.rows, hr_sub⟩ : Fin p.rows).rev := by
          ext; dsimp only; rw [hrv]; simp only [Fin.val_rev]; omega
        rw [hidx]
        simpa [Picture.rowConcat, hr, ic] using t.label_eq ⟨r.val - p.rows, hr_sub⟩ (ic c)
      · have hr : r.val < p.rows := by omega
        have hidx : (⟨r.rev.val - p.rows, by omega⟩ : Fin p.rows) =
            (⟨r.val, hr⟩ : Fin p.rows).rev := by
          ext; dsimp only; rw [hrv]; simp only [Fin.val_rev]; omega
        rw [hidx]
        simpa [Picture.rowConcat, hr, ic] using t.label_eq ⟨r.val, hr⟩ (ic c) }⟩⟩

/-- Finite bordered picture recognition is separate from global plane tileability: there exists a
Wang system accepting a nonempty finite picture language (`{Picture.single ()}`) whose underlying
palette does not tile the integer plane. -/
theorem exists_language_nonempty_not_tilesPlane :
    ∃ W : WangSystem Unit, W.language.Nonempty ∧ ¬ WangTile.TilesPlane W.palette := by
  let t₀ : WangTile := ⟨0, 1, 2, 3⟩
  let W : WangSystem Unit := ⟨[⟨t₀, ()⟩], 0, 1, 2, 3⟩
  refine ⟨W, ⟨Picture.single (), Picture.isNonempty_single (), ⟨{
    grid := fun _ _ => ⟨t₀, ()⟩
    mem := fun _ _ => List.mem_cons_self
    horizontal := fun _ _ hi => by simp only [Picture.single_cols] at hi; omega
    vertical := fun _ _ hj => by simp only [Picture.single_rows] at hj; omega
    top_border := fun _ _ => rfl
    bottom_border := fun _ _ => rfl
    left_border := fun _ _ => rfl
    right_border := fun _ _ => rfl
    label_eq := fun _ _ => rfl }⟩⟩, ?_⟩
  rintro ⟨f, hf⟩
  have h0 : f 0 0 = t₀ := by simpa [W, palette] using (hf 0 0).1
  have h1 : f 1 0 = t₀ := by simpa [W, palette] using (hf 1 0).1
  have he := (hf 0 0).2.1
  simp [h0, h1, t₀] at he

/-- Conversely, there exists a Wang system whose underlying palette tiles the integer plane while
its bordered finite picture language is empty. -/
theorem exists_tilesPlane_language_empty :
    ∃ W : WangSystem Unit, WangTile.TilesPlane W.palette ∧ W.language = ∅ := by
  let t₀ : WangTile := ⟨0, 0, 0, 0⟩
  let W : WangSystem Unit := ⟨[⟨t₀, ()⟩], 1, 1, 1, 1⟩
  refine ⟨W, ⟨fun _ _ => t₀, fun _ _ => ⟨by simp [W, palette], rfl, rfl⟩⟩, ?_⟩
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hpr, hpc⟩, ⟨t⟩⟩
  have hm : t.grid ⟨0, hpc⟩ ⟨p.rows - 1, by omega⟩ = ⟨t₀, ()⟩ := by
    simpa [W] using t.mem ⟨0, hpc⟩ ⟨p.rows - 1, by omega⟩
  have htop := t.top_border ⟨0, hpc⟩ hpr
  rw [hm] at htop
  simp [t₀, W] at htop

/-! ### Zero-dimension contrast with unbordered `WangTile.Rectangle` -/

private example :
    Nonempty (WangTile.Rectangle [] 0 3) ∧
    Nonempty (WangTile.Rectangle [] 2 0) ∧
    Nonempty (WangTile.Rectangle [] 0 0) ∧
    (⟨[], 0, 0, 0, 0⟩ : WangSystem Unit).language = ∅ := by
  refine ⟨⟨{
      tile := fun i => Fin.elim0 i
      mem := fun i => Fin.elim0 i
      horizontal := fun i => Fin.elim0 i
      vertical := fun i => Fin.elim0 i }⟩,
    ⟨{
      tile := fun _ j => Fin.elim0 j
      mem := fun _ j => Fin.elim0 j
      horizontal := fun _ j => Fin.elim0 j
      vertical := fun _ j => Fin.elim0 j }⟩,
    ⟨{
      tile := fun i => Fin.elim0 i
      mem := fun i => Fin.elim0 i
      horizontal := fun i => Fin.elim0 i
      vertical := fun i => Fin.elim0 i }⟩, ?_⟩
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hpne, ⟨t⟩⟩
  simpa using t.mem ⟨0, hpne.2⟩ ⟨0, hpne.1⟩

end WangSystem

end Cslib
