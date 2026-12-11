/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WangTile.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum

/-!
# Finite rectangular pictures, local picture languages, and tiling systems

This module defines finite rectangular pictures over an alphabet `Σ` together with the bordered
`2 × 2` window constraints, local picture languages (`LOC`), and tiling systems (`REC`) of
[GiammarresiRestivo1997, §§2–3].

A picture `p : Picture Σ` is a `p.rows × p.cols` rectangular array of symbols from `Σ`, indexed by
row (`0`-based, increasing downward) and column (`0`-based, increasing rightward). Surrounding `p`
with a distinguished border symbol `#` (modeled canonically as `none : Option Σ`) yields the
bordered picture `p.bordered` of size `(p.rows + 2) × (p.cols + 2)`. Its `2 × 2` sub-blocks
(`p.window r c : Picture.Tile Σ`) form the tile set `p.tileSet` (Giammarresi and Restivo's
`B_{2,2}(p̂)`).

**Zero dimensions.** A picture is nonempty (`p.IsNonempty`) when `0 < p.rows ∧ 0 < p.cols`
(Giammarresi and Restivo's `Σ^{++}`). Whenever `p.rows = 0` or `p.cols = 0`, every entry of
`p.bordered` is the border symbol `none`, so `p.tileSet = {Tile.allBorder}`; conversely,
`Tile.allBorder` never occurs in `p.tileSet` for a nonempty picture
(`Picture.allBorder_mem_tileSet_iff`). Consequently every local constraint and tiling system treats
all zero-dimension pictures identically (matching the source's single empty picture `Λ` on
`Σ^{**} = Σ^{++} ∪ {Λ}`), and adding or removing `Tile.allBorder` independently toggles acceptance
of zero-dimension pictures without affecting any nonempty picture
(`IsRecognizable.of_eq_on_isNonempty`).

**Comparison with `Cslib.WangTile`.** `Cslib.WangTile.Rectangle τ w h` encodes an unbordered
finite rectangular tiling of `ℕ`-colored Wang tiles with southwest origin and pairwise edge-color
matching (supporting infinite-plane tiling undecidability in `Computability/WangTile`), whereas
`Picture.TilingSystem` operates on arbitrary finite alphabets with `#`-bordered `2 × 2` windows and
letter-to-letter projections. `WangTile.rectangleEquivLocalPicture` exhibits every
`WangTile.Rectangle τ w h` as a local `Picture WangTile` under `WangTile.localTiles τ`.

## Main definitions

* `Cslib.Picture`, `Cslib.Picture.empty`, `Cslib.Picture.IsNonempty`, `Cslib.Picture.map`:
  finite rectangular pictures and letter-to-letter projections.
* `Cslib.Picture.Tile`, `Cslib.Picture.Tile.allBorder`: `2 × 2` bordered tiles over `Option Γ`.
* `Cslib.Picture.bordered`, `Cslib.Picture.window`, `Cslib.Picture.tileSet`: the bordered picture
  `p̂` and its `2 × 2` windows `B_{2,2}(p̂)`.
* `Cslib.Picture.IsLocal`, `Cslib.Picture.localLanguage`, `Cslib.Picture.IsLocalLanguage`: local
  picture languages (`LOC`).
* `Cslib.Picture.TilingSystem`, `Cslib.Picture.TilingSystem.language`,
  `Cslib.Picture.IsRecognizable`: tiling systems and tiling-recognizable picture languages (`REC`).
* `Cslib.WangTile.localTiles`, `Cslib.WangTile.rectangleEquivLocalPicture`: embedding of finite
  Wang-tile rectangles into local picture languages.

## Main results

* `Cslib.Picture.allBorder_mem_tileSet_iff`: `Tile.allBorder ∈ p.tileSet ↔ ¬ p.IsNonempty`.
* `Cslib.Picture.TilingSystem.mem_language_of_not_isNonempty`: zero-dimension acceptance depends
  solely on `Tile.allBorder ∈ T.tiles`.
* `Cslib.Picture.IsRecognizable.of_local`, `Cslib.Picture.IsRecognizable.map`,
  `Cslib.Picture.IsRecognizable.of_eq_on_isNonempty`: local languages are recognizable, `REC` is
  closed under letter-to-letter projection, and zero-dimension acceptance can be adjusted freely.
* `Cslib.WangTile.rectangleEquivLocalPicture`: bijection between `WangTile.Rectangle τ w h` and
  `h × w` pictures local for `WangTile.localTiles τ`.

## References

* [D. Giammarresi and A. Restivo, *Two-Dimensional Languages*][GiammarresiRestivo1997], §§2–3
-/

public section

universe u v w

namespace Cslib

/-- A finite rectangular picture over an alphabet `Σ`: an array of `rows` rows and `cols`
columns of symbols from `Σ` [GiammarresiRestivo1997, §2.1]. -/
structure Picture (α : Type u) where
  /-- Number of rows (height). -/
  rows : ℕ
  /-- Number of columns (width). -/
  cols : ℕ
  /-- Symbol at row `r` (increasing downward) and column `c` (increasing rightward). -/
  entry : Fin rows → Fin cols → α

namespace Picture

variable {α : Type u} {Γ : Type v} {Δ : Type w}

/-- Two pictures with equal dimensions and equal corresponding entries are equal. -/
theorem ext {p q : Picture α} (hrows : p.rows = q.rows) (hcols : p.cols = q.cols)
    (hentry : ∀ (r : Fin p.rows) (c : Fin p.cols),
      p.entry r c = q.entry (Fin.cast hrows r) (Fin.cast hcols c)) : p = q := by
  cases p with
  | mk r₁ c₁ e₁ =>
    cases q with
    | mk r₂ c₂ e₂ =>
      dsimp only at hrows hcols hentry
      subst hrows hcols
      congr
      funext r c
      exact hentry r c

/-- The empty `0 × 0` picture `Λ`. -/
@[expose] def empty (α : Type u) : Picture α where
  rows := 0
  cols := 0
  entry r := Fin.elim0 r

/-- A picture is **nonempty** when both dimensions are positive (the class `Σ^{++}` of
[GiammarresiRestivo1997, §2.1]). -/
@[expose] def IsNonempty (p : Picture α) : Prop :=
  0 < p.rows ∧ 0 < p.cols

@[simp] theorem not_isNonempty_empty : ¬ (empty α).IsNonempty := by
  simp [empty, IsNonempty]

/-- Apply a letter-to-letter projection `f : Σ → Γ` entrywise to a picture. -/
@[expose] def map (f : α → Γ) (p : Picture α) : Picture Γ where
  rows := p.rows
  cols := p.cols
  entry r c := f (p.entry r c)

@[simp] theorem map_rows (f : α → Γ) (p : Picture α) : (p.map f).rows = p.rows := rfl

@[simp] theorem map_cols (f : α → Γ) (p : Picture α) : (p.map f).cols = p.cols := rfl

@[simp] theorem map_entry (f : α → Γ) (p : Picture α) (r : Fin p.rows) (c : Fin p.cols) :
    (p.map f).entry r c = f (p.entry r c) := rfl

@[simp] theorem map_id (p : Picture α) : p.map id = p := rfl

theorem map_comp (g : Γ → Δ) (f : α → Γ) (p : Picture α) :
    (p.map f).map g = p.map (g ∘ f) := rfl

@[simp] theorem isNonempty_map_iff (f : α → Γ) (p : Picture α) :
    (p.map f).IsNonempty ↔ p.IsNonempty := Iff.rfl

/-! ### Bordered `2 × 2` tiles -/

/-- A `2 × 2` tile over `Γ ∪ {#}`, where `none` represents the border symbol `#` and `some a`
represents a letter `a : Γ` [GiammarresiRestivo1997, §3.1]. -/
structure Tile (Γ : Type v) where
  /-- Top-left entry of the `2 × 2` window. -/
  topLeft : Option Γ
  /-- Top-right entry of the `2 × 2` window. -/
  topRight : Option Γ
  /-- Bottom-left entry of the `2 × 2` window. -/
  bottomLeft : Option Γ
  /-- Bottom-right entry of the `2 × 2` window. -/
  bottomRight : Option Γ
  deriving DecidableEq

namespace Tile

/-- The all-border `2 × 2` tile whose four entries are all `# = none`. -/
@[expose] def allBorder : Tile Γ := ⟨none, none, none, none⟩

/-- Apply a letter map `f : Γ → Σ` to the non-border entries of a tile. -/
@[expose] def map (f : Γ → α) (t : Tile Γ) : Tile α where
  topLeft := t.topLeft.map f
  topRight := t.topRight.map f
  bottomLeft := t.bottomLeft.map f
  bottomRight := t.bottomRight.map f

@[simp] theorem map_allBorder (f : Γ → α) : (allBorder : Tile Γ).map f = allBorder := rfl

@[simp] theorem map_id (t : Tile Γ) : t.map id = t := by
  cases t
  simp [map]

theorem map_comp (g : α → Δ) (f : Γ → α) (t : Tile Γ) :
    (t.map f).map g = t.map (g ∘ f) := by
  cases t
  simp [map, Option.map_map]

/-- Equivalence coding a tile as its four entries `(topLeft, topRight, bottomLeft, bottomRight)`. -/
@[expose] def equivProd : Tile Γ ≃ Option Γ × Option Γ × Option Γ × Option Γ where
  toFun t := (t.topLeft, t.topRight, t.bottomLeft, t.bottomRight)
  invFun
    | (tl, tr, bl, br) => ⟨tl, tr, bl, br⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite Γ] : Finite (Tile Γ) :=
  have : Finite (Option Γ) := Finite.of_equiv _ (Equiv.optionEquivSumPUnit.{0, v} Γ).symm
  Finite.of_equiv _ equivProd.symm

end Tile

/-! ### Bordered pictures and `2 × 2` windows -/

/-- The bordered picture `p̂` of size `(p.rows + 2) × (p.cols + 2)` over `Option Σ`, surrounding
`p` with a one-cell frame of the border symbol `# = none` [GiammarresiRestivo1997, §2.1]. -/
@[expose] def bordered (p : Picture α) (r : Fin (p.rows + 2)) (c : Fin (p.cols + 2)) :
    Option α :=
  if hr1 : 0 < r.val then
    if hr2 : r.val ≤ p.rows then
      if hc1 : 0 < c.val then
        if hc2 : c.val ≤ p.cols then
          some (p.entry ⟨r.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩)
        else none
      else none
    else none
  else none

@[simp] theorem bordered_top (p : Picture α) (c : Fin (p.cols + 2)) :
    p.bordered 0 c = none := by
  simp [bordered]

@[simp] theorem bordered_bottom (p : Picture α) (c : Fin (p.cols + 2)) :
    p.bordered ⟨p.rows + 1, by omega⟩ c = none := by
  simp [bordered]

@[simp] theorem bordered_left (p : Picture α) (r : Fin (p.rows + 2)) :
    p.bordered r 0 = none := by
  simp [bordered]

@[simp] theorem bordered_right (p : Picture α) (r : Fin (p.rows + 2)) :
    p.bordered r ⟨p.cols + 1, by omega⟩ = none := by
  simp [bordered]

@[simp] theorem bordered_interior (p : Picture α) (r : Fin p.rows) (c : Fin p.cols) :
    p.bordered ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ = some (p.entry r c) := by
  have hr := r.isLt
  have hc := c.isLt
  simp [bordered, show 0 < r.val + 1 by omega, show r.val + 1 ≤ p.rows by omega,
    show 0 < c.val + 1 by omega, show c.val + 1 ≤ p.cols by omega]

theorem bordered_eq_none_of_not_isNonempty {p : Picture α} (hp : ¬ p.IsNonempty)
    (r : Fin (p.rows + 2)) (c : Fin (p.cols + 2)) : p.bordered r c = none := by
  rw [IsNonempty, not_and_or, not_lt, not_lt, Nat.le_zero, Nat.le_zero] at hp
  unfold bordered
  split_ifs <;> first | rfl | omega

theorem bordered_map (f : α → Γ) (p : Picture α) (r : Fin (p.rows + 2)) (c : Fin (p.cols + 2)) :
    (p.map f).bordered r c = (p.bordered r c).map f := by
  simp only [bordered, map_rows, map_cols, map_entry]
  by_cases h1 : 0 < r.val <;> by_cases h2 : r.val ≤ p.rows <;>
    by_cases h3 : 0 < c.val <;> by_cases h4 : c.val ≤ p.cols <;>
    simp [h1, h2, h3, h4]

/-- Characterization of non-border entries of `p.bordered`. -/
theorem bordered_eq_some_iff {p : Picture α} {r : Fin (p.rows + 2)} {c : Fin (p.cols + 2)} {a : α} :
    p.bordered r c = some a ↔
      ∃ (hr : 0 < r.val ∧ r.val ≤ p.rows) (hc : 0 < c.val ∧ c.val ≤ p.cols),
        p.entry ⟨r.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩ = a := by
  unfold bordered
  split_ifs with h1 h2 h3 h4
  · simp [h1, h2, h3, h4]
  · simp [h4]
  · simp [h3]
  · simp [h2]
  · simp [h1]

/-- The `2 × 2` window of the bordered picture `p̂` whose top-left corner sits at `(r, c)`. -/
@[expose] def window (p : Picture α) (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)) : Tile α where
  topLeft := p.bordered ⟨r.val, by omega⟩ ⟨c.val, by omega⟩
  topRight := p.bordered ⟨r.val, by omega⟩ ⟨c.val + 1, by omega⟩
  bottomLeft := p.bordered ⟨r.val + 1, by omega⟩ ⟨c.val, by omega⟩
  bottomRight := p.bordered ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩

theorem window_map (f : α → Γ) (p : Picture α) (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)) :
    (p.map f).window r c = (p.window r c).map f := by
  simp [window, Tile.map, bordered_map]

theorem window_eq_allBorder_of_not_isNonempty {p : Picture α} (hp : ¬ p.IsNonempty)
    (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)) : p.window r c = Tile.allBorder := by
  simp [window, Tile.allBorder, bordered_eq_none_of_not_isNonempty hp]

theorem window_ne_allBorder_of_isNonempty {p : Picture α} (hp : p.IsNonempty)
    (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)) : p.window r c ≠ Tile.allBorder := by
  obtain ⟨hr, hc⟩ := hp
  have hrlt := r.isLt
  have hclt := c.isLt
  intro h
  rcases Nat.eq_zero_or_pos r.val with hr0 | hrp <;> rcases Nat.eq_zero_or_pos c.val with hc0 | hcp
  · have hbr := congrArg Tile.bottomRight h
    have h1 : p.bordered ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ =
        some (p.entry ⟨0, hr⟩ ⟨0, hc⟩) := by
      simpa [hr0, hc0] using p.bordered_interior ⟨0, hr⟩ ⟨0, hc⟩
    simp [window, Tile.allBorder, h1] at hbr
  · have hbl := congrArg Tile.bottomLeft h
    have h1 : p.bordered ⟨r.val + 1, by omega⟩ ⟨c.val, by omega⟩ =
        some (p.entry ⟨0, hr⟩ ⟨c.val - 1, by omega⟩) := by
      have hc' : (⟨c.val - 1, by omega⟩ : Fin p.cols).val + 1 = c.val := by dsimp only; omega
      simpa [hr0, hc'] using p.bordered_interior ⟨0, hr⟩ ⟨c.val - 1, by omega⟩
    simp [window, Tile.allBorder, h1] at hbl
  · have htr := congrArg Tile.topRight h
    have h1 : p.bordered ⟨r.val, by omega⟩ ⟨c.val + 1, by omega⟩ =
        some (p.entry ⟨r.val - 1, by omega⟩ ⟨0, hc⟩) := by
      have hr' : (⟨r.val - 1, by omega⟩ : Fin p.rows).val + 1 = r.val := by dsimp only; omega
      simpa [hc0, hr'] using p.bordered_interior ⟨r.val - 1, by omega⟩ ⟨0, hc⟩
    simp [window, Tile.allBorder, h1] at htr
  · have htl := congrArg Tile.topLeft h
    have h1 : p.bordered ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ =
        some (p.entry ⟨r.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩) := by
      have hr' : (⟨r.val - 1, by omega⟩ : Fin p.rows).val + 1 = r.val := by dsimp only; omega
      have hc' : (⟨c.val - 1, by omega⟩ : Fin p.cols).val + 1 = c.val := by dsimp only; omega
      simpa [hr', hc'] using p.bordered_interior ⟨r.val - 1, by omega⟩ ⟨c.val - 1, by omega⟩
    simp [window, Tile.allBorder, h1] at htl

/-- The set `B_{2,2}(p̂)` of all `2 × 2` windows occurring in the bordered picture `p̂`
[GiammarresiRestivo1997, §3.1]. -/
@[expose] def tileSet (p : Picture α) : Set (Tile α) :=
  {t | ∃ r c, p.window r c = t}

/-- The all-border tile belongs to `p.tileSet` if and only if `p` has a zero dimension. -/
theorem allBorder_mem_tileSet_iff (p : Picture α) :
    Tile.allBorder ∈ p.tileSet ↔ ¬ p.IsNonempty := by
  constructor
  · rintro ⟨r, c, hrc⟩ hp
    exact window_ne_allBorder_of_isNonempty hp r c hrc
  · intro hp
    exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, window_eq_allBorder_of_not_isNonempty hp _ _⟩

/-! ### Local picture languages (`LOC`) -/

/-- A picture `p` is **local** with respect to a set of allowed `2 × 2` bordered tiles `Θ` when
every `2 × 2` window of `p̂` belongs to `Θ` (`B_{2,2}(p̂) ⊆ Θ`). -/
@[expose] def IsLocal (Θ : Set (Tile α)) (p : Picture α) : Prop :=
  ∀ (r : Fin (p.rows + 1)) (c : Fin (p.cols + 1)), p.window r c ∈ Θ

theorem isLocal_iff_tileSet_subset {Θ : Set (Tile α)} {p : Picture α} :
    p.IsLocal Θ ↔ p.tileSet ⊆ Θ := by
  constructor
  · rintro h _ ⟨r, c, rfl⟩
    exact h r c
  · intro h r c
    exact h ⟨r, c, rfl⟩

theorem isLocal_of_not_isNonempty {Θ : Set (Tile α)} {p : Picture α} (hp : ¬ p.IsNonempty) :
    p.IsLocal Θ ↔ Tile.allBorder ∈ Θ := by
  constructor
  · intro h
    simpa [window_eq_allBorder_of_not_isNonempty hp] using h ⟨0, by omega⟩ ⟨0, by omega⟩
  · intro h r c
    rwa [window_eq_allBorder_of_not_isNonempty hp r c]

/-- The local picture language defined by a set of `2 × 2` bordered tiles `Θ`. -/
@[expose] def localLanguage (Θ : Set (Tile α)) : Set (Picture α) :=
  {p | p.IsLocal Θ}

/-- A picture language is **local** (`LOC`) when it is `localLanguage Θ` for some tile set `Θ`
[GiammarresiRestivo1997, Definition 3.1]. -/
@[expose] def IsLocalLanguage (L : Set (Picture α)) : Prop :=
  ∃ Θ : Set (Tile α), localLanguage Θ = L

/-! ### Tiling systems and recognizable picture languages (`REC`) -/

/-- A **tiling system** over external alphabet `Σ` with finite local alphabet `Γ`, set of allowed
`2 × 2` bordered tiles `tiles`, and letter-to-letter projection `proj : Γ → Σ`
[GiammarresiRestivo1997, Definition 3.3]. -/
structure TilingSystem (α : Type u) (Γ : Type v) where
  /-- Finiteness of the local alphabet. -/
  finite : Finite Γ := by infer_instance
  /-- Allowed `2 × 2` bordered tiles over `Γ`. -/
  tiles : Set (Tile Γ)
  /-- Letter-to-letter projection onto `Σ`. -/
  proj : Γ → α

namespace TilingSystem

/-- The picture language recognized by a tiling system `T`: the projection along `T.proj` of the
local picture language `localLanguage T.tiles`. -/
@[expose] def language (T : TilingSystem α Γ) : Set (Picture α) :=
  Picture.map T.proj '' localLanguage T.tiles

theorem mem_language {T : TilingSystem α Γ} {p : Picture α} :
    p ∈ T.language ↔ ∃ q : Picture Γ, q.IsLocal T.tiles ∧ q.map T.proj = p :=
  Iff.rfl

/-- Post-compose the projection of a tiling system with a letter map `f : Σ → Δ`. -/
@[expose] def map (f : α → Δ) (T : TilingSystem α Γ) : TilingSystem Δ Γ where
  finite := T.finite
  tiles := T.tiles
  proj := f ∘ T.proj

theorem language_map (f : α → Δ) (T : TilingSystem α Γ) :
    (T.map f).language = Picture.map f '' T.language := by
  ext p
  simp only [mem_language, Set.mem_image, map]
  constructor
  · rintro ⟨q, hloc, rfl⟩
    exact ⟨q.map T.proj, ⟨q, hloc, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, hloc, rfl⟩, rfl⟩
    exact ⟨q, hloc, rfl⟩

/-- Reindex the local alphabet of a tiling system along a bijection `e : Γ' ≃ Γ`. -/
@[expose] def reindex {Γ' : Type w} (e : Γ' ≃ Γ) (T : TilingSystem α Γ) : TilingSystem α Γ' where
  finite := have := T.finite; Finite.of_equiv Γ e.symm
  tiles := {t | t.map e ∈ T.tiles}
  proj := T.proj ∘ e

theorem language_reindex {Γ' : Type w} (e : Γ' ≃ Γ) (T : TilingSystem α Γ) :
    (T.reindex e).language = T.language := by
  ext p
  simp only [mem_language, reindex]
  constructor
  · rintro ⟨q, hloc, rfl⟩
    refine ⟨q.map e, fun r c => ?_, by rw [Picture.map_comp]⟩
    have h := window_map e q r c
    rw [h]
    exact hloc r c
  · rintro ⟨q, hloc, rfl⟩
    refine ⟨q.map e.symm, fun r c => ?_, ?_⟩
    · change ((q.map e.symm).window r c).map e ∈ T.tiles
      have h := window_map e.symm q r c
      rw [h, Tile.map_comp, show e ∘ e.symm = id from funext e.apply_symm_apply, Tile.map_id]
      exact hloc r c
    · rw [Picture.map_comp]
      congr 1
      funext a
      simp

/-- Acceptance of a zero-dimension picture depends solely on whether `Tile.allBorder ∈ T.tiles`. -/
theorem mem_language_of_not_isNonempty (T : TilingSystem α Γ) {p : Picture α}
    (hp : ¬ p.IsNonempty) : p ∈ T.language ↔ Tile.allBorder ∈ T.tiles := by
  constructor
  · rintro ⟨q, hloc, rfl⟩
    have hq : ¬ q.IsNonempty := by simpa using hp
    exact (isLocal_of_not_isNonempty hq).1 hloc
  · intro hall
    have hdim : p.rows = 0 ∨ p.cols = 0 := by
      rw [IsNonempty, not_and_or, not_lt, not_lt, Nat.le_zero, Nat.le_zero] at hp
      exact hp
    let q : Picture Γ :=
      ⟨p.rows, p.cols, fun r c =>
        if hr : p.rows = 0 then Fin.elim0 (Fin.cast hr r)
        else Fin.elim0 (Fin.cast (hdim.resolve_left hr) c)⟩
    have hq : ¬ q.IsNonempty := hp
    refine ⟨q, (isLocal_of_not_isNonempty hq).2 hall, ?_⟩
    refine Picture.ext rfl rfl fun r c => ?_
    rcases hdim with hr | hc
    · exact Fin.elim0 (Fin.cast hr r)
    · exact Fin.elim0 (Fin.cast hc c)

end TilingSystem

/-- A picture language is **recognizable** (`REC`) when it is the language of some finite-alphabet
tiling system [GiammarresiRestivo1997, Definition 3.4]. -/
@[expose] def IsRecognizable (L : Set (Picture α)) : Prop :=
  ∃ (Γ : Type) (T : TilingSystem α Γ), T.language = L

/-- Every tiling system with local alphabet in any universe recognizes a recognizable language. -/
theorem TilingSystem.isRecognizable (T : TilingSystem α Γ) : IsRecognizable T.language := by
  classical
  have := T.finite
  let _ := Fintype.ofFinite Γ
  exact ⟨Fin (Fintype.card Γ), T.reindex (Fintype.equivFin Γ).symm, T.language_reindex _⟩

/-- Every local picture language over a finite alphabet is recognizable (`LOC ⊆ REC`). -/
theorem IsRecognizable.of_local [Finite α] {L : Set (Picture α)} (hL : IsLocalLanguage L) :
    IsRecognizable L := by
  obtain ⟨Θ, rfl⟩ := hL
  let T : TilingSystem α α := ⟨inferInstance, Θ, id⟩
  have hlang : T.language = localLanguage Θ := by
    ext p
    simp [TilingSystem.mem_language, localLanguage, T]
  exact hlang ▸ T.isRecognizable

/-- Recognizable picture languages are closed under letter-to-letter projections. -/
theorem IsRecognizable.map (f : α → Δ) {L : Set (Picture α)} (hL : IsRecognizable L) :
    IsRecognizable (Picture.map f '' L) := by
  obtain ⟨Γ, T, rfl⟩ := hL
  exact ⟨Γ, T.map f, T.language_map f⟩

/-- Adjusting membership of zero-dimension pictures uniformly preserves recognizability: adding or
removing `Tile.allBorder` affects only zero-dimension pictures. -/
theorem IsRecognizable.of_eq_on_isNonempty {L₁ L₂ : Set (Picture α)} (h₁ : IsRecognizable L₁)
    (hpos : ∀ p : Picture α, p.IsNonempty → (p ∈ L₁ ↔ p ∈ L₂))
    (hzero : ∀ p q : Picture α, ¬ p.IsNonempty → ¬ q.IsNonempty → (p ∈ L₂ ↔ q ∈ L₂)) :
    IsRecognizable L₂ := by
  obtain ⟨Γ, T, hT⟩ := h₁
  classical
  let Θ' : Set (Tile Γ) :=
    if Picture.empty α ∈ L₂ then insert Tile.allBorder T.tiles else T.tiles \ {Tile.allBorder}
  let T' : TilingSystem α Γ := ⟨T.finite, Θ', T.proj⟩
  refine ⟨Γ, T', Set.ext fun p => ?_⟩
  by_cases hp : p.IsNonempty
  · rw [← hpos p hp, ← hT]
    simp only [TilingSystem.mem_language, T']
    refine exists_congr fun q => and_congr_left fun hq => ?_
    have hqne : q.IsNonempty := by rw [← isNonempty_map_iff T.proj, hq]; exact hp
    constructor <;> intro hloc r c
    · have hmem := hloc r c
      have hne := window_ne_allBorder_of_isNonempty hqne r c
      by_cases hE : Picture.empty α ∈ L₂
      · simp only [Θ', hE, ↓reduceIte, Set.mem_insert_iff, hne, false_or] at hmem
        exact hmem
      · simp only [Θ', hE, ↓reduceIte, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
        exact hmem.1
    · have hmem := hloc r c
      have hne := window_ne_allBorder_of_isNonempty hqne r c
      by_cases hE : Picture.empty α ∈ L₂
      · simp only [Θ', hE, ↓reduceIte, Set.mem_insert_iff]
        exact Or.inr hmem
      · simp only [Θ', hE, ↓reduceIte, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨hmem, hne⟩
  · rw [T'.mem_language_of_not_isNonempty hp, hzero p (Picture.empty α) hp not_isNonempty_empty]
    by_cases hE : Picture.empty α ∈ L₂ <;> simp [T', Θ', hE]

end Picture

/-! ### Comparison with `Cslib.WangTile.Rectangle` -/

namespace WangTile

/-- Local `2 × 2` tile constraint for finite Wang-tile rectangles over palette `τ`: every
non-border cell belongs to `τ`, horizontally adjacent cells match `right = left`, and vertically
adjacent cells match `bottom.top = top.bottom`. -/
structure LocalTileOk (τ : List WangTile) (t : Picture.Tile WangTile) : Prop where
  /-- Top-left non-border cell belongs to `τ`. -/
  mem_topLeft : ∀ a, t.topLeft = some a → a ∈ τ
  /-- Top-right non-border cell belongs to `τ`. -/
  mem_topRight : ∀ a, t.topRight = some a → a ∈ τ
  /-- Bottom-left non-border cell belongs to `τ`. -/
  mem_bottomLeft : ∀ a, t.bottomLeft = some a → a ∈ τ
  /-- Bottom-right non-border cell belongs to `τ`. -/
  mem_bottomRight : ∀ a, t.bottomRight = some a → a ∈ τ
  /-- Top-row horizontal color matching. -/
  horiz_top : ∀ a b, t.topLeft = some a → t.topRight = some b → a.right = b.left
  /-- Bottom-row horizontal color matching. -/
  horiz_bottom : ∀ a b, t.bottomLeft = some a → t.bottomRight = some b → a.right = b.left
  /-- Left-column vertical color matching. -/
  vert_left : ∀ a b, t.topLeft = some a → t.bottomLeft = some b → b.top = a.bottom
  /-- Right-column vertical color matching. -/
  vert_right : ∀ a b, t.topRight = some a → t.bottomRight = some b → b.top = a.bottom

/-- The local `2 × 2` bordered tile set encoding finite Wang-tile rectangles over palette `τ`
(accounting for the downward row index of `Picture` versus the upward vertical index of
`WangTile.Rectangle`). -/
@[expose] def localTiles (τ : List WangTile) : Set (Picture.Tile WangTile) :=
  {t | LocalTileOk τ t}

/-- View a `WangTile.Rectangle τ w h` as an `h × w` `Picture WangTile` by reversing the vertical
axis from southwest-origin coordinates to matrix row coordinates. -/
@[expose] def Rectangle.toPicture {τ : List WangTile} {w h : ℕ} (R : Rectangle τ w h) :
    Picture WangTile where
  rows := h
  cols := w
  entry r c := R.tile c ⟨h - 1 - r.val, by omega⟩

theorem Rectangle.isLocal_toPicture {τ : List WangTile} {w h : ℕ} (R : Rectangle τ w h) :
    R.toPicture.IsLocal (localTiles τ) := by
  intro r c
  have hRrows : R.toPicture.rows = h := rfl
  have hRcols : R.toPicture.cols = w := rfl
  have hrlt : r.val < h + 1 := r.isLt
  have hclt : c.val < w + 1 := c.isLt
  have hmem : ∀ (r' : Fin (R.toPicture.rows + 2)) (c' : Fin (R.toPicture.cols + 2)) (a : WangTile),
      R.toPicture.bordered r' c' = some a → a ∈ τ := by
    intro r' c' a ha
    obtain ⟨_, _, rfl⟩ := Picture.bordered_eq_some_iff.1 ha
    exact R.mem _ _
  have hhoriz : ∀ (r' : Fin (R.toPicture.rows + 2)) (c' : Fin (R.toPicture.cols + 1))
      (a b : WangTile),
      R.toPicture.bordered r' ⟨c'.val, by omega⟩ = some a →
      R.toPicture.bordered r' ⟨c'.val + 1, by omega⟩ = some b → a.right = b.left := by
    intro r' c' a b ha hb
    obtain ⟨hr, hc1, rfl⟩ := Picture.bordered_eq_some_iff.1 ha
    obtain ⟨_, hc2, rfl⟩ := Picture.bordered_eq_some_iff.1 hb
    have hc1' : 0 < c'.val ∧ c'.val ≤ w := hc1
    have hc2' : 0 < c'.val + 1 ∧ c'.val + 1 ≤ w := hc2
    have hstep : (⟨c'.val - 1, by omega⟩ : Fin w).val + 1 < w := by dsimp only; omega
    have hEq : (⟨c'.val - 1 + 1, hstep⟩ : Fin w) = ⟨c'.val + 1 - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simpa only [Rectangle.toPicture, hEq] using
      R.horizontal ⟨c'.val - 1, by omega⟩ ⟨h - 1 - (r'.val - 1), by omega⟩ hstep
  have hvert : ∀ (r' : Fin (R.toPicture.rows + 1)) (c' : Fin (R.toPicture.cols + 2))
      (a b : WangTile),
      R.toPicture.bordered ⟨r'.val, by omega⟩ c' = some a →
      R.toPicture.bordered ⟨r'.val + 1, by omega⟩ c' = some b → b.top = a.bottom := by
    intro r' c' a b ha hb
    obtain ⟨hr1, hc, rfl⟩ := Picture.bordered_eq_some_iff.1 ha
    obtain ⟨hr2, _, rfl⟩ := Picture.bordered_eq_some_iff.1 hb
    have hr1' : 0 < r'.val ∧ r'.val ≤ h := hr1
    have hr2' : 0 < r'.val + 1 ∧ r'.val + 1 ≤ h := hr2
    have hstep : (⟨h - 1 - (r'.val + 1 - 1), by omega⟩ : Fin h).val + 1 < h := by
      dsimp only; omega
    have hEq : (⟨h - 1 - (r'.val + 1 - 1) + 1, hstep⟩ : Fin h) =
        ⟨h - 1 - (r'.val - 1), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simpa only [Rectangle.toPicture, hEq] using
      R.vertical ⟨c'.val - 1, by omega⟩ ⟨h - 1 - (r'.val + 1 - 1), by omega⟩ hstep
  exact ⟨hmem ⟨r.val, by omega⟩ ⟨c.val, by omega⟩,
    hmem ⟨r.val, by omega⟩ ⟨c.val + 1, by omega⟩,
    hmem ⟨r.val + 1, by omega⟩ ⟨c.val, by omega⟩,
    hmem ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩,
    hhoriz ⟨r.val, by omega⟩ c, hhoriz ⟨r.val + 1, by omega⟩ c,
    hvert r ⟨c.val, by omega⟩, hvert r ⟨c.val + 1, by omega⟩⟩

/-- Every finite `WangTile.Rectangle τ w h` corresponds bijectively to an `h × w` `Picture WangTile`
satisfying the local `2 × 2` bordered tile constraint `WangTile.localTiles τ`. -/
def rectangleEquivLocalPicture (τ : List WangTile) (w h : ℕ) :
    Rectangle τ w h ≃ {p : Picture WangTile // p.rows = h ∧ p.cols = w ∧ p.IsLocal (localTiles τ)}
    where
  toFun R := ⟨R.toPicture, rfl, rfl, R.isLocal_toPicture⟩
  invFun := fun ⟨p, hr, hc, hloc⟩ =>
    { tile := fun i j => p.entry ⟨h - 1 - j.val, by omega⟩ ⟨i.val, by omega⟩
      mem := fun i j => by
        have hw := hloc ⟨h - 1 - j.val, by omega⟩ ⟨i.val, by omega⟩
        have hb := p.bordered_interior ⟨h - 1 - j.val, by omega⟩ ⟨i.val, by omega⟩
        exact hw.mem_bottomRight _ hb
      horizontal := fun i j hi => by
        have hw := hloc ⟨h - 1 - j.val, by omega⟩ ⟨i.val + 1, by omega⟩
        have h1 := p.bordered_interior ⟨h - 1 - j.val, by omega⟩ ⟨i.val, by omega⟩
        have h2 := p.bordered_interior ⟨h - 1 - j.val, by omega⟩ ⟨i.val + 1, by omega⟩
        exact hw.horiz_bottom _ _ h1 h2
      vertical := fun i j hj => by
        have hw := hloc ⟨h - 1 - (j.val + 1) + 1, by omega⟩ ⟨i.val, by omega⟩
        have htop := p.bordered_interior ⟨h - 1 - (j.val + 1), by omega⟩ ⟨i.val, by omega⟩
        have hbot := p.bordered_interior ⟨h - 1 - j.val, by omega⟩ ⟨i.val, by omega⟩
        have hidx : h - 1 - (j.val + 1) + 1 + 1 = h - 1 - j.val + 1 := by omega
        exact hw.vert_right _ _ htop (by simpa [Picture.window, hidx] using hbot) }
  left_inv R := by
    cases R
    simp only [Rectangle.toPicture, Rectangle.mk.injEq]
    funext i j
    have hj := j.isLt
    congr 1
    exact Fin.ext (by dsimp only; omega)
  right_inv := fun ⟨p, hr, hc, hloc⟩ => by
    apply Subtype.ext
    refine Picture.ext hr.symm hc.symm fun r c => ?_
    have hrlt : r.val < h := r.isLt
    dsimp only [Rectangle.toPicture]
    congr 1
    exact Fin.ext (by change h - 1 - (h - 1 - r.val) = r.val; omega)

end WangTile

end Cslib
