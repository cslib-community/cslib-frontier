/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.History
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Fold

/-!
# Access grids, column heights, horizontal reflection, and visibility

This module defines the positive-row access grid `initialGrid X` placing `(X[i], i + 1)` for
`i : Fin X.length`, horizontal reflection `reflectPoint` / `reflectHistory`, the clamped positive
column height below a row `colHeightBelow G u y` (returning `0` when no positive row below `y` is
occupied), the injective predecessor map `colPred`, and the `WeaklyVisible` / `IsStrictlyVisible`
predicates used in the geometric analysis of Splay and Greedy BSTs.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.reflectPoint`, `reflectHistory`: involutive horizontal
  reflection across `Fin n`.
* `Cslib.DataStructure.SplayTree.Geometry.initialGrid`: 1-indexed positive-row point set of an
  access list `X : List (Fin n)`.
* `Cslib.DataStructure.SplayTree.Geometry.colRowsBelow`, `colHeightBelow`, `colPred`: occupied
  rows below `y`, clamped column height below `y`, and predecessor map on positive-row points.
* `Cslib.DataStructure.SplayTree.Geometry.accessColAt`: accessed column at `p.2` (defaulting to
  `p.1` outside `1..X.length`).
* `Cslib.DataStructure.SplayTree.Geometry.WeakPreviousRecord`,
  `Cslib.DataStructure.SplayTree.Geometry.StrictPreviousRecord`: weak and strict previous-date
  dominance predicates across `keyBetween a x`.
* `Cslib.DataStructure.SplayTree.Geometry.WeaklyVisible`, `IsStrictlyVisible`, `strictlyVisible`:
  weak and strict geometric visibility with respect to `(X, G)`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.card_initialGrid`: `(initialGrid X).card = X.length`.
* `Cslib.DataStructure.SplayTree.Geometry.initialGrid_reflect`: horizontal reflection of `X`
  reflects `initialGrid X`.
* `Cslib.DataStructure.SplayTree.Geometry.colHeightBelow_mem_of_pos`: a positive `colHeightBelow`
  value is attained by a point of `G` strictly below `y`.
* `Cslib.DataStructure.SplayTree.Geometry.colPred_injOn`: `colPred G` is injective on the positive
  rows of `G`.
* `Cslib.DataStructure.SplayTree.Geometry.accessColAt_reflect`,
  `Cslib.DataStructure.SplayTree.Geometry.accessColAt_eq_fst_of_mem_initialGrid`,
  `Cslib.DataStructure.SplayTree.Geometry.accessColAt_mem_initialGrid`: reflection
  equivariance and initial-grid correspondence for `accessColAt`.
* `Cslib.DataStructure.SplayTree.Geometry.weaklyVisible_initialGrid`,
  `Cslib.DataStructure.SplayTree.Geometry.strictlyVisible_initialGrid`: every access grid
  `initialGrid X` is weakly visible with empty `strictlyVisible` set.
* `Cslib.DataStructure.SplayTree.Geometry.strictlyVisible_row_pos`,
  `Cslib.DataStructure.SplayTree.Geometry.strictlyVisible_strictRecord`: positive-row and strict
  previous-record extraction from membership in `strictlyVisible`.
* `Cslib.DataStructure.SplayTree.Geometry.weaklyVisible_reflectHistory`,
  `Cslib.DataStructure.SplayTree.Geometry.strictlyVisible_reflectHistory`: weak and strict
  visibility are preserved by simultaneous horizontal reflection of `X` and `G`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

/-! ### Horizontal reflection -/

/-- Horizontally reflect a grid point `(x, r)` to `(x.rev, r)`. -/
@[expose] def reflectPoint {n : ℕ} (p : Point n) : Point n := (p.1.rev, p.2)

@[simp] theorem reflectPoint_reflectPoint {n : ℕ} (p : Point n) :
    reflectPoint (reflectPoint p) = p := by
  simp [reflectPoint]

theorem reflectPoint_injective (n : ℕ) : Function.Injective (reflectPoint : Point n → Point n) :=
  Function.Involutive.injective reflectPoint_reflectPoint

@[simp] theorem reflectPoint_inj {n : ℕ} {a b : Point n} :
    reflectPoint a = reflectPoint b ↔ a = b :=
  (reflectPoint_injective n).eq_iff

/-- Horizontally reflect every point of a finite history. -/
@[expose] def reflectHistory {n : ℕ} (P : History n) : History n :=
  P.image reflectPoint

@[simp] theorem mem_reflectHistory {n : ℕ} {P : History n} {p : Point n} :
    reflectPoint p ∈ reflectHistory P ↔ p ∈ P := by
  simp [reflectHistory]

@[simp] theorem reflectHistory_reflectHistory {n : ℕ} (P : History n) :
    reflectHistory (reflectHistory P) = P := by
  simp [reflectHistory, Finset.image_image, Function.comp_def]

@[simp] theorem card_reflectHistory {n : ℕ} (P : History n) :
    (reflectHistory P).card = P.card :=
  Finset.card_image_of_injective _ (reflectPoint_injective n)

@[simp] theorem keyBetween_rev {n : ℕ} (a b p : Fin n) :
    keyBetween a.rev b.rev p.rev ↔ keyBetween a b p := by
  simp only [keyBetween, min_le_iff, le_max_iff, Fin.rev_le_rev]
  tauto

/-! ### Positive-row access grid -/

/-- Initial 1-indexed access grid placing `(X[i], i + 1)` for each `i : Fin X.length`. -/
@[expose] def initialGrid {n : ℕ} (X : List (Fin n)) : History n :=
  Finset.univ.image fun i : Fin X.length => (X[i], ((i.val + 1 : ℕ) : ℤ))

theorem mem_initialGrid_iff {n : ℕ} {X : List (Fin n)} {p : Point n} :
    p ∈ initialGrid X ↔
      ∃ (i : ℕ) (hi : i < X.length), p = (X[i]'hi, ((i + 1 : ℕ) : ℤ)) := by
  simp only [initialGrid, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩

@[simp] theorem card_initialGrid {n : ℕ} (X : List (Fin n)) : (initialGrid X).card = X.length := by
  have hinj : Function.Injective fun i : Fin X.length => (X[i], ((i.val + 1 : ℕ) : ℤ)) := by
    intro i j h
    have hrow : ((i.val + 1 : ℕ) : ℤ) = ((j.val + 1 : ℕ) : ℤ) := congrArg Prod.snd h
    exact Fin.ext (by omega)
  rw [initialGrid, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem row_bounds_of_mem_initialGrid {n : ℕ} {X : List (Fin n)} {p : Point n}
    (hp : p ∈ initialGrid X) : 1 ≤ p.2 ∧ p.2 ≤ X.length := by
  obtain ⟨_, hi, rfl⟩ := mem_initialGrid_iff.mp hp
  omega

/-- Horizontal reflection of an access list reflects `initialGrid`. -/
theorem initialGrid_reflect {n : ℕ} (X : List (Fin n)) :
    initialGrid (X.map Fin.rev) = reflectHistory (initialGrid X) := by
  ext p
  obtain ⟨q, rfl⟩ := Function.Involutive.surjective reflectPoint_reflectPoint p
  rw [mem_reflectHistory, mem_initialGrid_iff, mem_initialGrid_iff]
  simp only [List.length_map, List.getElem_map]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, reflectPoint_injective n h⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩

/-! ### Column heights below a row -/

/-- Row coordinates `r < y` of points in `G` lying in column `u`. -/
@[expose] def colRowsBelow {n : ℕ} (G : History n) (u : Fin n) (y : ℤ) : Finset ℤ :=
  (G.filter fun p => p.1 = u ∧ p.2 < y).image Prod.snd

@[simp] theorem mem_colRowsBelow {n : ℕ} {G : History n} {u : Fin n} {y r : ℤ} :
    r ∈ colRowsBelow G u y ↔ (u, r) ∈ G ∧ r < y := by
  simp only [colRowsBelow, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨hmem, rfl, hlt⟩, rfl⟩; exact ⟨hmem, hlt⟩
  · rintro ⟨hmem, hlt⟩; exact ⟨u, r, ⟨hmem, rfl, hlt⟩, rfl⟩

/-- Greatest occupied row strictly below `y` in column `u`, clamped below at `0`. -/
@[expose] def colHeightBelow {n : ℕ} (G : History n) (u : Fin n) (y : ℤ) : ℤ :=
  (colRowsBelow G u y).fold max 0 id

theorem le_colHeightBelow_of_mem {n : ℕ} {G : History n} {u : Fin n} {y r : ℤ}
    (hmem : (u, r) ∈ G) (hlt : r < y) : r ≤ colHeightBelow G u y := by
  rw [colHeightBelow, Finset.le_fold_max]
  exact .inr ⟨r, mem_colRowsBelow.mpr ⟨hmem, hlt⟩, le_rfl⟩

theorem colHeightBelow_nonneg {n : ℕ} (G : History n) (u : Fin n) (y : ℤ) :
    0 ≤ colHeightBelow G u y := by
  rw [colHeightBelow, Finset.le_fold_max]
  exact .inl le_rfl

theorem colHeightBelow_lt_of_all_lt {n : ℕ} {G : History n} {u : Fin n} {y : ℤ} (hy : 0 < y) :
    colHeightBelow G u y < y := by
  rw [colHeightBelow, Finset.fold_max_lt]
  exact ⟨hy, fun _ hr => (mem_colRowsBelow.mp hr).2⟩

/-- A positive clamped column height is witnessed by a point of `G` strictly below `y`. -/
theorem colHeightBelow_mem_of_pos {n : ℕ} {G : History n} {u : Fin n} {y : ℤ}
    (hpos : 0 < colHeightBelow G u y) :
    (u, colHeightBelow G u y) ∈ G ∧ colHeightBelow G u y < y := by
  have hle : colHeightBelow G u y ≤ (colRowsBelow G u y).fold max 0 id := le_rfl
  rw [Finset.le_fold_max] at hle
  rcases hle with h0 | ⟨r, hr, hrm⟩
  · exact (not_le_of_gt hpos h0).elim
  · obtain ⟨hmem, hlt⟩ := mem_colRowsBelow.mp hr
    obtain rfl : r = colHeightBelow G u y := le_antisymm (le_colHeightBelow_of_mem hmem hlt) hrm
    exact ⟨hmem, hlt⟩

theorem colHeightBelow_lt_colHeightBelow_of_mem {n : ℕ} {G : History n}
    {u : Fin n} {r₁ r₂ : ℤ} (hmem₁ : (u, r₁) ∈ G) (hr₁_pos : 0 < r₁) (hlt : r₁ < r₂) :
    colHeightBelow G u r₁ < colHeightBelow G u r₂ :=
  lt_of_lt_of_le (colHeightBelow_lt_of_all_lt hr₁_pos) (le_colHeightBelow_of_mem hmem₁ hlt)

@[simp] theorem colHeightBelow_reflectHistory {n : ℕ} (G : History n) (u : Fin n) (y : ℤ) :
    colHeightBelow (reflectHistory G) u.rev y = colHeightBelow G u y := by
  unfold colHeightBelow
  congr 1
  ext r
  simp only [mem_colRowsBelow]
  exact and_congr_left fun _ => mem_reflectHistory (p := (u, r))

/-- Column predecessor map sending `(u, r)` to `(u, colHeightBelow G u r)`. -/
@[expose] def colPred {n : ℕ} (G : History n) (p : Point n) : Point n :=
  (p.1, colHeightBelow G p.1 p.2)

/-- `colPred G` is injective on the positive-row points of `G`. -/
theorem colPred_injOn {n : ℕ} (G : History n) :
    Set.InjOn (colPred G) {p : Point n | p ∈ G ∧ 0 < p.2} := by
  rintro ⟨u₁, r₁⟩ ⟨hmem₁, hpos₁⟩ ⟨u₂, r₂⟩ ⟨hmem₂, hpos₂⟩ heq
  injection heq with hu hr
  subst hu
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (ne_of_lt (colHeightBelow_lt_colHeightBelow_of_mem hmem₁ hpos₁ hlt) hr).elim
  · rfl
  · exact (ne_of_gt (colHeightBelow_lt_colHeightBelow_of_mem hmem₂ hpos₂ hgt) hr).elim

/-- The accessed column on row `p.2` (defaulting to `p.1` when `p.2` is outside `1..X.length`). -/
@[expose] def accessColAt {n : ℕ} (X : List (Fin n)) (p : Point n) : Fin n :=
  if h : 1 ≤ p.2 ∧ (p.2 - 1).toNat < X.length then X[(p.2 - 1).toNat]'h.2 else p.1

theorem accessColAt_eq_getElem {n : ℕ} (X : List (Fin n)) {p : Point n} {k : ℕ}
    (hk : k < X.length) (hrow : p.2 = ((k + 1 : ℕ) : ℤ)) :
    accessColAt X p = X[k]'hk := by
  unfold accessColAt
  have hpos : 1 ≤ p.2 := by omega
  have hidx : (p.2 - 1).toNat = k := by omega
  have hlt : 1 ≤ p.2 ∧ (p.2 - 1).toNat < X.length := ⟨hpos, hidx ▸ hk⟩
  rw [dite_eq_left hlt]
  congr 1

@[simp] theorem accessColAt_reflect {n : ℕ} (X : List (Fin n)) (p : Point n) :
    accessColAt (X.map Fin.rev) (reflectPoint p) = (accessColAt X p).rev := by
  unfold accessColAt reflectPoint
  by_cases h : 1 ≤ p.2 ∧ (p.2 - 1).toNat < X.length
  · have h' : 1 ≤ p.2 ∧ (p.2 - 1).toNat < (X.map Fin.rev).length := ⟨h.1, by simpa using h.2⟩
    rw [dite_eq_left h', dite_eq_left h, List.getElem_map]
  · have h' : ¬ (1 ≤ p.2 ∧ (p.2 - 1).toNat < (X.map Fin.rev).length) := by simpa using h
    rw [dite_eq_right h', dite_eq_right h]

theorem accessColAt_eq_fst_of_mem_initialGrid {n : ℕ} {X : List (Fin n)} {p : Point n}
    (hp : p ∈ initialGrid X) : accessColAt X p = p.1 := by
  obtain ⟨i, hi, rfl⟩ := mem_initialGrid_iff.mp hp
  exact accessColAt_eq_getElem X hi rfl

/-- On any valid 1-indexed row of `X`, `(accessColAt X p, p.2)` belongs to `initialGrid X`. -/
theorem accessColAt_mem_initialGrid {n : ℕ} {X : List (Fin n)} {p : Point n}
    (hlo : 1 ≤ p.2) (hhi : (p.2 - 1).toNat < X.length) :
    (accessColAt X p, p.2) ∈ initialGrid X := by
  have hrow : p.2 = (((p.2 - 1).toNat + 1 : ℕ) : ℤ) := by omega
  rw [accessColAt_eq_getElem X hhi hrow]
  exact mem_initialGrid_iff.mpr ⟨(p.2 - 1).toNat, hhi, Prod.ext rfl hrow⟩

/-! ### Weak and strict visibility -/

/-- Weak previous-date visibility compares previous dates across `keyBetween a x` without
breaking ties. -/
@[expose] def WeakPreviousRecord {n : ℕ} (G : History n) (a x : Fin n) (t : ℤ) : Prop :=
  ∀ y, keyBetween a x y → colHeightBelow G y t ≤ colHeightBelow G x t

instance instDecidableWeakPreviousRecord {n : ℕ} (G : History n) (a x : Fin n) (t : ℤ) :
    Decidable (WeakPreviousRecord G a x t) :=
  inferInstanceAs (Decidable (∀ y, keyBetween a x y → colHeightBelow G y t ≤ colHeightBelow G x t))

/-- A nonraw key `x ≠ a` has a positive previous date in `G` strictly above every intervening
key in `keyBetween a x`, including `a`. -/
@[expose] def StrictPreviousRecord {n : ℕ} (G : History n) (a x : Fin n) (t : ℤ) : Prop :=
  x ≠ a ∧ 0 < colHeightBelow G x t ∧
    ∀ y, keyBetween a x y → y ≠ x → colHeightBelow G y t < colHeightBelow G x t

instance instDecidableStrictPreviousRecord {n : ℕ} (G : History n) (a x : Fin n) (t : ℤ) :
    Decidable (StrictPreviousRecord G a x t) :=
  inferInstanceAs (Decidable (x ≠ a ∧ 0 < colHeightBelow G x t ∧
    ∀ y, keyBetween a x y → y ≠ x → colHeightBelow G y t < colHeightBelow G x t))

/-- Every point of `G` sits on a valid 1-indexed access row of `X`, and every non-access point
`(x, i + 1)` weakly dominates `colHeightBelow` across the closed interval between `X[i]` and `x`. -/
@[expose] def WeaklyVisible {n : ℕ} (X : List (Fin n)) (G : History n) : Prop :=
  ∀ p ∈ G, ∃ (i : ℕ) (hi : i < X.length), p.2 = ((i + 1 : ℕ) : ℤ) ∧
    (p.1 ≠ X[i] → WeakPreviousRecord G X[i] p.1 p.2)

/-- Every point of a weakly visible history lies on a valid 1-indexed row of `X`. -/
theorem WeaklyVisible.row_bounds {n : ℕ} {X : List (Fin n)} {G : History n}
    (h : WeaklyVisible X G) {p : Point n} (hp : p ∈ G) :
    1 ≤ p.2 ∧ p.2 ≤ X.length := by
  obtain ⟨i, hi, hrow, _⟩ := h p hp
  omega

/-- `p` is a non-access point on a valid row `i + 1` with positive prior height strictly dominating
every other column in the closed interval between `X[i]` and `p.1`. -/
@[expose] def IsStrictlyVisible {n : ℕ} (X : List (Fin n)) (G : History n) (p : Point n) : Prop :=
  ∃ (i : ℕ) (hi : i < X.length), p.2 = ((i + 1 : ℕ) : ℤ) ∧
    StrictPreviousRecord G X[i] p.1 p.2

open scoped Classical in
/-- Subset of strictly visible points of `G` with respect to access list `X`. -/
noncomputable def strictlyVisible {n : ℕ} (X : List (Fin n)) (G : History n) : History n :=
  G.filter (IsStrictlyVisible X G)

theorem mem_strictlyVisible {n : ℕ} {X : List (Fin n)} {G : History n} {p : Point n} :
    p ∈ strictlyVisible X G ↔ p ∈ G ∧ IsStrictlyVisible X G p := by
  classical
  simp [strictlyVisible]

theorem strictlyVisible_subset {n : ℕ} (X : List (Fin n)) (G : History n) :
    strictlyVisible X G ⊆ G :=
  fun _ hp => (mem_strictlyVisible.mp hp).1

/-- Every point in `strictlyVisible X G` lies on a positive row. -/
theorem strictlyVisible_row_pos {n : ℕ} {X : List (Fin n)} {G : History n}
    {p : Point n} (hp : p ∈ strictlyVisible X G) : 0 < p.2 := by
  obtain ⟨_, _, _, hrow, _⟩ := mem_strictlyVisible.mp hp
  omega

/-- Every point in `strictlyVisible X G` is a strict outward previous-date record from its row's
accessed column `accessColAt X p`. -/
theorem strictlyVisible_strictRecord {n : ℕ} {X : List (Fin n)} {G : History n}
    {p : Point n} (hp : p ∈ strictlyVisible X G) :
    StrictPreviousRecord G (accessColAt X p) p.1 p.2 := by
  obtain ⟨_, i, hi, hrow, hrec⟩ := mem_strictlyVisible.mp hp
  rwa [accessColAt_eq_getElem X hi hrow]

/-- Every raw access grid `initialGrid X` is weakly visible. -/
theorem weaklyVisible_initialGrid {n : ℕ} (X : List (Fin n)) :
    WeaklyVisible X (initialGrid X) := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_initialGrid_iff.mp hp
  exact ⟨i, hi, rfl, fun hne => (hne rfl).elim⟩

/-- No point of a raw access grid `initialGrid X` is strictly visible. -/
theorem strictlyVisible_initialGrid {n : ℕ} (X : List (Fin n)) :
    strictlyVisible X (initialGrid X) = ∅ := by
  ext p
  simp only [mem_strictlyVisible, Finset.notMem_empty, iff_false, not_and]
  intro hp ⟨j, _, hrow, hne, _⟩
  obtain ⟨i, _, rfl⟩ := mem_initialGrid_iff.mp hp
  have hij : i = j := by omega
  subst hij
  exact hne rfl

/-- Simultaneous horizontal reflection of `X` and `G` preserves `WeaklyVisible`. -/
theorem weaklyVisible_reflectHistory {n : ℕ} {X : List (Fin n)} {G : History n}
    (h : WeaklyVisible X G) : WeaklyVisible (X.map Fin.rev) (reflectHistory G) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨i, hi, hrow, hdom⟩ := h p hp
  refine ⟨i, by simpa using hi, hrow, fun hne y hbet => ?_⟩
  have hne' : p.1 ≠ X[i] := fun heq => hne (by simp [reflectPoint, heq])
  have hbet' : keyBetween X[i] p.1 y.rev := by
    have h1 : keyBetween (X[i]).rev p.1.rev y.rev.rev := by
      simpa [reflectPoint] using hbet
    exact (keyBetween_rev X[i] p.1 y.rev).mp h1
  have hle := hdom hne' y.rev hbet'
  rw [← colHeightBelow_reflectHistory G y.rev p.2, Fin.rev_rev,
    ← colHeightBelow_reflectHistory G p.1 p.2] at hle
  exact hle

private theorem strictPreviousRecord_reflect_iff {n : ℕ} (G : History n)
    (a x : Fin n) (t : ℤ) :
    StrictPreviousRecord (reflectHistory G) a.rev x.rev t ↔ StrictPreviousRecord G a x t := by
  simp only [StrictPreviousRecord, colHeightBelow_reflectHistory]
  refine and_congr Fin.rev_injective.ne_iff (and_congr Iff.rfl ?_)
  constructor
  · intro h y hy hne
    simpa only [Fin.rev_rev, colHeightBelow_reflectHistory] using
      h y.rev ((keyBetween_rev a x y).mpr hy) (by simpa only [ne_eq, Fin.rev_inj] using hne)
  · intro h y hy hne
    obtain ⟨z, rfl⟩ := Fin.rev_surjective y
    simpa only [Fin.rev_rev, colHeightBelow_reflectHistory] using
      h z ((keyBetween_rev a x z).mp hy) (by simpa only [ne_eq, Fin.rev_inj] using hne)

/-- Simultaneous horizontal reflection of `X` and `G` reflects `strictlyVisible`. -/
@[simp] theorem strictlyVisible_reflectHistory {n : ℕ} (X : List (Fin n)) (G : History n) :
    strictlyVisible (X.map Fin.rev) (reflectHistory G) =
      reflectHistory (strictlyVisible X G) := by
  ext q
  obtain ⟨p, rfl⟩ := Function.Involutive.surjective reflectPoint_reflectPoint q
  simp only [mem_reflectHistory, mem_strictlyVisible, IsStrictlyVisible, List.length_map]
  refine and_congr Iff.rfl (exists_congr fun i => exists_congr fun hi => ?_)
  simp only [reflectPoint, List.getElem_map]
  exact and_congr Iff.rfl (strictPreviousRecord_reflect_iff G X[i] p.1 p.2)

end Cslib.DataStructure.SplayTree.Geometry
