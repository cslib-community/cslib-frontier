/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.Greedy
public import Mathlib.Data.Finset.Max

/-!
# Finite point histories and the empty-rectangle rule for Greedy BST

This module connects the executable height-profile execution `Geometry.Greedy` to complete finite
two-dimensional point histories `History n := Finset (Fin n × ℤ)`
([DemaineHarmonIaconoKanePatrascu2009]). It proves that on any history lying strictly below sweep
row `t` and represented by height frontier `h`, Greedy's outward-record rule `touchSet h a`
coincides with the geometric arborally-satisfied empty-rectangle rule `historyGeometricTouched`.
It also defines trace accumulation `historyFromTrace` and proves exact positive-row point-count
identities.

Note: `CslibFrontier.DataStructure.SplayTree.WilberSecond` defines a separate `inBox` predicate
inside the pointer-machine splay stack; this module stays independent of that stack.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.Point`, `History`, `columnRows`, `heightsOf`,
  `HistoryBelow`, `Represents`: 2D point histories and exact column-maximum frontiers.
* `Cslib.DataStructure.SplayTree.Geometry.inSweepRectangle`, `historyRectangleEmpty`,
  `historyGeometricTouched`: literal empty-rectangle rule over a finite history.
* `Cslib.DataStructure.SplayTree.Geometry.rowPoints`, `addRow`, `historyFromTrace`,
  `accumulatedHistoryFrom`: batch row insertion and sweep-history accumulation.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.exists_historyRectangleEmpty_iff_recordVisible`:
  equivalence between an empty historical rectangle and strict outward record visibility.
* `Cslib.DataStructure.SplayTree.Geometry.mem_touchSet_iff_historyGeometricTouched`: executable
  `touchSet` agrees identically with the empty-rectangle rule.
* `Cslib.DataStructure.SplayTree.Geometry.Represents.addRow_updateHeights`: batch row insertion
  preserves `Represents`.
* `Cslib.DataStructure.SplayTree.Geometry.card_positive_accumulatedHistoryFrom_one`: exact
  positive-row cardinality equals `positiveRowCostFrom`.

## References

* [E. D. Demaine, D. Harmon, J. Iacono, D. M. Kane, and M. Pătrașcu, *The Geometry of Binary
  Search Trees*, SODA 2009][DemaineHarmonIaconoKanePatrascu2009] (geometric BST view and Greedy).
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

/-- A geometric grid point: `(column, integer row)`. -/
abbrev Point (n : ℕ) := Fin n × ℤ

/-- A finite set of occupied grid points. -/
abbrev History (n : ℕ) := Finset (Point n)

/-- All occupied rows in column `x`. -/
@[expose] def columnRows {n : ℕ} (points : History n) (x : Fin n) : Finset ℤ :=
  (points.filter fun p => p.1 = x).image Prod.snd

/-- Canonical height frontier taking the maximum occupied row in each column (`⊥` if empty). -/
@[expose] def heightsOf {n : ℕ} (points : History n) : HeightState n :=
  fun x => (columnRows points x).max

/-- Every point in `points` lies strictly below sweep row `t`. -/
@[expose] def HistoryBelow {n : ℕ} (points : History n) (t : ℕ) : Prop :=
  ∀ p ∈ points, p.2 < (t : ℤ)

/-- `h` records the exact greatest row occurring in every nonempty column of `points`. -/
@[expose] def Represents {n : ℕ} (points : History n) (h : HeightState n) : Prop :=
  (∀ p ∈ points, (p.2 : Height) ≤ h p.1) ∧
    ∀ x, h x ≠ ⊥ → ∃ y : ℤ, (x, y) ∈ points ∧ h x = (y : Height)

theorem historyBelow_empty (n startRow : ℕ) : HistoryBelow (∅ : History n) startRow := by
  simp [HistoryBelow]

theorem represents_emptyHeights (n : ℕ) : Represents (∅ : History n) (emptyHeights n) := by
  simp [Represents, emptyHeights]

/-- The canonical `heightsOf` profile represents its source history. -/
theorem represents_heightsOf {n : ℕ} (points : History n) :
    Represents points (heightsOf points) := by
  constructor
  · intro p hp
    exact Finset.le_max (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩)
  · intro x hx
    obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.mp hx
    have hym : y ∈ columnRows points x := Finset.mem_of_max hy.symm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hym
    obtain ⟨hpS, rfl⟩ := Finset.mem_filter.mp hp
    exact ⟨p.2, hpS, hy.symm⟩

/-- A represented history below `t` yields a height frontier fresh at `t`. -/
theorem Represents.freshAt {n : ℕ} {points : History n} {h : HeightState n} {t : ℕ}
    (rep : Represents points h) (below : HistoryBelow points t) : FreshAt h t := by
  intro x
  by_cases hx : h x = ⊥
  · simp [hx, rowHeight]
  · obtain ⟨y, hy, hxy⟩ := rep.2 x hx
    rw [hxy]
    exact WithBot.coe_lt_coe.mpr (below (x, y) hy)

/-! ### Empty-rectangle rule -/

/-- Membership in the closed axis-aligned rectangle spanned by `(x, bottom)` and `(a, t)`. -/
@[expose] def inSweepRectangle {n : ℕ} (t : ℕ) (a x : Fin n) (bottom : ℤ) (p : Point n) : Prop :=
  keyBetween a x p.1 ∧ bottom ≤ p.2 ∧ p.2 ≤ (t : ℤ)

/-- Decidability of `Geometry.inSweepRectangle`. -/
instance instDecidableInSweepRectangle {n : ℕ} (t : ℕ) (a x : Fin n) (bottom : ℤ)
    (p : Point n) : Decidable (inSweepRectangle t a x bottom p) :=
  inferInstanceAs (Decidable (keyBetween a x p.1 ∧ bottom ≤ p.2 ∧ p.2 ≤ (t : ℤ)))

/-- `(x, bottom)` lies in `points` below `t` and is the unique point of `points` in the closed
rectangle spanned by `(x, bottom)` and `(a, t)`. -/
@[expose] def historyRectangleEmpty {n : ℕ} (points : History n) (t : ℕ)
    (a x : Fin n) (bottom : ℤ) : Prop :=
  (x, bottom) ∈ points ∧ bottom < (t : ℤ) ∧
    ∀ p ∈ points, inSweepRectangle t a x bottom p → p = (x, bottom)

/-- Decidability of `Geometry.historyRectangleEmpty`. -/
instance instDecidableHistoryRectangleEmpty {n : ℕ} (G : History n) (t : ℕ)
    (a x : Fin n) (bottom : ℤ) : Decidable (historyRectangleEmpty G t a x bottom) :=
  inferInstanceAs (Decidable ((x, bottom) ∈ G ∧ bottom < (t : ℤ) ∧
    ∀ p ∈ G, inSweepRectangle t a x bottom p → p = (x, bottom)))

/-- Any empty-rectangle witness in column `x` must be that column's highest occupied point. -/
theorem empty_witness_is_top {n : ℕ} {points : History n} {h : HeightState n}
    {t : ℕ} {a x : Fin n} {bottom : ℤ}
    (rep : Represents points h) (below : HistoryBelow points t)
    (empty : historyRectangleEmpty points t a x bottom) : h x = (bottom : Height) := by
  have hble : (bottom : Height) ≤ h x := rep.1 (x, bottom) empty.1
  have hx : h x ≠ ⊥ := fun hbot => by rw [hbot] at hble; simp at hble
  obtain ⟨top, htop_mem, htop⟩ := rep.2 x hx
  have hbt : bottom ≤ top := by rw [htop] at hble; exact_mod_cast hble
  have hrect : inSweepRectangle t a x bottom (x, top) :=
    ⟨⟨min_le_right _ _, le_max_right _ _⟩, hbt, (below (x, top) htop_mem).le⟩
  have hteq : top = bottom := congrArg Prod.snd (empty.2.2 (x, top) htop_mem hrect)
  simpa only [hteq] using htop

/-- On a represented pre-row history below `t`, existence of an empty sweep rectangle from `(a, t)`
to column `x ≠ a` is equivalent to `recordVisible h a x`. -/
theorem exists_historyRectangleEmpty_iff_recordVisible {n : ℕ}
    {points : History n} {h : HeightState n} {t : ℕ} {a x : Fin n}
    (rep : Represents points h) (below : HistoryBelow points t) (hxa : x ≠ a) :
    (∃ bottom : ℤ, historyRectangleEmpty points t a x bottom) ↔ recordVisible h a x := by
  constructor
  · rintro ⟨bottom, empty⟩
    have htop := empty_witness_is_top rep below empty
    refine ⟨hxa, by simp [htop], fun z hbet hzx => ?_⟩
    by_contra hnot
    have hxle : h x ≤ h z := le_of_not_gt hnot
    have hzne : h z ≠ ⊥ := fun hbot => by rw [hbot, htop] at hxle; simp at hxle
    obtain ⟨row, hrow_mem, hrow⟩ := rep.2 z hzne
    have hbr : bottom ≤ row := by rw [htop, hrow] at hxle; exact_mod_cast hxle
    have hpeq := empty.2.2 (z, row) hrow_mem ⟨hbet, hbr, (below (z, row) hrow_mem).le⟩
    exact hzx (congrArg Prod.fst hpeq)
  · rintro ⟨_, hx, hrec⟩
    obtain ⟨bottom, hbot_mem, htop⟩ := rep.2 x hx
    refine ⟨bottom, hbot_mem, below (x, bottom) hbot_mem, ?_⟩
    rintro ⟨z, row⟩ hrow_mem hrect
    have hzx : z = x := by
      by_contra hne
      have h1 : h x ≤ (row : Height) := by rw [htop]; exact_mod_cast hrect.2.1
      exact not_lt_of_ge (h1.trans (rep.1 (z, row) hrow_mem)) (hrec z hrect.1 hne)
    subst hzx
    have hrb : row ≤ bottom := by
      have h1 := rep.1 (z, row) hrow_mem; rw [htop] at h1; exact_mod_cast h1
    exact Prod.ext rfl (le_antisymm hrb hrect.2.1)

/-- The literal geometric empty-rectangle touch predicate over a complete finite history. -/
@[expose] def historyGeometricTouched {n : ℕ} (points : History n) (t : ℕ) (a x : Fin n) : Prop :=
  x = a ∨ (x ≠ a ∧ ∃ bottom : ℤ, historyRectangleEmpty points t a x bottom)

/-- The executable `touchSet` agrees identically with `historyGeometricTouched`. -/
theorem mem_touchSet_iff_historyGeometricTouched {n : ℕ}
    {points : History n} {h : HeightState n} {t : ℕ} {a x : Fin n}
    (rep : Represents points h) (below : HistoryBelow points t) :
    x ∈ touchSet h a ↔ historyGeometricTouched points t a x := by
  rw [mem_touchSet, historyGeometricTouched]
  constructor
  · rintro (rfl | hx)
    · exact .inl rfl
    · exact .inr ⟨hx.1, (exists_historyRectangleEmpty_iff_recordVisible rep below hx.1).mpr hx⟩
  · rintro (rfl | ⟨hxa, hx⟩)
    · exact .inl rfl
    · exact .inr ((exists_historyRectangleEmpty_iff_recordVisible rep below hxa).mp hx)

/-! ### Batch row insertion and trace accumulation -/

/-- Points placed on sweep row `t` for a touched column set. -/
@[expose] def rowPoints {n : ℕ} (touched : Finset (Fin n)) (t : ℕ) : History n :=
  touched.image fun x => (x, (t : ℤ))

/-- Insert one complete row `touched` at sweep time `t`. -/
@[expose] def addRow {n : ℕ} (points : History n) (touched : Finset (Fin n)) (t : ℕ) : History n :=
  points ∪ rowPoints touched t

@[simp] theorem mem_rowPoints {n : ℕ} {touched : Finset (Fin n)} {t : ℕ} {p : Point n} :
    p ∈ rowPoints touched t ↔ p.1 ∈ touched ∧ p.2 = (t : ℤ) := by
  simp only [rowPoints, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨hx, rfl⟩
  · rintro ⟨hx, ht⟩; exact ⟨p.1, hx, Prod.ext rfl ht.symm⟩

@[simp] theorem mem_addRow {n : ℕ} {points : History n} {touched : Finset (Fin n)} {t : ℕ}
    {p : Point n} : p ∈ addRow points touched t ↔ p ∈ points ∨ (p.1 ∈ touched ∧ p.2 = (t : ℤ)) := by
  simp [addRow]

@[simp] theorem card_rowPoints {n : ℕ} (touched : Finset (Fin n)) (t : ℕ) :
    (rowPoints touched t).card = touched.card :=
  Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

/-- Adding a fresh row `t` to a history strictly below `t` adds exactly `touched.card` points. -/
theorem card_addRow {n : ℕ} {points : History n} (touched : Finset (Fin n)) {t : ℕ}
    (below : HistoryBelow points t) :
    (addRow points touched t).card = points.card + touched.card := by
  rw [addRow, Finset.card_union_of_disjoint, card_rowPoints]
  exact Finset.disjoint_left.mpr fun p hp hr => ne_of_lt (below p hp) (mem_rowPoints.mp hr).2

/-- Batch row insertion and `updateHeights` preserve `Represents`. -/
theorem Represents.addRow_updateHeights {n : ℕ} {points : History n} {h : HeightState n}
    {touched : Finset (Fin n)} {t : ℕ} (rep : Represents points h) (fresh : FreshAt h t) :
    Represents (addRow points touched t) (updateHeights h touched t) := by
  constructor
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · by_cases hpx : p.1 ∈ touched
      · rw [updateHeights, ite_eq_left hpx]
        exact ((rep.1 p hp).trans_lt (fresh p.1)).le
      · simpa only [updateHeights, hpx, ite_false] using rep.1 p hp
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      simp [updateHeights, hx, rowHeight]
  · intro x hx
    by_cases hxt : x ∈ touched
    · exact ⟨(t : ℤ), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxt, rfl⟩),
        by simp [updateHeights, hxt, rowHeight]⟩
    · have hx' : h x ≠ ⊥ := by simpa only [updateHeights, hxt, ite_false] using hx
      obtain ⟨y, hym, hy⟩ := rep.2 x hx'
      exact ⟨y, Finset.mem_union_left _ hym, by simpa only [updateHeights, hxt, ite_false] using hy⟩

/-- Adding row `t` to a history below `t` yields a history below `t + 1`. -/
theorem addRow_historyBelow_succ {n : ℕ} {points : History n} {touched : Finset (Fin n)} {t : ℕ}
    (below : HistoryBelow points t) : HistoryBelow (addRow points touched t) (t + 1) := by
  intro p hp
  rcases mem_addRow.mp hp with hp | ⟨_, hr⟩
  · have := below p hp; omega
  · omega

/-- Accumulate an arbitrary chronological list of touched column sets starting at `startRow`. -/
@[expose] def historyFromTrace {n : ℕ} (initPoints : History n) (startRow : ℕ) :
    List (Finset (Fin n)) → History n
  | [] => initPoints
  | r :: rows => historyFromTrace (addRow initPoints r startRow) (startRow + 1) rows

/-- Exact membership characterization for `historyFromTrace`. -/
theorem mem_historyFromTrace {n : ℕ} (initPoints : History n) (startRow : ℕ)
    (rows : List (Finset (Fin n))) (p : Point n) :
    p ∈ historyFromTrace initPoints startRow rows ↔
      p ∈ initPoints ∨
        ∃ (k : ℕ) (hk : k < rows.length),
          p.1 ∈ rows[k]'hk ∧ p.2 = ((startRow + k : ℕ) : ℤ) := by
  induction rows generalizing initPoints startRow with
  | nil => simp [historyFromTrace]
  | cons r rows ih =>
    rw [historyFromTrace, ih]
    simp only [mem_addRow, List.length_cons]
    constructor
    · rintro ((hp | ⟨hp1, hp2⟩) | ⟨k, hk, hp1, hp2⟩)
      · exact .inl hp
      · exact .inr ⟨0, Nat.zero_lt_succ _, hp1, by simpa using hp2⟩
      · exact .inr ⟨k + 1, Nat.succ_lt_succ hk, hp1, by omega⟩
    · rintro (hp | ⟨k, hk, hp1, hp2⟩)
      · exact .inl (.inl hp)
      · cases k with
        | zero => exact .inl (.inr ⟨hp1, by simpa using hp2⟩)
        | succ k' => exact .inr ⟨k', Nat.lt_of_succ_lt_succ hk, hp1, by omega⟩

/-- Exact cardinality of `historyFromTrace` when `initPoints` lies strictly below `startRow`. -/
theorem card_historyFromTrace {n : ℕ} {points : History n} {startRow : ℕ}
    (below : HistoryBelow points startRow) (rows : List (Finset (Fin n))) :
    (historyFromTrace points startRow rows).card = points.card + traceCost rows := by
  induction rows generalizing points startRow with
  | nil => simp [historyFromTrace]
  | cons r rows ih =>
    rw [historyFromTrace, ih (addRow_historyBelow_succ below), card_addRow r below, traceCost_cons]
    omega

/-- Accumulate the point history of a Greedy run starting at `(points, heights, startRow)`. -/
@[expose] def accumulatedHistoryFrom {n : ℕ} (points : History n) (heights : HeightState n)
    (startRow : ℕ) (accesses : List (Fin n)) : History n :=
  historyFromTrace points startRow (runFrom heights startRow accesses).trace

@[simp] theorem accumulatedHistoryFrom_nil {n : ℕ} (points : History n) (heights : HeightState n)
    (startRow : ℕ) : accumulatedHistoryFrom points heights startRow [] = points := rfl

@[simp] theorem accumulatedHistoryFrom_cons {n : ℕ} (points : History n) (heights : HeightState n)
    (startRow : ℕ) (a : Fin n) (accesses : List (Fin n)) :
    accumulatedHistoryFrom points heights startRow (a :: accesses) =
      accumulatedHistoryFrom (addRow points (touchSet heights a) startRow)
        (greedyStep heights a startRow).heights (startRow + 1) accesses := rfl

theorem subset_accumulatedHistoryFrom {n : ℕ} (points : History n) (heights : HeightState n)
    (startRow : ℕ) (accesses : List (Fin n)) :
    points ⊆ accumulatedHistoryFrom points heights startRow accesses :=
  fun _ hp => (mem_historyFromTrace _ _ _ _).mpr (.inl hp)

theorem accumulatedHistoryFrom_historyBelow {n : ℕ} {points : History n} {heights : HeightState n}
    {startRow : ℕ} (accesses : List (Fin n)) (below : HistoryBelow points startRow) :
    HistoryBelow (accumulatedHistoryFrom points heights startRow accesses)
      (startRow + accesses.length) := by
  have hlen : ∀ (h : HeightState n) (t : ℕ) (xs : List (Fin n)),
      (runFrom h t xs).trace.length = xs.length := fun h t xs => by
    induction xs generalizing h t with
    | nil => rfl
    | cons a xs ih => simp [runFrom, ih]
  intro p hp
  rcases (mem_historyFromTrace _ _ _ _).mp hp with hp | ⟨k, hk, _, hrow⟩
  · have := below p hp; omega
  · rw [hlen] at hk; omega

/-- Total cardinality of `accumulatedHistoryFrom` equals initial points plus `traceCost`. -/
theorem card_accumulatedHistoryFrom {n : ℕ} {points : History n} {heights : HeightState n}
    {startRow : ℕ} (accesses : List (Fin n)) (below : HistoryBelow points startRow) :
    (accumulatedHistoryFrom points heights startRow accesses).card =
      points.card + traceCost (runFrom heights startRow accesses).trace :=
  card_historyFromTrace below _

/-- For a run starting at row `1` from `points` below row `1`, the nonpositive slice is `points`. -/
theorem filter_nonpositive_accumulatedHistoryFrom_one {n : ℕ} {points : History n}
    (heights : HeightState n) (accesses : List (Fin n)) (below : HistoryBelow points 1) :
    (accumulatedHistoryFrom points heights 1 accesses).filter (fun p => p.2 ≤ 0) = points := by
  ext p
  simp only [Finset.mem_filter, accumulatedHistoryFrom, mem_historyFromTrace]
  constructor
  · rintro ⟨hp | ⟨_, _, _, hr⟩, hle⟩
    · exact hp
    · omega
  · intro hp
    exact ⟨.inl hp, by have := below p hp; omega⟩

/-- Exact positive-row cardinality identity: a Greedy run starting at row `1` from any history
below row `1` produces exactly `positiveRowCostFrom heights accesses` positive-row points. -/
theorem card_positive_accumulatedHistoryFrom_one {n : ℕ} {points : History n}
    {heights : HeightState n} (accesses : List (Fin n)) (below : HistoryBelow points 1) :
    ((accumulatedHistoryFrom points heights 1 accesses).filter (fun p => 0 < p.2)).card =
      positiveRowCostFrom heights accesses := by
  have htotal := card_accumulatedHistoryFrom (heights := heights) accesses below
  have hpart := Finset.card_filter_add_card_filter_not
    (s := accumulatedHistoryFrom points heights 1 accesses) (p := fun p : Point n => 0 < p.2)
  have hnonpos :
      (accumulatedHistoryFrom points heights 1 accesses).filter (fun p => ¬ 0 < p.2) = points := by
    convert filter_nonpositive_accumulatedHistoryFrom_one heights accesses below using 2 with p
    omega
  rw [hnonpos] at hpart
  unfold positiveRowCostFrom
  omega

end Cslib.DataStructure.SplayTree.Geometry
