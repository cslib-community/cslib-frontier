/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.Basic
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.ColumnPattern
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Foundations.Combinatorics.ConflictDeletion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Column-pattern inflation and half-open slab capture with conflict deletion

This module defines the inflation of an outer permutation `π` by a column pattern `Q`, proves
that capturing every inflated block inside a half-open source-time slab yields an occurrence of
`π`, associates virtual rows with occupied marker columns, and combines `Cslib.ConflictDeletion`
with `columnMatrixWeight_le_rectangular` to bound markers obeying a local slab-capture-or-conflict
dichotomy.

## Main definitions

* `Cslib.PermutationPattern.columnPatternInflation`: replace each point of `π` by a block `Q`.
* `Cslib.PermutationPattern.markerColumns`: row-indexed column sets for a finite marker family.
* `Cslib.PermutationPattern.ColumnPatternSlabCaptureOrConflict`: local dichotomy yielding either
  a captured original point or a monochromatic conflict at a designated marker.

## Main results

* `Cslib.PermutationPattern.columnPatternInflation_apply_pair`: block evaluation identity for
  `columnPatternInflation`.
* `Cslib.PermutationPattern.card_markers_le_of_slab_capture_or_conflict`: rectangular marker
  count bound combining conflict deletion and column-pattern avoidance.
-/

public section

namespace Cslib.PermutationPattern

open Cslib.ConflictDeletion

/-! ### Column-pattern inflation -/

/-- Replace the point in outer column `j` by `Q` in row block `π.symm j`. Column blocks have
width `a`, and row blocks have height `h`. -/
@[expose] def columnPatternInflation {k h a : ℕ} (π : Equiv.Perm (Fin k))
    (Q : Fin a → Fin h) : Fin (k * a) → Fin (k * h) :=
  fun x => finProdFinEquiv
    (π.symm (finProdFinEquiv.symm x).1, Q (finProdFinEquiv.symm x).2)

@[simp] theorem columnPatternInflation_apply_pair {k h a : ℕ}
    (π : Equiv.Perm (Fin k)) (Q : Fin a → Fin h) (i : Fin k) (b : Fin a) :
    columnPatternInflation π Q (finProdFinEquiv (π i, b)) =
      finProdFinEquiv (i, Q b) := by
  simp [columnPatternInflation]

private theorem columnPatternBlock_strictMono {k a : ℕ} (i : Fin k) :
    StrictMono (fun b : Fin a => finProdFinEquiv (i, b)) := by
  intro b c hbc
  change b.val + a * i.val < c.val + a * i.val
  exact Nat.add_lt_add_right hbc _

private theorem columnPatternBlock_separated {k a : ℕ} {i j : Fin k}
    (hij : i < j) (b c : Fin a) :
    finProdFinEquiv (i, b) < finProdFinEquiv (j, c) := by
  change b.val + a * i.val < c.val + a * j.val
  have hbij : i.val + 1 ≤ j.val := hij
  have hscaled := Nat.mul_le_mul_left a hbij
  have hb := b.isLt
  nlinarith

/-! ### Half-open source-time slab capture -/

private def ColumnPatternSlabCapture {α β V : Type*}
    [Preorder β] [Preorder V]
    {h a c : ℕ} [NeZero h] [NeZero a]
    (Q : Fin a → Fin h) (keyBand : α → Fin c) (bandEnd : V → β)
    (rows : Finset V) (mat : V → Finset (Fin c)) (originals : Finset (α × β)) : Prop :=
  ∀ (rs : Fin h → V) (cs : Fin a → Fin c),
    StrictMono rs → StrictMono cs → (∀ i, rs i ∈ rows) → (∀ j, cs j ∈ mat (rs (Q j))) →
    ∃ p ∈ originals, cs ⊥ ≤ keyBand p.1 ∧ keyBand p.1 ≤ cs ⊤ ∧
      bandEnd (rs ⊥) < p.2 ∧ p.2 ≤ bandEnd (rs ⊤)

private theorem containsPermutation_of_columnInflation_slabCapture
    {α β V : Type*}
    [LinearOrder α] [Preorder β] [Preorder V]
    {k h a c : ℕ} [NeZero h] [NeZero a]
    {π : Equiv.Perm (Fin k)} {Q : Fin a → Fin h}
    {keyBand : α → Fin c} {bandEnd : V → β}
    {rows : Finset V} {mat : V → Finset (Fin c)} {originals : Finset (α × β)}
    (hkey : Monotone keyBand) (hend : Monotone bandEnd)
    (hcap : ColumnPatternSlabCapture Q keyBand bandEnd rows mat originals)
    (h : ContainsColumnPattern (columnPatternInflation π Q) rows mat) :
    ContainsPermutation π originals := by
  classical
  obtain ⟨rs, cs, hr, hc, hrs, hmem⟩ := h
  have hblocks (i : Fin k) : ∃ p ∈ originals,
      cs (finProdFinEquiv (π i, (⊥ : Fin a))) ≤ keyBand p.1 ∧
      keyBand p.1 ≤ cs (finProdFinEquiv (π i, (⊤ : Fin a))) ∧
      bandEnd (rs (finProdFinEquiv (i, (⊥ : Fin h)))) < p.2 ∧
      p.2 ≤ bandEnd (rs (finProdFinEquiv (i, (⊤ : Fin h)))) := by
    apply hcap (fun b => rs (finProdFinEquiv (i, b)))
      (fun b => cs (finProdFinEquiv (π i, b)))
      (hr.comp (columnPatternBlock_strictMono i))
      (hc.comp (columnPatternBlock_strictMono (π i)))
      (fun b => hrs _)
    intro b
    simpa only [columnPatternInflation_apply_pair] using hmem (finProdFinEquiv (π i, b))
  choose p hp hcl hcu hrl hru using hblocks
  refine ⟨fun i => (p i).2, fun j => (p (π.symm j)).1, ?_, ?_, ?_⟩
  · intro i j hij
    have hends := hend (hr (columnPatternBlock_separated hij ⊤ ⊥)).le
    exact lt_of_le_of_lt (hru i) (lt_of_le_of_lt hends (hrl j))
  · intro i j hij
    have hupper := hcu (π.symm i)
    have hlower := hcl (π.symm j)
    simp only [π.apply_symm_apply] at hupper hlower
    have hband : keyBand (p (π.symm i)).1 < keyBand (p (π.symm j)).1 :=
      lt_of_le_of_lt hupper (lt_of_lt_of_le
        (hc (columnPatternBlock_separated hij ⊤ ⊥)) hlower)
    exact lt_of_not_ge fun hrev => (not_le_of_gt hband) (hkey hrev)
  · intro i
    simpa only [π.symm_apply_apply, Prod.eta] using hp i

private theorem avoids_columnInflation_of_slabCapture
    {α β V : Type*}
    [LinearOrder α] [Preorder β] [Preorder V]
    {k h a c : ℕ} [NeZero h] [NeZero a]
    {π : Equiv.Perm (Fin k)} {Q : Fin a → Fin h}
    {keyBand : α → Fin c} {bandEnd : V → β}
    {rows : Finset V} {mat : V → Finset (Fin c)} {originals : Finset (α × β)}
    (hkey : Monotone keyBand) (hend : Monotone bandEnd)
    (hcap : ColumnPatternSlabCapture Q keyBand bandEnd rows mat originals)
    (havoid : AvoidsPermutation π originals) :
    AvoidsColumnPattern (columnPatternInflation π Q) rows mat :=
  fun h => havoid (containsPermutation_of_columnInflation_slabCapture hkey hend hcap h)

/-! ### Marker column sets, matrix weight, and conflict deletion -/

/-- Column labels occupied on a given virtual row by a finite marker set. -/
@[expose] def markerColumns {M R : Type*} [DecidableEq R] {c : ℕ}
    (T : Finset M) (row : M → R) (column : M → Fin c) (r : R) : Finset (Fin c) :=
  (T.filter fun m => row m = r).image column

private theorem columnMatrixWeight_markerColumns {M R : Type*}
    [DecidableEq R] {c : ℕ} (T : Finset M) (rows : Finset R)
    (row : M → R) (column : M → Fin c)
    (hinj : Function.Injective fun m => (column m, row m))
    (hrows : ∀ m ∈ T, row m ∈ rows) :
    columnMatrixWeight rows (markerColumns T row column) = T.card := by
  classical
  unfold columnMatrixWeight
  have hcard : ∀ r ∈ rows, (markerColumns T row column r).card =
      (T.filter fun m => row m = r).card := by
    intro r _
    apply Finset.card_image_iff.mpr
    intro m hm n hn hcol
    exact hinj (Prod.ext hcol ((Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hn).2.symm))
  calc
    _ = ∑ r ∈ rows, (T.filter fun m => row m = r).card := Finset.sum_congr rfl hcard
    _ = T.card := (Finset.card_eq_sum_card_fiberwise hrows).symm

/-- The local geometric alternative supplied by one ordered pattern occurrence. A conflict's
endpoints are selected rows and its designated marker is one of the required entries. -/
@[expose] def ColumnPatternSlabCaptureOrConflict {α β V M I : Type*}
    [Preorder β] [Preorder V] [Fintype M] [DecidableEq V]
    {h a c : ℕ} [NeZero h] [NeZero a]
    (Q : Fin a → Fin h) (keyBand : α → Fin c) (bandEnd : V → β)
    (originals : Finset (α × β)) (row : M → V) (column : M → Fin c)
    (edge : I → V × V) (head : I → M) : Prop :=
  ∀ (rows : Fin h → V) (cols : Fin a → Fin c),
    StrictMono rows → StrictMono cols →
    (∀ j, cols j ∈ markerColumns Finset.univ row column (rows (Q j))) →
    (∃ p ∈ originals, cols ⊥ ≤ keyBand p.1 ∧ keyBand p.1 ≤ cols ⊤ ∧
      bandEnd (rows ⊥) < p.2 ∧ p.2 ≤ bandEnd (rows ⊤)) ∨
    ∃ i, (∃ u, (edge i).1 = rows u) ∧ (∃ v, (edge i).2 = rows v) ∧
      ∃ j, column (head i) = cols j ∧ row (head i) = rows (Q j)

private theorem slabCapture_conflictSurvivors {α β V M I : Type*}
    [Preorder β] [LinearOrder V]
    [Fintype V] [Fintype M] [Fintype I] [DecidableEq M]
    {h a c q : ℕ} [NeZero h] [NeZero a]
    {Q : Fin a → Fin h} {keyBand : α → Fin c} {bandEnd : V → β}
    {originals : Finset (α × β)}
    (row : M → V) (column : M → Fin c) (edge : I → V × V) (head : I → M)
    (hinj : Function.Injective fun m => (column m, row m))
    (hlocal : ColumnPatternSlabCaptureOrConflict Q keyBand bandEnd originals row column edge head)
    (colour : V → Fin q) (b : Fin q) :
    ColumnPatternSlabCapture Q keyBand bandEnd
      (markersInColour (fun v : V => v) colour b)
      (markerColumns (conflictSurvivors row edge head colour b) row column) originals := by
  classical
  intro rs cs hr hc hrs hmem
  have horiginal : ∀ j, cs j ∈ markerColumns Finset.univ row column (rs (Q j)) := by
    intro j
    obtain ⟨m, hm, hmcol⟩ := Finset.mem_image.mp (hmem j)
    have hmrow := (Finset.mem_filter.mp hm).2
    exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmrow⟩, hmcol⟩
  have hrowColour : ∀ u, colour (rs u) = b := fun u => (Finset.mem_filter.mp (hrs u)).2
  rcases hlocal rs cs hr hc horiginal with hcapture | hconflict
  · exact hcapture
  · obtain ⟨i, ⟨u, hu⟩, ⟨v, hv⟩, j, hcol, hrow⟩ := hconflict
    have hi : i ∈ conflictsInColour edge colour b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu]; exact hrowColour u,
        by rw [hv]; exact hrowColour v⟩
    obtain ⟨m, hm, hmcol⟩ := Finset.mem_image.mp (hmem j)
    obtain ⟨hmS, hmrow⟩ := Finset.mem_filter.mp hm
    have heq : m = head i := hinj (Prod.ext (hmcol.trans hcol.symm) (hmrow.trans hrow.symm))
    have hdeleted : head i ∈ (conflictsInColour edge colour b).image head :=
      Finset.mem_image.mpr ⟨i, hi, rfl⟩
    exact ((Finset.mem_sdiff.mp hmS).2 (heq ▸ hdeleted)).elim

/-- The marker estimate using a local half-open-time rule. All matrix avoidance, finite colouring,
and deletion steps are discharged here. -/
theorem card_markers_le_of_slab_capture_or_conflict {α β V M I : Type*}
    [LinearOrder α] [Preorder β] [LinearOrder V]
    [Fintype V] [Fintype M] [Fintype I]
    {k h a c q : ℕ} [NeZero h] [NeZero a]
    (π : Equiv.Perm (Fin k)) (Q : Fin a → Fin h)
    {keyBand : α → Fin c} {bandEnd : V → β} {originals : Finset (α × β)}
    (hkey : Monotone keyBand) (hend : Monotone bandEnd)
    (havoid : AvoidsPermutation π originals)
    (row : M → V) (column : M → Fin c) (edge : I → V × V) (head : I → M)
    (hinj : Function.Injective fun m => (column m, row m))
    (hlocal : ColumnPatternSlabCaptureOrConflict Q keyBand bandEnd originals row column edge head)
    (hloop : ∀ i, (edge i).1 ≠ (edge i).2)
    (hq : 0 < q) (hconflicts : Fintype.card I ≤ q * Fintype.card V) :
    Fintype.card M ≤ (columnPatternRectangularConstant (k * h) (k * a) + 1) *
      Fintype.card V + q *
        (columnPatternRectangularConstant (k * h) (k * a) * c *
          (Nat.log 2 c + 1) ^ (k * a - 1)) := by
  classical
  apply card_markers_le_of_conflict_bound row edge head hloop hq hconflicts
  intro colour b
  let S := conflictSurvivors row edge head colour b
  let rows := markersInColour (fun v : V => v) colour b
  have hcap := slabCapture_conflictSurvivors row column edge head hinj hlocal colour b
  have havoid' := avoids_columnInflation_of_slabCapture (π := π) hkey hend hcap havoid
  have hrowS : ∀ m ∈ S, row m ∈ rows := fun m hm =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2⟩
  have hweight := columnMatrixWeight_markerColumns S rows row column hinj hrowS
  have hbound := columnMatrixWeight_le_rectangular
    (columnPatternInflation π Q) rows (markerColumns S row column) havoid'
  rw [hweight, Nat.log2_eq_log_two] at hbound
  calc
    S.card ≤ columnPatternRectangularConstant (k * h) (k * a) *
      (rows.card + c * (Nat.log 2 c + 1) ^ (k * a - 1)) := hbound
    _ = _ := by ring

end Cslib.PermutationPattern
