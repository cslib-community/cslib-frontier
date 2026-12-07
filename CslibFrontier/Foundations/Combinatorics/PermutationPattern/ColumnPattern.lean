/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rectangular extremal bounds for single-entry-per-column patterns

A *column pattern* `p : Fin a → Fin h` assigns one required row index to each of `a` pattern
columns. Repeated row values are allowed, and rows outside `Set.range p` remain part of every
containment witness, so restricting host rows never silently discards empty pattern rows.

Splitting the columns of a dyadic-width host matrix `M : α → Finset (Fin (2 ^ j))` in half and
partitioning the ambient row set `R : Finset α` into left-only, right-only, and crossing rows
yields an explicit rectangular weight bound `O_{h,a}(|R| + c (log₂ c + 1) ^ (a - 1))` whose
coefficient on `|R|` is independent of the host width `c`. The degenerate case `a = 0` holds
unconditionally as well, since avoiding an empty-column pattern forces `|R| < h`.

## Main definitions

* `Cslib.PermutationPattern.ContainsColumnPatternInSet`,
  `Cslib.PermutationPattern.AvoidsColumnPatternInSet`: point-set containment and avoidance for a
  column pattern `p : Fin a → Fin h`.
* `Cslib.PermutationPattern.ContainsColumnPattern`,
  `Cslib.PermutationPattern.AvoidsColumnPattern`: row-indexed binary matrix containment and
  avoidance relative to an explicit ambient row set `R : Finset α`.
* `Cslib.PermutationPattern.columnMatrixWeight`: total number of entries of `M` across `R`.
* `Cslib.PermutationPattern.columnPatternConstant`,
  `Cslib.PermutationPattern.columnPatternRectangularConstant`: explicit dyadic and general
  rectangular bound coefficients.

## Main results

* `Cslib.PermutationPattern.containsColumnPatternInSet_symm_iff`: for a permutation `p`,
  `ContainsColumnPatternInSet p.symm S ↔ ContainsPermutation p S`.
* `Cslib.PermutationPattern.columnMatrixWeight_le_linear_log`: rectangular weight bound for
  `a + 1` pattern columns.
* `Cslib.PermutationPattern.columnMatrixWeight_le_rectangular`: unified rectangular weight bound
  for all `a : ℕ`.
-/

public section

namespace Cslib.PermutationPattern

/-! ### Point-set and row-indexed column patterns -/

/-- Point-set containment of a column pattern `p : Fin a → Fin h`. The selected row map spans all
`h` pattern rows, including rows outside `Set.range p`. -/
@[expose] def ContainsColumnPatternInSet {α β : Type*} [Preorder α] [Preorder β]
    {h a : ℕ} (p : Fin a → Fin h) (S : Finset (α × β)) : Prop :=
  ∃ (rows : Fin h → β) (cols : Fin a → α),
    StrictMono rows ∧ StrictMono cols ∧ ∀ i, (cols i, rows (p i)) ∈ S

/-- Point-set avoidance of a column pattern `p : Fin a → Fin h`. -/
@[expose] def AvoidsColumnPatternInSet {α β : Type*} [Preorder α] [Preorder β]
    {h a : ℕ} (p : Fin a → Fin h) (S : Finset (α × β)) : Prop :=
  ¬ ContainsColumnPatternInSet p S

/-- Permutation containment coincides with column-pattern containment of the inverse map. -/
theorem containsColumnPatternInSet_symm_iff {α β : Type*} [Preorder α] [Preorder β]
    {k : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (α × β)) :
    ContainsColumnPatternInSet p.symm S ↔ ContainsPermutation p S := by
  constructor
  · rintro ⟨rows, cols, hr, hc, hmem⟩
    exact ⟨rows, cols, hr, hc, fun i => by simpa only [p.symm_apply_apply] using hmem (p i)⟩
  · rintro ⟨r, c, hr, hc, hmem⟩
    exact ⟨r, c, hr, hc, fun j => by simpa only [p.apply_symm_apply] using hmem (p.symm j)⟩

/-- Row-indexed containment of `p : Fin a → Fin h` in `M : α → Finset (Fin c)` over ambient row
set `R : Finset α`, including any empty pattern rows in `Fin h`. -/
@[expose] def ContainsColumnPattern {α : Type*} [Preorder α] {h a c : ℕ}
    (p : Fin a → Fin h) (R : Finset α) (M : α → Finset (Fin c)) : Prop :=
  ∃ (rows : Fin h → α) (cols : Fin a → Fin c),
    StrictMono rows ∧ StrictMono cols ∧ (∀ i, rows i ∈ R) ∧
      ∀ i, cols i ∈ M (rows (p i))

/-- Avoidance of `p : Fin a → Fin h` in `M` over ambient row set `R`. -/
@[expose] def AvoidsColumnPattern {α : Type*} [Preorder α] {h a c : ℕ}
    (p : Fin a → Fin h) (R : Finset α) (M : α → Finset (Fin c)) : Prop :=
  ¬ ContainsColumnPattern p R M

/-- Total number of `1`-entries of `M` across the rows in `R`. -/
@[expose] def columnMatrixWeight {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin c)) : ℕ :=
  ∑ u ∈ R, (M u).card

/-- Column-pattern containment is monotone in both the ambient row set and row supports. -/
theorem containsColumnPattern_mono {α : Type*} [Preorder α] {h a c : ℕ}
    {p : Fin a → Fin h} {R T : Finset α} {M N : α → Finset (Fin c)}
    (hRT : R ⊆ T) (hMN : ∀ u ∈ R, M u ⊆ N u)
    (hp : ContainsColumnPattern p R M) : ContainsColumnPattern p T N := by
  obtain ⟨rows, cols, hr, hc, hrows, hmem⟩ := hp
  exact ⟨rows, cols, hr, hc, fun i => hRT (hrows i), fun i => hMN _ (hrows _) (hmem i)⟩

/-- Restricting the ambient row set preserves column-pattern avoidance. -/
theorem avoidsColumnPattern_restrict_rows {α : Type*} [Preorder α] {h a c : ℕ}
    {p : Fin a → Fin h} {R T : Finset α} {M : α → Finset (Fin c)}
    (hTR : T ⊆ R) (hp : AvoidsColumnPattern p R M) : AvoidsColumnPattern p T M :=
  fun h => hp (containsColumnPattern_mono hTR (fun _ _ => Finset.Subset.refl _) h)

/-- Ordered column embeddings preserve and reflect column-pattern containment. -/
theorem containsColumnPattern_image_iff {α : Type*} [Preorder α] {h a c d : ℕ}
    (p : Fin a → Fin h) (R : Finset α) (M : α → Finset (Fin c)) (f : Fin c ↪o Fin d) :
    ContainsColumnPattern p R (fun u => (M u).image f) ↔ ContainsColumnPattern p R M := by
  constructor
  · rintro ⟨rows, cols, hr, hc, hrows, hmem⟩
    choose col hcol hmap using fun i => Finset.mem_image.mp (hmem i)
    refine ⟨rows, col, hr, fun i j hij => f.lt_iff_lt.mp ?_, hrows, hcol⟩
    rw [hmap, hmap]
    exact hc hij
  · rintro ⟨rows, cols, hr, hc, hrows, hmem⟩
    exact ⟨rows, f ∘ cols, hr, f.strictMono.comp hc, hrows,
      fun i => Finset.mem_image.mpr ⟨cols i, hmem i, rfl⟩⟩

/-- Injective column embeddings preserve `columnMatrixWeight`. -/
theorem columnMatrixWeight_image {α : Type*} {c d : ℕ}
    (R : Finset α) (M : α → Finset (Fin c)) (f : Fin c ↪ Fin d) :
    columnMatrixWeight R (fun u => (M u).image f) = columnMatrixWeight R M :=
  Finset.sum_congr rfl fun _ _ => Finset.card_image_of_injective _ f.injective

/-- Trivial area upper bound `columnMatrixWeight R M ≤ R.card * c`. -/
theorem columnMatrixWeight_le_rows_mul_columns {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin c)) :
    columnMatrixWeight R M ≤ R.card * c :=
  (Finset.sum_le_sum fun u _ => (Finset.card_le_univ (M u)).trans_eq (Fintype.card_fin c)).trans_eq
    (by simp)

/-! ### Private dyadic half-splitting helpers -/

private theorem nonempty_rows_lt_of_avoids_single_column {α : Type*} [LinearOrder α]
    {h c : ℕ} (p : Fin 1 → Fin h) (R : Finset α) (M : α → Finset (Fin c))
    (havoid : AvoidsColumnPattern p R M) :
    (R.filter fun u => (M u).Nonempty).card < h := by
  by_contra hnot
  obtain ⟨T, hTR, hT⟩ := Finset.exists_subset_card_eq (le_of_not_gt hnot)
  let rows := T.orderEmbOfFin hT
  have hrowT : ∀ i, rows i ∈ T := fun i => T.orderEmbOfFin_mem hT i
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hTR (hrowT (p 0)))).2
  exact havoid ⟨rows, fun _ => x, rows.strictMono,
    fun i j hij => (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim,
    fun i => (Finset.mem_filter.mp (hTR (hrowT i))).1,
    fun i => by simpa only [Subsingleton.elim i 0] using hx⟩

private theorem columnMatrixWeight_le_of_avoids_single_column {α : Type*} [LinearOrder α]
    {h c : ℕ} (p : Fin 1 → Fin h) (R : Finset α) (M : α → Finset (Fin c))
    (havoid : AvoidsColumnPattern p R M) :
    columnMatrixWeight R M ≤ (h - 1) * c := by
  have heq : columnMatrixWeight R M =
      columnMatrixWeight (R.filter fun u => (M u).Nonempty) M := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
    have hempty : M u = ∅ := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hu, Finset.ne_empty_iff_nonempty.mp hne⟩)
    simp [hempty]
  have hactive := nonempty_rows_lt_of_avoids_single_column p R M havoid
  rw [heq]
  exact (columnMatrixWeight_le_rows_mul_columns _ _).trans (Nat.mul_le_mul_right c (by omega))

private def columnLeft {α : Type*} {c : ℕ} (M : α → Finset (Fin (c + c)))
    (u : α) : Finset (Fin c) :=
  Finset.univ.filter fun x => Fin.castAdd c x ∈ M u

private def columnRight {α : Type*} {c : ℕ} (M : α → Finset (Fin (c + c)))
    (u : α) : Finset (Fin c) :=
  Finset.univ.filter fun x => Fin.natAdd c x ∈ M u

private theorem mem_columnLeft {α : Type*} {c : ℕ} {M : α → Finset (Fin (c + c))}
    {u : α} {x : Fin c} : x ∈ columnLeft M u ↔ Fin.castAdd c x ∈ M u := by
  simp [columnLeft]

private theorem mem_columnRight {α : Type*} {c : ℕ} {M : α → Finset (Fin (c + c))}
    {u : α} {x : Fin c} : x ∈ columnRight M u ↔ Fin.natAdd c x ∈ M u := by
  simp [columnRight]

private def columnLocalLeft {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) : Finset α :=
  R.filter fun u => columnRight M u = ∅

private def columnLocalRight {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) : Finset α :=
  R.filter fun u => (columnRight M u).Nonempty ∧ columnLeft M u = ∅

private def columnGlobalRows {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) : Finset α :=
  R.filter fun u => (columnLeft M u).Nonempty ∧ (columnRight M u).Nonempty

private theorem card_columnLeft_add_card_columnRight {α : Type*} {c : ℕ}
    (M : α → Finset (Fin (c + c))) (u : α) :
    (columnLeft M u).card + (columnRight M u).card = (M u).card := by
  have heq : M u = (columnLeft M u).image (Fin.castAdd c) ∪
      (columnRight M u).image (Fin.natAdd c) := by
    ext x
    constructor
    · intro hx
      by_cases hxc : x.val < c
      · let y : Fin c := ⟨x.val, hxc⟩
        have hyx : Fin.castAdd c y = x := Fin.ext rfl
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, ?_, hyx⟩)
        simpa only [columnLeft, Finset.mem_filter, Finset.mem_univ, true_and, hyx] using hx
      · let y : Fin c := ⟨x.val - c, by have := x.isLt; omega⟩
        have hyx : Fin.natAdd c y = x := Fin.ext (by dsimp [y]; omega)
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, ?_, hyx⟩)
        simpa only [columnRight, Finset.mem_filter, Finset.mem_univ, true_and, hyx] using hx
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hy).2
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hy).2
  have hdis : Disjoint ((columnLeft M u).image (Fin.castAdd c))
      ((columnRight M u).image (Fin.natAdd c)) :=
    Finset.disjoint_left.mpr fun _ hxl hxr => by
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hxl
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hxr
      have hval := congrArg Fin.val (hy.trans hz.symm)
      have := y.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
  rw [heq, Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (Fin.strictMono_castAdd c).injective,
    Finset.card_image_of_injective _ (Fin.strictMono_natAdd c).injective]

private theorem column_row_partition_card {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) :
    (columnLocalLeft R M).card + (columnLocalRight R M).card +
      (columnGlobalRows R M).card = R.card := by
  simp only [Finset.card_eq_sum_ones, columnLocalLeft, columnLocalRight,
    columnGlobalRows, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hr : columnRight M u = ∅
  · simp [hr]
  · have hrn := Finset.ne_empty_iff_nonempty.mp hr
    by_cases hl : columnLeft M u = ∅
    · simp [hr, hrn, hl]
    · simp [hr, hrn, hl, Finset.ne_empty_iff_nonempty.mp hl]

private theorem columnMatrixWeight_partition {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) :
    columnMatrixWeight R M =
      columnMatrixWeight (columnLocalLeft R M) (columnLeft M) +
      columnMatrixWeight (columnLocalRight R M) (columnRight M) +
      columnMatrixWeight (columnGlobalRows R M) (columnLeft M) +
      columnMatrixWeight (columnGlobalRows R M) (columnRight M) := by
  have hsplit : columnMatrixWeight R M =
      columnMatrixWeight R (columnLeft M) + columnMatrixWeight R (columnRight M) := by
    unfold columnMatrixWeight
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => (card_columnLeft_add_card_columnRight M u).symm
  rw [hsplit]
  simp only [columnMatrixWeight, columnLocalLeft, columnLocalRight,
    columnGlobalRows, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hr : columnRight M u = ∅
  · simp [hr]
  · have hrn := Finset.ne_empty_iff_nonempty.mp hr
    by_cases hl : columnLeft M u = ∅
    · simp [hr, hrn, hl]
    · simp [hr, hrn, hl, Finset.ne_empty_iff_nonempty.mp hl]

private theorem avoidsColumnPattern_dropLast_on_global {α : Type*} [Preorder α]
    {h a c : ℕ} (p : Fin (a + 1) → Fin h) (R : Finset α)
    (M : α → Finset (Fin (c + c))) (havoid : AvoidsColumnPattern p R M) :
    AvoidsColumnPattern (fun i => p i.castSucc) (columnGlobalRows R M) (columnLeft M) := by
  rintro ⟨rows, cols, hr, hc, hrows, hmem⟩
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hrows (p (Fin.last a)))).2.2
  refine havoid ⟨rows, Fin.snoc (fun i => Fin.castAdd c (cols i)) (Fin.natAdd c x),
    hr, ?_, fun i => (Finset.mem_filter.mp (hrows i)).1, ?_⟩
  · intro i j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · refine Fin.lastCases (fun h => (lt_irrefl _ h).elim) (fun i' _ => ?_) i
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      change (cols i').val < c + x.val
      omega
    · refine Fin.lastCases
        (fun h => (not_lt_of_ge j'.castSucc.le_last h).elim) (fun i' h => ?_) i
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact (Fin.strictMono_castAdd c) (hc (Fin.castSucc_lt_castSucc_iff.mp h))
  · intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simpa only [Fin.snoc_last] using (Finset.mem_filter.mp hx).2
    · simpa only [Fin.snoc_castSucc] using (Finset.mem_filter.mp (hmem i')).2

private theorem avoidsColumnPattern_dropFirst_on_global {α : Type*} [Preorder α]
    {h a c : ℕ} (p : Fin (a + 1) → Fin h) (R : Finset α)
    (M : α → Finset (Fin (c + c))) (havoid : AvoidsColumnPattern p R M) :
    AvoidsColumnPattern (fun i => p i.succ) (columnGlobalRows R M) (columnRight M) := by
  rintro ⟨rows, cols, hr, hc, hrows, hmem⟩
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hrows (p 0))).2.1
  refine havoid ⟨rows, Fin.cons (Fin.castAdd c x) (fun i => Fin.natAdd c (cols i)),
    hr, ?_, fun i => (Finset.mem_filter.mp (hrows i)).1, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun j' _ => ?_) j
      rw [Fin.cons_zero, Fin.cons_succ]
      change x.val < c + (cols j').val
      omega
    · refine Fin.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun j' h => ?_) j
      rw [Fin.cons_succ, Fin.cons_succ]
      exact (Fin.strictMono_natAdd c) (hc (Fin.succ_lt_succ_iff.mp h))
  · intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simpa only [Fin.cons_zero] using (Finset.mem_filter.mp hx).2
    · simpa only [Fin.cons_succ] using (Finset.mem_filter.mp (hmem i')).2

private def columnDyadicWidth : ℕ → ℕ
  | 0 => 1
  | j + 1 => columnDyadicWidth j + columnDyadicWidth j

private theorem columnDyadicWidth_eq_two_pow (j : ℕ) : columnDyadicWidth j = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [columnDyadicWidth, ih, pow_succ, Nat.mul_two]

/-! ### Explicit constants and rectangular bounds -/

/-- Explicit dyadic-width coefficient uniform over all column patterns `Fin a → Fin h`. -/
@[expose] def columnPatternConstant (h a : ℕ) : ℕ := 2 ^ a * (h + 1)

/-- Explicit rectangular-bound coefficient after padding an arbitrary width to a power of two. -/
@[expose] def columnPatternRectangularConstant (h a : ℕ) : ℕ :=
  2 ^ a * columnPatternConstant h a

private theorem columnMatrixWeight_le_dyadic_step {α : Type*} [LinearOrder α]
    {h a j : ℕ} {R : Finset α}
    {M : α → Finset (Fin (columnDyadicWidth (j + 1)))}
    (hLL : columnMatrixWeight (columnLocalLeft R M) (columnLeft M) ≤
      columnPatternConstant h (a + 2) *
        ((columnLocalLeft R M).card + columnDyadicWidth j * (j + 1) ^ (a + 1)))
    (hQR : columnMatrixWeight (columnLocalRight R M) (columnRight M) ≤
      columnPatternConstant h (a + 2) *
        ((columnLocalRight R M).card + columnDyadicWidth j * (j + 1) ^ (a + 1)))
    (hGL : columnMatrixWeight (columnGlobalRows R M) (columnLeft M) ≤
      columnPatternConstant h (a + 1) *
        ((columnGlobalRows R M).card + columnDyadicWidth j * (j + 1) ^ a))
    (hGR : columnMatrixWeight (columnGlobalRows R M) (columnRight M) ≤
      columnPatternConstant h (a + 1) *
        ((columnGlobalRows R M).card + columnDyadicWidth j * (j + 1) ^ a)) :
    columnMatrixWeight R M ≤
      columnPatternConstant h (a + 2) *
        (R.card + columnDyadicWidth (j + 1) * (j + 2) ^ (a + 1)) := by
  have hcard := column_row_partition_card R M
  have hcoef : columnPatternConstant h (a + 2) = 2 * columnPatternConstant h (a + 1) := by
    simp only [columnPatternConstant, pow_succ]; ring
  have hcoefle : columnPatternConstant h (a + 1) ≤ columnPatternConstant h (a + 2) := by omega
  have hpoly : (j + 1) ^ (a + 1) + (j + 1) ^ a ≤ (j + 2) ^ (a + 1) := calc
    _ = (j + 2) * (j + 1) ^ a := by ring
    _ ≤ (j + 2) * (j + 2) ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) a)
    _ = (j + 2) ^ (a + 1) := by ring
  let w := columnDyadicWidth j
  calc
    columnMatrixWeight R M
      = columnMatrixWeight (columnLocalLeft R M) (columnLeft M) +
        columnMatrixWeight (columnLocalRight R M) (columnRight M) +
        columnMatrixWeight (columnGlobalRows R M) (columnLeft M) +
        columnMatrixWeight (columnGlobalRows R M) (columnRight M) :=
          columnMatrixWeight_partition R M
    _ ≤ columnPatternConstant h (a + 2) *
          ((columnLocalLeft R M).card + (columnLocalRight R M).card +
            (columnGlobalRows R M).card) +
        columnPatternConstant h (a + 2) * (w + w) * (j + 1) ^ (a + 1) +
        columnPatternConstant h (a + 1) * (w + w) * (j + 1) ^ a := by
          have := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hLL hQR) hGL) hGR
          rw [hcoef] at this ⊢; linarith
    _ ≤ columnPatternConstant h (a + 2) * R.card +
        columnPatternConstant h (a + 2) * (w + w) * (j + 1) ^ (a + 1) +
        columnPatternConstant h (a + 2) * (w + w) * (j + 1) ^ a := by
          rw [hcard]
          exact Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoefle)) _
    _ = columnPatternConstant h (a + 2) *
        (R.card + (w + w) * ((j + 1) ^ (a + 1) + (j + 1) ^ a)) := by ring
    _ ≤ columnPatternConstant h (a + 2) * (R.card + (w + w) * (j + 2) ^ (a + 1)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hpoly) _)

private theorem columnMatrixWeight_le_dyadic {α : Type*} [LinearOrder α] (h a : ℕ) :
    ∀ (j : ℕ) (p : Fin (a + 1) → Fin h) (R : Finset α)
      (M : α → Finset (Fin (columnDyadicWidth j))),
      AvoidsColumnPattern p R M →
        columnMatrixWeight R M ≤ columnPatternConstant h (a + 1) *
          (R.card + columnDyadicWidth j * (j + 1) ^ a) := by
  induction a with
  | zero =>
    intro j p R M havoid
    have hbase := columnMatrixWeight_le_of_avoids_single_column p R M havoid
    have hcoef : h - 1 ≤ columnPatternConstant h 1 := by
      simp only [columnPatternConstant, pow_one]; omega
    simpa only [Nat.pow_zero, Nat.mul_one] using hbase.trans <|
      (Nat.mul_le_mul_right _ hcoef).trans <|
        Nat.mul_le_mul_left _ (Nat.le_add_left _ R.card)
  | succ a iha =>
    intro j
    induction j with
    | zero =>
      intro p R M _
      have hbase := columnMatrixWeight_le_rows_mul_columns R M
      have hpos : 0 < columnPatternConstant h (a + 2) :=
        Nat.mul_pos (pow_pos (by decide) _) (by omega)
      simp only [columnDyadicWidth, Nat.mul_one, Nat.zero_add, one_pow] at hbase ⊢
      nlinarith
    | succ j ihj =>
      intro p R M havoid
      have hleft : AvoidsColumnPattern p R (columnLeft M) := fun ⟨rows, cols, hr, hc, hR, hm⟩ =>
        havoid ⟨rows, fun i => Fin.castAdd _ (cols i), hr, (Fin.strictMono_castAdd _).comp hc, hR,
          fun i => mem_columnLeft.mp (hm i)⟩
      have hright : AvoidsColumnPattern p R (columnRight M) := fun ⟨rows, cols, hr, hc, hR, hm⟩ =>
        havoid ⟨rows, fun i => Fin.natAdd _ (cols i), hr, (Fin.strictMono_natAdd _).comp hc, hR,
          fun i => mem_columnRight.mp (hm i)⟩
      exact columnMatrixWeight_le_dyadic_step
        (ihj p _ _ (avoidsColumnPattern_restrict_rows (Finset.filter_subset _ _) hleft))
        (ihj p _ _ (avoidsColumnPattern_restrict_rows (Finset.filter_subset _ _) hright))
        (iha j _ _ _ (avoidsColumnPattern_dropLast_on_global p R M havoid))
        (iha j _ _ _ (avoidsColumnPattern_dropFirst_on_global p R M havoid))

/-- Rectangular linear-plus-polylogarithmic bound for any `(a + 1)`-column pattern `p`. The
coefficient of `R.card` is independent of the host width `c`. -/
theorem columnMatrixWeight_le_linear_log {α : Type*} [LinearOrder α]
    (h a : ℕ) (p : Fin (a + 1) → Fin h) (R : Finset α)
    {c : ℕ} (M : α → Finset (Fin c)) (havoid : AvoidsColumnPattern p R M) :
    columnMatrixWeight R M ≤ columnPatternRectangularConstant h (a + 1) *
      (R.card + c * (Nat.log2 c + 1) ^ a) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hzero := columnMatrixWeight_le_rows_mul_columns R M
    simp only [Nat.mul_zero] at hzero
    omega
  · let j := Nat.log2 c + 1
    have hpad : c ≤ columnDyadicWidth j := by
      rw [columnDyadicWidth_eq_two_pow]
      simpa only [j, Nat.log2_eq_log_two] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) c).le
    let f : Fin c ↪o Fin (columnDyadicWidth j) := Fin.castLEOrderEmb hpad
    let P := fun u => (M u).image f
    have hP := columnMatrixWeight_le_dyadic h a j p R P
      (fun hP => havoid ((containsColumnPattern_image_iff p R M f).mp hP))
    have hweight : columnMatrixWeight R P = columnMatrixWeight R M :=
      columnMatrixWeight_image R M f.toEmbedding
    rw [hweight] at hP
    have hwidth : columnDyadicWidth j ≤ 2 * c := by
      rw [columnDyadicWidth_eq_two_pow]
      change 2 ^ (Nat.log2 c + 1) ≤ 2 * c
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2
        (by simpa only [Nat.log2_eq_log_two] using Nat.pow_log_le_self 2 (Nat.ne_of_gt hc))
    have hpoly : (j + 1) ^ a ≤ 2 ^ a * (Nat.log2 c + 1) ^ a := by
      have hle : j + 1 ≤ 2 * (Nat.log2 c + 1) := by omega
      simpa only [mul_pow] using Nat.pow_le_pow_left hle a
    have herror : columnDyadicWidth j * (j + 1) ^ a ≤
        2 ^ (a + 1) * (c * (Nat.log2 c + 1) ^ a) := by
      calc
        _ ≤ (2 * c) * (2 ^ a * (Nat.log2 c + 1) ^ a) := Nat.mul_le_mul hwidth hpoly
        _ = _ := by rw [pow_succ]; ring
    have hfactor : 1 ≤ 2 ^ (a + 1) := Nat.succ_le_iff.mpr (pow_pos (by decide) _)
    calc
      columnMatrixWeight R M ≤ columnPatternConstant h (a + 1) *
          (R.card + columnDyadicWidth j * (j + 1) ^ a) := hP
      _ ≤ columnPatternConstant h (a + 1) *
          (R.card + 2 ^ (a + 1) * (c * (Nat.log2 c + 1) ^ a)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left herror _)
      _ ≤ columnPatternConstant h (a + 1) *
          (2 ^ (a + 1) * R.card + 2 ^ (a + 1) * (c * (Nat.log2 c + 1) ^ a)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (by simpa only [one_mul] using Nat.mul_le_mul_right R.card hfactor) _)
      _ = _ := by unfold columnPatternRectangularConstant; ring

/-- Rectangular weight bound for any `a`-column, `h`-row pattern `p` (including `a = 0`, where
avoidance forces `R.card < h`). -/
theorem columnMatrixWeight_le_rectangular {α : Type*} [LinearOrder α]
    {h a c : ℕ} (p : Fin a → Fin h) (R : Finset α)
    (M : α → Finset (Fin c)) (havoid : AvoidsColumnPattern p R M) :
    columnMatrixWeight R M ≤ columnPatternRectangularConstant h a *
      (R.card + c * (Nat.log2 c + 1) ^ (a - 1)) := by
  cases a with
  | zero =>
    have hlt : R.card < h := by
      by_contra hnot
      obtain ⟨T, hTR, hT⟩ := Finset.exists_subset_card_eq (le_of_not_gt hnot)
      exact havoid ⟨T.orderEmbOfFin hT, Fin.elim0, (T.orderEmbOfFin hT).strictMono,
        fun i => i.elim0, fun i => hTR (T.orderEmbOfFin_mem hT i), fun i => i.elim0⟩
    have hbase := columnMatrixWeight_le_rows_mul_columns R M
    simp only [columnPatternRectangularConstant, columnPatternConstant, Nat.zero_sub,
      pow_zero, one_mul, Nat.mul_one]
    have hle : R.card ≤ h + 1 := by omega
    calc
      columnMatrixWeight R M ≤ R.card * c := hbase
      _ ≤ (h + 1) * c := Nat.mul_le_mul_right c hle
      _ ≤ (h + 1) * (R.card + c) := Nat.mul_le_mul_left _ (Nat.le_add_left c R.card)
  | succ b =>
    simpa only [Nat.add_sub_cancel] using columnMatrixWeight_le_linear_log h b p R M havoid

end Cslib.PermutationPattern
