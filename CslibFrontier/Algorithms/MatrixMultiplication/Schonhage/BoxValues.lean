/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Orders
public import CslibFrontier.Foundations.Data.Finset.Lowest
import CslibFrontier.Foundations.Combinatorics.FunctionPlaces
import Mathlib.Tactic.DeriveFintype

/-!
# Cubes, canonical boxes, box values and disjoint leaf partitions

Defines cubes of tensor leaves (`CubeSymbol`, `Cube`), canonical boxes (`IsBox`, `starLowest`),
finite box counts and the recursive signed value evaluation `boxValue`, the disjoint partition of
high-order contributing leaves into canonical boxes (`boxQuery`, `bilinearProduct_eq_boxQuery`),
and the bijection `starBelow` indexing output boxes by leaves of exact threshold order.

These are finite algebraic constructions and bijections; `boxValue` is neither a memoized table
nor a native program and supplies no preprocessing-time, lookup-cost or space certificate.

## Main definitions

* `CubeSymbol`, `Cube`: term-or-star symbols and their level-indexed tuples.
* `Cube.HasLeaf`, `Cube.leaves`, `Cube.starLevels`, `Cube.P0Levels`, `Cube.val`: cube incidence
  and signed values.
* `IsBox`, `starLowest`: canonical box predicate and initial-segment starring.
* `boxes`, `boxesWithStars`, `boxValue`: finite box sets and recursive value evaluation.
* `paddedLevels`, `initialLevels`, `boxesAt`, `boxLevelSets`, `lowLeaves`, `boxQuery`:
  disjoint output-box decomposition.
* `starBelow`: exact threshold-order leaf-to-box map.

## Main results

* `Cube.card_leaves`, `Cube.val_eq_sum_replace`: cube cardinalities and star-splitting values.
* `le_order_of_mem_leaves`, `eq_starLowest_starsToP0`: canonical box characterizations.
* `card_boxes_le`, `boxValue_eq_val`: global box count bound and value recurrence correctness.
* `bilinearProduct_eq_boxQuery`, `box_query_counts`: exact signed query identity and alpha counts.
* `existsUnique_starBelow_eq`: bijection between output boxes and threshold-order leaves.

## References

Adapted from [AlmanWilliams2026, Section 4.2 and Lemmas 27–29] and the primary formal source at
[anthropics/formal-math@16a5ce41304fcdaea4e0be7c132e1c361dc26da5](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp):
`PaperStatements.lean` lines 1844–1901 and 1952–1954,
[Boxes.lean](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Sec4/Boxes.lean),
[Lemma29.lean](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Sec4/Lemma29.lean),
[Lemma27_28.lean](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Sec4/Lemma27_28.lean), and
[BoxesFromLeaves.lean](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Sec4/BoxesFromLeaves.lean).
No source machine, native execution or cost law is imported.
-/

public section

open Finset

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage

section

/-! ## Cubes of tensor leaves -/

-- Expose the derived finite enumeration for checked box counts and signed-value clients.
@[expose] public section

/-- A fixed multiplication label or an unrestricted level. -/
inductive CubeSymbol : Type
  | term (lam : Term)
  | star
  deriving DecidableEq, Fintype

end

/-- Level-indexed term-or-star symbols over the existing tensor alphabets. -/
abbrev Cube (L : ℕ) : Type := Fin L → CubeSymbol

/-- A leaf agrees with every fixed term; stars impose no condition. -/
@[expose] def Cube.HasLeaf {L : ℕ} (π : Cube L) (τ : Leaf L) : Prop :=
  ∀ ℓ, π ℓ = .star ∨ π ℓ = .term (τ ℓ)

/-- Finite leaf membership is executable in the specification. -/
instance Cube.instDecidableHasLeaf {L : ℕ} (π : Cube L) (τ : Leaf L) :
    Decidable (π.HasLeaf τ) :=
  inferInstanceAs (Decidable (∀ ℓ, π ℓ = .star ∨ π ℓ = .term (τ ℓ)))

/-- All leaves matching the fixed terms of the cube. -/
@[expose] def Cube.leaves {L : ℕ} (π : Cube L) : Finset (Leaf L) :=
  univ.filter π.HasLeaf

/-- Levels at which every term is allowed. -/
@[expose] def Cube.starLevels {L : ℕ} (π : Cube L) : Finset (Fin L) :=
  univ.filter fun ℓ => π ℓ = .star

/-- Levels fixed to the distinguished multiplication term. -/
@[expose] def Cube.P0Levels {L : ℕ} (π : Cube L) : Finset (Fin L) :=
  univ.filter fun ℓ => π ℓ = .term .P0

/-- Sum of the existing signed encoding products over the leaves of the cube. -/
@[expose] def Cube.val {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (π : Cube L) : ℤ :=
  ∑ τ ∈ π.leaves, encodeLeft τ a * encodeRight τ b

/-- The cube fixing each level to the given leaf. -/
@[expose] def Cube.ofLeaf {L : ℕ} (τ : Leaf L) : Cube L := fun ℓ => .term (τ ℓ)

/-- Fix one level to a multiplication label. -/
@[expose] def Cube.replace {L : ℕ} (π : Cube L) (ℓ : Fin L) (lam : Term) : Cube L :=
  Function.update π ℓ (.term lam)

/-- Replace the specified levels of a leaf with unrestricted stars. -/
@[expose] def Cube.starAt {L : ℕ} (F : Finset (Fin L)) (τ : Leaf L) : Cube L :=
  fun ℓ => if ℓ ∈ F then .star else .term (τ ℓ)

/-- Complete every star with the distinguished term, retaining all fixed terms. -/
@[expose] def Cube.starsToP0 {L : ℕ} (π : Cube L) : Leaf L :=
  fun ℓ => match π ℓ with
    | .term lam => lam
    | .star => .P0

variable {L : ℕ}

@[simp] theorem Cube.mem_leaves {π : Cube L} {τ : Leaf L} :
    τ ∈ π.leaves ↔ ∀ ℓ, π ℓ = .star ∨ π ℓ = .term (τ ℓ) := by
  simp only [Cube.leaves, mem_filter, mem_univ, true_and, Cube.HasLeaf]

/-- A fixed symbol determines the corresponding coordinate of every matching leaf. -/
theorem Cube.eq_of_mem_leaves {π : Cube L} {τ : Leaf L} (hτ : τ ∈ π.leaves)
    {ℓ : Fin L} {lam : Term} (h : π ℓ = .term lam) : τ ℓ = lam := by
  simpa [h, eq_comm] using Cube.mem_leaves.mp hτ ℓ

@[simp] theorem Cube.mem_starLevels {π : Cube L} {ℓ : Fin L} :
    ℓ ∈ π.starLevels ↔ π ℓ = .star := by
  simp [Cube.starLevels]

@[simp] theorem Cube.mem_P0Levels {π : Cube L} {ℓ : Fin L} :
    ℓ ∈ π.P0Levels ↔ π ℓ = .term .P0 := by
  simp [Cube.P0Levels]

/-- A level cannot be both a star and fixed to the distinguished term. -/
theorem Cube.disjoint_starLevels_P0Levels (π : Cube L) :
    Disjoint π.starLevels π.P0Levels := by
  rw [disjoint_left]
  intro ℓ
  simp +contextual

private def symbolTerms : CubeSymbol → Finset Term
  | .term lam => {lam}
  | .star => univ

private theorem leaves_eq_piFinset (π : Cube L) :
    π.leaves = Fintype.piFinset fun ℓ => symbolTerms (π ℓ) := by
  ext τ
  rw [Cube.mem_leaves, Fintype.mem_piFinset]
  refine forall_congr' fun ℓ => ?_
  cases h : π ℓ <;> simp [symbolTerms, eq_comm]

/-- Each star independently contributes ten possible labels, including at zero levels. -/
theorem Cube.card_leaves (π : Cube L) : π.leaves.card = 10 ^ π.starLevels.card := by
  have hc : ∀ ℓ, (symbolTerms (π ℓ)).card = if ℓ ∈ π.starLevels then 10 else 1 := by
    intro ℓ
    cases h : π ℓ <;> simp [symbolTerms, h, card_term]
  rw [leaves_eq_piFinset, Fintype.card_piFinset]
  simp only [hc]
  rw [prod_ite_mem_const, one_pow, mul_one]

/-- Fixing every coordinate gives a singleton leaf set. -/
@[simp] theorem Cube.leaves_ofLeaf (τ : Leaf L) : (Cube.ofLeaf τ).leaves = {τ} := by
  ext σ
  simp [Cube.ofLeaf, funext_iff, eq_comm]

@[simp] theorem Cube.starLevels_ofLeaf (τ : Leaf L) : (Cube.ofLeaf τ).starLevels = ∅ := by
  ext ℓ
  simp [Cube.ofLeaf]

@[simp] theorem Cube.P0Levels_ofLeaf (τ : Leaf L) :
    (Cube.ofLeaf τ).P0Levels =
    Cslib.Algorithms.MatrixMultiplication.Schonhage.P0Levels τ := by
  ext ℓ
  simp [Cube.ofLeaf]

/-- Replacing a star retains precisely the leaves that use the chosen term there. -/
theorem Cube.mem_leaves_replace {π : Cube L} {ℓ : Fin L} (hℓ : π ℓ = .star)
    (lam : Term) (τ : Leaf L) :
    τ ∈ (π.replace ℓ lam).leaves ↔ τ ∈ π.leaves ∧ τ ℓ = lam := by
  rw [Cube.mem_leaves, Cube.mem_leaves, Cube.replace,
    Function.forall_update_iff π fun k s => s = .star ∨ s = .term (τ k)]
  exact ⟨fun ⟨hlam, h⟩ => ⟨fun k => if hk : k = ℓ then Or.inl (hk ▸ hℓ) else h k hk,
    by simpa [eq_comm] using hlam⟩,
    fun ⟨h, hτ⟩ => ⟨Or.inr (congrArg _ hτ.symm), fun k _ => h k⟩⟩

@[simp] theorem Cube.starLevels_starAt (F : Finset (Fin L)) (τ : Leaf L) :
    (Cube.starAt F τ).starLevels = F := by
  ext ℓ
  by_cases h : ℓ ∈ F <;> simp [Cube.starAt, h]

@[simp] theorem Cube.P0Levels_starAt (F : Finset (Fin L)) (τ : Leaf L) :
    (Cube.starAt F τ).P0Levels =
    Cslib.Algorithms.MatrixMultiplication.Schonhage.P0Levels τ \ F := by
  ext ℓ
  by_cases h : ℓ ∈ F <;> simp [Cube.starAt, h]

/-- Inserting stars never removes the original leaf from the represented set. -/
theorem Cube.mem_leaves_starAt (F : Finset (Fin L)) (τ : Leaf L) :
    τ ∈ (Cube.starAt F τ).leaves := by
  rw [Cube.mem_leaves]
  intro ℓ
  by_cases h : ℓ ∈ F <;> simp [Cube.starAt, h]

/-- Completing inserted stars with P0 recovers leaves that originally use P0 there. -/
theorem Cube.starsToP0_starAt {F : Finset (Fin L)} {τ : Leaf L}
    (h : F ⊆ Cslib.Algorithms.MatrixMultiplication.Schonhage.P0Levels τ) :
    (Cube.starAt F τ).starsToP0 = τ := by
  funext ℓ
  unfold Cube.starsToP0 Cube.starAt
  split_ifs with hℓ
  · exact (Cslib.Algorithms.MatrixMultiplication.Schonhage.mem_P0Levels.mp (h hℓ)).symm
  · rfl

/-- Fixing a coordinate removes it from the remaining stars. -/
theorem Cube.starLevels_replace (π : Cube L) (ℓ : Fin L) (lam : Term) :
    (π.replace ℓ lam).starLevels = π.starLevels.erase ℓ := by
  ext k
  by_cases hk : k = ℓ <;> simp [Cube.replace, hk]

/-- Fixing a coordinate can introduce P0 only at that coordinate. -/
theorem Cube.P0Levels_replace_subset (π : Cube L) (ℓ : Fin L) (lam : Term) :
    (π.replace ℓ lam).P0Levels ⊆ insert ℓ π.P0Levels := by
  intro k hk
  by_cases hkl : k = ℓ
  · exact mem_insert.2 (Or.inl hkl)
  · simpa [Cube.replace, hkl] using hk

/-- Completing stars always gives one of the represented leaves. -/
theorem Cube.starsToP0_mem_leaves (π : Cube L) : π.starsToP0 ∈ π.leaves := by
  rw [Cube.mem_leaves]
  intro ℓ
  unfold Cube.starsToP0
  cases π ℓ <;> simp

/-- Completion followed by restoring the original stars recovers the cube. -/
theorem Cube.starAt_starLevels_starsToP0 (π : Cube L) :
    Cube.starAt π.starLevels π.starsToP0 = π := by
  funext ℓ
  unfold Cube.starAt Cube.starsToP0
  cases h : π ℓ <;> simp [h]

/-- A cube with no stars fixes the leaf given by its completion. -/
theorem Cube.eq_ofLeaf_of_starLevels_eq_empty (π : Cube L) (hπ : π.starLevels = ∅) :
    π = Cube.ofLeaf π.starsToP0 := by
  conv_lhs => rw [← Cube.starAt_starLevels_starsToP0 π, hπ]
  funext ℓ
  simp [Cube.starAt, Cube.ofLeaf]

/-- Completion chooses P0 precisely at the stars and the coordinates already fixed to P0. -/
theorem P0Levels_starsToP0 (π : Cube L) :
    P0Levels π.starsToP0 = π.starLevels ∪ π.P0Levels := by
  ext ℓ
  rw [mem_P0Levels, mem_union, Cube.mem_starLevels, Cube.mem_P0Levels]
  unfold Cube.starsToP0
  cases h : π ℓ <;> simp

/-- Completion turns the disjoint star and P0 sets into one P0 set. -/
theorem card_P0Levels_starsToP0 (π : Cube L) :
    (P0Levels π.starsToP0).card = π.starLevels.card + π.P0Levels.card := by
  rw [P0Levels_starsToP0, card_union_of_disjoint (Cube.disjoint_starLevels_P0Levels π)]

/-- A fully fixed cube has the product of its two original encoded values. -/
@[simp] theorem Cube.val_ofLeaf (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (τ : Leaf L) :
    Cube.val a b (Cube.ofLeaf τ) = encodeLeft τ a * encodeRight τ b := by
  rw [Cube.val, Cube.leaves_ofLeaf, sum_singleton]

/-- Partitioning a star by its term partitions the signed value, including cancellation. -/
theorem Cube.val_eq_sum_replace (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (π : Cube L)
    (ℓ : Fin L) (hℓ : π ℓ = .star) :
    Cube.val a b π = ∑ lam : Term, Cube.val a b (π.replace ℓ lam) := by
  unfold Cube.val
  rw [← sum_fiberwise π.leaves (fun τ => τ ℓ)]
  refine sum_congr rfl fun lam _ => sum_congr ?_ fun _ _ => rfl
  ext τ
  rw [mem_filter, Cube.mem_leaves_replace hℓ]

end

section

/-! ## Canonical boxes of tensor leaves -/

variable {L : ℕ}

/-- A cube with a bounded number of stars/P0 symbols, stars preceding all fixed P0 symbols. -/
@[expose] def IsBox (m t : ℕ) (π : Cube L) : Prop :=
  π.starLevels.card + π.P0Levels.card ≤ m - t ∧
    ∀ ℓ ∈ π.starLevels, ∀ ℓ' ∈ π.P0Levels, ℓ < ℓ'

instance IsBox.instDecidable (m t : ℕ) (π : Cube L) : Decidable (IsBox m t π) :=
  inferInstanceAs (Decidable (π.starLevels.card + π.P0Levels.card ≤ m - t ∧
    ∀ ℓ ∈ π.starLevels, ∀ ℓ' ∈ π.P0Levels, ℓ < ℓ'))

/-- A lower bound on order is an upper bound on the number of P0 terms. -/
theorem le_order_iff {m t : ℕ} (ht : t ≤ m) (τ : Leaf L) :
    (t : ℤ) ≤ order m τ ↔ (P0Levels τ).card ≤ m - t := by
  unfold order
  omega

/-- A matching leaf can use P0 only at a star or a coordinate fixed to P0. -/
theorem P0Levels_subset_of_mem_leaves {π : Cube L} {τ : Leaf L} (hτ : τ ∈ Cube.leaves π) :
    P0Levels τ ⊆ Cube.P0Levels π ∪ Cube.starLevels π := by
  intro ℓ hℓ
  rw [mem_P0Levels] at hℓ
  rw [mem_union, Cube.mem_P0Levels, Cube.mem_starLevels, ← hℓ]
  exact (Cube.mem_leaves.1 hτ ℓ).symm

/-- Every leaf of a box has the required minimum order. -/
theorem le_order_of_mem_leaves {m t : ℕ} (ht : t ≤ m) {π : Cube L} (hπ : IsBox m t π)
    {τ : Leaf L} (hτ : τ ∈ Cube.leaves π) : (t : ℤ) ≤ order m τ := by
  rw [le_order_iff ht]
  calc (P0Levels τ).card ≤ (Cube.P0Levels π ∪ Cube.starLevels π).card :=
        card_le_card (P0Levels_subset_of_mem_leaves hτ)
    _ ≤ (Cube.P0Levels π).card + (Cube.starLevels π).card := card_union_le _ _
    _ ≤ m - t := (add_comm _ _).trans_le hπ.1

/-- The canonical cube made by starring the lowest P0 coordinates. -/
@[expose] def starLowest (e : ℕ) (τ : Leaf L) : Cube L := Cube.starAt (lowest e (P0Levels τ)) τ

/-- The selected initial segment is exactly the star set. -/
theorem starLevels_starLowest (e : ℕ) (τ : Leaf L) :
    Cube.starLevels (starLowest e τ) = lowest e (P0Levels τ) :=
  Cube.starLevels_starAt _ τ

/-- Unselected P0 coordinates remain fixed. -/
theorem P0Levels_starLowest (e : ℕ) (τ : Leaf L) :
    Cube.P0Levels (starLowest e τ) = P0Levels τ \ lowest e (P0Levels τ) :=
  Cube.P0Levels_starAt _ τ

/-- Completion recovers the original leaf, including when selection saturates. -/
theorem starsToP0_starLowest (e : ℕ) (τ : Leaf L) : Cube.starsToP0 (starLowest e τ) = τ :=
  Cube.starsToP0_starAt (lowest_subset _ _)

/-- The star-order condition characterizes the canonical form of a cube. -/
theorem eq_starLowest_starsToP0 (π : Cube L)
    (h : ∀ ℓ ∈ Cube.starLevels π, ∀ ℓ' ∈ Cube.P0Levels π, ℓ < ℓ') :
    π = starLowest (Cube.starLevels π).card (Cube.starsToP0 π) := by
  have hlow : Cube.starLevels π =
      lowest (Cube.starLevels π).card (P0Levels (Cube.starsToP0 π)) := by
    refine eq_lowest_of_lt ?_ fun ℓ hℓ ℓ' hℓ' => h ℓ hℓ ℓ' ?_
    · rw [P0Levels_starsToP0]
      exact subset_union_left
    · rw [P0Levels_starsToP0, mem_sdiff, mem_union] at hℓ'
      tauto
  rw [starLowest, ← hlow, Cube.starAt_starLevels_starsToP0]

/-- Starring any initial segment preserves the box count and order conditions. -/
theorem isBox_starLowest (m t e : ℕ) (τ : Leaf L) (hτ : (P0Levels τ).card ≤ m - t) :
    IsBox m t (starLowest e τ) := by
  rw [IsBox, ← card_P0Levels_starsToP0, starsToP0_starLowest, starLevels_starLowest,
    P0Levels_starLowest]
  exact ⟨hτ, fun ℓ hℓ ℓ' hℓ' => lowest_lt hℓ hℓ'⟩

end

section

/-! ## Finite box counts and value recurrence -/

/-- All cubes satisfying the box conditions at the selected parameters. -/
@[expose] def boxes (L m t : ℕ) : Finset (Cube L) := univ.filter (IsBox m t)

/-- Boxes whose star count is exactly `e`. -/
@[expose] def boxesWithStars (L m t e : ℕ) : Finset (Cube L) :=
  (boxes L m t).filter fun π => π.starLevels.card = e

/-- Finite recursive value evaluation, indexed by the exact number of stars. -/
@[expose] def boxValue {L : ℕ} (encA encB : Leaf L → ℤ) : ℕ → Cube L → ℤ
  | 0, π => encA π.starsToP0 * encB π.starsToP0
  | e + 1, π =>
    if h : π.starLevels.Nonempty then
      ∑ lam : Term, boxValue encA encB e (π.replace (π.starLevels.max' h) lam)
    else 0

/-- Membership is exactly the two box conditions. -/
@[simp] theorem mem_boxes {L m t : ℕ} {π : Cube L} : π ∈ boxes L m t ↔ IsBox m t π := by
  simp [boxes]

/-- Membership combines the box conditions with an exact star count. -/
@[simp] theorem mem_boxesWithStars {L m t e : ℕ} {π : Cube L} :
    π ∈ boxesWithStars L m t e ↔ IsBox m t π ∧ (Cube.starLevels π).card = e := by
  simp [boxesWithStars, boxes]



private lemma card_leaves_P0 {L m f : ℕ} (hmL : m ≤ L) (hf : f ≤ m) :
    (univ.filter fun τ : Leaf L => (P0Levels τ).card = f).card = beta L m (m - f) := by
  rw [← card_filter_order_eq hmL (m - f) (Nat.sub_le _ _)]
  congr 1
  ext τ
  simp only [mem_filter, mem_univ, true_and]
  rw [order]; omega

/-- Boxes with a fixed combined star/P0 count correspond to completed leaves and star counts. -/
theorem card_boxes_with_P0_count (L m t f : ℕ) (hmL : m ≤ L) (hf : f ≤ m - t) :
    ((boxes L m t).filter fun π => (Cube.starLevels π).card + (Cube.P0Levels π).card = f).card
      = (f + 1) * beta L m (m - f) := by
  have hpairs : ((univ.filter fun τ : Leaf L => (P0Levels τ).card = f) ×ˢ range (f + 1)).card
      = (f + 1) * beta L m (m - f) := by
    rw [card_product, card_leaves_P0 hmL (by omega), card_range, mul_comm]
  have hpair : ∀ p ∈ (univ.filter fun τ : Leaf L => (P0Levels τ).card = f) ×ˢ range (f + 1),
      (P0Levels p.1).card = f ∧ p.2 < f + 1 := fun p hp =>
    ⟨(mem_filter.1 (mem_product.1 hp).1).2, mem_range.1 (mem_product.1 hp).2⟩
  rw [← hpairs]
  refine card_bij' (fun π _ => (Cube.starsToP0 π, (Cube.starLevels π).card))
    (fun p _ => starLowest p.2 p.1) (fun π hπ => ?_) (fun p hp => ?_) (fun π hπ => ?_)
    fun p hp => ?_
  · -- the pair of such a box is such a pair
    have hf := (mem_filter.1 hπ).2
    simp only [mem_product, mem_filter, mem_univ, true_and, mem_range,
      card_P0Levels_starsToP0]
    omega
  · -- the cube of such a pair is such a box: its leaf is the leaf of the pair
    obtain ⟨hτ, -⟩ := hpair p hp
    rw [mem_filter, mem_boxes, ← card_P0Levels_starsToP0, starsToP0_starLowest]
    exact ⟨isBox_starLowest m t p.2 p.1 (by omega), hτ⟩
  · -- from a box to its pair and back
    exact (eq_starLowest_starsToP0 π (mem_boxes.1 (mem_filter.1 hπ).1).2).symm
  · -- from a pair `(τ, e)` to its cube and back: the cube has `min e f = e` stars
    obtain ⟨hτ, he⟩ := hpair p hp
    rw [starsToP0_starLowest, starLevels_starLowest, card_lowest, hτ,
      min_eq_left (by omega)]

/-- The total count is bounded by completed-leaf counts and at most `m + 1` star counts. -/
theorem card_boxes_le (L m t : ℕ) (hmL : m ≤ L) (ht : t ≤ m) :
    (boxes L m t).card ≤ (m + 1) * ∑ d ∈ Finset.Icc t m, beta L m d := by
  have hsort : (boxes L m t).card =
      ∑ f ∈ range (m - t + 1),
        {π ∈ boxes L m t | (Cube.starLevels π).card + (Cube.P0Levels π).card = f}.card := by
    refine card_eq_sum_card_fiberwise
      (f := fun π => (Cube.starLevels π).card + (Cube.P0Levels π).card)
      (t := range (m - t + 1)) fun π hπ => ?_
    have := (mem_boxes.1 (mem_coe.1 hπ)).1
    simp only [coe_range, Set.mem_Iio]
    omega
  have hreflect : ∑ d ∈ Finset.Icc t m, beta L m d =
      ∑ f ∈ range (m - t + 1), beta L m (m - f) := by
    rw [range_eq_Ico, sum_Ico_reflect _ _ (by omega)]
    refine sum_congr (Finset.ext fun _ => ?_) fun _ _ => rfl
    simp only [mem_Ico, mem_Icc]; omega
  rw [hsort, hreflect, mul_sum]
  refine sum_le_sum fun f hf => ?_
  have := mem_range.1 hf
  rw [card_boxes_with_P0_count L m t f hmL (by omega)]
  exact Nat.mul_le_mul_right _ (by omega)



/-- Boxes without stars are exactly the eligible fully fixed leaves. -/
theorem boxesWithStars_zero_iff {L : ℕ} (m t : ℕ) (π : Cube L) :
    π ∈ boxesWithStars L m t 0 ↔ ∃ τ : Leaf L, (P0Levels τ).card ≤ m - t ∧ π = Cube.ofLeaf τ := by
  rw [mem_boxesWithStars]
  constructor
  · rintro ⟨hbox, hstar⟩
    exact ⟨Cube.starsToP0 π, (card_P0Levels_starsToP0 π).symm ▸ hbox.1,
      Cube.eq_ofLeaf_of_starLevels_eq_empty π (card_eq_zero.1 hstar)⟩
  · rintro ⟨τ, hτ, rfl⟩
    rw [IsBox, Cube.starLevels_ofLeaf, Cube.P0Levels_ofLeaf]
    simpa using hτ

/-- Replacing the highest star gives a box with one fewer star. -/
theorem replace_highest_mem_boxesWithStars {L m t e : ℕ} {π : Cube L}
    (hπ : π ∈ boxesWithStars L m t (e + 1))
    (hne : (Cube.starLevels π).Nonempty) (lam : Term) :
    Cube.replace π ((Cube.starLevels π).max' hne) lam ∈ boxesWithStars L m t e := by
  obtain ⟨⟨hcount, hbelow⟩, hcard⟩ := mem_boxesWithStars.1 hπ
  have hstar :
      (Cube.starLevels (Cube.replace π ((Cube.starLevels π).max' hne) lam)).card = e := by
    rw [Cube.starLevels_replace, card_erase_of_mem (max'_mem _ hne), hcard,
      Nat.add_sub_cancel]
  have hP0 := Cube.P0Levels_replace_subset π ((Cube.starLevels π).max' hne) lam
  refine mem_boxesWithStars.2 ⟨⟨?_, fun k hk k' hk' => ?_⟩, hstar⟩
  · -- One star fewer (`hstar`, `hcard`) and at most one symbol `P₀` more (`hmore`), so (i) stays.
    have hmore := (card_le_card hP0).trans (card_insert_le _ _)
    omega
  · -- The new symbol is above the remaining stars, and so are the old symbols `P₀`, by (ii).
    rw [Cube.starLevels_replace, mem_erase] at hk
    rcases mem_insert.1 (hP0 hk') with hnew | hold
    · exact hnew ▸ lt_of_le_of_ne (le_max' _ k hk.2) hk.1
    · exact hbelow k hk.2 k' hold

/-- The finite recurrence agrees with the signed encoding-product sum of a box. -/
theorem boxValue_eq_val (L m t e : ℕ) (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (π : Cube L)
    (hπ : π ∈ boxesWithStars L m t e) :
    boxValue (encodingL a) (encodingR b) e π = Cube.val a b π := by
  induction e generalizing π with
  | zero =>
    obtain ⟨τ, -, rfl⟩ := (boxesWithStars_zero_iff m t π).1 hπ
    exact (Cube.val_ofLeaf a b τ).symm
  | succ e ih =>
    have hne : (Cube.starLevels π).Nonempty :=
      card_pos.1 ((mem_boxesWithStars.1 hπ).2 ▸ Nat.succ_pos e)
    rw [boxValue, dite_eq_left hne,
      Cube.val_eq_sum_replace a b π _ (Cube.mem_starLevels.1 (max'_mem _ hne))]
    exact sum_congr rfl fun lam _ => ih _ (replace_highest_mem_boxesWithStars hπ hne lam)

end

section

/-! ## Disjoint box decomposition of contributing leaves -/

/-- Pad a restricted P0 set with the lowest remaining levels to the threshold size. -/
@[expose] def paddedLevels {L : ℕ} (m t : ℕ) (Q Z : Finset (Fin L)) : Finset (Fin L) :=
  Z ∪ lowest (m - t - Z.card) (Q \ Z)

/-- Levels preceding every omitted level; if none are omitted this is all of `Q`. -/
@[expose] def initialLevels {L : ℕ} (Q V : Finset (Fin L)) : Finset (Fin L) :=
  Q.filter fun ℓ => ∀ ℓ' ∈ Q \ V, ℓ < ℓ'

/-- Cubes for an output and an indexing set, with stars, fixed P0, nine-way and private regions. -/
@[expose] def boxesAt {L : ℕ} (η : OutStr L) (V : Finset (Fin L)) : Finset (Cube L) :=
  univ.filter fun π => ∀ ℓ,
    (ℓ ∈ initialLevels (innerSetO η) V → π ℓ = .star) ∧
    (ℓ ∈ V \ initialLevels (innerSetO η) V → π ℓ = .term .P0) ∧
    (ℓ ∈ innerSetO η \ V → ∃ i j, π ℓ = .term (.P i j)) ∧
    (ℓ ∉ innerSetO η → π ℓ = .term (privateLeaf η ℓ))

/-- Eligible indexing sets have the required cardinality within the output's inner levels. -/
@[expose] def boxLevelSets {L : ℕ} (m t : ℕ) (η : OutStr L) : Finset (Finset (Fin L)) :=
  (innerSetO η).powersetCard (m - t)

/-- The contributing leaves below the order threshold, retained explicitly in every query. -/
@[expose] def lowLeaves {L : ℕ} (m t : ℕ) (η : OutStr L) : Finset (Leaf L) :=
  univ.filter fun τ => Leaf.Contributes τ η ∧ order m τ < (t : ℤ)

/-- Complete finite query expression: low-order products plus the values of the output's boxes. -/
@[expose] def boxQuery {L : ℕ} (m t : ℕ) (a : LeftStr L → ℤ) (b : RightStr L → ℤ)
    (η : OutStr L) : ℤ :=
  ∑ τ ∈ lowLeaves m t η, encodeLeft τ a * encodeRight τ b +
    ∑ V ∈ boxLevelSets m t η, ∑ π ∈ boxesAt η V, Cube.val a b π

variable {L : ℕ}

/-- The P0 coordinates of a leaf lying in the selected levels. -/
@[expose] def P0LevelsWithin (Q : Finset (Fin L)) (τ : Leaf L) : Finset (Fin L) :=
  Q.filter fun ℓ => τ ℓ = Term.P0

private lemma contributes_iff_eq_privateLeaf (η : OutStr L) (τ : Leaf L) :
    Leaf.Contributes τ η ↔ ∀ ℓ, ℓ ∉ innerSetO η → τ ℓ = privateLeaf η ℓ := by
  refine forall_congr' fun ℓ => ?_
  rw [Term.contributes_iff, mem_innerSetO]
  exact or_iff_not_imp_left

private lemma privateLeaf_ne_P0 {η : OutStr L} {ℓ : Fin L} (hℓ : ℓ ∉ innerSetO η) :
    privateLeaf η ℓ ≠ Term.P0 :=
  fun h => hℓ (mem_innerSetO.2 ((OutVar.privateTerm_eq_P0_iff _).1 h))

private lemma P0LevelsWithin_subset (Q : Finset (Fin L)) (τ : Leaf L) : P0LevelsWithin Q τ ⊆ Q :=
  filter_subset _ _

/-- Restricted P0 coordinates determine the order of a contributing leaf. -/
theorem order_eq_sub_card_P0LevelsWithin (m : ℕ) (η : OutStr L) (τ : Leaf L)
    (hτ : Leaf.Contributes τ η) :
    order m τ = (m : ℤ) - ((P0LevelsWithin (innerSetO η) τ).card : ℤ) := by
  rw [order]
  congr 3
  exact Finset.ext fun ℓ => ⟨fun h => mem_filter.2 ⟨P0Levels_subset hτ h, mem_P0Levels.1 h⟩,
    fun h => mem_P0Levels.2 (mem_filter.1 h).2⟩

private lemma card_P0LevelsWithin_le {m t : ℕ} {η : OutStr L} {τ : Leaf L} (hτ : Leaf.Contributes
  τ η)
    (hord : (t : ℤ) ≤ order m τ) : (P0LevelsWithin (innerSetO η) τ).card ≤ m - t := by
  have := order_eq_sub_card_P0LevelsWithin m η τ hτ
  omega

/-- Padding stays within its ambient set. -/
theorem paddedLevels_subset (m t : ℕ) {Q Z : Finset (Fin L)} (hZ : Z ⊆ Q) : paddedLevels m t Q Z ⊆
  Q :=
  union_subset hZ ((lowest_subset _ _).trans sdiff_subset)

/-- Padding has the prescribed size under the explicit cardinality premises. -/
theorem card_paddedLevels {m t : ℕ} (ht : t ≤ m) {Q Z : Finset (Fin L)} (hQ : Q.card = m) (hZ : Z
  ⊆ Q)
    (hZc : Z.card ≤ m - t) : (paddedLevels m t Q Z).card = m - t := by
  have hdisj : Disjoint Z (lowest (m - t - Z.card) (Q \ Z)) :=
    disjoint_of_subset_right (lowest_subset _ _) disjoint_sdiff
  rw [paddedLevels, card_union_of_disjoint hdisj, card_lowest, card_sdiff_of_subset hZ, hQ]
  omega

private lemma paddedLevels_sdiff_lt (m t : ℕ) (Q Z : Finset (Fin L)) :
    ∀ ℓ ∈ paddedLevels m t Q Z \ Z, ∀ ℓ' ∈ Q \ paddedLevels m t Q Z, ℓ < ℓ' := by
  intro ℓ hℓ ℓ' hℓ'
  obtain ⟨hV, hZ⟩ := mem_sdiff.1 hℓ
  obtain ⟨hQ', hV'⟩ := mem_sdiff.1 hℓ'
  obtain ⟨hZ', hlow'⟩ := not_or.1 (mt mem_union.2 hV')
  exact lowest_lt ((mem_union.1 hV).resolve_left hZ)
    (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hQ', hZ'⟩, hlow'⟩)

/-- The initial levels are all levels at the boundary, or those below the first omission. -/
theorem initialLevels_eq (Q V : Finset (Fin L)) :
    initialLevels Q Q = Q ∧ ∀ h : (Q \ V).Nonempty, initialLevels Q V = Q.filter fun ℓ => ℓ < (Q \
      V).min' h := by
  refine ⟨by simp [initialLevels], fun h => filter_congr fun ℓ _ => ?_⟩
  rw [lt_min'_iff]

/-- The initial levels lie inside the selected set. -/
theorem initialLevels_subset (Q V : Finset (Fin L)) : initialLevels Q V ⊆ V := fun ℓ hℓ =>
  by_contra fun hV => lt_irrefl ℓ ((mem_filter.1 hℓ).2 ℓ (mem_sdiff.2 ⟨(mem_filter.1 hℓ).1, hV⟩))

private lemma sdiff_initialLevels_subset_iff {Q V Z : Finset (Fin L)} (hV : V ⊆ Q) :
    V \ initialLevels Q V ⊆ Z ↔ ∀ ℓ ∈ V \ Z, ∀ ℓ' ∈ Q \ V, ℓ < ℓ' :=
  ⟨fun h _ hℓ ℓ' hℓ' => (mem_filter.1 (by_contra fun hF =>
    (mem_sdiff.1 hℓ).2 (h (mem_sdiff.2 ⟨(mem_sdiff.1 hℓ).1, hF⟩)))).2 ℓ' hℓ',
   fun h ℓ hℓ => by_contra fun hZ => (mem_sdiff.1 hℓ).2
    (mem_filter.2 ⟨hV (mem_sdiff.1 hℓ).1, h ℓ (mem_sdiff.2 ⟨(mem_sdiff.1 hℓ).1, hZ⟩)⟩)⟩

section boxesAt

variable {η : OutStr L} {V : Finset (Fin L)} {π : Cube L} {ℓ : Fin L}

private lemma boxesAt_star (hπ : π ∈ boxesAt η V) (hℓ : ℓ ∈ initialLevels (innerSetO η) V) : π ℓ =
  CubeSymbol.star :=
  ((mem_filter.1 hπ).2 ℓ).1 hℓ

private lemma boxesAt_P0 (hπ : π ∈ boxesAt η V) (hℓ : ℓ ∈ V \ initialLevels (innerSetO η) V) :
    π ℓ = CubeSymbol.term Term.P0 :=
  ((mem_filter.1 hπ).2 ℓ).2.1 hℓ

private lemma boxesAt_nine (hπ : π ∈ boxesAt η V) (hℓ : ℓ ∈ innerSetO η \ V) :
    ∃ i j, π ℓ = CubeSymbol.term (Term.P i j) :=
  ((mem_filter.1 hπ).2 ℓ).2.2.1 hℓ

private lemma boxesAt_outside (hπ : π ∈ boxesAt η V) (hℓ : ℓ ∉ innerSetO η) :
    π ℓ = CubeSymbol.term (privateLeaf η ℓ) :=
  ((mem_filter.1 hπ).2 ℓ).2.2.2 hℓ

private lemma level_cases (Q V : Finset (Fin L)) (ℓ : Fin L) :
    ℓ ∈ initialLevels Q V ∨ ℓ ∈ V \ initialLevels Q V ∨ ℓ ∈ Q \ V ∨ ℓ ∉ Q := by
  simp only [mem_sdiff]
  tauto

/-- The stars of a family member are exactly its initial levels. -/
theorem boxesAt_starLevels (hπ : π ∈ boxesAt η V) : Cube.starLevels π = initialLevels (innerSetO
  η) V :=
  Finset.ext fun ℓ => Cube.mem_starLevels.trans ⟨fun h => by
    rcases level_cases (innerSetO η) V ℓ with hℓ | hℓ | hℓ | hℓ
    · exact hℓ
    · simp [boxesAt_P0 hπ hℓ] at h
    · exact (boxesAt_nine hπ hℓ).elim fun _ ⟨_, hij⟩ => by simp [hij] at h
    · simp [boxesAt_outside hπ hℓ] at h, boxesAt_star hπ⟩

/-- Fixed P0 coordinates occupy the rest of the selected levels. -/
theorem boxesAt_P0Levels (hπ : π ∈ boxesAt η V) : Cube.P0Levels π = V \ initialLevels (innerSetO
  η) V :=
  Finset.ext fun ℓ => Cube.mem_P0Levels.trans ⟨fun h => by
    rcases level_cases (innerSetO η) V ℓ with hℓ | hℓ | hℓ | hℓ
    · simp [boxesAt_star hπ hℓ] at h
    · exact hℓ
    · exact (boxesAt_nine hπ hℓ).elim fun _ ⟨_, hij⟩ => by simp [hij] at h
    · exact absurd (CubeSymbol.term.inj (boxesAt_outside hπ hℓ ▸ h)) (privateLeaf_ne_P0 hℓ),
    boxesAt_P0 hπ⟩

/-- A family member recovers its indexing set from its stars and P0 symbols. -/
theorem boxesAt_starLevels_union_P0Levels (hπ : π ∈ boxesAt η V) :
    Cube.starLevels π ∪ Cube.P0Levels π = V := by
  rw [boxesAt_starLevels hπ, boxesAt_P0Levels hπ, union_sdiff_of_subset (initialLevels_subset _ _)]

private lemma boxesAt_eq_term_of_leaf (hπ : π ∈ boxesAt η V) {τ : Leaf L} (hτ : τ ∈ Cube.leaves π)
    (hℓ : ℓ ∈ innerSetO η \ V) : π ℓ = CubeSymbol.term (τ ℓ) := by
  obtain ⟨i, j, hij⟩ := boxesAt_nine hπ hℓ
  rw [hij, Cube.eq_of_mem_leaves hτ hij]

end boxesAt

private def allowed (η : OutStr L) (V : Finset (Fin L)) (ℓ : Fin L) : Finset CubeSymbol :=
  univ.filter fun s =>
    (ℓ ∈ initialLevels (innerSetO η) V → s = CubeSymbol.star) ∧
    (ℓ ∈ V \ initialLevels (innerSetO η) V → s = CubeSymbol.term Term.P0) ∧
    (ℓ ∈ innerSetO η \ V → ∃ i j, s = CubeSymbol.term (Term.P i j)) ∧
    (ℓ ∉ innerSetO η → s = CubeSymbol.term (privateLeaf η ℓ))

private lemma card_allowed (η : OutStr L) (V : Finset (Fin L)) (hV : V ⊆ innerSetO η)
    (ℓ : Fin L) : (allowed η V ℓ).card = if ℓ ∈ innerSetO η \ V then 9 else 1 := by
  have hnine :
      (univ.filter fun s : CubeSymbol => ∃ i j, s = CubeSymbol.term (Term.P i j)).card = 9 := by
    decide
  unfold allowed
  by_cases hF : ℓ ∈ initialLevels (innerSetO η) V
  · simp [hF, initialLevels_subset _ _ hF, hV (initialLevels_subset _ _ hF), filter_eq']
  by_cases hℓV : ℓ ∈ V
  · simp [hF, hℓV, hV hℓV, filter_eq']
  by_cases hℓQ : ℓ ∈ innerSetO η <;> simp [hF, hℓV, hℓQ, hnine, filter_eq']

/-- There are nine choices at each free inner coordinate and one at every other coordinate. -/
theorem card_boxesAt (m t : ℕ) (ht : t ≤ m) (η : OutStr L) (hη : (innerSetO η).card = m)
    (V : Finset (Fin L)) (hV : V ∈ boxLevelSets m t η) : (boxesAt η V).card = 9 ^ t := by
  obtain ⟨hVQ, hVc⟩ := mem_powersetCard.1 hV
  have hpi : boxesAt η V = Fintype.piFinset (allowed η V) :=
    Finset.ext fun _ => by simp [boxesAt, allowed, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset]
  simp only [card_allowed η V hVQ, prod_ite_mem_const, one_pow, mul_one,
    card_sdiff_of_subset hVQ, hη, hVc, Nat.sub_sub_self ht]

/-- Every member of an eligible output family satisfies the global box conditions. -/
theorem boxesAt_isBox {m t : ℕ} {η : OutStr L} {V : Finset (Fin L)} (hV : V ∈ boxLevelSets m t η)
  {π : Cube L}
    (hπ : π ∈ boxesAt η V) : IsBox m t π := by
  obtain ⟨hVQ, hVc⟩ := mem_powersetCard.1 hV
  rw [IsBox, boxesAt_starLevels hπ, boxesAt_P0Levels hπ, add_comm,
    card_sdiff_add_card_eq_card (initialLevels_subset _ _)]
  refine ⟨hVc.le, fun ℓ hℓ ℓ' hℓ' => by_contra fun hlt => (mem_sdiff.1 hℓ').2 <| mem_filter.2
    ⟨hVQ (mem_sdiff.1 hℓ').1, fun x hx => (not_lt.1 hlt).trans_lt ((mem_filter.1 hℓ).2 x hx)⟩⟩

/-- Different indexing sets give disjoint families of cubes. -/
theorem boxesAt_pairwiseDisjoint (η : OutStr L) (s : Set (Finset (Fin L))) :
    s.PairwiseDisjoint (boxesAt η) :=
  fun _ _ _ _ hne => disjoint_left.2 fun _ hπ hπ' =>
    hne ((boxesAt_starLevels_union_P0Levels hπ).symm.trans (boxesAt_starLevels_union_P0Levels hπ'))

private lemma starAt_mem_boxesAt {η : OutStr L} {V : Finset (Fin L)} {τ : Leaf L}
    (hτ : Leaf.Contributes τ η) (hVZ : V \ initialLevels (innerSetO η) V ⊆ P0LevelsWithin
      (innerSetO η) τ)
    (hZV : P0LevelsWithin (innerSetO η) τ ⊆ V) : Cube.starAt (initialLevels (innerSetO η) V) τ ∈
      boxesAt η V := by
  refine mem_filter.2
    ⟨mem_univ _, fun ℓ => ⟨fun hF => ite_eq_left hF, fun hVF => ?_, fun hQV => ?_, fun hQ => ?_⟩⟩
  · -- at a level of `V ∖ F_V`, which is a level of `Z`, the leaf chooses `P₀`
    rw [Cube.starAt, ite_eq_right (mem_sdiff.1 hVF).2, (mem_filter.1 (hVZ hVF)).2]
  · -- at a level of `Q ∖ V`, which is not a level of `Z`, the leaf chooses another term
    obtain ⟨hQ, hV⟩ := mem_sdiff.1 hQV
    rw [Cube.starAt, ite_eq_right fun hF => hV (initialLevels_subset _ _ hF)]
    cases hterm : τ ℓ with
    | P i j => exact ⟨i, j, rfl⟩
    | P0 => exact absurd (hZV (mem_filter.2 ⟨hQ, hterm⟩)) hV
  · -- outside `Q` the leaf agrees with the private leaf
    rw [Cube.starAt, ite_eq_right fun hF : ℓ ∈ initialLevels (innerSetO η) V => hQ (mem_filter.1
      hF).1,
      (contributes_iff_eq_privateLeaf η τ).1 hτ ℓ hQ]

/-- Assign a cube by starring the initial levels of the padded P0 set. -/
@[expose] def boxOfLeaf (m t : ℕ) (η : OutStr L) (τ : Leaf L) : Cube L :=
  Cube.starAt (initialLevels (innerSetO η) (paddedLevels m t (innerSetO η) (P0LevelsWithin
    (innerSetO η) τ))) τ

/-- The assignment retains its original leaf. -/
theorem mem_leaves_boxOfLeaf (m t : ℕ) (η : OutStr L) (τ : Leaf L) :
    τ ∈ Cube.leaves (boxOfLeaf m t η τ) :=
  Cube.mem_leaves_starAt _ τ

/-- The assigned cube belongs to the family indexed by the padded P0 set. -/
theorem boxOfLeaf_mem_boxesAt (m t : ℕ) {η : OutStr L} {τ : Leaf L} (hτ : Leaf.Contributes τ η) :
    boxOfLeaf m t η τ ∈ boxesAt η (paddedLevels m t (innerSetO η) (P0LevelsWithin (innerSetO η)
      τ)) :=
  starAt_mem_boxesAt hτ
    ((sdiff_initialLevels_subset_iff (paddedLevels_subset m t (P0LevelsWithin_subset _ τ))).2
      (paddedLevels_sdiff_lt m t _ _))
    subset_union_left

/-- Leaf incidence in a family is equivalent to the two P0-set inclusions. -/
theorem exists_mem_boxesAt_leaf_iff {η : OutStr L} {V : Finset (Fin L)} {τ : Leaf L}
    (hτ : Leaf.Contributes τ η) :
    (∃ π ∈ boxesAt η V, τ ∈ Cube.leaves π) ↔
      V \ initialLevels (innerSetO η) V ⊆ P0LevelsWithin (innerSetO η) τ ∧ P0LevelsWithin
        (innerSetO η) τ ⊆ V := by
  refine ⟨fun ⟨π, hπ, hτπ⟩ => ⟨fun ℓ hℓ => mem_filter.2 ⟨by_contra fun hℓQ =>
      privateLeaf_ne_P0 hℓQ (CubeSymbol.term.inj ((boxesAt_outside hπ hℓQ).symm.trans
        (boxesAt_P0 hπ hℓ))),
      Cube.eq_of_mem_leaves hτπ (boxesAt_P0 hπ hℓ)⟩, fun ℓ hℓ => by_contra fun hℓV => ?_⟩,
    fun ⟨hVZ, hZV⟩ => ⟨_, starAt_mem_boxesAt hτ hVZ hZV, Cube.mem_leaves_starAt _ τ⟩⟩
  obtain ⟨i, j, hij⟩ := boxesAt_nine hπ (mem_sdiff.2 ⟨(mem_filter.1 hℓ).1, hℓV⟩)
  exact Term.noConfusion ((mem_filter.1 hℓ).2.symm.trans (Cube.eq_of_mem_leaves hτπ hij))

/-- Within a single family, a leaf determines its cube. -/
theorem boxesAt_leaf_unique {η : OutStr L} {V : Finset (Fin L)} {τ : Leaf L} {π π' : Cube L}
    (hπ : π ∈ boxesAt η V) (hτπ : τ ∈ Cube.leaves π) (hπ' : π' ∈ boxesAt η V) (hτπ' : τ ∈
      Cube.leaves π') :
    π = π' := by
  funext ℓ
  rcases level_cases (innerSetO η) V ℓ with hℓ | hℓ | hℓ | hℓ
  · rw [boxesAt_star hπ hℓ, boxesAt_star hπ' hℓ]
  · rw [boxesAt_P0 hπ hℓ, boxesAt_P0 hπ' hℓ]
  · exact (boxesAt_eq_term_of_leaf hπ hτπ hℓ).trans (boxesAt_eq_term_of_leaf hπ' hτπ' hℓ).symm
  · rw [boxesAt_outside hπ hℓ, boxesAt_outside hπ' hℓ]

/-- The prescribed padding is the unique set satisfying both incidence inclusions. -/
theorem paddedLevels_unique {L : ℕ} (m t : ℕ) (ht : t ≤ m) (Q Z : Finset (Fin L)) (hQ : Q.card = m)
    (hZ : Z ⊆ Q) (hZc : Z.card ≤ m - t) (V : Finset (Fin L)) :
    (V ⊆ Q ∧ V.card = m - t ∧ V \ initialLevels Q V ⊆ Z ∧ Z ⊆ V) ↔ V = paddedLevels m t Q Z := by
  refine ⟨fun ⟨hVQ, hVc, hVZ, hZV⟩ => ?_, ?_⟩
  · have hlow := eq_lowest_of_lt (sdiff_subset_sdiff hVQ le_rfl)
      (sdiff_sdiff_sdiff_cancel_right hZV ▸ (sdiff_initialLevels_subset_iff hVQ).1 hVZ)
    rw [card_sdiff_of_subset hZV, hVc] at hlow
    rw [paddedLevels, ← hlow, union_sdiff_of_subset hZV]
  · rintro rfl
    exact ⟨paddedLevels_subset m t hZ, card_paddedLevels ht hQ hZ hZc,
      (sdiff_initialLevels_subset_iff (paddedLevels_subset m t hZ)).2
        (paddedLevels_sdiff_lt m t Q Z), subset_union_left⟩

/-- The families cover exactly the contributing leaves above the threshold. -/
theorem contributes_high_iff_mem_box_leaves {L : ℕ} (m t : ℕ) (ht : t ≤ m) (η : OutStr L) (hη :
  (innerSetO η).card = m)
    (τ : Leaf L) :
    (Leaf.Contributes τ η ∧ (t : ℤ) ≤ order m τ) ↔
      ∃ π ∈ (boxLevelSets m t η).biUnion (boxesAt η), τ ∈ Cube.leaves π := by
  constructor
  · -- "Conversely, a leaf τ contributing to w, of order at least t," is a leaf of its box.
    rintro ⟨hτ, hord⟩
    exact ⟨boxOfLeaf m t η τ, mem_biUnion.2 ⟨_, mem_powersetCard.2
      ⟨paddedLevels_subset m t (P0LevelsWithin_subset _ τ),
        card_paddedLevels ht hη (P0LevelsWithin_subset _ τ) (card_P0LevelsWithin_le hτ hord)⟩,
      boxOfLeaf_mem_boxesAt m t hτ⟩, mem_leaves_boxOfLeaf m t η τ⟩
  · -- "Every leaf of a box of 𝓑_V agrees with the private leaf of w outside Q, so it contributes
    rintro ⟨π, hπ, hτπ⟩
    obtain ⟨V, hV, hπV⟩ := mem_biUnion.1 hπ
    exact ⟨(contributes_iff_eq_privateLeaf η τ).2 fun ℓ hℓ =>
        Cube.eq_of_mem_leaves hτπ (boxesAt_outside hπV hℓ),
      le_order_of_mem_leaves ht (boxesAt_isBox hV hπV) hτπ⟩

private lemma eq_paddedLevels_of_mem_leaves {m t : ℕ} (ht : t ≤ m) {η : OutStr L}
    (hη : (innerSetO η).card = m) {τ : Leaf L} (hτ : Leaf.Contributes τ η)
    (hord : (t : ℤ) ≤ order m τ) {V : Finset (Fin L)} (hV : V ∈ boxLevelSets m t η) {π : Cube L}
    (hπ : π ∈ boxesAt η V) (hτπ : τ ∈ Cube.leaves π) :
    V = paddedLevels m t (innerSetO η) (P0LevelsWithin (innerSetO η) τ) := by
  obtain ⟨hVQ, hVc⟩ := mem_powersetCard.1 hV
  obtain ⟨hVZ, hZV⟩ := (exists_mem_boxesAt_leaf_iff hτ).1 ⟨π, hπ, hτπ⟩
  exact (paddedLevels_unique m t ht _ _ hη (P0LevelsWithin_subset _ τ) (card_P0LevelsWithin_le hτ
    hord) V).1 ⟨hVQ, hVc, hVZ, hZV⟩

/-- Each high-order contributing leaf lies in exactly one output box. -/
theorem existsUnique_box_containing_leaf {L : ℕ} (m t : ℕ) (ht : t ≤ m) (η : OutStr L) (hη :
  (innerSetO η).card = m)
    (τ : Leaf L) (hτ : Leaf.Contributes τ η) (hord : (t : ℤ) ≤ order m τ) :
    ∃! π : Cube L, π ∈ (boxLevelSets m t η).biUnion (boxesAt η) ∧ τ ∈ Cube.leaves π := by
  obtain ⟨π, hπ, hτπ⟩ := (contributes_high_iff_mem_box_leaves m t ht η hη τ).1 ⟨hτ, hord⟩
  refine ⟨π, ⟨hπ, hτπ⟩, fun π' ⟨hπ', hτπ'⟩ => ?_⟩
  obtain ⟨V, hV, hπV⟩ := mem_biUnion.1 hπ
  obtain ⟨V', hV', hπV'⟩ := mem_biUnion.1 hπ'
  obtain rfl : V' = V := (eq_paddedLevels_of_mem_leaves ht hη hτ hord hV' hπV' hτπ').trans
    (eq_paddedLevels_of_mem_leaves ht hη hτ hord hV hπV hτπ).symm
  exact boxesAt_leaf_unique hπV' hτπ' hπV hτπ

/-- A sum splits into low-order leaves and the disjoint output boxes. -/
theorem sum_contributing_eq_low_add_boxes {G : Type*} [AddCommMonoid G] (m t : ℕ) (ht : t ≤ m)
    (η : OutStr L) (hη : (innerSetO η).card = m) (g : Leaf L → G) :
    ∑ τ : Leaf L with Leaf.Contributes τ η, g τ =
      ∑ τ ∈ lowLeaves m t η, g τ + ∑ V ∈ boxLevelSets m t η, ∑ π ∈ boxesAt η V, ∑ τ ∈ Cube.leaves
        π, g τ := by
  have hdisjoint :
      (((boxLevelSets m t η).biUnion (boxesAt η) : Finset (Cube L)) : Set (Cube L)).PairwiseDisjoint
        Cube.leaves := fun π hπ π' hπ' hne => disjoint_left.2 fun τ hτ hτ' => by
    obtain ⟨hc, hord⟩ := (contributes_high_iff_mem_box_leaves m t ht η hη τ).2 ⟨π, hπ, hτ⟩
    exact hne ((existsUnique_box_containing_leaf m t ht η hη τ hc hord).unique ⟨hπ, hτ⟩ ⟨hπ', hτ'⟩)
  have hhigh : ((boxLevelSets m t η).biUnion (boxesAt η)).biUnion Cube.leaves =
      univ.filter fun τ : Leaf L => Leaf.Contributes τ η ∧ ¬ order m τ < (t : ℤ) := by
    ext τ
    rw [mem_biUnion, mem_filter, not_lt, ← contributes_high_iff_mem_box_leaves m t ht η hη τ]
    simp only [mem_univ, true_and]
  rw [← sum_biUnion (boxesAt_pairwiseDisjoint η _), ← sum_biUnion hdisjoint, hhigh, lowLeaves,
    ← filter_filter, ← filter_filter, sum_filter_add_sum_filter_not]

/-- The signed bilinear product equals the complete query expression. -/
theorem bilinearProduct_eq_boxQuery (m t : ℕ) (ht : t ≤ m) (a : LeftStr L → ℤ) (b : RightStr L → ℤ)
    (η : OutStr L) (hη : (innerSetO η).card = m) : bilinearProduct a b η = boxQuery m t a b η :=
  sum_contributing_eq_low_add_boxes m t ht η hη fun τ => encodeLeft τ a * encodeRight τ b

/-- Low-order leaves and box leaves account for each contributing leaf once. -/
theorem card_low_add_box_leaves (m t : ℕ) (ht : t ≤ m) (η : OutStr L)
    (hη : (innerSetO η).card = m) :
    (lowLeaves m t η).card + ∑ π ∈ (boxLevelSets m t η).biUnion (boxesAt η), (Cube.leaves π).card
      = 10 ^ m := by
  conv_rhs => rw [← card_filter_contributes η hη, card_eq_sum_ones,
    sum_contributing_eq_low_add_boxes m t ht η hη]
  rw [sum_biUnion (boxesAt_pairwiseDisjoint η _)]
  simp only [card_eq_sum_ones]

/-- The exact query counts are given by the existing alpha function. -/
theorem box_query_counts {L : ℕ} (m t : ℕ) (ht : t ≤ m) (η : OutStr L)
    (hη : (innerSetO η).card = m) :
    (lowLeaves m t η).card = ∑ d ∈ range t, alpha m d ∧
      ∑ V ∈ boxLevelSets m t η, (boxesAt η V).card = alpha m t ∧
      ((boxLevelSets m t η).biUnion (boxesAt η)).card = alpha m t := by
  have hsum : ∑ V ∈ boxLevelSets m t η, (boxesAt η V).card = alpha m t := by
    rw [sum_congr rfl fun V hV => card_boxesAt m t ht η hη V hV, sum_const, boxLevelSets,
      card_powersetCard, hη, Nat.choose_symm ht, smul_eq_mul, alpha]
  refine ⟨?_, hsum, by rw [card_biUnion (boxesAt_pairwiseDisjoint η _), hsum]⟩
  -- "α_d leaves of order d contribute to w"
  have hlow : lowLeaves m t η = (range t).biUnion fun d =>
      univ.filter fun τ : Leaf L => Leaf.Contributes τ η ∧ order m τ = d := by
    ext τ
    simp only [lowLeaves, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
    exact ⟨fun ⟨hτ, hlt⟩ => ⟨(order m τ).toNat, by have := order_nonneg hη hτ; omega, hτ,
        (Int.toNat_of_nonneg (order_nonneg hη hτ)).symm⟩,
      fun ⟨d, hd, hτ, heq⟩ => ⟨hτ, by omega⟩⟩
  rw [hlow, card_biUnion fun d _ d' _ hne => disjoint_left.2 fun _ hd hd' => hne
      (Int.ofNat_inj.1 ((mem_filter.1 hd).2.2.symm.trans (mem_filter.1 hd').2.2))]
  exact sum_congr rfl fun d _ => card_contributing_of_order η hη d

/-- An output box belongs to the global box set at its actual star count. -/
theorem mem_boxesWithStars_of_mem_boxesAt {L : ℕ} (m t : ℕ) (η : OutStr L) (V : Finset (Fin L))
  (hV : V ∈ boxLevelSets m t η)
    (π : Cube L) (hπ : π ∈ boxesAt η V) : π ∈ boxesWithStars L m t (initialLevels (innerSetO η)
      V).card :=
  mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, boxesAt_isBox hV hπ⟩, by rw [boxesAt_starLevels hπ]⟩

end

section

/-! ## Output boxes indexed by leaves of exact threshold order -/

variable {L m t : ℕ} {η : OutStr L} {τ : Leaf L}

/-- An output box has exactly the prescribed combined star and P0 count. -/
theorem card_starLevels_add_card_P0Levels {π : Cube L} (hπ : π ∈ (boxLevelSets m t η).biUnion
  (boxesAt η)) :
    (Cube.starLevels π).card + (Cube.P0Levels π).card = m - t := by
  obtain ⟨V, hV, hπV⟩ := mem_biUnion.1 hπ
  rw [← card_union_of_disjoint (Cube.disjoint_starLevels_P0Levels π),
    boxesAt_starLevels_union_P0Levels hπV, (mem_powersetCard.1 hV).2]

/-- Star the P0 coordinates preceding every non-P0 inner coordinate. -/
@[expose] def starBelow (η : OutStr L) (τ : Leaf L) : Cube L :=
  Cube.starAt (initialLevels (innerSetO η) (P0LevelsWithin (innerSetO η) τ)) τ

private lemma card_P0LevelsWithin_eq (hτ : Leaf.Contributes τ η) (hord : order m τ = t) :
    (P0LevelsWithin (innerSetO η) τ).card = m - t := by
  have := order_eq_sub_card_P0LevelsWithin m η τ hτ
  omega

private lemma paddedLevels_eq_self (Q Z : Finset (Fin L)) (hZ : Z.card = m - t) : paddedLevels m t
  Q Z = Z := by
  simp [paddedLevels, lowest, hZ]

/-- At exact threshold order, the padded construction is the initial-star construction. -/
theorem boxOfLeaf_eq_starBelow (hτ : Leaf.Contributes τ η) (hord : order m τ = t) :
    boxOfLeaf m t η τ = starBelow η τ := by
  rw [boxOfLeaf, starBelow, paddedLevels_eq_self _ _ (card_P0LevelsWithin_eq hτ hord)]

/-- Initial starring retains the original leaf. -/
theorem mem_leaves_starBelow (η : OutStr L) (τ : Leaf L) : τ ∈ Cube.leaves (starBelow η τ) :=
  Cube.mem_leaves_starAt _ τ

/-- A contributing leaf of exact threshold order gives an eligible output box. -/
theorem starBelow_mem (hτ : Leaf.Contributes τ η) (hord : order m τ = t) :
    starBelow η τ ∈ (boxLevelSets m t η).biUnion (boxesAt η) := by
  have hmem := boxOfLeaf_mem_boxesAt m t hτ
  rw [boxOfLeaf_eq_starBelow hτ hord, paddedLevels_eq_self _ _ (card_P0LevelsWithin_eq hτ hord)]
    at hmem
  exact mem_biUnion.2 ⟨_, mem_powersetCard.2 ⟨filter_subset _ _, card_P0LevelsWithin_eq hτ hord⟩,
    hmem⟩

/-- Completing the initial stars recovers the original leaf. -/
theorem starsToP0_starBelow (η : OutStr L) (τ : Leaf L) : Cube.starsToP0 (starBelow η τ) = τ :=
  Cube.starsToP0_starAt fun _ hℓ => mem_P0Levels.2 (mem_filter.1 (initialLevels_subset _ _ hℓ)).2

/-- Completing an output box gives a contributing leaf of exact threshold order. -/
theorem starsToP0_of_mem (ht : t ≤ m) (hη : (innerSetO η).card = m) {π : Cube L}
    (hπ : π ∈ (boxLevelSets m t η).biUnion (boxesAt η)) :
    Leaf.Contributes (Cube.starsToP0 π) η ∧ order m (Cube.starsToP0 π) = t := by
  refine ⟨((contributes_high_iff_mem_box_leaves m t ht η hη _).2 ⟨π, hπ, Cube.starsToP0_mem_leaves
    π⟩).1, ?_⟩
  rw [order, card_P0Levels_starsToP0, card_starLevels_add_card_P0Levels hπ]
  omega

/-- Each output box has exactly one exact-threshold leaf giving its initial-star form. -/
theorem existsUnique_starBelow_eq (ht : t ≤ m) (hη : (innerSetO η).card = m) {π : Cube L}
    (hπ : π ∈ (boxLevelSets m t η).biUnion (boxesAt η)) :
    ∃! τ : Leaf L, (Leaf.Contributes τ η ∧ order m τ = t) ∧ starBelow η τ = π := by
  obtain ⟨hτ, hord⟩ := starsToP0_of_mem ht hη hπ
  refine ⟨Cube.starsToP0 π, ⟨⟨hτ, hord⟩, ?_⟩, ?_⟩
  · -- both are boxes of `η` with this leaf, and by Lemma 28 there is only one
    exact (existsUnique_box_containing_leaf m t ht η hη _ hτ hord.ge).unique
      ⟨starBelow_mem hτ hord, mem_leaves_starBelow η _⟩ ⟨hπ, Cube.starsToP0_mem_leaves π⟩
  · rintro τ ⟨-, rfl⟩
    exact (starsToP0_starBelow η τ).symm

end

end Cslib.Algorithms.MatrixMultiplication.Schonhage
