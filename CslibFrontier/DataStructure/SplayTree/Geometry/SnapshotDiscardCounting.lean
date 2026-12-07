/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.MarcusTardos
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotIntervalBundling
import CslibFrontier.DataStructure.SplayTree.Geometry.UniformGridCounting
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Tactic.Ring

/-!
# Discard counts for a weakly visible history

Uses source contacts, Marcus–Tardos uniform cell bounds, and history row bounds to bound
discarded strictly visible points by coarse-grid occupancy: child vertices inside occupied parent
cells, source-vertex gap slots, and same-parent-band receipt discards.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.sourceCell`: `(keyBand, sourceBand)` coarse source cell
  of a point.
* `Cslib.DataStructure.SplayTree.Geometry.representativesInSourceCell`: points in a fixed coarse
  source cell.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.card_uniformOccupied_le`: Marcus–Tardos linear bound on
  `uniformOccupied X D` in terms of `max n X.length ⌈/⌉ D`.
* `sum_card_child_vertices_in_occupied_parent_cells_le_of_avoids`: child vertices used in occupied
  parent cell pieces are linear in child grid width under pattern avoidance.
* `Cslib.DataStructure.SplayTree.Geometry.card_representatives_in_parent_source_time_le_of_avoids`:
  empty-source receipts discarded within their parent time band are linear in child grid width.
* `Cslib.DataStructure.SplayTree.Geometry.card_image_sourceVertex_le`: bound on distinct parent
  source vertices by time bands plus occupied cells.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-! ### Marcus–Tardos uniform-occupancy bound -/

private theorem uniformOccupied_coordinates_lt_ceilDiv {n : ℕ} {X : List (Fin n)}
    {D : ℕ} (hD : 0 < D) {q : ℕ × ℕ} (hq : q ∈ uniformOccupied X D) :
    q.1 < max n X.length ⌈/⌉ D ∧ q.2 < max n X.length ⌈/⌉ D := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  have hcover : max n X.length ≤ max n X.length ⌈/⌉ D * D := Nat.le_ceilDiv_mul hD
  have hdiv : ∀ j, j < max n X.length → j / D < max n X.length ⌈/⌉ D := fun j hj =>
    (Nat.div_lt_iff_lt_mul hD).mpr (lt_of_lt_of_le hj hcover)
  obtain ⟨_, hhi⟩ := row_bounds_of_mem_initialGrid hp
  exact ⟨hdiv _ (lt_of_lt_of_le p.1.isLt (le_max_left _ _)), hdiv _ (by omega)⟩

/-- Marcus–Tardos linear bound on the number of occupied `D × D` cells of `initialGrid X`. -/
theorem card_uniformOccupied_le {n k : ℕ} {X : List (Fin n)}
    {π : Equiv.Perm (Fin k)} {D : ℕ} (hD : 0 < D)
    (havoid : AvoidsPermutation π (initialGrid X)) :
    (uniformOccupied X D).card ≤
      permutationLinearConstant k * (max n X.length ⌈/⌉ D) := by
  classical
  let O := uniformOccupied X D
  let B := max n X.length ⌈/⌉ D
  have hcoords : ∀ q ∈ O, q.1 < B ∧ q.2 < B :=
    fun q hq => uniformOccupied_coordinates_lt_ceilDiv hD hq
  have hproj : ∀ proj : ℕ × ℕ → ℕ, (∀ q ∈ O, proj q < B) → (O.image proj).card ≤ B :=
    fun proj hlt => (Finset.card_le_card fun j hj => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (hlt q hq)).trans_eq (Finset.card_range B)
  exact card_le_permutationLinearConstant_mul_of_card_le B
    (hproj Prod.fst fun q hq => (hcoords q hq).1)
    (hproj Prod.snd fun q hq => (hcoords q hq).2)
    (avoidsPermutation_image_monotone
      (uniformKeyBand_monotone D) (uniformTimeBand_monotone D) havoid)

/-! ### Source cells and discard counting -/

/-- The source cell of a point in history `G`. -/
@[expose] def sourceCell {n : ℕ} (G : History n) (D : ℕ) (p : Point n) : ℕ × ℕ :=
  (uniformKeyBand D p.1, sourceBand G D p)

/-- All points of `E` in one source cell. -/
@[expose] def representativesInSourceCell {n : ℕ} (G : History n) (D : ℕ)
    (E : Finset (Point n)) (Q : ℕ × ℕ) : Finset (Point n) :=
  E.filter fun p => sourceCell G D p = Q

private theorem sum_card_child_vertices_in_occupied_parent_cells_le {n D d : ℕ}
    (X : List (Fin n)) (G : History n) (E : Finset (Point n)) (hd : 0 < d) :
    (∑ Q ∈ uniformOccupied X (D * d),
      ((representativesInSourceCell G (D * d) E Q).image
        (sourceVertex X D G)).card) ≤
      d * (uniformOccupied X (D * d)).card + (uniformOccupied X D).card := by
  rw [uniformOccupied_mul]
  unfold sourceVertex representativesInSourceCell sourceCell
  simpa only [uniformKeyBand_mul, sourceBand_mul] using
    sum_card_child_vertices_in_occupied_parent_cells_le_of_child_bands
      (uniformOccupied X D) E (fun p => uniformKeyBand D p.1) (sourceBand G D) hd

private theorem sourceVertex_mem_uniformGapSlots {n D : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    {p : Point n} (hp : p ∈ strictlyVisible X G) (hD : 0 < D) :
    sourceVertex X D G p ∈ uniformGapSlots (uniformOccupied X D) (X.length ⌈/⌉ D) := by
  let u := sourceBand G D p
  let O := uniformOccupied X D
  obtain ⟨_, _, _, _, hpos, _⟩ := (mem_strictlyVisible.mp hp).2
  obtain ⟨_, hlen⟩ := hG.row_bounds (colHeightBelow_mem_of_pos hpos).1
  have hsource : (colHeightBelow G p.1 p.2 - 1).toNat < X.length := by omega
  have hu : u < X.length ⌈/⌉ D := by
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    apply lt_of_lt_of_le hsource
    simpa only [Nat.mul_comm] using Nat.le_ceilDiv_mul hD
  have hg : gapIndex O u (uniformKeyBand D p.1) ≤ (occupiedColumns O u).card := by
    unfold gapIndex Finset.orderedRank
    exact Finset.card_filter_le _ _
  apply Finset.mem_biUnion.mpr
  refine ⟨u, Finset.mem_range.mpr hu, Finset.mem_image.mpr ?_⟩
  exact ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hg), rfl⟩

private theorem no_raw_in_empty_parent_gap {n W D : ℕ} {X : List (Fin n)}
    {G : History n} {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E)
    {p q : Point n} (hep : sourceCell G W p ∉ uniformOccupied X W)
    (heq : sourceCell G W q ∉ uniformOccupied X W)
    (hparent : sourceVertex X W G p = sourceVertex X W G q) :
    ∀ r ∈ E, uniformTimeBand W r.2 = sourceBand G W p →
      ¬ (min p.1 q.1 ≤ accessColAt X r ∧ accessColAt X r ≤ max p.1 q.1) := by
  intro r hr ht hkey
  let O := uniformOccupied X W
  let u := sourceBand G W p
  let a := uniformKeyBand W p.1
  let b := uniformKeyBand W q.1
  have huq : sourceBand G W q = u := (congrArg Prod.fst hparent).symm
  have hgap : SameEmptyGap O u a b := by
    refine ⟨hep, ?_, ?_⟩
    · change (b, sourceBand G W q) ∉ O at heq
      rwa [huq] at heq
    · have hg := congrArg Prod.snd hparent
      change gapIndex O u a = gapIndex O (sourceBand G W q) b at hg
      rwa [huq] at hg
  obtain ⟨k, hk, hrow, _⟩ := (mem_strictlyVisible.mp (hE.subset_strictlyVisible hr)).2
  have horig : (accessColAt X r, r.2) ∈ initialGrid X := by
    rw [accessColAt_eq_getElem X hk hrow, hrow]
    exact mem_initialGrid_iff.mpr ⟨k, hk, rfl⟩
  have hocc : (uniformKeyBand W (accessColAt X r), u) ∈ O :=
    Finset.mem_image.mpr ⟨(accessColAt X r, r.2), horig, Prod.ext rfl ht⟩
  have hkb : min a b ≤ uniformKeyBand W (accessColAt X r) ∧
      uniformKeyBand W (accessColAt X r) ≤ max a b := by
    rcases le_total p.1 q.1 with h | h
    · have hband : a ≤ b := uniformKeyBand_monotone W h
      rw [min_eq_left hband, max_eq_right hband]
      rw [min_eq_left h, max_eq_right h] at hkey
      exact ⟨uniformKeyBand_monotone W hkey.1, uniformKeyBand_monotone W hkey.2⟩
    · have hband : b ≤ a := uniformKeyBand_monotone W h
      rw [min_eq_right hband, max_eq_left hband]
      rw [min_eq_right h, max_eq_left h] at hkey
      exact ⟨uniformKeyBand_monotone W hkey.1, uniformKeyBand_monotone W hkey.2⟩
  exact (sameEmptyGap_iff_no_occupied_between O u a b).mp hgap _ hkb hocc

private theorem eq_of_receipts_in_parent_source_time {n D d : ℕ} {X : List (Fin n)}
    {G : History n} {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E)
    {p q : Point n} (hp : p ∈ E) (hq : q ∈ E)
    (hep : sourceCell G (D * d) p ∉ uniformOccupied X (D * d))
    (heq : sourceCell G (D * d) q ∉ uniformOccupied X (D * d))
    (hrp : uniformTimeBand (D * d) p.2 = sourceBand G (D * d) p)
    (hrq : uniformTimeBand (D * d) q.2 = sourceBand G (D * d) q)
    (hchild : sourceBand G D p = sourceBand G D q)
    (hparent : sourceVertex X (D * d) G p = sourceVertex X (D * d) G q) : p = q := by
  by_contra hne
  have huq : sourceBand G (D * d) q = sourceBand G (D * d) p := (congrArg Prod.fst hparent).symm
  have hnobar := no_raw_in_empty_parent_gap hE hep heq hparent
  have hdisjoint := hE.rays_disjoint p hp q hq hne
    (child_vertex_eq_of_parent_vertex_eq hep heq hchild hparent)
  rcases hdisjoint with h | h
  · exact hnobar q hq (hrq.trans huq)
      ⟨(min_le_left _ _).trans h, (hE.rightward q hq).le.trans (le_max_right _ _)⟩
  · exact hnobar p hp hrp
      ⟨(min_le_right _ _).trans h, (hE.rightward p hp).le.trans (le_max_left _ _)⟩

private theorem card_representatives_in_parent_source_time_le {n D d : ℕ} {X : List (Fin n)}
    {G : History n} (hG : WeaklyVisible X G)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) (hd : 0 < d)
    (hempty : ∀ p ∈ E, sourceCell G (D * d) p ∉ uniformOccupied X (D * d))
    (hsame : ∀ p ∈ E, uniformTimeBand (D * d) p.2 = sourceBand G (D * d) p) :
    E.card ≤ d * (X.length ⌈/⌉ (D * d) + (uniformOccupied X (D * d)).card) := by
  let f : Point n → ℕ × (ℕ × ℕ) := fun p => (sourceBand G D p % d, sourceVertex X (D * d) G p)
  let S := uniformGapSlots (uniformOccupied X (D * d)) (X.length ⌈/⌉ (D * d))
  have hmap : (↑E : Set (Point n)).MapsTo f ↑(Finset.range d ×ˢ S) := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd),
      sourceVertex_mem_uniformGapSlots hG (hE.subset_strictlyVisible hp)
        (Nat.mul_pos hE.width_pos hd)⟩
  have hinj : (↑E : Set (Point n)).InjOn f := by
    intro p hp q hq hpq
    have hparent := congrArg Prod.snd hpq
    have hmod := congrArg Prod.fst hpq
    change sourceBand G D p % d = sourceBand G D q % d at hmod
    have hdiv : sourceBand G (D * d) p = sourceBand G (D * d) q := congrArg Prod.fst hparent
    rw [sourceBand_mul, sourceBand_mul] at hdiv
    have hchild : sourceBand G D p = sourceBand G D q := by
      rw [← Nat.mod_add_div (sourceBand G D p) d, ← Nat.mod_add_div (sourceBand G D q) d,
        hmod, hdiv]
    exact eq_of_receipts_in_parent_source_time hE hp hq
      (hempty p hp) (hempty q hq) (hsame p hp) (hsame q hq) hchild hparent
  calc
    E.card ≤ (Finset.range d ×ˢ S).card := Finset.card_le_card_of_injOn f hmap hinj
    _ = d * S.card := by rw [Finset.card_product, Finset.card_range]
    _ ≤ _ := Nat.mul_le_mul_left d (card_uniformGapSlots_le _ _)

/-- The number of parent source vertices is bounded by the number of time bands and occupied
cells. -/
theorem card_image_sourceVertex_le {n D : ℕ} {X : List (Fin n)} {G : History n}
    (hG : WeaklyVisible X G) {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E)
    {W : ℕ} (hW : 0 < W) :
    (E.image (sourceVertex X W G)).card ≤ X.length ⌈/⌉ W + (uniformOccupied X W).card := by
  apply le_trans _ (card_uniformGapSlots_le _ _)
  apply Finset.card_le_card
  intro u hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  exact sourceVertex_mem_uniformGapSlots hG (hE.subset_strictlyVisible hp) hW

/-- The total number of child vertices used in the occupied parent cell pieces is linear in the
child grid width. -/
theorem sum_card_child_vertices_in_occupied_parent_cells_le_of_avoids
    {n D d r : ℕ} {X : List (Fin n)} (G : History n)
    (E : Finset (Point n)) (hlen : X.length = n)
    {π : Equiv.Perm (Fin r)} (havoid : AvoidsPermutation π (initialGrid X))
    (hD : 0 < D) (hd : 0 < d) (hfactor : d ≤ X.length ⌈/⌉ D) :
    (∑ Q ∈ uniformOccupied X (D * d),
      ((representativesInSourceCell G (D * d) E Q).image
        (sourceVertex X D G)).card) ≤
      3 * permutationLinearConstant r * (X.length ⌈/⌉ D) := by
  let C := permutationLinearConstant r
  let B := X.length ⌈/⌉ D
  have hc := card_uniformOccupied_le hD havoid
  have hp := card_uniformOccupied_le (Nat.mul_pos hD hd) havoid
  rw [hlen, max_self, congrArg (· ⌈/⌉ D) hlen.symm] at hc
  rw [hlen, max_self, congrArg (· ⌈/⌉ (D * d)) hlen.symm] at hp
  have hmul := mul_parent_ceilDiv_le_twice_child hD hd hfactor
  calc
    _ ≤ d * (uniformOccupied X (D * d)).card + (uniformOccupied X D).card :=
      sum_card_child_vertices_in_occupied_parent_cells_le X G E hd
    _ ≤ C * (d * (X.length ⌈/⌉ (D * d))) + C * B := by
      refine Nat.add_le_add ?_ hc
      rw [← Nat.mul_left_comm]
      exact Nat.mul_le_mul_left d hp
    _ ≤ C * (2 * B) + C * B := Nat.add_le_add_right (Nat.mul_le_mul_left C hmul) _
    _ = _ := by change C * (2 * B) + C * B = 3 * C * B; ring

/-- For originals avoiding a fixed pattern, the empty-source receipts discarded within their
parent time band cost at most a constant times the number of child bands. -/
theorem card_representatives_in_parent_source_time_le_of_avoids
    {n D d r : ℕ} {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) (hlen : X.length = n)
    {π : Equiv.Perm (Fin r)} (havoid : AvoidsPermutation π (initialGrid X))
    (hd : 0 < d) (hfactor : d ≤ X.length ⌈/⌉ D)
    (hempty : ∀ p ∈ E, sourceCell G (D * d) p ∉ uniformOccupied X (D * d))
    (hsame : ∀ p ∈ E, uniformTimeBand (D * d) p.2 = sourceBand G (D * d) p) :
    E.card ≤ 2 * (1 + permutationLinearConstant r) * (X.length ⌈/⌉ D) := by
  let C := permutationLinearConstant r
  let B := X.length ⌈/⌉ D
  let B' := X.length ⌈/⌉ (D * d)
  have hp := card_uniformOccupied_le (Nat.mul_pos hE.width_pos hd) havoid
  rw [hlen, max_self, congrArg (· ⌈/⌉ (D * d)) hlen.symm] at hp
  have hmul := mul_parent_ceilDiv_le_twice_child hE.width_pos hd hfactor
  calc
    _ ≤ d * (B' + (uniformOccupied X (D * d)).card) :=
      card_representatives_in_parent_source_time_le hG hE hd hempty hsame
    _ ≤ d * (B' + C * B') := Nat.mul_le_mul_left d (Nat.add_le_add_left hp _)
    _ = (1 + C) * (d * B') := by ring
    _ ≤ (1 + C) * (2 * B) := Nat.mul_le_mul_left _ hmul
    _ = _ := by change (1 + C) * (2 * B) = 2 * (1 + C) * B; ring

end Cslib.DataStructure.SplayTree.Geometry
