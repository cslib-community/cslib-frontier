/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.SevenMarker
public import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotDiscardCounting
public import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.DataStructure.SplayTree.Geometry.DatedBarrier
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotMarkers
import CslibFrontier.DataStructure.SplayTree.Geometry.UniformGridCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Marker losses, thinning, and short-ray bounds

This module decomposes a coarse rightward family into occupied-parent-source, early-empty-parent,
and late-empty-parent pieces, thins late-empty rays to one representative per
`(childSourceVertex, parentKeyBand)` pair, and bounds both short and long rays in terms of the
thinned pair count.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.occupiedParentSourceRepresentatives`,
  `lateEmptyParentRepresentatives`, `earlyEmptyParentRepresentatives`: partition of `E` by parent
  source-cell occupancy and receipt time band.
* `Cslib.DataStructure.SplayTree.Geometry.childVertexParentKey`:
  `(sourceVertex X D G p, uniformKeyBand (D * d) p.1)` pair label.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.card_occupiedParentSourceRepresentatives_le`,
  `card_earlyEmptyParentRepresentatives_le`: linear bounds on occupied-source and early-empty
  losses.
* `Cslib.DataStructure.SplayTree.Geometry.exists_thin_childVertexParentKey`: injective thinning
  onto distinct `(childSourceVertex, parentKeyBand)` pairs.
* `Cslib.DataStructure.SplayTree.Geometry.card_representatives_le_pair_count`: combined bound on
  long and short rays by the thinned pair count.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-! ### Occupied and early-empty parent-source losses -/

/-- Points of `E` whose coarsened source cell is occupied in `uniformOccupied X (D * d)`. -/
@[expose] def occupiedParentSourceRepresentatives {n : ℕ} (X : List (Fin n)) (G : History n)
    (D d : ℕ) (E : Finset (Point n)) : Finset (Point n) :=
  E.filter fun p => sourceCell G (D * d) p ∈ uniformOccupied X (D * d)

private theorem occupiedParentSource_fibres_unique {n : ℕ} {X : List (Fin n)} {G : History n}
    {D d : ℕ} {E : Finset (Point n)} {i j : ℕ × ℕ} {v : ℕ × ℕ}
    (hvi : v ∈ (representativesInSourceCell G (D * d) E i).image (sourceVertex X D G))
    (hvj : v ∈ (representativesInSourceCell G (D * d) E j).image (sourceVertex X D G))
    (hkey : i.1 = j.1) : i = j := by
  obtain ⟨p, hp, hpv⟩ := Finset.mem_image.mp hvi
  obtain ⟨q, hq, hqv⟩ := Finset.mem_image.mp hvj
  have hvertexTime : ∀ (u : ℕ × ℕ) (r : Point n),
      r ∈ representativesInSourceCell G (D * d) E u → (sourceVertex X D G r).1 / d = u.2 := by
    intro u r hr
    change sourceBand G D r / d = _
    rw [← sourceBand_mul]
    exact congrArg Prod.snd (Finset.mem_filter.mp hr).2
  have htime := (hvertexTime i p hp).symm.trans
    ((congrArg (fun t => t.1 / d) (hpv.trans hqv.symm)).trans (hvertexTime j q hq))
  exact Prod.ext hkey htime

/-- Points with an occupied coarsened source cell are bounded via target-labeled marker pieces over
`uniformOccupied X (D * d)`. -/
theorem card_occupiedParentSourceRepresentatives_le {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hfactor : d ≤ X.length ⌈/⌉ D)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) :
    (occupiedParentSourceRepresentatives X G D d E).card ≤ markerPieceConstant s *
      (3 * permutationLinearConstant s * (X.length ⌈/⌉ D) + G.card / k +
        2 * permutationLinearConstant s * (X.length ⌈/⌉ D) *
          (k * k * Multiscale.logFactor (s * 7 - 1) d)) := by
  classical
  let I := uniformOccupied X (D * d)
  let Fibre := representativesInSourceCell G (D * d) E
  have hsum := sum_card_coarseMarkerPieces_le hG π havoid hE.width_pos hd hk
    I Prod.fst Fibre (fun _ => .target) (fun _ _ => hE.mono (Finset.filter_subset _ _))
    (fun _ _ _ hp => congrArg Prod.fst (Finset.mem_filter.mp hp).2)
    (fun _ _ _ hp => congrArg Prod.fst (Finset.mem_filter.mp hp).2)
    (fun _ _ h => MarkerLabelRule.noConfusion h)
    (fun _ _ h => MarkerLabelRule.noConfusion h)
    (fun _ _ _ _ _ => occupiedParentSource_fibres_unique)
  have hcard :
      (∑ i ∈ I, (Fibre i).card) = (occupiedParentSourceRepresentatives X G D d E).card :=
    Finset.sum_card_fiberwise_eq_card_filter E I (sourceCell G (D * d))
  rw [hcard] at hsum
  have : NeZero d := ⟨hd.ne'⟩
  have hR := (sum_card_child_vertices_in_occupied_parent_cells_le_of_avoids G E havoid
    hE.width_pos (by simpa only [hlen, max_self] using hfactor)).trans_eq
    (congrArg (fun m => 3 * permutationLinearConstant s * (m ⌈/⌉ D))
      (show max n X.length = X.length by rw [hlen, max_self]))
  have hO := card_uniformOccupied_le (Nat.mul_pos hE.width_pos hd) havoid
  rw [hlen, max_self, congrArg (· ⌈/⌉ (D * d)) hlen.symm] at hO
  have hB := Nat.mul_ceilDiv_mul_le_two_mul_ceilDiv hE.width_pos hd hfactor
  let B := X.length ⌈/⌉ D
  let C := permutationLinearConstant s
  let L := Multiscale.logFactor (s * 7 - 1) d
  have hI : I.card * d ≤ 2 * C * B := calc
    _ ≤ (C * (X.length ⌈/⌉ (D * d))) * d := Nat.mul_le_mul_right _ hO
    _ = C * (d * (X.length ⌈/⌉ (D * d))) := by ring
    _ ≤ C * (2 * B) := Nat.mul_le_mul_left _ hB
    _ = _ := by ring
  refine hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_right hR _) ?_))
  calc
    I.card * (k * k * d * L) = (I.card * d) * (k * k * L) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hI

/-- Points whose coarsened source cell is empty and whose receipt lies in a strictly later parent
time band. -/
@[expose] def lateEmptyParentRepresentatives {n : ℕ} (X : List (Fin n)) (G : History n)
    (D d : ℕ) (E : Finset (Point n)) : Finset (Point n) :=
  E.filter fun p => sourceCell G (D * d) p ∉ uniformOccupied X (D * d) ∧
    sourceBand G (D * d) p < uniformTimeBand (D * d) p.2

/-- Points whose coarsened source cell is empty and whose receipt lies in the same parent time
band. -/
@[expose] def earlyEmptyParentRepresentatives {n : ℕ} (X : List (Fin n)) (G : History n)
    (D d : ℕ) (E : Finset (Point n)) : Finset (Point n) :=
  E.filter fun p => sourceCell G (D * d) p ∉ uniformOccupied X (D * d) ∧
    uniformTimeBand (D * d) p.2 = sourceBand G (D * d) p

theorem card_earlyEmptyParentRepresentatives_le {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d : ℕ} (hd : 0 < d) (hfactor : d ≤ X.length ⌈/⌉ D)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) :
    (earlyEmptyParentRepresentatives X G D d E).card ≤
      2 * (1 + permutationLinearConstant s) * (X.length ⌈/⌉ D) := by
  have : NeZero d := ⟨hd.ne'⟩
  simpa only [earlyEmptyParentRepresentatives, hlen, max_self] using
    card_representatives_in_parent_source_time_le_of_avoids (π := π) hG
      (hE.mono (Finset.filter_subset _ _)) havoid (by simpa only [hlen, max_self] using hfactor)
      (fun _ hp => (Finset.mem_filter.mp hp).2.1)
      (fun _ hp => (Finset.mem_filter.mp hp).2.2)

theorem card_le_occupied_add_early_add_late {n : ℕ}
    (X : List (Fin n)) (G : History n) (D d : ℕ)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) :
    E.card ≤ (occupiedParentSourceRepresentatives X G D d E).card +
      (earlyEmptyParentRepresentatives X G D d E).card +
      (lateEmptyParentRepresentatives X G D d E).card := by
  classical
  let O := occupiedParentSourceRepresentatives X G D d E
  let A := earlyEmptyParentRepresentatives X G D d E
  let L := lateEmptyParentRepresentatives X G D d E
  have hsub : E ⊆ (O ∪ A) ∪ L := by
    intro p hp
    by_cases ho : sourceCell G (D * d) p ∈ uniformOccupied X (D * d)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, ho⟩))
    · obtain ⟨_, _, _, _, hpos, _⟩ := (mem_strictlyVisible.mp (hE.subset_strictlyVisible hp)).2
      have hle : sourceBand G (D * d) p ≤ uniformTimeBand (D * d) p.2 :=
        uniformTimeBand_monotone _ (colHeightBelow_mem_of_pos hpos).2.le
      rcases lt_or_eq_of_le hle with hl | he
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, ho, hl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, ho, he.symm⟩))
  calc
    E.card ≤ ((O ∪ A) ∪ L).card := Finset.card_le_card hsub
    _ ≤ (O ∪ A).card + L.card := Finset.card_union_le (O ∪ A) L
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le O A) _

/-! ### Thinning and long-ray bounds -/

/-- `(childSourceVertex, parentTargetKeyBand)` pair label of point `p`. -/
@[expose] def childVertexParentKey {n : ℕ} (X : List (Fin n)) (G : History n)
    (D d : ℕ) (p : Point n) : (ℕ × ℕ) × ℕ :=
  (sourceVertex X D G p, uniformKeyBand (D * d) p.1)

/-- Select one point from each occupied `(childSourceVertex, parentTargetKeyBand)` pair. -/
theorem exists_thin_childVertexParentKey {n D d : ℕ} (X : List (Fin n)) (G : History n)
    (E : Finset (Point n)) :
    ∃ F ⊆ E, F.card = (E.image (childVertexParentKey X G D d)).card ∧
      F.image (childVertexParentKey X G D d) = E.image (childVertexParentKey X G D d) ∧
      (↑F : Set (Point n)).InjOn (childVertexParentKey X G D d) := by
  let label := childVertexParentKey X G D d
  have hsurj : (↑E : Set (Point n)).SurjOn label ↑(E.image label) :=
    fun _ hb => Finset.mem_image.mp hb
  obtain ⟨F, hsub, hinj, himg⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn (↑E : Set (Point n)) (E.image label) hsurj
  refine ⟨F, fun p hp => hsub hp, ?_, himg, hinj⟩
  exact (Finset.card_image_of_injOn hinj).symm.trans (congrArg Finset.card himg)

/-- Two long rightward rays at the same child vertex cannot end in the same parent key band
because their actual rays would overlap. -/
private theorem eq_of_long_rays_same_childVertexParentKey {n D d : ℕ} {X : List (Fin n)}
    {G : History n} {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E)
    {p q : Point n} (hp : p ∈ E) (hq : q ∈ E)
    (hlongp : uniformKeyBand (D * d) (accessColAt X p) ≠ uniformKeyBand (D * d) p.1)
    (hlongq : uniformKeyBand (D * d) (accessColAt X q) ≠ uniformKeyBand (D * d) q.1)
    (hlabel : childVertexParentKey X G D d p = childVertexParentKey X G D d q) : p = q := by
  by_contra hne
  let band := @uniformKeyBand n (D * d)
  have hmono : Monotone band := uniformKeyBand_monotone _
  have hb : band p.1 = band q.1 := congrArg Prod.snd hlabel
  have hpr : band (accessColAt X p) < band p.1 :=
    lt_of_le_of_ne (hmono (hE.rightward p hp).le) hlongp
  have hqr : band (accessColAt X q) < band q.1 :=
    lt_of_le_of_ne (hmono (hE.rightward q hq).le) hlongq
  rcases hE.rays_disjoint p hp q hq hne (congrArg Prod.fst hlabel) with h | h
  · exact (not_le_of_gt hqr) (hb ▸ hmono h)
  · exact (not_le_of_gt hpr) (hb.symm ▸ hmono h)

/-- The number of long rays is at most the number of occupied
`(childSourceVertex, parentKeyBand)` pairs. -/
private theorem card_long_parent_rays_le {n D d : ℕ} {X : List (Fin n)} {G : History n}
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) :
    (E.filter fun p => uniformKeyBand (D * d) (accessColAt X p) ≠
        uniformKeyBand (D * d) p.1).card ≤ (E.image (childVertexParentKey X G D d)).card := by
  apply Finset.card_le_card_of_injOn (childVertexParentKey X G D d)
  · intro p hp
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
  · intro p hp q hq heq
    obtain ⟨hpE, hpl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqE, hql⟩ := Finset.mem_filter.mp hq
    exact eq_of_long_rays_same_childVertexParentKey hE hpE hqE hpl hql heq

private theorem sum_card_child_vertices_in_parent_key_bands {n D d : ℕ}
    (X : List (Fin n)) (G : History n) (E : Finset (Point n)) :
    (∑ K ∈ E.image (fun p => uniformKeyBand (D * d) p.1),
      ((representativesInKeyBand (D * d) E K).image (sourceVertex X D G)).card) =
      (E.image (childVertexParentKey X G D d)).card := by
  unfold representativesInKeyBand
  rw [sum_card_image_fibres_eq_card_pair_image E
    (fun p => uniformKeyBand (D * d) p.1) (sourceVertex X D G)]
  rw [← Finset.card_image_of_injective _ (@Prod.swap_injective ℕ (ℕ × ℕ))]
  rw [Finset.image_image]
  rfl

private theorem sum_card_child_vertices_in_parent_key_bands_le {n D d : ℕ}
    (X : List (Fin n)) (G : History n) {E F : Finset (Point n)} (hF : F ⊆ E) :
    (∑ K ∈ E.image (fun p => uniformKeyBand (D * d) p.1),
      ((representativesInKeyBand (D * d) F K).image (sourceVertex X D G)).card) ≤
      (E.image (childVertexParentKey X G D d)).card := by
  rw [← sum_card_child_vertices_in_parent_key_bands X G E]
  exact Finset.sum_le_sum fun _ _ =>
    Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset_filter _ hF))

/-! ### Short-ray marker bounds -/

/-- Short rays remaining inside one parent key band, split by whether raw and target share one
child key band (`sameChild = true`) or cross a child band boundary (`sameChild = false`). -/
private def shortRepresentativeRays {n : ℕ} (X : List (Fin n)) (D d : ℕ)
    (E : Finset (Point n)) (sameChild : Bool) : Finset (Point n) :=
  E.filter fun p =>
    uniformKeyBand (D * d) (accessColAt X p) = uniformKeyBand (D * d) p.1 ∧
    decide (uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1) = sameChild

private theorem shortRepresentativeRays_sum_eq {n : ℕ} (X : List (Fin n)) (D d : ℕ)
    (E : Finset (Point n)) (sameChild : Bool) :
    let F := shortRepresentativeRays X D d E sameChild
    let I := E.image (fun p => uniformKeyBand (D * d) p.1)
    (∑ i ∈ I, (representativesInKeyBand (D * d) F i).card) = F.card := by
  intro F I
  have hF : F ⊆ E := Finset.filter_subset _ _
  calc
    _ = (F.filter fun p => uniformKeyBand (D * d) p.1 ∈ I).card :=
      Finset.sum_card_fiberwise_eq_card_filter F I fun p => uniformKeyBand (D * d) p.1
    _ = F.card := by
      rw [Finset.filter_eq_self.mpr]
      exact fun p hp => Finset.mem_image_of_mem _ (hF hp)

private theorem shortRepresentativeRays_raw_props {n D d : ℕ} {X : List (Fin n)} {G : History n}
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) (sameChild : Bool) :
    let F := shortRepresentativeRays X D d E sameChild
    let I := E.image (fun p => uniformKeyBand (D * d) p.1)
    let Fibre := representativesInKeyBand (D * d) F
    let rule := if sameChild then MarkerLabelRule.rawSame else MarkerLabelRule.rawCross
    (∀ i ∈ I, ∀ p ∈ Fibre i, uniformKeyBand (D * d) (markerLabelKey X rule p) = i) ∧
    (∀ i ∈ I, rule = .rawSame → ∀ p ∈ Fibre i,
      uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1) ∧
    (∀ i ∈ I, rule = .rawCross → ∀ p ∈ Fibre i,
      uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1) := by
  intro F I Fibre rule
  have hF : F ⊆ E := Finset.filter_subset _ _
  have hS : ∀ i, Fibre i ⊆ F := fun _ => Finset.filter_subset _ _
  refine ⟨fun i _ p hp => ?_, fun i _ hr p hp => ?_, fun i _ hr p hp => ?_⟩
  · have hraw := ((Finset.mem_filter.mp (hS i hp)).2.1).trans (Finset.mem_filter.mp hp).2
    cases sameChild <;> exact hraw
  · have heq := (Finset.mem_filter.mp (hS i hp)).2.2
    cases sameChild
    · exact MarkerLabelRule.noConfusion hr
    · exact of_decide_eq_true heq
  · have heq := (Finset.mem_filter.mp (hS i hp)).2.2
    cases sameChild
    · exact lt_of_le_of_ne (uniformKeyBand_monotone D (hE.rightward _ (hF (hS i hp))).le)
        (of_decide_eq_false heq)
    · exact MarkerLabelRule.noConfusion hr

/-- Bound short rays for a fixed `sameChild` flag by one marker piece per parent target band. -/
private theorem card_shortRepresentativeRays_le {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hfactor : d ≤ X.length ⌈/⌉ D)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E)
    (sameChild : Bool) :
    (shortRepresentativeRays X D d E sameChild).card ≤ markerPieceConstant s *
      ((E.image (childVertexParentKey X G D d)).card + G.card / k +
        2 * (X.length ⌈/⌉ D) * (k * k * Multiscale.logFactor (s * 7 - 1) d)) := by
  classical
  let F := shortRepresentativeRays X D d E sameChild
  let I := E.image (fun p => uniformKeyBand (D * d) p.1)
  let Fibre := representativesInKeyBand (D * d) F
  let rule := if sameChild then MarkerLabelRule.rawSame else MarkerLabelRule.rawCross
  have hF : F ⊆ E := Finset.filter_subset _ _
  have hS : ∀ i, Fibre i ⊆ F := fun _ => Finset.filter_subset _ _
  have hprops := shortRepresentativeRays_raw_props (d := d) hE sameChild
  have h := sum_card_coarseMarkerPieces_le hG π havoid hE.width_pos hd hk I id Fibre
    (fun _ => rule) (fun i _ => hE.mono ((hS i).trans hF))
    (fun _ _ _ hp => (Finset.mem_filter.mp hp).2) hprops.1 hprops.2.1 hprops.2.2
    fun _ _ _ _ _ _ _ heq => heq
  rw [shortRepresentativeRays_sum_eq X D d E sameChild] at h
  have hR := sum_card_child_vertices_in_parent_key_bands_le (D := D) (d := d) X G hF
  have : NeZero d := ⟨hd.ne'⟩
  have hI : d * I.card ≤ 2 * (X.length ⌈/⌉ D) :=
    (mul_card_image_parent_keyBand_le hE.width_pos (hlen ▸ hfactor) E).trans (by rw [hlen])
  refine h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_right hR _) ?_))
  calc
    I.card * (k * k * d * Multiscale.logFactor (s * 7 - 1) d) =
        (d * I.card) * (k * k * Multiscale.logFactor (s * 7 - 1) d) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hI

private theorem card_representatives_le_long_add_short {n : ℕ} (X : List (Fin n)) (D d : ℕ)
    (E : Finset (Point n)) :
    E.card ≤ (E.filter fun p => uniformKeyBand (D * d) (accessColAt X p) ≠
      uniformKeyBand (D * d) p.1).card +
      (shortRepresentativeRays X D d E true).card +
      (shortRepresentativeRays X D d E false).card := by
  classical
  let L := E.filter fun p => uniformKeyBand (D * d) (accessColAt X p) ≠
    uniformKeyBand (D * d) p.1
  let F := shortRepresentativeRays X D d E true
  let T := shortRepresentativeRays X D d E false
  have hsub : E ⊆ (L ∪ F) ∪ T := by
    intro p hp
    by_cases hparent : uniformKeyBand (D * d) (accessColAt X p) = uniformKeyBand (D * d) p.1
    · by_cases hchild : uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, hparent, decide_eq_true hchild⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hparent, decide_eq_false hchild⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hparent⟩))
  calc
    E.card ≤ ((L ∪ F) ∪ T).card := Finset.card_le_card hsub
    _ ≤ (L ∪ F).card + T.card := Finset.card_union_le (L ∪ F) T
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le L F) _

/-- Total size of a rightward family in terms of occupied `(childSourceVertex, parentKeyBand)`
pairs. -/
theorem card_representatives_le_pair_count {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} (hd : 0 < d) (hk : 0 < k) (hfactor : d ≤ X.length ⌈/⌉ D)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) :
    E.card ≤ (E.image (childVertexParentKey X G D d)).card + 2 * markerPieceConstant s *
      ((E.image (childVertexParentKey X G D d)).card + G.card / k +
        2 * (X.length ⌈/⌉ D) * (k * k * Multiscale.logFactor (s * 7 - 1) d)) := by
  have hlong := card_long_parent_rays_le (d := d) hE
  have htrue := card_shortRepresentativeRays_le hG hlen π havoid hd hk hfactor hE true
  have hfalse := card_shortRepresentativeRays_le hG hlen π havoid hd hk hfactor hE false
  have hb := (card_representatives_le_long_add_short X D d E).trans
    (Nat.add_le_add (Nat.add_le_add hlong htrue) hfalse)
  convert hb using 1
  ring

end Cslib.DataStructure.SplayTree.Geometry
