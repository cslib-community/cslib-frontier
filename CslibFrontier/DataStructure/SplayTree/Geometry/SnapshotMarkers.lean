/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.DataStructure.SplayTree.Geometry.SevenMarker
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotConflicts
import CslibFrontier.DataStructure.SplayTree.Geometry.UniformGridCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Virtual marker rows, piece bounds, and disjoint-region sums

This module partitions a coarse rightward family by source time band, empty-gap index, and
contiguous key chunks, applies the seven-marker chunk bound per parent-key-band piece, and sums
the piece bounds across disjoint `(sourceVertex, parentKeyBand)` pairs sharing the fine-grid
touched-key budget (`sum_card_coarseMarkerPieces_le`).

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.sum_card_coarseMarkerPieces_le`: piece-summed
  seven-marker bound sharing the fine-grid touched-key budget.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-! ### Virtual row identifiers and gap regions -/

/-- Lexicographic identifier `(timeBand, gapIndex, chunkIndex)` for a virtual marker row. -/
private abbrev MarkerVirtualRowId := ℕ ×ₗ (ℕ ×ₗ ℕ)

/-- Time-band component of a `MarkerVirtualRowId`. -/
private def markerRowTime (r : MarkerVirtualRowId) : ℕ := (ofLex r).1

/-- Empty-gap index component of a `MarkerVirtualRowId`. -/
private def markerRowGap (r : MarkerVirtualRowId) : ℕ := (ofLex (ofLex r).2).1

/-- Ordered-chunk component of a `MarkerVirtualRowId`. -/
private def markerRowChunk (r : MarkerVirtualRowId) : ℕ := (ofLex (ofLex r).2).2

/-- Keys in `region` whose band `(uniformKeyBand D x, u)` is empty and has gap index `g`. -/
private def markerGapRegion {n : ℕ} (X : List (Fin n)) (D : ℕ)
    (region : Finset (Fin n)) (u g : ℕ) : Finset (Fin n) :=
  region.filter fun x => (uniformKeyBand D x, u) ∉ uniformOccupied X D ∧
    gapIndex (uniformOccupied X D) u (uniformKeyBand D x) = g

/-- If `region` is key-interval convex, then every `markerGapRegion` inside it is convex. -/
private theorem markerGapRegion_convex {n : ℕ} (X : List (Fin n)) (D : ℕ)
    {region : Finset (Fin n)}
    (hregion : ∀ a ∈ region, ∀ e ∈ region, ∀ x, keyBetween a e x → x ∈ region)
    (u g : ℕ) :
    ∀ a ∈ markerGapRegion X D region u g, ∀ e ∈ markerGapRegion X D region u g,
      ∀ x, keyBetween a e x → x ∈ markerGapRegion X D region u g := by
  intro a ha e he x hax
  obtain ⟨haR, haempty, hag⟩ := Finset.mem_filter.mp ha
  obtain ⟨heR, heempty, heg⟩ := Finset.mem_filter.mp he
  have hno := (sameEmptyGap_iff_no_occupied_between (uniformOccupied X D) u
    (uniformKeyBand D a) (uniformKeyBand D e)).mp ⟨haempty, heempty, hag.trans heg.symm⟩
  have hbetween := keyBetween_band_of_monotone (uniformKeyBand_monotone D) hax
  have hxgap := (sameEmptyGap_iff_no_occupied_between (uniformOccupied X D) u
    (uniformKeyBand D a) (uniformKeyBand D x)).mpr fun z hz => hno z (by
      simp only [Set.mem_uIcc] at hbetween hz ⊢
      omega)
  exact Finset.mem_filter.mpr ⟨hregion a haR e heR x hax, hxgap.2.1, hxgap.2.2.symm.trans hag⟩

/-- Space-time boxes for different source vertices `(u, g)` are disjoint. -/
private theorem markerGapBox_vertex_unique {n : ℕ} {X : List (Fin n)} {D : ℕ}
    (hD : 0 < D) {region region' : Finset (Fin n)} {u g v h : ℕ} {x : Fin n} {t : ℤ}
    (hxu : x ∈ markerGapRegion X D region u g)
    (hxv : x ∈ markerGapRegion X D region' v h)
    (hulo : uniformBandFirst D u ≤ t) (huhi : t ≤ uniformBandLast D u)
    (hvlo : uniformBandFirst D v ≤ t) (hvhi : t ≤ uniformBandLast D v) :
    (u, g) = (v, h) := by
  have htu : 0 < t := lt_of_lt_of_le (by dsimp [uniformBandFirst]; positivity) hulo
  have huv := ((uniformTimeBand_eq_iff hD htu).mpr ⟨hulo, huhi⟩).symm.trans
    ((uniformTimeBand_eq_iff hD htu).mpr ⟨hvlo, hvhi⟩)
  have hug := (Finset.mem_filter.mp hxu).2.2
  have hvg := (Finset.mem_filter.mp hxv).2.2
  exact Prod.ext huv (hug.symm.trans (huv ▸ hvg))

/-- Keys lying in uniform key band `K`. -/
private def uniformKeyRegion (n D K : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => uniformKeyBand D x = K

/-- Keys lying in one uniform key band form a convex region. -/
private theorem uniformKeyRegion_convex (n D K : ℕ) :
    ∀ a ∈ uniformKeyRegion n D K, ∀ e ∈ uniformKeyRegion n D K,
      ∀ x, keyBetween a e x → x ∈ uniformKeyRegion n D K := by
  intro a ha e he x hx
  have haK := (Finset.mem_filter.mp ha).2
  have heK := (Finset.mem_filter.mp he).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have hlo : K ≤ uniformKeyBand D x := by
    rcases min_le_iff.mp hx.1 with hax | hex
    · exact haK ▸ Nat.div_le_div_right hax
    · exact heK ▸ Nat.div_le_div_right hex
  have hhi : uniformKeyBand D x ≤ K := by
    rcases le_max_iff.mp hx.2 with hxa | hxe
    · exact haK ▸ Nat.div_le_div_right hxa
    · exact heK ▸ Nat.div_le_div_right hxe
  omega

/-! ### Virtual marker rows and chunk geometry -/

/-- Exact keys touched in `G` during child time band `u` within the empty-gap region `(u, g)`
restricted to `region`. -/
private def markerTouchedKeys {n : ℕ} (X : List (Fin n)) (G : History n)
    (D : ℕ) (region : Finset (Fin n)) (u g : ℕ) : Finset (Fin n) :=
  touchedKeysInSlab G (uniformBandFirst D u) (uniformBandLast D u)
    (markerGapRegion X D region u g)

/-- Lexicographic virtual row identifier `(sourceTimeBand, gapIndex, chunkIndex)` for `p`. -/
private def markerVirtualRowId {n : ℕ} (X : List (Fin n)) (G : History n)
    (D k : ℕ) (region : Finset (Fin n)) (p : Point n) : MarkerVirtualRowId :=
  let v := sourceVertex X D G p
  toLex (v.1, toLex (v.2, orderedChunkIndex (markerTouchedKeys X G D region v.1 v.2) k p.1))

/-- Finite set of virtual row identifiers occupied by `E`. -/
private def markerVirtualRows {n : ℕ} (X : List (Fin n)) (G : History n)
    (D k : ℕ) (region : Finset (Fin n)) (E : Finset (Point n)) : Finset MarkerVirtualRowId :=
  E.image (markerVirtualRowId X G D k region)

/-- Subtype of virtual row identifiers occupied by `E`. -/
private abbrev MarkerVirtualRows {n : ℕ} (X : List (Fin n)) (G : History n) (D k : ℕ)
    (region : Finset (Fin n)) (E : Finset (Point n)) :=
  ↥(markerVirtualRows X G D k region E)

/-- Exact-key chunk assigned to virtual row `r`. -/
private def markerRowKeys {n : ℕ} (X : List (Fin n)) (G : History n) (D k : ℕ)
    (region : Finset (Fin n)) (r : MarkerVirtualRowId) : Finset (Fin n) :=
  orderedChunk (markerTouchedKeys X G D region (markerRowTime r) (markerRowGap r))
    k (markerRowChunk r)

/-- Representatives in `E` assigned to virtual row `r`. -/
private def markerRowGroups {n : ℕ} (X : List (Fin n)) (G : History n) (D k : ℕ)
    (region : Finset (Fin n)) (E : Finset (Point n)) (r : MarkerVirtualRowId) :
    Finset (Point n) :=
  E.filter fun p => markerVirtualRowId X G D k region p = r

private theorem markerRowTime_id {n : ℕ} (X : List (Fin n)) (G : History n)
    (D k : ℕ) (region : Finset (Fin n)) (p : Point n) :
    markerRowTime (markerVirtualRowId X G D k region p) = sourceBand G D p := rfl

private theorem markerRowGap_id {n : ℕ} (X : List (Fin n)) (G : History n)
    (D k : ℕ) (region : Finset (Fin n)) (p : Point n) :
    markerRowGap (markerVirtualRowId X G D k region p) = (sourceVertex X D G p).2 := rfl

private theorem marker_target_mem_touchedKeys {n : ℕ} {X : List (Fin n)} {G : History n}
    {D : ℕ} {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E)
    {region : Finset (Fin n)} (hregion : ∀ p ∈ E, p.1 ∈ region)
    {p : Point n} (hp : p ∈ E) :
    p.1 ∈ markerTouchedKeys X G D region (sourceVertex X D G p).1 (sourceVertex X D G p).2 := by
  obtain ⟨_, _, _, _, hpos, _⟩ := (mem_strictlyVisible.mp (hE.subset_strictlyVisible hp)).2
  have hbounds := (uniformTimeBand_eq_iff hE.width_pos hpos).mp rfl
  apply mem_touchedKeysInSlab.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hregion p hp, hE.source_empty p hp, rfl⟩,
    colHeightBelow G p.1 p.2, hbounds.1, hbounds.2, (colHeightBelow_mem_of_pos hpos).1⟩

private theorem markerRowKeys_order {n : ℕ} {X : List (Fin n)} {G : History n}
    {D k : ℕ} {region : Finset (Fin n)} {r s : MarkerVirtualRowId}
    (hrs : r < s) (ht : markerRowTime r = markerRowTime s)
    {x y : Fin n} (hx : x ∈ markerRowKeys X G D k region r)
    (hy : y ∈ markerRowKeys X G D k region s) : x < y := by
  have hrest : (ofLex r).2 < (ofLex s).2 := by
    rcases Prod.Lex.lt_iff.mp hrs with h | h
    · exact (lt_irrefl _ (h.trans_eq ht.symm)).elim
    · exact h.2
  rcases Prod.Lex.lt_iff.mp hrest with hgap | hchunk
  · obtain ⟨hxW, _⟩ := mem_orderedChunk.mp hx
    obtain ⟨hyW, _⟩ := mem_orderedChunk.mp hy
    have hxg := (Finset.mem_filter.mp (mem_touchedKeysInSlab.mp hxW).1).2.2
    have hyg := (Finset.mem_filter.mp (mem_touchedKeysInSlab.mp hyW).1).2.2
    have hband : uniformKeyBand D x < uniformKeyBand D y := by
      by_contra hnot
      change markerRowGap r < markerRowGap s at hgap
      rw [← hxg, ← hyg, ht] at hgap
      exact not_lt_of_ge
        (gapIndex_mono (uniformOccupied X D) (markerRowTime s) (le_of_not_gt hnot)) hgap
    by_contra hnot
    have hdiv : uniformKeyBand D y ≤ uniformKeyBand D x :=
      Nat.div_le_div_right (show y.val ≤ x.val from le_of_not_gt hnot)
    omega
  · have hg : markerRowGap r = markerRowGap s := hchunk.1
    exact orderedChunk_lt_of_index_lt hx
      (by simpa only [markerRowKeys, markerRowChunk, ht, hg] using hy) hchunk.2

private theorem markerRowGroups_time_and_vertex {n : ℕ} {X : List (Fin n)} {G : History n}
    {D k : ℕ} {region : Finset (Fin n)} {E : Finset (Point n)}
    {r : MarkerVirtualRowId} {p : Point n} (hp : p ∈ markerRowGroups X G D k region E r) :
    sourceBand G D p = markerRowTime r ∧
      sourceVertex X D G p = (markerRowTime r, markerRowGap r) := by
  have h := (Finset.mem_filter.mp hp).2
  have ht : sourceBand G D p = markerRowTime r := by
    simpa only [markerRowTime_id] using congrArg markerRowTime h
  have hg : (sourceVertex X D G p).2 = markerRowGap r := by
    simpa only [markerRowGap_id] using congrArg markerRowGap h
  exact ⟨ht, Prod.ext ht hg⟩

private theorem markerRowGroups_after_band {n : ℕ} {X : List (Fin n)} {G : History n}
    (hG : WeaklyVisible X G) {D k : ℕ} {region : Finset (Fin n)} {E : Finset (Point n)}
    (hE : IsCoarseRightwardFamily X D G E)
    {r : MarkerVirtualRowId} {p : Point n} (hp : p ∈ markerRowGroups X G D k region E r) :
    uniformBandLast D (markerRowTime r) < p.2 := by
  have hpE := (Finset.mem_filter.mp hp).1
  have hpG := strictlyVisible_subset X G (hE.subset_strictlyVisible hpE)
  have hpos := (hG.row_bounds hpG).1
  have hreceipt := (uniformTimeBand_eq_iff hE.width_pos (by omega : 0 < p.2)).mp rfl
  have hlt := hE.receipt_after p hpE
  rw [(markerRowGroups_time_and_vertex hp).1] at hlt
  exact lt_of_lt_of_le (uniformBandLast_lt_first hlt) hreceipt.1

private theorem markerRowGroups_chunks_disjoint {n : ℕ} (X : List (Fin n)) (G : History n)
    (D k : ℕ) (region : Finset (Fin n))
    {r s : MarkerVirtualRowId} (ht : markerRowTime r = markerRowTime s) (hne : r ≠ s) :
    Disjoint (markerRowKeys X G D k region r) (markerRowKeys X G D k region s) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hne with hrs | hsr
  · exact lt_irrefl x (markerRowKeys_order hrs ht hx hy)
  · exact lt_irrefl x (markerRowKeys_order hsr ht.symm hy hx)

/-- The source-gap/chunk partition of an actual family supplies every local geometric field
required by the seven-marker conflict argument. -/
private theorem representativeChunkGeometry_markerVirtualRows {n : ℕ} {X : List (Fin n)}
    {G : History n} (hG : WeaklyVisible X G) {D k : ℕ} {E : Finset (Point n)}
    (hE : IsCoarseRightwardFamily X D G E) {region : Finset (Fin n)}
    (hconvex : ∀ a ∈ region, ∀ e ∈ region, ∀ x, keyBetween a e x → x ∈ region)
    (hregion : ∀ p ∈ E, p.1 ∈ region) :
    RepresentativeChunkGeometry X G
      (fun r : MarkerVirtualRows X G D k region E => markerRowTime r.val)
      (uniformBandFirst D) (uniformBandLast D)
      (fun r => markerRowKeys X G D k region r.val)
      (fun r => markerRowGroups X G D k region E r.val)
      (fun r => markerGapRegion X D region (markerRowTime r.val) (markerRowGap r.val))
      k (fun r => markerRowChunk r.val) where
  band_order _ _ h := uniformBandLast_lt_first h
  strictlyVisible _ _ hp := hE.subset_strictlyVisible (Finset.mem_filter.mp hp).1
  rightward _ _ hp := hE.rightward _ (Finset.mem_filter.mp hp).1
  source_bounds _ _ hp := by
    obtain ⟨_, _, _, _, hpos, _⟩ :=
      (mem_strictlyVisible.mp (hE.subset_strictlyVisible (Finset.mem_filter.mp hp).1)).2
    exact (uniformTimeBand_eq_iff hE.width_pos hpos).mp (markerRowGroups_time_and_vertex hp).1
  after_band _ _ hp := markerRowGroups_after_band hG hE hp
  target_in_chunk _ _ hp := by
    have hpE := (Finset.mem_filter.mp hp).1
    rw [← (Finset.mem_filter.mp hp).2]
    exact mem_orderedChunk_self k (marker_target_mem_touchedKeys hE hregion hpE)
  rays_disjoint _ p hp q hq hpq := hE.rays_disjoint p (Finset.mem_filter.mp hp).1 q
    (Finset.mem_filter.mp hq).1 hpq
    ((markerRowGroups_time_and_vertex hp).2.trans (markerRowGroups_time_and_vertex hq).2.symm)
  chunks_disjoint _ _ ht hne :=
    markerRowGroups_chunks_disjoint X G D k region ht (fun h => hne (Subtype.ext h))
  band_mono _ _ hrs := (Prod.Lex.toLex_le_toLex'.mp hrs).1
  first_pos u := by dsimp [uniformBandFirst]; positivity
  region_convex _ := markerGapRegion_convex X D hconvex _ _
  chunk_eq _ := rfl
  same_time_keys_order _ _ hrs ht _ hx _ hy := markerRowKeys_order hrs ht hx hy

/-- The number of constructed virtual rows is bounded by one per source vertex plus the total
touched-key budget divided by `k`. -/
private theorem card_markerVirtualRows_le {n : ℕ} {X : List (Fin n)} {G : History n}
    {D k : ℕ} (E : Finset (Point n)) (region : Finset (Fin n)) :
    (markerVirtualRows X G D k region E).card ≤
      (E.image (sourceVertex X D G)).card +
        (∑ v ∈ E.image (sourceVertex X D G),
          (markerTouchedKeys X G D region v.1 v.2).card) / k := by
  classical
  let V := E.image (sourceVertex X D G)
  let W := fun v : ℕ × ℕ => markerTouchedKeys X G D region v.1 v.2
  let M := fun v : ℕ × ℕ => (E.filter fun p => sourceVertex X D G p = v).image Prod.fst
  let C := fun v : ℕ × ℕ => (M v).image (orderedChunkIndex (W v) k)
  let R := fun v : ℕ × ℕ => (C v).image fun i => toLex (v.1, toLex (v.2, i))
  have hsub : markerVirtualRows X G D k region E ⊆ V.biUnion R := fun r hr => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    let v := sourceVertex X D G p
    refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
      Finset.mem_image.mpr ⟨orderedChunkIndex (W v) k p.1, Finset.mem_image.mpr
        ⟨p.1, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩, rfl⟩, rfl⟩⟩
  calc
    _ ≤ (V.biUnion R).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ V, (R v).card := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ V, (C v).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ _ := sum_card_image_orderedChunkIndex_le V W M k

/-- The groups indexed by the constructed virtual rows partition the input family. -/
private theorem sum_card_markerRowGroups {n : ℕ} (X : List (Fin n)) (G : History n)
    (D k : ℕ) (region : Finset (Fin n)) (E : Finset (Point n)) :
    (∑ r : MarkerVirtualRows X G D k region E,
      (markerRowGroups X G D k region E r.val).card) = E.card := by
  classical
  calc
    _ = ∑ r ∈ markerVirtualRows X G D k region E,
        (markerRowGroups X G D k region E r).card :=
      Finset.sum_coe_sort _ fun r => (markerRowGroups X G D k region E r).card
    _ = E.card := (Finset.card_eq_sum_card_image (markerVirtualRowId X G D k region) E).symm

/-! ### Marker piece estimates and disjoint-region sums -/

/-- Total touched keys across the child source vertices of `E` inside parent key band `K`. -/
private def markerPieceTouchedCount {n : ℕ} (X : List (Fin n)) (G : History n)
    (D d K : ℕ) (E : Finset (Point n)) : ℕ :=
  ∑ v ∈ E.image (sourceVertex X D G),
    (markerTouchedKeys X G D (uniformKeyRegion n (D * d) K) v.1 v.2).card

private theorem coarseMarkerPiece_column_inj {n D d k K : ℕ} (hd : 0 < d)
    {X : List (Fin n)} {G : History n} {E : Finset (Point n)}
    (hE : IsCoarseRightwardFamily X D G E) (rule : MarkerLabelRule)
    (hlabel : ∀ p ∈ E, uniformKeyBand (D * d) (markerLabelKey X rule p) = K)
    (hsame : rule = .rawSame → ∀ p ∈ E,
      uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1)
    (hcross : rule = .rawCross → ∀ p ∈ E,
      uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1) :
    let R := uniformKeyRegion n (D * d) K
    let V := MarkerVirtualRows X G D k R E
    let groups := fun r : V => markerRowGroups X G D k R E r.val
    let column : (Σ r : V, ↥(groups r)) → Fin d := fun m =>
      localChildBand D d K hd (markerLabelKey X rule m.2.val)
    Function.Injective fun m : Σ r : V, ↥(groups r) => (column m, m.1) := by
  intro R V groups column p q h
  have hr : p.1 = q.1 := congrArg Prod.snd h
  obtain ⟨hpE, hpr⟩ := Finset.mem_filter.mp p.2.property
  obtain ⟨hqE, hqr⟩ := Finset.mem_filter.mp q.2.property
  have hv : sourceVertex X D G p.2.val = sourceVertex X D G q.2.val := by
    have hrow := hpr.trans ((congrArg Subtype.val hr).trans hqr.symm)
    exact Prod.ext (congrArg markerRowTime hrow) (congrArg markerRowGap hrow)
  have hb := childBand_eq_of_localChildBand_eq hd (hlabel _ hpE) (hlabel _ hqE)
    (congrArg Prod.fst h)
  have heq : p.2.val = q.2.val := by
    cases rule
    · exact hE.key_band_inj _ hpE _ hqE hv hb
    · exact hE.key_band_inj _ hpE _ hqE hv
        ((hsame rfl _ hpE).symm.trans (hb.trans (hsame rfl _ hqE)))
    · by_contra hne
      exact rawBand_ne_of_crossing (hcross rfl _ hpE) (hcross rfl _ hqE)
        (hE.rays_disjoint _ hpE _ hqE hne hv) hb
  exact Sigma.ext hr ((Subtype.heq_iff_coe_eq fun _ => by rw [hr]).mpr heq)

/-- Seven-marker count bound for a single coarse piece in parent key band `K`. -/
private theorem card_coarseMarkerPiece_le {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (π : Equiv.Perm (Fin s))
    (havoid : AvoidsPermutation π (initialGrid X)) {D d k K : ℕ} (hd : 0 < d) (hk : 0 < k)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) (rule : MarkerLabelRule)
    (hregion : ∀ p ∈ E, uniformKeyBand (D * d) p.1 = K)
    (hlabel : ∀ p ∈ E, uniformKeyBand (D * d) (markerLabelKey X rule p) = K)
    (hsame : rule = .rawSame → ∀ p ∈ E,
      uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1)
    (hcross : rule = .rawCross → ∀ p ∈ E,
      uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1) :
    E.card ≤ markerPieceConstant s *
      ((E.image (sourceVertex X D G)).card + markerPieceTouchedCount X G D d K E / k +
        k * k * d * Multiscale.logFactor (s * 7 - 1) d) := by
  classical
  let R := uniformKeyRegion n (D * d) K
  have hR : ∀ p ∈ E, p.1 ∈ R := fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hregion p hp⟩
  let V := MarkerVirtualRows X G D k R E
  let groups := fun r : V => markerRowGroups X G D k R E r.val
  let M := Σ r : V, ↥(groups r)
  let column : M → Fin d := fun m => localChildBand D d K hd (markerLabelKey X rule m.2.val)
  have hrule : (∀ m : M, column m = localChildBand D d K hd m.2.val.1) ∨
      (∀ m : M, column m = localChildBand D d K hd (accessColAt X m.2.val)) := by
    cases rule
    · exact Or.inl fun _ => rfl
    · exact Or.inr fun _ => rfl
    · exact Or.inr fun _ => rfl
  have hinj := coarseMarkerPiece_column_inj (k := k) hd hE rule hlabel hsame hcross
  have hlast : Monotone (uniformBandLast D) := fun a b hab => by
    unfold uniformBandLast
    exact_mod_cast Nat.mul_le_mul_right D (Nat.succ_le_succ hab)
  have hgeom := representativeChunkGeometry_markerVirtualRows (k := k) hG hE
    (uniformKeyRegion_convex n (D * d) K) hR
  have h := card_seven_markers_le hG hgeom hk hlast (localChildBand_monotone D d K hd)
    column hrule hinj π havoid
  have hM : Fintype.card M = E.card := by
    simp only [M, Fintype.card_sigma, Fintype.card_coe]
    exact sum_card_markerRowGroups X G D k R E
  rw [hM] at h
  have hV := card_markerVirtualRows_le (X := X) (G := G) (D := D) (k := k) E R
  let C := markerPieceConstant s - 1
  have hC : markerPieceConstant s = C + 1 := rfl
  have hlog : (Nat.log 2 d + 1) ^ (s * 7 - 1) ≤ Multiscale.logFactor (s * 7 - 1) d := by
    refine Nat.pow_le_pow_left ?_ _
    have hmono := Nat.log_mono_right (b := 2) (show d ≤ 2 * d by omega)
    omega
  calc
    E.card ≤ (C + 1) * ((E.image (sourceVertex X D G)).card +
        markerPieceTouchedCount X G D d K E / k) +
        (k * k) * (C * d * Multiscale.logFactor (s * 7 - 1) d) := by
      refine h.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlog)))
      exact Nat.mul_le_mul_left _
        (by simpa only [Fintype.card_coe, R, markerPieceTouchedCount] using hV)
    _ ≤ markerPieceConstant s * _ := by
      rw [hC, Nat.mul_add (C + 1) ((E.image (sourceVertex X D G)).card +
        markerPieceTouchedCount X G D d K E / k)]
      refine Nat.add_le_add_left ?_ _
      calc
        (k * k) * (C * d * Multiscale.logFactor (s * 7 - 1) d) =
            C * (k * k * d * Multiscale.logFactor (s * 7 - 1) d) := by ring
        _ ≤ (C + 1) * _ := Nat.mul_le_mul_right _ (Nat.le_succ C)

/-- Summing `markerPieceTouchedCount` over pieces with distinct `(sourceVertex, parentKeyBand)`
pairs charges every fine-grid point at most once. -/
private theorem sum_markerPieceTouchedCount_le {n : ℕ} {ι : Type*}
    (X : List (Fin n)) (G : History n) {D d : ℕ} (hD : 0 < D) (I : Finset ι)
    (K : ι → ℕ) (E : ι → Finset (Point n))
    (hunique : ∀ i ∈ I, ∀ j ∈ I, ∀ v,
      v ∈ (E i).image (sourceVertex X D G) → v ∈ (E j).image (sourceVertex X D G) →
      K i = K j → i = j) :
    (∑ i ∈ I, markerPieceTouchedCount X G D d (K i) (E i)) ≤ G.card := by
  classical
  let V := fun i => (E i).image (sourceVertex X D G)
  let pieces := I.sigma V
  let first := fun p : Σ _ : ι, ℕ × ℕ => uniformBandFirst D p.2.1
  let last := fun p : Σ _ : ι, ℕ × ℕ => uniformBandLast D p.2.1
  let region := fun p : Σ _ : ι, ℕ × ℕ =>
    markerGapRegion X D (uniformKeyRegion n (D * d) (K p.1)) p.2.1 p.2.2
  have h := sum_card_touchedKeysInSlab_le G pieces first last region (by
    rintro ⟨i, u⟩ hi ⟨j, v⟩ hj p _ hiLo hiHi hri hjLo hjHi hrj
    have hv : u = v := markerGapBox_vertex_unique hD hri hrj hiLo hiHi hjLo hjHi
    subst v
    have hki : uniformKeyBand (D * d) p.1 = K i :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hri).1).2
    have hkj : uniformKeyBand (D * d) p.1 = K j :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hrj).1).2
    obtain ⟨hiI, hiV⟩ := Finset.mem_sigma.mp hi
    obtain ⟨hjI, hjV⟩ := Finset.mem_sigma.mp hj
    have hij := hunique i hiI j hjI u hiV hjV (hki.symm.trans hkj)
    subst j
    rfl)
  calc
    _ = ∑ p ∈ pieces, (touchedKeysInSlab G (first p) (last p) (region p)).card :=
      Finset.sum_sigma' I V fun i v =>
        (touchedKeysInSlab G (first ⟨i, v⟩) (last ⟨i, v⟩) (region ⟨i, v⟩)).card
    _ ≤ _ := h

/-- Sum the coarse marker piece estimate across disjoint pieces sharing the fine touched-key
budget. -/
theorem sum_card_coarseMarkerPieces_le {n s : ℕ} {ι : Type*}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (π : Equiv.Perm (Fin s))
    (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} (hD : 0 < D) (hd : 0 < d) (hk : 0 < k)
    (I : Finset ι) (K : ι → ℕ) (E : ι → Finset (Point n)) (rule : ι → MarkerLabelRule)
    (hE : ∀ i ∈ I, IsCoarseRightwardFamily X D G (E i))
    (hregion : ∀ i ∈ I, ∀ p ∈ E i, uniformKeyBand (D * d) p.1 = K i)
    (hlabel : ∀ i ∈ I, ∀ p ∈ E i, uniformKeyBand (D * d) (markerLabelKey X (rule i) p) = K i)
    (hsame : ∀ i ∈ I, rule i = .rawSame → ∀ p ∈ E i,
      uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1)
    (hcross : ∀ i ∈ I, rule i = .rawCross → ∀ p ∈ E i,
      uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1)
    (hunique : ∀ i ∈ I, ∀ j ∈ I, ∀ v,
      v ∈ (E i).image (sourceVertex X D G) → v ∈ (E j).image (sourceVertex X D G) →
      K i = K j → i = j) :
    (∑ i ∈ I, (E i).card) ≤ markerPieceConstant s *
      ((∑ i ∈ I, ((E i).image (sourceVertex X D G)).card) + G.card / k +
        I.card * (k * k * d * Multiscale.logFactor (s * 7 - 1) d)) := by
  have hW := sum_markerPieceTouchedCount_le X G (d := d) hD I K E hunique
  have hquot : (∑ i ∈ I, markerPieceTouchedCount X G D d (K i) (E i) / k) ≤ G.card / k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _).trans hW
  let C := markerPieceConstant s
  let R := fun i => ((E i).image (sourceVertex X D G)).card
  let W := fun i => markerPieceTouchedCount X G D d (K i) (E i) / k
  let J := k * k * d * Multiscale.logFactor (s * 7 - 1) d
  calc
    _ ≤ ∑ i ∈ I, C * (R i + W i + J) :=
      Finset.sum_le_sum fun i hi => card_coarseMarkerPiece_le hG π havoid hd hk (hE i hi)
        (rule i) (hregion i hi) (hlabel i hi) (hsame i hi) (hcross i hi)
    _ = C * ((∑ i ∈ I, R i) + (∑ i ∈ I, W i) + I.card * J) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left hquot _) _)

end Cslib.DataStructure.SplayTree.Geometry
