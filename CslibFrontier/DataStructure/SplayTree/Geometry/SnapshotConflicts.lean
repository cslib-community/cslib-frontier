/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.DataStructure.SplayTree.Geometry.DatedBarrier
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.SlabCapture
public import CslibFrontier.Foundations.Data.Finset.Rank
public import Mathlib.Data.Fintype.Sigma
import CslibFrontier.DataStructure.SplayTree.Geometry.SevenMarker
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotIntervalBundling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Ordered key chunks, conflict counting, and seven-marker slab capture

This module partitions finite key sets into contiguous `k`-element chunks (`orderedChunkIndex`,
`orderedChunk`), packages chunk-indexed virtual-row geometry (`RepresentativeRowGeometry`,
`RepresentativeChunkGeometry`), and proves the rectangular seven-marker bound
`card_seven_markers_le` via slab capture and inner-outer conflict deletion.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.orderedChunkIndex`, `orderedChunk`: contiguous
  `k`-element chunks indexed by `Finset.orderedRank W x / k`.
* `Cslib.DataStructure.SplayTree.Geometry.RepresentativeRowGeometry`: local properties of virtual
  rows of rightward strictly visible points.
* `Cslib.DataStructure.SplayTree.Geometry.RepresentativeChunkGeometry`: virtual-row geometry
  whose key sets are contiguous ordered chunks of touched keys.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.mem_orderedChunk`, `mem_orderedChunk_self`,
  `orderedChunk_lt_of_index_lt`: chunk membership and order separation.
* `Cslib.DataStructure.SplayTree.Geometry.sum_card_image_orderedChunkIndex_le`: virtual-row chunk
  count bound across pieces.
* `Cslib.DataStructure.SplayTree.Geometry.card_seven_markers_le`: rectangular seven-marker bound
  via slab capture and conflict deletion.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-! ### Contiguous ordered key chunks -/

/-- Chunk index `Finset.orderedRank W x / k` for chunk size `k`. -/
@[expose] def orderedChunkIndex {α : Type*} [LinearOrder α] (W : Finset α) (k : ℕ) (x : α) : ℕ :=
  Finset.orderedRank W x / k

/-- Contiguous `i`-th chunk of `W` of size at most `k`. -/
@[expose] def orderedChunk {α : Type*} [LinearOrder α] (W : Finset α) (k i : ℕ) : Finset α :=
  W.filter fun x => orderedChunkIndex W k x = i

@[simp] theorem mem_orderedChunk {α : Type*} [LinearOrder α]
    {W : Finset α} {k i : ℕ} {x : α} :
    x ∈ orderedChunk W k i ↔ x ∈ W ∧ orderedChunkIndex W k x = i := by
  simp [orderedChunk]

private theorem orderedChunkIndex_mono {α : Type*} [LinearOrder α] (W : Finset α) (k : ℕ) :
    Monotone (orderedChunkIndex W k) :=
  fun _ _ hxy => Nat.div_le_div_right (Finset.orderedRank_mono W hxy)

theorem mem_orderedChunk_self {α : Type*} [LinearOrder α] {W : Finset α}
    (k : ℕ) {x : α} (hx : x ∈ W) : x ∈ orderedChunk W k (orderedChunkIndex W k x) :=
  mem_orderedChunk.mpr ⟨hx, rfl⟩

/-- Chunks are contiguous in the original exact-key order. -/
private theorem mem_orderedChunk_of_between {α : Type*} [LinearOrder α] {W : Finset α}
    {k i : ℕ} {x y z : α} (hx : x ∈ orderedChunk W k i)
    (hz : z ∈ orderedChunk W k i) (hyW : y ∈ W) (hxy : x ≤ y) (hyz : y ≤ z) :
    y ∈ orderedChunk W k i := by
  obtain ⟨_, hxid⟩ := mem_orderedChunk.mp hx
  obtain ⟨_, hzid⟩ := mem_orderedChunk.mp hz
  have hlow := orderedChunkIndex_mono W k hxy
  have hhigh := orderedChunkIndex_mono W k hyz
  exact mem_orderedChunk.mpr ⟨hyW, by omega⟩

/-- Different chunks have disjoint ordered key spans. -/
theorem orderedChunk_lt_of_index_lt {α : Type*} [LinearOrder α] {W : Finset α}
    {k i j : ℕ} {x y : α} (hx : x ∈ orderedChunk W k i)
    (hy : y ∈ orderedChunk W k j) (hij : i < j) : x < y := by
  obtain ⟨_, hxid⟩ := mem_orderedChunk.mp hx
  obtain ⟨_, hyid⟩ := mem_orderedChunk.mp hy
  by_contra hnot
  have := orderedChunkIndex_mono W k (le_of_not_gt hnot)
  omega

/-- Every chunk of positive chunk size `k` has cardinality at most `k`. -/
private theorem card_orderedChunk_le {α : Type*} [LinearOrder α] (W : Finset α)
    {k : ℕ} (hk : 0 < k) (i : ℕ) : (orderedChunk W k i).card ≤ k := by
  classical
  have hsub :
      (orderedChunk W k i).image (Finset.orderedRank W) ⊆ Finset.Ico (i * k) ((i + 1) * k) := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    have hid : Finset.orderedRank W x / k = i := (mem_orderedChunk.mp hx).2
    have hlo := Nat.div_mul_le_self (Finset.orderedRank W x) k
    have hhi := Nat.lt_mul_div_succ (Finset.orderedRank W x) hk
    rw [hid] at hlo hhi
    exact Finset.mem_Ico.mpr ⟨hlo, by simpa only [Nat.mul_comm] using hhi⟩
  have hinj : Set.InjOn (Finset.orderedRank W) (orderedChunk W k i) := fun x hx y hy hxy =>
    (Finset.orderedRank_strictMonoOn W).injOn
      (mem_orderedChunk.mp hx).1 (mem_orderedChunk.mp hy).1 hxy
  calc
    (orderedChunk W k i).card = ((orderedChunk W k i).image (Finset.orderedRank W)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico (i * k) ((i + 1) * k)).card := Finset.card_le_card hsub
    _ = k := by simp only [Nat.card_Ico, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

private theorem card_image_orderedChunkIndex_le {α : Type*} [LinearOrder α]
    (W : Finset α) (k : ℕ) (M : Finset α) :
    (M.image (orderedChunkIndex W k)).card ≤ 1 + W.card / k := by
  classical
  have hsub : M.image (orderedChunkIndex W k) ⊆ Finset.range (W.card / k + 1) := by
    intro i hi
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_range.mpr
    have hle : Finset.orderedRank W x / k ≤ W.card / k :=
      Nat.div_le_div_right (Finset.orderedRank_le_card W x)
    change Finset.orderedRank W x / k < W.card / k + 1
    omega
  simpa only [Finset.card_range, Nat.add_comm] using Finset.card_le_card hsub

/-- Across a finite collection of pieces, virtual marker rows cost at most one per piece plus
total touched keys divided by the chunk size. -/
theorem sum_card_image_orderedChunkIndex_le {α ι : Type*} [LinearOrder α]
    (V : Finset ι) (W M : ι → Finset α) (k : ℕ) :
    (∑ v ∈ V, ((M v).image (orderedChunkIndex (W v) k)).card) ≤
      V.card + (∑ v ∈ V, (W v).card) / k := by
  have hquot : (∑ v ∈ V, (W v).card / k) ≤ (∑ v ∈ V, (W v).card) / k := by
    by_cases hk : k = 0
    · subst hk; simp
    · apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk)).mpr
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ => Nat.div_mul_le_self _ _
  calc
    _ ≤ ∑ v ∈ V, (1 + (W v).card / k) :=
      Finset.sum_le_sum fun v _ => card_image_orderedChunkIndex_le (W v) k (M v)
    _ = V.card + ∑ v ∈ V, (W v).card / k := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
    _ ≤ _ := Nat.add_le_add_left hquot _

/-! ### Conflict uniqueness and counting -/

private theorem receipt_le_later_contact {n : ℕ} {G : History n} {p : Point n} {t : ℤ}
    (ht : (p.1, t) ∈ G) (hprev : colHeightBelow G p.1 p.2 < t) : p.2 ≤ t := by
  by_contra h
  have hle : t ≤ colHeightBelow G p.1 p.2 := le_colHeightBelow_of_mem ht (lt_of_not_ge h)
  exact (not_le_of_gt hprev) hle

/-- Two inner source slabs with the same target key cannot both conflict with an earlier outer
slab and the same inner key pair. The earlier receipt raw would lie inside the later conflict's
empty rectangle. -/
private theorem no_later_conflict_of_same_inner_keys {n : ℕ} {X : List (Fin n)} {G : History n}
    {pB pF qF : Point n}
    (hpB : accessColAt X pB < pB.1) (hpF : pF ∈ strictlyVisible X G)
    (hqF : qF ∈ strictlyVisible X G) (hpFr : accessColAt X pF < pF.1)
    (hBF : pB.1 < pF.1) (hdisj : RightRaysDisjoint X pB pF) (hkey : pF.1 = qF.1)
    {lo hi : ℤ} {a e : Fin n}
    (hsource : lo < colHeightBelow G pF.1 pF.2)
    (hsource_order : colHeightBelow G pF.1 pF.2 < colHeightBelow G qF.1 qF.2)
    (hsource_end : colHeightBelow G qF.1 qF.2 ≤ hi) (haB : a ≤ pB.1) (hFe : pF.1 ≤ e)
    (hempty : NoOriginalInSlab X lo hi a e) : False := by
  have hraw := raw_between_of_rightRaysDisjoint hpB hpFr hBF hdisj
  obtain ⟨_, i, hi_lt, hrow, _, hposF, _⟩ := mem_strictlyVisible.mp hpF
  obtain ⟨_, _, _, _, _, hposQ, _⟩ := mem_strictlyVisible.mp hqF
  have hqsource : (pF.1, colHeightBelow G qF.1 qF.2) ∈ G := by
    simpa only [hkey] using (colHeightBelow_mem_of_pos hposQ).1
  have hreceipt := receipt_le_later_contact hqsource hsource_order
  have hrawmem : (accessColAt X pF, pF.2) ∈ initialGrid X :=
    accessColAt_mem_initialGrid (by omega) (by omega)
  have hFlt : colHeightBelow G pF.1 pF.2 < pF.2 := (colHeightBelow_mem_of_pos hposF).2
  have hafe : a ≤ e := le_trans haB (le_trans (le_of_lt hBF) hFe)
  apply hempty (accessColAt X pF, pF.2) hrawmem (lt_trans hsource hFlt) (hreceipt.trans hsource_end)
  simpa only [keyBetween, min_eq_left hafe, max_eq_right hafe] using
    And.intro (haB.trans hraw.1) ((le_of_lt hraw.2).trans hFe)

/-- Local properties of virtual rows of rightward strictly visible points. -/
structure RepresentativeRowGeometry {n : ℕ} {B V : Type*} [LinearOrder B]
    (X : List (Fin n)) (G : History n) (band : V → B)
    (first last : B → ℤ) (keys : V → Finset (Fin n))
    (groups : V → Finset (Point n)) : Prop where
  /-- Distinct bands have strictly ordered time slabs. -/
  band_order : ∀ i j, i < j → last i < first j
  /-- Every group member is strictly visible in `G` with respect to `X`. -/
  strictlyVisible : ∀ r p, p ∈ groups r → p ∈ strictlyVisible X G
  /-- Every group member is rightward relative to its row's access column. -/
  rightward : ∀ r p, p ∈ groups r → accessColAt X p < p.1
  /-- Every group member's previous date lies inside its virtual row's time band. -/
  source_bounds : ∀ r p, p ∈ groups r →
    first (band r) ≤ colHeightBelow G p.1 p.2 ∧ colHeightBelow G p.1 p.2 ≤ last (band r)
  /-- Every group member's receipt lies strictly after its virtual row's time band. -/
  after_band : ∀ r p, p ∈ groups r → last (band r) < p.2
  /-- Every group member's target key lies in its virtual row's key chunk. -/
  target_in_chunk : ∀ r p, p ∈ groups r → p.1 ∈ keys r
  /-- Distinct members of the same group have disjoint rightward rays. -/
  rays_disjoint : ∀ r p, p ∈ groups r → ∀ q, q ∈ groups r → p ≠ q →
    RightRaysDisjoint X p q
  /-- Distinct virtual rows in the same time band have disjoint key chunks. -/
  chunks_disjoint : ∀ r s, band r = band s → r ≠ s → Disjoint (keys r) (keys s)

/-- Identifying data of a representative conflict between an outer row, inner row, and inner key
pair. -/
private structure RepresentativeConflict (V : Type*) (n : ℕ) where
  /-- Outer virtual row whose chunk contains the bracketing and inner keys. -/
  outer : V
  /-- Inner virtual row whose strictly visible points hit `low` and `high`. -/
  inner : V
  /-- Smaller inner exact key. -/
  low : Fin n
  /-- Larger inner exact key. -/
  high : Fin n
  deriving DecidableEq

private instance {V : Type*} [Fintype V] (n : ℕ) : Fintype (RepresentativeConflict V n) :=
  Fintype.ofEquiv (V × V × Fin n × Fin n) {
    toFun := fun ⟨outer, inner, low, high⟩ => ⟨outer, inner, low, high⟩
    invFun := fun p => (p.outer, p.inner, p.low, p.high)
    left_inv := by rintro ⟨_, _, _, _⟩; rfl
    right_inv := by intro p; cases p; rfl }

/-- An outer chunk and inner source slab conflict if the inner pair is also in the outer chunk
and some outer bracket contains no original in the intervening half-open time slab. -/
private structure IsRepresentativeConflict {n : ℕ} {B V : Type*} [LT B]
    (X : List (Fin n)) (band : V → B) (last : B → ℤ)
    (keys : V → Finset (Fin n)) (groups : V → Finset (Point n))
    (c : RepresentativeConflict V n) : Prop where
  /-- The inner virtual row lies in a strictly later time band than the outer row. -/
  later : band c.outer < band c.inner
  /-- The inner key pair is strictly increasing. -/
  increasing : c.low < c.high
  /-- The lower inner key belongs to the outer row's key chunk. -/
  low_outer : c.low ∈ keys c.outer
  /-- The higher inner key belongs to the outer row's key chunk. -/
  high_outer : c.high ∈ keys c.outer
  /-- Some point in the inner group has target key `c.low`. -/
  low_inner : ∃ p ∈ groups c.inner, p.1 = c.low
  /-- Some point in the inner group has target key `c.high`. -/
  high_inner : ∃ p ∈ groups c.inner, p.1 = c.high
  /-- An outer bracket around `[c.low, c.high]` has no original in the intervening slab. -/
  bracket : ∃ a ∈ keys c.outer, ∃ e ∈ keys c.outer,
    a < c.low ∧ c.high < e ∧
      NoOriginalInSlab X (last (band c.outer)) (last (band c.inner)) a e

open scoped Classical in
/-- Finite set of all valid representative conflicts for this virtual row system. -/
private noncomputable def representativeConflicts {n : ℕ} {B V : Type*} [LT B] [Fintype V]
    (X : List (Fin n)) (band : V → B) (last : B → ℤ)
    (keys : V → Finset (Fin n)) (groups : V → Finset (Point n)) :
    Finset (RepresentativeConflict V n) :=
  Finset.univ.filter (IsRepresentativeConflict X band last keys groups)

private theorem mem_representativeConflicts {n : ℕ} {B V : Type*} [LT B] [Fintype V]
    {X : List (Fin n)} {band : V → B} {last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {c : RepresentativeConflict V n} :
    c ∈ representativeConflicts X band last keys groups ↔
      IsRepresentativeConflict X band last keys groups c := by
  classical
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨Finset.mem_univ _, h⟩⟩

private theorem not_two_conflicts_in_increasing_inner_bands {n : ℕ} {B V : Type*} [LinearOrder B]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (geometry : RepresentativeRowGeometry X G band first last keys groups)
    {c d : RepresentativeConflict V n}
    (hc : IsRepresentativeConflict X band last keys groups c)
    (hd : IsRepresentativeConflict X band last keys groups d)
    (houter : c.outer = d.outer) (hlow : c.low = d.low) (hhigh : c.high = d.high)
    (hbands : band c.inner < band d.inner) : False := by
  obtain ⟨pB, hpB, hpBkey⟩ := hc.low_inner
  obtain ⟨pF, hpF, hpFkey⟩ := hc.high_inner
  obtain ⟨qF, hqF, hqFkey⟩ := hd.high_inner
  obtain ⟨a, _, e, _, halow, hhighe, hempty⟩ := hd.bracket
  have hpBF : pB.1 < pF.1 := by simpa only [hpBkey, hpFkey] using hc.increasing
  have hne : pB ≠ pF := fun heq => (ne_of_lt hpBF) (congrArg Prod.fst heq)
  have hsp := geometry.source_bounds c.inner pF hpF
  have hsq := geometry.source_bounds d.inner qF hqF
  apply no_later_conflict_of_same_inner_keys
    (lo := last (band d.outer)) (hi := last (band d.inner)) (a := a) (e := e)
    (geometry.rightward c.inner pB hpB) (geometry.strictlyVisible c.inner pF hpF)
    (geometry.strictlyVisible d.inner qF hqF) (geometry.rightward c.inner pF hpF) hpBF
    (geometry.rays_disjoint c.inner pB hpB pF hpF hne) (hpFkey.trans (hhigh.trans hqFkey.symm))
  · have horder := geometry.band_order (band c.outer) (band c.inner) hc.later
    rw [houter] at horder
    exact lt_of_lt_of_le horder hsp.1
  · exact lt_of_le_of_lt hsp.2 (lt_of_lt_of_le (geometry.band_order _ _ hbands) hsq.1)
  · exact hsq.2
  · exact le_of_lt (halow.trans_eq (hlow.symm.trans hpBkey.symm))
  · rw [hpFkey, hhigh]; exact le_of_lt hhighe
  · exact hempty

/-- The outer virtual row and inner exact key pair uniquely determine the inner virtual row. -/
private theorem representativeConflict_inner_unique {n : ℕ} {B V : Type*} [LinearOrder B]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (geometry : RepresentativeRowGeometry X G band first last keys groups)
    {c d : RepresentativeConflict V n}
    (hc : IsRepresentativeConflict X band last keys groups c)
    (hd : IsRepresentativeConflict X band last keys groups d)
    (houter : c.outer = d.outer) (hlow : c.low = d.low) (hhigh : c.high = d.high) :
    c.inner = d.inner := by
  rcases lt_trichotomy (band c.inner) (band d.inner) with hlt | heq | hgt
  · exact (not_two_conflicts_in_increasing_inner_bands geometry hc hd houter hlow hhigh hlt).elim
  · by_contra hne
    obtain ⟨pF, hpF, hpFkey⟩ := hc.high_inner
    obtain ⟨qF, hqF, hqFkey⟩ := hd.high_inner
    have hcKey : c.high ∈ keys c.inner := hpFkey ▸ geometry.target_in_chunk _ _ hpF
    have hdKey : c.high ∈ keys d.inner :=
      hhigh.symm ▸ (hqFkey ▸ geometry.target_in_chunk _ _ hqF)
    exact Finset.disjoint_left.mp (geometry.chunks_disjoint _ _ heq hne) hcKey hdKey
  · exact (not_two_conflicts_in_increasing_inner_bands geometry hd hc
      houter.symm hlow.symm hhigh.symm hgt).elim

/-- A chunk of at most `k` exact keys contributes at most `k²` conflicts per virtual row. -/
private theorem card_representativeConflicts_le {n : ℕ} {B V : Type*} [LinearOrder B] [Fintype V]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (geometry : RepresentativeRowGeometry X G band first last keys groups)
    {k : ℕ} (hkeys : ∀ r, (keys r).card ≤ k) :
    (representativeConflicts X band last keys groups).card ≤ Fintype.card V * (k * k) := by
  classical
  let S := representativeConflicts X band last keys groups
  let f : S → Σ r : V, (keys r) × (keys r) := fun c =>
    ⟨c.val.outer, ⟨c.val.low, (mem_representativeConflicts.mp c.property).low_outer⟩,
      ⟨c.val.high, (mem_representativeConflicts.mp c.property).high_outer⟩⟩
  have hf : Function.Injective f := by
    intro c d h
    have houter : c.val.outer = d.val.outer := congrArg Sigma.fst h
    have hlow : c.val.low = d.val.low := congrArg (fun x => (x.2.1 : Fin n)) h
    have hhigh : c.val.high = d.val.high := congrArg (fun x => (x.2.2 : Fin n)) h
    have hinner := representativeConflict_inner_unique geometry
      (mem_representativeConflicts.mp c.property) (mem_representativeConflicts.mp d.property)
      houter hlow hhigh
    apply Subtype.ext
    calc
      c.val = ⟨c.val.outer, c.val.inner, c.val.low, c.val.high⟩ := rfl
      _ = ⟨d.val.outer, d.val.inner, d.val.low, d.val.high⟩ := by
        rw [houter, hinner, hlow, hhigh]
      _ = d.val := rfl
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_prod] at hcard
  calc
    S.card ≤ ∑ r : V, (keys r).card * (keys r).card := hcard
    _ ≤ ∑ _r : V, k * k := Finset.sum_le_sum fun r _ => Nat.mul_le_mul (hkeys r) (hkeys r)
    _ = Fintype.card V * (k * k) := by simp

/-! ### Seven-marker conflicts and chunk geometry -/

/-- A source-row system whose key sets are the ordered chunks of all touched keys in a convex
spatial region. -/
structure RepresentativeChunkGeometry {n : ℕ} {B V : Type*}
    [LinearOrder B] [LinearOrder V]
    (X : List (Fin n)) (G : History n) (band : V → B) (first last : B → ℤ)
    (keys : V → Finset (Fin n)) (groups : V → Finset (Point n))
    (region : V → Finset (Fin n)) (k : ℕ) (chunkIndex : V → ℕ) : Prop
    extends RepresentativeRowGeometry X G band first last keys groups where
  /-- Virtual rows map monotonically to time bands. -/
  band_mono : Monotone band
  /-- Every time band starts at a positive integer row. -/
  first_pos : ∀ D, 0 < first D
  /-- Each spatial region is key-interval convex. -/
  region_convex : ∀ r a, a ∈ region r → ∀ e, e ∈ region r →
    ∀ x, keyBetween a e x → x ∈ region r
  /-- Each row's key set is the `chunkIndex r`-th chunk of touched keys in its slab and region. -/
  chunk_eq : ∀ r, keys r = orderedChunk
    (touchedKeysInSlab G (first (band r)) (last (band r)) (region r)) k (chunkIndex r)
  /-- Earlier virtual rows within the same time band occupy strictly smaller keys. -/
  same_time_keys_order : ∀ r s, r < s → band r = band s →
    ∀ x ∈ keys r, ∀ y ∈ keys s, x < y

private theorem seven_marker_disjoint_of_labels {n d : ℕ} {B V : Type*} [LinearOrder B]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (geometry : RepresentativeRowGeometry X G band first last keys groups)
    (rows : Fin 2 → V) (p : Fin 7 → Point n)
    (hmem : ∀ i, p i ∈ groups (rows (sevenColumnPattern i)))
    {keyBand : Fin n → Fin d} (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = keyBand (p i).1) ∨
      (∀ i, labels i = keyBand (accessColAt X (p i)))) :
    ∀ i j, sevenColumnPattern i = sevenColumnPattern j → i ≠ j →
      RightRaysDisjoint X (p i) (p j) := by
  intro i j hpattern hij
  have hpne : p i ≠ p j := by
    intro heq
    have hleq : labels i = labels j := by
      rcases hlabel with h | h <;> rw [h i, h j, heq]
    exact hij (hlabels.injective hleq)
  exact geometry.rays_disjoint _ _ (hmem i) _ (by simpa only [hpattern] using hmem j) hpne

private theorem seven_marker_bands_lt {n : ℕ} {B V : Type*} [LinearOrder B] [LinearOrder V]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    {rows : Fin 2 → V} (hrows : StrictMono rows) {e b : Fin n}
    (hE : e ∈ keys (rows 0)) (hB : b ∈ keys (rows 1)) (hBE : b < e) :
    band (rows 0) < band (rows 1) := by
  have hrow01 := hrows (by decide : (0 : Fin 2) < 1)
  refine lt_of_le_of_ne (geometry.band_mono hrow01.le) fun heq => ?_
  exact (not_lt_of_ge hBE.le) (geometry.same_time_keys_order _ _ hrow01 heq _ hE _ hB)

private theorem promote_inner_key_to_outer_chunk {n : ℕ} {B V : Type*}
    [LinearOrder B] [LinearOrder V]
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    (rows : Fin 2 → V) (p : Fin 7 → Point n) (hbands : band (rows 0) < band (rows 1))
    (hA : (p 0).1 ∈ keys (rows 0)) (hE : (p 5).1 ∈ keys (rows 0))
    (hempty : NoOriginalInSlab X (last (band (rows 0))) (last (band (rows 1)))
      (p 0).1 (p 5).1)
    {x : Fin n} (hAx : (p 0).1 < x) (hxE : x < (p 5).1)
    (hxgroup : ∃ g ∈ groups (rows 1), g.1 = x) : x ∈ keys (rows 0) := by
  let W := touchedKeysInSlab G (first (band (rows 0))) (last (band (rows 0))) (region (rows 0))
  have hAchunk : (p 0).1 ∈ orderedChunk W k (chunkIndex (rows 0)) := by
    simpa only [geometry.chunk_eq (rows 0)] using hA
  have hEchunk : (p 5).1 ∈ orderedChunk W k (chunkIndex (rows 0)) := by
    simpa only [geometry.chunk_eq (rows 0)] using hE
  obtain ⟨hAregion, ta, htaLo, htaHi, hta⟩ :=
    mem_touchedKeysInSlab.mp (mem_orderedChunk.mp hAchunk).1
  obtain ⟨hEregion, te, hteLo, hteHi, hte⟩ :=
    mem_touchedKeysInSlab.mp (mem_orderedChunk.mp hEchunk).1
  obtain ⟨g, hg, hgkey⟩ := hxgroup
  have hvis := geometry.strictlyVisible _ _ hg
  obtain ⟨_, _, _, _, _, hposg, _⟩ := mem_strictlyVisible.mp hvis
  have hsource := geometry.source_bounds _ _ hg
  have hsourcePast : last (band (rows 0)) < colHeightBelow G g.1 g.2 :=
    lt_of_lt_of_le (geometry.band_order _ _ hbands) hsource.1
  have hsourceMem : (x, colHeightBelow G g.1 g.2) ∈ G := by
    simpa only [hgkey] using (colHeightBelow_mem_of_pos hposg).1
  have hempty' :
      NoOriginalInSlab X (last (band (rows 0))) (colHeightBelow G g.1 g.2) (p 0).1 (p 5).1 :=
    fun q hq hlo hhi hbr => hempty q hq hlo (hhi.trans hsource.2) hbr
  have htouch := exists_touch_in_earlier_slab hG (geometry.first_pos _) hAx hxE
    hta hte htaLo hteLo htaHi hteHi hsourceMem hsourcePast hempty'
  have hxbracket : keyBetween (p 0).1 (p 5).1 x := by
    simpa only [keyBetween, min_eq_left (lt_trans hAx hxE).le,
      max_eq_right (lt_trans hAx hxE).le] using And.intro hAx.le hxE.le
  have hxW : x ∈ W := mem_touchedKeysInSlab.mpr
    ⟨geometry.region_convex _ _ hAregion _ hEregion _ hxbracket, htouch⟩
  rw [geometry.chunk_eq (rows 0)]
  exact mem_orderedChunk_of_between hAchunk hEchunk hxW hAx.le hxE.le

/-- An ordered seven-marker occurrence with no original in its outer bracket produces an actual
conflict. -/
private theorem seven_marker_conflict_of_no_original {n d : ℕ}
    {B V : Type*} [LinearOrder B] [LinearOrder V]
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    (rows : Fin 2 → V) (hrows : StrictMono rows)
    (p : Fin 7 → Point n) (hmem : ∀ i, p i ∈ groups (rows (sevenColumnPattern i)))
    {keyBand : Fin n → Fin d} (hkeyBand : Monotone keyBand)
    (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = keyBand (p i).1) ∨
      (∀ i, labels i = keyBand (accessColAt X (p i))))
    (hempty : NoOriginalInSlab X (last (band (rows 0))) (last (band (rows 1)))
      (p 0).1 (p 5).1) :
    IsRepresentativeConflict X band last keys groups ⟨rows 0, rows 1, (p 2).1, (p 3).1⟩ := by
  have hright : ∀ i, accessColAt X (p i) < (p i).1 := fun i => geometry.rightward _ _ (hmem i)
  have hdisj := seven_marker_disjoint_of_labels geometry.toRepresentativeRowGeometry
    rows p hmem labels hlabels hlabel
  obtain ⟨hAB, hBF, hFE, _, _⟩ :=
    seven_marker_bracket_of_labels X p hkeyBand labels hlabels hlabel hright hdisj
  have hp0 : p 0 ∈ groups (rows 0) := by simpa [sevenColumnPattern] using hmem 0
  have hp5 : p 5 ∈ groups (rows 0) := by simpa [sevenColumnPattern] using hmem 5
  have hp2 : p 2 ∈ groups (rows 1) := by simpa [sevenColumnPattern] using hmem 2
  have hp3 : p 3 ∈ groups (rows 1) := by simpa [sevenColumnPattern] using hmem 3
  have hA := geometry.target_in_chunk _ _ hp0
  have hE := geometry.target_in_chunk _ _ hp5
  have hB := geometry.target_in_chunk _ _ hp2
  have hbands := seven_marker_bands_lt geometry hrows hE hB (lt_trans hBF hFE)
  have hBouter := promote_inner_key_to_outer_chunk hG geometry rows p hbands hA hE hempty
    hAB (lt_trans hBF hFE) ⟨p 2, hp2, rfl⟩
  have hFouter := promote_inner_key_to_outer_chunk hG geometry rows p hbands hA hE hempty
    (lt_trans hAB hBF) hFE ⟨p 3, hp3, rfl⟩
  exact ⟨hbands, hBF, hBouter, hFouter, ⟨p 2, hp2, rfl⟩, ⟨p 3, hp3, rfl⟩,
    ⟨(p 0).1, hA, (p 5).1, hE, hAB, hFE, hempty⟩⟩

/-- Two rightward representatives in one row cannot have the same target key because their nonempty
rays would overlap. -/
private theorem representative_key_injOn {n : ℕ} {B V : Type*} [LinearOrder B]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (geometry : RepresentativeRowGeometry X G band first last keys groups)
    (r : V) : Set.InjOn Prod.fst (↑(groups r) : Set (Point n)) := by
  intro p hp q hq heq
  by_contra hne
  rcases geometry.rays_disjoint r p hp q hq hne with h | h
  · exact (not_le_of_gt (geometry.rightward r q hq)) (heq ▸ h)
  · exact (not_le_of_gt (geometry.rightward r p hp)) (heq.symm ▸ h)

open scoped Classical in
/-- Designated marker deleted by a conflict, placed at the conflict's high inner key. -/
private noncomputable def representativeConflictHead {n : ℕ} {B V : Type*} [LT B] [Fintype V]
    {X : List (Fin n)} {band : V → B} {last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (c : ↥(representativeConflicts X band last keys groups)) :
    Σ r : V, ↥(groups r) :=
  let hc := mem_representativeConflicts.mp c.property
  ⟨c.val.inner, Classical.choose hc.high_inner, (Classical.choose_spec hc.high_inner).1⟩

private theorem representativeConflictHead_row {n : ℕ} {B V : Type*} [LT B] [Fintype V]
    {X : List (Fin n)} {band : V → B} {last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (c : ↥(representativeConflicts X band last keys groups)) :
    (representativeConflictHead c).1 = c.val.inner := by
  unfold representativeConflictHead
  rfl

private theorem representativeConflictHead_key {n : ℕ} {B V : Type*} [LT B] [Fintype V]
    {X : List (Fin n)} {band : V → B} {last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (c : ↥(representativeConflicts X band last keys groups)) :
    (representativeConflictHead c).2.val.1 = c.val.high := by
  classical
  exact (Classical.choose_spec (mem_representativeConflicts.mp c.property).high_inner).2

private theorem seven_marker_conflict_head_eq {n : ℕ} {B V : Type*} [LinearOrder B] [Fintype V]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (geometry : RepresentativeRowGeometry X G band first last keys groups)
    (rows : Fin 2 → V) (m : Fin 7 → (Σ r : V, ↥(groups r)))
    (hmrow : ∀ i, (m i).1 = rows (sevenColumnPattern i))
    {ci : ↥(representativeConflicts X band last keys groups)}
    (hci : ci.val = ⟨rows 0, rows 1, (m 2).2.val.1, (m 3).2.val.1⟩) :
    representativeConflictHead ci = m 3 := by
  have hr : (representativeConflictHead ci).1 = (m 3).1 := by
    simpa [representativeConflictHead_row, hci, sevenColumnPattern] using (hmrow 3).symm
  have hphead : (representativeConflictHead ci).2.val ∈ groups (rows 1) := by
    simpa only [representativeConflictHead_row, hci] using
      (representativeConflictHead ci).2.property
  have hp3 : (m 3).2.val ∈ groups (rows 1) := by
    have h3 : (m 3).1 = rows 1 := by simpa [sevenColumnPattern] using hmrow 3
    exact h3 ▸ (m 3).2.property
  have hkey : (representativeConflictHead ci).2.val.1 = (m 3).2.val.1 := by
    simpa only [hci] using representativeConflictHead_key ci
  have heq : (representativeConflictHead ci).2.val = (m 3).2.val :=
    representative_key_injOn geometry (rows 1) hphead hp3 hkey
  exact Sigma.ext hr ((Subtype.heq_iff_coe_eq fun _ => by rw [hr]).mpr heq)

/-- Both target and raw marker-label rules satisfy the local capture-or-conflict dichotomy. -/
private theorem seven_marker_capture_or_conflict {n d : ℕ}
    {B V : Type*} [LinearOrder B] [LinearOrder V] [Fintype V]
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    {keyBand : Fin n → Fin d} (hkeyBand : Monotone keyBand)
    (column : (Σ r : V, ↥(groups r)) → Fin d)
    (hlabel : (∀ m, column m = keyBand m.2.val.1) ∨
      (∀ m, column m = keyBand (accessColAt X m.2.val))) :
    ColumnPatternSlabCaptureOrConflict sevenColumnPattern keyBand (last ∘ band)
      (initialGrid X) Sigma.fst column
      (fun c : ↥(representativeConflicts X band last keys groups) =>
        (c.val.outer, c.val.inner)) representativeConflictHead := by
  classical
  intro rows labels hrows hlabels hmem
  have hmarkers : ∀ i, ∃ m : Σ r : V, ↥(groups r),
      column m = labels i ∧ m.1 = rows (sevenColumnPattern i) := fun i => by
    obtain ⟨m, hm, hcol⟩ := Finset.mem_image.mp (hmem i)
    exact ⟨m, hcol, (Finset.mem_filter.mp hm).2⟩
  choose m hmcol hmrow using hmarkers
  let p : Fin 7 → Point n := fun i => (m i).2.val
  have hp : ∀ i, p i ∈ groups (rows (sevenColumnPattern i)) := fun i => by
    simpa only [← hmrow i] using (m i).2.property
  have hl : (∀ i, labels i = keyBand (p i).1) ∨
      (∀ i, labels i = keyBand (accessColAt X (p i))) := by
    rcases hlabel with h | h
    · exact Or.inl fun i => (hmcol i).symm.trans (h (m i))
    · exact Or.inr fun i => (hmcol i).symm.trans (h (m i))
  have hright : ∀ i, accessColAt X (p i) < (p i).1 := fun i => geometry.rightward _ _ (hp i)
  have hdisj := seven_marker_disjoint_of_labels geometry.toRepresentativeRowGeometry
    rows p hp labels hlabels hl
  by_cases ho : ∃ q ∈ initialGrid X,
      last (band (rows 0)) < q.2 ∧ q.2 ≤ last (band (rows 1)) ∧ keyBetween (p 0).1 (p 5).1 q.1
  · obtain ⟨q, hq, hlo, hhi, hbr⟩ := ho
    have hb := seven_marker_bracket_band_contains X p hkeyBand labels hlabels hl hright hdisj hbr
    exact Or.inl ⟨q, hq, hb.1, hb.2, hlo, hhi⟩
  · have hempty : NoOriginalInSlab X (last (band (rows 0))) (last (band (rows 1)))
        (p 0).1 (p 5).1 := fun q hq hlo hhi hbr => ho ⟨q, hq, hlo, hhi, hbr⟩
    let c : RepresentativeConflict V n := ⟨rows 0, rows 1, (p 2).1, (p 3).1⟩
    have hc := seven_marker_conflict_of_no_original hG geometry rows hrows p hp hkeyBand labels
      hlabels hl hempty
    let ci : ↥(representativeConflicts X band last keys groups) :=
      ⟨c, mem_representativeConflicts.mpr hc⟩
    have hhead := seven_marker_conflict_head_eq geometry.toRepresentativeRowGeometry rows m
      hmrow (rfl : ci.val = _)
    exact Or.inr ⟨ci, ⟨0, rfl⟩, ⟨1, rfl⟩, 3,
      by rw [hhead]; exact hmcol 3, by rw [hhead]; exact hmrow 3⟩

/-- Seven-marker count bound for a chunk geometry of a weakly visible history. -/
theorem card_seven_markers_le {n d s : ℕ}
    {B V : Type*} [LinearOrder B] [LinearOrder V] [Fintype V]
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    (hk : 0 < k) (hlast : Monotone last)
    {keyBand : Fin n → Fin d} (hkeyBand : Monotone keyBand)
    (column : (Σ r : V, ↥(groups r)) → Fin d)
    (hlabel : (∀ m, column m = keyBand m.2.val.1) ∨
      (∀ m, column m = keyBand (accessColAt X m.2.val)))
    (hinj : Function.Injective fun m => (column m, m.1))
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X)) :
    Fintype.card (Σ r : V, ↥(groups r)) ≤
      (columnPatternRectangularConstant (s * 2) (s * 7) + 1) * Fintype.card V +
      (k * k) * (columnPatternRectangularConstant (s * 2) (s * 7) * d *
        (Nat.log 2 d + 1) ^ (s * 7 - 1)) := by
  classical
  apply card_markers_le_of_slab_capture_or_conflict π sevenColumnPattern
    hkeyBand (hlast.comp geometry.band_mono) havoid Sigma.fst column
    (fun c : ↥(representativeConflicts X band last keys groups) => (c.val.outer, c.val.inner))
    representativeConflictHead hinj
    (seven_marker_capture_or_conflict hG geometry hkeyBand column hlabel)
  · intro c heq
    exact (mem_representativeConflicts.mp c.property).later.ne (congrArg band heq)
  · exact Nat.mul_pos hk hk
  · have hkeys : ∀ r, (keys r).card ≤ k := fun r => by
      rw [geometry.chunk_eq r]
      exact card_orderedChunk_le _ hk _
    simpa only [Fintype.card_coe, Nat.mul_comm] using
      card_representativeConflicts_le geometry.toRepresentativeRowGeometry hkeys

end Cslib.DataStructure.SplayTree.Geometry
