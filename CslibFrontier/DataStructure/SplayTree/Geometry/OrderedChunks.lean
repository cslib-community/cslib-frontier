/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Contiguous ordered chunks and coarse empty-gap indices

This module partitions any finite ordered set `W : Finset α` into contiguous chunks of bounded
size by dividing the predecessor count `orderedRank W x` by a chunk size `k`, and tracks
maximal empty key-band runs in a 2D occupied-cell grid via `gapIndex` and `SameEmptyGap`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.orderedRank`: number of elements in `W` strictly less
  than `x`.
* `Cslib.DataStructure.SplayTree.Geometry.orderedChunkIndex`: index `orderedRank W x / k` of the
  chunk containing `x`.
* `Cslib.DataStructure.SplayTree.Geometry.orderedChunk`: `i`-th contiguous chunk of size at most
  `k` in `W`.
* `Cslib.DataStructure.SplayTree.Geometry.occupiedColumns`: first coordinates of pairs in `occupied`
  lying on row/time band `D`.
* `Cslib.DataStructure.SplayTree.Geometry.gapIndex`: number of occupied columns strictly before `x`
  in band `D`.
* `Cslib.DataStructure.SplayTree.Geometry.SameEmptyGap`: predicate asserting two columns `x` and `y`
  are unoccupied in band `D` and share the same `gapIndex`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.card_orderedChunk_le`: each chunk has cardinality at most
  `k`.
* `Cslib.DataStructure.SplayTree.Geometry.sum_card_image_orderedChunkIndex_le`: virtual marker rows
  across a finite family of pieces cost at most one per piece plus total keys divided by `k`.
* `Cslib.DataStructure.SplayTree.Geometry.sameEmptyGap_iff_no_occupied_between`: equivalence between
  `SameEmptyGap` and emptiness of the closed interval between `x` and `y` in band `D`.
* `Cslib.DataStructure.SplayTree.Geometry.sameEmptyGap_of_refinement`: coarsening preserves empty
  gaps downward onto each child band.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

/-! ### Ordered chunks -/

/-- Number of elements in `W` strictly preceding `x`. -/
@[expose] def orderedRank {α : Type*} [LinearOrder α] (W : Finset α) (x : α) : ℕ :=
  (W.filter (· < x)).card

theorem orderedRank_mono {α : Type*} [LinearOrder α] (W : Finset α) :
    Monotone (orderedRank W) := by
  intro x y hxy
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzW, hzx⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hzW, lt_of_lt_of_le hzx hxy⟩

theorem orderedRank_strict_of_mem {α : Type*} [LinearOrder α] {W : Finset α}
    {x y : α} (hx : x ∈ W) (hxy : x < y) : orderedRank W x < orderedRank W y := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨hzW, hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzW, lt_trans hzx hxy⟩
  · intro heq
    have hxright : x ∈ W.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    have hxleft : x ∈ W.filter (· < x) := heq ▸ hxright
    exact lt_irrefl x (Finset.mem_filter.mp hxleft).2

theorem orderedRank_lt_card {α : Type*} [LinearOrder α] {W : Finset α}
    {x : α} (hx : x ∈ W) : orderedRank W x < W.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hxleft : x ∈ W.filter (· < x) := by rw [heq]; exact hx
  exact lt_irrefl x (Finset.mem_filter.mp hxleft).2

theorem orderedRank_injOn {α : Type*} [LinearOrder α] (W : Finset α) :
    Set.InjOn (orderedRank W) W := by
  intro x hx y hy heq
  rcases lt_trichotomy x y with hxy | heqxy | hyx
  · exact ((ne_of_lt (orderedRank_strict_of_mem hx hxy)) heq).elim
  · exact heqxy
  · exact ((ne_of_lt (orderedRank_strict_of_mem hy hyx)) heq.symm).elim

/-- Equal predecessor counts mean that the intervening half-open interval contains no member of
the finite set. -/
theorem orderedRank_eq_iff_no_mem_Ico {α : Type*} [LinearOrder α]
    (W : Finset α) {x y : α} (hxy : x ≤ y) :
    orderedRank W x = orderedRank W y ↔
      ∀ z ∈ W, x ≤ z → z < y → False := by
  have hsub : W.filter (· < x) ⊆ W.filter (· < y) := by
    intro z hz
    obtain ⟨hzW, hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzW, lt_of_lt_of_le hzx hxy⟩
  constructor
  · intro hcard z hzW hxz hzy
    have heq : W.filter (· < x) = W.filter (· < y) :=
      Finset.eq_of_subset_of_card_le hsub hcard.ge
    have hzright : z ∈ W.filter (· < y) := Finset.mem_filter.mpr ⟨hzW, hzy⟩
    have hzleft : z ∈ W.filter (· < x) := heq ▸ hzright
    exact (not_lt_of_ge hxz) (Finset.mem_filter.mp hzleft).2
  · intro hno
    apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hzW, hzx⟩
      exact ⟨hzW, lt_of_lt_of_le hzx hxy⟩
    · rintro ⟨hzW, hzy⟩
      refine ⟨hzW, ?_⟩
      by_contra hnot
      exact hno z hzW (le_of_not_gt hnot) hzy

/-- Chunk index `orderedRank W x / k` for chunk size `k`. -/
@[expose] def orderedChunkIndex {α : Type*} [LinearOrder α] (W : Finset α) (k : ℕ) (x : α) : ℕ :=
  orderedRank W x / k

/-- Contiguous `i`-th chunk of `W` of size at most `k`. -/
@[expose] def orderedChunk {α : Type*} [LinearOrder α] (W : Finset α) (k i : ℕ) : Finset α :=
  W.filter fun x => orderedChunkIndex W k x = i

@[simp] theorem mem_orderedChunk {α : Type*} [LinearOrder α]
    {W : Finset α} {k i : ℕ} {x : α} :
    x ∈ orderedChunk W k i ↔ x ∈ W ∧ orderedChunkIndex W k x = i := by
  simp [orderedChunk]

theorem orderedChunkIndex_mono {α : Type*} [LinearOrder α] (W : Finset α) (k : ℕ) :
    Monotone (orderedChunkIndex W k) :=
  fun _ _ hxy => Nat.div_le_div_right (orderedRank_mono W hxy)

theorem mem_orderedChunk_self {α : Type*} [LinearOrder α] {W : Finset α}
    (k : ℕ) {x : α} (hx : x ∈ W) : x ∈ orderedChunk W k (orderedChunkIndex W k x) :=
  mem_orderedChunk.mpr ⟨hx, rfl⟩

/-- Chunks are contiguous in the original exact-key order. -/
theorem mem_orderedChunk_of_between {α : Type*} [LinearOrder α] {W : Finset α}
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
theorem card_orderedChunk_le {α : Type*} [LinearOrder α] (W : Finset α)
    {k : ℕ} (hk : 0 < k) (i : ℕ) : (orderedChunk W k i).card ≤ k := by
  classical
  have hsub :
      (orderedChunk W k i).image (orderedRank W) ⊆ Finset.Ico (i * k) ((i + 1) * k) := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨_, hid⟩ := mem_orderedChunk.mp hx
    change orderedRank W x / k = i at hid
    have hlo := Nat.div_mul_le_self (orderedRank W x) k
    have hhi := Nat.lt_mul_div_succ (orderedRank W x) hk
    rw [hid] at hlo hhi
    exact Finset.mem_Ico.mpr ⟨hlo, by simpa only [Nat.mul_comm] using hhi⟩
  have hinj : Set.InjOn (orderedRank W) (orderedChunk W k i) := fun x hx y hy hxy =>
    orderedRank_injOn W (mem_orderedChunk.mp hx).1 (mem_orderedChunk.mp hy).1 hxy
  calc
    (orderedChunk W k i).card = ((orderedChunk W k i).image (orderedRank W)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico (i * k) ((i + 1) * k)).card := Finset.card_le_card hsub
    _ = k := by simp only [Nat.card_Ico, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

/-- Markers from any subset of `W` use at most `1 + |W| / k` virtual rows.
The touched-key chunks themselves may contain unmarked keys. -/
theorem card_image_orderedChunkIndex_le {α : Type*} [LinearOrder α]
    (W : Finset α) (k : ℕ) {M : Finset α} (hMW : M ⊆ W) :
    (M.image (orderedChunkIndex W k)).card ≤ 1 + W.card / k := by
  classical
  have hsub : M.image (orderedChunkIndex W k) ⊆ Finset.range (W.card / k + 1) := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_range.mpr
    have hle : orderedRank W x / k ≤ W.card / k :=
      Nat.div_le_div_right (orderedRank_lt_card (hMW hx)).le
    change orderedRank W x / k < W.card / k + 1
    omega
  have hcard := Finset.card_le_card hsub
  simpa only [Finset.card_range, Nat.add_comm] using hcard

/-- Across a finite collection of pieces, virtual marker rows cost at most one per piece plus
total touched keys divided by the chunk size. -/
theorem sum_card_image_orderedChunkIndex_le {α ι : Type*} [LinearOrder α]
    (V : Finset ι) (W M : ι → Finset α) {k : ℕ} (hk : 0 < k)
    (hMW : ∀ v ∈ V, M v ⊆ W v) :
    (∑ v ∈ V, ((M v).image (orderedChunkIndex (W v) k)).card) ≤
      V.card + (∑ v ∈ V, (W v).card) / k := by
  have hquot : (∑ v ∈ V, (W v).card / k) ≤ (∑ v ∈ V, (W v).card) / k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ => Nat.div_mul_le_self _ _
  calc
    _ ≤ ∑ v ∈ V, (1 + (W v).card / k) :=
      Finset.sum_le_sum fun v hv => card_image_orderedChunkIndex_le (W v) k (hMW v hv)
    _ = V.card + ∑ v ∈ V, (W v).card / k := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
    _ ≤ _ := Nat.add_le_add_left hquot _

/-! ### Empty-gap indices and grid refinement -/

/-- Occupied columns in row/time band `D` of `occupied`. -/
@[expose] def occupiedColumns {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (D : β) : Finset α :=
  (occupied.filter fun p => p.2 = D).image Prod.fst

@[simp] theorem mem_occupiedColumns {α β : Type*} [LinearOrder α] [DecidableEq β]
    {occupied : Finset (α × β)} {D : β} {x : α} :
    x ∈ occupiedColumns occupied D ↔ (x, D) ∈ occupied := by
  simp only [occupiedColumns, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hp, hb⟩, rfl⟩
    simpa only [hb] using hp
  · intro hp
    exact ⟨x, D, ⟨hp, rfl⟩, rfl⟩

/-- Number of occupied key bands strictly before the target band `x` in band `D`. -/
@[expose] def gapIndex {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (D : β) (x : α) : ℕ :=
  orderedRank (occupiedColumns occupied D) x

theorem gapIndex_eq_card_filter {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (D : β) (x : α) :
    gapIndex occupied D x = (occupied.filter fun p => p.2 = D ∧ p.1 < x).card := by
  change ((occupiedColumns occupied D).filter (· < x)).card = _
  apply Finset.card_bij (fun z _ => (z, D))
  · intro z hz
    obtain ⟨hzO, hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨mem_occupiedColumns.mp hzO, rfl, hzx⟩
  · intro z _ w _ heq
    exact congrArg Prod.fst heq
  · intro p hp
    obtain ⟨hpO, hpD, hpx⟩ := Finset.mem_filter.mp hp
    have hpcol : p.1 ∈ occupiedColumns occupied D :=
      mem_occupiedColumns.mpr (by simpa only [← hpD] using hpO)
    exact ⟨p.1, Finset.mem_filter.mpr ⟨hpcol, hpx⟩, Prod.ext rfl hpD.symm⟩

theorem gapIndex_mono {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (D : β) : Monotone (gapIndex occupied D) :=
  orderedRank_mono _

private theorem no_occupied_between_of_gapIndex_eq_of_le {α β : Type*}
    [LinearOrder α] [DecidableEq β] {occupied : Finset (α × β)} {D : β} {x y : α}
    (hxy : x ≤ y) (hy : (y, D) ∉ occupied)
    (hgap : gapIndex occupied D x = gapIndex occupied D y) :
    ∀ z, (min x y ≤ z ∧ z ≤ max x y) → (z, D) ∉ occupied := by
  intro z hz hzO
  have hbounds : x ≤ z ∧ z ≤ y := by
    simpa only [min_eq_left hxy, max_eq_right hxy] using hz
  by_cases hzy : z = y
  · exact hy (hzy ▸ hzO)
  · have hzylt : z < y := lt_of_le_of_ne hbounds.2 hzy
    exact (orderedRank_eq_iff_no_mem_Ico (occupiedColumns occupied D) hxy).mp hgap
      z (mem_occupiedColumns.mpr hzO) hbounds.1 hzylt

private theorem gapIndex_eq_of_no_occupied_between {α β : Type*}
    [LinearOrder α] [DecidableEq β] {occupied : Finset (α × β)} {D : β} {x y : α}
    (hno : ∀ z, (min x y ≤ z ∧ z ≤ max x y) → (z, D) ∉ occupied) :
    gapIndex occupied D x = gapIndex occupied D y := by
  rcases le_total x y with hxy | hyx
  · apply (orderedRank_eq_iff_no_mem_Ico (occupiedColumns occupied D) hxy).mpr
    intro z hzO hxz hzy
    apply hno z
    · simpa only [min_eq_left hxy, max_eq_right hxy] using And.intro hxz (le_of_lt hzy)
    · exact mem_occupiedColumns.mp hzO
  · symm
    apply (orderedRank_eq_iff_no_mem_Ico (occupiedColumns occupied D) hyx).mpr
    intro z hzO hyz hzx
    apply hno z
    · simpa only [min_eq_right hyx, max_eq_left hyx] using And.intro hyz (le_of_lt hzx)
    · exact mem_occupiedColumns.mp hzO

/-- Two empty bands `x` and `y` in row/time band `D` belong to the same maximal empty run. -/
@[expose] def SameEmptyGap {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (D : β) (x y : α) : Prop :=
  (x, D) ∉ occupied ∧ (y, D) ∉ occupied ∧ gapIndex occupied D x = gapIndex occupied D y

/-- Two columns belong to the same empty gap iff every intervening column in band `D` is
unoccupied. -/
theorem sameEmptyGap_iff_no_occupied_between {α β : Type*}
    [LinearOrder α] [DecidableEq β] (occupied : Finset (α × β)) (D : β) (x y : α) :
    SameEmptyGap occupied D x y ↔
      ∀ z, (min x y ≤ z ∧ z ≤ max x y) → (z, D) ∉ occupied := by
  constructor
  · rintro ⟨hx, hy, hgap⟩
    rcases le_total x y with hxy | hyx
    · exact no_occupied_between_of_gapIndex_eq_of_le hxy hy hgap
    · have hno := no_occupied_between_of_gapIndex_eq_of_le hyx hx hgap.symm
      intro z hz
      exact hno z (by simpa only [min_comm, max_comm] using hz)
  · intro hno
    exact ⟨hno x ⟨min_le_left _ _, le_max_left _ _⟩,
      hno y ⟨min_le_right _ _, le_max_right _ _⟩,
      gapIndex_eq_of_no_occupied_between hno⟩

theorem SameEmptyGap.of_between {α β : Type*} [LinearOrder α] [DecidableEq β]
    {occupied : Finset (α × β)} {D : β} {x y z : α}
    (hgap : SameEmptyGap occupied D x y) (hz : min x y ≤ z ∧ z ≤ max x y) :
    SameEmptyGap occupied D x z := by
  have hzempty := (sameEmptyGap_iff_no_occupied_between occupied D x y).mp hgap z hz
  refine ⟨hgap.1, hzempty, ?_⟩
  rcases le_total x y with hxy | hyx
  · have hbounds : x ≤ z ∧ z ≤ y := by simpa only [min_eq_left hxy, max_eq_right hxy] using hz
    have hlo := gapIndex_mono occupied D hbounds.1
    have hhi := gapIndex_mono occupied D hbounds.2
    have heq := hgap.2.2
    omega
  · have hbounds : y ≤ z ∧ z ≤ x := by simpa only [min_eq_right hyx, max_eq_left hyx] using hz
    have hlo := gapIndex_mono occupied D hbounds.1
    have hhi := gapIndex_mono occupied D hbounds.2
    have heq := hgap.2.2
    omega

theorem lt_of_gapIndex_lt {α β : Type*} [LinearOrder α] [DecidableEq β]
    {occupied : Finset (α × β)} {D : β} {x y : α}
    (hgap : gapIndex occupied D x < gapIndex occupied D y) : x < y := by
  by_contra h
  exact (not_le_of_gt hgap) (gapIndex_mono occupied D (le_of_not_gt h))

/-- Coarsening cannot put targets in the same empty parent gap unless they lie in the same child
gap of each fixed child row. -/
theorem sameEmptyGap_of_refinement {α β γ δ : Type*}
    [LinearOrder α] [DecidableEq β] [LinearOrder γ] [DecidableEq δ]
    {child : Finset (α × β)} {parent : Finset (γ × δ)}
    {D : β} {E : δ} {f : α → γ} (hf : Monotone f)
    (hcells : ∀ z, (z, D) ∈ child → (f z, E) ∈ parent)
    {x y : α} (hgap : SameEmptyGap parent E (f x) (f y)) :
    SameEmptyGap child D x y := by
  apply (sameEmptyGap_iff_no_occupied_between child D x y).mpr
  intro z hz hzO
  apply (sameEmptyGap_iff_no_occupied_between parent E (f x) (f y)).mp hgap (f z)
  · rcases hz with ⟨hl, hu⟩
    simp only [min_le_iff, le_max_iff] at hl hu ⊢
    exact ⟨hl.imp (fun h => hf h) (fun h => hf h), hu.imp (fun h => hf h) (fun h => hf h)⟩
  · exact hcells z hzO

theorem sameEmptyGap_of_image_refinement {α β γ δ : Type*}
    [LinearOrder α] [DecidableEq β] [LinearOrder γ] [DecidableEq δ]
    (occupied : Finset (α × β)) (f : α → γ) (g : β → δ) (hf : Monotone f)
    {D : β} {x y : α}
    (hgap : SameEmptyGap (occupied.image fun p => (f p.1, g p.2)) (g D) (f x) (f y)) :
    SameEmptyGap occupied D x y :=
  sameEmptyGap_of_refinement hf (fun z hz => Finset.mem_image.mpr ⟨(z, D), hz, rfl⟩) hgap

end Cslib.DataStructure.SplayTree.Geometry
