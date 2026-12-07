/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.UniformGrid
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Uniform band arithmetic, empty-gap refinement, and grid counting

This module provides uniform key/time band monotonicity, coarsening division identities, empty-gap
refinement lemmas, and band-occupancy / gap-vertex counting bounds on uniform child and parent
grids.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.uniformBandFirst`,
  `Cslib.DataStructure.SplayTree.Geometry.uniformBandLast`: first and last positive rows of uniform
  time band `u`.
* `Cslib.DataStructure.SplayTree.Geometry.SameEmptyGap`: equivalence on empty columns sharing a
  maximal empty run in row/time band `r`.
* `Cslib.DataStructure.SplayTree.Geometry.uniformGapSlots`: available `(timeBand, gapIndex)`
  slots across `b` uniform time bands.
* `Cslib.DataStructure.SplayTree.Geometry.representativesInKeyBand`: points whose target lies in
  uniform key band `K`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.uniformOccupied_mul`: coarsening by factor `d` acts as
  coordinate division on `uniformOccupied`.
* `Cslib.DataStructure.SplayTree.Geometry.uniformTimeBand_eq_iff`,
  `Cslib.DataStructure.SplayTree.Geometry.uniformBandLast_lt_first`: time-band row
  characterizations.
* `Cslib.DataStructure.SplayTree.Geometry.sameEmptyGap_iff_no_occupied_between`,
  `Cslib.DataStructure.SplayTree.Geometry.sameEmptyGap_of_image_refinement`: empty-gap
  characterization and downward refinement under coarsening.
* `sum_card_child_vertices_in_occupied_parent_cells_le_of_child_bands`: child vertex counts
  summed across occupied parent cells.
* `Cslib.DataStructure.SplayTree.Geometry.card_uniformGapSlots_le`: slot count bound `b + O.card`.
* `Cslib.DataStructure.SplayTree.Geometry.mul_parent_ceilDiv_le_twice_child`,
  `Cslib.DataStructure.SplayTree.Geometry.mul_card_image_parent_keyBand_le`: parent-vs-child band
  count bounds.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

/-! ### Uniform band monotonicity, coarsening, and row bounds -/

theorem uniformKeyBand_monotone {n : ℕ} (D : ℕ) : Monotone (@uniformKeyBand n D) :=
  fun _ _ hxy => Nat.div_le_div_right hxy

theorem uniformTimeBand_monotone (D : ℕ) : Monotone (uniformTimeBand D) :=
  fun s t hst => Nat.div_le_div_right (Int.toNat_le_toNat (by omega : s - 1 ≤ t - 1))

theorem uniformKeyBand_mul {n : ℕ} (D d : ℕ) (x : Fin n) :
    uniformKeyBand (D * d) x = uniformKeyBand D x / d := by
  simp only [uniformKeyBand, Nat.div_div_eq_div_mul]

theorem uniformTimeBand_mul (D d : ℕ) (t : ℤ) :
    uniformTimeBand (D * d) t = uniformTimeBand D t / d := by
  simp only [uniformTimeBand, Nat.div_div_eq_div_mul]

/-- Coarsening band width by factor `d` maps `uniformOccupied X D` to `uniformOccupied X (D * d)`
by coordinatewise integer division. -/
theorem uniformOccupied_mul {n : ℕ} (X : List (Fin n)) (D d : ℕ) :
    uniformOccupied X (D * d) =
      (uniformOccupied X D).image fun q => (q.1 / d, q.2 / d) := by
  simp only [uniformOccupied, Finset.image_image]
  congr 1
  funext p
  exact Prod.ext (uniformKeyBand_mul D d p.1) (uniformTimeBand_mul D d p.2)

/-- First positive integer row `u * D + 1` belonging to time band `u`. -/
@[expose] def uniformBandFirst (D u : ℕ) : ℤ := (u * D + 1 : ℕ)

/-- Last positive integer row `(u + 1) * D` belonging to time band `u`. -/
@[expose] def uniformBandLast (D u : ℕ) : ℤ := ((u + 1) * D : ℕ)

/-- A positive row `t` lies in uniform time band `u` iff `t` falls in
`[uniformBandFirst D u, uniformBandLast D u]`. -/
theorem uniformTimeBand_eq_iff {D u : ℕ} (hD : 0 < D) {t : ℤ} (ht : 0 < t) :
    uniformTimeBand D t = u ↔ uniformBandFirst D u ≤ t ∧ t ≤ uniformBandLast D u := by
  have hsum : 1 ≤ u * D + D := by omega
  have htNat : ((t - 1).toNat : ℤ) = t - 1 := by omega
  dsimp [uniformTimeBand, uniformBandFirst, uniformBandLast]
  rw [Nat.div_eq_iff hD]
  constructor
  · intro hdiv
    zify [hsum] at hdiv
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩
    zify [hsum]
    constructor <;> nlinarith

theorem uniformBandLast_lt_first {D u v : ℕ} (huv : u < v) :
    uniformBandLast D u < uniformBandFirst D v := by
  have hmul : (u + 1) * D ≤ v * D := Nat.mul_le_mul_right D huv
  dsimp [uniformBandLast, uniformBandFirst]
  exact_mod_cast Nat.lt_succ_of_le hmul

/-! ### Empty-gap characterization and refinement -/

private theorem mem_occupiedColumns {α β : Type*} [DecidableEq α] [DecidableEq β]
    {occupied : Finset (α × β)} {r : β} {x : α} :
    x ∈ occupiedColumns occupied r ↔ (x, r) ∈ occupied := by
  simp only [occupiedColumns, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨hp, hb⟩, rfl⟩ => hb ▸ hp, fun hp => ⟨x, r, ⟨hp, rfl⟩, rfl⟩⟩

private theorem orderedRank_mono {α : Type*} [LinearOrder α] (W : Finset α) :
    Monotone (Finset.orderedRank W) := fun _ _ hxy =>
  Finset.card_le_card fun _ hz =>
    let ⟨hzW, hzx⟩ := Finset.mem_filter.mp hz
    Finset.mem_filter.mpr ⟨hzW, lt_of_lt_of_le hzx hxy⟩

private theorem orderedRank_eq_iff_no_mem_Ico {α : Type*} [LinearOrder α]
    (W : Finset α) {x y : α} (hxy : x ≤ y) :
    Finset.orderedRank W x = Finset.orderedRank W y ↔
      ∀ z ∈ W, x ≤ z → z < y → False := by
  have hsub : W.filter (· < x) ⊆ W.filter (· < y) := fun z hz =>
    let ⟨hzW, hzx⟩ := Finset.mem_filter.mp hz
    Finset.mem_filter.mpr ⟨hzW, lt_of_lt_of_le hzx hxy⟩
  constructor
  · intro hcard z hzW hxz hzy
    have heq : W.filter (· < x) = W.filter (· < y) :=
      Finset.eq_of_subset_of_card_le hsub hcard.ge
    have hzleft : z ∈ W.filter (· < x) := heq ▸ Finset.mem_filter.mpr ⟨hzW, hzy⟩
    exact (not_lt_of_ge hxz) (Finset.mem_filter.mp hzleft).2
  · intro hno
    apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hzW, hzx⟩ => ⟨hzW, lt_of_lt_of_le hzx hxy⟩, fun ⟨hzW, hzy⟩ =>
      ⟨hzW, by_contra fun hnot => hno z hzW (le_of_not_gt hnot) hzy⟩⟩

private theorem gapIndex_eq_card_filter {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (r : β) (x : α) :
    gapIndex occupied r x = (occupied.filter fun p => p.2 = r ∧ p.1 < x).card := by
  change ((occupiedColumns occupied r).filter (· < x)).card = _
  apply Finset.card_bij (fun z _ => (z, r))
  · intro z hz
    obtain ⟨hzO, hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨mem_occupiedColumns.mp hzO, rfl, hzx⟩
  · intro _ _ _ _ heq
    exact congrArg Prod.fst heq
  · intro p hp
    obtain ⟨hpO, hpr, hpx⟩ := Finset.mem_filter.mp hp
    have hpcol : p.1 ∈ occupiedColumns occupied r :=
      mem_occupiedColumns.mpr (by simpa only [← hpr] using hpO)
    exact ⟨p.1, Finset.mem_filter.mpr ⟨hpcol, hpx⟩, Prod.ext rfl hpr.symm⟩

theorem gapIndex_mono {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (r : β) : Monotone (gapIndex occupied r) :=
  orderedRank_mono _

/-- Two empty bands `x` and `y` in row `r` belong to the same maximal empty run. -/
@[expose] def SameEmptyGap {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (r : β) (x y : α) : Prop :=
  (x, r) ∉ occupied ∧ (y, r) ∉ occupied ∧ gapIndex occupied r x = gapIndex occupied r y

private theorem no_occupied_between_of_gapIndex_eq_of_le {α β : Type*}
    [LinearOrder α] [DecidableEq β] {occupied : Finset (α × β)} {r : β} {x y : α}
    (hxy : x ≤ y) (hy : (y, r) ∉ occupied)
    (hgap : gapIndex occupied r x = gapIndex occupied r y) :
    ∀ z, (min x y ≤ z ∧ z ≤ max x y) → (z, r) ∉ occupied := by
  intro z hz hzO
  have hbounds : x ≤ z ∧ z ≤ y := by
    simpa only [min_eq_left hxy, max_eq_right hxy] using hz
  by_cases hzy : z = y
  · exact hy (hzy ▸ hzO)
  · exact (orderedRank_eq_iff_no_mem_Ico (occupiedColumns occupied r) hxy).mp hgap
      z (mem_occupiedColumns.mpr hzO) hbounds.1 (lt_of_le_of_ne hbounds.2 hzy)

private theorem gapIndex_eq_of_no_occupied_between {α β : Type*}
    [LinearOrder α] [DecidableEq β] {occupied : Finset (α × β)} {r : β} {x y : α}
    (hno : ∀ z, (min x y ≤ z ∧ z ≤ max x y) → (z, r) ∉ occupied) :
    gapIndex occupied r x = gapIndex occupied r y := by
  rcases le_total x y with hxy | hyx
  · apply (orderedRank_eq_iff_no_mem_Ico (occupiedColumns occupied r) hxy).mpr
    intro z hzO hxz hzy
    apply hno z _ (mem_occupiedColumns.mp hzO)
    simpa only [min_eq_left hxy, max_eq_right hxy] using And.intro hxz (le_of_lt hzy)
  · symm
    apply (orderedRank_eq_iff_no_mem_Ico (occupiedColumns occupied r) hyx).mpr
    intro z hzO hyz hzx
    apply hno z _ (mem_occupiedColumns.mp hzO)
    simpa only [min_eq_right hyx, max_eq_left hyx] using And.intro hyz (le_of_lt hzx)

/-- Two columns belong to the same empty gap iff every intervening column in band `r` is
unoccupied. -/
theorem sameEmptyGap_iff_no_occupied_between {α β : Type*}
    [LinearOrder α] [DecidableEq β] (occupied : Finset (α × β)) (r : β) (x y : α) :
    SameEmptyGap occupied r x y ↔
      ∀ z, (min x y ≤ z ∧ z ≤ max x y) → (z, r) ∉ occupied := by
  constructor
  · rintro ⟨hx, hy, hgap⟩
    rcases le_total x y with hxy | hyx
    · exact no_occupied_between_of_gapIndex_eq_of_le hxy hy hgap
    · intro z hz
      exact no_occupied_between_of_gapIndex_eq_of_le hyx hx hgap.symm z
        (by simpa only [min_comm, max_comm] using hz)
  · intro hno
    exact ⟨hno x ⟨min_le_left _ _, le_max_left _ _⟩,
      hno y ⟨min_le_right _ _, le_max_right _ _⟩,
      gapIndex_eq_of_no_occupied_between hno⟩

/-- Coarsening an occupied-cell image preserves empty gaps downward onto each child row. -/
theorem sameEmptyGap_of_image_refinement {α β γ δ : Type*}
    [LinearOrder α] [DecidableEq β] [LinearOrder γ] [DecidableEq δ]
    (occupied : Finset (α × β)) (f : α → γ) (g : β → δ) (hf : Monotone f)
    {r : β} {x y : α}
    (hgap : SameEmptyGap (occupied.image fun p => (f p.1, g p.2)) (g r) (f x) (f y)) :
    SameEmptyGap occupied r x y := by
  apply (sameEmptyGap_iff_no_occupied_between occupied r x y).mpr
  intro z hz hzO
  apply (sameEmptyGap_iff_no_occupied_between _ (g r) (f x) (f y)).mp hgap (f z)
  · rcases hz with ⟨hl, hu⟩
    simp only [min_le_iff, le_max_iff] at hl hu ⊢
    exact ⟨hl.imp (fun h => hf h) (fun h => hf h), hu.imp (fun h => hf h) (fun h => hf h)⟩
  · exact Finset.mem_image.mpr ⟨(z, r), hzO, rfl⟩

/-! ### Child-vertex, gap-slot, and parent-band counting -/

private def divideCell (d : ℕ) (Q : ℕ × ℕ) : ℕ × ℕ :=
  (Q.1 / d, Q.2 / d)

private theorem mem_childBandRange {d u H : ℕ} (hd : 0 < d) :
    u ∈ Finset.Ico (H * d) ((H + 1) * d) ↔ u / d = H := by
  rw [Finset.mem_Ico, Nat.div_eq_iff hd, Nat.add_mul]
  omega

private theorem card_childBandRange (H d : ℕ) :
    (Finset.Ico (H * d) ((H + 1) * d)).card = d := by
  rw [Nat.card_Ico, Nat.add_mul]
  omega

private theorem gapIndex_bounds_in_childBandRange (O : Finset (ℕ × ℕ))
    {d j K u : ℕ} (hd : 0 < d) (hj : j / d = K) :
    gapIndex O u (K * d) ≤ gapIndex O u j ∧
      gapIndex O u j ≤ gapIndex O u (K * d) +
        (O.filter fun q => q.2 = u ∧ q.1 / d = K).card := by
  obtain ⟨hstart, hend⟩ := Finset.mem_Ico.mp ((mem_childBandRange hd).mpr hj)
  refine ⟨gapIndex_mono O u hstart, ?_⟩
  rw [gapIndex_eq_card_filter, gapIndex_eq_card_filter]
  let A := O.filter fun q => q.2 = u ∧ q.1 < K * d
  let B := O.filter fun q => q.2 = u ∧ q.1 / d = K
  apply (Finset.card_le_card (t := A ∪ B) ?_).trans (Finset.card_union_le A B)
  intro q hq
  obtain ⟨hqO, hqu, hqj⟩ := Finset.mem_filter.mp hq
  by_cases hqstart : q.1 < K * d
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqO, hqu, hqstart⟩)
  · have hqrange : q.1 ∈ Finset.Ico (K * d) ((K + 1) * d) :=
      Finset.mem_Ico.mpr ⟨le_of_not_gt hqstart, hqj.trans hend⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hqO, hqu, (mem_childBandRange hd).mp hqrange⟩)

private theorem card_child_vertices_row_le {α : Type*}
    (O : Finset (ℕ × ℕ)) (E : Finset α) (key time : α → ℕ) (Q : ℕ × ℕ)
    {d : ℕ} (hd : 0 < d) (u : ℕ) :
    (((E.filter fun p => (key p / d, time p / d) = Q).image
          fun p => (time p, gapIndex O (time p) (key p))).filter
        fun v => v.1 = u).card ≤
      1 + (O.filter fun q => q.2 = u ∧ q.1 / d = Q.1).card := by
  let S := E.filter fun p => (key p / d, time p / d) = Q
  let V := S.image fun p => (time p, gapIndex O (time p) (key p))
  let L := gapIndex O u (Q.1 * d)
  let C := (O.filter fun q => q.2 = u ∧ q.1 / d = Q.1).card
  have hc := Finset.card_le_card_of_injOn Prod.snd
    (s := V.filter fun v => v.1 = u) (t := Finset.Icc L (L + C)) (by
      intro v hv
      obtain ⟨hv, hrow⟩ := Finset.mem_filter.mp hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      have hband := (Finset.mem_filter.mp hp).2
      have h := gapIndex_bounds_in_childBandRange O hd (congrArg Prod.fst hband) (u := u)
      change time p = u at hrow
      change _ ∈ Finset.Icc L (L + C)
      rw [Finset.mem_Icc]
      simpa only [hrow] using h) (by
      intro v hv w hw heq
      exact Prod.ext ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm) heq)
  rw [Nat.card_Icc] at hc
  dsimp only [V, S] at hc
  change ({v ∈ (E.filter fun p => (key p / d, time p / d) = Q).image
      (fun p => (time p, gapIndex O (time p) (key p))) | v.1 = u}).card ≤ 1 + C
  omega

private theorem card_child_vertices_in_parent_cell_le_of_child_bands {α : Type*}
    (O : Finset (ℕ × ℕ)) (E : Finset α) (key time : α → ℕ) (Q : ℕ × ℕ)
    {d : ℕ} (hd : 0 < d) :
    (((E.filter fun p => (key p / d, time p / d) = Q).image
          fun p => (time p, gapIndex O (time p) (key p))).card) ≤
      d + (O.filter fun q => (q.1 / d, q.2 / d) = Q).card := by
  let S := E.filter fun p => (key p / d, time p / d) = Q
  let V := S.image fun p => (time p, gapIndex O (time p) (key p))
  let U := Finset.Ico (Q.2 * d) ((Q.2 + 1) * d)
  have hU : (↑V : Set (ℕ × ℕ)).MapsTo Prod.fst ↑U := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact (mem_childBandRange hd).mpr (congrArg Prod.snd (Finset.mem_filter.mp hp).2)
  have hrowOccupied (u : ℕ) (hu : u ∈ U) :
      (O.filter fun q => q.2 = u ∧ q.1 / d = Q.1) =
        ((O.filter fun q => divideCell d q = Q).filter fun q => q.2 = u) := by
    ext q
    simp only [Finset.mem_filter, divideCell, Prod.ext_iff]
    have huq := (mem_childBandRange hd).mp hu
    exact ⟨fun ⟨hq, hqu, hqcol⟩ => ⟨⟨hq, hqcol, by rwa [hqu]⟩, hqu⟩,
      fun ⟨⟨hq, hqcol, _⟩, hqu⟩ => ⟨hq, hqu, hqcol⟩⟩
  have hO : (↑(O.filter fun q => divideCell d q = Q) : Set (ℕ × ℕ)).MapsTo Prod.snd ↑U :=
    fun _ hq => (mem_childBandRange hd).mpr (congrArg Prod.snd (Finset.mem_filter.mp hq).2)
  calc
    V.card = ∑ u ∈ U, (V.filter fun v => v.1 = u).card :=
      Finset.card_eq_sum_card_fiberwise hU
    _ ≤ ∑ u ∈ U, (1 + (O.filter fun q => q.2 = u ∧ q.1 / d = Q.1).card) :=
      Finset.sum_le_sum fun u _ => card_child_vertices_row_le O E key time Q hd u
    _ = d + (O.filter fun q => divideCell d q = Q).card := by
      rw [Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
        exact card_childBandRange Q.2 d
      · rw [Finset.card_eq_sum_card_fiberwise hO]
        exact Finset.sum_congr rfl fun u hu => congrArg Finset.card (hrowOccupied u hu)

/-- Summing the counts across occupied parent cells charges every occupied child cell once. The
source labels need not come from a run. -/
theorem sum_card_child_vertices_in_occupied_parent_cells_le_of_child_bands {α : Type*}
    (O : Finset (ℕ × ℕ)) (E : Finset α) (key time : α → ℕ)
    {d : ℕ} (hd : 0 < d) :
    (∑ Q ∈ O.image (fun q => (q.1 / d, q.2 / d)),
      ((E.filter fun p => (key p / d, time p / d) = Q).image
        fun p => (time p, gapIndex O (time p) (key p))).card) ≤
      d * (O.image fun q => (q.1 / d, q.2 / d)).card + O.card := by
  let P := O.image (divideCell d)
  calc
    _ ≤ ∑ Q ∈ P, (d + (O.filter fun q => divideCell d q = Q).card) :=
      Finset.sum_le_sum fun Q _ =>
        card_child_vertices_in_parent_cell_le_of_child_bands O E key time Q hd
    _ = _ := by
      rw [Finset.sum_add_distrib]
      have hmap : (↑O : Set (ℕ × ℕ)).MapsTo (divideCell d) ↑P :=
        fun _ hq => Finset.mem_image_of_mem _ hq
      rw [← Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_const, Nat.nsmul_eq_mul,
        Nat.mul_comm P.card d]
      rfl

/-- Available `(time band, gap index)` pairs. A row with `a` occupied cells has at most `a + 1`
gap indices, some possibly unattained. -/
@[expose] def uniformGapSlots (O : Finset (ℕ × ℕ)) (b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range b).biUnion fun u =>
    (Finset.range ((occupiedColumns O u).card + 1)).image fun g => (u, g)

private theorem card_occupiedColumns_eq {O : Finset (ℕ × ℕ)} (u : ℕ) :
    (occupiedColumns O u).card = (O.filter fun q => q.2 = u).card := by
  unfold occupiedColumns
  apply Finset.card_image_of_injOn
  intro p hp q hq heq
  exact Prod.ext heq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)

/-- The number of available gap slots is at most one per time band plus one per occupied cell. -/
theorem card_uniformGapSlots_le (O : Finset (ℕ × ℕ)) (b : ℕ) :
    (uniformGapSlots O b).card ≤ b + O.card := by
  calc
    _ ≤ ∑ u ∈ Finset.range b,
        ((Finset.range ((occupiedColumns O u).card + 1)).image fun g => (u, g)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ u ∈ Finset.range b, ((occupiedColumns O u).card + 1) :=
      Finset.sum_le_sum fun u _ => (Finset.card_image_le).trans_eq (Finset.card_range _)
    _ = (O.filter fun q => q.2 ∈ Finset.range b).card + b := by
      simp only [card_occupiedColumns_eq, Finset.sum_add_distrib, Finset.sum_const,
        Nat.nsmul_eq_mul, mul_one, Finset.card_range]
      rw [Finset.sum_card_fiberwise_eq_card_filter O (Finset.range b) Prod.snd]
    _ ≤ b + O.card := by
      rw [Nat.add_comm b O.card]
      exact Nat.add_le_add_right (Finset.card_filter_le _ _) _

/-- The child band count covers the parent count after rounding up to a multiple of `d`. This is
at most twice the child count for an admissible contraction factor. -/
theorem mul_parent_ceilDiv_le_twice_child {m D d : ℕ} (hD : 0 < D)
    (hd : 0 < d) (hfactor : d ≤ m ⌈/⌉ D) :
    d * (m ⌈/⌉ (D * d)) ≤ 2 * (m ⌈/⌉ D) := by
  rw [← Nat.ceilDiv_ceilDiv hD hd]
  have hmul : d * ((m ⌈/⌉ D) ⌈/⌉ d) < (m ⌈/⌉ D) + d := by
    rw [Nat.mul_comm]
    exact Nat.ceilDiv_mul_lt hd
  omega

/-- Representatives with targets in one chosen parent key band. -/
@[expose] def representativesInKeyBand {n : ℕ} (W : ℕ) (E : Finset (Point n))
    (K : ℕ) : Finset (Point n) :=
  E.filter fun p => uniformKeyBand W p.1 = K

private theorem card_image_parent_keyBand_le {n D d : ℕ} (hD : 0 < D) (hd : 0 < d)
    (E : Finset (Point n)) :
    (E.image (fun p => uniformKeyBand (D * d) p.1)).card ≤ n ⌈/⌉ (D * d) := by
  rw [← Finset.card_range (n ⌈/⌉ (D * d))]
  apply Finset.card_le_card
  intro K hK
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hK
  apply Finset.mem_range.mpr
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hD hd)).mpr
  exact lt_of_lt_of_le p.1.isLt (Nat.le_ceilDiv_mul (Nat.mul_pos hD hd))

/-- Counting `d` matrix columns for each parent target band costs at most twice the child key
width. -/
theorem mul_card_image_parent_keyBand_le {n D d : ℕ} (hD : 0 < D) (hd : 0 < d)
    (hfactor : d ≤ n ⌈/⌉ D) (E : Finset (Point n)) :
    d * (E.image (fun p => uniformKeyBand (D * d) p.1)).card ≤ 2 * (n ⌈/⌉ D) :=
  (Nat.mul_le_mul_left d (card_image_parent_keyBand_le hD hd E)).trans
    (mul_parent_ceilDiv_le_twice_child hD hd hfactor)

end Cslib.DataStructure.SplayTree.Geometry
