/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Order.Monotone.Basic

/-!
# Tie-broken priority order and rank on finite sets

Given a score function `s : ι → β` on an ordered index type `ι`, the strict priority order
`Beats s i j` prefers higher scores and breaks ties in favour of smaller indices:
`s j < s i ∨ (s j = s i ∧ i < j)`. Its non-strict companion `BeatsLe s i j` relaxes the tie
condition to `i ≤ j` (giving a total antisymmetric transitive relation suitable for `Finset.sort`),
and `rankIn s A i` counts how many elements of `A : Finset ι` strictly beat `i` (with
`rank s i := rankIn s Finset.univ i` on a `Fintype`).

This original shared infrastructure unifies tie-broken priority ordering and ranking across
mechanism-design modules (`MultiUnit`, `GreedyKnapsack`, `SponsoredSearch/FirstPrice`,
`CombinatorialAuction/SingleMinded`, `Online/ExpiringItems`, and `Online/SecretaryAuction`).

## Main definitions

* `Cslib.GameTheory.PriorityOrder.Beats`, `Cslib.GameTheory.PriorityOrder.BeatsLe`: strict and
  non-strict tie-broken priority relations induced by a score function `s : ι → β`.
* `Cslib.GameTheory.PriorityOrder.rankIn`, `Cslib.GameTheory.PriorityOrder.rank`: `0`-indexed rank
  of an element inside a finset `A` or across `Finset.univ`.

## Main results

* `beats_irrefl`, `beats_trans`, `beats_asymm`, `beats_trichotomous`, `le_of_beats`,
  `le_of_not_beats`: strict linear order properties of `Beats`.
* `beats_update_of_ne`, `beats_update_left`, `beats_of_update_right`: behaviour of `Beats` under
  single-coordinate `Function.update`.
* `beatsLe_iff_eq_or_beats`, `beatsLe_total`, `beatsLe_trans`, `beatsLe_antisymm`: total preorder
  and antisymmetry of `BeatsLe` for `Finset.sort`.
* `rankIn_lt_card`, `rankIn_lt_of_beats`, `beats_iff_rankIn_lt`, `rankIn_injOn`,
  `image_rankIn_eq_range`, `exists_rankIn_eq`, `card_filter_rankIn_lt`, `rankIn_update_antitone`:
  bijection, top-`k` cardinality, and antitonicity of `rankIn`.
* `exists_beats_max`, `exists_beats_min`: existence of highest- and lowest-priority elements of a
  nonempty finset.
* `rank_lt_card`, `rank_lt_of_beats`, `beats_iff_rank_lt`, `rank_injective`,
  `image_rank_eq_range`, `exists_rank_eq`, `rank_update_antitone`, `rank_eq_zero_of_gt`,
  `rank_eq_one_of_between`: `Finset.univ` specializations for `rank`.
-/

public section

namespace Cslib.GameTheory.PriorityOrder

variable {ι β : Type*}

/-! ### Strict and non-strict tie-broken priority orders -/

/-- Element `i` strictly beats element `j` under score function `s`: either `s j < s i`, or
`s j = s i` and `i < j` (ties broken in favour of smaller indices). -/
@[expose] def Beats [LT ι] [LT β] (s : ι → β) (i j : ι) : Prop :=
  s j < s i ∨ (s j = s i ∧ i < j)

/-- Non-strict tie-broken priority relation under score function `s`: either `s j < s i`, or
`s j = s i` and `i ≤ j`. -/
@[expose] def BeatsLe [LE ι] [LT β] (s : ι → β) (i j : ι) : Prop :=
  s j < s i ∨ (s j = s i ∧ i ≤ j)

theorem beats_irrefl [Preorder ι] [Preorder β] (s : ι → β) (i : ι) : ¬ Beats s i i := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

theorem beats_trans [Preorder ι] [Preorder β] {s : ι → β} {i j k : ι}
    (hij : Beats s i j) (hjk : Beats s j k) : Beats s i k := by
  rcases hij with h1 | ⟨he1, hl1⟩ <;> rcases hjk with h2 | ⟨he2, hl2⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he2.trans he1, hl1.trans hl2⟩

theorem beats_asymm [Preorder ι] [Preorder β] {s : ι → β} {i j : ι}
    (hij : Beats s i j) : ¬ Beats s j i :=
  fun hji => beats_irrefl s i (beats_trans hij hji)

theorem beats_trichotomous [LinearOrder ι] [LinearOrder β] {s : ι → β} {i j : ι}
    (hij : i ≠ j) : Beats s i j ∨ Beats s j i := by
  rcases lt_trichotomy (s i) (s j) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (Or.inr ⟨heq.symm, h⟩)
    · exact Or.inr (Or.inr ⟨heq, h⟩)
  · exact Or.inl (Or.inl hgt)

theorem le_of_beats [LT ι] [Preorder β] {s : ι → β} {i j : ι} (h : Beats s i j) :
    s j ≤ s i :=
  h.elim le_of_lt fun h => h.1.le

theorem le_of_not_beats [LT ι] [LinearOrder β] {s : ι → β} {i j : ι} (h : ¬ Beats s i j) :
    s i ≤ s j :=
  not_lt.1 fun hlt => h (Or.inl hlt)

theorem beats_update_of_ne [LT ι] [LT β] [DecidableEq ι] {s : ι → β} {i x y : ι} {v : β}
    (hxi : x ≠ i) (hyi : y ≠ i) : Beats (Function.update s i v) x y ↔ Beats s x y := by
  simp only [Beats, Function.update_of_ne hxi, Function.update_of_ne hyi]

theorem beats_update_left [Preorder ι] [PartialOrder β] [DecidableEq ι] {s : ι → β} {i x : ι}
    {v : β} (hv : s i ≤ v) (h : Beats s i x) : Beats (Function.update s i v) i x := by
  have hxi : x ≠ i := fun hEq => beats_irrefl s i (hEq ▸ h)
  rw [Beats, Function.update_self, Function.update_of_ne hxi]
  rcases h with hlt | ⟨heq, hlt⟩
  · exact Or.inl (hlt.trans_le hv)
  · rcases hv.lt_or_eq with hlt' | heq'
    · exact Or.inl (heq ▸ hlt')
    · exact Or.inr ⟨heq.trans heq', hlt⟩

theorem beats_of_update_right [Preorder ι] [PartialOrder β] [DecidableEq ι] {s : ι → β} {i x : ι}
    {v : β} (hv : s i ≤ v) (h : Beats (Function.update s i v) x i) : Beats s x i := by
  have hxi : x ≠ i := fun hEq => beats_irrefl (Function.update s i v) i (hEq ▸ h)
  rw [Beats, Function.update_self, Function.update_of_ne hxi] at h
  rcases h with hlt | ⟨heq, hlt⟩
  · exact Or.inl (hv.trans_lt hlt)
  · rcases hv.lt_or_eq with hlt' | heq'
    · exact Or.inl (heq ▸ hlt')
    · exact Or.inr ⟨heq'.trans heq, hlt⟩

theorem beatsLe_iff_eq_or_beats [PartialOrder ι] [LT β] (s : ι → β) (i j : ι) :
    BeatsLe s i j ↔ i = j ∨ Beats s i j := by
  simp only [BeatsLe, Beats, le_iff_eq_or_lt]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨e, rfl | hlt⟩)
    exacts [.inr (.inl h), .inl rfl, .inr (.inr ⟨e, hlt⟩)]
  · rintro (rfl | h | ⟨e, hlt⟩)
    exacts [.inr ⟨rfl, .inl rfl⟩, .inl h, .inr ⟨e, .inr hlt⟩]

theorem beatsLe_total [LinearOrder ι] [LinearOrder β] (s : ι → β) :
    Std.Total (BeatsLe s) :=
  ⟨fun i j => by
    rcases eq_or_ne i j with rfl | hne
    · exact Or.inl (Or.inr ⟨rfl, le_rfl⟩)
    · exact (beats_trichotomous hne).imp
        (fun h => (beatsLe_iff_eq_or_beats s i j).2 (Or.inr h))
        fun h => (beatsLe_iff_eq_or_beats s j i).2 (Or.inr h)⟩

theorem beatsLe_trans [PartialOrder ι] [Preorder β] (s : ι → β) :
    IsTrans ι (BeatsLe s) :=
  ⟨fun i j k hij hjk => by
    rw [beatsLe_iff_eq_or_beats] at hij hjk ⊢
    rcases hij with rfl | h1
    · exact hjk
    · exact hjk.elim (fun h => h ▸ Or.inr h1) fun h2 => Or.inr (beats_trans h1 h2)⟩

theorem beatsLe_antisymm [PartialOrder ι] [Preorder β] (s : ι → β) :
    Std.Antisymm (BeatsLe s) :=
  ⟨fun i j hij hji => by
    rcases (beatsLe_iff_eq_or_beats s i j).1 hij with rfl | h1
    · rfl
    · exact ((beatsLe_iff_eq_or_beats s j i).1 hji).elim Eq.symm
        fun h2 => (beats_asymm h1 h2).elim⟩

/-! ### `0`-indexed priority rank on a finset -/

open Classical in
/-- The `0`-indexed priority rank of `i` within candidate set `A` under score function `s`: the
number of elements `j ∈ A` with `Beats s j i`. -/
@[expose] noncomputable def rankIn [LT ι] [LT β] (s : ι → β) (A : Finset ι) (i : ι) : ℕ :=
  (A.filter fun j => Beats s j i).card

/-- The `0`-indexed priority rank of `i` among all elements of a finite type `ι` under score
function `s`. -/
noncomputable abbrev rank [Fintype ι] [LT ι] [LT β] (s : ι → β) (i : ι) : ℕ :=
  rankIn s Finset.univ i

open Classical in
theorem rankIn_lt_card [Preorder ι] [Preorder β] (s : ι → β) {A : Finset ι} {i : ι}
    (hi : i ∈ A) : rankIn s A i < A.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, hi, beats_irrefl s i⟩)

open Classical in
theorem rankIn_lt_of_beats [Preorder ι] [Preorder β] {s : ι → β} {A : Finset ι} {i j : ι}
    (hi : i ∈ A) (h : Beats s i j) : rankIn s A i < rankIn s A j := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun m hm => ?_).2
    ⟨i, Finset.mem_filter.2 ⟨hi, h⟩, fun hm => beats_irrefl s i (Finset.mem_filter.1 hm).2⟩)
  exact Finset.mem_filter.2 ((Finset.mem_filter.1 hm).imp_right fun hmi => beats_trans hmi h)

theorem beats_iff_rankIn_lt [LinearOrder ι] [LinearOrder β] {s : ι → β} {A : Finset ι} {i j : ι}
    (hi : i ∈ A) (hj : j ∈ A) : Beats s i j ↔ rankIn s A i < rankIn s A j := by
  refine ⟨rankIn_lt_of_beats hi, fun hlt => ?_⟩
  have hij : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
  exact (beats_trichotomous hij).resolve_right fun h =>
    (rankIn_lt_of_beats hj h).not_ge hlt.le

theorem rankIn_injOn [LinearOrder ι] [LinearOrder β] (s : ι → β) (A : Finset ι) :
    Set.InjOn (rankIn s A) (A : Set ι) := fun _ hi _ hj heq =>
  by_contra fun hij => (beats_trichotomous hij).elim
    (fun h => (heq ▸ rankIn_lt_of_beats hi h).false)
    (fun h => (heq ▸ rankIn_lt_of_beats hj h).false)

theorem image_rankIn_eq_range [LinearOrder ι] [LinearOrder β] (s : ι → β) (A : Finset ι) :
    A.image (rankIn s A) = Finset.range A.card := by
  refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_range.2 (rankIn_lt_card s hi)
  · rw [Finset.card_range, Finset.card_image_of_injOn (rankIn_injOn s A)]

theorem exists_rankIn_eq [LinearOrder ι] [LinearOrder β] {s : ι → β} {A : Finset ι} {r : ℕ}
    (hr : r < A.card) : ∃ i ∈ A, rankIn s A i = r := by
  simpa only [Finset.mem_image] using
    ((image_rankIn_eq_range s A).symm ▸ Finset.mem_range.2 hr : r ∈ A.image (rankIn s A))

open Classical in
theorem card_filter_rankIn_lt [LinearOrder ι] [LinearOrder β] (s : ι → β) (A : Finset ι)
    (k : ℕ) : (A.filter fun i => rankIn s A i < k).card = min k A.card := by
  have hinj : Set.InjOn (rankIn s A) ↑(A.filter fun i => rankIn s A i < k) :=
    (rankIn_injOn s A).mono (by exact_mod_cast Finset.filter_subset _ A)
  rw [← Finset.card_image_of_injOn hinj]
  have himg : (A.filter fun i => rankIn s A i < k).image (rankIn s A) =
      Finset.range (min k A.card) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, lt_min_iff]
    refine ⟨fun ⟨i, ⟨hi, hlt⟩, hr⟩ => hr ▸ ⟨hlt, rankIn_lt_card s hi⟩, fun ⟨hrk, hra⟩ => ?_⟩
    obtain ⟨i, hi, hri⟩ := exists_rankIn_eq (s := s) hra
    exact ⟨i, ⟨hi, hri.trans_lt hrk⟩, hri⟩
  rw [himg, Finset.card_range]

open Classical in
theorem rankIn_update_antitone [Preorder ι] [PartialOrder β] [DecidableEq ι] (s : ι → β)
    (A : Finset ι) (i : ι) :
    Antitone (fun v => rankIn (Function.update s i v) A i) := fun v₁ v₂ hv => by
  refine Finset.card_le_card fun j hj => ?_
  rw [Finset.mem_filter] at hj ⊢
  refine ⟨hj.1, ?_⟩
  have heq : Function.update s i v₂ = Function.update (Function.update s i v₁) i v₂ := by
    simp only [Function.update_idem]
  have hle : Function.update s i v₁ i ≤ v₂ := by simpa only [Function.update_self] using hv
  exact beats_of_update_right hle (heq ▸ hj.2)

theorem exists_beats_max [LinearOrder ι] [LinearOrder β] (s : ι → β) {A : Finset ι}
    (hA : A.Nonempty) : ∃ w ∈ A, ∀ j ∈ A, j ≠ w → Beats s w j := by
  obtain ⟨w, hwA, hw0⟩ := exists_rankIn_eq (s := s) (A := A) (Finset.card_pos.2 hA)
  exact ⟨w, hwA, fun j hjA hjw => (beats_iff_rankIn_lt hwA hjA).2 <|
    hw0.symm ▸ Nat.pos_of_ne_zero fun hj0 => hjw (rankIn_injOn s A hjA hwA (hj0.trans hw0.symm))⟩

theorem exists_beats_min [LinearOrder ι] [LinearOrder β] (s : ι → β) {A : Finset ι}
    (hA : A.Nonempty) : ∃ m ∈ A, ∀ j ∈ A, j ≠ m → Beats s j m := by
  obtain ⟨m, hmA, hmlast⟩ := exists_rankIn_eq (s := s) (A := A)
    (Nat.sub_lt (Finset.card_pos.2 hA) zero_lt_one)
  refine ⟨m, hmA, fun j hjA hjm => (beats_iff_rankIn_lt hjA hmA).2 ?_⟩
  have hlt := rankIn_lt_card s hjA
  have hne : rankIn s A j ≠ rankIn s A m := fun h => hjm (rankIn_injOn s A hjA hmA h)
  omega

/-! ### `Finset.univ` specializations (`rank`) -/

theorem rank_lt_card [Fintype ι] [Preorder ι] [Preorder β] (s : ι → β) (i : ι) :
    rank s i < Fintype.card ι :=
  Finset.card_univ (α := ι) ▸ rankIn_lt_card s (Finset.mem_univ i)

theorem rank_lt_of_beats [Fintype ι] [Preorder ι] [Preorder β] {s : ι → β} {i j : ι}
    (h : Beats s i j) : rank s i < rank s j :=
  rankIn_lt_of_beats (Finset.mem_univ i) h

theorem beats_iff_rank_lt [Fintype ι] [LinearOrder ι] [LinearOrder β] {s : ι → β} {i j : ι} :
    Beats s i j ↔ rank s i < rank s j :=
  beats_iff_rankIn_lt (Finset.mem_univ i) (Finset.mem_univ j)

theorem rank_injective [Fintype ι] [LinearOrder ι] [LinearOrder β] (s : ι → β) :
    Function.Injective (rank s) :=
  fun _ _ h => rankIn_injOn s Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) h

theorem image_rank_eq_range [Fintype ι] [LinearOrder ι] [LinearOrder β] (s : ι → β) :
    Finset.univ.image (rank s) = Finset.range (Fintype.card ι) :=
  Finset.card_univ (α := ι) ▸ image_rankIn_eq_range s Finset.univ

theorem exists_rank_eq [Fintype ι] [LinearOrder ι] [LinearOrder β] {s : ι → β} {r : ℕ}
    (hr : r < Fintype.card ι) : ∃ i, rank s i = r := by
  obtain ⟨i, -, hi⟩ := exists_rankIn_eq (s := s) (A := Finset.univ) (Finset.card_univ (α := ι) ▸ hr)
  exact ⟨i, hi⟩

theorem rank_update_antitone [Fintype ι] [Preorder ι] [PartialOrder β] [DecidableEq ι]
    (s : ι → β) (i : ι) :
    Antitone (fun v => rank (Function.update s i v) i) :=
  rankIn_update_antitone s Finset.univ i

open Classical in
/-- If `i`'s score strictly exceeds every other element's score, `rank s i = 0`. -/
theorem rank_eq_zero_of_gt [Fintype ι] [Preorder ι] [Preorder β] {s : ι → β} {i : ι}
    (h : ∀ j, j ≠ i → s j < s i) : rank s i = 0 := by
  rw [rank, rankIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun j _ hjb => (le_of_beats hjb).not_gt (h j fun he => beats_irrefl s i (he ▸ hjb))

open Classical in
/-- If `top` strictly outscores `second` and `second` strictly outscores everyone else,
`rank s second = 1`. -/
theorem rank_eq_one_of_between [Fintype ι] [Preorder ι] [Preorder β] {s : ι → β} {top second : ι}
    (htop : s second < s top) (hother : ∀ j, j ≠ second → j ≠ top → s j < s second) :
    rank s second = 1 := by
  have hfilt : (Finset.univ.filter fun j => Beats s j second) = {top} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hjb => ?_, fun h => h ▸ Or.inl htop⟩
    by_contra hjt
    have hjs : j ≠ second := fun he => beats_irrefl s second (he ▸ hjb)
    exact (le_of_beats hjb).not_gt (hother j hjs hjt)
  rw [rank, rankIn, hfilt, Finset.card_singleton]

end Cslib.GameTheory.PriorityOrder
