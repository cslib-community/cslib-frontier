/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-!
# Greedy interval bundling and interior-charge counting

This module constructs greedy disjoint-representative bundlings for finite families of half-open
intervals `(left i, right i]` and provides finite counting lemmas for ordered pairs, interior
charging across ordered classes, and bracketing within shared bundles.

## Main definitions

* `Cslib.IntervalBundling`: finite interval family partitioned into bundles with pairwise disjoint
  selected representatives.
* `Cslib.IntervalBundling.bundle`: the intervals assigned to a representative.

## Main results

* `Cslib.exists_intervalBundling`: greedy existence of an `IntervalBundling` for every finite
  family of nonempty intervals.
* `Cslib.IntervalBundling.band_injOn`, `Cslib.IntervalBundling.source_injOn_bundle`: injectivity
  of band and disjoint source maps on representatives and within a bundle.
* `Cslib.card_orderedPairs`, `Cslib.card_le_of_interior_charge`: finite pair counting and
  interior-charge bounds.
* `Cslib.IntervalBundling.shared_bundle_bracket`: bracketing lemma for shared bundles.
-/

public section

namespace Cslib

/-- A finite interval family partitioned into groups. Each group contains the right endpoint of
its selected interval, and selected intervals are pairwise disjoint. The assignment is total, with
obligations only on the input family. -/
structure IntervalBundling {ι α : Type*} [LinearOrder α]
    (S : Finset ι) (left right : ι → α) where
  /-- Selected representative intervals. -/
  representatives : Finset ι
  /-- Representatives belong to the original family `S`. -/
  representatives_subset : representatives ⊆ S
  /-- Assignment of intervals to representatives. -/
  assign : ι → ι
  /-- Every interval in `S` is assigned to a representative. -/
  assign_mem : ∀ i ∈ S, assign i ∈ representatives
  /-- Every interval in `S` contains its assigned representative's right endpoint. -/
  contains_assigned : ∀ i ∈ S, left i < right (assign i) ∧ right (assign i) ≤ right i
  /-- Every representative is assigned to itself. -/
  representative_fixed : ∀ c ∈ representatives, assign c = c
  /-- Distinct representatives have disjoint half-open intervals. -/
  representatives_disjoint : ∀ c ∈ representatives, ∀ d ∈ representatives, c ≠ d →
    right c ≤ left d ∨ right d ≤ left c

private theorem exists_intervalBundling_step {ι α : Type*} [LinearOrder α]
    {S : Finset ι} {left right : ι → α} {c : ι} (hc : c ∈ S)
    (hcproper : left c < right c) (hmin : ∀ i ∈ S, right c ≤ right i)
    (B : IntervalBundling (S.filter fun i => right c ≤ left i) left right) :
    Nonempty (IntervalBundling S left right) := by
  classical
  let T := S.filter fun i => right c ≤ left i
  have hTsub : T ⊆ S := Finset.filter_subset _ _
  refine ⟨{
    representatives := insert c B.representatives
    representatives_subset := fun i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hc
      · exact hTsub (B.representatives_subset hi)
    assign := fun i => if i ∈ T then B.assign i else c
    assign_mem := fun i hi => by
      by_cases hiT : i ∈ T
      · simpa only [ite_eq_left hiT] using Finset.mem_insert_of_mem (B.assign_mem i hiT)
      · simp only [ite_eq_right hiT, Finset.mem_insert_self]
    contains_assigned := fun i hi => by
      by_cases hiT : i ∈ T
      · simpa only [ite_eq_left hiT] using B.contains_assigned i hiT
      · have hleft : left i < right c := lt_of_not_ge fun h => hiT (Finset.mem_filter.mpr ⟨hi, h⟩)
        simpa only [ite_eq_right hiT] using And.intro hleft (hmin i hi)
    representative_fixed := fun i hi => by
      rcases Finset.mem_insert.mp hi with hic | hi
      · have hcT : c ∉ T := fun h =>
          not_le_of_gt hcproper (Finset.mem_filter.mp h).2
        rw [hic]
        simp only [ite_eq_right hcT]
      · have hiT : i ∈ T := B.representatives_subset hi
        simpa only [ite_eq_left hiT] using B.representative_fixed i hi
    representatives_disjoint := fun i hi j hj hij => by
      rcases Finset.mem_insert.mp hi with rfl | hi <;>
        rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hij rfl).elim
      · exact Or.inl (Finset.mem_filter.mp (B.representatives_subset hj)).2
      · exact Or.inr (Finset.mem_filter.mp (B.representatives_subset hi)).2
      · exact B.representatives_disjoint i hi j hj hij }⟩

/-- Greedy interval bundling exists for every finite family of nonempty intervals. The
representatives are members of the original family. -/
theorem exists_intervalBundling {ι α : Type*} [LinearOrder α]
    (S : Finset ι) (left right : ι → α)
    (hproper : ∀ i ∈ S, left i < right i) :
    Nonempty (IntervalBundling S left right) := by
  classical
  revert hproper
  induction S using Finset.strongInductionOn
  next S ih =>
    intro hproper
    by_cases hS : S = ∅
    · subst S
      exact ⟨{
        representatives := ∅
        representatives_subset := Finset.Subset.refl _
        assign := id
        assign_mem := fun _ h => (Finset.notMem_empty _ h).elim
        contains_assigned := fun _ h => (Finset.notMem_empty _ h).elim
        representative_fixed := fun _ h => (Finset.notMem_empty _ h).elim
        representatives_disjoint := fun _ h => (Finset.notMem_empty _ h).elim }⟩
    · obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image S right
        (Finset.ne_empty_iff_nonempty.mp hS)
      let T := S.filter fun i => right c ≤ left i
      have hTsub : T ⊆ S := Finset.filter_subset _ _
      have hcT : c ∉ T := fun h =>
        not_le_of_gt (hproper c hc) (Finset.mem_filter.mp h).2
      have hTss : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hTsub, fun heq => hcT (heq ▸ hc)⟩
      obtain ⟨B⟩ := ih T hTss (fun i hi => hproper i (hTsub hi))
      exact exists_intervalBundling_step hc (hproper c hc) hmin B

namespace IntervalBundling

open scoped Classical in
/-- The original intervals assigned to the selected representative `c`. -/
noncomputable def bundle {ι α : Type*} [LinearOrder α]
    {S : Finset ι} {left right : ι → α} (B : IntervalBundling S left right)
    (c : ι) : Finset ι :=
  S.filter fun i => B.assign i = c

@[simp]
theorem mem_bundle {ι α : Type*} [LinearOrder α]
    {S : Finset ι} {left right : ι → α} {B : IntervalBundling S left right}
    {c i : ι} : i ∈ B.bundle c ↔ i ∈ S ∧ B.assign i = c := by
  classical
  simp only [bundle, Finset.mem_filter]

/-- If all intervals with the same band contain the band's first key, the selected representatives
use each band at most once. -/
theorem band_injOn {ι α κ : Type*} [LinearOrder α]
    {S : Finset ι} {left right : ι → α} (B : IntervalBundling S left right)
    (band : ι → κ) (first : κ → α)
    (hfirst : ∀ i ∈ S, left i < first (band i) ∧ first (band i) ≤ right i) :
    Set.InjOn band B.representatives := by
  intro c hc d hd heq
  by_contra hne
  obtain hcd | hdc := B.representatives_disjoint c hc d hd hne
  · have hcpoint := (hfirst c (B.representatives_subset hc)).2
    have hdpoint := (hfirst d (B.representatives_subset hd)).1
    rw [heq] at hcpoint
    exact not_lt_of_ge (hcpoint.trans hcd) hdpoint
  · have hdpoint := (hfirst d (B.representatives_subset hd)).2
    have hcpoint := (hfirst c (B.representatives_subset hc)).1
    rw [heq] at hcpoint
    exact not_lt_of_ge (hdpoint.trans hdc) hcpoint

/-- Within one bundle, an input class whose own intervals are pairwise disjoint contributes at
most one interval. -/
theorem source_injOn_bundle {ι α κ : Type*} [LinearOrder α]
    {S : Finset ι} {left right : ι → α} (B : IntervalBundling S left right)
    (source : ι → κ)
    (hdisjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → source i = source j →
      right i ≤ left j ∨ right j ≤ left i)
    (c : ι) : Set.InjOn source (B.bundle c) := by
  intro i hi j hj hsource
  obtain ⟨hiS, hic⟩ := mem_bundle.mp hi
  obtain ⟨hjS, hjc⟩ := mem_bundle.mp hj
  by_contra hne
  obtain hij | hji := hdisjoint i hiS j hjS hne hsource
  · have hleft := (B.contains_assigned j hjS).1
    have hiright := (B.contains_assigned i hiS).2
    rw [hic] at hiright
    rw [hjc] at hleft
    exact not_lt_of_ge (hiright.trans hij) hleft
  · have hleft := (B.contains_assigned i hiS).1
    have hjright := (B.contains_assigned j hjS).2
    rw [hjc] at hjright
    rw [hic] at hleft
    exact not_lt_of_ge (hjright.trans hji) hleft

private theorem right_lt_next_chosen {ι α κ : Type*}
    [LinearOrder α] {S : Finset ι} {left right : ι → α}
    (B : IntervalBundling S left right) (source : ι → κ)
    (hdisjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → source i = source j →
      right i ≤ left j ∨ right j ≤ left i)
    {c c' i j : ι} (hi : i ∈ B.bundle c) (hj : j ∈ B.bundle c')
    (hc : right c < right c') (hsource : source i = source j) :
    right i < right c' := by
  obtain ⟨hiS, hic⟩ := mem_bundle.mp hi
  obtain ⟨hjS, hjc⟩ := mem_bundle.mp hj
  have hicontains := B.contains_assigned i hiS
  have hjcontains := B.contains_assigned j hjS
  rw [hic] at hicontains
  rw [hjc] at hjcontains
  have hij : i ≠ j := fun hij =>
    (ne_of_lt hc) (congrArg right (hic.symm.trans ((congrArg B.assign hij).trans hjc)))
  rcases hdisjoint i hiS j hjS hij hsource with h | h
  · exact lt_of_le_of_lt h hjcontains.1
  · have := hjcontains.2.trans (h.trans hicontains.1.le)
    exact (not_le_of_gt hc this).elim

/-- The two earlier-source neighbors bracket the current later-source key. This proves the
ordering used by the interior bundle charge. -/
theorem shared_bundle_bracket {ι α κ : Type*}
    [LinearOrder α] {S : Finset ι} {left right : ι → α}
    (B : IntervalBundling S left right) (source : ι → κ)
    (hdisjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → source i = source j →
      right i ≤ left j ∨ right j ≤ left i)
    {c₀ c₁ c₂ p₀ p₁ p₂ q₁ q₂ : ι}
    (hp₀ : p₀ ∈ B.bundle c₀) (hp₁ : p₁ ∈ B.bundle c₁)
    (hp₂ : p₂ ∈ B.bundle c₂) (hq₁ : q₁ ∈ B.bundle c₁) (hq₂ : q₂ ∈ B.bundle c₂)
    (hc₀₁ : right c₀ < right c₁) (hc₁₂ : right c₁ < right c₂)
    (hsource₀₁ : source p₀ = source p₁) (hsource₁₂ : source q₁ = source q₂) :
    right p₀ < right q₁ ∧ right q₁ < right p₂ := by
  have hleft := B.right_lt_next_chosen source hdisjoint hp₀ hp₁ hc₀₁ hsource₀₁
  have hright := B.right_lt_next_chosen source hdisjoint hq₁ hq₂ hc₁₂ hsource₁₂
  have hqcontains := (B.contains_assigned q₁ (mem_bundle.mp hq₁).1).2
  rw [(mem_bundle.mp hq₁).2] at hqcontains
  have hpcontains := (B.contains_assigned p₂ (mem_bundle.mp hp₂).1).2
  rw [(mem_bundle.mp hp₂).2] at hpcontains
  exact ⟨hleft.trans_le hqcontains, hright.trans_le hpcontains⟩

end IntervalBundling

/-- Ordering the two distinct members by an injective label gives one orientation per unordered
pair. -/
theorem card_orderedPairs {α : Type*} (S : Finset α) (f : α → ℕ)
    (hinj : Set.InjOn f (↑S : Set α)) :
    (S.offDiag.filter fun p => f p.1 < f p.2).card = S.card.choose 2 := by
  classical
  let L := S.offDiag.filter fun p => f p.1 < f p.2
  let H := S.offDiag.filter fun p => ¬ f p.1 < f p.2
  have hswap : L.card = H.card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p hp
      have ⟨hm, hlt⟩ := Finset.mem_filter.mp hp
      have ⟨h₁, h₂, hne⟩ := Finset.mem_offDiag.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h₂, h₁, hne.symm⟩,
        not_lt_of_ge hlt.le⟩
    · intro _ _ _ _ h
      exact congrArg Prod.swap h
    · intro p hp
      have ⟨hm, hnot⟩ := Finset.mem_filter.mp hp
      have ⟨h₁, h₂, hne⟩ := Finset.mem_offDiag.mp hm
      have hlt : f p.2 < f p.1 :=
        lt_of_le_of_ne (le_of_not_gt hnot) (fun h => hne (hinj h₁ h₂ h.symm))
      exact ⟨p.swap, Finset.mem_filter.mpr
        ⟨Finset.mem_offDiag.mpr ⟨h₂, h₁, hne.symm⟩, hlt⟩, rfl⟩
  have htotal : L.card + H.card = S.offDiag.card := Finset.card_filter_add_card_filter_not _
  rw [Nat.choose_two_right, Nat.mul_sub_left_distrib, Nat.mul_one, ← Finset.offDiag_card]
  change L.card = S.offDiag.card / 2
  omega

open scoped Classical in
private theorem card_extreme_min_le {A B R : Type*} [LinearOrder R]
    (events : Finset A) (labels : Finset B) (label : A → B) (rank : A → R)
    (hlabel : Set.MapsTo label (↑events : Set A) (↑labels : Set B))
    (hinj : Set.InjOn (fun e => (label e, rank e)) (↑events : Set A)) :
    (events.filter fun e => ¬ ∃ a ∈ events, label a = label e ∧ rank a < rank e).card ≤
      labels.card := by
  apply Finset.card_le_card_of_injOn label
  · intro e he
    exact hlabel (Finset.mem_filter.mp he).1
  · intro e he f hf h
    obtain ⟨he, heL⟩ := Finset.mem_filter.mp he
    obtain ⟨hf, hfL⟩ := Finset.mem_filter.mp hf
    rcases lt_trichotomy (rank e) (rank f) with hlt | heq | hgt
    · exact (hfL ⟨e, he, h, hlt⟩).elim
    · exact hinj he hf (Prod.ext h heq)
    · exact (heL ⟨f, hf, h.symm, hgt⟩).elim

open scoped Classical in
private theorem card_extreme_max_le {A B R : Type*} [LinearOrder R]
    (events : Finset A) (labels : Finset B) (label : A → B) (rank : A → R)
    (hlabel : Set.MapsTo label (↑events : Set A) (↑labels : Set B))
    (hinj : Set.InjOn (fun e => (label e, rank e)) (↑events : Set A)) :
    (events.filter fun e => ¬ ∃ a ∈ events, label a = label e ∧ rank e < rank a).card ≤
      labels.card := by
  apply Finset.card_le_card_of_injOn label
  · intro e he
    exact hlabel (Finset.mem_filter.mp he).1
  · intro e he f hf h
    obtain ⟨he, heH⟩ := Finset.mem_filter.mp he
    obtain ⟨hf, hfH⟩ := Finset.mem_filter.mp hf
    rcases lt_trichotomy (rank e) (rank f) with hlt | heq | hgt
    · exact (heH ⟨f, hf, h.symm, hlt⟩).elim
    · exact hinj he hf (Prod.ext h heq)
    · exact (hfH ⟨e, he, h, hgt⟩).elim

private theorem card_interior_le_of_charge {A C : Type*}
    (I events : Finset A) (points : Finset C) (charge : A → C → Prop)
    (hIsub : I ⊆ events)
    (hwit : ∀ e ∈ I, ∃ p ∈ points, charge e p)
    (hunambig : ∀ e ∈ events, ∀ f ∈ events, ∀ p, charge e p → charge f p → e = f) :
    I.card ≤ points.card := by
  classical
  have hwitness : ∀ e : I, ∃ p ∈ points, charge e.val p := fun e => hwit e.val e.property
  choose witness hw hc using hwitness
  apply Finset.card_le_card_of_injective (f := fun e : I => (⟨witness e, hw e⟩ : points))
  intro e f heq
  have hp : witness e = witness f := congrArg Subtype.val heq
  exact Subtype.ext (hunambig e.val (hIsub e.property) f.val (hIsub f.property)
    (witness e) (hc e) (hp.symm ▸ hc f))

/-- Count events arranged in ordered classes. Charge each interior event to a point that
identifies it. Each class then contributes at most two additional events, one at each extreme. -/
theorem card_le_of_interior_charge {A B C R : Type*} [LinearOrder R]
    (events : Finset A) (labels : Finset B) (points : Finset C)
    (label : A → B) (rank : A → R) (charge : A → C → Prop)
    (hlabel : Set.MapsTo label (↑events : Set A) (↑labels : Set B))
    (hinj : Set.InjOn (fun e => (label e, rank e)) (↑events : Set A))
    (hcharge : ∀ e ∈ events,
      (∃ a ∈ events, label a = label e ∧ rank a < rank e) →
      (∃ b ∈ events, label b = label e ∧ rank e < rank b) →
      ∃ p ∈ points, charge e p)
    (hunambig : ∀ e ∈ events, ∀ f ∈ events, ∀ p, charge e p → charge f p → e = f) :
    events.card ≤ points.card + 2 * labels.card := by
  classical
  let hasPrev := fun e => ∃ a ∈ events, label a = label e ∧ rank a < rank e
  let hasNext := fun e => ∃ a ∈ events, label a = label e ∧ rank e < rank a
  let I := events.filter fun e => hasPrev e ∧ hasNext e
  let L := events.filter fun e => ¬ hasPrev e
  let H := events.filter fun e => ¬ hasNext e
  have hsub : events ⊆ I ∪ (L ∪ H) := by
    intro e he
    simp only [I, L, H, Finset.mem_union, Finset.mem_filter, he, true_and]
    by_cases hP : hasPrev e <;> by_cases hN : hasNext e <;> simp [hP, hN]
  have hL : L.card ≤ labels.card := by
    simpa only [L, hasPrev] using card_extreme_min_le events labels label rank hlabel hinj
  have hH : H.card ≤ labels.card := by
    simpa only [H, hasNext] using card_extreme_max_le events labels label rank hlabel hinj
  have hI := card_interior_le_of_charge I events points charge (Finset.filter_subset _ _)
    (fun e he => by
      obtain ⟨heE, hpre, hpost⟩ := Finset.mem_filter.mp he
      exact hcharge e heE hpre hpost)
    hunambig
  calc
    events.card ≤ (I ∪ (L ∪ H)).card := Finset.card_le_card hsub
    _ ≤ I.card + (L ∪ H).card := Finset.card_union_le _ _
    _ ≤ I.card + (L.card + H.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ points.card + 2 * labels.card := by omega

end Cslib

