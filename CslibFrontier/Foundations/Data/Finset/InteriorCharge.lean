/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose

/-!
# Interior-charge counting across ordered finite classes

This module bounds the cardinality of a finite set of events partitioned into classes and strictly
ordered by rank within each class: if every interior event (having both a smaller-ranked and a
larger-ranked event in its class) charges unambiguously to a point of a finite target set, then the
total number of events is at most the target size plus twice the number of class labels.

## Main results

* `Finset.card_le_of_interior_charge`: interior-charge bound across ordered classes.
-/

public section

namespace Finset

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
  have hinj' : Set.InjOn (fun e => (label e, OrderDual.toDual (rank e))) (↑events : Set A) := by
    intro e he f hf h
    exact hinj he hf (Prod.ext (congrArg Prod.fst h)
      (OrderDual.toDual.injective (congrArg Prod.snd h)))
  simpa only [OrderDual.toDual_lt_toDual] using
    card_extreme_min_le events labels label (fun e => OrderDual.toDual (rank e)) hlabel hinj'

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
    _ ≤ points.card + 2 * labels.card :=
      Nat.add_le_add hI (by rw [Nat.two_mul]; exact Nat.add_le_add hL hH)

end Finset
