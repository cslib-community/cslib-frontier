/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate


public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Cover
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Agreement
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option

/-!
# Saturation of minimal covers

In a minimal cover, shrinking a row while preserving coverage can only make other
private points more private. Take a cover with as few free entries as possible.
For every free entry in a row and the ambient cell, that row must then admit
private points with both values of the entry.

## Main results

* `IsMinimalOn.exists_saturated` permits all degrees to increase simultaneously.
* `IsSaturatedOn.restrict` preserves minimality on every one-bit face.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset PartialAssignment Function

variable {ι : Type*} {P : Finset (PartialAssignment ι)} {D ρ : PartialAssignment ι}

/-- No row can be shrunk by fixing another free bit of the ambient cell while
preserving coverage. Equivalently both choices occur among its private points. -/
structure IsSaturatedOn (P : Finset (PartialAssignment ι)) (D : PartialAssignment ι) :
    Prop extends IsMinimalOn P D where
  /-- A row free in a free coordinate must be necessary on both faces. -/
  both : ∀ ρ ∈ P, ∀ i, D i = none → ρ i = none → ∀ b : Bool,
    ∃ x, D.Agrees x ∧ ρ.Agrees x ∧ x i = b ∧ ∀ σ ∈ P, σ.Agrees x → σ = ρ

variable [DecidableEq ι]

private theorem shrink [Fintype ι] (h : IsMinimalOn P D) (hr : ρ ∈ P)
    {i : ι} (hi : ρ i = none) {b : Bool}
    (hb : ∀ x, D.Agrees x → ρ.Agrees x → (∀ σ ∈ P, σ.Agrees x → σ = ρ) → x i = b) :
    let τ : PartialAssignment ι := update ρ i (some b)
    τ ∉ P.erase ρ ∧ IsMinimalOn (insert τ (P.erase ρ)) D := by
  let τ : PartialAssignment ι := update ρ i (some b)
  have sub (x) : τ.Agrees x ↔ ρ.Agrees x ∧ x i = b :=
    agrees_update_iff_of_eq_none hi b x
  have key (x) (hd : D.Agrees x) (hx : ρ.Agrees x)
      (hu : ∀ σ ∈ P, σ.Agrees x → σ = ρ) : τ.Agrees x :=
    (sub x).mpr ⟨hx, hb x hd hx hu⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hd, hx, hu⟩ := h.witness ρ hr
    intro ht
    exact (mem_erase.mp ht).1 (hu τ (mem_erase.mp ht).2 (key x hd hx hu))
  · intro x hd
    by_cases hex : ∃ σ ∈ P.erase ρ, σ.Agrees x
    · obtain ⟨σ, hs, ha⟩ := hex
      exact ⟨σ, mem_insert_of_mem hs, ha⟩
    obtain ⟨σ, hs, ha⟩ := h.covers x hd
    have hu : ∀ σ ∈ P, σ.Agrees x → σ = ρ :=
      fun σ hs ha => Classical.byContradiction fun hn => hex ⟨σ, mem_erase.mpr ⟨hn, hs⟩, ha⟩
    exact ⟨τ, mem_insert_self .., key x hd (hu σ hs ha ▸ ha) hu⟩
  · intro σ hs
    rcases mem_insert.mp hs with rfl | hs
    · obtain ⟨x, hd, hx, hu⟩ := h.witness ρ hr
      refine ⟨x, hd, key x hd hx hu, fun γ hγ ha => ?_⟩
      rcases mem_insert.mp hγ with hγ | hγ
      · exact hγ
      exact ((mem_erase.mp hγ).1 (hu _ (mem_erase.mp hγ).2 ha)).elim
    obtain ⟨hne, hs⟩ := mem_erase.mp hs
    obtain ⟨x, hd, hx, hu⟩ := h.witness σ hs
    refine ⟨x, hd, hx, fun γ hγ ha => ?_⟩
    rcases mem_insert.mp hγ with rfl | hγ
    · exact (hne (hu ρ hr ((sub x).mp ha).1).symm).elim
    exact hu γ (mem_erase.mp hγ).2 ha

omit [DecidableEq ι] in
/-- A saturated cover of the same size exists without decreasing any variable degree. -/
theorem IsMinimalOn.exists_saturated [Finite ι] (h : IsMinimalOn P D) :
    ∃ Q, IsSaturatedOn Q D ∧ Q.card = P.card ∧ ∀ i, degree P i ≤ degree Q i := by
  classical
  let := Fintype.ofFinite ι
  let A := univ.filter fun Q : Finset (PartialAssignment ι) =>
    IsMinimalOn Q D ∧ Q.card = P.card ∧ ∀ i, degree P i ≤ degree Q i
  have hp : P ∈ A := mem_filter.mpr ⟨mem_univ _, h, rfl, fun _ => le_rfl⟩
  obtain ⟨Q, hQ, hmin⟩ := exists_min_image A (fun S => ∑ σ ∈ S, σ.free.card) ⟨P, hp⟩
  obtain ⟨hq, hc, hd⟩ := (mem_filter.mp hQ).2
  refine ⟨Q, ⟨hq, ?_⟩, hc, hd⟩
  intro ρ hr i _ hi b
  by_contra hn
  have hb : ∀ x, D.Agrees x → ρ.Agrees x → (∀ σ ∈ Q, σ.Agrees x → σ = ρ) → x i = !b := by
    intro x hx ha hu
    have : x i ≠ b := fun he => hn ⟨x, hx, ha, he, hu⟩
    exact Bool.eq_not_of_ne this
  let τ : PartialAssignment ι := update ρ i (some (!b))
  obtain ⟨ht, hm⟩ := shrink hq hr hi hb
  have hd' (j) : degree P j ≤ degree (insert τ (Q.erase ρ)) j := by
    apply (hd j).trans
    calc
      _ = degree (insert ρ (Q.erase ρ)) j := by rw [insert_erase hr]
      _ ≤ _ := by
        have hρ : ρ ∉ (Q.erase ρ).filter (fun γ => γ j ≠ none) :=
          fun h => notMem_erase _ _ (mem_filter.mp h).1
        have hτ : τ ∉ (Q.erase ρ).filter (fun γ => γ j ≠ none) :=
          fun h => ht (mem_filter.mp h).1
        simp only [degree, filter_insert]
        by_cases hj : j = i
        · subst j
          simp [hi, τ, card_insert_of_notMem hτ]
        have htj : τ j = ρ j := update_of_ne hj ..
        rw [htj]
        split
        · rw [card_insert_of_notMem hρ, card_insert_of_notMem hτ]
        · exact le_rfl
  have eqc : (insert τ (Q.erase ρ)).card = P.card := by
    rw [card_insert_of_notMem ht, card_erase_add_one hr, hc]
  have hl := hmin _ (mem_filter.mpr ⟨mem_univ _, hm, eqc, hd'⟩)
  rw [sum_insert ht, ← add_sum_erase Q _ hr] at hl
  have lt : τ.free.card < ρ.free.card := by
    dsimp only [τ]
    rw [free_update]
    exact card_erase_lt_of_mem (mem_free.mpr hi)
  exact (Nat.not_le_of_lt (Nat.add_lt_add_right lt _)) hl

/-- On a face, retain precisely the rows compatible with that bit. -/
theorem IsSaturatedOn.restrict (h : IsSaturatedOn P D) {i : ι} (hi : D i = none) (b : Bool) :
    IsMinimalOn (P.filter fun ρ => ρ i ≠ some (!b)) (update D i (some b)) where
  covers x hx := by
    obtain ⟨hd, he⟩ := (agrees_update_iff_of_eq_none hi b x).mp hx
    obtain ⟨ρ, hr, ha⟩ := h.covers _ hd
    refine ⟨ρ, mem_filter.mpr ⟨hr, fun hn => ?_⟩, ha⟩
    exact (Bool.not_eq_self b).mp ((ha _ _ hn).symm.trans he)
  witness ρ hr := by
    obtain ⟨hp, hn⟩ := mem_filter.mp hr
    have hex : ∃ x, D.Agrees x ∧ ρ.Agrees x ∧ x i = b ∧ ∀ σ ∈ P, σ.Agrees x → σ = ρ := by
      by_cases hfree : ρ i = none
      · exact h.both ρ hp i hi hfree b
      obtain ⟨x, hd, ha, hu⟩ := h.witness ρ hp
      obtain ⟨a, he⟩ := Option.ne_none_iff_exists'.mp hfree
      have hab : a = b := by
        by_contra hne
        exact hn (he.trans (congrArg some (Bool.eq_not_of_ne hne)))
      exact ⟨x, hd, ha, (ha _ _ he).trans hab, hu⟩
    obtain ⟨x, hd, ha, he, hu⟩ := hex
    exact ⟨x, hd.update he, ha, fun σ hs => hu σ (mem_filter.mp hs).1⟩

end Cslib.BitString.SubcubePartition
