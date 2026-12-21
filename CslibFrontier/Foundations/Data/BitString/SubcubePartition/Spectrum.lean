/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Agreement
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Reindex
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Seed
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Select

/-!
# Constructing nonsingular partitions of prescribed size

Small partitions in dimensions two, three and four start the construction. Selecting a
three-dimensional partition on a fresh side increases the dimension by four and the cell
count by five. Splitting nonpoint cells fills the gaps up to the partition into points.

## Main results

* `Cslib.BitString.SubcubePartition.IsPartition.exists_nonsingular_of_card_le` realizes every
  larger cardinality up to the volume of the cube.
* `Cslib.BitString.SubcubePartition.exists_nonsingular`: constructs a partition with `n + k` cells
  in dimension `n` whenever `n + k ≤ 2 ^ n` and `n + 5 ≤ 4 * k`.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset

variable {ι : Type*} {P : Finset (PartialAssignment ι)}

private theorem split_cell (hP : IsPartition P) (hs : Nonsingular P)
    {ρ : PartialAssignment ι} (hρ : ρ ∈ P) {i : ι} (hi : ρ i = none) :
    ∃ Q : Finset (PartialAssignment ι), IsPartition Q ∧ Nonsingular Q ∧ Q.card = P.card + 1 := by
  classical
  let child (b : Bool) : PartialAssignment ι := Function.update ρ i (some b)
  have at_i (b) : child b i = some b := Function.update_self ..
  have agrees (b) (x : ι → Bool) : (child b).Agrees x ↔ ρ.Agrees x ∧ x i = b :=
    PartialAssignment.agrees_update_iff_of_eq_none hi b x
  have fresh (b) : child b ∉ P := by
    intro hb
    let x := (child b).fill (fun _ => false)
    have hx : (child b).Agrees x := PartialAssignment.agrees_fill _ _
    have he := (hP x).unique ⟨hb, hx⟩ ⟨hρ, ((agrees b x).mp hx).1⟩
    have h := congrFun he i
    rw [at_i, hi] at h
    contradiction
  let Q := P.erase ρ ∪ univ.image child
  have mem (b) : child b ∈ Q := mem_union_right _ (mem_image_of_mem child (mem_univ b))
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨σ, ⟨hσ, hx⟩, hu⟩ := hP x
    refine ⟨if σ = ρ then child (x i) else σ, ?_, ?_⟩
    · split
      · subst σ
        exact ⟨mem _, (agrees _ x).mpr ⟨hx, rfl⟩⟩
      · exact ⟨mem_union_left _ (mem_erase.mpr ⟨by assumption, hσ⟩), hx⟩
    · rintro τ ⟨ht, ha⟩
      rcases mem_union.mp ht with he | hb
      · obtain ⟨hne, hp⟩ := mem_erase.mp he
        rw [← hu τ ⟨hp, ha⟩, ite_eq_right hne]
      · obtain ⟨b, _, rfl⟩ := mem_image.mp hb
        obtain ⟨hr, hxi⟩ := (agrees b x).mp ha
        rw [← hu ρ ⟨hρ, hr⟩, ite_eq_left rfl, hxi]
  · intro j b
    -- Each old occurrence survives in either the same cell or the false child.
    refine (hs j b).trans (card_le_card_of_injOn (Equiv.swap ρ (child false)) ?_
      (Equiv.swap _ _).injective.injOn)
    intro σ hσ
    obtain ⟨hp, hj⟩ := mem_filter.mp hσ
    by_cases he : σ = ρ
    · subst σ
      have hji : j ≠ i := fun h => by simp [h, hi] at hj
      rw [Equiv.swap_apply_left]
      exact mem_filter.mpr ⟨mem _, by simpa [child, hji] using hj⟩
    · have hne : σ ≠ child false := fun h => fresh false (h ▸ hp)
      rw [Equiv.swap_apply_of_ne_of_ne he hne]
      exact mem_filter.mpr ⟨mem_union_left _ (mem_erase.mpr ⟨he, hp⟩), hj⟩
  · have disj : Disjoint (P.erase ρ) (univ.image child) := by
      rw [disjoint_left]
      intro σ hσ h
      obtain ⟨b, _, rfl⟩ := mem_image.mp h
      exact fresh b (mem_of_mem_erase hσ)
    have inj : Function.Injective child := fun b c h => by
      simpa only [at_i, Option.some.injEq] using congrFun h i
    rw [card_union_of_disjoint disj, card_image_of_injective _ inj, card_univ, Fintype.card_bool]
    exact congrArg (· + 1) (card_erase_add_one hρ)

/-- Splitting cells realizes any cardinality from the current size to the size of the cube. -/
theorem IsPartition.exists_nonsingular_of_card_le [Fintype ι] (hP : IsPartition P)
    (hs : Nonsingular P) {m : ℕ} (hm : P.card ≤ m) (hv : m ≤ 2 ^ Fintype.card ι) :
    ∃ Q : Finset (PartialAssignment ι), IsPartition Q ∧ Nonsingular Q ∧ Q.card = m := by
  classical
  induction hm with
  | refl => exact ⟨P, hP, hs, rfl⟩
  | @step m _ ih =>
    obtain ⟨Q, hQ, hns, hcard⟩ := ih (Nat.le_of_succ_le hv)
    obtain ⟨ρ, hρ, i, hi⟩ : ∃ ρ ∈ Q, ∃ i, ρ i = none := by
      by_contra! h
      have hfree (ρ) (hρ : ρ ∈ Q) : ρ.free = ∅ := by
        ext i
        simp [h ρ hρ i]
      have hsum : (∑ ρ ∈ Q, (2 : ℕ) ^ ρ.free.card) = m := by
        calc
          _ = ∑ _ ∈ Q, (1 : ℕ) := sum_congr rfl (fun ρ hρ => by simp [hfree ρ hρ])
          _ = m := by simpa using hcard
      rw [← hQ.volume, hsum] at hv
      exact Nat.not_succ_le_self m hv
    obtain ⟨R, hR, hnr, hr⟩ := split_cell hQ hns hρ hi
    exact ⟨R, hR, hnr, by rw [hr, hcard]⟩

private theorem exists_select {n m : ℕ}
    {P : Finset (PartialAssignment (Fin n))} {Q : Finset (PartialAssignment (Fin m))}
    (hP : IsPartition P) (hQ : IsPartition Q) (sP : Nonsingular P) (sQ : Nonsingular Q)
    (hp : 2 ≤ P.card) (hq : 2 ≤ Q.card) :
    ∃ R : Finset (PartialAssignment (Fin (n + m + 1))),
      IsPartition R ∧ Nonsingular R ∧ R.card = P.card + Q.card := by
  let e : Option (Fin n ⊕ Fin m) ≃ Fin (n + m + 1) := Fintype.equivFinOfCardEq (by simp)
  exact ⟨_, (hP.select hQ).reindex e,
    (nonsingular_select_iff.mpr ⟨sP, sQ, hp, hq⟩).reindex e, by simp⟩

private theorem exists_base (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Finset (PartialAssignment (Fin n)),
      IsPartition P ∧ Nonsingular P ∧ P.card = n + 1 + (n + 4) / 4 := by
  match n with
  | 0 | 1 => omega
  | 2 => exact ⟨_, isPartition_seedTwo, nonsingular_seedTwo, card_seedTwo⟩
  | 3 => exact ⟨_, isPartition_seedThree, nonsingular_seedThree, card_seedThree⟩
  | 4 => exact ⟨_, isPartition_seedFour, nonsingular_seedFour, card_seedFour⟩
  | 5 =>
    obtain ⟨P, h, hs, he⟩ := exists_select isPartition_seedTwo isPartition_seedTwo
      nonsingular_seedTwo nonsingular_seedTwo (by simp) (by simp)
    exact ⟨P, h, hs, by simp [he]⟩
  | n + 6 =>
    obtain ⟨P, h, hs, he⟩ := exists_base (n + 2) (by omega)
    obtain ⟨Q, hQ, hns, hcard⟩ := exists_select h isPartition_seedThree hs
      nonsingular_seedThree (by omega) (by simp)
    refine ⟨Q, hQ, hns, ?_⟩
    rw [hcard, he, card_seedThree]
    omega

/-- Existence in the nonsingular spectrum. The second inequality implies `2 ≤ k`. -/
theorem exists_nonsingular {n k : ℕ} (hv : n + k ≤ 2 ^ n) (hk : n + 5 ≤ 4 * k) :
    ∃ P : Finset (PartialAssignment (Fin n)),
      IsPartition P ∧ Nonsingular P ∧ P.card = n + k := by
  have hn : 2 ≤ n := by
    by_contra! h
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp at hv <;> omega
  obtain ⟨P, hP, hs, hcard⟩ := exists_base n hn
  exact hP.exists_nonsingular_of_card_le hs (by omega) (by simpa using hv)

end Cslib.BitString.SubcubePartition
