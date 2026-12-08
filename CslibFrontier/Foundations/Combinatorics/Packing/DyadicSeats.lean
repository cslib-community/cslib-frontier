/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.WithBot
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

/-!
# Dyadic seats

A fixed layout of *seats* for `P` participants whose positive charges total at most `V`. A
participant of charge `c` belongs to the *bucket* `⌈log₂ c⌉`, whose seats have capacity
`2 ^ ⌈log₂ c⌉ ≤ 2 c`. Bucket `j` gets `Cslib.Packing.seats P V j = min P (2V / 2 ^ j)` seats of
capacity `2 ^ j`, which is enough for every assignment of charges
(`Cslib.Packing.card_bucket_le_seats`). For buckets `0, …, k` the layout
`Cslib.Packing.Slot P V k` has at most `(k + 1) P` seats of total capacity at most `(k + 1) 2V`
(`Cslib.Packing.card_slot_le`, `Cslib.Packing.sum_capacity_le`).

Seating the members of a bucket in increasing order, with the unused seats at the end marked
`⊤`, is the only seating that is monotone, lists exactly the members and seats each member
once (`Cslib.Packing.OrderedSeats`, `Cslib.Packing.existsUnique_orderedSeats`). So a seating
records the charges canonically.

## Main definitions

* `Cslib.Packing.seats`, `Cslib.Packing.Slot`, `Cslib.Packing.Slot.capacity`: the layout.
* `Cslib.Packing.bucket`: the participants of one bucket.
* `Cslib.Packing.OrderedSeats`: the canonical seating of a bucket.

## Main results

* `Cslib.Packing.card_bucket_le_seats`: every bucket fits.
* `Cslib.Packing.card_slot_le`, `Cslib.Packing.sum_capacity_le`: the size of the layout.
* `Cslib.Packing.existsUnique_orderedSeats`: the canonical seating exists and is unique.

## References

* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, module
  `OAI.LinearAlgebra.MatrixExponent.Transcript.Seats` (with participants `Fin P` and the
  sentinel `Fin.last P`)
-/

public section

namespace Cslib.Packing

open Finset

/-- The number of seats of capacity `2 ^ j` for `P` participants of total charge at most `V`:
no more than there are participants, and no more than `2V / 2 ^ j`. -/
@[expose] def seats (P V j : ℕ) : ℕ := min P (2 * V / 2 ^ j)

/-- The seats of capacities `2 ^ j` for `j ≤ k`: seat `a` of capacity `2 ^ j` is `⟨j, a⟩`. -/
abbrev Slot (P V k : ℕ) := Σ j : Fin (k + 1), Fin (seats P V j)

/-- The capacity `2 ^ j` of a seat `⟨j, a⟩`. -/
@[expose] def Slot.capacity {P V k : ℕ} (s : Slot P V k) : ℕ := 2 ^ (s.1 : ℕ)

/-- There are at most `(k + 1) P` seats. -/
theorem card_slot_le (P V k : ℕ) : Fintype.card (Slot P V k) ≤ (k + 1) * P := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin (k + 1), P := sum_le_sum fun _ _ => min_le_left _ _
    _ = _ := by simp

/-- The seats have total capacity at most `(k + 1) 2V`. -/
theorem sum_capacity_le (P V k : ℕ) :
    ∑ s : Slot P V k, s.capacity ≤ (k + 1) * (2 * V) := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _ : Fin (k + 1), 2 * V := by
      refine sum_le_sum fun j _ => ?_
      simp only [Slot.capacity, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    _ = _ := by simp

variable {ι : Type*} [Fintype ι]

/-- The participants whose charge `c` has `⌈log₂ c⌉ = j`. -/
@[expose] def bucket (charge : ι → ℕ) (j : ℕ) : Finset ι := {i | Nat.clog 2 (charge i) = j}

/-- Each bucket fits into its seats when the charges are positive and total at most `V`. -/
theorem card_bucket_le_seats {charge : ι → ℕ} {V : ℕ} (hpos : ∀ i, charge i ≠ 0)
    (hsum : ∑ i, charge i ≤ V) (j : ℕ) : #(bucket charge j) ≤ seats (Fintype.card ι) V j := by
  refine le_min (card_le_univ _) ((Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr ?_)
  calc
    _ = ∑ _ ∈ bucket charge j, 2 ^ j := by simp
    _ ≤ ∑ i ∈ bucket charge j, 2 * charge i := sum_le_sum fun i hi => by
      rw [← (mem_filter.mp hi).2]
      exact Nat.pow_clog_le_mul Nat.one_lt_two (hpos i)
    _ ≤ ∑ i, 2 * charge i := sum_le_sum_of_subset (subset_univ _)
    _ ≤ 2 * V := by simp only [Nat.two_mul, sum_add_distrib]; omega

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- A seating `f` of `n` seats by the members of `s`, with `⊤` marking an unused seat, is
*ordered* if it is monotone and seats exactly the members of `s`, each once. -/
structure OrderedSeats (s : Finset α) (f : Fin n → WithTop α) : Prop where
  monotone : Monotone f
  exists_eq_iff (x : α) : (∃ i, f i = x) ↔ x ∈ s
  injOn (i j : Fin n) : f i = f j → f i ≠ ⊤ → i = j

/-- A finite set with at most `n` members has exactly one ordered seating on `n` seats: its
members in increasing order, followed by unused seats. -/
theorem existsUnique_orderedSeats (s : Finset α) (hs : #s ≤ n) :
    ∃! f : Fin n → WithTop α, OrderedSeats s f := by
  let seq := s.orderEmbOfFin rfl
  let f (i : Fin n) : WithTop α := if hi : (i : ℕ) < #s then seq ⟨i, hi⟩ else ⊤
  have hf {i : Fin n} (hi : (i : ℕ) < #s) : f i = seq ⟨i, hi⟩ := by simp only [f, hi, ↓reduceDIte]
  have hf' {i : Fin n} (hi : ¬(i : ℕ) < #s) : f i = ⊤ := by simp only [f, hi, ↓reduceDIte]
  have good : OrderedSeats s f := by
    refine ⟨fun i j hij => ?_, fun x => ⟨?_, fun hx => ?_⟩, fun i j he hi => ?_⟩
    · by_cases h : (j : ℕ) < #s
      · rw [hf h, hf (lt_of_le_of_lt hij h), WithTop.coe_le_coe]
        exact seq.monotone hij
      · exact (hf' h).symm ▸ le_top
    · rintro ⟨i, he⟩
      by_cases hi : (i : ℕ) < #s
      · rw [hf hi, WithTop.coe_inj] at he
        exact he ▸ s.orderEmbOfFin_mem rfl _
      · exact absurd ((hf' hi).symm.trans he) WithTop.top_ne_coe
    · obtain ⟨j, hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨x, hx⟩
      refine ⟨Fin.castLE hs j, ?_⟩
      rw [hf j.isLt]
      exact congrArg (fun y : s => ((y : α) : WithTop α)) hj
    · have h₁ : (i : ℕ) < #s := by_contra fun h => hi (hf' h)
      have h₂ : (j : ℕ) < #s := by_contra fun h => hi (he.trans (hf' h))
      rw [hf h₁, hf h₂, WithTop.coe_inj] at he
      exact Fin.ext (Fin.mk.inj_iff.mp (seq.injective he))
  refine ⟨f, good, fun g hg => funext fun i => ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    -- Two ordered seatings agreeing before seat `i` cannot differ strictly at `i`: the
    -- smaller value is a member, which the other seating places before `i`.
    have aux (a b : Fin n → WithTop α) (ha : OrderedSeats s a) (hb : OrderedSeats s b)
        (prev : ∀ j, j < i → a j = b j) : ¬a i < b i := by
      intro h
      have hlast : a i ≠ ⊤ := (h.trans_le le_top).ne
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hlast
      obtain ⟨j, hj⟩ := (hb.exists_eq_iff x).mpr ((ha.exists_eq_iff x).mp ⟨i, hx.symm⟩)
      have hji : j < i := lt_of_not_ge fun hle => (hb.monotone hle).not_gt (hj.trans hx ▸ h)
      have eq : a i = a j := hx.symm.trans (hj.symm.trans (prev j hji).symm)
      exact hji.ne' (ha.injOn i j eq hlast)
    exact le_antisymm (le_of_not_gt (aux f g good hg fun j hj => (ih j hj).symm))
      (le_of_not_gt (aux g f hg good ih))

end Cslib.Packing
