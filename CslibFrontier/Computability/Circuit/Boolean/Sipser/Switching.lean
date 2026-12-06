/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-projection switching lemma for Sipser trees

This file develops a weighted block-projection switching lemma over `Fin r × Fin m` (`r` blocks of
size `m`) to collapse unbounded fan-in circuits of small depth while preserving alternating
read-once `AND`/`OR` trees (Sipser functions) [Sipser1983Borel], [Hastad1986], [Jukna2012].

## Block-projection distribution

For a neutral polarity `b₀ : Bool` (representing `true` for bottom `AND` gates and `false` for
bottom `OR` gates), a partial assignment `σ : PartialAssignment (Fin r × Fin m)` is *block-valid*
(`IsBlockValid b₀ σ`) when, in every block `i : Fin r`, at most one coordinate `k : Fin m` differs
from `some b₀`. Thus each block falls into one of three disjoint states:

* **All-neutral** (`IsAllNeutral b₀ σ i`): every `(i, j)` is `some b₀` (weight `Q`).
* **Dead at `k`**: `(i, k)` is `some (!b₀)` and every other `(i, j)` is `some b₀` (weight `Q`).
* **Alive at `k`** (`IsAliveBlock σ i`): `(i, k)` is `none` and every other `(i, j)` is `some b₀`
  (weight `1`).

The product weight of a block-valid restriction is `blockWeight Q σ = Q ^ (r - #σ.free)`, with
partition function `(m + m * Q + Q) ^ r` (`sum_blockWeight_blockValidFinset`). Crucially,
`IsBlockValid b₀` is upward-closed under `PartialAssignment.Extends` (`IsBlockValid.extends`), and
fixing any `s` free coordinates multiplies `blockWeight Q` by exactly `Q ^ s`. Consequently,
Razborov's encoding (`Cslib.Logic.PL.DNF.encode`, `Cslib.Logic.PL.DNF.decode_encode`)
[Razborov1995] transfers directly to give the block-projection switching bound
`Q ^ s * ∑_{bad} blockWeight Q σ ≤ (4 * k) ^ s * (m + m * Q + Q) ^ r`
(`pow_mul_sum_blockWeight_dnf_le`).

Combining the switching bound with elementary weight bounds against all-neutral blocks and dead
groups of `2 * Q * b` blocks yields the single-stage existence theorem `exists_blockValid_stage`
for programs over `Unbounded.signature`. Note that avoiding conditioned block restrictions requires
`4 * r ≤ m` per stage, which yields exponential circuit size lower bounds `2 ^ Ω_d(N ^ (1 / 2 ^ d))`
and the full strict AC⁰ depth hierarchy (whereas Håstad's conditioned `R_{q, B}^+` distribution
achieves exponent `1 / (c * d)` [Hastad1986]).

## Main definitions

* `Cslib.Circuits.Boolean.Sipser.IsBlockValid`, `IsAllNeutral`, `IsAliveBlock`: block states of a
  partial assignment on `Fin r × Fin m`.
* `Cslib.Circuits.Boolean.Sipser.blockValidFinset`, `blockWeight`: the finite support and integer
  product weights of the block-projection distribution.
* `Cslib.Circuits.Boolean.Sipser.liftBlock`: lift a restriction on `Fin r × Fin m` along an
  embedding `Fin r × Fin m ↪ Fin n` onto the free coordinates of an existing restriction.

## Main results

* `Cslib.Circuits.Boolean.Sipser.sum_blockWeight_blockValidFinset`: partition function identity.
* `Cslib.Circuits.Boolean.Sipser.pow_mul_sum_blockWeight_dnf_le`: block-projection switching lemma
  for `k`-DNFs.
* `Cslib.Circuits.Boolean.Sipser.exists_blockValid_stage`: single-stage collapse of a program layer
  while keeping every block non-neutral and preserving an alive block in every group.

## References

* [M. Sipser, *Borel sets and circuit complexity*][Sipser1983Borel]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [A. A. Razborov, *Bounded arithmetic and lower bounds in Boolean complexity*][Razborov1995]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean.Sipser

open Cslib.BitString Cslib.Circuits.Boolean.Unbounded Cslib.DecisionTree Cslib.Logic.PL Finset

/-! ### Block-valid partial assignments -/

/-- A partial assignment on `r` blocks of size `m` is *block-valid* for neutral polarity `b₀` if
in every block `i`, at most one coordinate `k` can differ from `some b₀`. -/
@[expose] def IsBlockValid {r m : ℕ} (b₀ : Bool)
    (σ : PartialAssignment (Fin r × Fin m)) : Prop :=
  ∀ i : Fin r, ∃ k : Fin m, ∀ j : Fin m, j ≠ k → σ (i, j) = some b₀

/-- Decidability of `IsBlockValid`. -/
instance {r m : ℕ} (b₀ : Bool) (σ : PartialAssignment (Fin r × Fin m)) :
    Decidable (IsBlockValid b₀ σ) :=
  inferInstanceAs (Decidable (∀ i : Fin r, ∃ k : Fin m, ∀ j : Fin m, j ≠ k → σ (i, j) = some b₀))

/-- Block `i` is *all-neutral* under `σ` when every coordinate in block `i` is fixed to `b₀`. -/
@[expose] def IsAllNeutral {r m : ℕ} (b₀ : Bool)
    (σ : PartialAssignment (Fin r × Fin m)) (i : Fin r) : Prop :=
  ∀ j : Fin m, σ (i, j) = some b₀

/-- Decidability of `IsAllNeutral`. -/
instance {r m : ℕ} (b₀ : Bool) (σ : PartialAssignment (Fin r × Fin m)) (i : Fin r) :
    Decidable (IsAllNeutral b₀ σ i) :=
  inferInstanceAs (Decidable (∀ j : Fin m, σ (i, j) = some b₀))

/-- Block `i` is *alive* under `σ` when it contains at least one free coordinate. -/
@[expose] def IsAliveBlock {r m : ℕ}
    (σ : PartialAssignment (Fin r × Fin m)) (i : Fin r) : Prop :=
  ∃ j : Fin m, σ (i, j) = none

/-- Decidability of `IsAliveBlock`. -/
instance {r m : ℕ} (σ : PartialAssignment (Fin r × Fin m)) (i : Fin r) :
    Decidable (IsAliveBlock σ i) :=
  inferInstanceAs (Decidable (∃ j : Fin m, σ (i, j) = none))

/-- The finite set of all block-valid partial assignments on `Fin r × Fin m`. -/
@[expose] def blockValidFinset (b₀ : Bool) (r m : ℕ) :
    Finset (PartialAssignment (Fin r × Fin m)) :=
  univ.filter (IsBlockValid b₀)

/-- The integer product weight `Q ^ (r - #σ.free)` of a block-valid partial assignment: alive
blocks carry weight `1` and non-alive blocks carry weight `Q`. -/
@[expose] def blockWeight {r m : ℕ} (Q : ℕ)
    (σ : PartialAssignment (Fin r × Fin m)) : ℕ :=
  Q ^ (r - #σ.free)

/-- Membership in `blockValidFinset` characterizes `IsBlockValid`. -/
@[simp] theorem mem_blockValidFinset {r m : ℕ} {b₀ : Bool}
    {σ : PartialAssignment (Fin r × Fin m)} :
    σ ∈ blockValidFinset b₀ r m ↔ IsBlockValid b₀ σ := by
  simp only [blockValidFinset, mem_filter, mem_univ, true_and]

/-- Every extension of a block-valid partial assignment remains block-valid. -/
theorem IsBlockValid.extends {r m : ℕ} {b₀ : Bool}
    {σ θ : PartialAssignment (Fin r × Fin m)}
    (hσ : IsBlockValid b₀ σ) (hext : θ.Extends σ) :
    IsBlockValid b₀ θ := fun i => by
  obtain ⟨k, hk⟩ := hσ i
  exact ⟨k, fun j hj => hext (i, j) b₀ (hk j hj)⟩

/-- A block-valid partial assignment has at most one free coordinate per block. -/
theorem IsBlockValid.unique_free {r m : ℕ} {b₀ : Bool}
    {σ : PartialAssignment (Fin r × Fin m)} (hσ : IsBlockValid b₀ σ)
    {i : Fin r} {j₁ j₂ : Fin m} (h₁ : σ (i, j₁) = none) (h₂ : σ (i, j₂) = none) :
    j₁ = j₂ := by
  obtain ⟨k, hk⟩ := hσ i
  have hj₁ : j₁ = k := by
    by_contra hne
    have hcontra := hk j₁ hne
    rw [h₁] at hcontra
    cases hcontra
  have hj₂ : j₂ = k := by
    by_contra hne
    have hcontra := hk j₂ hne
    rw [h₂] at hcontra
    cases hcontra
  exact hj₁.trans hj₂.symm

/-- The number of free coordinates of a block-valid partial assignment equals the number of alive
blocks. -/
private theorem IsBlockValid.card_free_eq_card_alive {r m : ℕ} {b₀ : Bool}
    {σ : PartialAssignment (Fin r × Fin m)} (hσ : IsBlockValid b₀ σ) :
    #σ.free = #(univ.filter (IsAliveBlock σ)) := by
  refine card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ hfst => ?_)
    (fun i hi => ?_)
  · exact mem_filter.2 ⟨mem_univ p.1, p.2, PartialAssignment.mem_free.1 hp⟩
  · have h₁ : σ (p₁.1, p₁.2) = none := PartialAssignment.mem_free.1 hp₁
    have h₂ : σ (p₁.1, p₂.2) = none := hfst ▸ PartialAssignment.mem_free.1 hp₂
    exact Prod.ext hfst (hσ.unique_free h₁ h₂)
  · obtain ⟨j, hj⟩ := (mem_filter.1 hi).2
    exact ⟨(i, j), PartialAssignment.mem_free.2 hj, rfl⟩

/-- A block-valid partial assignment leaves at most `r` coordinates free. -/
theorem IsBlockValid.card_free_le {r m : ℕ} {b₀ : Bool}
    {σ : PartialAssignment (Fin r × Fin m)} (hσ : IsBlockValid b₀ σ) :
    #σ.free ≤ r := by
  rw [hσ.card_free_eq_card_alive]
  exact (card_filter_le _ _).trans (by simp only [card_univ, Fintype.card_fin, le_refl])

/-- An alive block of a block-valid partial assignment has a unique free coordinate, with every
other coordinate fixed to `b₀`. -/
theorem IsBlockValid.exists_unique_free_of_alive {r m : ℕ} {b₀ : Bool}
    {σ : PartialAssignment (Fin r × Fin m)} (hσ : IsBlockValid b₀ σ)
    {i : Fin r} (halive : IsAliveBlock σ i) :
    ∃ k : Fin m, σ (i, k) = none ∧ ∀ j : Fin m, j ≠ k → σ (i, j) = some b₀ := by
  obtain ⟨k, hk⟩ := hσ i
  obtain ⟨j₀, hj₀⟩ := halive
  have hjk : j₀ = k := by
    by_contra hne
    have hcontra := hk j₀ hne
    rw [hj₀] at hcontra
    cases hcontra
  exact ⟨k, hjk ▸ hj₀, hk⟩

/-- A block of a block-valid partial assignment that is neither all-neutral nor alive has a unique
coordinate fixed to `!b₀`, with every other coordinate fixed to `b₀`. -/
theorem IsBlockValid.eq_some_not_of_not_allNeutral_not_alive {r m : ℕ} {b₀ : Bool}
    {σ : PartialAssignment (Fin r × Fin m)} (hσ : IsBlockValid b₀ σ)
    {i : Fin r} (hneut : ¬ IsAllNeutral b₀ σ i) (halive : ¬ IsAliveBlock σ i) :
    ∃ k : Fin m, σ (i, k) = some (!b₀) ∧ ∀ j : Fin m, j ≠ k → σ (i, j) = some b₀ := by
  obtain ⟨k, hk⟩ := hσ i
  refine ⟨k, ?_, hk⟩
  cases hval : σ (i, k) with
  | none => exact absurd ⟨k, hval⟩ halive
  | some c =>
    by_cases hc : c = b₀
    · subst hc
      exfalso
      apply hneut
      intro j
      by_cases hjk : j = k
      · exact hjk ▸ hval
      · exact hk j hjk
    · have hcb : c = !b₀ := by cases b₀ <;> cases c <;> first | rfl | exact absurd rfl hc
      rw [hcb]

/-! ### Single-block decomposition and product weight sums -/

/-- Single-block validity: at most one coordinate differs from `some b₀`. -/
private def SingleValid {m : ℕ} (b₀ : Bool) (τ : PartialAssignment (Fin m)) : Prop :=
  ∃ k : Fin m, ∀ j : Fin m, j ≠ k → τ j = some b₀

private instance {m : ℕ} (b₀ : Bool) (τ : PartialAssignment (Fin m)) :
    Decidable (SingleValid b₀ τ) :=
  inferInstanceAs (Decidable (∃ k : Fin m, ∀ j : Fin m, j ≠ k → τ j = some b₀))

private def singleValidFinset (b₀ : Bool) (m : ℕ) : Finset (PartialAssignment (Fin m)) :=
  univ.filter (SingleValid b₀)

private def singleWeight {m : ℕ} (Q : ℕ) (τ : PartialAssignment (Fin m)) : ℕ :=
  if ∃ j : Fin m, τ j = none then 1 else Q

private def singleNeutral {m : ℕ} (b₀ : Bool) : PartialAssignment (Fin m) :=
  fun _ => some b₀

private def singleDead {m : ℕ} (b₀ : Bool) (k : Fin m) : PartialAssignment (Fin m) :=
  Function.update (singleNeutral b₀) k (some (!b₀))

private def singleAlive {m : ℕ} (b₀ : Bool) (k : Fin m) : PartialAssignment (Fin m) :=
  Function.update (singleNeutral b₀) k none

private theorem singleDead_injective {m : ℕ} (b₀ : Bool) :
    Function.Injective (singleDead (m := m) b₀) := by
  intro k₁ k₂ h
  by_contra hne
  have hcontra := congrFun h k₁
  simp only [singleDead, singleNeutral, Function.update_self, Function.update_of_ne hne] at hcontra
  cases b₀ <;> cases hcontra

private theorem singleAlive_injective {m : ℕ} (b₀ : Bool) :
    Function.Injective (singleAlive (m := m) b₀) := by
  intro k₁ k₂ h
  by_contra hne
  have hcontra := congrFun h k₁
  simp only [singleAlive, singleNeutral, Function.update_self, Function.update_of_ne hne] at hcontra
  cases hcontra

private theorem singleValidFinset_not_alive_eq {m : ℕ} (b₀ : Bool) (hm : 1 ≤ m) :
    (singleValidFinset b₀ m).filter (fun τ => ¬ ∃ j : Fin m, τ j = none) =
      insert (singleNeutral b₀) (univ.image (singleDead b₀)) := by
  ext τ
  simp only [singleValidFinset, mem_filter, mem_univ, true_and, mem_insert, mem_image]
  constructor
  · rintro ⟨⟨k, hk⟩, hno⟩
    cases hτk : τ k with
    | none => exact absurd ⟨k, hτk⟩ hno
    | some c =>
      by_cases hc : c = b₀
      · left
        funext j
        by_cases hjk : j = k
        · exact hjk ▸ hτk.trans (congrArg some hc)
        · exact hk j hjk
      · right
        refine ⟨k, ?_⟩
        funext j
        by_cases hjk : j = k
        · subst hjk
          simp only [singleDead, Function.update_self, hτk]
          have hcb : (!b₀) = c := by cases b₀ <;> cases c <;> first | rfl | exact absurd rfl hc
          exact congrArg some hcb
        · simp only [singleDead, singleNeutral, Function.update_of_ne hjk, hk j hjk]
  · rintro (rfl | ⟨k, rfl⟩)
    · refine ⟨⟨⟨0, hm⟩, fun _ _ => rfl⟩, fun ⟨j, hj⟩ => ?_⟩
      cases hj
    · refine ⟨⟨k, fun j hj => by simp only [singleDead, singleNeutral, Function.update_of_ne hj]⟩,
        fun ⟨j, hj⟩ => ?_⟩
      by_cases hjk : j = k
      · subst hjk
        simp only [singleDead, Function.update_self] at hj
        cases hj
      · simp only [singleDead, singleNeutral, Function.update_of_ne hjk] at hj
        cases hj

private theorem singleValidFinset_alive_eq {m : ℕ} (b₀ : Bool) :
    (singleValidFinset b₀ m).filter (fun τ => ∃ j : Fin m, τ j = none) =
      univ.image (singleAlive b₀) := by
  ext τ
  simp only [singleValidFinset, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨⟨k, hk⟩, ⟨j₀, hj₀⟩⟩
    have hjk : j₀ = k := by
      by_contra hne
      have hcontra := hk j₀ hne
      rw [hj₀] at hcontra
      cases hcontra
    refine ⟨k, ?_⟩
    funext j
    by_cases h : j = k
    · subst h
      simp only [singleAlive, Function.update_self, ← hjk, hj₀]
    · simp only [singleAlive, singleNeutral, Function.update_of_ne h, hk j h]
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k, fun j hj => by simp only [singleAlive, singleNeutral, Function.update_of_ne hj]⟩,
      ⟨k, by simp only [singleAlive, Function.update_self]⟩⟩

private theorem sum_singleWeight_not_alive {m Q : ℕ} (b₀ : Bool) (hm : 1 ≤ m) :
    ∑ τ ∈ (singleValidFinset b₀ m).filter (fun τ => ¬ ∃ j : Fin m, τ j = none),
        singleWeight Q τ = (m + 1) * Q := by
  have hsum : ∑ τ ∈ (singleValidFinset b₀ m).filter (fun τ => ¬ ∃ j : Fin m, τ j = none),
      singleWeight Q τ =
      ∑ _τ ∈ (singleValidFinset b₀ m).filter (fun τ => ¬ ∃ j : Fin m, τ j = none), Q := by
    refine sum_congr rfl fun τ hτ => ?_
    simp only [singleWeight, (mem_filter.1 hτ).2, ↓reduceIte]
  rw [hsum, sum_const, smul_eq_mul, singleValidFinset_not_alive_eq b₀ hm]
  have hnotmem : singleNeutral b₀ ∉ univ.image (singleDead (m := m) b₀) := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    intro k hk
    have hcontra := congrFun hk k
    simp only [singleDead, singleNeutral, Function.update_self] at hcontra
    cases b₀ <;> cases hcontra
  rw [card_insert_of_notMem hnotmem, card_image_of_injective _ (singleDead_injective b₀),
    card_univ, Fintype.card_fin]

private theorem sum_singleWeight_alive {m Q : ℕ} (b₀ : Bool) :
    ∑ τ ∈ (singleValidFinset b₀ m).filter (fun τ => ∃ j : Fin m, τ j = none),
        singleWeight Q τ = m := by
  have hsum : ∑ τ ∈ (singleValidFinset b₀ m).filter (fun τ => ∃ j : Fin m, τ j = none),
      singleWeight Q τ =
      ∑ _τ ∈ (singleValidFinset b₀ m).filter (fun τ => ∃ j : Fin m, τ j = none), 1 := by
    refine sum_congr rfl fun τ hτ => ?_
    simp only [singleWeight, (mem_filter.1 hτ).2, ↓reduceIte]
  rw [hsum, sum_const, smul_eq_mul, mul_one, singleValidFinset_alive_eq b₀,
    card_image_of_injective _ (singleAlive_injective b₀), card_univ, Fintype.card_fin]

private theorem sum_singleWeight {m Q : ℕ} (b₀ : Bool) (hm : 1 ≤ m) :
    ∑ τ ∈ singleValidFinset b₀ m, singleWeight Q τ = m + m * Q + Q := by
  rw [← sum_filter_add_sum_filter_not (singleValidFinset b₀ m) (fun τ => ∃ j : Fin m, τ j = none),
    sum_singleWeight_alive b₀, sum_singleWeight_not_alive b₀ hm]
  ring

private theorem blockWeight_eq_prod_singleWeight {r m Q : ℕ} {b₀ : Bool}
    {σ : PartialAssignment (Fin r × Fin m)} (hσ : IsBlockValid b₀ σ) :
    blockWeight Q σ = ∏ i : Fin r, singleWeight Q (fun j => σ (i, j)) := by
  rw [blockWeight, hσ.card_free_eq_card_alive]
  set A : Finset (Fin r) := univ.filter (IsAliveBlock σ)
  have hprod : ∏ i : Fin r, singleWeight Q (fun j => σ (i, j)) =
      ∏ i : Fin r, if i ∈ A then 1 else Q := by
    refine prod_congr rfl fun i _ => ?_
    simp only [singleWeight, A, mem_filter, mem_univ, true_and, IsAliveBlock]
  rw [hprod, prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  have hcard : #{i ∈ (univ : Finset (Fin r)) | i ∉ A} + #A = r := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) (· ∈ A)
    have hA : {i ∈ (univ : Finset (Fin r)) | i ∈ A} = A := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
    rw [hA, card_univ, Fintype.card_fin] at h
    omega
  omega

/-- Subadditivity of `ℕ`-valued finset sums over unions. -/
private theorem sum_union_le_add {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

/-- Subadditivity of `ℕ`-valued finset sums over `biUnion`. -/
private theorem sum_biUnion_le_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [biUnion_empty, sum_empty, le_refl]
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_add _ _ _).trans (Nat.add_le_add_left ih _)

/-- Uniform union-bound wrapper for scaled `ℕ`-valued finset sums over an existential filter. -/
private theorem mul_sum_filter_exists_le {α ι : Type*} [Fintype ι]
    (s : Finset α) (P : ι → α → Prop) [DecidablePred fun x => ∃ a, P a x]
    [∀ a, DecidablePred (P a)] (w : α → ℕ) (C B : ℕ)
    (hper : ∀ a : ι, C * ∑ x ∈ s.filter (P a), w x ≤ B) :
    C * ∑ x ∈ s.filter (fun x => ∃ a, P a x), w x ≤ Fintype.card ι * B := by
  classical
  have hsub : s.filter (fun x => ∃ a, P a x) ⊆ univ.biUnion (fun a => s.filter (P a)) := by
    intro x hx
    obtain ⟨hxs, a, ha⟩ := mem_filter.1 hx
    exact mem_biUnion.2 ⟨a, mem_univ a, mem_filter.2 ⟨hxs, ha⟩⟩
  calc C * ∑ x ∈ s.filter (fun x => ∃ a, P a x), w x
      ≤ C * ∑ x ∈ univ.biUnion (fun a => s.filter (P a)), w x :=
        Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub)
    _ ≤ C * ∑ a : ι, ∑ x ∈ s.filter (P a), w x :=
        Nat.mul_le_mul_left _ (sum_biUnion_le_sum _ _ _)
    _ = ∑ a : ι, C * ∑ x ∈ s.filter (P a), w x := mul_sum _ _ _
    _ ≤ ∑ _a : ι, B := sum_le_sum fun a _ => hper a
    _ = Fintype.card ι * B := by rw [sum_const, card_univ, smul_eq_mul]

/-- Product-sum identity for `blockWeight` over coordinatewise block subsets `P i`. -/
private theorem sum_blockWeight_pi {r m Q : ℕ} {b₀ : Bool}
    (P : Fin r → Finset (PartialAssignment (Fin m)))
    (hP : ∀ i, P i ⊆ singleValidFinset b₀ m) :
    ∑ σ ∈ (blockValidFinset b₀ r m).filter (fun σ => ∀ i, (fun j => σ (i, j)) ∈ P i),
        blockWeight Q σ =
      ∏ i : Fin r, ∑ τ ∈ P i, singleWeight Q τ := by
  have hcoe : ∏ i : Fin r, ∑ τ ∈ P i, singleWeight Q τ =
      ∏ i : Fin r, ∑ τ : P i, singleWeight Q τ.val :=
    prod_congr rfl fun i _ => (sum_coe_sort (P i) (singleWeight Q)).symm
  rw [hcoe, Fintype.prod_sum]
  refine sum_bij (fun σ hσ => fun i => ⟨fun j => σ (i, j), (mem_filter.1 hσ).2 i⟩)
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro σ₁ _ σ₂ _ heq
    funext ⟨i, j⟩
    exact congrFun (congrArg Subtype.val (congrFun heq i)) j
  · intro f _
    refine ⟨fun p => (f p.1).val p.2, mem_filter.2 ⟨mem_blockValidFinset.2 fun i => ?_,
        fun i => ?_⟩,
      ?_⟩
    · exact (mem_filter.1 (hP i (f i).property)).2
    · exact (f i).property
    · funext i
      rfl
  · intro σ hσ
    exact blockWeight_eq_prod_singleWeight (mem_blockValidFinset.1 (mem_filter.1 hσ).1)

/-- **Partition function of the block-projection distribution**: the total weight of all
block-valid partial assignments on `Fin r × Fin m` is `(m + m * Q + Q) ^ r`. -/
theorem sum_blockWeight_blockValidFinset {r m Q : ℕ} (b₀ : Bool) (hm : 1 ≤ m) :
    ∑ σ ∈ blockValidFinset b₀ r m, blockWeight Q σ = (m + m * Q + Q) ^ r := by
  have hfilt : (blockValidFinset b₀ r m).filter
      (fun σ => ∀ i : Fin r, (fun j => σ (i, j)) ∈ singleValidFinset b₀ m) =
      blockValidFinset b₀ r m := by
    ext σ
    simp only [mem_filter, mem_blockValidFinset, singleValidFinset, mem_univ, true_and,
      IsBlockValid, SingleValid, and_self]
  rw [← hfilt, sum_blockWeight_pi _ (fun _ => Subset.rfl)]
  simp only [sum_singleWeight b₀ hm, prod_const, card_univ, Fintype.card_fin]

/-- Exact weight of the event that a fixed block `i₀` is all-neutral. -/
private theorem sum_blockWeight_allNeutral_eq {r m Q : ℕ} (b₀ : Bool) (hm : 1 ≤ m) (i₀ : Fin r) :
    (m + m * Q + Q) *
        ∑ σ ∈ (blockValidFinset b₀ r m).filter (fun σ => IsAllNeutral b₀ σ i₀),
          blockWeight Q σ =
      Q * (m + m * Q + Q) ^ r := by
  let P : Fin r → Finset (PartialAssignment (Fin m)) :=
    fun i => if i = i₀ then {singleNeutral b₀} else singleValidFinset b₀ m
  have hPsub : ∀ i, P i ⊆ singleValidFinset b₀ m := fun i => by
    dsimp only [P]
    split_ifs
    · intro τ hτ
      rw [mem_singleton.1 hτ]
      exact mem_filter.2 ⟨mem_univ _, ⟨0, hm⟩, fun _ _ => rfl⟩
    · exact Subset.rfl
  have hBeq : (blockValidFinset b₀ r m).filter (fun σ => IsAllNeutral b₀ σ i₀) =
      (blockValidFinset b₀ r m).filter (fun σ => ∀ i, (fun j => σ (i, j)) ∈ P i) := by
    ext σ
    simp only [mem_filter, mem_blockValidFinset]
    refine and_congr_right fun hval => ⟨fun hneut i => ?_, fun hall j => ?_⟩
    · dsimp only [P]
      split_ifs with hi
      · subst hi
        exact mem_singleton.2 (funext hneut)
      · exact mem_filter.2 ⟨mem_univ _, hval i⟩
    · have hi₀ := hall i₀
      simp only [P, ↓reduceIte, mem_singleton] at hi₀
      exact congrFun hi₀ j
  rw [hBeq, sum_blockWeight_pi P hPsub, ← mul_prod_erase univ _ (mem_univ i₀)]
  have hi₀_term : ∑ τ ∈ P i₀, singleWeight Q τ = Q := by
    simp only [P, ↓reduceIte, sum_singleton, singleWeight, singleNeutral,
      Option.some_ne_none, exists_false, ↓reduceIte]
  have herase : ∏ i ∈ univ.erase i₀, ∑ τ ∈ P i, singleWeight Q τ =
      (m + m * Q + Q) ^ (r - 1) := by
    have hcongr : ∏ i ∈ univ.erase i₀, ∑ τ ∈ P i, singleWeight Q τ =
        ∏ _i ∈ univ.erase i₀, (m + m * Q + Q) := by
      refine prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (mem_erase.1 hi).1
      simp only [P, hne, ↓reduceIte, sum_singleWeight b₀ hm]
    rw [hcongr, prod_const, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
  rw [hi₀_term, herase]
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (Fin.pos i₀).ne'
  have hpow : (m + m * Q + Q) * (m + m * Q + Q) ^ (r - 1) = (m + m * Q + Q) ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr1]
  calc (m + m * Q + Q) * (Q * (m + m * Q + Q) ^ (r - 1))
      = Q * ((m + m * Q + Q) * (m + m * Q + Q) ^ (r - 1)) := by ring
    _ = Q * (m + m * Q + Q) ^ r := by rw [hpow]

/-- Weight bound for the bad event that some block is all-neutral. -/
private theorem sum_blockWeight_exists_allNeutral_le {r m Q : ℕ} (b₀ : Bool) (hm : 1 ≤ m) :
    (m + m * Q + Q) *
        ∑ σ ∈ (blockValidFinset b₀ r m).filter (fun σ => ∃ i : Fin r, IsAllNeutral b₀ σ i),
          blockWeight Q σ ≤
      r * Q * (m + m * Q + Q) ^ r := by
  have h := mul_sum_filter_exists_le (blockValidFinset b₀ r m)
    (fun i σ => IsAllNeutral b₀ σ i) (blockWeight Q) (m + m * Q + Q)
    (Q * (m + m * Q + Q) ^ r) fun i => (sum_blockWeight_allNeutral_eq b₀ hm i).le
  simpa only [Fintype.card_fin, mul_assoc] using h

/-- Exact weight of the event that a fixed group `S` of `g` blocks has no alive block. -/
private theorem sum_blockWeight_dead_group_eq {r m Q g : ℕ} (b₀ : Bool) (hm : 1 ≤ m)
    {S : Finset (Fin r)} (hS : #S = g) :
    (m + m * Q + Q) ^ g *
        ∑ σ ∈ (blockValidFinset b₀ r m).filter (fun σ => ∀ i ∈ S, ¬ IsAliveBlock σ i),
          blockWeight Q σ =
      ((m + 1) * Q) ^ g * (m + m * Q + Q) ^ r := by
  let P : Fin r → Finset (PartialAssignment (Fin m)) := fun i =>
    if i ∈ S then (singleValidFinset b₀ m).filter (fun τ => ¬ ∃ j : Fin m, τ j = none)
    else singleValidFinset b₀ m
  have hPsub : ∀ i, P i ⊆ singleValidFinset b₀ m := fun i => by
    dsimp only [P]
    split_ifs
    · exact filter_subset _ _
    · exact Subset.rfl
  have hBeq : (blockValidFinset b₀ r m).filter (fun σ => ∀ i ∈ S, ¬ IsAliveBlock σ i) =
      (blockValidFinset b₀ r m).filter (fun σ => ∀ i, (fun j => σ (i, j)) ∈ P i) := by
    ext σ
    simp only [mem_filter, mem_blockValidFinset]
    refine and_congr_right fun hval => ⟨fun hdead i => ?_, fun hall i hi => ?_⟩
    · dsimp only [P]
      split_ifs with hi
      · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hval i⟩, hdead i hi⟩
      · exact mem_filter.2 ⟨mem_univ _, hval i⟩
    · have hmem := hall i
      simp only [P, hi, ↓reduceIte, mem_filter] at hmem
      exact hmem.2
  rw [hBeq, sum_blockWeight_pi P hPsub]
  have hcongr : ∏ i : Fin r, ∑ τ ∈ P i, singleWeight Q τ =
      ∏ i : Fin r, if i ∈ S then (m + 1) * Q else (m + m * Q + Q) := by
    refine prod_congr rfl fun i _ => ?_
    dsimp only [P]
    split_ifs
    · exact sum_singleWeight_not_alive b₀ hm
    · exact sum_singleWeight b₀ hm
  rw [hcongr, prod_ite, prod_const, prod_const]
  have hcard1 : #{i ∈ (univ : Finset (Fin r)) | i ∈ S} = g := by
    have h : {i ∈ (univ : Finset (Fin r)) | i ∈ S} = S := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
    rw [h, hS]
  have hcard2 : #{i ∈ (univ : Finset (Fin r)) | i ∉ S} = r - g := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) (· ∈ S)
    rw [hcard1, card_univ, Fintype.card_fin] at h
    omega
  rw [hcard1, hcard2]
  have hgr : g ≤ r := by
    rw [← hS]
    exact (card_le_univ S).trans (by simp only [Fintype.card_fin, le_refl])
  have hpow : (m + m * Q + Q) ^ g * (m + m * Q + Q) ^ (r - g) = (m + m * Q + Q) ^ r := by
    rw [← pow_add, Nat.add_sub_of_le hgr]
  calc (m + m * Q + Q) ^ g * (((m + 1) * Q) ^ g * (m + m * Q + Q) ^ (r - g))
      = ((m + 1) * Q) ^ g * ((m + m * Q + Q) ^ g * (m + m * Q + Q) ^ (r - g)) := by ring
    _ = ((m + 1) * Q) ^ g * (m + m * Q + Q) ^ r := by rw [hpow]

/-- Weight bound for the bad event that some group `G a` of size `g` has no alive block. -/
private theorem sum_blockWeight_exists_dead_group_le {r m Q R g : ℕ} (b₀ : Bool) (hm : 1 ≤ m)
    {G : Fin R → Finset (Fin r)} (hG : ∀ a, #(G a) = g) :
    (m + m * Q + Q) ^ g *
        ∑ σ ∈ (blockValidFinset b₀ r m).filter
            (fun σ => ∃ a : Fin R, ∀ i ∈ G a, ¬ IsAliveBlock σ i),
          blockWeight Q σ ≤
      R * ((m + 1) * Q) ^ g * (m + m * Q + Q) ^ r := by
  have h := mul_sum_filter_exists_le (blockValidFinset b₀ r m)
    (fun a σ => ∀ i ∈ G a, ¬ IsAliveBlock σ i) (blockWeight Q) ((m + m * Q + Q) ^ g)
    (((m + 1) * Q) ^ g * (m + m * Q + Q) ^ r)
    fun a => (sum_blockWeight_dead_group_eq b₀ hm (hG a)).le
  simpa only [Fintype.card_fin, mul_assoc] using h

/-- Elementary binomial inequality: for `1 ≤ m` and `1 ≤ Q`, raising `(m + 1) * Q` divided by
`m + m * Q + Q` to the `2 * Q * b`-th power decays by at least `2 ^ (-b)`. -/
private theorem two_pow_mul_pow_le_pow {m Q : ℕ} (hm : 1 ≤ m) (hQ : 1 ≤ Q) (b : ℕ) :
    2 ^ b * ((m + 1) * Q) ^ (2 * Q * b) ≤ (m + m * Q + Q) ^ (2 * Q * b) := by
  have hbase : 2 * ((m + 1) * Q) ^ (2 * Q) ≤ (m + m * Q + Q) ^ (2 * Q) := by
    set A := (m + 1) * Q
    set B := m
    set N := 2 * Q
    have hAB : m + m * Q + Q = A + B := by
      dsimp only [A, B]
      ring
    rw [hAB, add_pow]
    have hN : 1 ≤ N := by omega
    have hmem1 : N - 1 ∈ range (N + 1) := mem_range.2 (by omega)
    have hmem2 : N ∈ range (N + 1) := mem_range.2 (by omega)
    have hne : N - 1 ≠ N := by omega
    have hsum := add_le_sum (f := fun i => A ^ i * B ^ (N - i) * N.choose i)
      (fun _ _ => Nat.zero_le _) hmem1 hmem2 hne
    have hsub : N - (N - 1) = 1 := by omega
    have hchoose : N.choose (N - 1) = N := by
      have := Nat.choose_symm (n := N) (k := 1) hN
      rw [Nat.choose_one_right] at this
      exact this
    have hterm1 : A ^ N ≤ A ^ (N - 1) * B ^ (N - (N - 1)) * N.choose (N - 1) := by
      rw [hsub, pow_one, hchoose]
      have hA_le : A ≤ B * N := by
        dsimp only [A, B, N]
        have : m + 1 ≤ 2 * m := by omega
        calc (m + 1) * Q ≤ (2 * m) * Q := Nat.mul_le_mul_right Q this
          _ = m * (2 * Q) := by ring
      calc A ^ N = A ^ (N - 1) * A := by rw [← pow_succ, Nat.sub_add_cancel hN]
        _ ≤ A ^ (N - 1) * (B * N) := Nat.mul_le_mul_left _ hA_le
        _ = A ^ (N - 1) * B * N := by ring
    have hterm2 : A ^ N = A ^ N * B ^ (N - N) * N.choose N := by
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self]
    calc 2 * A ^ N = A ^ N + A ^ N := by ring
      _ ≤ A ^ (N - 1) * B ^ (N - (N - 1)) * N.choose (N - 1) +
            A ^ N * B ^ (N - N) * N.choose N := Nat.add_le_add hterm1 hterm2.le
      _ ≤ ∑ i ∈ range (N + 1), A ^ i * B ^ (N - i) * N.choose i := hsum
  calc 2 ^ b * ((m + 1) * Q) ^ (2 * Q * b)
      = 2 ^ b * (((m + 1) * Q) ^ (2 * Q)) ^ b := by rw [pow_mul]
    _ = (2 * ((m + 1) * Q) ^ (2 * Q)) ^ b := (mul_pow _ _ _).symm
    _ ≤ ((m + m * Q + Q) ^ (2 * Q)) ^ b := Nat.pow_le_pow_left hbase b
    _ = (m + m * Q + Q) ^ (2 * Q * b) := by rw [← pow_mul]

/-! ### Lifting block restrictions along an embedding -/

/-- Lift a partial assignment `σ` on `Fin r × Fin m` along `emb : Fin r × Fin m ↪ Fin n` onto the
free coordinates of an existing partial assignment `ρ`. -/
@[expose] noncomputable def liftBlock {n r m : ℕ} (ρ : PartialAssignment (Fin n))
    (emb : Fin r × Fin m ↪ Fin n) (σ : PartialAssignment (Fin r × Fin m)) :
    PartialAssignment (Fin n) :=
  Function.extend emb σ ρ

/-- On an embedded coordinate `emb ij`, `liftBlock ρ emb σ` evaluates to `σ ij`. -/
@[simp] theorem liftBlock_apply_emb {n r m : ℕ} (ρ : PartialAssignment (Fin n))
    (emb : Fin r × Fin m ↪ Fin n) (σ : PartialAssignment (Fin r × Fin m))
    (ij : Fin r × Fin m) :
    liftBlock ρ emb σ (emb ij) = σ ij :=
  emb.injective.extend_apply σ ρ ij

/-- Outside the range of `emb`, `liftBlock ρ emb σ` agrees with `ρ`. -/
theorem liftBlock_apply_notMem {n r m : ℕ} (ρ : PartialAssignment (Fin n))
    (emb : Fin r × Fin m ↪ Fin n) (σ : PartialAssignment (Fin r × Fin m))
    {i : Fin n} (hi : ∀ ij, emb ij ≠ i) :
    liftBlock ρ emb σ i = ρ i :=
  Function.extend_apply' σ ρ i (not_exists.2 hi)

/-- Whenever every embedded coordinate is free in `ρ`, `liftBlock ρ emb σ` extends `ρ`. -/
theorem extends_liftBlock {n r m : ℕ} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} (hsub : ∀ ij, emb ij ∈ ρ.free)
    (σ : PartialAssignment (Fin r × Fin m)) :
    (liftBlock ρ emb σ).Extends ρ := by
  intro i b hi
  by_cases h : ∃ ij, emb ij = i
  · obtain ⟨ij, rfl⟩ := h
    have hfree := PartialAssignment.mem_free.1 (hsub ij)
    rw [hfree] at hi
    cases hi
  · rw [liftBlock_apply_notMem ρ emb σ (not_exists.1 h), hi]

/-- When `emb` surjects onto `ρ.free`, the free coordinates of `liftBlock ρ emb σ` are exactly the
image of `σ.free` under `emb`. -/
theorem free_liftBlock {n r m : ℕ} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} (hfree : ρ.free = univ.image emb)
    (σ : PartialAssignment (Fin r × Fin m)) :
    (liftBlock ρ emb σ).free = σ.free.image emb := by
  ext i
  simp only [PartialAssignment.mem_free, mem_image]
  constructor
  · intro hi
    by_cases h : ∃ ij, emb ij = i
    · obtain ⟨ij, rfl⟩ := h
      rw [liftBlock_apply_emb] at hi
      exact ⟨ij, hi, rfl⟩
    · rw [liftBlock_apply_notMem ρ emb σ (not_exists.1 h)] at hi
      have himem : i ∈ univ.image emb := hfree ▸ PartialAssignment.mem_free.2 hi
      obtain ⟨ij, -, hij⟩ := mem_image.1 himem
      exact absurd ⟨ij, hij⟩ h
  · rintro ⟨ij, hij, rfl⟩
    rw [liftBlock_apply_emb, hij]

/-- Filling `liftBlock ρ emb σ` with `y` agrees at `emb ij` with filling `σ` with `y ∘ emb`. -/
private theorem fill_liftBlock_apply_emb {n r m : ℕ} (ρ : PartialAssignment (Fin n))
    (emb : Fin r × Fin m ↪ Fin n) (σ : PartialAssignment (Fin r × Fin m))
    (y : BitString n) (ij : Fin r × Fin m) :
    (liftBlock ρ emb σ).fill y (emb ij) = σ.fill (y ∘ emb) ij := by
  cases hσ : σ ij with
  | none =>
    rw [PartialAssignment.fill_of_eq_none (by rw [liftBlock_apply_emb, hσ]),
      PartialAssignment.fill_of_eq_none hσ, Function.comp_apply]
  | some c =>
    rw [PartialAssignment.fill_of_eq_some (by rw [liftBlock_apply_emb, hσ]),
      PartialAssignment.fill_of_eq_some hσ]

/-- Pull back a literal on `Fin n` along `emb : Fin r × Fin m ↪ Fin n`, dropping literals outside
the range of `emb`. -/
private noncomputable def pullbackLit {n r m : ℕ} (emb : Fin r × Fin m ↪ Fin n)
    (l : Fin n × Bool) : Option ((Fin r × Fin m) × Bool) :=
  Function.extend emb (fun ij => some (ij, l.2)) (fun _ => none) l.1

private theorem pullbackLit_eq_some_iff {n r m : ℕ} {emb : Fin r × Fin m ↪ Fin n}
    {l : Fin n × Bool} {l' : (Fin r × Fin m) × Bool} :
    pullbackLit emb l = some l' ↔ emb l'.1 = l.1 ∧ l'.2 = l.2 := by
  constructor
  · intro h
    by_cases hex : ∃ ij, emb ij = l.1
    · obtain ⟨ij, hij⟩ := hex
      have hval : pullbackLit emb l = some (ij, l.2) := by
        rw [pullbackLit, ← hij, emb.injective.extend_apply]
      rw [hval] at h
      injection h with hl
      rw [← hl]
      exact ⟨hij, rfl⟩
    · rw [pullbackLit, Function.extend_apply' _ _ _ hex] at h
      cases h
  · rintro ⟨hfst, hsnd⟩
    rw [pullbackLit, ← hfst, emb.injective.extend_apply, ← hsnd]

/-- Pull back a term on `Fin n` to `Fin r × Fin m` under `ρ` and `emb`, dropping terms already
falsified by `ρ` and erasing literals already satisfied by `ρ`. -/
private noncomputable def pullbackTerm {n r m : ℕ} (ρ : PartialAssignment (Fin n))
    (emb : Fin r × Fin m ↪ Fin n) (t : Term (Fin n)) : Option (Term (Fin r × Fin m)) :=
  if t.FalsifiedBy ρ then none else some (t.filterMap (pullbackLit emb))

/-- Pull back a DNF on `Fin n` to `Fin r × Fin m` under `ρ` and `emb`. -/
private noncomputable def pullbackDNF {n r m : ℕ} (ρ : PartialAssignment (Fin n))
    (emb : Fin r × Fin m ↪ Fin n) (D : DNF (Fin n)) : DNF (Fin r × Fin m) :=
  D.filterMap (pullbackTerm ρ emb)

private theorem pullbackTerm_length_le {n r m : ℕ} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} {t : Term (Fin n)} {t' : Term (Fin r × Fin m)}
    (ht' : pullbackTerm ρ emb t = some t') : t'.length ≤ t.length := by
  unfold pullbackTerm at ht'
  split_ifs at ht'
  injection ht' with h
  rw [← h]
  exact List.length_filterMap_le _ _

private theorem pullbackTerm_nodup {n r m : ℕ} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} {t : Term (Fin n)} {t' : Term (Fin r × Fin m)}
    (hnd : (t.map Prod.fst).Nodup) (ht' : pullbackTerm ρ emb t = some t') :
    (t'.map Prod.fst).Nodup := by
  unfold pullbackTerm at ht'
  split_ifs at ht' with hfals
  clear hfals
  injection ht' with h
  subst h
  induction t with
  | nil => simp only [List.filterMap_nil, List.map_nil, List.nodup_nil]
  | cons l ts ih =>
    obtain ⟨hl_notmem, hts_nd⟩ := List.nodup_cons.1 hnd
    cases hlit : pullbackLit emb l with
    | none =>
      simp only [List.filterMap_cons, hlit]
      exact ih hts_nd
    | some l₁ =>
      simp only [List.filterMap_cons, hlit, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hts_nd⟩
      intro hmem
      obtain ⟨l', hl', hl'fst⟩ := List.mem_map.1 hmem
      obtain ⟨l₀, hl₀, hl₀map⟩ := List.mem_filterMap.1 hl'
      have h1 := (pullbackLit_eq_some_iff.1 hlit).1
      have h0 := (pullbackLit_eq_some_iff.1 hl₀map).1
      exact hl_notmem (List.mem_map.2 ⟨l₀, hl₀, by rw [← h0, hl'fst, h1]⟩)

private theorem eval_pullbackTerm_iff {n r m : ℕ} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} (hfree : ρ.free = univ.image emb)
    {t : Term (Fin n)} {t' : Term (Fin r × Fin m)} (ht' : pullbackTerm ρ emb t = some t')
    (σ : PartialAssignment (Fin r × Fin m)) (y : BitString n) :
    Term.eval (σ.fill (y ∘ emb)) t' = true ↔ Term.eval ((liftBlock ρ emb σ).fill y) t = true := by
  have hext : (liftBlock ρ emb σ).Extends ρ :=
    extends_liftBlock (fun ij => hfree ▸ mem_image_of_mem emb (mem_univ ij)) σ
  unfold pullbackTerm at ht'
  split_ifs at ht' with hfals
  injection ht' with ht'eq
  rw [Term.eval_eq_true_iff, Term.eval_eq_true_iff]
  constructor
  · intro ht'eval l hl
    by_cases h : ∃ ij, emb ij = l.1
    · obtain ⟨ij, hij⟩ := h
      have hl' : (ij, l.2) ∈ t' :=
        ht'eq ▸ List.mem_filterMap.2 ⟨l, hl, pullbackLit_eq_some_iff.2 ⟨hij, rfl⟩⟩
      rw [← hij, fill_liftBlock_apply_emb]
      exact ht'eval (ij, l.2) hl'
    · have hnotfree : l.1 ∉ ρ.free := by
        rw [hfree]
        intro hmem
        obtain ⟨ij, -, hij⟩ := mem_image.1 hmem
        exact h ⟨ij, hij⟩
      cases hρ : ρ l.1 with
      | none => exact absurd (PartialAssignment.mem_free.2 hρ) hnotfree
      | some c =>
        rw [PartialAssignment.fill_of_eq_some (hext l.1 c hρ)]
        by_contra hne
        have hcn : c = !l.2 := by
          revert hne
          cases c <;> cases l.2 <;> decide
        exact hfals ⟨l, hl, hcn ▸ hρ⟩
  · intro hteval l' hl'
    obtain ⟨l, hl, hlmap⟩ := List.mem_filterMap.1 (ht'eq ▸ hl')
    obtain ⟨hfst, hsnd⟩ := pullbackLit_eq_some_iff.1 hlmap
    rw [hsnd, ← fill_liftBlock_apply_emb, hfst]
    exact hteval l hl

private theorem eval_pullbackDNF {n r m : ℕ} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} (hfree : ρ.free = univ.image emb)
    (D : DNF (Fin n)) (σ : PartialAssignment (Fin r × Fin m)) (y : BitString n) :
    DNF.eval (σ.fill (y ∘ emb)) (pullbackDNF ρ emb D) =
      DNF.eval ((liftBlock ρ emb σ).fill y) D := by
  have hext : (liftBlock ρ emb σ).Extends ρ :=
    extends_liftBlock (fun ij => hfree ▸ mem_image_of_mem emb (mem_univ ij)) σ
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨t', ht', ht'eval⟩
    obtain ⟨t, ht, htmap⟩ := List.mem_filterMap.1 ht'
    exact ⟨t, ht, (eval_pullbackTerm_iff hfree htmap σ y).1 ht'eval⟩
  · rintro ⟨t, ht, hteval⟩
    have hnotfals : ¬ t.FalsifiedBy ρ := fun hfals => by
      have hfalse := Term.eval_fill_of_falsifiedBy (hfals.mono hext) y
      rw [hteval] at hfalse
      exact Bool.noConfusion hfalse
    have htmap : pullbackTerm ρ emb t = some (t.filterMap (pullbackLit emb)) := by
      simp only [pullbackTerm, hnotfals, ↓reduceIte]
    exact ⟨t.filterMap (pullbackLit emb), List.mem_filterMap.2 ⟨t, ht, htmap⟩,
      (eval_pullbackTerm_iff hfree htmap σ y).2 hteval⟩

private theorem complexity_liftBlock_le {n r m : ℕ} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} (hfree : ρ.free = univ.image emb)
    (D : DNF (Fin n)) (σ : PartialAssignment (Fin r × Fin m)) :
    DecisionTree.complexity (fun y => DNF.eval ((liftBlock ρ emb σ).fill y) D) ≤
      DecisionTree.complexity (fun z => DNF.eval (σ.fill z) (pullbackDNF ρ emb D)) := by
  obtain ⟨t, ht, hd⟩ :=
    exists_computes_depth_eq_complexity (fun z => DNF.eval (σ.fill z) (pullbackDNF ρ emb D))
  refine (complexity_le_depth (t := t.mapQueries emb) fun y => ?_).trans
    ((depth_mapQueries emb t).symm ▸ hd.le)
  rw [eval_mapQueries, ht (y ∘ emb)]
  exact eval_pullbackDNF hfree D σ y

/-! ### Properties of Razborov's encoding and the block-projection switching lemma -/

/-- The finite set of Razborov path codes of length `s` over term width `k`. -/
private def codeFinset (k s : ℕ) : Finset (List (ℕ × Bool × Bool)) :=
  (Fintype.piFinset fun _ : Fin s => range k ×ˢ (univ : Finset (Bool × Bool))).image List.ofFn

private theorem card_codeFinset_le (k s : ℕ) : #(codeFinset k s) ≤ (4 * k) ^ s :=
  card_image_le.trans (by
    simp only [Fintype.card_piFinset, card_product, card_range, card_univ, Fintype.card_prod,
      Fintype.card_bool, prod_const, Fintype.card_fin]
    have h4k : k * (2 * 2) = 4 * k := by ring
    rw [h4k])

private theorem mem_codeFinset_of_length_eq {k s : ℕ} {c : List (ℕ × Bool × Bool)}
    (hc : c.length = s) (hk : ∀ e ∈ c, e.1 < k) : c ∈ codeFinset k s := by
  subst hc
  refine mem_image.2 ⟨fun i => c[i], Fintype.mem_piFinset.2 fun i => ?_, List.ofFn_getElem⟩
  exact mem_product.2 ⟨mem_range.2 (hk _ (List.getElem_mem _)), mem_univ _⟩

/-- Weighted sum bound via decoding: if every `a ∈ s` has a preimage `b ∈ t` under `dec` carrying
the same weight, then `∑ a ∈ s, w₁ a ≤ ∑ b ∈ t, w₂ b`. -/
private theorem sum_le_sum_of_exists_decode {α β : Type*} {s : Finset α} {t : Finset β}
    (dec : β → α) (w₁ : α → ℕ) (w₂ : β → ℕ)
    (h : ∀ a ∈ s, ∃ b ∈ t, dec b = a ∧ w₁ a = w₂ b) :
    ∑ a ∈ s, w₁ a ≤ ∑ b ∈ t, w₂ b := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty => simp only [sum_empty, Nat.zero_le]
  | insert a s ha ih =>
    obtain ⟨b, hbt, hdec, hw⟩ := h a (mem_insert_self a s)
    rw [sum_insert ha, hw, ← add_sum_erase t w₂ hbt]
    refine Nat.add_le_add_left (ih fun a' ha' => ?_) _
    obtain ⟨b', hb't, hb'dec, hb'w⟩ := h a' (mem_insert_of_mem ha')
    refine ⟨b', mem_erase.2 ⟨?_, hb't⟩, hb'dec, hb'w⟩
    intro heq
    exact ha (by
      rw [← hdec, ← heq, hb'dec]
      exact ha')

/-- Degenerate `m = 0` case of `pow_mul_sum_blockWeight_dnf_le`. -/
private theorem pow_mul_sum_blockWeight_dnf_le_zero {r k s Q : ℕ} (b₀ : Bool)
    (F : DNF (Fin r × Fin 0)) :
    Q ^ s * ∑ σ ∈ (blockValidFinset b₀ r 0).filter
        (fun σ => s ≤ DecisionTree.complexity fun x => DNF.eval (σ.fill x) F),
          blockWeight Q σ ≤
      (4 * k) ^ s * (0 + 0 * Q + Q) ^ r := by
  cases r with
  | zero =>
    cases s with
    | zero =>
      simp only [pow_zero, one_mul, mul_one]
      have hsub : (blockValidFinset b₀ 0 0).filter
          (fun σ => 0 ≤ DecisionTree.complexity fun x => DNF.eval (σ.fill x) F) ⊆ univ :=
        subset_univ _
      refine (sum_le_sum_of_subset hsub).trans ?_
      have hcard : #(univ : Finset (PartialAssignment (Fin 0 × Fin 0))) = 1 := by
        rw [card_univ, Fintype.card_eq_one_iff]
        exact ⟨fun p => p.1.elim0, fun f => funext fun p => p.1.elim0⟩
      simp only [blockWeight, Nat.zero_sub, pow_zero, sum_const, hcard, smul_eq_mul, mul_one,
        le_refl]
    | succ s =>
      have hempty : (blockValidFinset b₀ 0 0).filter
          (fun σ => s + 1 ≤ DecisionTree.complexity fun x => DNF.eval (σ.fill x) F) = ∅ := by
        refine filter_eq_empty_iff.2 fun σ _ hle => ?_
        have hcomp : DecisionTree.complexity (fun x => DNF.eval (σ.fill x) F) = 0 :=
          Nat.le_zero.1 <| complexity_le_depth (t := .leaf (DNF.eval (σ.fill fun p => p.1.elim0) F))
            fun x => congrArg (fun z => DNF.eval (σ.fill z) F) (funext fun p => p.1.elim0)
        omega
      rw [hempty, sum_empty, mul_zero]
      exact Nat.zero_le _
  | succ r =>
    have hempty : blockValidFinset b₀ (r + 1) 0 = ∅ := by
      refine filter_eq_empty_iff.2 fun _ _ h => ?_
      obtain ⟨k, _⟩ := h 0
      exact k.elim0
    rw [hempty, filter_empty, sum_empty, mul_zero]
    exact Nat.zero_le _

/-- **Block-projection switching lemma** (weighted counting version). If every term of a DNF `F`
on `Fin r × Fin m` has at most `k` literals and reads each variable once, then the weighted sum of
block-valid restrictions leaving `F` with decision tree complexity at least `s` is at most
`((4 * k) / Q) ^ s` times the partition function `(m + m * Q + Q) ^ r` [Hastad1986],
[Razborov1995], [Jukna2012]. -/
theorem pow_mul_sum_blockWeight_dnf_le {r m k s Q : ℕ} (b₀ : Bool)
    {F : DNF (Fin r × Fin m)} (hk : ∀ t ∈ F, t.length ≤ k)
    (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup) :
    Q ^ s * ∑ σ ∈ (blockValidFinset b₀ r m).filter
        (fun σ => s ≤ DecisionTree.complexity fun x => DNF.eval (σ.fill x) F),
          blockWeight Q σ ≤
      (4 * k) ^ s * (m + m * Q + Q) ^ r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact pow_mul_sum_blockWeight_dnf_le_zero b₀ F
  rw [mul_sum]
  have hdec : ∑ σ ∈ (blockValidFinset b₀ r m).filter
        (fun σ => s ≤ DecisionTree.complexity fun x => DNF.eval (σ.fill x) F),
          Q ^ s * blockWeight Q σ ≤
      ∑ p ∈ Finset.product (blockValidFinset b₀ r m) (codeFinset k s), blockWeight Q p.1 := by
    refine sum_le_sum_of_exists_decode
      (s := (blockValidFinset b₀ r m).filter
        (fun σ => s ≤ DecisionTree.complexity fun x => DNF.eval (σ.fill x) F))
      (t := Finset.product (blockValidFinset b₀ r m) (codeFinset k s))
      (fun p : PartialAssignment (Fin r × Fin m) × List (ℕ × Bool × Bool) => F.decode p.1 p.2)
      (fun σ => Q ^ s * blockWeight Q σ) (fun p => blockWeight Q p.1) fun σ hσ => ?_
    obtain ⟨hval, hdt⟩ := mem_filter.1 hσ
    have hvalid := mem_blockValidFinset.1 hval
    have hex : ∃ x, s ≤ F.pathLength σ x := by
      by_contra! hlt
      exact hdt.not_gt (DNF.complexity_lt_of_forall_pathLength_lt hlt)
    obtain ⟨x, hpath⟩ := hex
    refine ⟨F.encode s σ x, mem_product.2 ⟨?_, ?_⟩, DNF.decode_encode hnd hpath, ?_⟩
    · exact mem_blockValidFinset.2 (hvalid.extends (DNF.encode_extends s σ x))
    · exact mem_codeFinset_of_length_eq (DNF.length_encode hpath)
        fun e he => DNF.fst_lt_of_mem_encode hk s σ x he
    · have hfree_le : #σ.free ≤ r := hvalid.card_free_le
      have hs_le_free : s ≤ #σ.free := hpath.trans (DNF.pathLength_le_card_free hnd σ x)
      simp only [blockWeight, DNF.card_free_encode hnd hpath]
      rw [← pow_add]
      congr 1
      omega
  calc ∑ σ ∈ (blockValidFinset b₀ r m).filter
          (fun σ => s ≤ DecisionTree.complexity fun x => DNF.eval (σ.fill x) F),
            Q ^ s * blockWeight Q σ
      ≤ ∑ p ∈ Finset.product (blockValidFinset b₀ r m) (codeFinset k s), blockWeight Q p.1 := hdec
    _ = #(codeFinset k s) * ∑ θ ∈ blockValidFinset b₀ r m, blockWeight Q θ := by
        change ∑ p ∈ blockValidFinset b₀ r m ×ˢ codeFinset k s, blockWeight Q p.1 = _
        rw [sum_product]
        simp only [sum_const, smul_eq_mul, ← mul_sum]
    _ = #(codeFinset k s) * (m + m * Q + Q) ^ r := by rw [sum_blockWeight_blockValidFinset b₀ hm]
    _ ≤ (4 * k) ^ s * (m + m * Q + Q) ^ r := Nat.mul_le_mul_right _ (card_codeFinset_le k s)

/-! ### Single-stage switching for unbounded fan-in programs -/

/-- Switching bound for a single conjunction or disjunction of `(k + 1)`-shallow functions under
`ρ`, lifted along `emb`. -/
private theorem pow_mul_sum_blockWeight_not_shallow_le {n r m k s Q : ℕ}
    {ρ : PartialAssignment (Fin n)} {emb : Fin r × Fin m ↪ Fin n}
    (hfree : ρ.free = univ.image emb) (b₀ : Bool)
    {op : Unbounded.Op} (hop : op ≠ .not) {args : Fin op.arity → BitString n → Bool}
    (hargs : ∀ a, Shallow (k + 1) ρ (args a)) :
    Q ^ s * ∑ σ ∈ (blockValidFinset b₀ r m).filter
        (fun σ => ¬ Shallow s (liftBlock ρ emb σ) fun x =>
          Unbounded.interpretation op fun a => args a x),
          blockWeight Q σ ≤
      (4 * k) ^ s * (m + m * Q + Q) ^ r := by
  obtain ⟨D, b, hD, heval⟩ := Unbounded.exists_dnf_of_shallow hop hargs
  set D' := pullbackDNF ρ emb D
  have hD'len : ∀ t' ∈ D', t'.length ≤ k := fun t' ht' => by
    obtain ⟨t, ht, hmap⟩ := List.mem_filterMap.1 ht'
    exact (pullbackTerm_length_le hmap).trans (Nat.lt_succ_iff.1 (hD t ht).1)
  have hD'nd : ∀ t' ∈ D', (t'.map Prod.fst).Nodup := fun t' ht' => by
    obtain ⟨t, ht, hmap⟩ := List.mem_filterMap.1 ht'
    exact pullbackTerm_nodup (hD t ht).2 hmap
  have hext (σ : PartialAssignment (Fin r × Fin m)) : (liftBlock ρ emb σ).Extends ρ :=
    extends_liftBlock (fun ij => hfree ▸ mem_image_of_mem emb (mem_univ ij)) σ
  have hsub : (blockValidFinset b₀ r m).filter
        (fun σ => ¬ Shallow s (liftBlock ρ emb σ) fun x =>
          Unbounded.interpretation op fun a => args a x) ⊆
      (blockValidFinset b₀ r m).filter
        (fun σ => s ≤ DecisionTree.complexity fun z => DNF.eval (σ.fill z) D') := by
    intro σ hσ
    obtain ⟨hval, hdeep⟩ := mem_filter.1 hσ
    refine mem_filter.2 ⟨hval, ?_⟩
    have hDNF : (fun y => DNF.eval ((liftBlock ρ emb σ).fill y) D) =
        (· != b) ∘ fun y => Unbounded.interpretation op
          (fun a => args a ((liftBlock ρ emb σ).fill y)) := by
      funext y
      rw [heval ((liftBlock ρ emb σ).fill y), Function.comp_apply]
      simp only [PartialAssignment.fill_fill_of_extends (hext σ)]
    have hcomp_eq : DecisionTree.complexity (fun y => DNF.eval ((liftBlock ρ emb σ).fill y) D) =
        DecisionTree.complexity (fun y => Unbounded.interpretation op
          (fun a => args a ((liftBlock ρ emb σ).fill y))) := by
      rw [hDNF, complexity_comp_of_injective (by cases b <;> decide)]
    exact (not_lt.1 hdeep).trans (hcomp_eq.symm.trans_le (complexity_liftBlock_le hfree D σ))
  exact (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub)).trans
    (pow_mul_sum_blockWeight_dnf_le b₀ hD'len hD'nd)

/-- Weight bound for the circuit-collapse bad event at depth `j + 1`. -/
private theorem sum_blockWeight_not_shallow_stage_le {n g r m k s j Q : ℕ}
    {p : Program Unbounded.signature n g} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} (hfree : ρ.free = univ.image emb)
    (b₀ : Bool) (hk : 1 ≤ k) (hks : k + 1 ≤ s)
    (hgood : ∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j →
      Shallow (k + 1) ρ fun x => p.eval Unbounded.interpretation x idx)
    (hQ : 16 * k ≤ Q)
    (hsize : #{idx | (p.lines idx).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost idx = j + 1} ≤
      2 ^ s) :
    4 * ∑ σ ∈ (blockValidFinset b₀ r m).filter (fun σ =>
        ∃ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + 1 ∧
          ¬ Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx),
          blockWeight Q σ ≤
      (m + m * Q + Q) ^ r := by
  set Ω := blockValidFinset b₀ r m
  set Z := (m + m * Q + Q) ^ r
  set T : Finset (Fin g) :=
    {idx | (p.lines idx).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost idx = j + 1}
  have hs : 2 ≤ s := by omega
  have hsub : Ω.filter (fun σ => ∃ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + 1 ∧
        ¬ Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx) ⊆
      T.biUnion fun idx => Ω.filter fun σ =>
        ¬ Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx := by
    intro σ hσ
    obtain ⟨hval, idx₀, hidx₀, hdeep⟩ := mem_filter.1 hσ
    have hext : (liftBlock ρ emb σ).Extends ρ :=
      extends_liftBlock (fun ij => hfree ▸ mem_image_of_mem emb (mem_univ ij)) σ
    by_contra hnot
    refine hdeep (Unbounded.shallow_trace_of_forall_ne_not hs (j := j + 1)
      (fun idx hop hidx => ?_) (.gate idx₀) hidx₀)
    by_cases hle : p.depthsWith Unbounded.andOrCost idx ≤ j
    · exact ((hgood idx hle).of_le hks).mono hext
    · by_contra hdeep'
      exact hnot (mem_biUnion.2 ⟨idx, mem_filter.2 ⟨mem_univ _, hop, by omega⟩,
        mem_filter.2 ⟨hval, hdeep'⟩⟩)
  have hQpow : Q ^ s * ∑ σ ∈ Ω.filter (fun σ =>
        ∃ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + 1 ∧
          ¬ Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx),
          blockWeight Q σ ≤ #T * (4 * k) ^ s * Z := by
    calc _ ≤ Q ^ s * ∑ σ ∈ T.biUnion (fun idx => Ω.filter fun σ =>
            ¬ Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx),
              blockWeight Q σ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub)
      _ ≤ Q ^ s * ∑ idx ∈ T, ∑ σ ∈ Ω.filter (fun σ =>
            ¬ Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx),
              blockWeight Q σ := Nat.mul_le_mul_left _ (sum_biUnion_le_sum _ _ _)
      _ = ∑ idx ∈ T, Q ^ s * ∑ σ ∈ Ω.filter (fun σ =>
            ¬ Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx),
              blockWeight Q σ := mul_sum _ _ _
      _ ≤ ∑ _idx ∈ T, (4 * k) ^ s * Z := sum_le_sum fun idx hidx => by
          obtain ⟨hop, hdk⟩ := (mem_filter.1 hidx).2
          simp_rw [← p.lines_eval Unbounded.interpretation _ idx]
          refine pow_mul_sum_blockWeight_not_shallow_le hfree b₀ hop fun a =>
            Unbounded.shallow_trace_of_forall_ne_not (by omega)
              (fun idx' _ hle => hgood idx' hle) _ ?_
          have hlt := p.wireDepthsWith_lines_add_le Unbounded.andOrCost idx a
          rw [Unbounded.andOrCost_eq_one_of_ne_not hop] at hlt
          omega
      _ = #T * (4 * k) ^ s * Z := by rw [sum_const, smul_eq_mul, mul_assoc]
  have h4T : 4 * (#T * (4 * k) ^ s) ≤ Q ^ s := by
    have h2s : 4 ≤ 2 ^ s :=
      (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hs
    calc 4 * (#T * (4 * k) ^ s)
        ≤ 2 ^ s * (2 ^ s * (4 * k) ^ s) :=
          Nat.mul_le_mul h2s (Nat.mul_le_mul_right _ hsize)
      _ = (16 * k) ^ s := by
          rw [← mul_assoc, ← mul_pow, ← mul_pow]
          congr 1
          ring
      _ ≤ Q ^ s := Nat.pow_le_pow_left hQ s
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by omega : 0 < Q) s)
  calc Q ^ s * (4 * ∑ σ ∈ Ω.filter (fun σ =>
          ∃ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + 1 ∧
            ¬ Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx),
            blockWeight Q σ)
      = 4 * (Q ^ s * ∑ σ ∈ Ω.filter (fun σ =>
          ∃ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + 1 ∧
            ¬ Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx),
            blockWeight Q σ) := by ring
    _ ≤ 4 * (#T * (4 * k) ^ s * Z) := Nat.mul_le_mul_left 4 hQpow
    _ = 4 * (#T * (4 * k) ^ s) * Z := by ring
    _ ≤ Q ^ s * Z := Nat.mul_le_mul_right Z h4T

/-- Degenerate `r = 0` case of `exists_blockValid_stage`. -/
private theorem exists_blockValid_stage_zero {n g m k s j Q R b : ℕ}
    {p : Program Unbounded.signature n g} {ρ : PartialAssignment (Fin n)}
    {emb : Fin 0 × Fin m ↪ Fin n} (hfree : ρ.free = univ.image emb)
    (b₀ : Bool) (hk : 1 ≤ k) (hks : k + 1 ≤ s)
    {G : Fin R → Finset (Fin 0)} (hG : ∀ a, #(G a) = 2 * Q * b)
    (hQ : 16 * k ≤ Q) (hb : 4 * R < 2 ^ b) :
    ∃ σ : PartialAssignment (Fin 0 × Fin m),
      IsBlockValid b₀ σ ∧
      (∀ i : Fin 0, ¬ IsAllNeutral b₀ σ i) ∧
      (∀ a : Fin R, ∃ i ∈ G a, IsAliveBlock σ i) ∧
      (∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + 1 →
        Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx) := by
  have hQ1 : 1 ≤ Q := by omega
  let σ₀ : PartialAssignment (Fin 0 × Fin m) := fun p => p.1.elim0
  refine ⟨σ₀, fun i => i.elim0, fun i => i.elim0, fun a => ?_, fun idx _ => ?_⟩
  · exfalso
    have hR : 1 ≤ R := Nat.pos_of_ne_zero (Fin.pos a).ne'
    have hb1 : 1 ≤ b := by
      by_contra hb0
      have hb' : b = 0 := by omega
      subst hb'
      norm_num at hb
      omega
    have hle : #(G a) ≤ 0 := (card_le_univ _).trans (by simp only [Fintype.card_fin, le_refl])
    have hpos : 0 < 2 * Q * b := by positivity
    have := hG a
    omega
  · have hconst : ∀ x, (liftBlock ρ emb σ₀).fill x =
        (liftBlock ρ emb σ₀).fill (fun _ => false) := fun x => funext fun i => by
      cases hval : liftBlock ρ emb σ₀ i with
      | some c =>
        rw [PartialAssignment.fill_of_eq_some hval, PartialAssignment.fill_of_eq_some hval]
      | none =>
        have hi : i ∈ (liftBlock ρ emb σ₀).free := PartialAssignment.mem_free.2 hval
        rw [free_liftBlock hfree] at hi
        obtain ⟨ij, -, -⟩ := mem_image.1 hi
        exact ij.1.elim0
    refine (complexity_le_depth (t := .leaf (p.eval Unbounded.interpretation
      ((liftBlock ρ emb σ₀).fill fun _ => false) idx))
      fun x => by
        change p.eval Unbounded.interpretation ((liftBlock ρ emb σ₀).fill fun _ => false) idx =
          p.eval Unbounded.interpretation ((liftBlock ρ emb σ₀).fill x) idx
        rw [hconst x]).trans_lt (by
      simp only [DecisionTree.depth_leaf]
      omega)

/-- **All-in-one single-stage block-projection lemma** for unbounded fan-in programs.
Given a restriction `ρ` whose free coordinates are indexed by `emb : Fin r × Fin m ↪ Fin n` such
that every gate of `p` of AND/OR depth at most `j` is `(k + 1)`-shallow under `ρ`, and given `R`
groups `G a ⊆ Fin r` of size `2 * Q * b` with `1 ≤ k`, `k + 1 ≤ s`, `16 * k ≤ Q`, at most `2 ^ s`
AND/OR gates at depth `j + 1`, `4 * r ≤ m`, and `4 * R < 2 ^ b`, there exists a block-valid
restriction `σ` such that:

1. No block is all-neutral under `σ`.
2. Every group `G a` contains at least one alive block.
3. Every gate of `p` of AND/OR depth at most `j + 1` is `s`-shallow under `liftBlock ρ emb σ`. -/
theorem exists_blockValid_stage {n g r m k s j Q R b : ℕ}
    {p : Program Unbounded.signature n g} {ρ : PartialAssignment (Fin n)}
    {emb : Fin r × Fin m ↪ Fin n} (hfree : ρ.free = univ.image emb)
    (b₀ : Bool) (hk : 1 ≤ k) (hks : k + 1 ≤ s)
    {G : Fin R → Finset (Fin r)} (hG : ∀ a, #(G a) = 2 * Q * b)
    (hgood : ∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j →
      Shallow (k + 1) ρ fun x => p.eval Unbounded.interpretation x idx)
    (hQ : 16 * k ≤ Q)
    (hsize : #{idx | (p.lines idx).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost idx = j + 1} ≤
      2 ^ s)
    (hm : 4 * r ≤ m) (hb : 4 * R < 2 ^ b) :
    ∃ σ : PartialAssignment (Fin r × Fin m),
      IsBlockValid b₀ σ ∧
      (∀ i : Fin r, ¬ IsAllNeutral b₀ σ i) ∧
      (∀ a : Fin R, ∃ i ∈ G a, IsAliveBlock σ i) ∧
      (∀ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + 1 →
        Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx) := by
  have hQ1 : 1 ≤ Q := by omega
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact exists_blockValid_stage_zero hfree b₀ hk hks hG hQ hb
  have hm1 : 1 ≤ m := by omega
  set Ω := blockValidFinset b₀ r m
  set Z := (m + m * Q + Q) ^ r
  have hZpos : 0 < Z := pow_pos (by omega) r
  set E_circ := Ω.filter fun σ =>
    ∃ idx, p.depthsWith Unbounded.andOrCost idx ≤ j + 1 ∧
      ¬ Shallow s (liftBlock ρ emb σ) fun x => p.eval Unbounded.interpretation x idx
  set E_all := Ω.filter fun σ => ∃ i : Fin r, IsAllNeutral b₀ σ i
  set E_surv := Ω.filter fun σ => ∃ a : Fin R, ∀ i ∈ G a, ¬ IsAliveBlock σ i
  have hW_circ : 4 * ∑ σ ∈ E_circ, blockWeight Q σ ≤ Z :=
    sum_blockWeight_not_shallow_stage_le hfree b₀ hk hks hgood hQ hsize
  have hW_all : 4 * ∑ σ ∈ E_all, blockWeight Q σ < Z := by
    have hlt_coeff : 4 * (r * Q) < m + m * Q + Q := by
      have : 4 * (r * Q) ≤ m * Q :=
        (show 4 * (r * Q) = 4 * r * Q by ring) ▸ Nat.mul_le_mul_right Q hm
      omega
    refine Nat.lt_of_mul_lt_mul_left (a := m + m * Q + Q) ?_
    calc (m + m * Q + Q) * (4 * ∑ σ ∈ E_all, blockWeight Q σ)
        = 4 * ((m + m * Q + Q) * ∑ σ ∈ E_all, blockWeight Q σ) := by ring
      _ ≤ 4 * (r * Q * Z) :=
          Nat.mul_le_mul_left 4 (sum_blockWeight_exists_allNeutral_le (r := r) (Q := Q) b₀ hm1)
      _ = 4 * (r * Q) * Z := by ring
      _ < (m + m * Q + Q) * Z := Nat.mul_lt_mul_of_pos_right hlt_coeff hZpos
  have hW_surv : 4 * ∑ σ ∈ E_surv, blockWeight Q σ < Z := by
    set gSize := 2 * Q * b
    have hlt_coeff : 4 * R * ((m + 1) * Q) ^ gSize < (m + m * Q + Q) ^ gSize :=
      (Nat.mul_lt_mul_of_pos_right hb (pow_pos (by positivity) gSize)).trans_le
        (two_pow_mul_pow_le_pow hm1 hQ1 b)
    refine Nat.lt_of_mul_lt_mul_left (a := (m + m * Q + Q) ^ gSize) ?_
    calc (m + m * Q + Q) ^ gSize * (4 * ∑ σ ∈ E_surv, blockWeight Q σ)
        = 4 * ((m + m * Q + Q) ^ gSize * ∑ σ ∈ E_surv, blockWeight Q σ) := by ring
      _ ≤ 4 * (R * ((m + 1) * Q) ^ gSize * Z) :=
          Nat.mul_le_mul_left 4 (sum_blockWeight_exists_dead_group_le (Q := Q) b₀ hm1 hG)
      _ = 4 * R * ((m + 1) * Q) ^ gSize * Z := by ring
      _ < (m + m * Q + Q) ^ gSize * Z := Nat.mul_lt_mul_of_pos_right hlt_coeff hZpos
  set BadAll := E_circ ∪ E_all ∪ E_surv
  have hBad_lt : ∑ σ ∈ BadAll, blockWeight Q σ < ∑ σ ∈ Ω, blockWeight Q σ := by
    rw [sum_blockWeight_blockValidFinset b₀ hm1]
    have hunion : ∑ σ ∈ BadAll, blockWeight Q σ ≤
        ∑ σ ∈ E_circ, blockWeight Q σ + ∑ σ ∈ E_all, blockWeight Q σ +
          ∑ σ ∈ E_surv, blockWeight Q σ :=
      (sum_union_le_add _ _ _).trans (Nat.add_le_add_right (sum_union_le_add _ _ _) _)
    omega
  have hnonempty : (Ω \ BadAll).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
    exact hBad_lt.not_ge (sum_le_sum_of_subset hempty)
  obtain ⟨σ, hσ⟩ := hnonempty
  obtain ⟨hσΩ, hσnotBad⟩ := mem_sdiff.1 hσ
  refine ⟨σ, mem_blockValidFinset.1 hσΩ, fun i hi => ?_, fun a => ?_, fun idx hidx => ?_⟩
  · exact hσnotBad (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hσΩ, i, hi⟩)))
  · by_contra hnone
    push Not at hnone
    exact hσnotBad (mem_union_right _ (mem_filter.2 ⟨hσΩ, a, hnone⟩))
  · by_contra hdeep
    exact hσnotBad (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hσΩ, idx, hidx, hdeep⟩)))

end Cslib.Circuits.Boolean.Sipser
