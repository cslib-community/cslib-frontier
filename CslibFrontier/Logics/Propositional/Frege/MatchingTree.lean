/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Partial matchings and matching decision trees for the pigeonhole principle

This module develops the combinatorial foundation for the Pitassi–Beame–Impagliazzo /
Krajíček–Pudlák–Woods / Fu–Urquhart `k`-evaluation method on the pigeonhole principle `PHP^{n+1}_n`:

1. **Partial matchings (`PartialMatching m n`)**: injective partial maps `Fin m → Option (Fin n)`
   between `m` pigeons and `n` holes, storing only the forward map and injectivity (so `insert`,
   `erase`, and `union` do not maintain a separate inverse map, and `inv` is computed on demand on
   `Fin n`), with domain/range/free-pigeon/free-hole finsets, extension order (`Extends`), pairwise
   consistency (`Consistent`), and least-upper-bound union (`union`).
2. **Exact counting of matching extensions (`extensions`)**: double-counting single-pair insertions
   and deletions gives the exact one-step recurrence
   `#(extensions ρ (ℓ - 1)) * (ρ.freeHoles.card - ℓ + 1) = #(extensions ρ ℓ) * ((m - n + ℓ) * ℓ)`
   (`PartialMatching.card_extensions_sub_one_mul`) and its `s`-step consequence
   `#(extensions ρ (ℓ - s)) * (ρ.freeHoles.card - ℓ + 1) ^ s ≤ #(extensions ρ ℓ) * (ℓ*(ℓ+1)) ^ s`
   (`PartialMatching.card_extensions_sub_mul_pow_le`), together with nonemptiness
   (`PartialMatching.extensions_nonempty`).
3. **Matching decision trees (`MatchingTree m n`)**: non-dependent decision trees whose internal
   nodes query either a pigeon (`queryPigeon`) or a hole (`queryHole`), with height (`height`),
   leaf negation (`neg`), leaf enumeration above a partial matching (`leaves`), monotonicity under
   restriction (`exists_mem_leaves_of_mem_leaves_of_extends`), determinism
   (`leaves_of_extends_mem_leaves`), nonemptiness whenever `height ≤ ρ.freeHoles.card`
   (`exists_mem_leaves_of_height_le`), and validity (`IsValid`).

## Main definitions

* `Cslib.Logic.PL.PHP.PartialMatching`: partial bijections between `Fin m` and `Fin n`.
* `Cslib.Logic.PL.PHP.PartialMatching.extensions`: extensions of a partial matching leaving `ℓ`
  holes free.
* `Cslib.Logic.PL.PHP.MatchingTree`: pigeon-and-hole matching decision trees.
* `Cslib.Logic.PL.PHP.MatchingTree.leaves`, `Cslib.Logic.PL.PHP.MatchingTree.IsValid`: leaves of a
  matching decision tree above a partial matching and all-`true` validity.

## Main results

* `Cslib.Logic.PL.PHP.PartialMatching.consistent_iff_exists_extends`,
  `Cslib.Logic.PL.PHP.PartialMatching.union_extends_iff`: consistency equals existence of a common
  extension, with `union` as least upper bound.
* `Cslib.Logic.PL.PHP.PartialMatching.card_extensions_sub_one_mul`,
  `Cslib.Logic.PL.PHP.PartialMatching.card_extensions_sub_mul_pow_le`: exact extension-counting
  identities.
* `Cslib.Logic.PL.PHP.MatchingTree.exists_mem_leaves_of_mem_leaves_of_extends`: leaves above an
  extension refine leaves above the base matching.
* `Cslib.Logic.PL.PHP.MatchingTree.leaves_of_extends_mem_leaves`: determinism of matching trees
  below any leaf.
* `Cslib.Logic.PL.PHP.MatchingTree.exists_mem_leaves_of_height_le`: nonemptiness of leaves when
  tree height is at most the number of remaining free holes.

## References

* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth Frege
  proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
* [X. Fu, A. Urquhart, *Simplified lower bounds for propositional proofs*][FuUrquhart1996]
-/

public section

namespace Cslib.Logic.PL.PHP

open Finset

/-! ### Partial matchings between pigeons and holes -/

/-- A partial bijection (partial matching) between `m` pigeons (`Fin m`) and `n` holes (`Fin n`). -/
@[ext]
structure PartialMatching (m n : ℕ) where
  /-- Assignment of each pigeon to an optional hole. -/
  toFun : Fin m → Option (Fin n)
  /-- Distinct pigeons cannot be matched to the same hole. -/
  inj : ∀ {i₁ i₂ j}, toFun i₁ = some j → toFun i₂ = some j → i₁ = i₂

namespace PartialMatching

variable {m n : ℕ}

instance : DecidableEq (PartialMatching m n) :=
  fun ρ σ => decidable_of_iff (ρ.toFun = σ.toFun) ⟨fun h => PartialMatching.ext h, congrArg toFun⟩

instance : Fintype (PartialMatching m n) :=
  Fintype.ofEquiv
    {f : Fin m → Option (Fin n) // ∀ i₁ i₂ j, f i₁ = some j → f i₂ = some j → i₁ = i₂}
    { toFun := fun f => ⟨f.val, fun h₁ h₂ => f.property _ _ _ h₁ h₂⟩
      invFun := fun ρ => ⟨ρ.toFun, fun _ _ _ h₁ h₂ => ρ.inj h₁ h₂⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The empty partial matching. -/
@[expose] def empty : PartialMatching m n where
  toFun := fun _ => none
  inj := fun h => by cases h

@[simp] theorem empty_toFun (i : Fin m) : (empty : PartialMatching m n).toFun i = none := rfl

/-- Inverse lookup: the unique pigeon matched to hole `j`, if any. -/
@[expose] def inv (ρ : PartialMatching m n) (j : Fin n) : Option (Fin m) :=
  (List.finRange m).find? fun i => ρ.toFun i == some j

theorem inv_eq_some_iff (ρ : PartialMatching m n) {j : Fin n} {i : Fin m} :
    ρ.inv j = some i ↔ ρ.toFun i = some j := by
  constructor
  · intro h
    have hpred := List.find?_some h
    simpa only [beq_iff_eq] using hpred
  · intro h
    cases hinv : ρ.inv j with
    | none =>
      have hnone := List.find?_eq_none.mp hinv i (List.mem_finRange i)
      simp [h] at hnone
    | some i' =>
      have hi' : ρ.toFun i' = some j := by
        simpa only [beq_iff_eq] using List.find?_some hinv
      exact congrArg some (ρ.inj hi' h)

/-- Matched pigeons (domain). -/
@[expose] def dom (ρ : PartialMatching m n) : Finset (Fin m) :=
  Finset.univ.filter fun i => (ρ.toFun i).isSome

/-- Matched holes (range). -/
@[expose] def ran (ρ : PartialMatching m n) : Finset (Fin n) :=
  Finset.univ.filter fun j => (ρ.inv j).isSome

/-- Unmatched pigeons. -/
@[expose] def freePigeons (ρ : PartialMatching m n) : Finset (Fin m) :=
  Finset.univ \ ρ.dom

/-- Unmatched holes. -/
@[expose] def freeHoles (ρ : PartialMatching m n) : Finset (Fin n) :=
  Finset.univ \ ρ.ran

/-- Number of matched pigeon–hole pairs. -/
@[expose] def size (ρ : PartialMatching m n) : ℕ :=
  ρ.dom.card

theorem mem_dom_iff {ρ : PartialMatching m n} {i : Fin m} :
    i ∈ ρ.dom ↔ ∃ j, ρ.toFun i = some j := by
  simp only [dom, mem_filter, mem_univ, true_and, Option.isSome_iff_exists]

theorem mem_ran_iff {ρ : PartialMatching m n} {j : Fin n} :
    j ∈ ρ.ran ↔ ∃ i, ρ.toFun i = some j := by
  simp only [ran, mem_filter, mem_univ, true_and, Option.isSome_iff_exists, inv_eq_some_iff]

theorem mem_freePigeons_iff {ρ : PartialMatching m n} {i : Fin m} :
    i ∈ ρ.freePigeons ↔ ρ.toFun i = none := by
  simp only [freePigeons, mem_sdiff, mem_univ, true_and, mem_dom_iff, not_exists,
    Option.eq_none_iff_forall_ne_some]

theorem mem_freeHoles_iff {ρ : PartialMatching m n} {j : Fin n} :
    j ∈ ρ.freeHoles ↔ ∀ i, ρ.toFun i ≠ some j := by
  simp only [freeHoles, mem_sdiff, mem_univ, true_and, mem_ran_iff, not_exists]

theorem notMem_dom_iff {ρ : PartialMatching m n} {i : Fin m} :
    i ∉ ρ.dom ↔ ρ.toFun i = none := by
  simp only [mem_dom_iff, not_exists, Option.eq_none_iff_forall_ne_some]

theorem notMem_ran_iff {ρ : PartialMatching m n} {j : Fin n} :
    j ∉ ρ.ran ↔ ∀ i, ρ.toFun i ≠ some j := by
  simp only [mem_ran_iff, not_exists]

@[simp] theorem dom_empty : (empty : PartialMatching m n).dom = ∅ := by
  ext i; simp [mem_dom_iff]

@[simp] theorem ran_empty : (empty : PartialMatching m n).ran = ∅ := by
  ext j; simp [mem_ran_iff]

@[simp] theorem size_empty : (empty : PartialMatching m n).size = 0 := by
  simp [size]

@[simp] theorem freeHoles_empty : (empty : PartialMatching m n).freeHoles = Finset.univ := by
  ext j; simp [mem_freeHoles_iff]

theorem card_ran_eq_card_dom (ρ : PartialMatching m n) : ρ.ran.card = ρ.dom.card := by
  symm
  refine Finset.card_bij (fun i hi => (ρ.toFun i).get (mem_filter.mp hi).2) ?_ ?_ ?_
  · intro i hi
    exact mem_ran_iff.mpr ⟨i, (Option.some_get _).symm⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : ρ.toFun i₁ = some ((ρ.toFun i₁).get (mem_filter.mp hi₁).2) :=
      (Option.some_get _).symm
    have h2 : ρ.toFun i₂ = some ((ρ.toFun i₂).get (mem_filter.mp hi₂).2) :=
      (Option.some_get _).symm
    exact ρ.inj h1 (h2.trans (congrArg some heq.symm))
  · intro j hj
    obtain ⟨i, hi⟩ := mem_ran_iff.mp hj
    refine ⟨i, mem_dom_iff.mpr ⟨j, hi⟩, ?_⟩
    simp [hi]

theorem card_freePigeons_add_size (ρ : PartialMatching m n) :
    ρ.freePigeons.card + ρ.size = m := by
  rw [freePigeons, size, card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  exact Nat.sub_add_cancel ((card_le_univ _).trans_eq (Fintype.card_fin m))

theorem card_freeHoles_add_size (ρ : PartialMatching m n) :
    ρ.freeHoles.card + ρ.size = n := by
  rw [freeHoles, size, ← card_ran_eq_card_dom, card_sdiff, inter_univ, card_univ,
    Fintype.card_fin]
  exact Nat.sub_add_cancel ((card_le_univ _).trans_eq (Fintype.card_fin n))

theorem card_freePigeons_eq (hm : n ≤ m) (ρ : PartialMatching m n) :
    ρ.freePigeons.card = m - n + ρ.freeHoles.card := by
  have h1 := ρ.card_freePigeons_add_size
  have h2 := ρ.card_freeHoles_add_size
  omega

/-- Inserting a fresh pair `(i, j)` into a partial matching. -/
@[expose] def insert (ρ : PartialMatching m n) (i : Fin m) (j : Fin n)
    (hj : ∀ i', ρ.toFun i' ≠ some j) : PartialMatching m n where
  toFun := Function.update ρ.toFun i (some j)
  inj := by
    intro i₁ i₂ j' h₁ h₂
    by_cases h1 : i₁ = i <;> by_cases h2 : i₂ = i
    · exact h1.trans h2.symm
    · subst h1
      rw [Function.update_self] at h₁
      rw [Function.update_of_ne h2] at h₂
      injection h₁ with hj'
      exact absurd (hj' ▸ h₂) (hj i₂)
    · subst h2
      rw [Function.update_of_ne h1] at h₁
      rw [Function.update_self] at h₂
      injection h₂ with hj'
      exact absurd (hj' ▸ h₁) (hj i₁)
    · rw [Function.update_of_ne h1] at h₁
      rw [Function.update_of_ne h2] at h₂
      exact ρ.inj h₁ h₂

@[simp] theorem insert_toFun_self (ρ : PartialMatching m n) {i : Fin m} {j : Fin n}
    (hj : ∀ i', ρ.toFun i' ≠ some j) : (ρ.insert i j hj).toFun i = some j := by
  simp [insert]

theorem insert_toFun_ne (ρ : PartialMatching m n) {i i' : Fin m} {j : Fin n}
    (hj : ∀ k, ρ.toFun k ≠ some j) (hne : i' ≠ i) :
    (ρ.insert i j hj).toFun i' = ρ.toFun i' := by
  simp [insert, hne]

theorem dom_insert (ρ : PartialMatching m n) {i : Fin m} {j : Fin n}
    (hj : ∀ i', ρ.toFun i' ≠ some j) : (ρ.insert i j hj).dom = Insert.insert i ρ.dom := by
  ext k
  simp only [mem_dom_iff, Finset.mem_insert]
  by_cases hki : k = i
  · subst hki; simp
  · simp [insert_toFun_ne ρ hj hki, hki]

theorem size_insert (ρ : PartialMatching m n) {i : Fin m} {j : Fin n}
    (hi : ρ.toFun i = none) (hj : ∀ i', ρ.toFun i' ≠ some j) :
    (ρ.insert i j hj).size = ρ.size + 1 := by
  rw [size, size, dom_insert, card_insert_of_notMem (notMem_dom_iff.mpr hi)]

theorem card_freeHoles_insert (ρ : PartialMatching m n) {i : Fin m} {j : Fin n}
    (hi : ρ.toFun i = none) (hj : ∀ i', ρ.toFun i' ≠ some j) :
    (ρ.insert i j hj).freeHoles.card = ρ.freeHoles.card - 1 := by
  have h1 := ρ.card_freeHoles_add_size
  have h2 := (ρ.insert i j hj).card_freeHoles_add_size
  have h3 := ρ.size_insert hi hj
  omega

/-- Erasing pigeon `i` from a partial matching. -/
@[expose] def erase (ρ : PartialMatching m n) (i : Fin m) : PartialMatching m n where
  toFun := Function.update ρ.toFun i none
  inj := by
    intro i₁ i₂ j h₁ h₂
    by_cases h1 : i₁ = i
    · subst h1; simp at h₁
    · by_cases h2 : i₂ = i
      · subst h2; simp at h₂
      · rw [Function.update_of_ne h1] at h₁
        rw [Function.update_of_ne h2] at h₂
        exact ρ.inj h₁ h₂

@[simp] theorem erase_toFun_self (ρ : PartialMatching m n) (i : Fin m) :
    (ρ.erase i).toFun i = none := by
  simp [erase]

theorem erase_toFun_ne (ρ : PartialMatching m n) {i i' : Fin m} (hne : i' ≠ i) :
    (ρ.erase i).toFun i' = ρ.toFun i' := by
  simp [erase, hne]

theorem dom_erase (ρ : PartialMatching m n) (i : Fin m) : (ρ.erase i).dom = ρ.dom.erase i := by
  ext k
  simp only [mem_dom_iff, Finset.mem_erase]
  by_cases hki : k = i
  · subst hki; simp
  · simp [erase_toFun_ne ρ hki, hki]

theorem size_erase (ρ : PartialMatching m n) {i : Fin m} (hi : i ∈ ρ.dom) :
    (ρ.erase i).size = ρ.size - 1 := by
  rw [size, size, dom_erase, card_erase_of_mem hi]

theorem card_freeHoles_erase (ρ : PartialMatching m n) {i : Fin m} (hi : i ∈ ρ.dom) :
    (ρ.erase i).freeHoles.card = ρ.freeHoles.card + 1 := by
  have h1 := ρ.card_freeHoles_add_size
  have h2 := (ρ.erase i).card_freeHoles_add_size
  have h3 := ρ.size_erase hi
  have hpos : 1 ≤ ρ.size := card_pos.mpr ⟨i, hi⟩
  omega

theorem erase_insert (ρ : PartialMatching m n) {i : Fin m} {j : Fin n}
    (hi : ρ.toFun i = none) (hj : ∀ i', ρ.toFun i' ≠ some j) :
    (ρ.insert i j hj).erase i = ρ := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [hi]
  · simp [erase_toFun_ne _ hki, insert_toFun_ne _ _ hki]

theorem insert_erase (ρ : PartialMatching m n) {i : Fin m} {j : Fin n}
    (hij : ρ.toFun i = some j) (hj : ∀ i', (ρ.erase i).toFun i' ≠ some j) :
    (ρ.erase i).insert i j hj = ρ := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · simp [insert_toFun_ne _ _ hki, erase_toFun_ne _ hki]

/-! ### Extension order, consistency, and union -/

/-- `σ` extends `ρ` when every pair matched by `ρ` is matched identically by `σ`. -/
@[expose] def Extends (σ ρ : PartialMatching m n) : Prop :=
  ∀ i j, ρ.toFun i = some j → σ.toFun i = some j

instance (σ ρ : PartialMatching m n) : Decidable (σ.Extends ρ) := by
  unfold Extends; infer_instance

theorem Extends.refl (ρ : PartialMatching m n) : ρ.Extends ρ :=
  fun _ _ h => h

theorem Extends.trans {τ σ ρ : PartialMatching m n} (h₁ : τ.Extends σ) (h₂ : σ.Extends ρ) :
    τ.Extends ρ :=
  fun i j h => h₁ i j (h₂ i j h)

theorem extends_empty (ρ : PartialMatching m n) : ρ.Extends empty :=
  fun _ _ h => by cases h

theorem Extends.dom_subset {σ ρ : PartialMatching m n} (h : σ.Extends ρ) : ρ.dom ⊆ σ.dom := by
  intro i hi
  obtain ⟨j, hj⟩ := mem_dom_iff.mp hi
  exact mem_dom_iff.mpr ⟨j, h i j hj⟩

theorem extends_insert {ρ : PartialMatching m n} {i : Fin m} {j : Fin n}
    (hi : ρ.toFun i = none) (hj : ∀ i', ρ.toFun i' ≠ some j) :
    (ρ.insert i j hj).Extends ρ := by
  intro i' j' h'
  have hne : i' ≠ i := fun heq => by rw [heq, hi] at h'; cases h'
  rw [insert_toFun_ne ρ hj hne, h']

private theorem Extends.insert_mono {σ ρ : PartialMatching m n} (h : σ.Extends ρ)
    {i : Fin m} {j : Fin n}
    (hjσ : ∀ i', σ.toFun i' ≠ some j) (hjρ : ∀ i', ρ.toFun i' ≠ some j) :
    (σ.insert i j hjσ).Extends (ρ.insert i j hjρ) := by
  intro i' j' h'
  by_cases hne : i' = i
  · subst hne
    rw [insert_toFun_self] at h' ⊢
    exact h'
  · rw [insert_toFun_ne _ _ hne] at h' ⊢
    exact h i' j' h'

/-- If `σ` extends `ρ` and maps `i` to `j`, then `σ` extends `ρ.insert i j hjρ`. -/
theorem Extends.of_insert_eq {σ ρ : PartialMatching m n} (h : σ.Extends ρ)
    {i : Fin m} {j : Fin n} (hjρ : ∀ i', ρ.toFun i' ≠ some j) (hij : σ.toFun i = some j) :
    σ.Extends (ρ.insert i j hjρ) := by
  intro i' j' h'
  by_cases hne : i' = i
  · subst hne
    rw [insert_toFun_self] at h'
    exact hij.trans h'
  · rw [insert_toFun_ne _ _ hne] at h'
    exact h i' j' h'

private theorem Extends.erase_of_notMem {σ ρ : PartialMatching m n} (h : σ.Extends ρ) {i : Fin m}
    (hi : ρ.toFun i = none) : (σ.erase i).Extends ρ := by
  intro i' j' h'
  have hne : i' ≠ i := fun heq => by rw [heq, hi] at h'; cases h'
  rw [erase_toFun_ne _ hne]
  exact h i' j' h'

/-- Two partial matchings are *consistent* when their union is still a partial bijection. -/
@[expose] def Consistent (ρ σ : PartialMatching m n) : Prop :=
  ∀ i₁ i₂ j₁ j₂, ρ.toFun i₁ = some j₁ → σ.toFun i₂ = some j₂ → (i₁ = i₂ ↔ j₁ = j₂)

instance (ρ σ : PartialMatching m n) : Decidable (Consistent ρ σ) := by
  unfold Consistent; infer_instance

theorem Consistent.symm {ρ σ : PartialMatching m n} (h : Consistent ρ σ) : Consistent σ ρ :=
  fun i₁ i₂ j₁ j₂ h₁ h₂ =>
    ⟨fun hi => ((h i₂ i₁ j₂ j₁ h₂ h₁).mp hi.symm).symm,
      fun hj => ((h i₂ i₁ j₂ j₁ h₂ h₁).mpr hj.symm).symm⟩

theorem Consistent.of_extends {τ ρ σ : PartialMatching m n} (h₁ : τ.Extends ρ) (h₂ : τ.Extends σ) :
    Consistent ρ σ := by
  intro i₁ i₂ j₁ j₂ hρ hσ
  have t₁ := h₁ i₁ j₁ hρ
  have t₂ := h₂ i₂ j₂ hσ
  exact ⟨fun hi => Option.some.inj (t₁.symm.trans (hi ▸ t₂)),
    fun hj => τ.inj t₁ (hj ▸ t₂)⟩

theorem Consistent.mono_left {ρ' ρ σ : PartialMatching m n} (h : Consistent ρ' σ)
    (hext : ρ'.Extends ρ) : Consistent ρ σ :=
  fun i₁ i₂ j₁ j₂ h₁ h₂ => h i₁ i₂ j₁ j₂ (hext i₁ j₁ h₁) h₂

/-- Union of two consistent partial matchings. -/
@[expose] def union (ρ σ : PartialMatching m n) (h : Consistent ρ σ) : PartialMatching m n where
  toFun := fun i => (ρ.toFun i).orElse fun _ => σ.toFun i
  inj := by
    intro i₁ i₂ j h₁ h₂
    cases hr1 : ρ.toFun i₁ <;> cases hr2 : ρ.toFun i₂
    · simp only [hr1, Option.orElse_none] at h₁
      simp only [hr2, Option.orElse_none] at h₂
      exact σ.inj h₁ h₂
    · simp only [hr1, Option.orElse_none] at h₁
      simp only [hr2, Option.orElse_some] at h₂
      injection h₂ with h2eq
      exact ((h i₂ i₁ _ j hr2 h₁).mpr h2eq).symm
    · simp only [hr1, Option.orElse_some] at h₁
      simp only [hr2, Option.orElse_none] at h₂
      injection h₁ with h1eq
      exact (h i₁ i₂ _ j hr1 h₂).mpr h1eq
    · simp only [hr1, Option.orElse_some] at h₁
      simp only [hr2, Option.orElse_some] at h₂
      injection h₁ with h1eq
      injection h₂ with h2eq
      exact ρ.inj (h1eq ▸ hr1) (h2eq ▸ hr2)

theorem extends_union_left (ρ σ : PartialMatching m n) (h : Consistent ρ σ) :
    (ρ.union σ h).Extends ρ := by
  intro i j hij
  simp [union, hij]

theorem extends_union_right (ρ σ : PartialMatching m n) (h : Consistent ρ σ) :
    (ρ.union σ h).Extends σ := by
  intro i j hij
  cases hr : ρ.toFun i with
  | none => simp [union, hr, hij]
  | some j' =>
    have heq : j' = j := (h i i j' j hr hij).mp rfl
    simp [union, hr, heq]

theorem union_extends_iff {τ ρ σ : PartialMatching m n} (h : Consistent ρ σ) :
    τ.Extends (ρ.union σ h) ↔ τ.Extends ρ ∧ τ.Extends σ := by
  refine ⟨fun ht => ⟨ht.trans (extends_union_left ρ σ h), ht.trans (extends_union_right ρ σ h)⟩,
    fun ⟨h₁, h₂⟩ i j hij => ?_⟩
  cases hr : ρ.toFun i with
  | none =>
    simp only [union, hr, Option.orElse_none] at hij
    exact h₂ i j hij
  | some j' =>
    simp only [union, hr, Option.orElse_some, Option.some.injEq] at hij
    exact h₁ i j (hij ▸ hr)

theorem consistent_iff_exists_extends (ρ σ : PartialMatching m n) :
    Consistent ρ σ ↔ ∃ τ : PartialMatching m n, τ.Extends ρ ∧ τ.Extends σ :=
  ⟨fun h => ⟨ρ.union σ h, extends_union_left ρ σ h, extends_union_right ρ σ h⟩,
    fun ⟨_, h₁, h₂⟩ => Consistent.of_extends h₁ h₂⟩

/-! ### Exact counting of matching extensions -/

/-- Extensions of `ρ` leaving exactly `ℓ` holes unmatched. -/
@[expose] def extensions (ρ : PartialMatching m n) (ℓ : ℕ) : Finset (PartialMatching m n) :=
  Finset.univ.filter fun σ => σ.Extends ρ ∧ σ.freeHoles.card = ℓ

theorem mem_extensions_iff {ρ σ : PartialMatching m n} {ℓ : ℕ} :
    σ ∈ extensions ρ ℓ ↔ σ.Extends ρ ∧ σ.freeHoles.card = ℓ := by
  simp [extensions]

/-- Every partial matching extends to one with any smaller number `ℓ ≤ ρ.freeHoles.card` of free
holes whenever `n ≤ m`. -/
theorem extensions_nonempty (hm : n ≤ m) (ρ : PartialMatching m n) {ℓ : ℕ}
    (hℓ : ℓ ≤ ρ.freeHoles.card) : (extensions ρ ℓ).Nonempty := by
  induction hd : ρ.freeHoles.card - ℓ generalizing ρ with
  | zero =>
    exact ⟨ρ, mem_extensions_iff.mpr ⟨Extends.refl ρ, by omega⟩⟩
  | succ k ih =>
    have hpos : 0 < ρ.freeHoles.card := by omega
    have hppos : 0 < ρ.freePigeons.card := by
      rw [card_freePigeons_eq hm]; omega
    obtain ⟨i, hi⟩ := card_pos.mp hppos
    obtain ⟨j, hj⟩ := card_pos.mp hpos
    have hi' : ρ.toFun i = none := mem_freePigeons_iff.mp hi
    have hj' : ∀ i', ρ.toFun i' ≠ some j := mem_freeHoles_iff.mp hj
    let ρ' := ρ.insert i j hj'
    have hfree' : ρ'.freeHoles.card = ρ.freeHoles.card - 1 := card_freeHoles_insert ρ hi' hj'
    obtain ⟨σ, hσ⟩ := ih ρ' (by omega) (by omega)
    obtain ⟨hσext, hσcard⟩ := mem_extensions_iff.mp hσ
    exact ⟨σ, mem_extensions_iff.mpr ⟨hσext.trans (extends_insert hi' hj'), hσcard⟩⟩

/-- Bijection between single-pair insertions from `extensions ρ ℓ` and single-pair erasures from
`extensions ρ (ℓ - 1)`. -/
private theorem card_extensions_insert_bij {ρ : PartialMatching m n} {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) :
    ((extensions ρ ℓ).sigma fun σ => σ.freePigeons ×ˢ σ.freeHoles).card =
      ((extensions ρ (ℓ - 1)).sigma fun τ => τ.dom \ ρ.dom).card := by
  refine Finset.card_bij
    (fun x hx =>
      ⟨x.1.insert x.2.1 x.2.2 (mem_freeHoles_iff.mp (mem_product.mp (mem_sigma.mp hx).2).2),
        x.2.1⟩)
    ?_ ?_ ?_
  · intro ⟨σ, i, j⟩ hx
    obtain ⟨hσ, hij⟩ := mem_sigma.mp hx
    obtain ⟨hext, hfree⟩ := mem_extensions_iff.mp hσ
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    have hi' : σ.toFun i = none := mem_freePigeons_iff.mp hi
    have hj' : ∀ i', σ.toFun i' ≠ some j := mem_freeHoles_iff.mp hj
    refine mem_sigma.mpr ⟨mem_extensions_iff.mpr ⟨(extends_insert hi' hj').trans hext, ?_⟩,
      mem_sdiff.mpr ⟨mem_dom_iff.mpr ⟨j, insert_toFun_self σ hj'⟩,
        fun hiρ => (notMem_dom_iff.mpr hi') (hext.dom_subset hiρ)⟩⟩
    rw [card_freeHoles_insert σ hi' hj', hfree]
  · intro ⟨σ₁, i₁, j₁⟩ hx₁ ⟨σ₂, i₂, j₂⟩ hx₂ hEq
    have hfree {σ : PartialMatching m n} {i : Fin m} {j : Fin n}
        (hx : (⟨σ, i, j⟩ : Σ σ : PartialMatching m n, Fin m × Fin n) ∈
          (extensions ρ ℓ).sigma fun σ => σ.freePigeons ×ˢ σ.freeHoles) :
        σ.toFun i = none ∧ ∀ i', σ.toFun i' ≠ some j :=
      ⟨mem_freePigeons_iff.mp (mem_product.mp (mem_sigma.mp hx).2).1,
        mem_freeHoles_iff.mp (mem_product.mp (mem_sigma.mp hx).2).2⟩
    obtain ⟨hi₁', hj₁'⟩ := hfree hx₁
    obtain ⟨hi₂', hj₂'⟩ := hfree hx₂
    injection hEq with hτ hiEq
    subst hiEq
    have hjEq : j₁ = j₂ := by
      have := congrArg (fun τ : PartialMatching m n => τ.toFun i₁) hτ
      simpa only [insert_toFun_self, Option.some.injEq] using this
    subst hjEq
    have hσEq : σ₁ = σ₂ := by
      have := congrArg (fun τ : PartialMatching m n => τ.erase i₁) hτ
      simpa only [erase_insert σ₁ hi₁' hj₁', erase_insert σ₂ hi₂' hj₂'] using this
    subst hσEq
    rfl
  · intro ⟨τ, i⟩ hy
    obtain ⟨hτ, hi⟩ := mem_sigma.mp hy
    obtain ⟨hext, hfree⟩ := mem_extensions_iff.mp hτ
    obtain ⟨hiτ, hiρ⟩ := mem_sdiff.mp hi
    obtain ⟨j, hj⟩ := mem_dom_iff.mp hiτ
    have hfree_e : (τ.erase i).freeHoles.card = ℓ := by
      rw [card_freeHoles_erase τ hiτ, hfree]; omega
    have hj_e : ∀ i', (τ.erase i).toFun i' ≠ some j := by
      intro i' h'
      by_cases hne : i' = i
      · subst hne; simp at h'
      · rw [erase_toFun_ne τ hne] at h'
        exact hne (τ.inj h' hj)
    refine ⟨⟨τ.erase i, i, j⟩, mem_sigma.mpr ⟨mem_extensions_iff.mpr
      ⟨hext.erase_of_notMem (notMem_dom_iff.mp hiρ), hfree_e⟩,
      mem_product.mpr ⟨mem_freePigeons_iff.mpr (erase_toFun_self τ i),
        mem_freeHoles_iff.mpr hj_e⟩⟩, ?_⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
    exact insert_erase τ hj hj_e

/-- **Exact one-step extension counting identity**: double-counting single-pair insertions and
deletions between `extensions ρ ℓ` and `extensions ρ (ℓ - 1)`. -/
theorem card_extensions_sub_one_mul (hm : n ≤ m) {ρ : PartialMatching m n} {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ ρ.freeHoles.card) :
    (extensions ρ (ℓ - 1)).card * (ρ.freeHoles.card - ℓ + 1) =
      (extensions ρ ℓ).card * ((m - n + ℓ) * ℓ) := by
  have hS₁ : ((extensions ρ ℓ).sigma fun σ => σ.freePigeons ×ˢ σ.freeHoles).card =
      (extensions ρ ℓ).card * ((m - n + ℓ) * ℓ) := by
    rw [Finset.card_sigma]
    calc ∑ σ ∈ extensions ρ ℓ, (σ.freePigeons ×ˢ σ.freeHoles).card
        = ∑ _σ ∈ extensions ρ ℓ, ((m - n + ℓ) * ℓ) := by
          refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [Finset.card_product, σ.card_freePigeons_eq hm, (mem_extensions_iff.mp hσ).2]
      _ = (extensions ρ ℓ).card * ((m - n + ℓ) * ℓ) := by simp
  have hS₂ : ((extensions ρ (ℓ - 1)).sigma fun τ => τ.dom \ ρ.dom).card =
      (extensions ρ (ℓ - 1)).card * (ρ.freeHoles.card - ℓ + 1) := by
    rw [Finset.card_sigma]
    calc ∑ τ ∈ extensions ρ (ℓ - 1), (τ.dom \ ρ.dom).card
        = ∑ _τ ∈ extensions ρ (ℓ - 1), (ρ.freeHoles.card - ℓ + 1) := by
          refine Finset.sum_congr rfl fun τ hτ => ?_
          obtain ⟨hext, hfree⟩ := mem_extensions_iff.mp hτ
          rw [card_sdiff, inter_eq_left.mpr hext.dom_subset]
          have h1 := τ.card_freeHoles_add_size
          have h2 := ρ.card_freeHoles_add_size
          unfold size at h1 h2
          omega
      _ = (extensions ρ (ℓ - 1)).card * (ρ.freeHoles.card - ℓ + 1) := by simp
  rw [← hS₁, ← hS₂, card_extensions_insert_bij hℓ1]

/-- **`s`-step extension ratio bound** for `PHP^{n+1}_n`: fixing `s` additional matched pairs
shrinks the extension count by at most `(ℓ (ℓ + 1) / (ρ.freeHoles.card - ℓ + 1)) ^ s`. -/
theorem card_extensions_sub_mul_pow_le {ρ : PartialMatching (n + 1) n} {ℓ s : ℕ}
    (hs : s ≤ ℓ) (hℓ : ℓ ≤ ρ.freeHoles.card) :
    (extensions ρ (ℓ - s)).card * (ρ.freeHoles.card - ℓ + 1) ^ s ≤
      (extensions ρ ℓ).card * (ℓ * (ℓ + 1)) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := card_extensions_sub_one_mul (Nat.le_succ n) (ρ := ρ) (ℓ := ℓ - s)
      (by omega) (by omega)
    have hsub : ℓ - s - 1 = ℓ - (s + 1) := by omega
    rw [hsub] at hstep
    have h1 : ρ.freeHoles.card - ℓ + 1 ≤ ρ.freeHoles.card - (ℓ - s) + 1 := by omega
    have h2 : (n + 1 - n + (ℓ - s)) * (ℓ - s) ≤ ℓ * (ℓ + 1) := by
      have hdiff : n + 1 - n = 1 := by omega
      rw [hdiff]
      have ha : 1 + (ℓ - s) ≤ ℓ + 1 := by omega
      have hb : ℓ - s ≤ ℓ := Nat.sub_le ℓ s
      exact (Nat.mul_le_mul ha hb).trans_eq (mul_comm _ _)
    calc (extensions ρ (ℓ - (s + 1))).card * (ρ.freeHoles.card - ℓ + 1) ^ (s + 1)
        = (extensions ρ (ℓ - (s + 1))).card * (ρ.freeHoles.card - ℓ + 1) *
            (ρ.freeHoles.card - ℓ + 1) ^ s := by rw [pow_succ']; ring
      _ ≤ (extensions ρ (ℓ - (s + 1))).card * (ρ.freeHoles.card - (ℓ - s) + 1) *
            (ρ.freeHoles.card - ℓ + 1) ^ s :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      _ = (extensions ρ (ℓ - s)).card * ((n + 1 - n + (ℓ - s)) * (ℓ - s)) *
            (ρ.freeHoles.card - ℓ + 1) ^ s := by rw [hstep]
      _ = (extensions ρ (ℓ - s)).card * (ρ.freeHoles.card - ℓ + 1) ^ s *
            ((n + 1 - n + (ℓ - s)) * (ℓ - s)) := by ring
      _ ≤ (extensions ρ ℓ).card * (ℓ * (ℓ + 1)) ^ s * (ℓ * (ℓ + 1)) :=
          Nat.mul_le_mul (ih (by omega)) h2
      _ = (extensions ρ ℓ).card * (ℓ * (ℓ + 1)) ^ (s + 1) := by rw [pow_succ]; ring

end PartialMatching

/-! ### Matching decision trees (`PHP`-trees) -/

/-- A pigeon-and-hole matching decision tree on `m` pigeons and `n` holes. Internal nodes query
which hole a pigeon occupies (`queryPigeon`) or which pigeon occupies a hole (`queryHole`). -/
inductive MatchingTree (m n : ℕ) where
  /-- Leaf carrying a Boolean truth value. -/
  | leaf (b : Bool)
  | /-- Query pigeon `i`, branching on all holes `j : Fin n`. -/
    queryPigeon (i : Fin m) (branch : Fin n → MatchingTree m n)
  | /-- Query hole `j`, branching on all pigeons `i : Fin m`. -/
    queryHole (j : Fin n) (branch : Fin m → MatchingTree m n)

namespace MatchingTree

variable {m n : ℕ}

/-- Height (maximum query depth) of a matching decision tree. -/
@[expose] def height : MatchingTree m n → ℕ
  | .leaf _ => 0
  | .queryPigeon _ f => 1 + Finset.univ.sup fun j => (f j).height
  | .queryHole _ f => 1 + Finset.univ.sup fun i => (f i).height

@[simp] theorem height_leaf (b : Bool) : (leaf b : MatchingTree m n).height = 0 := rfl

private theorem height_le_queryPigeon (i : Fin m) (f : Fin n → MatchingTree m n) (j : Fin n) :
    1 + (f j).height ≤ (queryPigeon i f).height :=
  Nat.add_le_add_left (Finset.le_sup (f := fun k => (f k).height) (mem_univ j)) 1

private theorem height_le_queryHole (j : Fin n) (f : Fin m → MatchingTree m n) (i : Fin m) :
    1 + (f i).height ≤ (queryHole j f).height :=
  Nat.add_le_add_left (Finset.le_sup (f := fun k => (f k).height) (mem_univ i)) 1

/-- Negate every leaf value of a matching decision tree. -/
@[expose] def neg : MatchingTree m n → MatchingTree m n
  | .leaf b => .leaf (!b)
  | .queryPigeon i f => .queryPigeon i fun j => (f j).neg
  | .queryHole j f => .queryHole j fun i => (f i).neg

@[simp] theorem height_neg (T : MatchingTree m n) : T.neg.height = T.height := by
  induction T with
  | leaf _ => rfl
  | queryPigeon _ f ih =>
    simp only [neg, height]
    congr 1
    exact Finset.sup_congr rfl fun j _ => ih j
  | queryHole _ f ih =>
    simp only [neg, height]
    congr 1
    exact Finset.sup_congr rfl fun i _ => ih i

@[simp] theorem neg_neg (T : MatchingTree m n) : T.neg.neg = T := by
  induction T with
  | leaf b => simp [neg]
  | queryPigeon i f ih => simp [neg, funext ih]
  | queryHole j f ih => simp [neg, funext ih]

/-- All leaves `(π, b)` reached by evaluating `T` starting from a partial matching `ρ` along valid
free extensions. -/
@[expose] def leaves (ρ : PartialMatching m n) :
    MatchingTree m n → List (PartialMatching m n × Bool)
  | .leaf b => [(ρ, b)]
  | .queryPigeon i f =>
    match ρ.toFun i with
    | some j => leaves ρ (f j)
    | none =>
      (List.finRange n).flatMap fun j =>
        if hj : ∀ i', ρ.toFun i' ≠ some j then leaves (ρ.insert i j hj) (f j) else []
  | .queryHole j f =>
    if hj : ∀ i', ρ.toFun i' ≠ some j then
      (List.finRange m).flatMap fun i =>
        if ρ.toFun i = none then leaves (ρ.insert i j hj) (f i) else []
    else
      match ρ.inv j with
      | some i => leaves ρ (f i)
      | none => []

private theorem leaves_queryHole_free {ρ : PartialMatching m n} {j : Fin n}
    {f : Fin m → MatchingTree m n} (hj : ∀ i', ρ.toFun i' ≠ some j) :
    leaves ρ (.queryHole j f) =
      (List.finRange m).flatMap fun i =>
        if ρ.toFun i = none then leaves (ρ.insert i j hj) (f i) else [] := by
  conv_lhs => unfold leaves
  split_ifs
  rfl

private theorem leaves_queryHole_matched {ρ : PartialMatching m n} {i : Fin m} {j : Fin n}
    {f : Fin m → MatchingTree m n} (hij : ρ.toFun i = some j) :
    leaves ρ (.queryHole j f) = leaves ρ (f i) := by
  have hnot : ¬ ∀ i', ρ.toFun i' ≠ some j := fun h => h i hij
  have hinv : ρ.inv j = some i := ρ.inv_eq_some_iff.mpr hij
  conv_lhs => unfold leaves
  split_ifs
  rw [hinv]

@[simp] theorem leaves_leaf (ρ : PartialMatching m n) (b : Bool) :
    leaves ρ (.leaf b) = [(ρ, b)] := rfl

theorem leaves_neg (ρ : PartialMatching m n) (T : MatchingTree m n) :
    leaves ρ T.neg = (leaves ρ T).map fun p => (p.1, !p.2) := by
  induction T generalizing ρ with
  | leaf b => rfl
  | queryPigeon i f ih =>
    unfold neg leaves
    cases h : ρ.toFun i with
    | some j => exact ih j ρ
    | none =>
      rw [List.map_flatMap]
      refine List.flatMap_congr fun j _ => ?_
      split_ifs with hj
      · exact ih j _
      · rfl
  | queryHole j f ih =>
    unfold neg leaves
    split_ifs with hj
    · rw [List.map_flatMap]
      refine List.flatMap_congr fun i _ => ?_
      split_ifs with hi
      · exact ih i _
      · rfl
    · cases h : ρ.inv j with
      | some i => exact ih i ρ
      | none => rfl

private theorem extends_and_size_le_insert_step {ρ π : PartialMatching m n} {i : Fin m} {j : Fin n}
    {h h' : ℕ} (hi : ρ.toFun i = none) (hj : ∀ i', ρ.toFun i' ≠ some j)
    (hstep : π.Extends (ρ.insert i j hj) ∧ π.size ≤ (ρ.insert i j hj).size + h)
    (hh : 1 + h ≤ h') :
    π.Extends ρ ∧ π.size ≤ ρ.size + h' := by
  refine ⟨hstep.1.trans (PartialMatching.extends_insert hi hj), ?_⟩
  rw [PartialMatching.size_insert ρ hi hj] at hstep
  omega

/-- Every leaf `(π, b)` of `T` above `ρ` extends `ρ` by at most `T.height` matched pairs. -/
theorem extends_and_size_le_of_mem_leaves {ρ π : PartialMatching m n} {T : MatchingTree m n}
    {b : Bool} (hmem : (π, b) ∈ leaves ρ T) :
    π.Extends ρ ∧ π.size ≤ ρ.size + T.height := by
  induction T generalizing ρ with
  | leaf b' =>
    simp only [leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, -⟩ := hmem
    exact ⟨.refl π, Nat.le_add_right _ _⟩
  | queryPigeon i f ih =>
    unfold leaves at hmem
    cases hi : ρ.toFun i with
    | some j =>
      rw [hi] at hmem
      obtain ⟨hext, hsz⟩ := ih j hmem
      have hfj := height_le_queryPigeon i f j
      exact ⟨hext, by omega⟩
    | none =>
      rw [hi] at hmem
      obtain ⟨j, -, hjmem⟩ := List.mem_flatMap.mp hmem
      split_ifs at hjmem with hj
      · exact extends_and_size_le_insert_step hi hj (ih j hjmem) (height_le_queryPigeon i f j)
      · cases hjmem
  | queryHole j f ih =>
    by_cases hj : ∀ i', ρ.toFun i' ≠ some j
    · rw [leaves_queryHole_free hj] at hmem
      obtain ⟨i, -, himem⟩ := List.mem_flatMap.mp hmem
      split_ifs at himem with hi
      · exact extends_and_size_le_insert_step hi hj (ih i himem) (height_le_queryHole j f i)
      · cases himem
    · push Not at hj
      obtain ⟨i, hij⟩ := hj
      rw [leaves_queryHole_matched hij] at hmem
      obtain ⟨hext, hsz⟩ := ih i hmem
      have hfi := height_le_queryHole j f i
      exact ⟨hext, by omega⟩

private theorem exists_mem_leaves_queryHole_of_extends {ρ σ π : PartialMatching m n}
    {j : Fin n} {f : Fin m → MatchingTree m n} {b : Bool}
    (hσρ : σ.Extends ρ) (hmem : (π, b) ∈ leaves σ (.queryHole j f))
    (ih : ∀ i {ρ' σ' : PartialMatching m n}, σ'.Extends ρ' → (π, b) ∈ leaves σ' (f i) →
      ∃ π₀, (π₀, b) ∈ leaves ρ' (f i) ∧ π.Extends π₀) :
    ∃ π₀, (π₀, b) ∈ leaves ρ (.queryHole j f) ∧ π.Extends π₀ := by
  by_cases hjρ : ∀ i', ρ.toFun i' ≠ some j
  · by_cases hjσ : ∀ i', σ.toFun i' ≠ some j
    · rw [leaves_queryHole_free hjσ] at hmem
      obtain ⟨i, -, himem⟩ := List.mem_flatMap.mp hmem
      split_ifs at himem with hσi
      · have hρi : ρ.toFun i = none := by
          cases h : ρ.toFun i with
          | none => rfl
          | some j' =>
            have := hσρ i j' h
            rw [hσi] at this; cases this
        obtain ⟨π₀, hπ₀, hext⟩ := ih i (hσρ.insert_mono hjσ hjρ) himem
        rw [leaves_queryHole_free hjρ]
        refine ⟨π₀, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩, hext⟩
        simp only [hρi, ↓reduceIte]
        exact hπ₀
      · cases himem
    · push Not at hjσ
      obtain ⟨i, hσi⟩ := hjσ
      rw [leaves_queryHole_matched hσi] at hmem
      have hρi : ρ.toFun i = none := by
        cases h : ρ.toFun i with
        | none => rfl
        | some j' =>
          have h1 := hσρ i j' h
          rw [hσi] at h1
          injection h1 with hjj'
          exact absurd (hjj' ▸ h) (hjρ i)
      obtain ⟨π₀, hπ₀, hext⟩ := ih i (hσρ.of_insert_eq hjρ hσi) hmem
      rw [leaves_queryHole_free hjρ]
      refine ⟨π₀, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩, hext⟩
      simp only [hρi, ↓reduceIte]
      exact hπ₀
  · push Not at hjρ
    obtain ⟨i, hρi⟩ := hjρ
    have hσi : σ.toFun i = some j := hσρ i j hρi
    rw [leaves_queryHole_matched hσi] at hmem
    rw [leaves_queryHole_matched hρi]
    exact ih i hσρ hmem

/-- **Monotonicity of leaves under restriction**: every leaf of `T` above an extension `σ ⊇ ρ`
extends some leaf of `T` above `ρ` with the same Boolean label. -/
theorem exists_mem_leaves_of_mem_leaves_of_extends {ρ σ π : PartialMatching m n}
    {T : MatchingTree m n} {b : Bool} (hσρ : σ.Extends ρ) (hmem : (π, b) ∈ leaves σ T) :
    ∃ π₀, (π₀, b) ∈ leaves ρ T ∧ π.Extends π₀ := by
  induction T generalizing ρ σ with
  | leaf b' =>
    simp only [leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem ⊢
    obtain ⟨rfl, rfl⟩ := hmem
    exact ⟨ρ, ⟨rfl, rfl⟩, hσρ⟩
  | queryPigeon i f ih =>
    unfold leaves at hmem ⊢
    cases hρi : ρ.toFun i with
    | some j =>
      have hσi : σ.toFun i = some j := hσρ i j hρi
      rw [hσi] at hmem
      exact ih j hσρ hmem
    | none =>
      cases hσi : σ.toFun i with
      | some j =>
        rw [hσi] at hmem
        have hjρ : ∀ i', ρ.toFun i' ≠ some j := fun i' h' => by
          have := σ.inj (hσρ i' j h') hσi
          rw [this, hρi] at h'
          cases h'
        obtain ⟨π₀, hπ₀, hext⟩ := ih j (hσρ.of_insert_eq hjρ hσi) hmem
        refine ⟨π₀, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩, hext⟩
        split_ifs
        exact hπ₀
      | none =>
        rw [hσi] at hmem
        obtain ⟨j, -, hjmem⟩ := List.mem_flatMap.mp hmem
        split_ifs at hjmem with hjσ
        · have hjρ : ∀ i', ρ.toFun i' ≠ some j := fun i' h' => hjσ i' (hσρ i' j h')
          obtain ⟨π₀, hπ₀, hext⟩ := ih j (hσρ.insert_mono hjσ hjρ) hjmem
          refine ⟨π₀, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩, hext⟩
          split_ifs
          exact hπ₀
        · cases hjmem
  | queryHole j f ih =>
    exact exists_mem_leaves_queryHole_of_extends hσρ hmem fun i _ _ hExt h => ih i hExt h

/-- **Determinism below a leaf**: if `(π, b)` is a leaf of `T` above `ρ` and `τ` extends `π`, then
evaluating `T` at `τ` deterministically produces `[(τ, b)]`. -/
theorem leaves_of_extends_mem_leaves {ρ π τ : PartialMatching m n} {T : MatchingTree m n}
    {b : Bool} (hmem : (π, b) ∈ leaves ρ T) (hτπ : τ.Extends π) :
    leaves τ T = [(τ, b)] := by
  induction T generalizing ρ with
  | leaf b' =>
    simp only [leaves_leaf, List.mem_singleton, Prod.mk.injEq] at hmem ⊢
    exact congrArg (fun x => [(τ, x)]) hmem.2.symm
  | queryPigeon i f ih =>
    unfold leaves at hmem ⊢
    cases hρi : ρ.toFun i with
    | some j =>
      rw [hρi] at hmem
      have hπρ := (extends_and_size_le_of_mem_leaves hmem).1
      rw [hτπ i j (hπρ i j hρi)]
      exact ih j hmem
    | none =>
      rw [hρi] at hmem
      obtain ⟨j, -, hjmem⟩ := List.mem_flatMap.mp hmem
      split_ifs at hjmem with hj
      · have hπext := (extends_and_size_le_of_mem_leaves hjmem).1
        have hτi : τ.toFun i = some j :=
          hτπ i j (hπext i j (PartialMatching.insert_toFun_self ρ hj))
        rw [hτi]
        exact ih j hjmem
      · cases hjmem
  | queryHole j f ih =>
    by_cases hjρ : ∀ i', ρ.toFun i' ≠ some j
    · rw [leaves_queryHole_free hjρ] at hmem
      obtain ⟨i, -, himem⟩ := List.mem_flatMap.mp hmem
      split_ifs at himem with hi
      · have hπext := (extends_and_size_le_of_mem_leaves himem).1
        have hτi : τ.toFun i = some j :=
          hτπ i j (hπext i j (PartialMatching.insert_toFun_self ρ hjρ))
        rw [leaves_queryHole_matched hτi]
        exact ih i himem
      · cases himem
    · push Not at hjρ
      obtain ⟨i, hρi⟩ := hjρ
      rw [leaves_queryHole_matched hρi] at hmem
      have hπρ := (extends_and_size_le_of_mem_leaves hmem).1
      have hτi : τ.toFun i = some j := hτπ i j (hπρ i j hρi)
      rw [leaves_queryHole_matched hτi]
      exact ih i hmem

/-- **Nonemptiness of leaves**: whenever `n ≤ m` and `T.height ≤ ρ.freeHoles.card`, evaluating `T`
from `ρ` reaches at least one valid leaf `(π, b)`. -/
theorem exists_mem_leaves_of_height_le (hm : n ≤ m) {ρ : PartialMatching m n}
    {T : MatchingTree m n} (hh : T.height ≤ ρ.freeHoles.card) :
    ∃ π b, (π, b) ∈ leaves ρ T := by
  induction T generalizing ρ with
  | leaf b => exact ⟨ρ, b, by simp⟩
  | queryPigeon i f ih =>
    unfold leaves
    cases hi : ρ.toFun i with
    | some j =>
      have hfj := height_le_queryPigeon i f j
      exact ih j (by omega)
    | none =>
      have hpos : 0 < ρ.freeHoles.card := by
        rw [height] at hh; omega
      obtain ⟨j, hj⟩ := card_pos.mp hpos
      have hj' : ∀ i', ρ.toFun i' ≠ some j := PartialMatching.mem_freeHoles_iff.mp hj
      have hfj : (f j).height ≤ (ρ.insert i j hj').freeHoles.card := by
        rw [PartialMatching.card_freeHoles_insert ρ hi hj']
        have hle := height_le_queryPigeon i f j
        omega
      obtain ⟨π, b, hmem⟩ := ih j hfj
      refine ⟨π, b, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
      split_ifs
      exact hmem
  | queryHole j f ih =>
    by_cases hj : ∀ i', ρ.toFun i' ≠ some j
    · have hpos : 0 < ρ.freePigeons.card := by
        rw [ρ.card_freePigeons_eq hm]
        rw [height] at hh
        omega
      obtain ⟨i, hi⟩ := card_pos.mp hpos
      have hi' : ρ.toFun i = none := PartialMatching.mem_freePigeons_iff.mp hi
      have hfi : (f i).height ≤ (ρ.insert i j hj).freeHoles.card := by
        rw [PartialMatching.card_freeHoles_insert ρ hi' hj]
        have hle := height_le_queryHole j f i
        omega
      obtain ⟨π, b, hmem⟩ := ih i hfi
      rw [leaves_queryHole_free hj]
      refine ⟨π, b, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩⟩
      simp only [hi', ↓reduceIte]
      exact hmem
    · push Not at hj
      obtain ⟨i, hij⟩ := hj
      rw [leaves_queryHole_matched hij]
      have hfi := height_le_queryHole j f i
      exact ih i (by omega)

/-- A matching decision tree `T` is *valid* above `ρ` when every leaf reached from `ρ` evaluates to
`true`. -/
@[expose] def IsValid (ρ : PartialMatching m n) (T : MatchingTree m n) : Prop :=
  ∀ π b, (π, b) ∈ leaves ρ T → b = true

theorem IsValid.mono {ρ σ : PartialMatching m n} {T : MatchingTree m n}
    (h : T.IsValid ρ) (hσρ : σ.Extends ρ) : T.IsValid σ := by
  intro π b hmem
  obtain ⟨π₀, hπ₀, -⟩ := exists_mem_leaves_of_mem_leaves_of_extends hσρ hmem
  exact h π₀ b hπ₀

theorem not_isValid_leaf_false (ρ : PartialMatching m n) :
    ¬ (leaf false : MatchingTree m n).IsValid ρ := by
  intro h
  have := h ρ false (by simp)
  cases this

end MatchingTree

end Cslib.Logic.PL.PHP
