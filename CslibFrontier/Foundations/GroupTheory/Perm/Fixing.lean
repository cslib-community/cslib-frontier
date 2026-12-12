/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib `Data/Fintype/Perm.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Function
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype

/-!
# Counting the permutations that fix a set

The permutations of a finite type `α` that fix every point of a set `U` are the permutations of
the complement of `U`, so there are `(#α - #U)!` of them
(`Equiv.Perm.card_filter_forall_eq_self`). More generally, if `f` is injective on `U`, then
`(#α - #U)!` permutations agree with `f` on `U`: composing with one such permutation `τ`
(`Equiv.extendSubtype`) matches them with the permutations fixing `U`.

## Main results

* `Equiv.Perm.card_filter_forall_eq_self`: `(#α - #U)!` permutations fix every point of `U`.
* `Equiv.Perm.card_filter_forall_eq_of_injOn`: `(#α - #U)!` permutations agree on `U` with a
  function injective on `U`.
* `Equiv.Perm.card_filter_forall_embedding_eq`: `(#α - #β)!` permutations map an embedding `x` to
  an embedding `y`.
* `Equiv.Perm.card_filter_forall_mem_eq`: `(#B).descFactorial (#A) * (#α - #A)!` permutations map
  a set `A` into a set `B`.
-/

public section

open Finset
open scoped Nat

namespace Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The permutations fixing a set** of a finite type `α` number `(#α - #U)!`. -/
theorem card_filter_forall_eq_self (U : Finset α) :
    #{τ : Perm α | ∀ u ∈ U, τ u = u} = (Fintype.card α - U.card)! := by
  rw [← Fintype.card_subtype]
  calc Fintype.card {τ : Perm α // ∀ u ∈ U, τ u = u}
      = Fintype.card (Perm {a : α // a ∉ U}) :=
        Fintype.card_congr ((Equiv.subtypeEquivRight fun τ => by
          simp only [not_not]).trans (Perm.subtypeEquivSubtypePerm (· ∉ U)).symm)
    _ = (Fintype.card α - U.card)! := by
        rw [Fintype.card_perm, Fintype.card_subtype, filter_not, card_sdiff_of_subset
          (subset_univ _), filter_mem_eq_inter, univ_inter, card_univ]

/-- **The permutations extending an injective map** on a set `U` of a finite type `α` number
`(#α - #U)!`. -/
theorem card_filter_forall_eq_of_injOn (U : Finset α) (f : α → α) (hf : Set.InjOn f U) :
    #{σ : Perm α | ∀ u ∈ U, σ u = f u} = (Fintype.card α - U.card)! := by
  let e : {x // x ∈ U} ≃ {x // x ∈ U.image f} :=
    Equiv.ofBijective (fun x => ⟨f x, mem_image_of_mem f x.property⟩)
      ⟨fun a b h => Subtype.ext
        (hf a.property b.property (congrArg Subtype.val h)), fun ⟨y, hy⟩ => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        exact ⟨⟨x, hx⟩, rfl⟩⟩
  have hτ : ∀ u ∈ U, e.extendSubtype u = f u := fun u hu => extendSubtype_apply_of_mem e u hu
  rw [← card_filter_forall_eq_self U]
  refine card_equiv (Equiv.mulLeft e.extendSubtype⁻¹) fun σ => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulLeft, Perm.mul_apply]
  refine forall_congr' fun u => imp_congr_right fun hu => ?_
  rw [← hτ u hu]
  exact e.extendSubtype.symm_apply_eq.symm

/-- **The permutations mapping one embedding to another** (`∀ j, π (x j) = y j`) number
`(#α - #β)!`. -/
theorem card_filter_forall_embedding_eq {β : Type*} [Fintype β] (x y : β ↪ α) :
    #{π : Perm α | ∀ j : β, π (x j) = y j} = (Fintype.card α - Fintype.card β)! := by
  classical
  let U : Finset α := Finset.univ.image x
  let f : α → α := Function.extend x y id
  have hfx : ∀ j : β, f (x j) = y j := fun j => x.injective.extend_apply y id j
  have hfinj : Set.InjOn f U := by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := mem_image.1 hb
    rw [hfx i, hfx j] at hab
    exact congrArg x (y.injective hab)
  have hcard := card_filter_forall_eq_of_injOn U f hfinj
  rw [Finset.card_image_of_injective _ x.injective, Finset.card_univ] at hcard
  rw [← hcard]
  congr 1
  ext π
  simp only [mem_filter, mem_univ, true_and, U, mem_image]
  exact ⟨fun h _ ⟨j, hj⟩ => hj ▸ (h j).trans (hfx j).symm,
    fun h j => (h (x j) ⟨j, rfl⟩).trans (hfx j)⟩

/-- **The permutations mapping one set into another** (`∀ x ∈ A, π x ∈ B`) number
`(#B).descFactorial (#A) * (#α - #A)!`. -/
theorem card_filter_forall_mem_eq (A B : Finset α) :
    #{π : Perm α | ∀ x ∈ A, π x ∈ B} =
      (#B).descFactorial (#A) * (Fintype.card α - #A)! := by
  classical
  let P := {π : Perm α // ∀ x ∈ A, π x ∈ B}
  let restrict : P → (A ↪ B) := fun π =>
    ⟨fun x => ⟨π.val x.val, π.property x.val x.property⟩, fun x y h =>
      Subtype.ext (π.val.injective (congrArg Subtype.val h))⟩
  have hfib : ∀ f : A ↪ B, Fintype.card {π : P // restrict π = f} =
      (Fintype.card α - #A)! := by
    intro f
    have hcard := card_filter_forall_embedding_eq
      (Function.Embedding.subtype (· ∈ A)) (f.trans (Function.Embedding.subtype (· ∈ B)))
    rw [Fintype.card_coe] at hcard
    rw [← hcard, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨⟨π, _⟩, hres⟩ =>
          ⟨π, fun x => congrArg (fun g : A ↪ B => (g x).val) hres⟩
        invFun := fun ⟨π, hπ⟩ =>
          ⟨⟨π, fun x hx =>
            have hfx : π x = (f ⟨x, hx⟩).val := hπ ⟨x, hx⟩
            hfx.symm ▸ (f ⟨x, hx⟩).property⟩,
            by ext x; exact hπ x⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have htot : Fintype.card P = ∑ f : A ↪ B, Fintype.card {π : P // restrict π = f} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun π => ⟨restrict π, ⟨π, rfl⟩⟩
        invFun := fun p => p.2.val
        left_inv := fun _ => rfl
        right_inv := fun ⟨f, ⟨π, h⟩⟩ => by subst h; rfl }
  rw [(Fintype.card_subtype (fun π : Perm α => ∀ x ∈ A, π x ∈ B)).symm, htot]
  simp only [hfib, sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_coe]
  rfl

end Equiv.Perm
