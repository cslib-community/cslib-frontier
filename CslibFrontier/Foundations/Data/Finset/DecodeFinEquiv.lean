/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin

/-!
# Decoding index lists through an equivalence into `Fin N`

Given an equivalence `e : α ≃ Fin N` and a list `S : List ℕ` of natural-number indices,
`Finset.decodeFinEquiv e S` is the `Finset α` consisting of all elements `t : α` whose index
`(e t).val` belongs to `S` (characterized by `Finset.mem_decodeFinEquiv`, with singleton decoding
`Finset.decodeFinEquiv_singleton`).

## Main definitions

* `Finset.decodeFinEquiv`: decode a list of natural-number indices into a `Finset α` through an
  equivalence `e : α ≃ Fin N`.

## Main results

* `Finset.image_decodeFinEquiv`: for bounded index lists, the image under `fun t => (e t).val` is
  `S.toFinset`.
* `Finset.card_decodeFinEquiv`: for duplicate-free bounded index lists, the cardinality equals
  `S.length`.
* `Finset.mem_iff_of_decodeFinEquiv_eq`: bounded lists with equal decodings have the same members.
* `Finset.exists_pairwise_decodeFinEquiv`: every `Finset α` is decoded from a strictly increasing
  bounded list of the same length.
-/

public section

namespace Finset

/-- Decode a list of natural-number indices into a `Finset α` through an equivalence
`e : α ≃ Fin N`, keeping every element whose image lies in `S`. -/
def decodeFinEquiv {α : Type*} {N : ℕ} (e : α ≃ Fin N) (S : List ℕ) : Finset α :=
  (Finset.univ.filter fun i : Fin N => i.val ∈ S).map e.symm.toEmbedding

/-- An element belongs to `decodeFinEquiv e S` iff its `Fin N` index appears in `S`. -/
@[simp]
theorem mem_decodeFinEquiv {α : Type*} {N : ℕ} {e : α ≃ Fin N} {S : List ℕ} {t : α} :
    t ∈ decodeFinEquiv e S ↔ (e t).val ∈ S := by
  simp only [decodeFinEquiv, Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- When every index in `S` is strictly below `N`, mapping `decodeFinEquiv e S` back to `ℕ`
recovers `S.toFinset`. -/
theorem image_decodeFinEquiv {α : Type*} {N : ℕ} {e : α ≃ Fin N} {S : List ℕ}
    (hlt : ∀ a ∈ S, a < N) :
    (decodeFinEquiv e S).image (fun t => (e t).val) = S.toFinset := by
  ext a
  rw [Finset.mem_image, List.mem_toFinset]
  refine ⟨fun ⟨t, ht, h⟩ => h ▸ mem_decodeFinEquiv.1 ht, fun ha =>
    ⟨e.symm ⟨a, hlt a ha⟩, mem_decodeFinEquiv.2 (by simp [ha]), by simp⟩⟩

/-- A duplicate-free index list strictly below `N` decodes to a finset of cardinality `S.length`. -/
theorem card_decodeFinEquiv {α : Type*} {N : ℕ} {e : α ≃ Fin N} {S : List ℕ}
    (hnd : S.Nodup) (hlt : ∀ a ∈ S, a < N) :
    (decodeFinEquiv e S).card = S.length := by
  rw [← List.toFinset_card_of_nodup hnd, ← image_decodeFinEquiv (e := e) hlt,
    Finset.card_image_of_injective _ (fun _ _ h => e.injective (Fin.ext h))]

/-- Two bounded index lists with the same decoding under `e : α ≃ Fin N` have the same
elements. -/
theorem mem_iff_of_decodeFinEquiv_eq {α : Type*} {N : ℕ} {e : α ≃ Fin N} {u₁ u₂ : List ℕ}
    (h₁ : ∀ a ∈ u₁, a < N) (h₂ : ∀ a ∈ u₂, a < N)
    (heq : decodeFinEquiv e u₁ = decodeFinEquiv e u₂) (a : ℕ) : a ∈ u₁ ↔ a ∈ u₂ := by
  rw [← List.mem_toFinset, ← image_decodeFinEquiv (e := e) h₁, heq,
    image_decodeFinEquiv (e := e) h₂, List.mem_toFinset]

/-- Every `S : Finset α` is decoded from a strictly increasing list of indices `< N` of length
`S.card`. -/
theorem exists_pairwise_decodeFinEquiv {α : Type*} {N : ℕ} (e : α ≃ Fin N) (S : Finset α) :
    ∃ s : List ℕ, s.Pairwise (· < ·) ∧ s.length = S.card ∧ (∀ a ∈ s, a < N) ∧
      decodeFinEquiv e s = S := by
  let f : α → ℕ := fun t => (e t).val
  have hf : Function.Injective f := Fin.val_injective.comp e.injective
  refine ⟨(S.image f).sort (· ≤ ·),
    ((Finset.pairwise_sort _ (· ≤ ·)).and (Finset.sort_nodup _ (· ≤ ·))).imp
      fun h => lt_of_le_of_ne h.1 h.2,
    by rw [Finset.length_sort, Finset.card_image_of_injective _ hf],
    fun a ha => by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 ha); exact (e t).isLt,
    by ext t; rw [mem_decodeFinEquiv, Finset.mem_sort, hf.mem_finset_image]⟩

/-- Decoding the singleton index list `[(e t).val]` yields `{t}`. -/
theorem decodeFinEquiv_singleton {α : Type*} {N : ℕ} (e : α ≃ Fin N) (t : α) :
    decodeFinEquiv e [(e t).val] = {t} := by
  ext t'
  simp only [mem_decodeFinEquiv, List.mem_singleton, Finset.mem_singleton, Fin.val_inj,
    e.injective.eq_iff]

end Finset
