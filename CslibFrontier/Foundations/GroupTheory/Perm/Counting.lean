/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib `Data/Fintype/Perm.lean` and `Logic/Equiv/Fintype.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fintype

/-!
# Counting and constructing permutations on finite sets

Exact fiber counts and existence lemmas for permutations of a finite type `α`:

* `Equiv.Perm.card_filter_apply_eq`: `(#α - 1)!` permutations send `a` to `b`.
* `Equiv.Perm.card_filter_apply_eq_and_apply_eq`: for `a₁ ≠ a₂`, `(#α - 2)!` permutations send
  `a₁ ↦ b₁` and `a₂ ↦ b₂` when `b₁ ≠ b₂`, and `0` when `b₁ = b₂`.
* `Equiv.Perm.card_filter_image_eq`: `(#s)! * (#α - #s)!` permutations map a finite set `s` to
  `t` when `#s = #t`, and `0` otherwise.
* `Equiv.Perm.exists_map_disjoint_eq`: any two pairs of disjoint finite sets of matching
  cardinalities are simultaneously related by a permutation.
* `Equiv.Perm.exists_comp_eq_of_range_eq`: two functions from a finite type with equal range,
  one of which is injective, differ by a permutation of the domain.
-/

public section

open Finset
open scoped Nat

namespace Equiv.Perm

section Counting

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exactly `(#α - 1)!` permutations of a finite type `α` send `a` to `b`. -/
theorem card_filter_apply_eq (a b : α) :
    #{σ : Perm α | σ a = b} = (Fintype.card α - 1)! := by
  have h := card_filter_forall_eq_of_injOn {a} (fun _ => b)
    (by rw [Finset.coe_singleton]; exact Set.injOn_singleton _ _)
  simpa only [Finset.mem_singleton, forall_eq, Finset.card_singleton] using h

/-- For distinct `a₁ ≠ a₂`, the number of permutations sending `a₁ ↦ b₁` and `a₂ ↦ b₂` is
`(#α - 2)!` when `b₁ ≠ b₂`, and `0` when `b₁ = b₂`. -/
theorem card_filter_apply_eq_and_apply_eq {a₁ a₂ : α} (ha : a₁ ≠ a₂) (b₁ b₂ : α) :
    #{σ : Perm α | σ a₁ = b₁ ∧ σ a₂ = b₂} =
      if b₁ = b₂ then 0 else (Fintype.card α - 2)! := by
  split_ifs with hb
  · subst hb
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro σ - ⟨h₁, h₂⟩
    exact ha (σ.injective (h₁.trans h₂.symm))
  · have hinj : Set.InjOn (fun x => if x = a₁ then b₁ else b₂) ({a₁, a₂} : Finset α) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [ha.symm, hb, Ne.symm hb] at hxy ⊢
    have h := card_filter_forall_eq_of_injOn {a₁, a₂} (fun x => if x = a₁ then b₁ else b₂) hinj
    rw [Finset.card_pair ha] at h
    refine (congrArg Finset.card (Finset.filter_congr fun σ _ => ?_)).trans h
    simp [ha.symm]

/-- The number of permutations mapping a finite set `s` to `t` is `(#s)! * (#α - #s)!` when
`#s = #t`, and `0` otherwise. -/
theorem card_filter_image_eq (s t : Finset α) :
    #{σ : Perm α | s.image σ = t} =
      if s.card = t.card then s.card ! * (Fintype.card α - s.card)! else 0 := by
  split_ifs with hcard
  · obtain ⟨σ₀, hσ₀⟩ := Perm.exists_map_finset_eq s t hcard
    have hσ₀' : s.image σ₀ = t := by
      simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using hσ₀
    have hshift : #{σ : Perm α | s.image σ = t} = #{τ : Perm α | s.image τ = s} := by
      refine Finset.card_equiv (Equiv.mulLeft σ₀⁻¹) fun σ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft]
      have him : s.image (⇑(σ₀⁻¹ * σ)) = (s.image σ).image σ₀.symm := by
        ext y
        simp
      rw [him, ← hσ₀']
      constructor
      · intro h
        rw [h, Finset.image_image]
        simp [Function.comp_def]
      · intro h
        have h' := congrArg (Finset.image σ₀) h
        simpa [Finset.image_image, Function.comp_def] using h'
    rw [hshift, ← Fintype.card_subtype]
    have hmem : ∀ τ : Perm α, s.image τ = s ↔ ∀ a, τ a ∈ s ↔ a ∈ s := fun τ => by
      constructor
      · intro h a
        constructor
        · intro ha
          rw [← h, Finset.mem_image] at ha
          obtain ⟨b, hb, hba⟩ := ha
          exact τ.injective hba ▸ hb
        · intro ha
          exact h ▸ Finset.mem_image_of_mem τ ha
      · intro h
        ext y
        simp only [Finset.mem_image]
        exact ⟨fun ⟨a, ha, hay⟩ => hay ▸ (h a).mpr ha,
          fun hy => ⟨τ.symm y, (h (τ.symm y)).mp (by simpa using hy), τ.apply_symm_apply y⟩⟩
    let e : {τ : Perm α // s.image τ = s} ≃ Perm {a // a ∈ s} × Perm {a // a ∉ s} :=
      { toFun := fun ⟨τ, hτ⟩ =>
          (τ.subtypePerm fun a => (hmem τ).mp hτ a,
           τ.subtypePerm fun a => not_congr ((hmem τ).mp hτ a))
        invFun := fun ⟨τ₁, τ₂⟩ =>
          ⟨Equiv.subtypeCongr τ₁ τ₂, (hmem _).mpr fun a => by
            by_cases ha : a ∈ s
            · simp [Equiv.subtypeCongr, ha]
            · simpa [Equiv.subtypeCongr, ha] using (τ₂ ⟨a, ha⟩).property⟩
        left_inv := fun ⟨τ, _⟩ => Subtype.ext <| Equiv.ext fun a => by
          by_cases ha : a ∈ s <;> simp [Equiv.subtypeCongr, ha]
        right_inv := fun ⟨τ₁, τ₂⟩ => Prod.ext
          (Equiv.ext fun ⟨a, ha⟩ => Subtype.ext (by simp [Equiv.subtypeCongr, ha]))
          (Equiv.ext fun ⟨a, ha⟩ => Subtype.ext (by simp [Equiv.subtypeCongr, ha])) }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ h
    exact hcard ((Finset.card_image_of_injective s σ.injective).symm.trans (congrArg Finset.card h))

end Counting

section Existence

/-- Any two pairs of disjoint finite sets of matching cardinalities are simultaneously related
by a permutation. -/
theorem exists_map_disjoint_eq {α : Type*} {s₁ t₁ s₂ t₂ : Finset α}
    (hs : s₁.card = s₂.card) (ht : t₁.card = t₂.card)
    (hd₁ : Disjoint s₁ t₁) (hd₂ : Disjoint s₂ t₂) :
    ∃ σ : Perm α, s₁.map σ.toEmbedding = s₂ ∧ t₁.map σ.toEmbedding = t₂ := by
  let e : (s₁ ⊕ t₁) ≃ (s₂ ⊕ t₂) := (s₁.equivOfCardEq hs).sumCongr (t₁.equivOfCardEq ht)
  let f : s₁ ⊕ t₁ → α := Sum.elim Subtype.val Subtype.val
  let g : s₂ ⊕ t₂ → α := Sum.elim Subtype.val Subtype.val
  have hinj : ∀ {s t : Finset α}, Disjoint s t →
      Function.Injective (Sum.elim (Subtype.val : s → α) (Subtype.val : t → α)) :=
    fun hd x y h => by
    cases x with
    | inl a => cases y with
      | inl b => exact congrArg Sum.inl (Subtype.ext h)
      | inr b =>
        dsimp only [Sum.elim_inl, Sum.elim_inr] at h
        exact absurd (h ▸ a.property) (Finset.disjoint_right.mp hd b.property)
    | inr a => cases y with
      | inl b =>
        dsimp only [Sum.elim_inl, Sum.elim_inr] at h
        exact absurd (h ▸ a.property) (Finset.disjoint_left.mp hd b.property)
      | inr b => exact congrArg Sum.inr (Subtype.ext h)
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair f (g ∘ e) (hinj hd₁) ((hinj hd₂).comp e.injective)
  refine ⟨σ, Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by simp [hs]),
    Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by simp [ht])⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact (hσ (.inl ⟨x, hx⟩)) ▸ (s₁.equivOfCardEq hs ⟨x, hx⟩).property
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact (hσ (.inr ⟨x, hx⟩)) ▸ (t₁.equivOfCardEq ht ⟨x, hx⟩).property

/-- Two functions from a finite type with equal range, one of which is injective, differ by a
permutation of the domain. -/
theorem exists_comp_eq_of_range_eq {α β : Type*} [Finite α] {f g : α → β}
    (hg : Function.Injective g) (h : Set.range f = Set.range g) :
    ∃ σ : Perm α, f ∘ σ = g := by
  have hmem : ∀ a, ∃ a', f a' = g a := fun a => Set.mem_range.mp (h ▸ Set.mem_range_self a)
  choose φ hφ using hmem
  have hinj : Function.Injective φ := fun a b hab => hg (by rw [← hφ a, ← hφ b, hab])
  exact ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj), funext hφ⟩

end Existence

end Equiv.Perm
