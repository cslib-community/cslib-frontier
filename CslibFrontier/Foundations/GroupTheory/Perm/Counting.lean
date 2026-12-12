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
import Mathlib.Data.Fintype.Fin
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
* `Equiv.Perm.card_filter_image_eq_and_apply_eq`: `(#s)! * (#α - 1 - #s)!` permutations map `s`
  to `t` and send `a ↦ b` when `a ∉ s`, `b ∉ t`, and `#s = #t`.
* `Equiv.Perm.card_perm_before_eq`: `(#S)! * (n - 1 - #S)!` permutations of `Fin n` map exactly
  `S` before `i` under `σ.symm`.
* `Equiv.Perm.exists_map_disjoint_eq`: any two pairs of disjoint finite sets of matching
  cardinalities are simultaneously related by a permutation.
* `Equiv.Perm.exists_comp_eq_of_range_subset`: an injective function from a finite type whose
  range is contained in another function's range factors through it by a permutation.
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
  · rw [← Fintype.card_subtype]
    have hmem : ∀ σ : Perm α, s.image σ = t ↔ ∀ a, σ a ∈ t ↔ a ∈ s := fun σ => by
      simp only [Finset.ext_iff, Finset.mem_image]
      refine ⟨fun h a => ⟨fun ha => ?_, fun ha => (h (σ a)).mp ⟨a, ha, rfl⟩⟩, fun h y => ?_⟩
      · obtain ⟨b, hb, hba⟩ := (h (σ a)).mpr ha
        exact σ.injective hba ▸ hb
      · exact ⟨fun ⟨a, ha, hay⟩ => hay ▸ (h a).mpr ha,
          fun hy => ⟨σ.symm y, (h (σ.symm y)).mp (by simpa using hy), σ.apply_symm_apply y⟩⟩
    let e : {σ : Perm α // s.image σ = t} ≃
        ({a // a ∈ s} ≃ {a // a ∈ t}) × ({a // a ∉ s} ≃ {a // a ∉ t}) :=
      { toFun := fun ⟨σ, hσ⟩ =>
          (σ.subtypeEquiv fun a => ((hmem σ).mp hσ a).symm,
           σ.subtypeEquiv fun a => not_congr ((hmem σ).mp hσ a).symm)
        invFun := fun ⟨e₁, e₂⟩ =>
          ⟨Equiv.subtypeCongr e₁ e₂, (hmem _).mpr fun a => by
            by_cases ha : a ∈ s
            · simp [Equiv.subtypeCongr, ha]
            · simpa [Equiv.subtypeCongr, ha] using (e₂ ⟨a, ha⟩).property⟩
        left_inv := fun ⟨σ, _⟩ => Subtype.ext <| Equiv.ext fun a => by
          by_cases ha : a ∈ s <;> simp [Equiv.subtypeCongr, ha]
        right_inv := fun ⟨e₁, e₂⟩ => Prod.ext
          (Equiv.ext fun ⟨a, ha⟩ => Subtype.ext (by simp [Equiv.subtypeCongr, ha]))
          (Equiv.ext fun ⟨a, ha⟩ => Subtype.ext (by simp [Equiv.subtypeCongr, ha])) }
    have hcompl : Fintype.card {a // a ∉ s} = Fintype.card {a // a ∉ t} := by
      simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard]
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_equiv (s.equivOfCardEq hcard),
      Fintype.card_equiv (Fintype.equivOfCardEq hcompl), Fintype.card_coe,
      Fintype.card_subtype_compl, Fintype.card_coe]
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

/-- An injective function from a finite type whose range is contained in another function's range
factors through it by a permutation of the domain. -/
theorem exists_comp_eq_of_range_subset {α β : Type*} [Finite α] {f g : α → β}
    (hg : Function.Injective g) (h : Set.range g ⊆ Set.range f) :
    ∃ σ : Perm α, f ∘ σ = g := by
  have hmem : ∀ a, ∃ a', f a' = g a := fun a => Set.mem_range.mp (h (Set.mem_range_self a))
  choose φ hφ using hmem
  have hinj : Function.Injective φ := fun a b hab => hg (by rw [← hφ a, ← hφ b, hab])
  exact ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj), funext hφ⟩

end Existence

/-- The number of permutations mapping `s` to `t` and sending `a ↦ b` is `(#s)! * (#α - 1 - #s)!`
when `a ∉ s`, `b ∉ t`, and `#s = #t`. -/
theorem card_filter_image_eq_and_apply_eq {α : Type*} [Fintype α] [DecidableEq α]
    {s t : Finset α} {a b : α} (ha : a ∉ s) (hb : b ∉ t) (hcard : s.card = t.card) :
    #{σ : Perm α | s.image σ = t ∧ σ a = b} = s.card ! * (Fintype.card α - 1 - s.card)! := by
  classical
  obtain ⟨π, hπs, hπa⟩ := exists_map_disjoint_eq (s₁ := s) (t₁ := {a}) (s₂ := t) (t₂ := {b})
    hcard rfl (Finset.disjoint_singleton_right.mpr ha) (Finset.disjoint_singleton_right.mpr hb)
  have hπab : π a = b := by simpa [Finset.map_singleton] using hπa
  have hπ_img : s.image π = t := by simpa [Finset.map_eq_image] using hπs
  have hconj : #{σ : Perm α | s.image σ = t ∧ σ a = b} =
      #{τ : Perm α | s.image τ = s ∧ τ a = a} := by
    refine Finset.card_equiv (Equiv.mulLeft π⁻¹) fun σ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft, Perm.mul_apply]
    refine and_congr ?_ ⟨fun h => by rw [h, ← hπab, Perm.inv_def, Equiv.symm_apply_apply],
      fun h => by simpa [hπab] using congrArg π h⟩
    have him : s.image (π⁻¹ * σ) = (s.image σ).image (π.symm : α → α) := by
      ext j
      simp [Finset.mem_image, Perm.inv_def]
    rw [him, ← hπ_img]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, Finset.image_image]
      simp
    · simpa [Function.comp_def, Finset.image_image] using congrArg (Finset.image (π : α → α)) h
  let s' : Finset {x : α // x ≠ a} := s.subtype (· ≠ a)
  have hs'_map : s'.map (Function.Embedding.subtype _) = s :=
    Finset.subtype_map_of_mem fun x hx => ne_of_mem_of_not_mem hx ha
  have him (τ : Perm α) (τ' : Perm {x : α // x ≠ a})
      (hcoe : ∀ x : {x : α // x ≠ a}, (τ' x).val = τ x.val) : s'.image τ' = s' ↔ s.image τ = s := by
    have hlhs : (s'.image τ').map (Function.Embedding.subtype (· ≠ a)) = s.image τ := by
      rw [← hs'_map, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image,
        Finset.image_image]
      congr 1
      ext x
      exact hcoe x
    rw [← Finset.map_inj (f := Function.Embedding.subtype (· ≠ a)), hlhs, hs'_map]
  have hsub : #{τ : Perm α | s.image τ = s ∧ τ a = a} =
      #{τ' : Perm {x : α // x ≠ a} | s'.image τ' = s'} := by
    refine Finset.card_bij (fun τ hτ => τ.subtypePerm fun x => not_congr
        ⟨fun hx => τ.injective (hx.trans (Finset.mem_filter.mp hτ).2.2.symm),
          fun hx => by rw [hx, (Finset.mem_filter.mp hτ).2.2]⟩)
      (fun τ hτ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (him τ _ fun _ => rfl).mpr (Finset.mem_filter.mp hτ).2.1⟩)
      (fun τ₁ h₁ τ₂ h₂ h => Perm.ext fun x => by
        by_cases hx : x = a
        · exact hx ▸ (Finset.mem_filter.mp h₁).2.2.trans (Finset.mem_filter.mp h₂).2.2.symm
        · exact congrArg Subtype.val (Perm.ext_iff.mp h ⟨x, hx⟩))
      fun τ' hτ' => ⟨Perm.ofSubtype τ', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (him _ τ' fun x => (Perm.ofSubtype_apply_coe τ' x).symm).mp (Finset.mem_filter.mp hτ').2,
        Perm.ofSubtype_apply_of_not_mem τ' (not_not.mpr rfl)⟩,
        Perm.ext fun ⟨x, hx⟩ => Subtype.ext (Perm.ofSubtype_apply_coe τ' ⟨x, hx⟩)⟩
  have hs'_card : s'.card = s.card := by rw [← Finset.card_map, hs'_map]
  have hcnt := card_filter_image_eq s' s'
  have hcard_ne : Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
    simp [Fintype.card_subtype_compl]
  simp only [↓reduceIte, hs'_card, hcard_ne] at hcnt
  exact hconj.trans (hsub.trans hcnt)

/-- For any `i : Fin n` and `S : Finset (Fin n)` with `i ∉ S`, there are `(#S)! * (n - 1 - #S)!`
permutations `σ` such that the elements mapped before `i` under `σ.symm` are exactly `S`. -/
theorem card_perm_before_eq {n : ℕ} (i : Fin n) {S : Finset (Fin n)} (hS : i ∉ S) :
    #{σ : Perm (Fin n) | Finset.univ.filter (fun j => σ.symm j < σ.symm i) = S} =
      S.card ! * (n - 1 - S.card)! := by
  classical
  have hklt : S.card < n := by
    have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h => hS (h ▸ Finset.mem_univ i)
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
  let p : Fin n := ⟨S.card, hklt⟩
  let T : Finset (Fin n) := Finset.univ.filter fun t : Fin n => (t : ℕ) < S.card
  have hpT : p ∉ T := by simp [T, p]
  have hT_card : T.card = S.card := by simp [T, Fin.card_filter_val_lt, hklt.le]
  have hbef_iff (σ : Perm (Fin n)) :
      Finset.univ.filter (fun j => σ.symm j < σ.symm i) = S ↔ T.image σ = S ∧ σ p = i := by
    have hcard_bef : #{j | σ.symm j < σ.symm i} = (σ.symm i).val := by
      rw [Finset.card_equiv σ.symm (t := Finset.univ.filter fun t : Fin n => t.val < (σ.symm i).val)
        (fun j => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]),
        Fin.card_filter_val_lt, min_eq_right (σ.symm i).isLt.le]
    have hT_img (hsp : σ.symm i = p) :
        Finset.univ.filter (fun j => σ.symm j < σ.symm i) = T.image σ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, T, hsp, Fin.lt_def]
      exact ⟨fun h => ⟨σ.symm j, h, σ.apply_symm_apply j⟩,
        fun ⟨t, ht, htj⟩ => htj ▸ by simpa only [Equiv.symm_apply_apply] using ht⟩
    refine ⟨fun h => ?_, fun ⟨him, hpi⟩ => ?_⟩
    · have hsp : σ.symm i = p := Fin.ext (by rw [← hcard_bef, h])
      exact ⟨(hT_img hsp).symm.trans h, σ.eq_symm_apply.mp hsp.symm⟩
    · exact (hT_img (σ.eq_symm_apply.mpr hpi).symm).trans him
  have hcnt := card_filter_image_eq_and_apply_eq hpT hS hT_card
  rw [hT_card, Fintype.card_fin] at hcnt
  exact (congrArg Finset.card (Finset.filter_congr fun σ _ => hbef_iff σ)).trans hcnt

end Equiv.Perm
