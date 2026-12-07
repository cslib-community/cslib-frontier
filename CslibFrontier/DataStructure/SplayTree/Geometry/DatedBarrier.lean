/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.History
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite fibre counting and touched keys in a time slab

This module provides a double-counting identity for image fibres and defines `touchedKeysInSlab`,
the set of exact keys touched in a fine history `G` within a closed time slab `[lo, hi]` and a
spatial region, together with the disjoint-piece charging bound `sum_card_touchedKeysInSlab_le`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.touchedKeysInSlab`: exact keys touched in `G` during
  `[lo, hi]` within `region`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.sum_card_image_fibres_eq_card_pair_image`: summing
  second-label image cardinalities across first-label fibres equals the pair-image cardinality.
* `Cslib.DataStructure.SplayTree.Geometry.sum_card_touchedKeysInSlab_le`: disjoint slab-region
  pieces have total touched-key count at most `G.card`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

/-- Sum the number of distinct second labels in each first-label fibre. This counts the distinct
ordered pairs of labels, even when several source elements carry the same pair. -/
theorem sum_card_image_fibres_eq_card_pair_image {α β γ : Type*}
    [DecidableEq β] [DecidableEq γ] (S : Finset α) (f : α → β) (g : α → γ) :
    (∑ b ∈ S.image f, ((S.filter fun x => f x = b).image g).card) =
      (S.image fun x => (f x, g x)).card := by
  classical
  let P := S.image fun x => (f x, g x)
  have hproj : P.image Prod.fst = S.image f := by
    simp only [P, Finset.image_image, Function.comp_def]
  have hfibre (b : β) : ((S.filter fun x => f x = b).image g).card =
      (P.filter fun p => p.1 = b).card := by
    apply Finset.card_bij (fun y _ => (b, y))
    · intro y hy
      obtain ⟨x, hx, hgx⟩ := Finset.mem_image.mp hy
      obtain ⟨hxS, hfx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨x, hxS, Prod.ext hfx hgx⟩, rfl⟩
    · intro y _ z _ heq
      exact congrArg Prod.snd heq
    · intro p hp
      obtain ⟨hpP, hpb⟩ := Finset.mem_filter.mp hp
      obtain ⟨x, hxS, hxp⟩ := Finset.mem_image.mp hpP
      have hfx : f x = b := (congrArg Prod.fst hxp).trans hpb
      have hgx : g x = p.2 := congrArg Prod.snd hxp
      exact ⟨p.2, Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hxS, hfx⟩, hgx⟩, Prod.ext hpb.symm rfl⟩
  calc
    _ = ∑ b ∈ P.image Prod.fst, (P.filter fun p => p.1 = b).card := by
      rw [hproj]
      exact Finset.sum_congr rfl fun b _ => hfibre b
    _ = P.card := (Finset.card_eq_sum_card_image Prod.fst P).symm

/-- Exact keys touched in a closed time slab `[lo, hi]` and belonging to a chosen spatial region. -/
@[expose] def touchedKeysInSlab {n : ℕ} (G : History n) (lo hi : ℤ)
    (region : Finset (Fin n)) : Finset (Fin n) :=
  ((G.filter fun p => lo ≤ p.2 ∧ p.2 ≤ hi).image Prod.fst) ∩ region

theorem mem_touchedKeysInSlab {n : ℕ} {G : History n} {lo hi : ℤ}
    {region : Finset (Fin n)} {x : Fin n} :
    x ∈ touchedKeysInSlab G lo hi region ↔
      x ∈ region ∧ ∃ v, lo ≤ v ∧ v ≤ hi ∧ (x, v) ∈ G := by
  classical
  simp only [touchedKeysInSlab, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
    Prod.exists]
  constructor
  · rintro ⟨⟨y, v, ⟨hy, hlo, hhi⟩, rfl⟩, hx⟩
    exact ⟨hx, v, hlo, hhi, hy⟩
  · rintro ⟨hx, v, hlo, hhi, hv⟩
    exact ⟨⟨x, v, ⟨hv, hlo, hhi⟩, rfl⟩, hx⟩

private theorem card_touchedKeysInSlab_le {n : ℕ} (G : History n) (lo hi : ℤ)
    (region : Finset (Fin n)) :
    (touchedKeysInSlab G lo hi region).card ≤
      (G.filter fun p => lo ≤ p.2 ∧ p.2 ≤ hi ∧ p.1 ∈ region).card := by
  classical
  let box := G.filter fun p => lo ≤ p.2 ∧ p.2 ≤ hi ∧ p.1 ∈ region
  have heq : touchedKeysInSlab G lo hi region = box.image Prod.fst := by
    ext x
    rw [mem_touchedKeysInSlab]
    simp only [Finset.mem_image, box, Finset.mem_filter]
    constructor
    · rintro ⟨hx, t, hlo, hhi, hmem⟩
      exact ⟨(x, t), ⟨hmem, hlo, hhi, hx⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hlo, hhi, hx⟩, hkey⟩
      exact ⟨hkey ▸ hx, p.2, hlo, hhi, by simpa only [← hkey] using hp⟩
  rw [heq]
  exact Finset.card_image_le

/-- Disjoint slab-region pieces charge every touched key in every piece to a distinct fine-grid
point of `G`. -/
theorem sum_card_touchedKeysInSlab_le {n : ℕ} {J : Type*}
    (G : History n) (pieces : Finset J) (first last : J → ℤ)
    (region : J → Finset (Fin n))
    (hunique : ∀ i ∈ pieces, ∀ j ∈ pieces, ∀ p ∈ G,
      first i ≤ p.2 → p.2 ≤ last i → p.1 ∈ region i →
      first j ≤ p.2 → p.2 ≤ last j → p.1 ∈ region j → i = j) :
    (∑ i ∈ pieces, (touchedKeysInSlab G (first i) (last i) (region i)).card) ≤ G.card := by
  classical
  let box := fun i => G.filter fun p => first i ≤ p.2 ∧ p.2 ≤ last i ∧ p.1 ∈ region i
  have hdisj : (↑pieces : Set J).PairwiseDisjoint box := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨hpG, hpi, hpli, hri⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hpj, hplj, hrj⟩ := Finset.mem_filter.mp hq
    exact hne (hunique i hi j hj p hpG hpi hpli hri hpj hplj hrj)
  calc
    (∑ i ∈ pieces, (touchedKeysInSlab G (first i) (last i) (region i)).card) ≤
        ∑ i ∈ pieces, (box i).card := Finset.sum_le_sum fun i _ =>
      card_touchedKeysInSlab_le G (first i) (last i) (region i)
    _ = (pieces.biUnion box).card := (Finset.card_biUnion hdisj).symm
    _ ≤ G.card := Finset.card_le_card fun p hp => by
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hpi).1

end Cslib.DataStructure.SplayTree.Geometry
