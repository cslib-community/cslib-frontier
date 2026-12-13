/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.Grid
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Touched keys and dated-barrier capture in a space-time slab

This module defines `touchedKeysInSlab` (exact keys touched in a fine history `G` within a closed
time slab `[lo, hi]` and a spatial region) and `NoOriginalInSlab` (absence of any point of
`initialGrid X` in `(lo, hi]` with key inside `keyBetween a e`), and proves the disjoint-piece
charging bound `sum_card_touchedKeysInSlab_le` and dated-barrier capture
`exists_touch_in_earlier_slab` for weakly visible histories.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.touchedKeysInSlab`: exact keys touched in `G` during
  `[lo, hi]` within `region`.
* `Cslib.DataStructure.SplayTree.Geometry.NoOriginalInSlab`: absence of any point of
  `initialGrid X` in `(lo, hi]` with key inside `keyBetween a e`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.sum_card_touchedKeysInSlab_le`: disjoint slab-region
  pieces have total touched-key count at most `G.card`.
* `Cslib.DataStructure.SplayTree.Geometry.exists_touch_in_earlier_slab`: dated-barrier capture for
  weakly visible histories.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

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
  have heq : touchedKeysInSlab G lo hi region =
      (G.filter fun p => lo ≤ p.2 ∧ p.2 ≤ hi ∧ p.1 ∈ region).image Prod.fst := by
    rw [touchedKeysInSlab, ← Finset.filter_mem_eq_inter, Finset.filter_image, Finset.filter_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, and_assoc]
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

/-! ### Dated barriers -/

private theorem raw_between_of_dated_barriers {n : ℕ} {G : History n}
    {a e x raw : Fin n} {lo ta te t : ℤ}
    (hlo : 0 < lo) (hax : a < x) (hxe : x < e)
    (ha : (a, ta) ∈ G) (he : (e, te) ∈ G)
    (hloa : lo ≤ ta) (hloe : lo ≤ te) (hat : ta < t) (het : te < t)
    (habsent : ∀ v, lo ≤ v → v < t → (x, v) ∉ G)
    (hvisible : WeakPreviousRecord G raw x t) :
    a ≤ raw ∧ raw ≤ e := by
  have hheight : colHeightBelow G x t < lo := by
    by_contra h
    obtain ⟨hmem, hlt⟩ := colHeightBelow_mem_of_pos (by omega : 0 < colHeightBelow G x t)
    exact habsent _ (by omega) hlt hmem
  constructor
  · by_contra h
    have hra : raw < a := lt_of_not_ge h
    have hkey : keyBetween raw x a :=
      (keyBetween_iff_of_le (le_of_lt (lt_trans hra hax))).mpr ⟨le_of_lt hra, le_of_lt hax⟩
    have hle := (le_colHeightBelow_of_mem ha hat).trans (hvisible a hkey)
    omega
  · by_contra h
    have her : e < raw := lt_of_not_ge h
    have hkey : keyBetween raw x e :=
      (keyBetween_comm raw x e).mpr
        ((keyBetween_iff_of_le (le_of_lt (lt_trans hxe her))).mpr ⟨le_of_lt hxe, le_of_lt her⟩)
    have hle := (le_colHeightBelow_of_mem he het).trans (hvisible e hkey)
    omega

private theorem not_mem_after_slab_of_dated_barriers {n : ℕ} {G : History n}
    (raw : ℤ → Fin n)
    (hvisible : ∀ p ∈ G, p.1 ≠ raw p.2 → WeakPreviousRecord G (raw p.2) p.1 p.2)
    {a e x : Fin n} {lo hi ta te t : ℤ}
    (hlo : 0 < lo) (hax : a < x) (hxe : x < e)
    (ha : (a, ta) ∈ G) (he : (e, te) ∈ G)
    (hloa : lo ≤ ta) (hloe : lo ≤ te) (hahi : ta ≤ hi) (hehi : te ≤ hi)
    (habsent : ∀ v, lo ≤ v → v ≤ hi → (x, v) ∉ G)
    (hraw : ∀ v, hi < v → v ≤ t → ¬ (a ≤ raw v ∧ raw v ≤ e))
    (hht : hi < t) :
    (x, t) ∉ G := by
  classical
  intro hxt
  let V := (colRowsBelow G x (t + 1)).filter (lo ≤ ·)
  have hV : V.Nonempty := ⟨t, Finset.mem_filter.mpr
    ⟨mem_colRowsBelow.mpr ⟨hxt, by omega⟩, by omega⟩⟩
  let v := V.min' hV
  obtain ⟨hvrows, hlov⟩ := Finset.mem_filter.mp (Finset.min'_mem V hV)
  obtain ⟨hxv, hvt⟩ := mem_colRowsBelow.mp hvrows
  have hhiv : hi < v := by
    by_contra h
    exact habsent v hlov (by omega) hxv
  have hfirst : ∀ u, lo ≤ u → u < v → (x, u) ∉ G := by
    intro u hlou huv hxu
    have huV : u ∈ V := Finset.mem_filter.mpr ⟨mem_colRowsBelow.mpr ⟨hxu, by omega⟩, hlou⟩
    have := Finset.min'_le V _ huV
    omega
  have hxraw : x ≠ raw v := by
    intro heq
    apply hraw v hhiv (by omega)
    rw [← heq]
    exact ⟨le_of_lt hax, le_of_lt hxe⟩
  apply hraw v hhiv (by omega)
  exact raw_between_of_dated_barriers hlo hax hxe ha he hloa hloe
    (by omega) (by omega) hfirst (hvisible (x, v) hxv hxraw)

/-- Absence of any original access in the half-open time slab `(lo, hi]` and closed key bracket
`keyBetween a e`. -/
@[expose] def NoOriginalInSlab {n : ℕ} (X : List (Fin n)) (lo hi : ℤ) (a e : Fin n) : Prop :=
  ∀ p ∈ initialGrid X, lo < p.2 → p.2 ≤ hi → ¬ keyBetween a e p.1

/-- Dated-barrier capture specialized to any weakly visible history `G`. -/
theorem exists_touch_in_earlier_slab {n : ℕ} {X : List (Fin n)} {G : History n}
    (hG : WeaklyVisible X G) {a e x : Fin n} {lo hi ta te u : ℤ}
    (hlo : 0 < lo) (hax : a < x) (hxe : x < e)
    (ha : (a, ta) ∈ G) (he : (e, te) ∈ G)
    (hloa : lo ≤ ta) (hloe : lo ≤ te) (hahi : ta ≤ hi) (hehi : te ≤ hi)
    (hxu : (x, u) ∈ G) (hhiu : hi < u)
    (hempty : NoOriginalInSlab X hi u a e) :
    ∃ v, lo ≤ v ∧ v ≤ hi ∧ (x, v) ∈ G := by
  by_contra hnot
  have habsent : ∀ v, lo ≤ v → v ≤ hi → (x, v) ∉ G :=
    fun v hvlo hvhi hv => hnot ⟨v, hvlo, hvhi, hv⟩
  have hraw : ∀ v, hi < v → v ≤ u →
      ¬ (a ≤ accessColAt X (x, v) ∧ accessColAt X (x, v) ≤ e) := by
    intro v hhiv hvu hkey
    have hmem := accessColAt_mem_initialGrid (X := X) (p := (x, v)) (by omega)
      (by have := (hG.row_bounds hxu).2; omega)
    exact hempty _ hmem hhiv hvu
      ((keyBetween_iff_of_le (le_of_lt (lt_trans hax hxe))).mpr hkey)
  have hvisible : ∀ p ∈ G, p.1 ≠ accessColAt X (x, p.2) →
      WeakPreviousRecord G (accessColAt X (x, p.2)) p.1 p.2 := by
    intro p hp hne
    obtain ⟨k, hk, ht, hdom⟩ := hG p hp
    rw [accessColAt_eq_getElem X hk (p := (x, p.2)) ht] at hne ⊢
    exact hdom hne
  exact not_mem_after_slab_of_dated_barriers (fun v => accessColAt X (x, v))
    hvisible hlo hax hxe ha he hloa hloe hahi hehi habsent hraw hhiu hxu

end Cslib.DataStructure.SplayTree.Geometry
