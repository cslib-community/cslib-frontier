/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.BSTModel

/-!
# Arboral Satisfaction of Binary Search Tree Executions

This module develops the geometric 2D point-set view of binary search tree executions
([DemaineHarmonIaconoKanePatrascu2009]). Every `TouchedExecution` serving an access sequence `xs`
induces the finite point set `executionPoints e = {(k, i) | k ∈ e.touchedAt i}` of cardinality
`e.cost`, containing the access point set `accessPoints xs = {(xs[i], i)}`. Every pair of points in
`executionPoints e` with distinct key and time coordinates spans a closed axis-aligned bounding box
containing a third point of `executionPoints e` (`arborallySatisfied_executionPoints`).

## Implementation notes

* `InBox` is modeled as a `Prop`-valued `structure` with four named coordinate-bound fields
  (`xLo_le`, `le_xHi`, `yLo_le`, `le_yHi`) rather than a nested conjunction, avoiding positional
  `.2.1`/`.2.2` projections in geometric proofs.
* `arborallySatisfied_executionPoints` reduces by symmetry to the time-ordered case
  `exists_inBox_of_lt_snd`, which applies `topNode_eq_some_of_orderConvex` to the key interval
  `[min x₁ x₂, max x₁ x₂]` in `e.treeAt t₁.succ` and tracks `subtreeAt` invariance across
  untouched steps.

## Main definitions

* `Cslib.DataStructure.SplayTree.InBox`: closed axis-aligned bounding-box membership.
* `Cslib.DataStructure.SplayTree.ArborallySatisfied`: arboral satisfaction of a finite 2D point set.
* `Cslib.DataStructure.SplayTree.accessPoints`: the 2D access point set `{(xs[i], i)}`.
* `Cslib.DataStructure.SplayTree.executionPoints`: the 2D execution point set `{(k, i)}`.

## Main results

* `Cslib.DataStructure.SplayTree.card_accessPoints`,
  `Cslib.DataStructure.SplayTree.card_executionPoints`,
  `Cslib.DataStructure.SplayTree.accessPoints_subset_executionPoints`: cardinality and inclusion
  identities connecting `accessPoints`, `executionPoints`, and `TouchedExecution.cost`.
* `Cslib.DataStructure.SplayTree.arborallySatisfied_executionPoints`: every `TouchedExecution`
  starting from an `Ordered` BST yields an arborally satisfied point set.

## References

* [DemaineHarmonIaconoKanePatrascu2009] Erik D. Demaine, Dion Harmon, John Iacono, Daniel M.
  Kane, and Mihai Pătraşcu, *The Geometry of Binary Search Trees*, SODA 2009, pp. 496–505 (cited
  at topic level; proceedings full text not inspected).
-/

public section

namespace Cslib.DataStructure.SplayTree

open Cslib.DataStructure.SearchTree (elements Ordered)

section ArboralSatisfaction

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Point `r` lies in the closed axis-aligned bounding box of `p` and `q`. -/
structure InBox (p q r : α × β) : Prop where
  /-- `r.1` is at least the left `x`-coordinate `min p.1 q.1`. -/
  xLo_le : min p.1 q.1 ≤ r.1
  /-- `r.1` is at most the right `x`-coordinate `max p.1 q.1`. -/
  le_xHi : r.1 ≤ max p.1 q.1
  /-- `r.2` is at least the bottom `y`-coordinate `min p.2 q.2`. -/
  yLo_le : min p.2 q.2 ≤ r.2
  /-- `r.2` is at most the top `y`-coordinate `max p.2 q.2`. -/
  le_yHi : r.2 ≤ max p.2 q.2

private theorem InBox.symm {p q r : α × β} (h : InBox p q r) : InBox q p r :=
  ⟨min_comm p.1 q.1 ▸ h.xLo_le, max_comm p.1 q.1 ▸ h.le_xHi,
    min_comm p.2 q.2 ▸ h.yLo_le, max_comm p.2 q.2 ▸ h.le_yHi⟩

/-- A finite 2D point set `E` is **arborally satisfied** ([DemaineHarmonIaconoKanePatrascu2009])
if every pair of points in `E` with distinct `x`- and `y`-coordinates spans a closed bounding box
containing a third point of `E`. -/
@[expose] def ArborallySatisfied (E : Finset (α × β)) : Prop :=
  ∀ p ∈ E, ∀ q ∈ E, p.1 ≠ q.1 → p.2 ≠ q.2 → ∃ r ∈ E, InBox p q r ∧ r ≠ p ∧ r ≠ q

/-- The 2D access point set `{(xs[i], i) | i : Fin xs.length}`. -/
@[expose] def accessPoints (xs : List α) : Finset (α × Fin xs.length) :=
  Finset.univ.image fun i : Fin xs.length => (xs[i], i)

theorem card_accessPoints (xs : List α) : (accessPoints xs).card = xs.length := by
  rw [accessPoints, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Finset.card_univ, Fintype.card_fin]

end ArboralSatisfaction

section ExecutionPoints

variable {α : Type*} [LinearOrder α] {t : BinaryTree α} {xs : List α}

/-- The 2D execution point set `{(k, i) | k ∈ e.touchedAt i}` of a `TouchedExecution`. -/
@[expose] def executionPoints (e : TouchedExecution t xs) : Finset (α × Fin xs.length) :=
  Finset.univ.biUnion fun i : Fin xs.length => (e.touchedAt i).image (·, i)

theorem mem_executionPoints (e : TouchedExecution t xs) (k : α) (i : Fin xs.length) :
    (k, i) ∈ executionPoints e ↔ k ∈ e.touchedAt i := by
  simp only [executionPoints, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.mk.injEq]
  exact ⟨fun ⟨_, _, ha, hka, hji⟩ => hka ▸ hji ▸ ha, fun hk => ⟨i, k, hk, rfl, rfl⟩⟩

theorem accessPoints_subset_executionPoints (e : TouchedExecution t xs) :
    accessPoints xs ⊆ executionPoints e := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact (mem_executionPoints e xs[i] i).mpr (e.step_spec i).2

theorem card_executionPoints (e : TouchedExecution t xs) :
    (executionPoints e).card = e.cost := by
  rw [e.cost_eq_sum, executionPoints, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpi hpj
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpi
    obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hpj
    exact hij (Prod.mk.inj h2).2.symm

/-- If `u ∈ elements t` is never touched during `[a, b)`, its subtree is unchanged between
`treeAt a` and `treeAt b`. -/
private theorem subtreeAt_treeAt_eq_of_not_touched (e : TouchedExecution t xs)
    {u : α} (hu : u ∈ elements t) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ xs.length)
    (hnot : ∀ j : Fin xs.length, a ≤ j.val → j.val < b → u ∉ e.touchedAt j) :
    subtreeAt u (e.treeAt ⟨b, Nat.lt_succ_of_le hb⟩) =
      subtreeAt u (e.treeAt ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0
    rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hb' : b < xs.length := Nat.lt_of_succ_le hb
      let jb : Fin xs.length := ⟨b, hb'⟩
      have hpres := (e.step_spec jb).1
      have hu_b : u ∈ elements (e.treeAt jb.castSucc) := (e.elements_treeAt jb.castSucc).symm ▸ hu
      have hstep := hpres.subtree_eq u hu_b (hnot jb (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self b))
      have hrec := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt hb')
        (fun j hj1 hj2 => hnot j hj1 (Nat.lt_succ_of_lt hj2))
      exact hstep.trans hrec

/-- Time-ordered arboral satisfaction witness: for two execution points `(x₁, t₁)` and `(x₂, t₂)`
with `x₁ ≠ x₂` and `t₁ < t₂`, their closed bounding box contains a third point of
`executionPoints e`. -/
private theorem exists_inBox_of_lt_snd (ht : Ordered t) (e : TouchedExecution t xs)
    {x₁ x₂ : α} {t₁ t₂ : Fin xs.length}
    (hp : (x₁, t₁) ∈ executionPoints e) (hq : (x₂, t₂) ∈ executionPoints e)
    (hxne : x₁ ≠ x₂) (htlt : t₁ < t₂) :
    ∃ r ∈ executionPoints e, InBox (x₁, t₁) (x₂, t₂) r ∧ r ≠ (x₁, t₁) ∧ r ≠ (x₂, t₂) := by
  -- Phase 1: locate the highest node `w` in `e.treeAt t₁.succ` of the key interval `[x₁, x₂]`.
  have hx₁_touch : x₁ ∈ e.touchedAt t₁ := (mem_executionPoints e x₁ t₁).mp hp
  have hx₂_touch : x₂ ∈ e.touchedAt t₂ := (mem_executionPoints e x₂ t₂).mp hq
  have hx₁_t : x₁ ∈ elements t :=
    e.elements_treeAt t₁.castSucc ▸ (e.step_spec t₁).1.touched_subset hx₁_touch
  have hx₂_t : x₂ ∈ elements t :=
    e.elements_treeAt t₂.castSucc ▸ (e.step_spec t₂).1.touched_subset hx₂_touch
  set a := min x₁ x₂
  set b := max x₁ x₂
  let A : Finset α := (elements t).filter fun z => a ≤ z ∧ z ≤ b
  have hx₁_A : x₁ ∈ A := Finset.mem_filter.mpr ⟨hx₁_t, min_le_left _ _, le_max_left _ _⟩
  have hx₂_A : x₂ ∈ A := Finset.mem_filter.mpr ⟨hx₂_t, min_le_right _ _, le_max_right _ _⟩
  have hT1 : Ordered (e.treeAt t₁.succ) := e.ordered_treeAt ht t₁.succ
  have hA_sub : A ⊆ elements (e.treeAt t₁.succ) :=
    (e.elements_treeAt t₁.succ).symm ▸ Finset.filter_subset _ _
  have hA_conv : OrderConvex (elements (e.treeAt t₁.succ)) A := fun _ hu _ hv _ hy huy hyv => by
    obtain ⟨_, hau, _⟩ := Finset.mem_filter.mp hu
    obtain ⟨_, _, hvb⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨e.elements_treeAt t₁.succ ▸ hy, hau.trans huy.le, hyv.le.trans hvb⟩
  obtain ⟨w, hwA, _, hw_anc⟩ :=
    topNode_eq_some_of_orderConvex hT1 hA_sub ⟨x₁, hx₁_A⟩ hA_conv
  obtain ⟨_, haw, hwb⟩ := Finset.mem_filter.mp hwA
  have hbox : ∀ t' : Fin xs.length, t₁ ≤ t' → t' ≤ t₂ → InBox (x₁, t₁) (x₂, t₂) (w, t') :=
    fun _ h1 h2 => ⟨haw, hwb, min_le_of_left_le h1, le_max_of_le_right h2⟩
  -- Phase 2: split on whether `w = x₁` (witness at an intermediate step or `t₂`)
  -- or `w ≠ x₁` (witness at `t₁`).
  by_cases hwx : w = x₁
  · subst hwx
    by_cases hmid : ∃ j : Fin xs.length, t₁.val + 1 ≤ j.val ∧ j.val < t₂.val ∧
        w ∈ e.touchedAt j
    · obtain ⟨j, hj1, hj2, hwj⟩ := hmid
      refine ⟨(w, j), (mem_executionPoints e w j).mpr hwj,
        hbox j (Fin.le_def.mpr (Nat.le_of_succ_le hj1)) (Fin.le_def.mpr hj2.le), ?_, ?_⟩
      · intro h
        exact (Nat.lt_of_succ_le hj1).ne' (congrArg Fin.val (Prod.mk.inj h).2)
      · intro h
        exact hj2.ne (congrArg Fin.val (Prod.mk.inj h).2)
    · push Not at hmid
      have hsub_eq := subtreeAt_treeAt_eq_of_not_touched e hx₁_t
        (Nat.succ_le_of_lt htlt) (Nat.le_of_lt t₂.isLt) hmid
      have hanc_t2 : Ancestor (e.treeAt t₂.castSucc) w x₂ :=
        show x₂ ∈ elements (subtreeAt w (e.treeAt t₂.castSucc)) from hsub_eq.symm ▸ hw_anc x₂ hx₂_A
      have hw_t2 : w ∈ e.touchedAt t₂ := (e.step_spec t₂).1.upper_before w x₂ hanc_t2 hx₂_touch
      exact ⟨(w, t₂), (mem_executionPoints e w t₂).mpr hw_t2, hbox t₂ htlt.le le_rfl,
        fun h => htlt.ne' (Prod.mk.inj h).2, fun h => hxne (Prod.mk.inj h).1⟩
  · have hw_t1 : w ∈ e.touchedAt t₁ :=
      (e.step_spec t₁).1.upper_after w x₁ (hw_anc x₁ hx₁_A) hx₁_touch
    exact ⟨(w, t₁), (mem_executionPoints e w t₁).mpr hw_t1, hbox t₁ le_rfl htlt.le,
      fun h => hwx (Prod.mk.inj h).1, fun h => htlt.ne (Prod.mk.inj h).2⟩

/-- Every `TouchedExecution` starting from an `Ordered` BST yields an arborally satisfied 2D point
set `executionPoints e` ([DemaineHarmonIaconoKanePatrascu2009]). -/
theorem arborallySatisfied_executionPoints (ht : Ordered t) (e : TouchedExecution t xs) :
    ArborallySatisfied (executionPoints e) := by
  rintro ⟨x₁, t₁⟩ hp ⟨x₂, t₂⟩ hq hxne htne
  rcases lt_or_gt_of_ne htne with hlt | hgt
  · exact exists_inBox_of_lt_snd ht e hp hq hxne hlt
  · obtain ⟨r, hr, hbox, hrq, hrp⟩ := exists_inBox_of_lt_snd ht e hq hp hxne.symm hgt
    exact ⟨r, hr, hbox.symm, hrp, hrq⟩

end ExecutionPoints

end Cslib.DataStructure.SplayTree
