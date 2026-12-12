/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.BSTModel
public import CslibFrontier.DataStructure.SearchTree.Traversal
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.Basic
import CslibFrontier.DataStructure.SplayTree.Geometry.PatternLinear
import CslibFrontier.DataStructure.SplayTree.SplayTrace
import Mathlib.Data.Finset.Sort

/-!
# Linear splay bounds on pattern-avoiding sequences and BST preorder traversals

This module proves order-embedding invariance for `SplayTree.splay`, lifts the
stamped `Fin n` splay-trace linear bound from
`CslibFrontier.DataStructure.SplayTree.SplayTrace` to `SplayTree.splaySeq`,
`SplayTree.splaySeqRotations`, `SplayTree.splaySeqCost`, and
`BSTModel.splayStrategy` over arbitrary `[LinearOrder α]`, and derives the
linear splay traversal theorem for preorder traversals of arbitrary
`SearchTree.Ordered` trees.

Adapted from [Zhou2026DynamicallySuboptimal]:
https://github.com/orbitingflea/dynamically-suboptimal/blob/cec89367d5137bf8334b522171bdb377db2ac8cf/DynamicallySuboptimal/Abstract.lean
(definitions at lines 24–66 and 68–124, theorems at lines 368–373, 392–397, and 399–404;
generalized to arbitrary `[LinearOrder α]`, repeated keys allowed, and subsuming the
path-traversal corollary `Abstract.splay_path_linear`).

## Main results

* `Cslib.DataStructure.SplayTree.splay_map`: exact commutation of `splay` with
  `OrderEmbedding`s.
* `Cslib.DataStructure.SplayTree.pullback_ordered_tree_list`: order-embedding pullback of an
  `Ordered` tree and key list onto `Fin (elements t).card`.
* `Cslib.DataStructure.SplayTree.exists_splaySeqRotations_le_of_avoidsPattern`:
  uniform `O_s(n)` bounds on rotations, search visits (`rotations + xs.length`),
  and `splaySeqCost` over general `[LinearOrder α]`.
* `Cslib.DataStructure.SplayTree.exists_splayStrategy_linear_of_avoidsPattern`:
  uniform `O_s(n)` bounds on `BSTModel.splayStrategy`'s `touchedCost` and
  `stepCost`.
* `Cslib.DataStructure.SplayTree.exists_splay_traversal_linear`: uniform `O(n)`
  bound on `splaySeqRotations`, `splaySeqCost`, and `splayStrategy` for the
  preorder traversal of any `SearchTree.Ordered` BST `u` starting from any
  `SearchTree.Ordered` BST `t` with `elements t = elements u`.
-/

public section

namespace Cslib.DataStructure.SplayTree

open Cslib.PermutationPattern
open Cslib.DataStructure.SearchTree (elements Ordered mem_elements_node card_elements
  preorder length_preorder mem_preorder_iff_mem_elements)

/-! ### Order-embedding invariance of `splay` and `splaySeq` -/

section OrderEmbedding

variable {α β : Type*}

/-- Map a key function across a `SplayTree.Frame`. -/
private def Frame.map (f : α → β) : Frame α → Frame β
  | .left k r => .left (f k) (r.map f)
  | .right l k => .right (l.map f) (f k)

/-- Map a key function across a `SplayTree.Focus`. -/
private def Focus.map (f : α → β) (fc : Focus α) : Focus β :=
  ⟨f fc.key, fc.leftSub.map f, fc.rightSub.map f, fc.ctx.map (Frame.map f)⟩

private theorem splayUp_map (f : α → β) (x : α) (l r : BinaryTree α) (ctx : List (Frame α)) :
    splayUp (f x) (l.map f) (r.map f) (ctx.map (Frame.map f)) =
      ⟨(splayUp x l r ctx).tree.map f, (splayUp x l r ctx).rotations⟩ := by
  fun_induction splayUp x l r ctx with
  | case1 | case2 | case3 => simp [splayUp, Frame.map, BinaryTree.map]
  | case4 _ _ _ _ _ _ _ _ ih | case5 _ _ _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ _ ih
    | case7 _ _ _ _ _ _ _ _ ih =>
      simp only [BinaryTree.map] at ih
      simp only [List.map_cons, Frame.map, splayUp]
      rw [ih]

private theorem focusSearch_map [LinearOrder α] [LinearOrder β] (e : α ↪o β) (x : α)
    (t : BinaryTree α) (ctx : List (Frame α)) :
    focusSearch (e x) (t.map e) (ctx.map (Frame.map e)) =
      (focusSearch x t ctx).map (Focus.map e) := by
  induction t generalizing ctx with
  | nil => rfl
  | node a l r ihl ihr =>
      simp only [BinaryTree.map, focusSearch, e.lt_iff_lt]
      split_ifs with hxa hax
      · have ih := ihl (.left a r :: ctx)
        simp only [List.map_cons, Frame.map] at ih
        rw [ih]
        cases focusSearch x l (.left a r :: ctx) <;> rfl
      · have ih := ihr (.right l a :: ctx)
        simp only [List.map_cons, Frame.map] at ih
        rw [ih]
        cases focusSearch x r (.right l a :: ctx) <;> rfl
      · rfl

/-- `splay` commutes with `BinaryTree.map e` for any `OrderEmbedding e`,
preserving the exact rotation count. -/
theorem splay_map [LinearOrder α] [LinearOrder β] (e : α ↪o β) (x : α) (t : BinaryTree α) :
    splay (e x) (t.map e) = ⟨(splay x t).tree.map e, (splay x t).rotations⟩ := by
  simp only [splay, ← List.map_nil (f := Frame.map e), focusSearch_map]
  cases focusSearch x t [] with
  | none => rfl
  | some fc =>
      simp only [Option.map_some, Focus.map]
      exact splayUp_map e fc.key fc.leftSub fc.rightSub fc.ctx

private theorem splaySeq_map [LinearOrder α] [LinearOrder β] (e : α ↪o β) (xs : List α)
    (t : BinaryTree α) :
    (splaySeq (xs.map e) (t.map e)).1 = (splaySeq xs t).1.map e ∧
      (splaySeq (xs.map e) (t.map e)).2.map SplayResult.rotations =
        (splaySeq xs t).2.map SplayResult.rotations := by
  induction xs generalizing t with
  | nil => simp [splaySeq]
  | cons x xs ih =>
      simp only [List.map_cons, splaySeq, splay_map]
      obtain ⟨ht, hr⟩ := ih (splay x t).tree
      exact ⟨ht, by simp [hr]⟩

private theorem splaySeqRotations_map [LinearOrder α] [LinearOrder β] (e : α ↪o β) (xs : List α)
    (t : BinaryTree α) :
    splaySeqRotations (xs.map e) (t.map e) = splaySeqRotations xs t := by
  unfold splaySeqRotations
  rw [(splaySeq_map e xs t).2]

private theorem splaySeqCost_map [LinearOrder α] [LinearOrder β] (e : α ↪o β) (xs : List α)
    (t : BinaryTree α) :
    splaySeqCost (xs.map e) (t.map e) = splaySeqCost xs t := by
  have hmap : ∀ l : List (SplayResult α),
      l.map splayCost = (l.map SplayResult.rotations).map (fun r => max r 1) := by
    intro l
    simp [splayCost, List.map_map, Function.comp_def]
  have hmap' : ∀ l : List (SplayResult β),
      l.map splayCost = (l.map SplayResult.rotations).map (fun r => max r 1) := by
    intro l
    simp [splayCost, List.map_map, Function.comp_def]
  unfold splaySeqCost
  rw [hmap', hmap, (splaySeq_map e xs t).2]

end OrderEmbedding

/-! ### List-level pattern avoidance over general ordered key types -/

section Patterns

private theorem avoidsListPattern_map_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ↪o β)
    {s : ℕ} (π : Equiv.Perm (Fin s)) (xs : List α) :
    AvoidsListPattern π (xs.map e) ↔ AvoidsListPattern π xs := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨time, key, htime, hkey, hmem⟩
    have hidx : ∀ i, ∃ x, xs[time i]? = some x ∧ e x = key (π i) := fun i => by
      simpa [List.getElem?_map] using hmem i
    choose x hx hxe using hidx
    refine ⟨time, fun j => x (π.symm j), htime, ?_, ?_⟩
    · intro i j hij
      have hlt : e (x (π.symm i)) < e (x (π.symm j)) := by
        rw [hxe, hxe, π.apply_symm_apply, π.apply_symm_apply]
        exact hkey hij
      exact e.lt_iff_lt.mp hlt
    · intro i
      simpa only [Equiv.symm_apply_apply] using hx i
  · rintro ⟨time, key, htime, hkey, hmem⟩
    refine ⟨time, e ∘ key, htime, e.strictMono.comp hkey, fun i => ?_⟩
    simp [List.getElem?_map, hmem i]

end Patterns

/-! ### Pullback onto `Fin (elements t).card` and cost bridges -/

section Pullback

private theorem splaySeqCost_le_splaySeqRotations_add_length {α : Type*} [LinearOrder α]
    (xs : List α) (t : BinaryTree α) :
    splaySeqCost xs t ≤ splaySeqRotations xs t + xs.length := by
  induction xs generalizing t with
  | nil => simp [splaySeqRotations]
  | cons x xs ih =>
      simp only [splaySeqCost_cons, splaySeqRotations, splaySeq, List.map_cons,
        List.sum_cons, List.length_cons]
      have h1 : splayCost (splay x t) ≤ (splay x t).rotations + 1 := by
        simp only [splayCost]
        omega
      have h2 : splaySeqCost xs (splay x t).tree ≤
          ((splaySeq xs (splay x t).tree).2.map SplayResult.rotations).sum + xs.length :=
        ih (splay x t).tree
      omega

private theorem elements_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (t : BinaryTree α) :
    elements (t.map f) = (elements t).image f := by
  induction t with
  | nil => simp [BinaryTree.map, elements]
  | node a l r ihl ihr =>
      simp [BinaryTree.map, elements, ihl, ihr, Finset.image_insert, Finset.image_union]

private theorem ordered_of_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) {t : BinaryTree α} (ht : Ordered (t.map e)) : Ordered t := by
  induction t with
  | nil => trivial
  | node a l r ihl ihr =>
      simp only [BinaryTree.map, Ordered, elements_map, Finset.mem_image] at ht
      refine ⟨ihl ht.1, ihr ht.2.1, ?_, ?_⟩
      · intro x hx
        exact e.lt_iff_lt.mp (ht.2.2.1 (e x) ⟨x, hx, rfl⟩)
      · intro x hx
        exact e.lt_iff_lt.mp (ht.2.2.2 (e x) ⟨x, hx, rfl⟩)

private theorem exists_tree_map_eq {α β : Type*} [LinearOrder α] (f : β → α)
    (t : BinaryTree α) (hf : ∀ y ∈ elements t, ∃ x : β, f x = y) :
    ∃ t₀ : BinaryTree β, t₀.map f = t := by
  induction t with
  | nil => exact ⟨.nil, rfl⟩
  | node a l r ihl ihr =>
      obtain ⟨a₀, ha₀⟩ := hf a (mem_elements_node.mpr (.inl rfl))
      obtain ⟨l₀, hl₀⟩ := ihl fun y hy => hf y (mem_elements_node.mpr (.inr (.inl hy)))
      obtain ⟨r₀, hr₀⟩ := ihr fun y hy => hf y (mem_elements_node.mpr (.inr (.inr hy)))
      exact ⟨.node a₀ l₀ r₀, by simp [BinaryTree.map, ha₀, hl₀, hr₀]⟩

private theorem exists_list_map_eq {α β : Type*} (f : β → α) (xs : List α)
    (hf : ∀ y ∈ xs, ∃ x : β, f x = y) :
    ∃ xs₀ : List β, xs₀.map f = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
      obtain ⟨x, hx⟩ := hf y List.mem_cons_self
      obtain ⟨xs₀, hxs₀⟩ := ih fun z hz => hf z (List.mem_cons_of_mem y hz)
      exact ⟨x :: xs₀, by simp [hx, hxs₀]⟩

private theorem elements_eq_univ_of_map_orderEmbOfFin {α : Type*} [LinearOrder α]
    {m : ℕ} (e : Fin m ↪o α) (s : Finset α) (hs : Set.range e = (s : Set α))
    {t₀ : BinaryTree (Fin m)} (ht : elements (t₀.map e) = s) :
    elements t₀ = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true]
  have hei : e i ∈ elements (t₀.map e) := by
    rw [ht]
    have : e i ∈ Set.range e := ⟨i, rfl⟩
    rwa [hs] at this
  rw [elements_map] at hei
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hei
  rwa [e.injective hji] at hj

/-- Pull back an `Ordered` tree `t` and list `xs` of keys in `t` along the canonical
order embedding `(elements t).orderEmbOfFin rfl` onto `Fin (elements t).card`. -/
theorem pullback_ordered_tree_list {α : Type*} [LinearOrder α] (t : BinaryTree α) (xs : List α)
    (ht : Ordered t) (hxs : ∀ x ∈ xs, x ∈ elements t) :
    ∃ (e : Fin (elements t).card ↪o α)
      (t₀ : BinaryTree (Fin (elements t).card)) (xs₀ : List (Fin (elements t).card)),
      t₀.map e = t ∧ xs₀.map e = xs ∧ Ordered t₀ ∧ elements t₀ = Finset.univ := by
  let e : Fin (elements t).card ↪o α := (elements t).orderEmbOfFin rfl
  have hrange : Set.range e = (elements t : Set α) := Finset.range_orderEmbOfFin (elements t) rfl
  have hmem : ∀ y ∈ elements t, ∃ i : Fin (elements t).card, e i = y := fun y hy =>
    Set.mem_range.mp (hrange.symm ▸ hy)
  obtain ⟨t₀, ht₀_map⟩ := exists_tree_map_eq e t hmem
  obtain ⟨xs₀, hxs₀_map⟩ := exists_list_map_eq e xs fun y hy => hmem y (hxs y hy)
  exact ⟨e, t₀, xs₀, ht₀_map, hxs₀_map, ordered_of_map_orderEmbedding e (ht₀_map.symm ▸ ht),
    elements_eq_univ_of_map_orderEmbOfFin e (elements t) hrange (ht₀_map.symm ▸ rfl)⟩

private theorem pullback_splaySeq {α : Type*} [LinearOrder α] {s : ℕ}
    (π : Equiv.Perm (Fin s)) (t : BinaryTree α) (xs : List α)
    (ht : Ordered t) (hxs : ∀ x ∈ xs, x ∈ elements t)
    (havoid : AvoidsListPattern π xs) :
    ∃ (t₀ : BinaryTree (Fin (elements t).card)) (xs₀ : List (Fin (elements t).card)),
      Ordered t₀ ∧ elements t₀ = Finset.univ ∧
      xs₀.length = xs.length ∧
      AvoidsPermutation π (Geometry.initialGrid xs₀) ∧
      splaySeqRotations xs t = splaySeqRotations xs₀ t₀ ∧
      splaySeqCost xs t = splaySeqCost xs₀ t₀ := by
  obtain ⟨e, t₀, xs₀, ht₀_map, hxs₀_map, ht₀, hfull⟩ := pullback_ordered_tree_list t xs ht hxs
  have hav₀ : AvoidsPermutation π (Geometry.initialGrid xs₀) := by
    rw [Geometry.avoidsPermutation_initialGrid_iff, ← avoidsListPattern_map_iff e, hxs₀_map]
    exact havoid
  have hrot : splaySeqRotations (xs₀.map e) (t₀.map e) = splaySeqRotations xs₀ t₀ :=
    splaySeqRotations_map e xs₀ t₀
  have hcost : splaySeqCost (xs₀.map e) (t₀.map e) = splaySeqCost xs₀ t₀ :=
    splaySeqCost_map e xs₀ t₀
  rw [hxs₀_map, ht₀_map] at hrot hcost
  refine ⟨t₀, xs₀, ht₀, hfull, ?_, hav₀, hrot, hcost⟩
  · rw [← hxs₀_map, List.length_map]

end Pullback

/-! ### Headline pattern-avoiding and traversal theorems -/

section Headlines

private theorem exists_splaySeqRotations_le_of_avoidsPermutation (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) {n : ℕ} (t : BinaryTree (Fin n)) (xs : List (Fin n)),
      Ordered t → elements t = Finset.univ → xs.length = n →
      AvoidsPermutation π (Geometry.initialGrid xs) →
      splaySeqRotations xs t + xs.length ≤ C * xs.length ∧
        splaySeqRotations xs t ≤ C * xs.length ∧
        splaySeqCost xs t ≤ C * xs.length := by
  obtain ⟨C, hC⟩ := Stamped.exists_search_cost_bound s
  refine ⟨C, fun π {n} t xs ht hfull hlen havoid => ?_⟩
  obtain ⟨rows, reqs, sum, cert⟩ := Stamped.exists_certified_search_rows t ht hfull xs
  have hrlen : rows.length = xs.length := by
    simpa only [List.length_map] using congrArg List.length reqs
  have hbound := hC π rows cert (hrlen.trans hlen) (reqs ▸ havoid)
  have hvis : splaySeqRotations xs t + xs.length ≤ C * xs.length := by
    simpa only [sum, hrlen] using hbound
  have hcost := splaySeqCost_le_splaySeqRotations_add_length xs t
  exact ⟨hvis, by omega, hcost.trans hvis⟩

/-- **Pattern-avoiding splay theorem over general `[LinearOrder α]`**: for every
pattern size `s`, there is a uniform constant `C` bounding total rotations,
visits (`rotations + xs.length`), and `splaySeqCost` by `C * xs.length` whenever
`xs` accesses keys of an `Ordered` tree `t` with `xs.length = (elements t).card`
and avoids a pattern `π : Equiv.Perm (Fin s)`. -/
theorem exists_splaySeqRotations_le_of_avoidsPattern (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) {α : Type*} [LinearOrder α]
      (t : BinaryTree α) (xs : List α),
      Ordered t → (∀ x ∈ xs, x ∈ elements t) → xs.length = (elements t).card →
      AvoidsListPattern π xs →
      splaySeqRotations xs t + xs.length ≤ C * xs.length ∧
        splaySeqRotations xs t ≤ C * xs.length ∧
        splaySeqCost xs t ≤ C * xs.length := by
  obtain ⟨C, hC⟩ := exists_splaySeqRotations_le_of_avoidsPermutation s
  refine ⟨C, fun π {α} _ t xs ht hxs hlen havoid => ?_⟩
  obtain ⟨t₀, xs₀, ht₀, hfull, hlen₀, hav₀, hrot, hcost⟩ :=
    pullback_splaySeq π t xs ht hxs havoid
  obtain ⟨h1, h2, h3⟩ := hC π t₀ xs₀ ht₀ hfull (hlen₀.trans hlen) hav₀
  have h1' : splaySeqRotations xs t + xs.length ≤ C * xs.length := by
    simpa only [hrot, hlen₀] using h1
  have h2' : splaySeqRotations xs t ≤ C * xs.length := by
    simpa only [hrot, hlen₀] using h2
  have h3' : splaySeqCost xs t ≤ C * xs.length := by
    simpa only [hcost, hlen₀] using h3
  exact ⟨h1', h2', h3'⟩

private theorem splayStrategy_bounds_of_cost_le {α : Type*} [LinearOrder α]
    {t : BinaryTree α} (ht : Ordered t) {xs : List α} (hxs : ∀ x ∈ xs, x ∈ elements t)
    {C n : ℕ} (hcost : splaySeqCost xs t ≤ C * n) :
    (splayStrategy.execute ht hxs).touchedCost ≤ 4 * C * n ∧
      (splayStrategy.execute ht hxs).stepCost ≤ 4 * C * n := by
  have htouch := splayStrategy_touchedCost_le ht hxs
  have hstep := splayStrategy_stepCost_le ht hxs
  refine ⟨?_, ?_⟩
  · calc (splayStrategy.execute ht hxs).touchedCost
        ≤ 2 * splaySeqCost xs t := htouch
      _ ≤ 2 * (C * n) := Nat.mul_le_mul_left 2 hcost
      _ ≤ 4 * C * n := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · calc (splayStrategy.execute ht hxs).stepCost
        ≤ 4 * splaySeqCost xs t := hstep
      _ ≤ 4 * (C * n) := Nat.mul_le_mul_left 4 hcost
      _ = 4 * C * n := (Nat.mul_assoc 4 C n).symm

/-- **Pointer-and-rotation `BSTModel.splayStrategy` bound over `[LinearOrder α]`**:
for any `Ordered` tree `t` and pattern-avoiding access sequence `xs` of length
`(elements t).card`, both `touchedCost` and `stepCost` are `≤ C * xs.length`. -/
theorem exists_splayStrategy_linear_of_avoidsPattern (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) {α : Type*} [LinearOrder α]
      (t : BinaryTree α) (ht : Ordered t) (xs : List α) (hxs : ∀ x ∈ xs, x ∈ elements t),
      xs.length = (elements t).card → AvoidsListPattern π xs →
      (splayStrategy.execute ht hxs).touchedCost ≤ C * xs.length ∧
        (splayStrategy.execute ht hxs).stepCost ≤ C * xs.length := by
  obtain ⟨C, hC⟩ := exists_splaySeqRotations_le_of_avoidsPattern s
  exact ⟨4 * C, fun π {α} _ t ht xs hxs hlen havoid =>
    splayStrategy_bounds_of_cost_le ht hxs (hC π t xs ht hxs hlen havoid).2.2⟩

/-- **Splay Preorder Traversal Theorem**: there is a universal constant `C` such
that for any `[LinearOrder α]` and any two `SearchTree.Ordered` trees
`t u : BinaryTree α` storing the same key set (`elements t = elements u`),
accessing `SearchTree.preorder u` starting from `t` incurs at most
`C * (elements t).card` visits, rotations, `splaySeqCost`, `splayStrategy`
`touchedCost`, and `splayStrategy` `stepCost`. -/
theorem exists_splay_traversal_linear :
    ∃ C : ℕ, ∀ {α : Type*} [LinearOrder α] (t u : BinaryTree α)
      (ht : Ordered t), Ordered u → (heq : elements t = elements u) →
      let hpre : ∀ x ∈ preorder u, x ∈ elements t := fun _ hx =>
        heq ▸ mem_preorder_iff_mem_elements.mp hx
      splaySeqRotations (preorder u) t + (preorder u).length ≤ C * (elements t).card ∧
        splaySeqRotations (preorder u) t ≤ C * (elements t).card ∧
        splaySeqCost (preorder u) t ≤ C * (elements t).card ∧
        (splayStrategy.execute ht hpre).touchedCost ≤ C * (elements t).card ∧
        (splayStrategy.execute ht hpre).stepCost ≤ C * (elements t).card := by
  obtain ⟨C, hC⟩ := exists_splaySeqRotations_le_of_avoidsPattern 3
  refine ⟨4 * C, fun {α} _ t u ht hu heq => ?_⟩
  dsimp only
  have hpre : ∀ x ∈ preorder u, x ∈ elements t := fun _ hx =>
    heq ▸ mem_preorder_iff_mem_elements.mp hx
  have hlen : (preorder u).length = (elements t).card := by
    rw [length_preorder, ← card_elements hu, heq]
  have hav : AvoidsListPattern pattern231 (preorder u) := hu.avoids231_preorder
  obtain ⟨hvis, hrot, hcost⟩ := hC pattern231 t (preorder u) ht hpre hlen hav
  rw [hlen] at hvis hrot hcost
  have hmul : C * (elements t).card ≤ 4 * C * (elements t).card :=
    Nat.mul_le_mul_right _ (by omega)
  obtain ⟨htouch, hstep⟩ := splayStrategy_bounds_of_cost_le ht hpre hcost
  exact ⟨by rw [hlen]; exact hvis.trans hmul, hrot.trans hmul, hcost.trans hmul, htouch, hstep⟩

end Headlines

end Cslib.DataStructure.SplayTree
