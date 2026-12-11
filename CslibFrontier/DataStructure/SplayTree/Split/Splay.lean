/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Basic
public import CslibFrontier.DataStructure.SplayTree.Split.Forest
import CslibFrontier.DataStructure.SplayTree.Geometry.Traversal
import CslibFrontier.DataStructure.SplayTree.PatternLinear
import CslibFrontier.DataStructure.SplayTree.SplayTrace

/-!
# Linear split bounds for bottom-up Splay trees

This module formalizes chronological splitting for bottom-up Splay trees (`SplayTree.splay`)
and proves that both total search-path visits (`splitCost`) and total edge rotations
(`splitRotations`) are `O(n)` on any split sequence.

## Distinction from `SplayTree.split`

`Cslib.DataStructure.SplayTree.split` retains the pivot `x` in `left` (partitioning keys into
`≤ x` and `> x`). In contrast, `splitDelete` splays `x` to the root via `SplayTree.splay` and
**deletes** the root node, partitioning the remaining keys into `< x` and `> x`. Each subsequent
split in `splitCost` and `splitRotations` operates independently inside the surviving component
of `Forest` without modifying other components.

Adapted from [Zhou2026DynamicallySuboptimal]:
https://github.com/orbitingflea/dynamically-suboptimal/blob/cec89367d5137bf8334b522171bdb377db2ac8cf/DynamicallySuboptimal/Abstract.lean
(definitions at lines 24–158, theorems `Abstract.splay_split_linear` and
`Abstract.splay_split_rotations` at lines 422–434; generalized to arbitrary `[LinearOrder α]`,
and dropping `List.Nodup` from the linear bounds so repeated pivots act as zero-cost no-ops while
retaining `List.Nodup` and key presence on `splitCost_eq_splitRotations_add_length`).

## Main definitions

* `Cslib.DataStructure.SplayTree.Split.splitDelete`: splay `x` to the root and delete it,
  returning the `< x` and `> x` subtrees together with the rotation count.
* `Cslib.DataStructure.SplayTree.Split.splitVisitOp`, `splitRotationOp`: single-component split
  steps charging visit count (`rotations + 1`) and rotation count (`rotations`), respectively.
* `Cslib.DataStructure.SplayTree.Split.splitCost`, `splitRotations`: total search-path vertex
  visits and total elementary rotations over a chronological split sequence.

## Main results

* `Cslib.DataStructure.SplayTree.Split.exists_splay_splitCost_linear`: uniform `O(n)` bound on
  `splitCost xs t` for any `SearchTree.Ordered` BST `t : BinaryTree α` over `[LinearOrder α]` and
  any pivot sequence `xs` of keys in `t` (allowing repeated pivots).
* `Cslib.DataStructure.SplayTree.Split.splitCost_eq_splitRotations_add_length`: for duplicate-free
  pivot lists inside `elements t`, `splitCost xs t = splitRotations xs t + xs.length`.
* `Cslib.DataStructure.SplayTree.Split.splitRotations_le_splitCost`: `splitRotations` never
  exceeds `splitCost`.
* `Cslib.DataStructure.SplayTree.Split.exists_splay_splitRotations_linear`: uniform `O(n)` bound
  on `splitRotations xs t` over general `[LinearOrder α]`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Split

open Cslib.DataStructure.SearchTree (elements Ordered mem_elements_node inorder
  inorder_map mem_inorder_node mem_inorder_iff_mem_elements ordered_iff_pairwise_inorder
  preorder mem_preorder_iff_mem_elements)
open Cslib.DataStructure.SplayTree
open Cslib.DataStructure.SplayTree.Geometry
open Cslib.DataStructure.SplayTree.Stamped
open Cslib.PermutationPattern (pattern231)

/-! ### Split-and-delete operations over `SplayTree.splay` -/

section Operations

variable {α : Type*} [LinearOrder α]

/-- Split `t` at `x` by splaying `x` to the root and deleting the root node, partitioning the
remaining keys into `< x` (`left`) and `> x` (`right`). Unlike `SplayTree.split`, which retains
`x` in `left`, `splitDelete` removes `x` (returning `⟨.nil, .nil, 0⟩` if `x` is not at the
splayed root). -/
@[expose] def splitDelete (x : α) (t : BinaryTree α) : SplitResult α :=
  let res := splay x t
  match res.tree with
  | .node r l R => if r = x then ⟨l, R, res.rotations⟩ else ⟨.nil, .nil, 0⟩
  | .nil => ⟨.nil, .nil, 0⟩

/-- Single-component split-and-delete step charging search-path vertex visits (`rotations + 1`),
or `0` when `x` is not at the splayed root. -/
@[expose] def splitVisitOp (t : BinaryTree α) (x : α) : SplitOutcome (BinaryTree α) :=
  let res := splay x t
  match res.tree with
  | .node r l R => if r = x then ⟨l, R, res.rotations + 1⟩ else ⟨.nil, .nil, 0⟩
  | .nil => ⟨.nil, .nil, 0⟩

/-- Single-component split-and-delete step charging elementary edge rotations (`rotations`). -/
@[expose] def splitRotationOp (t : BinaryTree α) (x : α) : SplitOutcome (BinaryTree α) :=
  let d := splitDelete x t
  ⟨d.left, d.right, d.rotations⟩

/-- Total search-path vertices visited across chronological splits `xs` starting from `t`. -/
@[expose] def splitCost (xs : List α) (t : BinaryTree α) : ℕ :=
  (Forest.run splitVisitOp (.component t) xs).2

/-- Total elementary edge rotations executed across chronological splits `xs` starting from `t`. -/
@[expose] def splitRotations (xs : List α) (t : BinaryTree α) : ℕ :=
  (Forest.run splitRotationOp (.component t) xs).2

end Operations

/-! ### Stamped single-component split step -/

section SingleStep

variable {n : ℕ}

private structure Component (H : History n) (now : ℕ) (dom : Fin n → Prop)
    (t : BinaryTree (Entry (Fin n))) : Prop where
  ordered : Ordered (t.map Entry.key)
  closed : ClosedInterval (t.map Entry.key)
  keys : ∀ y, y ∈ elements (t.map Entry.key) ↔ dom y
  valid : Valid t
  older : Older now t
  dates : ∀ e ∈ inorder t, (e.date : ℤ) = colHeightBelow H e.key now

private theorem component_initial (t : BinaryTree (Fin n)) (ht : Ordered t)
    (hfull : elements t = Finset.univ) :
    Component ∅ 1 (fun _ => True) (Stamped.initial t) := by
  have he := initial_erase t
  obtain ⟨hv, ho⟩ := valid_initial t
  refine ⟨he.symm ▸ ht, ?_, ?_, hv, ho, initial_dates t⟩
  · rw [he]
    exact fun _ _ _ _ y _ => mem_inorder_iff_mem_elements.mpr (hfull ▸ Finset.mem_univ y)
  · rw [he]
    exact fun y => ⟨fun _ => trivial, fun _ => hfull ▸ Finset.mem_univ y⟩

private theorem key_mem {e : Entry (Fin n)} {u : BinaryTree (Entry (Fin n))} (he : e ∈ inorder u) :
    e.key ∈ elements (u.map Entry.key) :=
  mem_inorder_iff_mem_elements.mp (by rw [inorder_map]; exact List.mem_map_of_mem he)

private theorem component_untouched {H : History n} {now : ℕ} {dom : Fin n → Prop}
    {t : BinaryTree (Entry (Fin n))} (h : Component H now dom t) (hb : HistoryBelow H now)
    (marks : Finset (Fin n)) (sep : ∀ y ∈ marks, ¬dom y) :
    Component (addRow H marks now) (now + 1) dom t := by
  refine ⟨h.ordered, h.closed, h.keys, h.valid,
    fun e he => (h.older e he).trans_le (Nat.le_succ _), ?_⟩
  intro e he
  have hn : e.key ∉ marks := fun hm => sep e.key hm ((h.keys _).mp (key_mem he))
  rw [colHeightBelow_add_visit hb, ite_eq_right hn]
  exact h.dates e he

private theorem rebuild_root {α : Type*} (stamp : Role → α → α) (x : α) (l r : BinaryTree α)
    (fs : List (Stamped.Frame α)) :
    ∃ l' r', rebuild stamp x l r fs = .node (stamp .root x) l' r' := by
  induction l, r, fs using rebuild.induct stamp <;> first | exact ⟨_, _, rfl⟩ | assumption

private theorem child_mem_iff {α : Type*} {dom : α → Prop} {x : α}
    {root sa sb : Finset α} {P : α → Prop} (keys : ∀ y, y ∈ root ↔ dom y)
    (hnode : ∀ y, y ∈ root ↔ y = x ∨ y ∈ sa ∨ y ∈ sb)
    (hP : ∀ y ∈ sa, P y) (hnx : ¬P x) (hnb : ∀ y ∈ sb, ¬P y) (y : α) :
    y ∈ sa ↔ dom y ∧ P y := by
  refine ⟨fun hy => ⟨(keys y).mp ((hnode y).mpr (.inr (.inl hy))), hP y hy⟩, ?_⟩
  rintro ⟨hd, hp⟩
  rcases (hnode y).mp ((keys y).mpr hd) with rfl | h | h
  exacts [(hnx hp).elim, h, (hnb y h hp).elim]

private theorem split_child_keys {α : Type*} [LinearOrder α] {dom : α → Prop} {x : α}
    {l r : BinaryTree α} (ordered : Ordered (.node x l r))
    (keys : ∀ y, y ∈ elements (.node x l r) ↔ dom y) :
    (∀ y, y ∈ elements l ↔ dom y ∧ y < x) ∧ (∀ y, y ∈ elements r ↔ dom y ∧ x < y) :=
  ⟨child_mem_iff keys (fun _ => mem_elements_node) ordered.2.2.1 (lt_irrefl x)
      fun _ hy h => lt_asymm h (ordered.2.2.2 _ hy),
    child_mem_iff keys (fun _ => mem_elements_node.trans (or_congr_right or_comm))
      ordered.2.2.2 (lt_irrefl x) fun _ hy h => lt_asymm h (ordered.2.2.1 _ hy)⟩

private theorem component_children_of_splay {H : History n} {now : ℕ} {dom : Fin n → Prop}
    {t : BinaryTree (Entry (Fin n))} (h : Component H now dom t) (hb : HistoryBelow H now)
    {x : Fin n} {s : Spine (Entry (Fin n))} (focus : s.focus.key = x) (old : s.before = t)
    (hloc : locate id x [] (t.map Entry.key) = some (s.map Entry.key))
    {l r : BinaryTree (Entry (Fin n))}
    (shape : s.stampedAfter now = .node (s.focus.stamp now .root) l r) :
    (s.map Entry.key).after = .node x (l.map Entry.key) (r.map Entry.key) ∧
      ((inorder s.before).map Entry.key).Nodup ∧
      Component (addRow H (markedSearchRow s).marks now) (now + 1) (fun y => dom y ∧ y < x) l ∧
      Component (addRow H (markedSearchRow s).marks now) (now + 1) (fun y => dom y ∧ x < y) r := by
  have prev : (s.map Entry.key).before = t.map Entry.key := locate_before id x [] _ hloc
  have erased : (s.map Entry.key).after = .node x (l.map Entry.key) (r.map Entry.key) := by
    rw [← Spine.erase_stampedAfter s now, shape]
    simp only [BinaryTree.map, Entry.stamp, focus]
  have inorder_eq : inorder (.node x (l.map Entry.key) (r.map Entry.key)) =
      inorder (t.map Entry.key) := by
    rw [← erased, Spine.inorder_after, prev]
  have ordered : Ordered (.node x (l.map Entry.key) (r.map Entry.key)) :=
    ordered_iff_pairwise_inorder.mpr (inorder_eq ▸ ordered_iff_pairwise_inorder.mp h.ordered)
  have closed : ClosedInterval (.node x (l.map Entry.key) (r.map Entry.key)) :=
    fun a ha b hb z hz => inorder_eq ▸ h.closed a (inorder_eq ▸ ha) b (inorder_eq ▸ hb) z hz
  have elem_eq (y : Fin n) :
      y ∈ elements (.node x (l.map Entry.key) (r.map Entry.key)) ↔
        y ∈ elements (t.map Entry.key) := by
    rw [← mem_inorder_iff_mem_elements, ← mem_inorder_iff_mem_elements, inorder_eq]
  obtain ⟨leftKeys, rightKeys⟩ := split_child_keys ordered (fun y => (elem_eq y).trans (h.keys y))
  have nd : ((inorder s.before).map Entry.key).Nodup := by
    rw [old, ← inorder_map]
    exact h.ordered.nodup_inorder
  obtain ⟨valid, older⟩ := s.valid_stampedAfter now (old ▸ h.valid) (old ▸ h.older)
  have dates : ∀ e ∈ inorder (s.stampedAfter now), (e.date : ℤ) =
      colHeightBelow (addRow H (markedSearchRow s).marks now) e.key (now + 1 : ℕ) := by
    intro e hm
    obtain ⟨z, hz, zk, eq⟩ := s.survivor_date now nd hm
    rw [eq, colHeightBelow_add_visit hb, markedSearchRow]
    simp only [List.mem_toFinset]
    split_ifs
    · rfl
    · rw [← zk]; exact h.dates z (old ▸ hz)
  rw [shape] at valid older dates
  refine ⟨erased, nd, ?_, ?_⟩
  · exact ⟨ordered.1, closed.left ordered, leftKeys, valid.1, (older_node_iff.mp older).2.1,
      fun e he => dates e (mem_inorder_node.mpr (.inl he))⟩
  · exact ⟨ordered.2.1, closed.right ordered, rightKeys, valid.2.1, (older_node_iff.mp older).2.2,
      fun e he => dates e (mem_inorder_node.mpr (.inr (.inr he)))⟩

private theorem component_step {H : History n} {now : ℕ} {dom : Fin n → Prop}
    {t : BinaryTree (Entry (Fin n))} (h : Component H now dom t) (hb : HistoryBelow H now)
    {x : Fin n} (hx : dom x) :
    ∃ (row : MarkedRow n) (l r : BinaryTree (Entry (Fin n))), row.request = x ∧
      (∀ y ∈ row.marks, dom y) ∧
      splitVisitOp (t.map Entry.key) x = ⟨l.map Entry.key, r.map Entry.key, row.marks.card⟩ ∧
      RowFacts H now row ∧
      row.marks.card + 2 * (Stamped.potential l + Stamped.potential r) ≤
        2 * Stamped.potential t + 32 * (1 + row.charged.card) ∧
      Component (addRow H row.marks now) (now + 1) (fun y => dom y ∧ y < x) l ∧
      Component (addRow H row.marks now) (now + 1) (fun y => dom y ∧ x < y) r := by
  obtain ⟨s, hl⟩ := Option.isSome_iff_exists.mp
    (locate_isSome_of_ordered_mem Entry.key h.ordered ((h.keys x).mpr hx) [])
  have focus := locate_focus Entry.key x [] t hl
  have old : s.before = t := locate_before Entry.key x [] t hl
  have hloc : locate id x [] (t.map Entry.key) = some (s.map Entry.key) := by
    simpa [hl] using locate_map Entry.key x t []
  have hspec := locate_id_spec hloc
  obtain ⟨l, r, shape⟩ := rebuild_root (Entry.stamp now) s.focus s.left s.right s.frames
  change s.stampedAfter now = .node (s.focus.stamp now .root) l r at shape
  obtain ⟨erased, nd, cl, cr⟩ := component_children_of_splay h hb focus old hloc shape
  have pn := s.nodup_path Entry.key nd
  have card : (markedSearchRow s).marks.card = s.path.length :=
    (List.toFinset_card_of_nodup pn).trans (List.length_map _)
  have balance := search_step_balance s now (old ▸ h.valid) pn
  rw [shape, old] at balance
  simp only [Stamped.potential, Stamped.treeFlagSum] at balance ⊢
  refine ⟨markedSearchRow s, l, r, focus, ?_, ?_,
    search_step_facts_of_closed h.ordered h.closed h.valid h.dates hl, by omega, cl, cr⟩
  · intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact (h.keys _).mp (key_mem (old ▸ s.inorder_perm_path_offPath.mem_iff.mpr
      (List.mem_append_left _ he)))
  · have htree : (splay x (t.map Entry.key)).tree = .node x (l.map Entry.key) (r.map Entry.key) :=
      hspec.1.symm.trans erased
    have hrot : (splay x (t.map Entry.key)).rotations + 1 = (markedSearchRow s).marks.card := by
      rw [card, ← hspec.2.2.1]
      simp [Spine.path, Spine.map]
    simp [splitVisitOp, htree, hrot]

end SingleStep

/-! ### Dated forest execution and certified trace -/

section ForestRun

variable {n : ℕ}

private abbrev DatedForest (n : ℕ) := Forest (Fin n) (BinaryTree (Entry (Fin n)))

private def eraseForest : DatedForest n → Forest (Fin n) (BinaryTree (Fin n))
  | .component t => .component (t.map Entry.key)
  | .cut p l r => .cut p (eraseForest l) (eraseForest r)

private def forestPotential : DatedForest n → ℕ
  | .component t => Stamped.potential t
  | .cut _ l r => forestPotential l + forestPotential r

private def ContainsCut (x : Fin n) : DatedForest n → Prop
  | .component _ => False
  | .cut p l r => x = p ∨ ContainsCut x l ∨ ContainsCut x r

private def ValidForest (H : History n) (now : ℕ) (dom : Fin n → Prop) : DatedForest n → Prop
  | .component t => Component H now dom t
  | .cut p l r => ValidForest H now (fun y => dom y ∧ y < p) l ∧
      ValidForest H now (fun y => dom y ∧ p < y) r

private theorem untouched_forest {now : ℕ} {H : History n} (hb : HistoryBelow H now)
    (marks : Finset (Fin n)) (F : DatedForest n) (dom : Fin n → Prop)
    (valid : ValidForest H now dom F) (sep : ∀ y ∈ marks, ¬dom y) :
    ValidForest (addRow H marks now) (now + 1) dom F := by
  induction F generalizing dom with
  | component t => exact component_untouched valid hb marks sep
  | cut p l r il ir =>
    exact ⟨il _ valid.1 (fun y hy h => sep y hy h.1),
      ir _ valid.2 (fun y hy h => sep y hy h.1)⟩

private theorem forest_step {now : ℕ} {H : History n} (hb : HistoryBelow H now)
    (F : DatedForest n) (dom : Fin n → Prop) (x : Fin n)
    (valid : ValidForest H now dom F) (hx : dom x) (fresh : ¬ ContainsCut x F) :
    ∃ (row : MarkedRow n) (next : DatedForest n),
      row.request = x ∧ (∀ y ∈ row.marks, dom y) ∧
      Forest.step splitVisitOp (eraseForest F) x = (eraseForest next, row.marks.card) ∧
      RowFacts H now row ∧
      row.marks.card + 2 * forestPotential next ≤
        2 * forestPotential F + 32 * (1 + row.charged.card) ∧
      ValidForest (addRow H row.marks now) (now + 1) dom next ∧
      (∀ y, ContainsCut y next → y = x ∨ ContainsCut y F) := by
  induction F generalizing dom with
  | component t =>
    obtain ⟨row, l, r, req, marks, step, facts, bal, vl, vr⟩ := component_step valid hb hx
    refine ⟨row, .cut x (.component l) (.component r), req, marks, ?_, facts, bal, ⟨vl, vr⟩, ?_⟩
    · simp [eraseForest, Forest.step, step]
    · intro y hc
      simpa [ContainsCut] using hc
  | cut p l r il ir =>
    change ¬(x = p ∨ ContainsCut x l ∨ ContainsCut x r) at fresh
    rcases lt_trichotomy x p with xp | xp | px
    · obtain ⟨row, next, req, marks, step, facts, bal, vnext, keys⟩ :=
        il _ valid.1 ⟨hx, xp⟩ (fun h => fresh (Or.inr (Or.inl h)))
      have vr := untouched_forest hb row.marks r _ valid.2
        (fun y hy h => lt_asymm (marks y hy).2 h.2)
      refine ⟨row, .cut p next r, req, fun y hy => (marks y hy).1,
        ?_, facts, ?_, ⟨vnext, vr⟩, ?_⟩
      · simp [eraseForest, Forest.step, xp, step]
      · simp only [forestPotential]
        omega
      · intro y hc
        rcases hc with h | h | h
        · exact Or.inr (Or.inl h)
        · rcases keys y h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    · exact (fresh (Or.inl xp)).elim
    · obtain ⟨row, next, req, marks, step, facts, bal, vnext, keys⟩ :=
        ir _ valid.2 ⟨hx, px⟩ (fun h => fresh (Or.inr (Or.inr h)))
      have vl := untouched_forest hb row.marks l _ valid.1
        (fun y hy h => lt_asymm h.2 (marks y hy).2)
      refine ⟨row, .cut p l next, req, fun y hy => (marks y hy).1,
        ?_, facts, ?_, ⟨vl, vnext⟩, ?_⟩
      · simp [eraseForest, Forest.step, px, not_lt.mpr px.le, step]
      · simp only [forestPotential]
        omega
      · intro y hc
        rcases hc with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases keys y h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))

private theorem forest_rows (xs : List (Fin n)) (nd : xs.Nodup) (F : DatedForest n)
    (H : History n) (now : ℕ) (hb : HistoryBelow H now)
    (valid : ValidForest H now (fun _ => True) F)
    (fresh : ∀ x ∈ xs, ¬ ContainsCut x F) :
    ∃ rows : List (MarkedRow n), rows.map MarkedRow.request = xs ∧
      (rows.map (fun row => row.marks.card)).sum =
        (Forest.run splitVisitOp (eraseForest F) xs).2 ∧
      SearchCertificate H now (forestPotential F) rows := by
  induction xs generalizing F H now with
  | nil => exact ⟨[], rfl, rfl, trivial⟩
  | cons x xs ih =>
    obtain ⟨row, next, req, _, step, facts, bal, vnext, keys⟩ :=
      forest_step hb F _ x valid trivial (fresh x List.mem_cons_self)
    obtain ⟨notMem, tailnd⟩ := List.nodup_cons.mp nd
    obtain ⟨rows, reqs, cost, cert⟩ := ih tailnd next _ _ (addRow_historyBelow_succ hb) vnext
      (fun y hy h => (keys y h).elim (fun eq => notMem (eq ▸ hy))
        (fresh y (List.mem_cons_of_mem _ hy)))
    refine ⟨row :: rows, by simp [req, reqs], ?_, facts, forestPotential next, bal, cert⟩
    simp [Forest.run, step, cost]

private theorem exists_certified_splay_split_rows (t : BinaryTree (Fin n)) (ht : Ordered t)
    (hfull : elements t = Finset.univ) (xs : List (Fin n)) (nd : xs.Nodup) :
    ∃ rows : List (MarkedRow n), rows.map MarkedRow.request = xs ∧
      (rows.map (fun row => row.marks.card)).sum = splitCost xs t ∧
      SearchCertificate ∅ 1 0 rows := by
  have h := forest_rows xs nd (.component (Stamped.initial t))
    ∅ 1 (historyBelow_empty _ _) (component_initial t ht hfull) (fun _ _ => id)
  simpa only [splitCost, eraseForest, initial_erase, forestPotential, potential_initial] using h

end ForestRun

/-! ### Order-embedding invariance and pullback -/

section Map

private theorem splitVisitOp_map {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ↪o β)
    (t : BinaryTree α) (x : α) :
    splitVisitOp (t.map e) (e x) =
      ⟨(splitVisitOp t x).left.map e, (splitVisitOp t x).right.map e,
        (splitVisitOp t x).cost⟩ := by
  simp only [splitVisitOp, splay_map]
  cases (splay x t).tree with
  | nil => rfl
  | node r l R =>
    simp only [BinaryTree.map, e.injective.eq_iff]
    split_ifs <;> rfl

private theorem splitRotationOp_map {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ↪o β)
    (t : BinaryTree α) (x : α) :
    splitRotationOp (t.map e) (e x) =
      ⟨(splitRotationOp t x).left.map e, (splitRotationOp t x).right.map e,
        (splitRotationOp t x).cost⟩ := by
  simp only [splitRotationOp, splitDelete, splay_map]
  cases (splay x t).tree with
  | nil => rfl
  | node r l R =>
    simp only [BinaryTree.map, e.injective.eq_iff]
    split_ifs <;> rfl

private theorem splitCost_map {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ↪o β)
    (xs : List α) (t : BinaryTree α) :
    splitCost (xs.map e) (t.map e) = splitCost xs t := by
  unfold splitCost
  have h := Forest.run_map e (BinaryTree.map e) (splitVisitOp_map e) (.component t) xs
  exact congrArg Prod.snd h

private theorem splitRotations_map {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ↪o β)
    (xs : List α) (t : BinaryTree α) :
    splitRotations (xs.map e) (t.map e) = splitRotations xs t := by
  unfold splitRotations
  have h := Forest.run_map e (BinaryTree.map e) (splitRotationOp_map e) (.component t) xs
  exact congrArg Prod.snd h

private theorem pullback_split {α : Type*} [LinearOrder α] (t : BinaryTree α) (xs : List α)
    (ht : Ordered t) (hxs : ∀ x ∈ xs, x ∈ elements t) :
    ∃ (t₀ : BinaryTree (Fin (elements t).card)) (xs₀ : List (Fin (elements t).card)),
      Ordered t₀ ∧ elements t₀ = Finset.univ ∧
      splitCost xs t = splitCost xs₀ t₀ ∧ splitRotations xs t = splitRotations xs₀ t₀ := by
  obtain ⟨e, t₀, xs₀, ht₀, hxs₀, ho, hfull⟩ := pullback_ordered_tree_list t xs ht hxs
  refine ⟨t₀, xs₀, ho, hfull, ?_, ?_⟩
  · have hcost := splitCost_map e xs₀ t₀
    rwa [hxs₀, ht₀] at hcost
  · have hrot := splitRotations_map e xs₀ t₀
    rwa [hxs₀, ht₀] at hrot

end Map

/-! ### Linear split bounds and rotation-vs-visit identity -/

section Theorems

private theorem exists_splay_splitCost_linear_fin :
    ∃ C : ℕ, ∀ {n : ℕ} (t : BinaryTree (Fin n)),
      Ordered t → elements t = Finset.univ → ∀ xs : List (Fin n),
      splitCost xs t ≤ C * n := by
  obtain ⟨C, count⟩ := exists_search_cost_bound 3
  refine ⟨C, fun {n} t ht hfull xs => ?_⟩
  obtain ⟨u, hu, hu_full, le⟩ := Forest.exists_full_preorder_cost_ge splitVisitOp t xs
  have hnd : (preorder u).Nodup := hu.nodup_preorder
  have hlen : (preorder u).length = n := by
    rw [SearchTree.length_preorder, ← SearchTree.card_elements hu, hu_full,
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨rows, req, sum, cert⟩ := exists_certified_splay_split_rows t ht hfull (preorder u) hnd
  have rlen : rows.length = n :=
    (List.length_map ..).symm.trans ((congrArg List.length req).trans hlen)
  have bound := count pattern231 rows cert rlen (req ▸ avoidsPermutation231_preorder hu)
  rw [sum, rlen] at bound
  exact le.trans bound

/-- **Splay split theorem (visit cost)**: one universal constant `C` bounds
`splitCost xs t ≤ C * (elements t).card` for every `[LinearOrder α]`, every `SearchTree.Ordered`
BST `t : BinaryTree α`, and every chronological pivot sequence `xs` of keys in `t` (allowing
repeated pivots). -/
theorem exists_splay_splitCost_linear :
    ∃ C : ℕ, ∀ {α : Type*} [LinearOrder α] (t : BinaryTree α),
      Ordered t → ∀ xs : List α, (∀ x ∈ xs, x ∈ elements t) →
      splitCost xs t ≤ C * (elements t).card := by
  obtain ⟨C, hC⟩ := exists_splay_splitCost_linear_fin
  refine ⟨C, fun t ht xs hxs => ?_⟩
  obtain ⟨t₀, xs₀, ht₀, hfull, hcost, _⟩ := pullback_split t xs ht hxs
  simpa only [hcost] using hC t₀ ht₀ hfull xs₀

private theorem local_rotation_count {α : Type*} [LinearOrder α] {t : BinaryTree α} {x : α}
    (ht : Ordered t) (hx : x ∈ elements t) :
    ∃ l r, splitVisitOp t x = ⟨l, r, (splay x t).rotations + 1⟩ ∧
      splitRotationOp t x = ⟨l, r, (splay x t).rotations⟩ ∧
      Ordered l ∧ Ordered r ∧
      (∀ y, y ∈ elements l ↔ y ∈ elements t ∧ y < x) ∧
      (∀ y, y ∈ elements r ↔ y ∈ elements t ∧ x < y) := by
  obtain ⟨l, r, htree⟩ : ∃ l r, (splay x t).tree = .node x l r := by
    cases hs : (splay x t).tree with
    | nil =>
      have hroot := rootKey_splay_of_mem ht hx
      simp [hs] at hroot
    | node r l R =>
      have hroot := rootKey_splay_of_mem ht hx
      simp only [hs, rootKey_node, Option.some.injEq] at hroot
      exact ⟨l, R, by rw [hroot]⟩
  have hord : Ordered (.node x l r) := htree ▸ ordered_splay ht x
  have helem : elements (.node x l r) = elements t := htree ▸ elements_splay x t
  obtain ⟨hl_keys, hr_keys⟩ := split_child_keys hord fun y => by rw [helem]
  refine ⟨l, r, ?_, ?_, hord.1, hord.2.1, hl_keys, hr_keys⟩
  · simp [splitVisitOp, htree]
  · simp [splitRotationOp, splitDelete, htree]

private theorem filter_lengths {α : Type*} [LinearOrder α] (p : α) (xs : List α) (hd : p ∉ xs) :
    (xs.filter (· < p)).length + (xs.filter (p < ·)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h := ih (fun hp => hd (List.mem_cons_of_mem _ hp))
    rcases lt_trichotomy a p with ap | rfl | pa
    · simp [ap, not_lt_of_gt ap]; omega
    · exact (hd List.mem_cons_self).elim
    · simp [pa, not_lt_of_gt pa]; omega

/-- Every distinct-pivot split visits its pivot and performs one rotation per other vertex on its
search path, so `splitCost xs t = splitRotations xs t + xs.length`. -/
theorem splitCost_eq_splitRotations_add_length {α : Type*} [LinearOrder α]
    (t : BinaryTree α) (ht : Ordered t) (xs : List α)
    (hxs : ∀ x ∈ xs, x ∈ elements t) (hnd : xs.Nodup) :
    splitCost xs t = splitRotations xs t + xs.length := by
  induction xs using splitTree_induct generalizing t with
  | hnil => simp [splitCost, splitRotations, Forest.run]
  | hcons p ps ihl ihr =>
    obtain ⟨l, r, hvis, hrot, hl, hr, hel, her⟩ :=
      local_rotation_count ht (hxs p List.mem_cons_self)
    obtain ⟨hp_not, hnd_ps⟩ := List.nodup_cons.mp hnd
    have hleft := ihl l hl
      (fun y hy => (hel y).mpr ⟨hxs y (List.mem_cons_of_mem _ (List.mem_filter.mp hy).1),
        by simpa using (List.mem_filter.mp hy).2⟩)
      (hnd_ps.filter _)
    have hright := ihr r hr
      (fun y hy => (her y).mpr ⟨hxs y (List.mem_cons_of_mem _ (List.mem_filter.mp hy).1),
        by simpa using (List.mem_filter.mp hy).2⟩)
      (hnd_ps.filter _)
    have hlen := filter_lengths p ps hp_not
    simp only [splitCost, splitRotations, Forest.run_component_cons, hvis, hrot,
      List.length_cons] at hleft hright ⊢
    omega

/-- `splitRotations` never exceeds `splitCost`. -/
theorem splitRotations_le_splitCost {α : Type*} [LinearOrder α]
    (xs : List α) (t : BinaryTree α) :
    splitRotations xs t ≤ splitCost xs t := by
  refine Forest.run_cost_le_of_le (fun u x => ?_) (.component t) xs
  simp only [splitRotationOp, splitDelete, splitVisitOp]
  cases (splay x u).tree with
  | nil => simp
  | node r l R => by_cases h : r = x <;> simp [h]

/-- **Splay split theorem (rotations)**: one universal constant `C` bounds
`splitRotations xs t ≤ C * (elements t).card` for every `[LinearOrder α]`, every
`SearchTree.Ordered` BST `t : BinaryTree α`, and every chronological pivot sequence `xs` of keys
in `t` (allowing repeated pivots). -/
theorem exists_splay_splitRotations_linear :
    ∃ C : ℕ, ∀ {α : Type*} [LinearOrder α] (t : BinaryTree α),
      Ordered t → ∀ xs : List α, (∀ x ∈ xs, x ∈ elements t) →
      splitRotations xs t ≤ C * (elements t).card := by
  obtain ⟨C, hC⟩ := exists_splay_splitCost_linear
  exact ⟨C, fun t ht xs hxs => (splitRotations_le_splitCost xs t).trans (hC t ht xs hxs)⟩

end Theorems

end Cslib.DataStructure.SplayTree.Split
