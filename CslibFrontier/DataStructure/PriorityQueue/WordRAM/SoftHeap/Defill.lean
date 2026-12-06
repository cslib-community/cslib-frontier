/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Model
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.While
public import CslibFrontier.Computability.WordRAM.Realization.Loop
-- `import all` reads `Program`'s `defillPickChild`, `defillSplice`, `defillFinish`, `defillStep`
-- (and `defill` body), plus `Model`'s `ItemListRep.*`, `TreeMemRep.*`, `SHTree.*` lemmas.
import all CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Program
import all CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Model
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.DataStructure.Memory.Frame
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zipper Invariant and Specification for Soft-Heap `defill`

Tracks the iterative `defill` cursor via a zipper (`ZipFrame`, `ZipCurValid`, `ZipInv`) and
proves `defill_spec`: restoring non-leaf item-list size `≥ targetSize rank` while maintaining
`SHTree.Valid`, tree framing, key monotonicity, and `memoryCost + t'.phi ≤ t₀.phi + 6`.

## Main definitions

* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.ZipCurValid`: cursor validity invariant
  at entry to `defill`.

## Main results

* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.defill_spec`: full functional correctness,
  framing, and potential-amortized memory-cost specification for `defill`.
-/

public section

namespace Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory

private structure ZipFrame where
  id : ℕ
  rank : ℕ
  ckey : ℕ
  items : List SHItem
  sibling : Option SHTree

private def zipPlug (f : ZipFrame) (c : SHTree) : SHTree :=
  .node f.id f.rank f.ckey f.items (some c) f.sibling

private def zipRebuild (cur : SHTree) : List ZipFrame → SHTree
  | [] => cur
  | f :: ctx => zipRebuild (zipPlug f cur) ctx

private theorem zipRebuild_nodeIds_sub (cur : SHTree) (ctx : List ZipFrame) :
    ∀ x ∈ cur.nodeIds, x ∈ (zipRebuild cur ctx).nodeIds := by
  induction ctx generalizing cur with
  | nil => intro x hx; exact hx
  | cons f ctx ih =>
    intro x hx
    apply ih
    simp [zipPlug, hx]

private theorem zipRebuild_rootId (cur : SHTree) (ctx : List ZipFrame) :
    (zipRebuild cur ctx).rootId = (ctx.getLast?.elim cur.rootId ZipFrame.id) := by
  induction ctx generalizing cur with
  | nil => rfl
  | cons f rest ih =>
    rw [zipRebuild, ih (zipPlug f cur)]
    cases rest <;> rfl

private theorem zipRebuild_rank_congr (ctx : List ZipFrame) {a b : SHTree} (h : a.rank = b.rank) :
    (zipRebuild a ctx).rank = (zipRebuild b ctx).rank := by
  induction ctx generalizing a b with
  | nil => exact h
  | cons f ctx ih => exact ih rfl

private theorem zipRebuild_countRank (k : ℕ) (cur : SHTree) (ctx : List ZipFrame) :
    (zipRebuild cur ctx).countRank k =
      cur.countRank k + (ctx.map (fun f =>
        (if f.rank = k then 1 else 0) + f.sibling.elim 0 (SHTree.countRank k))).sum := by
  induction ctx generalizing cur with
  | nil => simp [zipRebuild]
  | cons f rest ih =>
    rw [zipRebuild, ih (zipPlug f cur)]
    simp only [zipPlug, SHTree.countRank_node, List.map_cons, List.sum_cons, Option.elim_some]
    omega

private theorem zipRebuild_allEntries_perm (cur : SHTree) (ctx : List ZipFrame) :
    (zipRebuild cur ctx).allEntries.Perm (cur.allEntries ++
      ctx.flatMap (fun f => f.items.map (fun it => (it, f.ckey)) ++
        f.sibling.elim [] SHTree.allEntries)) := by
  induction ctx generalizing cur with
  | nil => simp [zipRebuild]
  | cons f rest ih =>
    rw [zipRebuild]
    refine (ih (zipPlug f cur)).trans ?_
    simp only [zipPlug, SHTree.allEntries_node, Option.elim_some, List.flatMap_cons]
    have hp : (f.items.map (fun it => (it, f.ckey)) ++ cur.allEntries ++
        f.sibling.elim [] SHTree.allEntries).Perm
        (cur.allEntries ++ (f.items.map (fun it => (it, f.ckey)) ++
          f.sibling.elim [] SHTree.allEntries)) := by
      rw [List.append_assoc]
      exact List.perm_append_comm_assoc _ _ _
    exact (List.Perm.append_right _ hp).trans (by simp [List.append_assoc])

private theorem zipRebuild_nodeIds_perm (cur : SHTree) (ctx : List ZipFrame) :
    (zipRebuild cur ctx).nodeIds.Perm (cur.nodeIds ++
      ctx.flatMap (fun f => f.id :: f.sibling.elim [] SHTree.nodeIds)) := by
  induction ctx generalizing cur with
  | nil => simp [zipRebuild]
  | cons f rest ih =>
    rw [zipRebuild]
    refine (ih (zipPlug f cur)).trans ?_
    simp only [zipPlug, SHTree.nodeIds_node, Option.elim_some, List.flatMap_cons]
    have hp : (f.id :: cur.nodeIds ++ f.sibling.elim [] SHTree.nodeIds).Perm
        (cur.nodeIds ++ (f.id :: f.sibling.elim [] SHTree.nodeIds)) := by
      have hp1 : ([f.id] ++ cur.nodeIds).Perm (cur.nodeIds ++ [f.id]) := List.perm_append_comm
      exact (List.Perm.append_right _ hp1).trans (by simp [List.append_assoc])
    exact (List.Perm.append_right _ hp).trans (by simp [List.append_assoc])

private theorem zipRebuild_phi (rt : ℕ) (cur : SHTree) (ctx : List ZipFrame) :
    (zipRebuild cur ctx).phi rt = cur.phi rt + (ctx.map (fun f =>
      120 * ((f.items.length : ℚ) * itemPhi rt f.rank +
        f.sibling.elim 0 (SHTree.itemPhiSum rt)) +
      30 * ((1 + f.sibling.elim 0 SHTree.nodeCount : ℕ) : ℚ))).sum := by
  induction ctx generalizing cur with
  | nil => simp [zipRebuild]
  | cons f rest ih =>
    rw [zipRebuild, ih (zipPlug f cur)]
    simp only [zipPlug, SHTree.phi, SHTree.itemPhiSum_node, SHTree.nodeCount_node,
      Option.elim_some, List.map_cons, List.sum_cons]
    push_cast
    ring

private def zipFrameRep (rt itemBase nodeBase : ℕ) (mem : ℕ → ℕ) (child : SHTree)
    (f : ZipFrame) : Prop :=
  f.id ≠ 0 ∧
  mem (nodeBase + 12 * f.id) = f.ckey ∧
  mem (nodeBase + 12 * f.id + 1) = f.rank ∧
  mem (nodeBase + 12 * f.id + 2) = targetSize rt f.rank ∧
  mem (nodeBase + 12 * f.id + 3) = f.items.length ∧
  ItemListRep itemBase mem (mem (nodeBase + 12 * f.id + 4))
    (mem (nodeBase + 12 * f.id + 5)) f.items ∧
  mem (nodeBase + 12 * f.id + 6) = child.rootId ∧
  mem (nodeBase + 12 * f.id + 7) = f.sibling.elim 0 SHTree.rootId ∧
  (∀ c, f.sibling = some c → TreeMemRep rt itemBase nodeBase mem c)

private def ZipFramesRep (rt itemBase nodeBase : ℕ) (mem : ℕ → ℕ) :
    SHTree → List ZipFrame → ℕ → Prop
  | child, [], lb => mem (nodeBase + 12 * child.rootId + 8) = 0 ∧ lb = 0
  | child, f :: rest, lb =>
      mem (nodeBase + 12 * child.rootId + 8) = f.id ∧
      f.items ≠ [] ∧
      f.items.length ≤ sizeCap rt f.rank ∧
      (∀ it ∈ f.items, it.origKey ≤ f.ckey) ∧
      (f.rank ≤ rt → ∀ it ∈ f.items, it.origKey = f.ckey) ∧
      child.rank + 1 = f.rank ∧
      (∀ sib, f.sibling = some sib → sib.rank + 1 = f.rank ∧ sib.Valid rt f.ckey) ∧
      zipFrameRep rt itemBase nodeBase mem child f ∧
      lb = f.ckey ∧
      ∃ lb', lb' ≤ f.ckey ∧ ZipFramesRep rt itemBase nodeBase mem (zipPlug f child) rest lb'

/-- Validity invariant for the active cursor subtree inside `defill` (allowing `items.length`
of the cursor node itself to be temporarily below `targetSize rt` when non-leaf). -/
@[expose] def ZipCurValid (rt lb : ℕ) (t : SHTree) : Prop :=
  t.items.length ≤ sizeCap rt t.rank ∧
  lb ≤ t.ckey ∧
  (∀ it ∈ t.items, it.origKey ≤ t.ckey) ∧
  (t.rank ≤ rt → ∀ it ∈ t.items, it.origKey = t.ckey) ∧
  (t.items = [] → t.left.isSome ∨ t.right.isSome) ∧
  (∀ c, t.left = some c → c.rank + 1 = t.rank ∧ c.Valid rt t.ckey) ∧
  (∀ c, t.right = some c → c.rank + 1 = t.rank ∧ c.Valid rt t.ckey)

private theorem ZipCurValid.toValid {rt lb : ℕ} {t : SHTree} (hval : ZipCurValid rt lb t)
    (hne : t.items ≠ [])
    (hpop : t.left.isSome ∨ t.right.isSome → targetSize rt t.rank ≤ t.items.length) :
    t.Valid rt lb := by
  cases t with
  | node id r ck items l r' =>
    rcases hval with ⟨hcap, hlb, hle, hk8, _, hl, hr⟩
    refine .node hne hcap hlb hle hk8 ?_ (fun c hc => (hl c hc).1) (fun c hc => (hl c hc).2)
      (fun c hc => (hr c hc).1) (fun c hc => (hr c hc).2)
    intro hch
    have hle1 := hpop hch
    dsimp only [SHTree.rank, SHTree.items] at hle1
    omega

private structure DefillDone (rt itemBase nodeBase : ℕ) (t₀ t' : SHTree) (mem : ℕ → ℕ) : Prop where
  rootId : t'.rootId = t₀.rootId
  rank : t'.rank = t₀.rank
  valid : t'.Valid rt 0
  pop : t'.left.isSome ∨ t'.right.isSome → targetSize rt t'.rank ≤ t'.items.length
  root_ckey : t₀.items ≠ [] → t₀.ckey ≤ t'.ckey
  nodeIds_nodup : t'.nodeIds.Nodup
  nodeIds_sub : ∀ id ∈ t'.nodeIds, id ∈ t₀.nodeIds
  dead_empty : ∀ id ∈ t₀.nodeIds, id ∉ t'.nodeIds → mem (nodeBase + 12 * id + 4) = 0
  countRank_le : ∀ k, t'.countRank k ≤ t₀.countRank k
  allItems_perm : t'.allItems.Perm t₀.allItems
  entries_mono : ∀ p ∈ t'.allEntries, ∃ c₀, (p.1, c₀) ∈ t₀.allEntries ∧ c₀ ≤ p.2
  tree_mem : TreeMemRep rt itemBase nodeBase mem t'
  parent_zero : mem (nodeBase + 12 * t'.rootId + 8) = 0

private structure ZipInv (rt w itemBase nodeBase : ℕ) (t₀ cur : SHTree)
    (ctx : List ZipFrame) (s : Memory.State) : Prop where
  fits16 : Fits w 16
  wf : Memory.WellFormed w s
  node_lt : ∀ id ∈ t₀.nodeIds, nodeBase + 12 * id + 11 < s.frontier
  item_lt : ∀ it ∈ t₀.allItems, itemBase + 3 * it.id + 2 < s.frontier
  disj : ∀ id ∈ t₀.nodeIds, ∀ it ∈ t₀.allItems, ∀ j < 12, ∀ k < 3,
    nodeBase + 12 * id + j ≠ itemBase + 3 * it.id + k
  rootId : (zipRebuild cur ctx).rootId = t₀.rootId
  rank : (zipRebuild cur ctx).rank = t₀.rank
  nodeIds_nodup : (zipRebuild cur ctx).nodeIds.Nodup
  nodeIds_sub : ∀ id ∈ (zipRebuild cur ctx).nodeIds, id ∈ t₀.nodeIds
  dead_empty : ∀ id ∈ t₀.nodeIds, id ∉ (zipRebuild cur ctx).nodeIds →
    s.mem (nodeBase + 12 * id + 4) = 0
  itemIds_nodup : (zipRebuild cur ctx).itemIds.Nodup
  countRank_le : ∀ k, (zipRebuild cur ctx).countRank k ≤ t₀.countRank k
  allItems_perm : (zipRebuild cur ctx).allItems.Perm t₀.allItems
  entries_mono : ∀ p ∈ (zipRebuild cur ctx).allEntries, ∃ c₀, (p.1, c₀) ∈ t₀.allEntries ∧ c₀ ≤ p.2
  root_ckey : t₀.items ≠ [] → t₀.ckey ≤ (zipRebuild cur ctx).ckey
  cur_mem : TreeMemRep rt itemBase nodeBase s.mem cur
  zip : ∃ lb, ZipCurValid rt lb cur ∧ ZipFramesRep rt itemBase nodeBase s.mem cur ctx lb

private theorem ZipInv.cur_sub {rt w itemBase nodeBase : ℕ} {t₀ cur : SHTree}
    {ctx : List ZipFrame} {s : Memory.State} (h : ZipInv rt w itemBase nodeBase t₀ cur ctx s) :
    ∀ id ∈ cur.nodeIds, id ∈ t₀.nodeIds :=
  fun id hid => h.nodeIds_sub id (zipRebuild_nodeIds_sub cur ctx id hid)

private theorem ZipInv.cur_nd {rt w itemBase nodeBase : ℕ} {t₀ cur : SHTree}
    {ctx : List ZipFrame} {s : Memory.State} (h : ZipInv rt w itemBase nodeBase t₀ cur ctx s) :
    cur.nodeIds.Nodup :=
  (List.nodup_append.mp ((zipRebuild_nodeIds_perm cur ctx).nodup_iff.mp h.nodeIds_nodup)).1

private theorem ZipInv.cur_items_sub {rt w itemBase nodeBase : ℕ} {t₀ cur : SHTree}
    {ctx : List ZipFrame} {s : Memory.State} (h : ZipInv rt w itemBase nodeBase t₀ cur ctx s) :
    ∀ it ∈ cur.allItems, it ∈ t₀.allItems := fun it hit => by
  have hp := (zipRebuild_allEntries_perm cur ctx).map Prod.fst
  rw [List.map_append] at hp
  exact h.allItems_perm.mem_iff.mp (hp.mem_iff.mpr (List.mem_append_left _ hit))

private theorem ZipInv.cur_item_nd {rt w itemBase nodeBase : ℕ} {t₀ cur : SHTree}
    {ctx : List ZipFrame} {s : Memory.State} (h : ZipInv rt w itemBase nodeBase t₀ cur ctx s) :
    cur.itemIds.Nodup := by
  have hp := (((zipRebuild_allEntries_perm cur ctx).map Prod.fst).map SHItem.id).nodup_iff.mp
    h.itemIds_nodup
  rw [List.map_append, List.map_append] at hp
  simpa [SHTree.itemIds, SHTree.allItems] using (List.nodup_append.mp hp).1

private theorem ZipInv.cur_root_lt {rt w itemBase nodeBase : ℕ} {t₀ cur : SHTree}
    {ctx : List ZipFrame} {s : Memory.State} (h : ZipInv rt w itemBase nodeBase t₀ cur ctx s) :
    nodeBase + 12 * cur.rootId + 11 < s.frontier :=
  h.node_lt cur.rootId (h.cur_sub cur.rootId cur.rootId_mem_nodeIds)

private def zipPhi (rt : ℕ) (cur : SHTree) (ctx : List ZipFrame) : ℚ :=
  (zipRebuild cur ctx).phi rt + 5 * (ctx.length : ℚ) + 5

private theorem zipPhi_ge_five (rt : ℕ) (cur : SHTree) (ctx : List ZipFrame) :
    5 ≤ zipPhi rt cur ctx := by
  unfold zipPhi
  have h1 := (zipRebuild cur ctx).phi_nonneg rt
  have h2 : (0 : ℚ) ≤ (ctx.length : ℚ) := Nat.cast_nonneg _
  linarith

private theorem option_rootId_ne_zero_iff {o : Option SHTree}
    (h : ∀ c, o = some c → c.rootId ≠ 0) : o.elim 0 SHTree.rootId ≠ 0 ↔ o.isSome := by
  cases o with
  | none => simp
  | some c => simp [h c rfl]

private theorem TreeMemRep.hasChild_iff {rt itemBase nodeBase : ℕ} {mem : ℕ → ℕ} {t : SHTree}
    (ht : TreeMemRep rt itemBase nodeBase mem t) :
    (t.left.elim 0 SHTree.rootId ≠ 0 ∨ t.right.elim 0 SHTree.rootId ≠ 0) ↔
      (t.left.isSome ∨ t.right.isSome) :=
  or_congr (option_rootId_ne_zero_iff fun c hc => (ht.left_mem c hc).rootId_ne)
    (option_rootId_ne_zero_iff fun c hc => (ht.right_mem c hc).rootId_ne)

private theorem defillPickChild_spec {rt w itemBase nodeBase : ℕ} {s : Memory.State} {t : SHTree}
    (hmem : Memory.WellFormed w s)
    (ht_mem : TreeMemRep rt itemBase nodeBase s.mem t)
    (hnonleaf : t.left.isSome ∨ t.right.isSome)
    (hn_lt : ∀ id ∈ t.nodeIds, nodeBase + 12 * id + 11 < s.frontier) :
    Memory.FramedTriple w s
      (defillPickChild ![nodeBase, t.rootId, t.left.elim 0 SHTree.rootId,
        t.right.elim 0 SHTree.rootId]) 4
      {a | a = nodeBase + 12 * t.rootId + 6 ∨ a = nodeBase + 12 * t.rootId + 7}
      fun cIdx s' => s'.frontier = s.frontier ∧
        ∃ c sib,
          ((t.left = some c ∧ t.right = sib) ∨ (t.right = some c ∧ t.left = sib)) ∧
          cIdx = c.rootId ∧
          s'.mem (nodeBase + 12 * t.rootId + 6) = c.rootId ∧
          s'.mem (nodeBase + 12 * t.rootId + 7) = sib.elim 0 SHTree.rootId ∧
          (∀ sc, sib = some sc → c.ckey ≤ sc.ckey) := by
  cases t with
  | node id rank ck items l r' =>
    rcases ht_mem with ⟨_, _, _, _, _, _, h6, h7, hl, hr⟩
    dsimp only [SHTree.rootId, SHTree.left, SHTree.right] at *
    have hid_lt : nodeBase + 12 * id + 11 < s.frontier := hn_lt id (by simp)
    unfold defillPickChild
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    cases l with
    | none =>
      cases r' with
      | none => simp at hnonleaf
      | some cr =>
        have hcr_fit : Fits w cr.rootId := hmem.fits_of_lt_frontier
          (by have := hn_lt cr.rootId (by simp [SHTree.rootId_mem_nodeIds]); omega)
        simp only [Option.elim_none, Option.elim_some, ↓reduceIte]
        framed_triple
        refine ⟨rfl, cr, none, .inr ⟨rfl, rfl⟩, rfl, ?_, by simp, fun _ h => by cases h⟩
        dsimp only; rw [Function.update_of_ne (by omega), Function.update_self]; rfl
    | some cl =>
      have hcl_mem := hl cl rfl
      have hcl_ne := hcl_mem.rootId_ne
      cases r' with
      | none =>
        simp only [Option.elim_some, Option.elim_none, hcl_ne, ↓reduceIte]
        framed_triple
        exact ⟨rfl, cl, none, .inl ⟨rfl, rfl⟩, h6, h6, h7, fun _ h => by cases h⟩
      | some cr =>
        have hcr_mem := hr cr rfl
        have hcr_ne := hcr_mem.rootId_ne
        have hcl_lt : nodeBase + 12 * cl.rootId + 11 < s.frontier :=
          hn_lt cl.rootId (by simp [SHTree.rootId_mem_nodeIds])
        have hcr_lt : nodeBase + 12 * cr.rootId + 11 < s.frontier :=
          hn_lt cr.rootId (by simp [SHTree.rootId_mem_nodeIds])
        have hcl_ck := hcl_mem.ckey_eq
        have hcr_ck := hcr_mem.ckey_eq
        have hcl_fit : Fits w cl.rootId := hmem.fits_of_lt_frontier (by omega)
        have hcr_fit : Fits w cr.rootId := hmem.fits_of_lt_frontier (by omega)
        simp only [Option.elim_some, hcl_ne, hcr_ne, ↓reduceIte]
        framed_triple [hcl_ck, hcr_ck]
        · refine ⟨rfl, cr, some cl, .inr ⟨rfl, rfl⟩, rfl, ?_, by simp,
            fun sc hsc => by cases hsc; omega⟩
          dsimp only; rw [Function.update_of_ne (by omega), Function.update_self]; rfl
        · exact ⟨rfl, cl, some cr, .inl ⟨rfl, rfl⟩, rfl, h6, h7,
            fun sc hsc => by cases hsc; omega⟩

private theorem defillSplice_spec {w itemBase nodeBase id₁ id₂ ck₂ : ℕ} {s : Memory.State}
    {items₁ items₂ : List SHItem} (hmem : Memory.WellFormed w s)
    (h45₁ : ItemListRep itemBase s.mem (s.mem (nodeBase + 12 * id₁ + 4))
      (s.mem (nodeBase + 12 * id₁ + 5)) items₁)
    (hc0 : s.mem (nodeBase + 12 * id₂) = ck₂)
    (hc3 : s.mem (nodeBase + 12 * id₂ + 3) = items₂.length)
    (h45₂ : ItemListRep itemBase s.mem (s.mem (nodeBase + 12 * id₂ + 4))
      (s.mem (nodeBase + 12 * id₂ + 5)) items₂)
    (hc_ne : items₂ ≠ []) (hcur_c : id₁ ≠ id₂)
    (hnd12 : ((items₁ ++ items₂).map SHItem.id).Nodup)
    (hn_cur : nodeBase + 12 * id₁ + 11 < s.frontier)
    (hn_c : nodeBase + 12 * id₂ + 11 < s.frontier)
    (hi : ∀ it ∈ items₁ ++ items₂, itemBase + 3 * it.id + 2 < s.frontier)
    (hdisj : ∀ id, id = id₁ ∨ id = id₂ → ∀ it ∈ items₁ ++ items₂, ∀ j < 12, ∀ k < 3,
      nodeBase + 12 * id + j ≠ itemBase + 3 * it.id + k) :
    Memory.FramedTriple w s (defillSplice ![itemBase, nodeBase, id₁, id₂, items₁.length]) 13
      ({nodeBase + 12 * id₁} ∪
        Set.Ico (nodeBase + 12 * id₁ + 3) (nodeBase + 12 * id₁ + 6) ∪
        Set.Ico (nodeBase + 12 * id₂ + 3) (nodeBase + 12 * id₂ + 6) ∪
        {a | ∃ it ∈ items₁, a = itemBase + 3 * it.id + 2})
      fun _ s' => s'.frontier = s.frontier ∧
        s'.mem (nodeBase + 12 * id₁) = ck₂ ∧
        s'.mem (nodeBase + 12 * id₁ + 3) = (items₁ ++ items₂).length ∧
        ItemListRep itemBase s'.mem (s'.mem (nodeBase + 12 * id₁ + 4))
          (s'.mem (nodeBase + 12 * id₁ + 5)) (items₁ ++ items₂) ∧
        s'.mem (nodeBase + 12 * id₂ + 3) = 0 ∧
        s'.mem (nodeBase + 12 * id₂ + 4) = 0 ∧
        s'.mem (nodeBase + 12 * id₂ + 5) = 0 := by
  have hck2_fit : Fits w ck₂ := hc0 ▸ hmem.mem_fits _
  have hfit_cHead : Fits w (s.mem (nodeBase + 12 * id₂ + 4)) := hmem.mem_fits _
  have hfit_cTail : Fits w (s.mem (nodeBase + 12 * id₂ + 5)) := hmem.mem_fits _
  obtain ⟨hitem_nodup, -, hitem_disj⟩ :=
    List.nodup_append.mp (by rwa [List.map_append] at hnd12)
  have hfit_sum : Fits w (items₁.length + items₂.length) := by
    have hle_b : ∀ y ∈ (items₁ ++ items₂).map SHItem.id, y < s.frontier := fun y hy => by
      rcases List.mem_map.mp hy with ⟨it, hit, rfl⟩
      have := hi it hit; omega
    simpa using subperm_length_fits (ys := (items₁ ++ items₂).map SHItem.id)
      (fun _ h => h) hnd12 hle_b hmem.frontier_fits
  have h_app := ItemListRep.append hc_ne hitem_nodup
    (fun x hx y hy => hitem_disj _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)) h45₁ h45₂
  let tailMem (mem₁ : ℕ → ℕ) : ℕ → ℕ :=
    Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update mem₁
        (nodeBase + 12 * id₁ + 5) (s.mem (nodeBase + 12 * id₂ + 5)))
        (nodeBase + 12 * id₁ + 3) (items₁.length + items₂.length))
        (nodeBase + 12 * id₁) ck₂)
        (nodeBase + 12 * id₂ + 4) 0)
        (nodeBase + 12 * id₂ + 5) 0)
        (nodeBase + 12 * id₂ + 3) 0
  have htail_post (mem₁ : ℕ → ℕ)
      (h_il : ItemListRep itemBase mem₁ (mem₁ (nodeBase + 12 * id₁ + 4))
        (s.mem (nodeBase + 12 * id₂ + 5)) (items₁ ++ items₂)) :
      s.frontier = s.frontier ∧ tailMem mem₁ (nodeBase + 12 * id₁) = ck₂ ∧
        tailMem mem₁ (nodeBase + 12 * id₁ + 3) = (items₁ ++ items₂).length ∧
        ItemListRep itemBase (tailMem mem₁) (tailMem mem₁ (nodeBase + 12 * id₁ + 4))
          (tailMem mem₁ (nodeBase + 12 * id₁ + 5)) (items₁ ++ items₂) ∧
        tailMem mem₁ (nodeBase + 12 * id₂ + 3) = 0 ∧
        tailMem mem₁ (nodeBase + 12 * id₂ + 4) = 0 ∧
        tailMem mem₁ (nodeBase + 12 * id₂ + 5) = 0 := by
    have h4 : tailMem mem₁ (nodeBase + 12 * id₁ + 4) = mem₁ (nodeBase + 12 * id₁ + 4) := by
      simp (disch := omega) [tailMem, Function.update_of_ne]
    have h5 : tailMem mem₁ (nodeBase + 12 * id₁ + 5) = s.mem (nodeBase + 12 * id₂ + 5) := by
      simp (disch := omega) [tailMem, Function.update_of_ne]
    refine ⟨rfl, by simp (disch := omega) [tailMem, Function.update_of_ne],
      by simp (disch := omega) [tailMem, Function.update_of_ne], ?_,
      by simp [tailMem], by simp (disch := omega) [tailMem, Function.update_of_ne],
      by simp (disch := omega) [tailMem, Function.update_of_ne]⟩
    rw [h4, h5]
    refine ItemListRep.congr (fun it hit k hk => ?_) h_il
    have hd1 := hdisj id₁ (.inl rfl) it hit
    have hd2 := hdisj id₂ (.inr rfl) it hit
    simp only [tailMem, Function.update_of_ne (hd2 3 (by decide) k hk).symm,
      Function.update_of_ne (hd2 5 (by decide) k hk).symm,
      Function.update_of_ne (hd2 4 (by decide) k hk).symm,
      Function.update_of_ne (by simpa using (hd1 0 (by decide) k hk).symm),
      Function.update_of_ne (hd1 3 (by decide) k hk).symm,
      Function.update_of_ne (hd1 5 (by decide) k hk).symm]
  unfold defillSplice
  simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases h1 : items₁ = []
  · subst h1
    rcases h45₁ with ⟨hcur4, _⟩
    framed_triple [hc0, hc3, hcur4]
    refine htail_post _ ?_
    simp only [Function.update_self, hcur4, ↓reduceIte] at h_app ⊢
    exact ItemListRep.congr
      (fun it hit k hk =>
        (Function.update_of_ne (hdisj id₁ (.inl rfl) it hit 4 (by decide) k hk).symm _ _).symm)
      h_app
  · have hcur4_ne : s.mem (nodeBase + 12 * id₁ + 4) ≠ 0 := fun hz =>
      h1 ((ItemListRep.head_eq_zero_iff h45₁).mp hz)
    rcases ItemListRep.tail_mem h1 h45₁ with ⟨it_last, hit_last, htail_eq, _⟩
    have htail_lt : itemBase + 3 * s.mem (nodeBase + 12 * id₁ + 5) + 2 < s.frontier :=
      htail_eq ▸ hi it_last (List.mem_append_left _ hit_last)
    have hcur4_f := eq_false hcur4_ne
    framed_triple [hc0, hc3, hcur4_f]
    · exact .inr ⟨it_last, hit_last, by rw [htail_eq]⟩
    · refine htail_post _ ?_
      have hne4 : nodeBase + 12 * id₁ + 4 ≠
          itemBase + 3 * s.mem (nodeBase + 12 * id₁ + 5) + 2 :=
        htail_eq ▸ hdisj id₁ (.inl rfl) it_last (List.mem_append_left _ hit_last) 4 (by decide) 2
          (by decide)
      simpa [Function.update_of_ne hne4, hcur4_ne] using h_app

private theorem defillFinish_spec {w nodeBase : ℕ} {s : Memory.State}
    {curId cId cLeft cRight nr : ℕ} (hmem : Memory.WellFormed w s)
    (h6 : s.mem (nodeBase + 12 * cId + 6) = cLeft)
    (h7 : s.mem (nodeBase + 12 * cId + 7) = cRight)
    (hnr : s.mem (nodeBase + 12 * curId + 7) = nr)
    (hn_cur : nodeBase + 12 * curId + 11 < s.frontier)
    (hn_c : nodeBase + 12 * cId + 11 < s.frontier)
    (hcur_fit : Fits w curId) :
    Memory.FramedTriple w s (defillFinish ![nodeBase, curId, cId])
      (if cLeft = 0 ∧ cRight = 0 then 5 else 3)
      (if cLeft = 0 ∧ cRight = 0 then
        {a | a = nodeBase + 12 * curId + 6 ∨ a = nodeBase + 12 * curId + 7}
      else {nodeBase + 12 * cId + 8})
      fun nxt s' => s'.frontier = s.frontier ∧
        if cLeft = 0 ∧ cRight = 0 then
          nxt = curId ∧
          s'.mem (nodeBase + 12 * curId + 6) = nr ∧
          s'.mem (nodeBase + 12 * curId + 7) = 0
        else
          nxt = cId ∧
          s'.mem (nodeBase + 12 * cId + 8) = curId := by
  have hnr_fit : Fits w nr := hnr ▸ hmem.mem_fits _
  unfold defillFinish
  simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases hleaf : cLeft = 0 ∧ cRight = 0
  · have hlc := eq_true hleaf
    simp only [hlc, ↓reduceIte]
    framed_triple [h6, h7, hlc, hnr]
    exact ⟨rfl, rfl, by simp (disch := omega) [Function.update_of_ne], by simp⟩
  · have hlc := eq_false hleaf
    simp only [hlc, ↓reduceIte]
    framed_triple [h6, h7, hlc]
    exact ⟨rfl, rfl, by simp⟩

private theorem zipCurValid_items_ne_empty_of_not_cond {rt lb : ℕ} {cur : SHTree}
    (hval : ZipCurValid rt lb cur)
    (hnot : ¬ (cur.items.length < targetSize rt cur.rank ∧ (cur.left.isSome ∨ cur.right.isSome))) :
    cur.items ≠ [] ∧
    (cur.left.isSome ∨ cur.right.isSome → targetSize rt cur.rank ≤ cur.items.length) := by
  have hpos := targetSize_pos rt cur.rank
  by_cases hne : cur.items = []
  · have hch := hval.2.2.2.2.1 hne
    rw [hne, List.length_nil] at hnot
    exact absurd ⟨hpos, hch⟩ hnot
  · refine ⟨hne, fun hch => ?_⟩
    by_contra hlt
    exact hnot ⟨Nat.lt_of_not_le hlt, hch⟩

private theorem zipFrameRep_replace_cur {rt itemBase nodeBase : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    {c₁ c₂ : SHTree} {f : ZipFrame}
    (hid : c₁.rootId = c₂.rootId)
    (hnode : ∀ id ∈ f.id :: f.sibling.elim [] SHTree.nodeIds,
      ∀ j < 8, mem₁ (nodeBase + 12 * id + j) = mem₂ (nodeBase + 12 * id + j))
    (hitem : ∀ it ∈ f.items ++ f.sibling.elim [] SHTree.allItems,
      ∀ j < 3, mem₁ (itemBase + 3 * it.id + j) = mem₂ (itemBase + 3 * it.id + j))
    (hrep : zipFrameRep rt itemBase nodeBase mem₁ c₁ f) :
    zipFrameRep rt itemBase nodeBase mem₂ c₂ f := by
  rcases hrep with ⟨hfid, h0, h1, h2, h3, h45, h6, h7, hsib⟩
  have hn := hnode f.id (by simp)
  have hitems : ItemListRep itemBase mem₂ (mem₂ (nodeBase + 12 * f.id + 4))
      (mem₂ (nodeBase + 12 * f.id + 5)) f.items := by
    rw [← hn 4 (by decide), ← hn 5 (by decide)]
    exact ItemListRep.congr (fun it hit => hitem it (by simp [hit])) h45
  refine ⟨hfid, by simpa using (hn 0 (by decide)).symm.trans h0, (hn 1 (by decide)).symm.trans h1,
    (hn 2 (by decide)).symm.trans h2, (hn 3 (by decide)).symm.trans h3, hitems,
    (hn 6 (by decide)).symm.trans (hid ▸ h6), (hn 7 (by decide)).symm.trans h7, fun c hc => ?_⟩
  refine TreeMemRep.congr
    (fun nid hnid => hnode nid (by simp [hc, hnid]))
    (fun it hit => hitem it (by
      simp only [hc, List.mem_append, Option.elim_some]
      right
      simpa [SHTree.allItems] using hit))
    (hsib c hc)

private theorem ZipFramesRep_replace_cur {rt itemBase nodeBase : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    {c₁ c₂ : SHTree} {ctx : List ZipFrame} {lb : ℕ}
    (hid : c₁.rootId = c₂.rootId) (hrk : c₁.rank = c₂.rank)
    (hc8 : mem₁ (nodeBase + 12 * c₁.rootId + 8) = mem₂ (nodeBase + 12 * c₂.rootId + 8))
    (hnode : ∀ id ∈ ctx.flatMap (fun f => f.id :: f.sibling.elim [] SHTree.nodeIds),
      ∀ j < 9, mem₁ (nodeBase + 12 * id + j) = mem₂ (nodeBase + 12 * id + j))
    (hitem : ∀ it ∈ ctx.flatMap (fun f => f.items ++ f.sibling.elim [] SHTree.allItems),
      ∀ j < 3, mem₁ (itemBase + 3 * it.id + j) = mem₂ (itemBase + 3 * it.id + j))
    (hrep : ZipFramesRep rt itemBase nodeBase mem₁ c₁ ctx lb) :
    ZipFramesRep rt itemBase nodeBase mem₂ c₂ ctx lb := by
  induction ctx generalizing c₁ c₂ lb with
  | nil =>
    rcases hrep with ⟨h8, rfl⟩
    exact ⟨hc8.symm.trans h8, rfl⟩
  | cons f rest ih =>
    rcases hrep with ⟨h8, hne, hcap, hle, hk8, hcrk, hsib, hfrep, rfl, lb', hlb', hrest⟩
    have hf_node : ∀ id ∈ f.id :: f.sibling.elim [] SHTree.nodeIds,
        ∀ j < 8, mem₁ (nodeBase + 12 * id + j) = mem₂ (nodeBase + 12 * id + j) :=
      fun id hid' j hj => hnode id (List.mem_flatMap.mpr ⟨f, List.mem_cons_self, hid'⟩) j
        (by omega)
    have hf_item : ∀ it ∈ f.items ++ f.sibling.elim [] SHTree.allItems,
        ∀ j < 3, mem₁ (itemBase + 3 * it.id + j) = mem₂ (itemBase + 3 * it.id + j) :=
      fun it hit' j hj => hitem it (List.mem_flatMap.mpr ⟨f, List.mem_cons_self, hit'⟩) j hj
    have hplug8 : mem₁ (nodeBase + 12 * (zipPlug f c₁).rootId + 8) =
        mem₂ (nodeBase + 12 * (zipPlug f c₂).rootId + 8) :=
      hnode f.id (by simp) 8 (by decide)
    have hrest' := ih (c₁ := zipPlug f c₁) (c₂ := zipPlug f c₂) rfl rfl hplug8
      (fun id hid' => hnode id (by
        rcases List.mem_flatMap.mp hid' with ⟨g, hg, hmg⟩
        exact List.mem_flatMap.mpr ⟨g, List.mem_cons_of_mem _ hg, hmg⟩))
      (fun it hit' => hitem it (by
        rcases List.mem_flatMap.mp hit' with ⟨g, hg, hmg⟩
        exact List.mem_flatMap.mpr ⟨g, List.mem_cons_of_mem _ hg, hmg⟩)) hrest
    exact ⟨hc8.symm.trans h8, hne, hcap, hle, hk8, by rw [← hrk]; exact hcrk, hsib,
      zipFrameRep_replace_cur hid hf_node hf_item hfrep, rfl, lb', hlb', hrest'⟩

private def DefillStepPost (rt w itemBase nodeBase : ℕ) (t₀ cur : SHTree)
    (ctx : List ZipFrame) (s : Memory.State) : Prop :=
  let d : Fin 3 → ℕ := ![itemBase, nodeBase, cur.rootId]
  (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (defillStep d)) ∧
  ∃ (cur?' : Option SHTree) (ctx' : List ZipFrame),
    let res := (Memory.spec 0).clientResult s (defillStep d)
    let s' := (Memory.spec 0).clientState s (defillStep d)
    res = cur?'.elim 0 SHTree.rootId ∧
    s'.frontier = s.frontier ∧
    Memory.Modifies
      {a | (∃ id ∈ t₀.nodeIds, ∃ j < 9, a = nodeBase + 12 * id + j) ∨
           (∃ it ∈ t₀.allItems, a = itemBase + 3 * it.id + 2)} s s' ∧
    match cur?' with
    | none =>
        ctx = [] ∧ DefillDone rt itemBase nodeBase t₀ cur s'.mem ∧
        (memoryCost (defillStep d) s : ℚ) + cur.phi rt ≤ zipPhi rt cur ctx
    | some cur' =>
        ZipInv rt w itemBase nodeBase t₀ cur' ctx' s' ∧
        (memoryCost (defillStep d) s : ℚ) + zipPhi rt cur' ctx' ≤ zipPhi rt cur ctx

private theorem memoryCost_defillStep_ge_five (d : Fin 3 → ℕ) (s : Memory.State) :
    5 ≤ memoryCost (defillStep d) s := by
  dsimp only [defillStep]
  repeat (rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read])
  split_ifs
  · rw [memoryCost_bind']
    change 5 ≤ 1 + (1 + (1 + (1 + (memoryCost _ s +
      memoryCost (defillSplice _ >>= fun _ => defillFinish _) _))))
    rw [memoryCost_bind', defillSplice, memoryCost_bind', memoryCost_read]
    omega
  · rw [memoryCost_read]

private theorem SHTree.Valid.replace_lb {rt lb₁ lb₂ : ℕ} {t : SHTree} (h : lb₂ ≤ t.ckey)
    (ht : t.Valid rt lb₁) : t.Valid rt lb₂ := by
  cases ht with
  | node hne hcap _ hle h8 hhalf hl_rk hl_v hr_rk hr_v =>
    exact .node hne hcap h hle h8 hhalf hl_rk hl_v hr_rk hr_v

private theorem zipRebuild_ckey_le (ctx : List ZipFrame) {a b : SHTree} (h : a.ckey ≤ b.ckey) :
    (zipRebuild a ctx).ckey ≤ (zipRebuild b ctx).ckey := by
  induction ctx generalizing a b with
  | nil => exact h
  | cons f ctx ih => exact ih le_rfl

/-- Listing the child `c` of `cur` first and its sibling `sib` second permutes the entries and
node ids of `cur` and keeps its rank counts and potential. -/
private theorem SHTree.swap_child {rt : ℕ} {cur c : SHTree} {sib : Option SHTree}
    (hcsib : (cur.left = some c ∧ cur.right = sib) ∨ (cur.right = some c ∧ cur.left = sib)) :
    (SHTree.node cur.rootId cur.rank cur.ckey cur.items (some c) sib).allEntries.Perm
      cur.allEntries ∧
    (SHTree.node cur.rootId cur.rank cur.ckey cur.items (some c) sib).nodeIds.Perm cur.nodeIds ∧
    (∀ k, (SHTree.node cur.rootId cur.rank cur.ckey cur.items (some c) sib).countRank k =
      cur.countRank k) ∧
    (SHTree.node cur.rootId cur.rank cur.ckey cur.items (some c) sib).phi rt = cur.phi rt := by
  cases cur with
  | node id r ck items l r' =>
    dsimp only [SHTree.rootId, SHTree.rank, SHTree.ckey, SHTree.items,
      SHTree.left, SHTree.right] at hcsib ⊢
    rcases hcsib with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.refl _, .refl _, fun _ => rfl, rfl⟩
    · refine ⟨?_, ?_, fun k => ?_, ?_⟩
      · simp only [SHTree.allEntries_node, Option.elim_some, List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      · simp only [SHTree.nodeIds_node, List.cons_append, Option.elim_some]
        exact List.Perm.cons _ List.perm_append_comm
      · simp only [SHTree.countRank_node, Option.elim_some]; omega
      · simp only [SHTree.phi, SHTree.itemPhiSum_node, SHTree.nodeCount_node, Option.elim_some]
        push_cast; ring

/-- What one descending `defillStep` establishes, for either kind of picked child: `c` is the
child of `cur` with the smaller key and `sib` its sibling; the step moves `c`'s items up into
`cur` and ends in state `s₃`. The swap fields compare `cur` with `cur` listing `c` first. -/
private structure DefillStepPSRes (rt w itemBase nodeBase : ℕ) (cur c : SHTree)
    (sib : Option SHTree) (s s₃ : Memory.State) : Prop where
  c_val : c.rank + 1 = cur.rank ∧ c.Valid rt cur.ckey
  sib_val : ∀ sc, sib = some sc → sc.rank + 1 = cur.rank ∧ sc.Valid rt c.ckey
  swap_entries :
    (SHTree.node cur.rootId cur.rank cur.ckey cur.items (some c) sib).allEntries.Perm
      cur.allEntries
  swap_nodeIds :
    (SHTree.node cur.rootId cur.rank cur.ckey cur.items (some c) sib).nodeIds.Perm cur.nodeIds
  swap_countRank : ∀ k,
    (SHTree.node cur.rootId cur.rank cur.ckey cur.items (some c) sib).countRank k =
      cur.countRank k
  swap_items :
    (SHTree.node cur.rootId cur.rank cur.ckey cur.items (some c) sib).allItems.Perm cur.allItems
  swap_phi : (SHTree.node cur.rootId cur.rank cur.ckey cur.items (some c) sib).phi rt = cur.phi rt
  cap_sum : (cur.items ++ c.items).length ≤ sizeCap rt cur.rank
  k8_cur' : cur.rank ≤ rt → ∀ it ∈ cur.items ++ c.items, it.origKey = c.ckey
  le_cur' : ∀ it ∈ cur.items ++ c.items, it.origKey ≤ c.ckey
  v_step : (Memory.spec w).ValidHistory s
    ((Memory.spec w).clientHistory s (defillStep ![itemBase, nodeBase, cur.rootId]))
  s_step : (Memory.spec 0).clientState s (defillStep ![itemBase, nodeBase, cur.rootId]) = s₃
  wf3 : Memory.WellFormed w s₃
  fr : s₃.frontier = s.frontier
  frame : ∀ a, s₃.mem a ≠ s.mem a →
    (∃ id ∈ cur.nodeIds, ∃ j < 9, a = nodeBase + 12 * id + j) ∨
    (∃ it ∈ cur.items, a = itemBase + 3 * it.id + 2)
  cur8 : s₃.mem (nodeBase + 12 * cur.rootId + 8) = s.mem (nodeBase + 12 * cur.rootId + 8)
  leaf : ¬ (c.left.isSome ∨ c.right.isSome) →
    memoryCost (defillStep ![itemBase, nodeBase, cur.rootId]) s ≤ 26 ∧
    (Memory.spec 0).clientResult s (defillStep ![itemBase, nodeBase, cur.rootId]) = cur.rootId ∧
    s₃.mem (nodeBase + 12 * c.rootId + 4) = 0 ∧
    TreeMemRep rt itemBase nodeBase s₃.mem
      (.node cur.rootId cur.rank c.ckey (cur.items ++ c.items) sib none)
  descend : c.left.isSome ∨ c.right.isSome →
    memoryCost (defillStep ![itemBase, nodeBase, cur.rootId]) s ≤ 24 ∧
    (Memory.spec 0).clientResult s (defillStep ![itemBase, nodeBase, cur.rootId]) = c.rootId ∧
    s₃.mem (nodeBase + 12 * c.rootId + 8) = cur.rootId ∧
    TreeMemRep rt itemBase nodeBase s₃.mem (.node cur.rootId cur.rank c.ckey (cur.items ++ c.items)
      (some (.node c.rootId c.rank c.ckey [] c.left c.right)) sib)

private theorem defill_cur_items_mem_allEntries (cur : SHTree) {it : SHItem}
    (hit : it ∈ cur.items) : (it, cur.ckey) ∈ cur.allEntries := by
  cases cur
  dsimp only [SHTree.items, SHTree.ckey] at hit ⊢
  simp [SHTree.allEntries_node, hit]

private theorem defill_cur_items_mem_allItems (cur : SHTree) {it : SHItem} (hit : it ∈ cur.items) :
    it ∈ cur.allItems :=
  List.mem_map_of_mem (f := Prod.fst) (defill_cur_items_mem_allEntries cur hit)

private theorem defillStep_ps_spec {rt w itemBase nodeBase : ℕ} {t₀ cur : SHTree}
    {ctx : List ZipFrame} {s : Memory.State}
    (hinv : ZipInv rt w itemBase nodeBase t₀ cur ctx s)
    (hc_cond : cur.items.length < targetSize rt cur.rank ∧
      (cur.left.isSome ∨ cur.right.isSome)) :
    ∃ c sib s₃, DefillStepPSRes rt w itemBase nodeBase cur c sib s s₃ := by
  have hcur_root_lt := hinv.cur_root_lt
  have hcur_mem := hinv.cur_mem
  obtain ⟨_, hval, _⟩ := hinv.zip
  have hcond_cur : (cur.items.length < targetSize rt cur.rank ∧
      (cur.left.elim 0 SHTree.rootId ≠ 0 ∨ cur.right.elim 0 SHTree.rootId ≠ 0)) = True :=
    eq_true ⟨hc_cond.1, hcur_mem.hasChild_iff.mpr hc_cond.2⟩
  obtain ⟨_, s₁, -, hs₁_eq, hft_pick, hmod_pick, hfr_pick, c, sib, hcsib, rfl,
    hs1_6, hs1_7, hc_le_sib⟩ := (defillPickChild_spec hinv.wf hcur_mem hc_cond.2
      fun id hid => hinv.node_lt id (hinv.cur_sub id hid)).exists_eq
  have hwf₁ : Memory.WellFormed w s₁ :=
    hs₁_eq ▸ wellFormed_clientState hinv.wf hft_pick.validHistory
  -- `cur` with `c` listed first: node/item permutations, nodup, and disjointness.
  obtain ⟨hNent, hNnodes, hNrank, hNphi⟩ := SHTree.swap_child (rt := rt) hcsib
  set N := SHTree.node cur.rootId cur.rank cur.ckey cur.items (some c) sib
  let restNodes := (c.left.elim [] SHTree.nodeIds ++ c.right.elim [] SHTree.nodeIds) ++
    sib.elim [] SHTree.nodeIds
  let restItems := (c.left.elim [] SHTree.allItems ++ c.right.elim [] SHTree.allItems) ++
    sib.elim [] SHTree.allItems
  have hNitems : N.allItems.Perm cur.allItems := hNent.map Prod.fst
  have hN_nodes : N.nodeIds = cur.rootId :: c.rootId :: restNodes := by
    cases c; simp [N, restNodes, SHTree.rootId, SHTree.left, SHTree.right, List.append_assoc]
  have hN_items : N.allItems = (cur.items ++ c.items) ++ restItems := by
    cases c
    simp [N, restItems, SHTree.allItems_node, SHTree.items, SHTree.left, SHTree.right,
      List.append_assoc]
  have hNnd := hNnodes.nodup_iff.mpr hinv.cur_nd
  rw [hN_nodes, List.nodup_cons, List.mem_cons, not_or, List.nodup_cons] at hNnd
  obtain ⟨⟨hcur_ne_c, hcur_notin⟩, hc_notin, -⟩ := hNnd
  have hNid := (hNitems.map SHItem.id).nodup_iff.mpr hinv.cur_item_nd
  rw [hN_items, List.map_append] at hNid
  obtain ⟨hcurcI_nd, -, hcurcI_disj⟩ := List.nodup_append.mp hNid
  have hc_in_cur : c.rootId ∈ cur.nodeIds :=
    hNnodes.subset (by rw [hN_nodes]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hc_val : c.rank + 1 = cur.rank ∧ c.Valid rt cur.ckey :=
    hcsib.elim (fun ⟨hl, _⟩ => hval.2.2.2.2.2.1 c hl) (fun ⟨hr, _⟩ => hval.2.2.2.2.2.2 c hr)
  have hsib_val : ∀ sc, sib = some sc → sc.rank + 1 = cur.rank ∧ sc.Valid rt c.ckey :=
    fun sc hsc =>
      let h := hcsib.elim (fun ⟨_, hr⟩ => hval.2.2.2.2.2.2 sc (hr ▸ hsc))
        (fun ⟨_, hl⟩ => hval.2.2.2.2.2.1 sc (hl ▸ hsc))
      ⟨h.1, h.2.replace_lb (hc_le_sib sc hsc)⟩
  have hc_mem : TreeMemRep rt itemBase nodeBase s.mem c :=
    hcsib.elim (fun ⟨hl, _⟩ => hcur_mem.left_mem c hl) (fun ⟨hr, _⟩ => hcur_mem.right_mem c hr)
  have hcur_c_items_sub : ∀ it ∈ cur.items ++ c.items, it ∈ t₀.allItems := fun it hit =>
    hinv.cur_items_sub it (hNitems.subset (by rw [hN_items]; exact List.mem_append_left _ hit))
  have hc_lt : nodeBase + 12 * c.rootId + 11 < s.frontier :=
    hinv.node_lt c.rootId (hinv.cur_sub c.rootId hc_in_cur)
  have hdisj₁ : ∀ id, id = cur.rootId ∨ id = c.rootId →
      ∀ it ∈ cur.items ++ c.items, ∀ j < 12, ∀ k < 3,
        nodeBase + 12 * id + j ≠ itemBase + 3 * it.id + k := fun id hid it hit j hj k hk =>
    hinv.disj id
      (hid.elim (· ▸ hinv.cur_sub _ cur.rootId_mem_nodeIds) (· ▸ hinv.cur_sub _ hc_in_cur)) it
      (hcur_c_items_sub it hit) j hj k hk
  -- Both `defillPickChild` and `defillFinish` write only inside `{cur+6, cur+7, c+8}`,
  -- so item lists on `cur` and `c` survive across either step.
  have hkeep_il {m₁ m₂ : ℕ → ℕ} {id : ℕ} {xs : List SHItem}
      (heq : ∀ a < s.frontier, a ≠ nodeBase + 12 * cur.rootId + 6 ∧
        a ≠ nodeBase + 12 * cur.rootId + 7 ∧ a ≠ nodeBase + 12 * c.rootId + 8 → m₂ a = m₁ a)
      (hid : id = cur.rootId ∨ id = c.rootId) (hxs : ∀ it ∈ xs, it ∈ cur.items ++ c.items)
      (hil : ItemListRep itemBase m₁ (m₁ (nodeBase + 12 * id + 4))
        (m₁ (nodeBase + 12 * id + 5)) xs) :
      ItemListRep itemBase m₂ (m₂ (nodeBase + 12 * id + 4)) (m₂ (nodeBase + 12 * id + 5)) xs := by
    rw [heq _ (by rcases hid with rfl | rfl <;> omega) (by omega),
      heq _ (by rcases hid with rfl | rfl <;> omega) (by omega)]
    exact ItemListRep.congr (fun it hit k hk => (heq _
      (by have := hinv.item_lt it (hcur_c_items_sub it (hxs it hit)); omega)
      ⟨(hdisj₁ _ (.inl rfl) it (hxs it hit) 6 (by decide) k hk).symm,
        (hdisj₁ _ (.inl rfl) it (hxs it hit) 7 (by decide) k hk).symm,
        (hdisj₁ _ (.inr rfl) it (hxs it hit) 8 (by decide) k hk).symm⟩).symm) hil
  have hs1_mem (a : ℕ) (ha : a < s.frontier) (hne : a ≠ nodeBase + 12 * cur.rootId + 6 ∧
      a ≠ nodeBase + 12 * cur.rootId + 7 ∧ a ≠ nodeBase + 12 * c.rootId + 8) :
      s₁.mem a = s.mem a :=
    hmod_pick.mem_eq_of_not_mem ha (by simp [hne.1, hne.2.1])
  obtain ⟨_, s₂, -, hs₂_eq, hft_sp, hmod_sp, hfr_sp, hs2_0, hs2_3, hs2_45, hs2_c3, hs2_c4,
    hs2_c5⟩ := (defillSplice_spec hwf₁
      (hkeep_il hs1_mem (.inl rfl) (fun _ => List.mem_append_left _) hcur_mem.items_rep)
      ((hs1_mem _ (by omega) (by omega)).trans hc_mem.ckey_eq)
      ((hs1_mem _ (by omega) (by omega)).trans hc_mem.size_eq)
      (hkeep_il hs1_mem (.inr rfl) (fun _ => List.mem_append_right _) hc_mem.items_rep)
      hc_val.2.items_ne hcur_ne_c hcurcI_nd (hfr_pick.symm ▸ hcur_root_lt) (hfr_pick.symm ▸ hc_lt)
      (fun it hit => hfr_pick ▸ hinv.item_lt it (hcur_c_items_sub it hit)) hdisj₁).exists_eq
  have hwf₂ : Memory.WellFormed w s₂ :=
    hs₂_eq ▸ wellFormed_clientState hwf₁ hft_sp.validHistory
  have hs2_link (id : ℕ) (hid : id = cur.rootId ∨ id = c.rootId) (j : ℕ) (hj : j = 6 ∨ j = 7) :
      s₂.mem (nodeBase + 12 * id + j) = s₁.mem (nodeBase + 12 * id + j) :=
    hmod_sp.mem_eq_of_not_mem (by rcases hid with rfl | rfl <;> omega) fun h => by
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ico, Set.mem_ofPred_eq] at h
      rcases h with ((h | h) | h) | ⟨it, hit, heq⟩
      · omega
      · omega
      · omega
      · exact hdisj₁ id hid it (List.mem_append_left _ hit) j (by omega) 2 (by decide) heq
  obtain ⟨r₃, s₃, -, hs₃_eq, hft_fin, hmod_fin, hfr_fin, hfin_post⟩ :=
    (defillFinish_spec hwf₂
      ((hs2_link _ (.inr rfl) 6 (.inl rfl)).trans
        ((hs1_mem _ (by omega) (by omega)).trans hc_mem.left_eq))
      ((hs2_link _ (.inr rfl) 7 (.inr rfl)).trans
        ((hs1_mem _ (by omega) (by omega)).trans hc_mem.right_eq))
      ((hs2_link _ (.inl rfl) 7 (.inr rfl)).trans hs1_7)
      (by rw [hfr_sp, hfr_pick]; exact hcur_root_lt)
      (by rw [hfr_sp, hfr_pick]; exact hc_lt)
      (hinv.wf.fits_of_lt_frontier (by omega))).exists_eq
  -- Compose pick, splice, and finish into one framed triple for `defillStep`.
  let S_step : Set ℕ :=
    {a | (∃ j, (j = 0 ∨ 3 ≤ j ∧ j ≤ 7) ∧ a = nodeBase + 12 * cur.rootId + j) ∨
         (∃ j, (3 ≤ j ∧ j ≤ 5 ∨ j = 8) ∧ a = nodeBase + 12 * c.rootId + j) ∨
         ∃ it ∈ cur.items, a = itemBase + 3 * it.id + 2}
  have hft_step : Memory.FramedTriple w s (defillStep ![itemBase, nodeBase, cur.rootId])
      (if c.left.elim 0 SHTree.rootId = 0 ∧ c.right.elim 0 SHTree.rootId = 0 then 26 else 24)
      S_step fun r t => r = r₃ ∧ t = s₃ := by
    unfold defillStep
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine FramedTriple.mono (c := (4 + (13 +
        if c.left.elim 0 SHTree.rootId = 0 ∧ c.right.elim 0 SHTree.rootId = 0 then 5 else 3)) +
        1 + 1 + 1 + 1) ?_ (by split_ifs <;> omega) fun _ _ => id
    refine FramedTriple.read_bind (by omega) (FramedTriple.read_bind (by omega)
      (FramedTriple.read_bind (by omega) (FramedTriple.read_bind (by omega) ?_)))
    simp only [hcur_mem.size_eq, hcur_mem.target_eq, hcur_mem.left_eq, hcur_mem.right_eq,
      hcond_cur, ↓reduceIte]
    refine hft_pick.call_eq ?_ (hft_sp.call_eq ?_ (hft_fin.call_eq_tail ?_ ⟨rfl, rfl⟩))
    · rintro a (rfl | rfl) <;> exact .inl ⟨_, by omega, rfl⟩
    · rintro a (((rfl | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h)
      · exact .inl ⟨0, by omega, by omega⟩
      · exact .inl ⟨a - (nodeBase + 12 * cur.rootId), by omega, by omega⟩
      · exact .inr (.inl ⟨a - (nodeBase + 12 * c.rootId), by omega, by omega⟩)
      · exact .inr (.inr h)
    · intro a ha
      split_ifs at ha
      · rcases ha with rfl | rfl <;> exact .inl ⟨_, by omega, rfl⟩
      · exact .inr (.inl ⟨8, by omega, ha⟩)
  have hfr : s₃.frontier = s.frontier := hfr_fin.trans (hfr_sp.trans hfr_pick)
  obtain ⟨hv_step, hm_step, -, hres_step, hs_step⟩ := framedTriple_iff_realization.mp hft_step
  have hkeep_s3 (a : ℕ) (ha : a ∉ S_step) : s₃.mem a = s.mem a := by
    rw [← hs_step, ← clientState_width w]
    exact hft_step.mem_eq_of_frontier_eq (by rw [clientState_width w, hs_step, hfr]) a ha
  have hfin_keep (a : ℕ) (ha : a < s.frontier) (hne : a ≠ nodeBase + 12 * cur.rootId + 6 ∧
      a ≠ nodeBase + 12 * cur.rootId + 7 ∧ a ≠ nodeBase + 12 * c.rootId + 8) :
      s₃.mem a = s₂.mem a :=
    hmod_fin.mem_eq_of_not_mem (by rw [hfr_sp, hfr_pick]; exact ha) fun h => by
      split_ifs at h <;> simp_all
  have hcell (id : ℕ) (hid : id = cur.rootId ∨ id = c.rootId) (j : ℕ) (hj : j < 12)
      (hkeep : (id = cur.rootId → j = 1 ∨ j = 2 ∨ 8 ≤ j) ∧
        (id = c.rootId → j ≤ 2 ∨ j = 6 ∨ j = 7)) :
      s₃.mem (nodeBase + 12 * id + j) = s.mem (nodeBase + 12 * id + j) :=
    hkeep_s3 _ fun h => by
      rcases h with ⟨j', hj', heq⟩ | ⟨j', hj', heq⟩ | ⟨it, hit, heq⟩
      · omega
      · omega
      · exact hdisj₁ id hid it (List.mem_append_left _ hit) j hj 2 (by decide) heq
  -- Untouched subtrees below `cur`: `sib` and `c`'s children.
  have hrest (T : SHTree) (hT : sib = some T ∨ c.left = some T ∨ c.right = some T) :
      TreeMemRep rt itemBase nodeBase s₃.mem T := by
    have hT_mem : TreeMemRep rt itemBase nodeBase s.mem T := by
      rcases hT with hT | hT | hT
      · exact hcsib.elim (fun ⟨_, hr⟩ => hcur_mem.right_mem T (hr ▸ hT))
          (fun ⟨_, hl⟩ => hcur_mem.left_mem T (hl ▸ hT))
      · exact hc_mem.left_mem T hT
      · exact hc_mem.right_mem T hT
    refine TreeMemRep.congr (fun nid hnid j hj => (hkeep_s3 _ fun h => ?_).symm)
      (fun it hit j hj => (hkeep_s3 _ fun h => ?_).symm) hT_mem
    · have hR : nid ∈ restNodes := by rcases hT with hT | hT | hT <;> simp [restNodes, hT, hnid]
      have hne1 : nid ≠ cur.rootId := fun he => hcur_notin (he ▸ hR)
      have hne2 : nid ≠ c.rootId := fun he => hc_notin (he ▸ hR)
      have hin : nid ∈ cur.nodeIds := hNnodes.subset (by
        rw [hN_nodes]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR))
      rcases h with ⟨j', hj', heq⟩ | ⟨j', hj', heq⟩ | ⟨it, hit, heq⟩
      · omega
      · omega
      · exact hinv.disj nid (hinv.cur_sub nid hin) it
          (hcur_c_items_sub it (List.mem_append_left _ hit)) j (by omega) 2 (by decide) heq
    · have hR : it ∈ restItems := by rcases hT with hT | hT | hT <;> simp [restItems, hT, hit]
      have ht₀ : it ∈ t₀.allItems := hinv.cur_items_sub it
        (hNitems.subset (by rw [hN_items]; exact List.mem_append_right _ hR))
      rcases h with ⟨j', hj', heq⟩ | ⟨j', hj', heq⟩ | ⟨it', hit', heq⟩
      · exact hinv.disj _ (hinv.cur_sub _ cur.rootId_mem_nodeIds) it ht₀ j' (by omega) j hj heq.symm
      · exact hinv.disj _ (hinv.cur_sub _ hc_in_cur) it ht₀ j' (by omega) j hj heq.symm
      · exact hcurcI_disj _ (List.mem_map_of_mem (List.mem_append_left _ hit')) _
          ((by omega : it.id = it'.id) ▸ List.mem_map_of_mem hR) rfl
  have hcur3 (l r : Option SHTree)
      (h6 : s₃.mem (nodeBase + 12 * cur.rootId + 6) = l.elim 0 SHTree.rootId)
      (h7 : s₃.mem (nodeBase + 12 * cur.rootId + 7) = r.elim 0 SHTree.rootId)
      (hl : ∀ T, l = some T → TreeMemRep rt itemBase nodeBase s₃.mem T)
      (hr : ∀ T, r = some T → TreeMemRep rt itemBase nodeBase s₃.mem T) :
      TreeMemRep rt itemBase nodeBase s₃.mem
        (.node cur.rootId cur.rank c.ckey (cur.items ++ c.items) l r) :=
    .node hcur_mem.rootId_ne
      ((hfin_keep _ (by omega) (by omega)).trans hs2_0)
      ((hcell _ (.inl rfl) 1 (by omega) (by omega)).trans hcur_mem.rank_eq)
      ((hcell _ (.inl rfl) 2 (by omega) (by omega)).trans hcur_mem.target_eq)
      ((hfin_keep _ (by omega) (by omega)).trans hs2_3)
      (hkeep_il hfin_keep (.inl rfl) (fun _ h => h) hs2_45) h6 h7 hl hr
  have hc3 : TreeMemRep rt itemBase nodeBase s₃.mem
      (.node c.rootId c.rank c.ckey [] c.left c.right) :=
    .node hc_mem.rootId_ne
      ((hcell _ (.inr rfl) 0 (by omega) (by omega)).trans hc_mem.ckey_eq)
      ((hcell _ (.inr rfl) 1 (by omega) (by omega)).trans hc_mem.rank_eq)
      ((hcell _ (.inr rfl) 2 (by omega) (by omega)).trans hc_mem.target_eq)
      ((hfin_keep _ (by omega) (by omega)).trans hs2_c3)
      ⟨(hfin_keep _ (by omega) (by omega)).trans hs2_c4,
        (hfin_keep _ (by omega) (by omega)).trans hs2_c5⟩
      ((hcell _ (.inr rfl) 6 (by omega) (by omega)).trans hc_mem.left_eq)
      ((hcell _ (.inr rfl) 7 (by omega) (by omega)).trans hc_mem.right_eq)
      (fun T hT => hrest T (.inr (.inl hT))) (fun T hT => hrest T (.inr (.inr hT)))
  have hleaf_iff : (c.left.elim 0 SHTree.rootId = 0 ∧ c.right.elim 0 SHTree.rootId = 0) ↔
      ¬ (c.left.isSome ∨ c.right.isSome) := by
    rw [← hc_mem.hasChild_iff, not_or, not_ne_iff, not_ne_iff]
  have hcap_sum : (cur.items ++ c.items).length ≤ sizeCap rt cur.rank := by
    have := hc_val.2.cap; have := hc_cond.1; rw [← hc_val.1, sizeCap, List.length_append] at *
    omega
  have hk8_cur' : cur.rank ≤ rt → ∀ it ∈ cur.items ++ c.items, it.origKey = c.ckey :=
    fun h8 it hit => by
      have hnil : cur.items = [] := List.eq_nil_of_length_eq_zero
        (by have := hc_cond.1; rw [targetSize_le_threshold h8] at this; omega)
      rw [hnil, List.nil_append] at hit
      exact hc_val.2.rank_le_threshold (by omega) it hit
  have hle_cur' : ∀ it ∈ cur.items ++ c.items, it.origKey ≤ c.ckey := fun it hit =>
    (List.mem_append.mp hit).elim (fun h1 => (hval.2.2.1 it h1).trans hc_val.2.lb_le)
      (hc_val.2.origKey_le it)
  refine ⟨c, sib, s₃, hc_val, hsib_val, hNent, hNnodes, hNrank, hNitems, hNphi, hcap_sum, hk8_cur',
    hle_cur', hv_step, hs_step, hs₃_eq ▸ wellFormed_clientState hwf₂ hft_fin.validHistory, hfr,
    fun a ha => ?_, hcell _ (.inl rfl) 8 (by omega) (by omega), fun hlf => ?_, fun hnl => ?_⟩
  · rcases (by_contra fun hnot => ha (hkeep_s3 a hnot) : a ∈ S_step) with
      ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨it, hit, rfl⟩
    · exact .inl ⟨cur.rootId, cur.rootId_mem_nodeIds, j, by omega, rfl⟩
    · exact .inl ⟨c.rootId, hc_in_cur, j, by omega, rfl⟩
    · exact .inr ⟨it, hit, rfl⟩
  · rw [ite_eq_left (hleaf_iff.mpr hlf)] at hm_step hfin_post
    obtain ⟨rfl, h6, h7⟩ := hfin_post
    exact ⟨hm_step, hres_step, (hfin_keep _ (by omega) (by omega)).trans hs2_c4,
      hcur3 sib none h6 h7 (fun T hT => hrest T (.inl hT)) fun _ h => by cases h⟩
  · rw [ite_eq_right (fun h => hleaf_iff.mp h hnl)] at hm_step hfin_post hmod_fin
    obtain ⟨rfl, h8⟩ := hfin_post
    refine ⟨hm_step, hres_step, h8, hcur3 _ sib ?_ ?_ (fun T hT => by cases hT; exact hc3)
      fun T hT => hrest T (.inl hT)⟩
    · exact (hmod_fin.mem_eq_of_not_mem (by rw [hfr_sp, hfr_pick]; omega) (by simp; omega)).trans
        ((hs2_link _ (.inl rfl) 6 (.inl rfl)).trans hs1_6)
    · exact (hmod_fin.mem_eq_of_not_mem (by rw [hfr_sp, hfr_pick]; omega) (by simp; omega)).trans
        ((hs2_link _ (.inl rfl) 7 (.inr rfl)).trans hs1_7)

private theorem ctx_item_mem_flatMap_allEntries {ctx : List ZipFrame} {it : SHItem}
    (hit : it ∈ ctx.flatMap (fun f => f.items ++ f.sibling.elim [] SHTree.allItems)) :
    ∃ ck, (it, ck) ∈ ctx.flatMap (fun g => g.items.map (fun x => (x, g.ckey)) ++
      g.sibling.elim [] SHTree.allEntries) := by
  simp only [List.mem_flatMap] at hit ⊢
  rcases hit with ⟨g, hg, hmem_g⟩
  rcases List.mem_append.mp hmem_g with h1 | h2
  · exact ⟨g.ckey, g, hg, List.mem_append_left _ (List.mem_map.mpr ⟨it, h1, rfl⟩)⟩
  · cases hs : g.sibling with
    | none => simp [hs] at h2
    | some sb =>
      simp only [hs, Option.elim_some, SHTree.allItems, List.mem_map] at h2
      rcases h2 with ⟨p, hp, rfl⟩
      exact ⟨p.2, g, hg, List.mem_append_right _ (by simp [hs, hp])⟩

private theorem defill_zipFrames_step {rt itemBase nodeBase : ℕ} {t₀ cur cur' : SHTree}
    {ctx : List ZipFrame} {mem₁ mem₂ : ℕ → ℕ} {lb : ℕ}
    (hcur_sub : ∀ id ∈ cur.nodeIds, id ∈ t₀.nodeIds)
    (hcur_items_sub : ∀ it ∈ cur.allItems, it ∈ t₀.allItems)
    (hnd : (zipRebuild cur ctx).nodeIds.Nodup)
    (hsub : ∀ id ∈ (zipRebuild cur ctx).nodeIds, id ∈ t₀.nodeIds)
    (hid_nd : (zipRebuild cur ctx).itemIds.Nodup)
    (hperm : (zipRebuild cur ctx).allItems.Perm t₀.allItems)
    (hdisj : ∀ id ∈ t₀.nodeIds, ∀ it ∈ t₀.allItems, ∀ j < 12, ∀ k < 3,
      nodeBase + 12 * id + j ≠ itemBase + 3 * it.id + k)
    (hframe' : ∀ a, mem₂ a ≠ mem₁ a →
      (∃ id ∈ cur.nodeIds, ∃ j < 9, a = nodeBase + 12 * id + j) ∨
      (∃ it ∈ cur.items, a = itemBase + 3 * it.id + 2))
    (h8 : mem₁ (nodeBase + 12 * cur.rootId + 8) = mem₂ (nodeBase + 12 * cur'.rootId + 8))
    (hid : cur.rootId = cur'.rootId) (hrk : cur.rank = cur'.rank)
    (hframes : ZipFramesRep rt itemBase nodeBase mem₁ cur ctx lb) :
    ZipFramesRep rt itemBase nodeBase mem₂ cur' ctx lb := by
  refine ZipFramesRep_replace_cur hid hrk h8 ?_ ?_ hframes
  · intro id hid_ctx j hj
    by_contra hneq
    rcases hframe' _ (Ne.symm hneq) with ⟨id', hid', j', hj', ha⟩ | ⟨it, hit, ha⟩
    · have : id = id' := by omega
      subst this
      have hp := (zipRebuild_nodeIds_perm cur ctx).nodup_iff.mp hnd
      exact (List.nodup_append.mp hp).2.2 _ hid' _ hid_ctx rfl
    · exact (hdisj id (hsub id ((zipRebuild_nodeIds_perm cur ctx).mem_iff.mpr
        (List.mem_append_right _ hid_ctx)))
        it (hcur_items_sub it (defill_cur_items_mem_allItems cur hit))
        j (by omega) 2 (by decide)) ha
  · intro it hit_ctx j hj
    by_contra hneq
    obtain ⟨ck, hck⟩ := ctx_item_mem_flatMap_allEntries hit_ctx
    rcases hframe' _ (Ne.symm hneq) with ⟨id', hid', j', hj', ha⟩ | ⟨it', hit', ha⟩
    · have hit_t₀ : it ∈ t₀.allItems := by
        apply hperm.mem_iff.mp
        apply ((zipRebuild_allEntries_perm cur ctx).map Prod.fst).mem_iff.mpr
        rw [List.map_append]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨(it, ck), hck, rfl⟩)
      exact (hdisj id' (hcur_sub id' hid') it hit_t₀ j' (by omega) j hj) ha.symm
    · have : it.id = it'.id := by omega
      have hit_in_cur : it'.id ∈ List.map (SHItem.id ∘ Prod.fst) cur.allEntries :=
        List.mem_map_of_mem (f := SHItem.id ∘ Prod.fst) (defill_cur_items_mem_allEntries cur hit')
      have hit_in_ctx : it.id ∈ (ctx.flatMap (fun g => g.items.map (fun x => (x, g.ckey)) ++
          g.sibling.elim [] SHTree.allEntries)).map (SHItem.id ∘ Prod.fst) :=
        List.mem_map.mpr ⟨(it, ck), hck, rfl⟩
      have hnd_item := ((zipRebuild_allEntries_perm cur ctx).map Prod.fst).map SHItem.id
        |>.nodup_iff.mp hid_nd
      rw [List.map_append, List.map_append, List.map_map, List.map_map,
        List.nodup_append] at hnd_item
      exact hnd_item.2.2 it'.id hit_in_cur it.id hit_in_ctx this.symm

/-- A descending `defillStep` re-establishes the zipper invariant once the new cursor `cur''` and
context `ctx''` rebuild the tree `X` in place of `cur`, where `X` keeps `cur`'s root and rank,
uses part of its nodes (freeing the rest), keeps its items at no smaller keys, and has a
potential low enough to pay for the step. -/
private theorem defillStep_post_of_replace {rt w itemBase nodeBase : ℕ}
    {t₀ cur c X cur'' : SHTree} {sib : Option SHTree} {ctx ctx'' : List ZipFrame}
    {s s₃ : Memory.State}
    (hinv : ZipInv rt w itemBase nodeBase t₀ cur ctx s)
    (hps : DefillStepPSRes rt w itemBase nodeBase cur c sib s s₃)
    (hwhole : zipRebuild cur'' ctx'' = zipRebuild X ctx)
    (hres : (Memory.spec 0).clientResult s (defillStep ![itemBase, nodeBase, cur.rootId]) =
      cur''.rootId)
    (hid : X.rootId = cur.rootId) (hrk : X.rank = cur.rank) (hck : cur.ckey ≤ X.ckey)
    (hnodes : X.nodeIds.Subperm cur.nodeIds)
    (hdrop : ∀ id ∈ cur.nodeIds, id ∉ X.nodeIds → s₃.mem (nodeBase + 12 * id + 4) = 0)
    (hitems : X.allItems.Perm cur.allItems)
    (hcrk : ∀ k, X.countRank k ≤ cur.countRank k)
    (hent : ∀ p ∈ X.allEntries, p ∈ cur.allEntries ∨ (p.1 ∈ cur.items ∧ cur.ckey ≤ p.2))
    (hmem'' : TreeMemRep rt itemBase nodeBase s₃.mem cur'')
    (hzip : ∀ lb, lb ≤ cur.ckey → ZipFramesRep rt itemBase nodeBase s₃.mem X ctx lb →
      ∃ lb', ZipCurValid rt lb' cur'' ∧ ZipFramesRep rt itemBase nodeBase s₃.mem cur'' ctx'' lb')
    (hphi : (memoryCost (defillStep ![itemBase, nodeBase, cur.rootId]) s : ℚ) + X.phi rt +
      5 * ctx''.length ≤ cur.phi rt + 5 * ctx.length) :
    DefillStepPost rt w itemBase nodeBase t₀ cur ctx s := by
  obtain ⟨lb, hval, hframes⟩ := hinv.zip
  have hNp := zipRebuild_nodeIds_perm X ctx
  have hNp₀ := zipRebuild_nodeIds_perm cur ctx
  have hEp := zipRebuild_allEntries_perm X ctx
  have hEp₀ := zipRebuild_allEntries_perm cur ctx
  have hsubp : (zipRebuild X ctx).nodeIds.Subperm (zipRebuild cur ctx).nodeIds :=
    hNp.subperm.trans (((List.subperm_append_right _).mpr hnodes).trans hNp₀.symm.subperm)
  have hitems' : (zipRebuild X ctx).allItems.Perm t₀.allItems := by
    refine ((hEp.map Prod.fst).trans ?_).trans ((hEp₀.map Prod.fst).symm.trans hinv.allItems_perm)
    simp only [List.map_append]
    exact hitems.append_right _
  obtain ⟨lb', hval', hframes'⟩ := hzip lb hval.2.1
    (defill_zipFrames_step hinv.cur_sub hinv.cur_items_sub hinv.nodeIds_nodup hinv.nodeIds_sub
      hinv.itemIds_nodup hinv.allItems_perm hinv.disj hps.frame
      (by rw [hid, hps.cur8]) hid.symm hrk.symm hframes)
  dsimp only [DefillStepPost]
  rw [hps.s_step]
  refine ⟨hps.v_step, some cur'', ctx'', hres, hps.fr,
    ⟨hps.fr.ge, fun a _ ha => by_contra fun hne => ha ?_⟩, ?_, ?_⟩
  · rcases hps.frame a hne with ⟨id, hid', j, hj, rfl⟩ | ⟨it, hit, rfl⟩
    · exact .inl ⟨id, hinv.cur_sub id hid', j, hj, rfl⟩
    · exact .inr ⟨it, hinv.cur_items_sub it (defill_cur_items_mem_allItems cur hit), rfl⟩
  · refine ⟨hinv.fits16, hps.wf3, fun id hid' => hps.fr ▸ hinv.node_lt id hid',
      fun it hit => hps.fr ▸ hinv.item_lt it hit, hinv.disj,
      by rw [hwhole, zipRebuild_rootId, hid, ← zipRebuild_rootId]; exact hinv.rootId,
      (hwhole ▸ zipRebuild_rank_congr ctx hrk).trans hinv.rank,
      hwhole ▸ let ⟨_, h1, h2⟩ := hsubp; h1.nodup_iff.mp (hinv.nodeIds_nodup.sublist h2),
      fun id h => hinv.nodeIds_sub id (List.Subperm.subset hsubp (hwhole ▸ h)), ?_,
      hwhole ▸ ((hitems'.trans hinv.allItems_perm.symm).map SHItem.id).nodup_iff.mpr
        hinv.itemIds_nodup,
      fun k => by
        have h₀ := hinv.countRank_le k; have := hcrk k
        rw [zipRebuild_countRank] at h₀; rw [hwhole, zipRebuild_countRank]; omega,
      hwhole ▸ hitems', ?_,
      fun hne => (hinv.root_ckey hne).trans (hwhole ▸ zipRebuild_ckey_le ctx hck),
      hmem'', lb', hval', hframes'⟩
    · intro id hid₀ hnot
      rw [hwhole] at hnot
      by_cases hold : id ∈ (zipRebuild cur ctx).nodeIds
      · have h := hNp₀.mem_iff.mp hold
        rw [hNp.mem_iff] at hnot
        simp only [List.mem_append, not_or] at h hnot
        exact hdrop id (h.resolve_right hnot.2) hnot.1
      · refine (?_ : s₃.mem _ = s.mem _).trans (hinv.dead_empty id hid₀ hold)
        by_contra hne
        rcases hps.frame _ hne with ⟨id', hid', j, hj, ha⟩ | ⟨it, hit, ha⟩
        · obtain rfl : id = id' := by omega
          exact hold (zipRebuild_nodeIds_sub cur ctx _ hid')
        · exact hinv.disj id hid₀ it (hinv.cur_items_sub it (defill_cur_items_mem_allItems cur hit))
            4 (by decide) 2 (by decide) ha
    · intro p hp
      rw [hwhole] at hp
      rcases List.mem_append.mp (hEp.mem_iff.mp hp) with hX | hF
      · rcases hent p hX with h | ⟨hit, hle⟩
        · exact hinv.entries_mono p (hEp₀.mem_iff.mpr (List.mem_append_left _ h))
        · obtain ⟨c₀, hc₀, hle₀⟩ := hinv.entries_mono (p.1, cur.ckey)
            (hEp₀.mem_iff.mpr (List.mem_append_left _ (defill_cur_items_mem_allEntries cur hit)))
          exact ⟨c₀, hc₀, hle₀.trans hle⟩
      · exact hinv.entries_mono p (hEp₀.mem_iff.mpr (List.mem_append_right _ hF))
  · dsimp only [zipPhi]
    rw [hwhole, zipRebuild_phi rt X ctx, zipRebuild_phi rt cur ctx]
    linarith

private theorem defillStep_leaf_spec {rt w itemBase nodeBase : ℕ} {t₀ cur c : SHTree}
    {sib : Option SHTree} {ctx : List ZipFrame} {s s₃ : Memory.State}
    (hinv : ZipInv rt w itemBase nodeBase t₀ cur ctx s)
    (hps : DefillStepPSRes rt w itemBase nodeBase cur c sib s s₃)
    (hleaf : ¬ (c.left.isSome ∨ c.right.isSome)) :
    DefillStepPost rt w itemBase nodeBase t₀ cur ctx s := by
  obtain ⟨hm_step, hres, hc4, hX_mem⟩ := hps.leaf hleaf
  obtain ⟨cid, crk, cck, citems, cl, cr⟩ := c
  obtain ⟨rfl, rfl⟩ : cl = none ∧ cr = none := by simpa [SHTree.left, SHTree.right] using hleaf
  dsimp only [SHTree.rootId, SHTree.rank, SHTree.ckey, SHTree.items] at hps hres hc4 hX_mem
  -- the leaf `c` is merged into `cur`, freeing node `cid`
  let X : SHTree := .node cur.rootId cur.rank cck (cur.items ++ citems) sib none
  have hphi_drop : X.phi rt + 30 ≤ cur.phi rt := by
    rw [← hps.swap_phi]
    have hc_rank1 : cur.rank = crk + 1 := hps.c_val.1.symm
    simp only [X, SHTree.phi, SHTree.itemPhiSum_node, SHTree.nodeCount_node, Option.elim_some,
      Option.elim_none, add_zero, hc_rank1, List.length_append]
    have hpos_ts : (0 : ℚ) < (targetSize rt crk : ℚ) := by exact_mod_cast targetSize_pos rt crk
    have hdrop_pos :
        (0 : ℚ) ≤ (citems.length : ℚ) * (itemPhi rt crk - itemPhi rt (crk + 1)) := by
      rw [itemPhi_sub_succ]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg zero_le_one hpos_ts.le)
    push_cast
    linarith
  refine defillStep_post_of_replace (X := X) hinv hps rfl hres rfl rfl hps.c_val.2.lb_le
    ?_ ?_ ?_ (fun k => ?_) ?_ hX_mem
    (fun lb hlb hfr => ⟨lb, ⟨hps.cap_sum, hlb.trans hps.c_val.2.lb_le, hps.le_cur', hps.k8_cur',
      fun hnil => absurd (List.append_eq_nil_iff.mp hnil).2 hps.c_val.2.items_ne, hps.sib_val,
      fun _ h => by cases h⟩, hfr⟩) ?_
  · refine List.Subperm.trans ?_ hps.swap_nodeIds.subperm
    simp only [X, SHTree.nodeIds_node, Option.elim_some, Option.elim_none, List.append_nil,
      List.cons_append, List.nil_append]
    exact ((List.sublist_cons_self _ _).cons_cons _).subperm
  · intro id hid hnot
    have h := hps.swap_nodeIds.mem_iff.mpr hid
    simp only [X, SHTree.nodeIds_node, Option.elim_some, Option.elim_none, List.append_nil,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or] at h hnot
    obtain rfl : id = cid := by tauto
    exact hc4
  · refine List.Perm.trans ?_ hps.swap_items
    simp [X, SHTree.allItems_node]
  · rw [← hps.swap_countRank k]
    simp [X, SHTree.countRank_node]
  · intro p hp
    simp only [X, SHTree.allEntries_node, Option.elim_none, List.append_nil, List.map_append,
      List.mem_append, List.mem_map] at hp
    rcases hp with (⟨it, hit, rfl⟩ | ⟨it, hit, rfl⟩) | hp
    · exact Or.inr ⟨hit, hps.c_val.2.lb_le⟩
    · exact Or.inl (hps.swap_entries.subset (by simp [SHTree.allEntries_node, hit]))
    · exact Or.inl (hps.swap_entries.subset (by simp [SHTree.allEntries_node, hp]))
  · have hm_q : (memoryCost (defillStep ![itemBase, nodeBase, cur.rootId]) s : ℚ) ≤ 26 := by
      exact_mod_cast hm_step
    linarith

private theorem defillStep_descend_spec {rt w itemBase nodeBase : ℕ} {t₀ cur c : SHTree}
    {sib : Option SHTree} {ctx : List ZipFrame} {s s₃ : Memory.State}
    (hinv : ZipInv rt w itemBase nodeBase t₀ cur ctx s)
    (hps : DefillStepPSRes rt w itemBase nodeBase cur c sib s s₃)
    (hc_nonleaf : c.left.isSome ∨ c.right.isSome) :
    DefillStepPost rt w itemBase nodeBase t₀ cur ctx s := by
  obtain ⟨hm_step, hres, h3_8, hX_mem⟩ := hps.descend hc_nonleaf
  obtain ⟨cid, crk, cck, citems, cl, cr⟩ := c
  dsimp only [SHTree.rootId, SHTree.rank, SHTree.ckey, SHTree.items, SHTree.left,
    SHTree.right] at hps hres h3_8 hX_mem hc_nonleaf
  -- `c`'s items move up into `cur`, which becomes a frame above the new cursor `c'`
  let f : ZipFrame := ⟨cur.rootId, cur.rank, cck, cur.items ++ citems, sib⟩
  let c' : SHTree := .node cid crk cck [] cl cr
  have hphi_drop : (zipPlug f c').phi rt + 60 ≤ cur.phi rt := by
    rw [← hps.swap_phi]
    have hc_half : targetSize rt crk ≤ 2 * citems.length := hps.c_val.2.half_full hc_nonleaf
    have hc_rank1 : cur.rank = crk + 1 := hps.c_val.1.symm
    have hts_pos : (0 : ℚ) < (targetSize rt crk : ℚ) := by exact_mod_cast targetSize_pos rt crk
    have hhalf_q : (1 : ℚ) / 2 ≤ (citems.length : ℚ) / (targetSize rt crk : ℚ) := by
      rw [div_le_div_iff₀ (by decide) hts_pos]
      have : (targetSize rt crk : ℚ) ≤ 2 * (citems.length : ℚ) := by exact_mod_cast hc_half
      linarith
    simp only [zipPlug, f, c', SHTree.phi, SHTree.itemPhiSum_node, SHTree.nodeCount_node,
      Option.elim_some, List.length_append, List.length_nil, Nat.cast_zero, zero_mul, zero_add,
      hc_rank1]
    have h120 :
        (60 : ℚ) ≤ 120 * ((citems.length : ℚ) * (itemPhi rt crk - itemPhi rt (crk + 1))) := by
      rw [itemPhi_sub_succ, ← mul_div_assoc, mul_one]
      linarith
    push_cast at h120 ⊢
    linarith
  have hc'_val : ZipCurValid rt cck c' :=
    ⟨by simp [c', SHTree.items], le_rfl, by simp [c', SHTree.items], by simp [c', SHTree.items],
      fun _ => hc_nonleaf, hps.c_val.2.left_valid, hps.c_val.2.right_valid⟩
  have hX_nodes : (zipPlug f c').nodeIds = (SHTree.node cur.rootId cur.rank cur.ckey cur.items
      (some (.node cid crk cck citems cl cr)) sib).nodeIds := by
    simp [zipPlug, f, c']
  refine defillStep_post_of_replace (X := zipPlug f c') (cur'' := c') (ctx'' := f :: ctx) hinv
    hps rfl hres rfl rfl hps.c_val.2.lb_le (hX_nodes ▸ hps.swap_nodeIds.subperm)
    (fun id hid hnot => absurd (hX_nodes ▸ hps.swap_nodeIds.mem_iff.mpr hid) hnot) ?_
    (fun k => ?_) ?_ (hX_mem.left_mem c' rfl) (fun lb hlb hfr => ?_) ?_
  · refine List.Perm.trans ?_ hps.swap_items
    simp [zipPlug, f, c', SHTree.allItems_node]
  · rw [← hps.swap_countRank k]
    simp [zipPlug, f, c', SHTree.countRank_node]
  · intro p hp
    simp only [zipPlug, f, c', SHTree.allEntries_node, Option.elim_some, List.map_nil,
      List.nil_append, List.map_append, List.mem_append, List.mem_map] at hp
    rcases hp with ((⟨it, hit, rfl⟩ | ⟨it, hit, rfl⟩) | hp | hp) | hp
    · exact Or.inr ⟨hit, hps.c_val.2.lb_le⟩
    · exact Or.inl (hps.swap_entries.subset (by simp [SHTree.allEntries_node, hit]))
    all_goals exact Or.inl (hps.swap_entries.subset (by simp [SHTree.allEntries_node, hp]))
  · rcases hX_mem with ⟨hid, h0, h1, h2, h3, h45, h6, h7, -, hr⟩
    exact ⟨cck, hc'_val, h3_8, fun hnil => hps.c_val.2.items_ne (List.append_eq_nil_iff.mp hnil).2,
      hps.cap_sum, hps.le_cur', hps.k8_cur', hps.c_val.1, hps.sib_val,
      ⟨hid, h0, h1, h2, h3, h45, h6, h7, hr⟩, rfl, lb, hlb.trans hps.c_val.2.lb_le, hfr⟩
  · have hm_q : (memoryCost (defillStep ![itemBase, nodeBase, cur.rootId]) s : ℚ) ≤ 24 := by
      exact_mod_cast hm_step
    simp only [List.length_cons]
    push_cast
    linarith

private theorem defillStep_ascend_spec {rt w itemBase nodeBase : ℕ} {t₀ cur : SHTree}
    {ctx : List ZipFrame} {s : Memory.State}
    (hinv : ZipInv rt w itemBase nodeBase t₀ cur ctx s)
    (hc_cond : ¬ (cur.items.length < targetSize rt cur.rank ∧
      (cur.left.isSome ∨ cur.right.isSome))) :
    DefillStepPost rt w itemBase nodeBase t₀ cur ctx s := by
  obtain ⟨lb, hval, hframes⟩ := hinv.zip
  have hcur_root_lt := hinv.cur_root_lt
  have hcur_mem := hinv.cur_mem
  have hcur_sz := hcur_mem.size_eq
  have hcur_tgt := hcur_mem.target_eq
  have hcur_l := hcur_mem.left_eq
  have hcur_r := hcur_mem.right_eq
  have hcond_f : (cur.items.length < targetSize rt cur.rank ∧
      (cur.left.elim 0 SHTree.rootId ≠ 0 ∨ cur.right.elim 0 SHTree.rootId ≠ 0)) = False :=
    eq_false fun ⟨h1, h2⟩ => hc_cond ⟨h1, hcur_mem.hasChild_iff.mp h2⟩
  have hne_pop := zipCurValid_items_ne_empty_of_not_cond hval hc_cond
  have hcur_valid_full := ZipCurValid.toValid (rt := rt) hval hne_pop.1 hne_pop.2
  obtain ⟨hv_step, hcost_le, -, hres_eq, hs_eq⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w s (defillStep ![itemBase, nodeBase, cur.rootId]) 5 Set.univ
        fun r t => r = s.mem (nodeBase + 12 * cur.rootId + 8) ∧ t = s by
    unfold defillStep
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    framed_triple [hcur_sz, hcur_tgt, hcur_l, hcur_r, hcond_f])
  have hcost_q : (memoryCost (defillStep ![itemBase, nodeBase, cur.rootId]) s : ℚ) ≤ 5 := by
    exact_mod_cast hcost_le
  cases ctx with
  | nil =>
    rcases hframes with ⟨h8, rfl⟩
    refine ⟨hv_step, none, [], by simp [hres_eq, h8], by rw [hs_eq],
      by rw [hs_eq]; exact .refl _ _, rfl, ?_, ?_⟩
    · rw [hs_eq]
      exact ⟨hinv.rootId, hinv.rank, hcur_valid_full, hne_pop.2, hinv.root_ckey, hinv.nodeIds_nodup,
        hinv.nodeIds_sub, hinv.dead_empty, hinv.countRank_le, hinv.allItems_perm,
        hinv.entries_mono, hcur_mem, h8⟩
    · unfold zipPhi
      simp only [zipRebuild, List.length_nil, Nat.cast_zero, mul_zero, add_zero]
      linarith
  | cons f rest =>
    rcases hframes with ⟨h8, hf_ne, hf_cap, hf_le, hf_k8, hf_rk, hf_sib,
      ⟨hfid, h0, h1, h2, h3, h45, h6, h7, hsib_mem⟩, rfl, lb', hlb', hrest⟩
    refine ⟨hv_step, some (zipPlug f cur), rest, by rw [Option.elim_some, hres_eq, h8]; rfl,
      by rw [hs_eq], by rw [hs_eq]; exact .refl _ _, ?_, ?_⟩
    · rw [hs_eq]
      exact { hinv with
        cur_mem := .node hfid h0 h1 h2 h3 h45 h6 h7 (fun _ hc => by cases hc; exact hcur_mem)
          hsib_mem
        zip := ⟨lb', ⟨hf_cap, hlb', hf_le, hf_k8, fun hn => absurd hn hf_ne,
          fun _ hc => by cases hc; exact ⟨hf_rk, hcur_valid_full⟩, hf_sib⟩, hrest⟩ }
    · unfold zipPhi
      simp only [zipRebuild, List.length_cons]
      push_cast
      linarith

private theorem defillStep_spec {rt w itemBase nodeBase : ℕ} {t₀ cur : SHTree}
    {ctx : List ZipFrame} {s : Memory.State}
    (hinv : ZipInv rt w itemBase nodeBase t₀ cur ctx s) :
    DefillStepPost rt w itemBase nodeBase t₀ cur ctx s := by
  by_cases hc_cond : cur.items.length < targetSize rt cur.rank ∧
      (cur.left.isSome ∨ cur.right.isSome)
  · rcases defillStep_ps_spec hinv hc_cond with ⟨c, sib, s₃, hps⟩
    by_cases hnl : c.left.isSome ∨ c.right.isSome
    · exact defillStep_descend_spec hinv hps hnl
    · exact defillStep_leaf_spec hinv hps hnl
  · exact defillStep_ascend_spec hinv hc_cond


private theorem defill_while_spec {rt w itemBase nodeBase : ℕ} {t₀ : SHTree}
    (fuel : ℕ) {cur : SHTree} {ctx : List ZipFrame} {s : Memory.State}
    (hinv : ZipInv rt w itemBase nodeBase t₀ cur ctx s)
    (hfuel : ⌊zipPhi rt cur ctx / 5⌋₊ ≤ fuel) :
    let prog := boundedWhile (fun (_ : Unit) (x : ℕ) => x ≠ 0)
      (fun x => defillStep ![itemBase, nodeBase, x.2]) () fuel cur.rootId
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    whileSafe (fun (_ : Unit) (x : ℕ) => x ≠ 0)
      (fun x => defillStep ![itemBase, nodeBase, x.2]) (fun w _ _ => Fits w 16)
      w () fuel cur.rootId s ∧
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    Memory.Modifies
      {a | (∃ id ∈ t₀.nodeIds, ∃ j < 9, a = nodeBase + 12 * id + j) ∨
           (∃ it ∈ t₀.allItems, a = itemBase + 3 * it.id + 2)} s s' ∧
    ∃ t', DefillDone rt itemBase nodeBase t₀ t' s'.mem ∧
      (memoryCost prog s : ℚ) + t'.phi rt ≤ zipPhi rt cur ctx := by
  let S : Set ℕ :=
    {a | (∃ id ∈ t₀.nodeIds, ∃ j < 9, a = nodeBase + 12 * id + j) ∨
         (∃ it ∈ t₀.allItems, a = itemBase + 3 * it.id + 2)}
  have hfl_pos (c : SHTree) (cs : List ZipFrame) : 1 ≤ ⌊zipPhi rt c cs / 5⌋₊ :=
    Nat.le_floor (by have := zipPhi_ge_five rt c cs; linarith)
  obtain ⟨hsafe, hv, hstop, hmod, wt', hI', hphi⟩ :=
    boundedWhile_rat_witness_spec (W := (SHTree × List ZipFrame) ⊕ SHTree)
      (fun (_ : Unit) (x : ℕ) => x ≠ 0)
      (fun x => defillStep ![itemBase, nodeBase, x.2]) (fun w _ _ => Fits w 16) w () 0 le_rfl
      (fun wt a t => t.frontier = s.frontier ∧ match wt with
        | .inl (c, cs) => a = c.rootId ∧ ZipInv rt w itemBase nodeBase t₀ c cs t
        | .inr t' => a = 0 ∧ DefillDone rt itemBase nodeBase t₀ t' t.mem)
      (fun | .inl (c, cs) => ⌊zipPhi rt c cs / 5⌋₊ | .inr _ => 0)
      (fun | .inl (c, cs) => zipPhi rt c cs | .inr t' => t'.phi rt)
      S
      (fun wt a _ hI h0 => by
        rcases wt with ⟨c, cs⟩ | t'
        · dsimp only at h0; have := hfl_pos c cs; omega
        · exact not_not.mpr hI.2.1)
      (fun wt a t ⟨hfr, hwt⟩ hg => by
        rcases wt with ⟨c, cs⟩ | t'
        · obtain ⟨rfl, hinv'⟩ := hwt
          obtain ⟨hv₁, cur?', ctx', hres, hfr₁, hmod₁, hmatch⟩ := defillStep_spec hinv'
          refine ⟨hinv'.fits16, hv₁, ?_⟩
          cases cur?' with
          | none =>
            obtain ⟨-, hdone, hphi₁⟩ := hmatch
            exact ⟨.inr c, ⟨hfr₁.trans hfr, hres, hdone⟩, by linarith, hmod₁,
              by dsimp only; have := hfl_pos c cs; omega⟩
          | some c' =>
            obtain ⟨hinv₂, hphi₁⟩ := hmatch
            have h5 : (5 : ℚ) ≤
                (memoryCost (defillStep ![itemBase, nodeBase, c.rootId]) t : ℚ) := by
              exact_mod_cast memoryCost_defillStep_ge_five ![itemBase, nodeBase, c.rootId] t
            have hfl_le : (⌊zipPhi rt c' ctx' / 5⌋₊ : ℚ) ≤ zipPhi rt c' ctx' / 5 :=
              Nat.floor_le (div_nonneg (by have := zipPhi_ge_five rt c' ctx'; linarith) (by decide))
            have hlt : ⌊zipPhi rt c' ctx' / 5⌋₊ < ⌊zipPhi rt c cs / 5⌋₊ :=
              Nat.le_floor (by push_cast; linarith)
            exact ⟨.inl (c', ctx'), ⟨hfr₁.trans hfr, hres, hinv₂⟩, by linarith, hmod₁, hlt⟩
        · exact absurd hwt.1 hg)
      fuel (.inl (cur, ctx)) cur.rootId s ⟨rfl, rfl, hinv⟩ hfuel
  rcases wt' with ⟨c', cs'⟩ | t'
  · exact absurd (hI'.2.1 ▸ not_not.mp hstop) hI'.2.2.cur_mem.rootId_ne
  · simp only [zero_mul, add_zero] at hphi
    exact ⟨hv, hsafe, hI'.1, hmod, t', hI'.2.2, hphi⟩

/-- Full specification of `defill`: starting from a root tree `t₀` satisfying `ZipCurValid 0 t₀`,
`defill` produces a valid refilled tree `t'` satisfying `popDeficit rt t' = 0`, modifies only cells
inside `t₀` (`+0..+8` on `t₀.nodeIds` and `+2` on `t₀.allItems`), zeroes `head` on deleted leaves,
and spends `memoryCost + t'.phi rt ≤ t₀.phi rt + 6`. -/
theorem defill_spec {rt w itemBase nodeBase fuel : ℕ} {t₀ : SHTree} {s : Memory.State}
    (h16 : Fits w 16) (hmem : Memory.WellFormed w s)
    (hval₀ : ZipCurValid rt 0 t₀)
    (hnd₀ : t₀.nodeIds.Nodup) (hid₀ : t₀.itemIds.Nodup)
    (hmem₀ : TreeMemRep rt itemBase nodeBase s.mem t₀)
    (hn_lt : ∀ id ∈ t₀.nodeIds, nodeBase + 12 * id + 11 < s.frontier)
    (hi_lt : ∀ it ∈ t₀.allItems, itemBase + 3 * it.id + 2 < s.frontier)
    (hdisj : ∀ id ∈ t₀.nodeIds, ∀ it ∈ t₀.allItems, ∀ j < 12, ∀ k < 3,
      nodeBase + 12 * id + j ≠ itemBase + 3 * it.id + k)
    (hf_fit : Fits w fuel)
    (hfuel : t₀.phi rt + 5 ≤ 5 * (fuel : ℚ)) :
    let d : Fin 4 → ℕ := ![itemBase, nodeBase, t₀.rootId, fuel]
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (defill d)) ∧
    defillSafe w d s ∧
    let s' := (Memory.spec 0).clientState s (defill d)
    s'.frontier = s.frontier ∧
    (∀ a, s'.mem a ≠ s.mem a →
      (∃ id ∈ t₀.nodeIds, ∃ j < 9, a = nodeBase + 12 * id + j) ∨
      (∃ it ∈ t₀.allItems, a = itemBase + 3 * it.id + 2)) ∧
    ∃ t',
      t'.rootId = t₀.rootId ∧
      t'.rank = t₀.rank ∧
      t'.Valid rt 0 ∧
      popDeficit rt t' = 0 ∧
      (t₀.items ≠ [] → t₀.ckey ≤ t'.ckey) ∧
      t'.nodeIds.Nodup ∧
      (∀ id ∈ t'.nodeIds, id ∈ t₀.nodeIds) ∧
      (∀ id ∈ t₀.nodeIds, id ∉ t'.nodeIds → s'.mem (nodeBase + 12 * id + 4) = 0) ∧
      (∀ k, t'.countRank k ≤ t₀.countRank k) ∧
      t'.allItems.Perm t₀.allItems ∧
      (∀ p ∈ t'.allEntries, ∃ c₀, (p.1, c₀) ∈ t₀.allEntries ∧ c₀ ≤ p.2) ∧
      TreeMemRep rt itemBase nodeBase s'.mem t' ∧
      (memoryCost (defill d) s : ℚ) + t'.phi rt ≤ t₀.phi rt + 6 := by
  have _ := hf_fit
  have hroot_lt : nodeBase + 12 * t₀.rootId + 11 < s.frontier :=
    hn_lt t₀.rootId t₀.rootId_mem_nodeIds
  have h0_fit : Fits w 0 := h16.of_le (by omega)
  set s₁ : Memory.State := ⟨Function.update s.mem (nodeBase + 12 * t₀.rootId + 8) 0, s.frontier⟩
  have hwf₁ : Memory.WellFormed w s₁ :=
    hmem.step (o := .write (nodeBase + 12 * t₀.rootId + 8) 0) ⟨by omega, h0_fit⟩
  have hmem₁ : TreeMemRep rt itemBase nodeBase s₁.mem t₀ :=
    TreeMemRep.congr
      (fun id _ j hj => (Function.update_of_ne (by omega) _ _).symm)
      (fun it hit j hj => (Function.update_of_ne
        (hdisj t₀.rootId t₀.rootId_mem_nodeIds it hit 8 (by decide) j hj).symm _ _).symm)
      hmem₀
  have hinv₁ : ZipInv rt w itemBase nodeBase t₀ t₀ [] s₁ :=
    ⟨h16, hwf₁, hn_lt, hi_lt, hdisj, rfl, rfl, hnd₀, fun _ h => h, fun _ _ h => absurd ‹_› h, hid₀,
      fun _ => le_rfl, .refl _, fun p hp => ⟨p.2, hp, le_rfl⟩, fun _ => le_rfl, hmem₁,
      ⟨0, hval₀, by simp [s₁], rfl⟩⟩
  have hfl : ⌊zipPhi rt t₀ [] / 5⌋₊ ≤ fuel := Nat.floor_le_of_le (by
    simp only [zipPhi, zipRebuild, List.length_nil, Nat.cast_zero, mul_zero, add_zero]; linarith)
  obtain ⟨hv_bw, hsafe_bw, hfr_bw, hmod_bw, t', hdone, hphi_bw⟩ := defill_while_spec fuel hinv₁ hfl
  let bw := boundedWhile (fun (_ : Unit) (x : ℕ) => x ≠ 0)
    (fun x => defillStep ![itemBase, nodeBase, x.2]) () fuel t₀.rootId
  have hdefill_eq : defill ![itemBase, nodeBase, t₀.rootId, fuel] =
      (Memory.write (nodeBase + 12 * t₀.rootId + 8) 0 >>= fun _ => bw >>= fun _ => pure ()) := by
    dsimp only [defill, bw]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hs_defill : (Memory.spec 0).clientState s (defill ![itemBase, nodeBase, t₀.rootId, fuel]) =
      (Memory.spec 0).clientState s₁ bw := by
    rw [hdefill_eq, clientState_bind_write, StateTransitionSpec.clientState_bind]; rfl
  have hm_defill : memoryCost (defill ![itemBase, nodeBase, t₀.rootId, fuel]) s =
      1 + memoryCost bw s₁ := by
    rw [hdefill_eq, memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
      memoryCost_pure, add_zero]
  have hv_defill : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (defill ![itemBase, nodeBase, t₀.rootId, fuel])) :=
    hdefill_eq ▸ validHistory_write_bind (by omega) h0_fit
      (validHistory_bind_step hv_bw (validHistory_pure w _ _))
  have hmod_defill : Memory.Modifies
      {a | (∃ id ∈ t₀.nodeIds, ∃ j < 9, a = nodeBase + 12 * id + j) ∨
           (∃ it ∈ t₀.allItems, a = itemBase + 3 * it.id + 2)} s
      ((Memory.spec 0).clientState s (defill ![itemBase, nodeBase, t₀.rootId, fuel])) := by
    rw [hs_defill]
    exact ((Memory.Modifies.write s (nodeBase + 12 * t₀.rootId + 8) 0).mono fun _ ha =>
      Or.inl ⟨t₀.rootId, t₀.rootId_mem_nodeIds, 8, by decide, Set.mem_singleton_iff.mp ha⟩).trans
      hmod_bw
  obtain ⟨-, -, hfr_d, hframe_d, -⟩ :=
    FramedTriple.realization_of_frontier_eq (Q := fun _ _ => True)
      (framedTriple_iff_realization.mpr
        ⟨hv_defill, le_rfl, hmod_defill, hs_defill ▸ hfr_bw, trivial⟩)
  refine ⟨hv_defill, ⟨h16, hsafe_bw⟩, hfr_d, hframe_d, t', hdone.rootId, hdone.rank, hdone.valid,
    ?_, hdone.root_ckey, hdone.nodeIds_nodup, hdone.nodeIds_sub,
    fun id hid hnot => hs_defill ▸ hdone.dead_empty id hid hnot, hdone.countRank_le,
    hdone.allItems_perm, hdone.entries_mono, hs_defill ▸ hdone.tree_mem, ?_⟩
  · unfold popDeficit
    split_ifs with hch
    · simp [Nat.min_eq_right (hdone.pop hch)]
    · rfl
  · rw [hm_defill]
    simp only [zipPhi, zipRebuild, List.length_nil, Nat.cast_zero, mul_zero, add_zero] at hphi_bw
    push_cast
    linarith

/-- `defill_spec` for the middle tree `t₀` of a forest `pre ++ [t₀] ++ suf` whose ids lie in the
pool slices (`ForestPoolIds`). The tree preconditions of `defill_spec` follow from the pool
layout, every write stays in the pool, and the forest with `t₀` replaced by the defilled tree `t'`
keeps `ForestPoolIds`, its items up to non-decreasing keys, the other trees and every root link. -/
private theorem defill_forest_spec {rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase fuel B I : ℕ}
    {pre suf : List SHTree} {t₀ : SHTree} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hcap : nc₀ + 2 * (maxItems - ic₀) ≤ maxNodes)
    (hitem_lt : itemBase + 3 * (maxItems + 1) ≤ s.frontier)
    (hnode_lt : nodeBase + 12 * (maxNodes + 1) ≤ s.frontier)
    (hdisj : itemBase + 3 * (maxItems + 1) ≤ nodeBase ∨
      nodeBase + 12 * (maxNodes + 1) ≤ itemBase)
    (hB : B ≤ nc₀ + 2 * (maxItems - ic₀)) (hI : I ≤ maxItems)
    (hids : ForestPoolIds nc₀ B ic₀ I nodeBase (pre ++ [t₀] ++ suf) s.mem)
    (hval₀ : ZipCurValid rt 0 t₀) (hmem₀ : TreeMemRep rt itemBase nodeBase s.mem t₀)
    (hother : ∀ t ∈ pre ++ suf, TreeMemRep rt itemBase nodeBase s.mem t)
    (hfuel : shFuelBound rt maxItems ≤ fuel) (hf_fit : Fits w fuel) :
    let d : Fin 4 → ℕ := ![itemBase, nodeBase, t₀.rootId, fuel]
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (defill d)) ∧
    defillSafe w d s ∧
    let s' := (Memory.spec 0).clientState s (defill d)
    s'.frontier = s.frontier ∧
    (∀ a, s'.mem a ≠ s.mem a → InPoolRaw ic₀ nc₀ maxItems maxNodes itemBase nodeBase a) ∧
    (∀ id ≤ maxNodes, ∀ j, 9 ≤ j → j < 12 →
      s'.mem (nodeBase + 12 * id + j) = s.mem (nodeBase + 12 * id + j)) ∧
    (∀ t ∈ pre ++ suf, TreeMemRep rt itemBase nodeBase s'.mem t) ∧
    ∃ t', t'.rootId = t₀.rootId ∧ t'.rank = t₀.rank ∧ t'.Valid rt 0 ∧ popDeficit rt t' = 0 ∧
      (∀ k, t'.countRank k ≤ t₀.countRank k) ∧ TreeMemRep rt itemBase nodeBase s'.mem t' ∧
      ForestPoolIds nc₀ B ic₀ I nodeBase (pre ++ [t'] ++ suf) s'.mem ∧
      (forestItems (pre ++ [t'] ++ suf)).Perm (forestItems (pre ++ [t₀] ++ suf)) ∧
      (∀ p ∈ forestEntries (pre ++ [t'] ++ suf),
        ∃ c₀, (p.1, c₀) ∈ forestEntries (pre ++ [t₀] ++ suf) ∧ c₀ ≤ p.2) ∧
      (memoryCost (defill d) s : ℚ) + t'.phi rt ≤ t₀.phi rt + 6 := by
  have hnd₀ : t₀.nodeIds.Nodup := (nodeIds_sub_mid pre t₀ suf).nodup hids.nodeIds_nodup
  have hid₀ : t₀.itemIds.Nodup := (itemIds_sub_mid pre t₀ suf).nodup hids.itemIds_nodup
  have hnd_rng : ∀ id ∈ t₀.nodeIds, nc₀ < id ∧ id ≤ nc₀ + 2 * (maxItems - ic₀) := fun id hid => by
    have := hids.nodeIds_range id ((nodeIds_sub_mid pre t₀ suf).mem hid); omega
  have hid_rng : ∀ id ∈ t₀.itemIds, ic₀ < id ∧ id ≤ maxItems := fun id hid => by
    have := hids.itemIds_range id ((itemIds_sub_mid pre t₀ suf).mem hid); omega
  have hfuel₀ : t₀.phi rt + 5 ≤ 5 * (fuel : ℚ) := by
    have := tree_phi_le_fuel (rt := rt) hid₀ hid_rng hnd₀ hnd_rng
    have : ((shFuelBound rt maxItems : ℕ) : ℚ) ≤ fuel := by exact_mod_cast hfuel
    linarith
  obtain ⟨hv, hsafe, hfr, hmem, t', hrt, hrk, hval, hpop, -, hnd', hsub', hdead', hcrk, hperm,
    hck, hmem', hphi⟩ := defill_spec h16 hwf hval₀ hnd₀ hid₀ hmem₀
    (fun id hid => by have := (hnd_rng id hid).2; omega)
    (fun it hit => by have := (hid_rng it.id (List.mem_map_of_mem hit)).2; omega)
    (fun id hid it hit j hj k hk => by
      have := (hnd_rng id hid).2; have := (hid_rng it.id (List.mem_map_of_mem hit)).2
      rcases hdisj with hd | hd <;> omega)
    hf_fit hfuel₀
  dsimp only
  generalize (Memory.spec 0).clientState s (defill ![itemBase, nodeBase, t₀.rootId, fuel]) = s'
    at hfr hmem hdead' hmem' ⊢
  -- Pool cells outside the node records of `t₀`, or above their `+8` cell, keep their value.
  have hnode : ∀ id ≤ maxNodes, ∀ j < 12, (id ∉ t₀.nodeIds ∨ 9 ≤ j) →
      s'.mem (nodeBase + 12 * id + j) = s.mem (nodeBase + 12 * id + j) := by
    intro id hid j hj hout
    by_contra hne
    rcases hmem _ hne with ⟨id', hid', j', hj', heq⟩ | ⟨it, hit, heq⟩
    · have hid_eq : id = id' := by omega
      rcases hout with h | h
      · exact h (hid_eq ▸ hid')
      · omega
    · have := (hid_rng it.id (List.mem_map_of_mem hit)).2
      rcases hdisj with hd | hd <;> omega
  have hitem : ∀ iid ≤ maxItems, iid ∉ t₀.itemIds → ∀ k < 3,
      s'.mem (itemBase + 3 * iid + k) = s.mem (itemBase + 3 * iid + k) := by
    intro iid hiid hout k hk
    by_contra hne
    rcases hmem _ hne with ⟨id', hid', j', hj', heq⟩ | ⟨it, hit, heq⟩
    · have := (hnd_rng id' hid').2
      rcases hdisj with hd | hd <;> omega
    · have hiid_eq : iid = it.id := by omega
      exact hout (hiid_eq ▸ List.mem_map_of_mem hit)
  have hsub_id : ∀ a ∈ t'.itemIds, a ∈ t₀.itemIds := fun a ha =>
    (hperm.map SHItem.id).mem_iff.mp ha
  refine ⟨hv, hsafe, hfr, ?_, fun id hid j h9 hj => hnode id hid j hj (Or.inr h9), ?_, t', hrt,
    hrk, hval, hpop, hcrk, hmem', ⟨flatMap_replace_mid_nodup hids.nodeIds_nodup hnd' hsub',
    fun id hid => hids.nodeIds_range id (flatMap_replace_mid_mem hsub' hid),
    flatMap_replace_mid_nodup hids.itemIds_nodup ((hperm.map SHItem.id).nodup_iff.mpr hid₀)
      hsub_id,
    fun id hid => hids.itemIds_range id (flatMap_replace_mid_mem hsub_id hid), ?_⟩, ?_, ?_, hphi⟩
  · intro a ha
    unfold InPoolRaw
    rcases hmem a ha with ⟨id, hid, j, hj, rfl⟩ | ⟨it, hit, rfl⟩
    · have := hnd_rng id hid; omega
    · have := hid_rng it.id (List.mem_map_of_mem hit); omega
  · intro t ht
    refine TreeMemRep.congr (fun id hid j hj => (hnode id ?_ j (by omega)
      (Or.inl (flatMap_mid_disjoint hids.nodeIds_nodup ht hid))).symm)
      (fun it hit k hk => (hitem it.id ?_
        (flatMap_mid_disjoint hids.itemIds_nodup ht (List.mem_map_of_mem hit)) k hk).symm)
      (hother t ht)
    · have := (hids.nodeIds_range id (mem_forestNodeIds (mem_append_mid_of_mem ht) hid)).2
      omega
    · have := (hids.itemIds_range it.id (mem_forestItemIds (mem_append_mid_of_mem ht) hit)).2
      omega
  · intro idx h1 h2 hnot
    by_cases hin : idx ∈ t₀.nodeIds
    · exact hdead' idx hin fun h => hnot (mem_forestNodeIds (by simp) h)
    · rw [hnode idx (by omega) 4 (by omega) (Or.inl hin)]
      refine hids.dead_nodes_empty idx h1 h2 fun h => hnot ?_
      simp only [forestNodeIds_append, forestNodeIds_cons, forestNodeIds_nil, List.append_nil,
        List.mem_append] at h ⊢
      rcases h with (h | h) | h
      exacts [Or.inl (Or.inl h), absurd h hin, Or.inr h]
  · simp only [forestItems_append, forestItems_cons, forestItems_nil, List.append_nil]
    exact (hperm.append_left _).append_right _
  · intro p hp
    simp only [forestEntries_append, forestEntries_cons, forestEntries_nil, List.append_nil,
      List.mem_append] at hp ⊢
    rcases hp with (h | h) | h
    · exact ⟨p.2, Or.inl (Or.inl h), le_rfl⟩
    · obtain ⟨c₀, hc₀, hle⟩ := hck p h
      exact ⟨c₀, Or.inl (Or.inr hc₀), hle⟩
    · exact ⟨p.2, Or.inr h, le_rfl⟩

end Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap
