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

private def ZipInv (rt w itemBase nodeBase : ℕ) (t₀ : SHTree)
    (cur? : Option SHTree) (ctx : List ZipFrame) (s : Memory.State) : Prop :=
  Fits w 16 ∧
  Memory.WellFormed w s ∧
  (∀ id ∈ t₀.nodeIds, nodeBase + 12 * id + 11 < s.frontier) ∧
  (∀ it ∈ t₀.allItems, itemBase + 3 * it.id + 2 < s.frontier) ∧
  (∀ id ∈ t₀.nodeIds, ∀ it ∈ t₀.allItems, ∀ j < 12, ∀ k < 3,
    nodeBase + 12 * id + j ≠ itemBase + 3 * it.id + k) ∧
  (match cur? with
   | none =>
       ctx = [] ∧
       ∃ t',
         t'.rootId = t₀.rootId ∧
         t'.rank = t₀.rank ∧
         t'.Valid rt 0 ∧
         (t'.left.isSome ∨ t'.right.isSome → targetSize rt t'.rank ≤ t'.items.length) ∧
         (t₀.items ≠ [] → t₀.ckey ≤ t'.ckey) ∧
         t'.nodeIds.Nodup ∧
         (∀ id ∈ t'.nodeIds, id ∈ t₀.nodeIds) ∧
         (∀ id ∈ t₀.nodeIds, id ∉ t'.nodeIds → s.mem (nodeBase + 12 * id + 4) = 0) ∧
         (∀ k, t'.countRank k ≤ t₀.countRank k) ∧
         t'.allItems.Perm t₀.allItems ∧
         (∀ p ∈ t'.allEntries, ∃ c₀, (p.1, c₀) ∈ t₀.allEntries ∧ c₀ ≤ p.2) ∧
         TreeMemRep rt itemBase nodeBase s.mem t' ∧
         s.mem (nodeBase + 12 * t'.rootId + 8) = 0
   | some cur =>
       let whole := zipRebuild cur ctx
       whole.rootId = t₀.rootId ∧
       whole.rank = t₀.rank ∧
       whole.nodeIds.Nodup ∧
       (∀ id ∈ whole.nodeIds, id ∈ t₀.nodeIds) ∧
       (∀ id ∈ t₀.nodeIds, id ∉ whole.nodeIds → s.mem (nodeBase + 12 * id + 4) = 0) ∧
       whole.itemIds.Nodup ∧
       (∀ k, whole.countRank k ≤ t₀.countRank k) ∧
       whole.allItems.Perm t₀.allItems ∧
       (∀ p ∈ whole.allEntries, ∃ c₀, (p.1, c₀) ∈ t₀.allEntries ∧ c₀ ≤ p.2) ∧
       (t₀.items ≠ [] → t₀.ckey ≤ whole.ckey) ∧
       TreeMemRep rt itemBase nodeBase s.mem cur ∧
       ∃ lb, ZipCurValid rt lb cur ∧ ZipFramesRep rt itemBase nodeBase s.mem cur ctx lb)

private def zipPhi (rt : ℕ) : Option SHTree → List ZipFrame → ℚ
  | none, _ => 0
  | some cur, ctx => (zipRebuild cur ctx).phi rt + 5 * (ctx.length : ℚ) + 5

private theorem zipPhi_nonneg (rt : ℕ) (cur? : Option SHTree) (ctx : List ZipFrame) :
    0 ≤ zipPhi rt cur? ctx := by
  cases cur? with
  | none => exact le_rfl
  | some cur =>
    unfold zipPhi
    have h1 := (zipRebuild cur ctx).phi_nonneg rt
    have h2 : (0 : ℚ) ≤ (ctx.length : ℚ) := Nat.cast_nonneg _
    linarith


private theorem defillPickChild_spec {rt w itemBase nodeBase : ℕ} {s : Memory.State} {t : SHTree}
    {l₀ r₀ : ℕ}
    (h16 : Fits w 16) (hmem : Memory.WellFormed w s)
    (ht_mem : TreeMemRep rt itemBase nodeBase s.mem t)
    (hnonleaf : t.left.isSome ∨ t.right.isSome)
    (hn_lt : ∀ id ∈ t.nodeIds, nodeBase + 12 * id + 11 < s.frontier)
    (hl0 : l₀ = t.left.elim 0 SHTree.rootId)
    (hr0 : r₀ = t.right.elim 0 SHTree.rootId) :
    let d : Fin 4 → ℕ := ![nodeBase, t.rootId, l₀, r₀]
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (defillPickChild d)) ∧
    let cIdx := (Memory.spec 0).clientResult s (defillPickChild d)
    let s' := (Memory.spec 0).clientState s (defillPickChild d)
    memoryCost (defillPickChild d) s ≤ 4 ∧
    s'.frontier = s.frontier ∧
    (∀ a, a ≠ nodeBase + 12 * t.rootId + 6 → a ≠ nodeBase + 12 * t.rootId + 7 →
      s'.mem a = s.mem a) ∧
    ∃ c sib,
      ((t.left = some c ∧ t.right = sib) ∨ (t.right = some c ∧ t.left = sib)) ∧
      cIdx = c.rootId ∧
      s'.mem (nodeBase + 12 * t.rootId + 6) = c.rootId ∧
      s'.mem (nodeBase + 12 * t.rootId + 7) = sib.elim 0 SHTree.rootId ∧
      (∀ sc, sib = some sc → c.ckey ≤ sc.ckey) := by
  have hmc_pure : ∀ (x : ℕ) (t' : Memory.State),
      memoryCost (Pure.pure x) t' = 0 := fun _ _ => rfl
  cases t with
  | node id rank ck items l r' =>
    rcases ht_mem with ⟨hid, _, _, _, _, _, h6, h7, hl, hr⟩
    subst hl0; subst hr0
    dsimp only [SHTree.rootId, SHTree.left, SHTree.right] at *
    have hid_lt : nodeBase + 12 * id + 11 < s.frontier := hn_lt id (by simp)
    cases l with
    | none =>
      cases r' with
      | none => simp at hnonleaf
      | some cr =>
        have hcr_mem := hr cr rfl
        have hcr_fit : Fits w cr.rootId := hmem.fits_of_lt_frontier
          (by have := hn_lt cr.rootId (by simp [SHTree.rootId_mem_nodeIds]); omega)
        have h0_fit : Fits w 0 := h16.of_le (by omega)
        dsimp only [defillPickChild]
        simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Option.elim_none, Option.elim_some, ↓reduceIte]
        have hs_eq : (Memory.spec 0).clientState s
            (do
              Memory.write (nodeBase + 12 * id + 6) cr.rootId
              Memory.write (nodeBase + 12 * id + 7) 0
              pure cr.rootId) =
            ⟨Function.update (Function.update s.mem (nodeBase + 12 * id + 6) cr.rootId)
              (nodeBase + 12 * id + 7) 0, s.frontier⟩ := rfl
        refine ⟨validHistory_write_bind (by omega) hcr_fit
          (validHistory_write_bind (by dsimp only; omega) h0_fit (validHistory_pure w _ _)),
          ?_, ?_, ?_, cr, none, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_, fun _ h => by cases h⟩
        · simp only [client_simps, hmc_pure]; decide
        · rw [hs_eq]
        · intro a ha6 ha7
          rw [hs_eq]; dsimp only
          rw [Function.update_of_ne ha7, Function.update_of_ne ha6]
        · rfl
        · rw [hs_eq]; dsimp only
          rw [Function.update_of_ne (by omega), Function.update_self]; rfl
        · rw [hs_eq]; dsimp only
          rw [Function.update_self]; rfl
    | some cl =>
      have hcl_mem := hl cl rfl
      have hcl_ne : cl.rootId ≠ 0 := hcl_mem.rootId_ne
      have hcl_lt : nodeBase + 12 * cl.rootId + 11 < s.frontier :=
        hn_lt cl.rootId (by simp [SHTree.rootId_mem_nodeIds])
      cases r' with
      | none =>
        dsimp only [defillPickChild]
        simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Option.elim_some, Option.elim_none, hcl_ne, ↓reduceIte]
        exact ⟨validHistory_read (by omega), by rw [memoryCost_read]; decide, rfl,
          fun _ _ _ => rfl, cl, none, Or.inl ⟨rfl, rfl⟩, h6, h6, h7,
          fun _ h => by cases h⟩
      | some cr =>
        have hcr_mem := hr cr rfl
        have hcr_ne : cr.rootId ≠ 0 := hcr_mem.rootId_ne
        have hcr_lt : nodeBase + 12 * cr.rootId + 11 < s.frontier :=
          hn_lt cr.rootId (by simp [SHTree.rootId_mem_nodeIds])
        have hcl_ck : s.mem (nodeBase + 12 * cl.rootId) = cl.ckey := hcl_mem.ckey_eq
        have hcr_ck : s.mem (nodeBase + 12 * cr.rootId) = cr.ckey := hcr_mem.ckey_eq
        have hcl_fit : Fits w cl.rootId := hmem.fits_of_lt_frontier (by omega)
        have hcr_fit : Fits w cr.rootId := hmem.fits_of_lt_frontier (by omega)
        dsimp only [defillPickChild]
        simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Option.elim_some, hcl_ne, hcr_ne, ↓reduceIte]
        let choose (lc rc : ℕ) : Memory.Prog ℕ :=
          if rc < lc then do
            Memory.write (nodeBase + 12 * id + 6) cr.rootId
            Memory.write (nodeBase + 12 * id + 7) cl.rootId
            pure cr.rootId
          else pure cl.rootId
        set prog := (do
          let lc ← Memory.read (nodeBase + 12 * cl.rootId)
          let rc ← Memory.read (nodeBase + 12 * cr.rootId)
          choose lc rc : Memory.Prog ℕ) with hprog
        have hst : (Memory.spec 0).clientState s prog =
            (Memory.spec 0).clientState s (choose cl.ckey cr.ckey) := by
          rw [hprog, clientState_bind_read, hcl_ck, clientState_bind_read, hcr_ck]
        have hres : (Memory.spec 0).clientResult s prog =
            (Memory.spec 0).clientResult s (choose cl.ckey cr.ckey) := by
          rw [hprog, clientResult_bind_read, hcl_ck, clientResult_bind_read, hcr_ck]
        have hcost : memoryCost prog s = 1 + (1 + memoryCost (choose cl.ckey cr.ckey) s) := by
          rw [hprog]
          repeat rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
          rw [hcl_ck, hcr_ck]
        rw [hst, hres, hcost]
        dsimp only [choose]
        by_cases hcmp : cr.ckey < cl.ckey
        · rw [ite_eq_left hcmp]
          refine ⟨validHistory_read_bind (by lia) (validHistory_read_bind (by lia) ?_),
            ?_, rfl, ?_, cr, some cl, Or.inr ⟨rfl, rfl⟩, rfl, ?_, ?_,
            fun sc hsc => by cases hsc; exact hcmp.le⟩
          · rw [hcl_ck, hcr_ck]
            simp only [choose, hcmp, ↓reduceIte]
            exact validHistory_write_bind (by lia) hcr_fit
              (validHistory_write_bind (by dsimp only; lia) hcl_fit (validHistory_pure w _ _))
          · simp only [client_simps, hmc_pure]
            decide
          · intro a ha6 ha7
            change Function.update (Function.update s.mem _ _) _ _ a = s.mem a
            rw [Function.update_of_ne ha7, Function.update_of_ne ha6]
          · change Function.update (Function.update s.mem _ _) _ _ _ = _
            rw [Function.update_of_ne (by lia), Function.update_self]
            rfl
          · change Function.update (Function.update s.mem _ _) _ _ _ = _
            rw [Function.update_self]
            rfl
        · rw [ite_eq_right hcmp]
          refine ⟨validHistory_read_bind (by lia) (validHistory_read_bind (by lia) ?_),
            ?_, rfl, fun _ _ _ => rfl, cl, some cr, Or.inl ⟨rfl, rfl⟩, rfl, h6, h7,
            fun sc hsc => by cases hsc; exact Nat.le_of_not_lt hcmp⟩
          · rw [hcl_ck, hcr_ck]
            simp only [choose, hcmp, ↓reduceIte]
            exact validHistory_pure w _ _
          · rw [hmc_pure]
            decide

private theorem defillSplice_spec {rt w itemBase nodeBase : ℕ} {s : Memory.State}
    {cur c : SHTree}
    (h16 : Fits w 16) (hmem : Memory.WellFormed w s)
    (hcur_mem : TreeMemRep rt itemBase nodeBase s.mem cur)
    (hc_mem : TreeMemRep rt itemBase nodeBase s.mem c)
    (hc_ne : c.items ≠ [])
    (hcur_c : cur.rootId ≠ c.rootId)
    (hitem_nodup : (cur.items.map SHItem.id).Nodup)
    (hitem_disj : ∀ x ∈ cur.items, ∀ y ∈ c.items, x.id ≠ y.id)
    (hn_cur : nodeBase + 12 * cur.rootId + 11 < s.frontier)
    (hn_c : nodeBase + 12 * c.rootId + 11 < s.frontier)
    (hi_cur : ∀ it ∈ cur.items, itemBase + 3 * it.id + 2 < s.frontier)
    (hi_c : ∀ it ∈ c.items, itemBase + 3 * it.id + 2 < s.frontier)
    (hc_nodup : (c.items.map SHItem.id).Nodup)
    (hdisj : ∀ id, id = cur.rootId ∨ id = c.rootId →
      ∀ it ∈ cur.items ++ c.items, ∀ j < 12, ∀ k < 3,
        nodeBase + 12 * id + j ≠ itemBase + 3 * it.id + k) :
    let d : Fin 5 → ℕ := ![itemBase, nodeBase, cur.rootId, c.rootId, cur.items.length]
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (defillSplice d)) ∧
    let s' := (Memory.spec 0).clientState s (defillSplice d)
    memoryCost (defillSplice d) s ≤ 13 ∧
    s'.frontier = s.frontier ∧
    (∀ a, a ≠ nodeBase + 12 * cur.rootId → a ≠ nodeBase + 12 * cur.rootId + 3 →
      a ≠ nodeBase + 12 * cur.rootId + 4 → a ≠ nodeBase + 12 * cur.rootId + 5 →
      a ≠ nodeBase + 12 * c.rootId + 3 → a ≠ nodeBase + 12 * c.rootId + 4 →
      a ≠ nodeBase + 12 * c.rootId + 5 →
      (∀ it ∈ cur.items, a ≠ itemBase + 3 * it.id + 2) →
      s'.mem a = s.mem a) ∧
    s'.mem (nodeBase + 12 * cur.rootId) = c.ckey ∧
    s'.mem (nodeBase + 12 * cur.rootId + 3) = (cur.items ++ c.items).length ∧
    ItemListRep itemBase s'.mem (s'.mem (nodeBase + 12 * cur.rootId + 4))
      (s'.mem (nodeBase + 12 * cur.rootId + 5)) (cur.items ++ c.items) ∧
    s'.mem (nodeBase + 12 * c.rootId + 3) = 0 ∧
    s'.mem (nodeBase + 12 * c.rootId + 4) = 0 ∧
    s'.mem (nodeBase + 12 * c.rootId + 5) = 0 := by
  cases cur with
  | node id₁ r₁ ck₁ items₁ l₁ r₁' =>
    cases c with
    | node id₂ r₂ ck₂ items₂ l₂ r₂' =>
      rcases hcur_mem with ⟨hid₁, _, _, _, _, h45₁, _, _, _, _⟩
      rcases hc_mem with ⟨hid₂, hc0, _, _, hc3, h45₂, _, _, _, _⟩
      dsimp only [SHTree.rootId, SHTree.items, SHTree.ckey] at *
      have hfront : s.frontier < 2 ^ w := hmem.frontier_fits
      have h0_fit : Fits w 0 := h16.of_le (by omega)
      have hck2_fit : Fits w ck₂ := by rw [← hc0]; exact hmem.mem_fits _
      have hfit_cHead : Fits w (s.mem (nodeBase + 12 * id₂ + 4)) := hmem.mem_fits _
      have hfit_cTail : Fits w (s.mem (nodeBase + 12 * id₂ + 5)) := hmem.mem_fits _
      have hlen_fit : Fits w (items₁ ++ items₂).length := by
        have hnd12 : ((items₁ ++ items₂).map SHItem.id).Nodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hitem_nodup, hc_nodup, fun x hx y hy => ?_⟩
          simp only [List.mem_map] at hx hy
          rcases hx with ⟨a, ha, rfl⟩
          rcases hy with ⟨b, hb, rfl⟩
          exact hitem_disj a ha b hb
        have hle_b : ∀ y ∈ (items₁ ++ items₂).map SHItem.id, y < s.frontier := by
          intro y hy
          simp only [List.mem_map, List.mem_append] at hy
          rcases hy with ⟨it, hit | hit, rfl⟩
          · have := hi_cur it hit; omega
          · have := hi_c it hit; omega
        simpa using subperm_length_fits (ys := (items₁ ++ items₂).map SHItem.id)
          (fun _ h => h) hnd12 hle_b hfront
      have hfit_sum : Fits w (items₁.length + items₂.length) := by simpa using hlen_fit
      have h_app := ItemListRep.append hc_ne hitem_nodup hitem_disj h45₁ h45₂
      by_cases h1 : items₁ = []
      · subst h1
        rcases h45₁ with ⟨hcur4, _⟩
        have hhv_nil : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
            (defillSplice ![itemBase, nodeBase, id₁, id₂, ([] : List SHItem).length])) := by
          dsimp only [defillSplice]
          simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
            (validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
              (validHistory_read_bind (by omega) ?_))))
          rw [hc0, hc3, hcur4]
          simp only [↓reduceIte]
          exact validHistory_write_bind (by omega) hfit_cHead
            (validHistory_write_bind (by dsimp only; omega) hfit_cTail
              (validHistory_write_bind (by dsimp only; omega) hfit_sum
                (validHistory_write_bind (by dsimp only; omega) hck2_fit
                  (validHistory_write_bind (by dsimp only; omega) h0_fit
                    (validHistory_write_bind (by dsimp only; omega) h0_fit
                      (validHistory_write (by dsimp only; omega) h0_fit))))))
        have hm_nil : memoryCost
            (defillSplice ![itemBase, nodeBase, id₁, id₂, ([] : List SHItem).length]) s ≤ 13 := by
          dsimp only [defillSplice]
          simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          repeat (rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read])
          rw [hc0, hc3, hcur4]
          simp only [↓reduceIte, client_simps]
          decide
        have hs_nil : (Memory.spec 0).clientState s
            (defillSplice ![itemBase, nodeBase, id₁, id₂, ([] : List SHItem).length]) =
            let m₁ := Function.update s.mem (nodeBase + 12 * id₁ + 4)
              (s.mem (nodeBase + 12 * id₂ + 4))
            let m₂ := Function.update m₁ (nodeBase + 12 * id₁ + 5)
              (s.mem (nodeBase + 12 * id₂ + 5))
            let m₃ := Function.update m₂ (nodeBase + 12 * id₁ + 3)
              (([] : List SHItem).length + items₂.length)
            let m₄ := Function.update m₃ (nodeBase + 12 * id₁) ck₂
            let m₅ := Function.update m₄ (nodeBase + 12 * id₂ + 4) 0
            let m₆ := Function.update m₅ (nodeBase + 12 * id₂ + 5) 0
            ⟨Function.update m₆ (nodeBase + 12 * id₂ + 3) 0, s.frontier⟩ := by
          dsimp only [defillSplice]
          simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          repeat rw [clientState_bind_read]
          rw [hc0, hc3, hcur4]
          simp only [↓reduceIte]
          rfl
        rw [hs_nil]
        refine ⟨hhv_nil, hm_nil, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro a ha0 ha3 ha4 ha5 hc3' hc4' hc5' _
          dsimp only
          rw [Function.update_of_ne hc3', Function.update_of_ne hc5',
            Function.update_of_ne hc4', Function.update_of_ne ha0,
            Function.update_of_ne ha3, Function.update_of_ne ha5, Function.update_of_ne ha4]
        · dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_self]
        · dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]; simp
        · dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
          simp only [List.nil_append, hcur4, ↓reduceIte] at h_app ⊢
          refine ItemListRep.congr (fun it hit j hj => ?_) h_app
          have hit' : it ∈ [] ++ items₂ := List.mem_append_right _ hit
          have hd1 := hdisj id₁ (Or.inl rfl) it hit'
          have hd2 := hdisj id₂ (Or.inr rfl) it hit'
          have hne0 : itemBase + 3 * it.id + j ≠ nodeBase + 12 * id₁ := by
            simpa using (hd1 0 (by decide) j hj).symm
          rw [Function.update_of_ne (hd2 3 (by decide) j hj).symm,
            Function.update_of_ne (hd2 5 (by decide) j hj).symm,
            Function.update_of_ne (hd2 4 (by decide) j hj).symm,
            Function.update_of_ne hne0,
            Function.update_of_ne (hd1 3 (by decide) j hj).symm,
            Function.update_of_ne (hd1 5 (by decide) j hj).symm,
            Function.update_of_ne (hd1 4 (by decide) j hj).symm]
        · dsimp only
          rw [Function.update_self]
        · dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        · dsimp only
          rw [Function.update_of_ne (by omega), Function.update_self]
      · have hcur4_ne : s.mem (nodeBase + 12 * id₁ + 4) ≠ 0 := by
          intro hz; exact h1 ((ItemListRep.head_eq_zero_iff h45₁).mp hz)
        rcases ItemListRep.tail_mem h1 h45₁ with ⟨it_last, hit_last, htail_eq, _⟩
        have htail_lt : itemBase + 3 * s.mem (nodeBase + 12 * id₁ + 5) + 2 < s.frontier := by
          rw [htail_eq]; exact hi_cur it_last hit_last
        have hlast_mem : it_last ∈ items₁ ++ items₂ := List.mem_append_left _ hit_last
        have htail_disj : ∀ id, id = id₁ ∨ id = id₂ → ∀ j < 12,
            itemBase + 3 * s.mem (nodeBase + 12 * id₁ + 5) + 2 ≠ nodeBase + 12 * id + j := by
          intro id hid j hj
          rw [htail_eq]
          exact (hdisj id hid it_last hlast_mem j hj 2 (by decide)).symm
        have hhv_cons : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
            (defillSplice ![itemBase, nodeBase, id₁, id₂, items₁.length])) := by
          dsimp only [defillSplice]
          simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
            (validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
              (validHistory_read_bind (by omega) ?_))))
          rw [hc0, hc3]
          simp only [hcur4_ne, ↓reduceIte]
          refine validHistory_read_bind (by omega) ?_
          exact validHistory_write_bind htail_lt hfit_cHead
            (validHistory_write_bind (by dsimp only; omega) hfit_cTail
              (validHistory_write_bind (by dsimp only; omega) hfit_sum
                (validHistory_write_bind (by dsimp only; omega) hck2_fit
                  (validHistory_write_bind (by dsimp only; omega) h0_fit
                    (validHistory_write_bind (by dsimp only; omega) h0_fit
                      (validHistory_write (by dsimp only; omega) h0_fit))))))
        have hm_cons : memoryCost
            (defillSplice ![itemBase, nodeBase, id₁, id₂, items₁.length]) s ≤ 13 := by
          dsimp only [defillSplice]
          simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          repeat (rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read])
          rw [hc0, hc3]
          simp only [hcur4_ne, ↓reduceIte, client_simps]
          decide
        have hs_cons : (Memory.spec 0).clientState s
            (defillSplice ![itemBase, nodeBase, id₁, id₂, items₁.length]) =
            let m₁ := Function.update s.mem (itemBase + 3 * s.mem (nodeBase + 12 * id₁ + 5) + 2)
              (s.mem (nodeBase + 12 * id₂ + 4))
            let m₂ := Function.update m₁ (nodeBase + 12 * id₁ + 5)
              (s.mem (nodeBase + 12 * id₂ + 5))
            let m₃ := Function.update m₂ (nodeBase + 12 * id₁ + 3) (items₁.length + items₂.length)
            let m₄ := Function.update m₃ (nodeBase + 12 * id₁) ck₂
            let m₅ := Function.update m₄ (nodeBase + 12 * id₂ + 4) 0
            let m₆ := Function.update m₅ (nodeBase + 12 * id₂ + 5) 0
            ⟨Function.update m₆ (nodeBase + 12 * id₂ + 3) 0, s.frontier⟩ := by
          dsimp only [defillSplice]
          simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          repeat rw [clientState_bind_read]
          rw [hc0, hc3]
          simp only [hcur4_ne, ↓reduceIte]
          rfl
        rw [hs_cons]
        refine ⟨hhv_cons, hm_cons, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro a ha0 ha3 ha4 ha5 hc3' hc4' hc5' hlast
          dsimp only
          rw [Function.update_of_ne hc3', Function.update_of_ne hc5',
            Function.update_of_ne hc4', Function.update_of_ne ha0,
            Function.update_of_ne ha3, Function.update_of_ne ha5,
            Function.update_of_ne (by rw [htail_eq]; exact hlast it_last hit_last)]
        · dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_self]
        · dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]; simp
        · dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (htail_disj id₁ (Or.inl rfl) 4 (by decide)).symm,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_self]
          simp only [hcur4_ne, ↓reduceIte] at h_app ⊢
          refine ItemListRep.congr (fun it hit j hj => ?_) h_app
          have hd1 := hdisj id₁ (Or.inl rfl) it hit
          have hd2 := hdisj id₂ (Or.inr rfl) it hit
          have hne0 : itemBase + 3 * it.id + j ≠ nodeBase + 12 * id₁ := by
            simpa using (hd1 0 (by decide) j hj).symm
          rw [Function.update_of_ne (hd2 3 (by decide) j hj).symm,
            Function.update_of_ne (hd2 5 (by decide) j hj).symm,
            Function.update_of_ne (hd2 4 (by decide) j hj).symm,
            Function.update_of_ne hne0,
            Function.update_of_ne (hd1 3 (by decide) j hj).symm,
            Function.update_of_ne (hd1 5 (by decide) j hj).symm]
        · dsimp only
          rw [Function.update_self]
        · dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        · dsimp only
          rw [Function.update_of_ne (by omega), Function.update_self]

private theorem defillFinish_spec {w nodeBase : ℕ} {s : Memory.State}
    {curId cId cLeft cRight nr : ℕ}
    (h16 : Fits w 16) (hmem : Memory.WellFormed w s)
    (_hcur_c : curId ≠ cId)
    (h6 : s.mem (nodeBase + 12 * cId + 6) = cLeft)
    (h7 : s.mem (nodeBase + 12 * cId + 7) = cRight)
    (hnr : s.mem (nodeBase + 12 * curId + 7) = nr)
    (hn_cur : nodeBase + 12 * curId + 11 < s.frontier)
    (hn_c : nodeBase + 12 * cId + 11 < s.frontier)
    (hcur_fit : Fits w curId) :
    let d : Fin 3 → ℕ := ![nodeBase, curId, cId]
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (defillFinish d)) ∧
    let nxt := (Memory.spec 0).clientResult s (defillFinish d)
    let s' := (Memory.spec 0).clientState s (defillFinish d)
    s'.frontier = s.frontier ∧
    if cLeft = 0 ∧ cRight = 0 then
      memoryCost (defillFinish d) s ≤ 5 ∧
      nxt = curId ∧
      s'.mem (nodeBase + 12 * curId + 6) = nr ∧
      s'.mem (nodeBase + 12 * curId + 7) = 0 ∧
      ∀ a, a ≠ nodeBase + 12 * curId + 6 → a ≠ nodeBase + 12 * curId + 7 → s'.mem a = s.mem a
    else
      memoryCost (defillFinish d) s ≤ 3 ∧
      nxt = cId ∧
      s'.mem (nodeBase + 12 * cId + 8) = curId ∧
      ∀ a, a ≠ nodeBase + 12 * cId + 8 → s'.mem a = s.mem a := by
  have h0_fit : Fits w 0 := h16.of_le (by lia)
  have hnr_fit : Fits w nr := hnr ▸ hmem.mem_fits _
  have hpure (x : ℕ) (t : Memory.State) : memoryCost (pure x : Memory.Prog ℕ) t = 0 := rfl
  dsimp only [defillFinish]
  simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  let finish (cl cr : ℕ) : Memory.Prog ℕ :=
    if cl = 0 ∧ cr = 0 then do
      let next ← Memory.read (nodeBase + 12 * curId + 7)
      Memory.write (nodeBase + 12 * curId + 6) next
      Memory.write (nodeBase + 12 * curId + 7) 0
      pure curId
    else do
      Memory.write (nodeBase + 12 * cId + 8) curId
      pure cId
  set prog := (do
    let cl ← Memory.read (nodeBase + 12 * cId + 6)
    let cr ← Memory.read (nodeBase + 12 * cId + 7)
    finish cl cr : Memory.Prog ℕ) with hprog
  have hstate : (Memory.spec 0).clientState s prog =
      (Memory.spec 0).clientState s (finish cLeft cRight) := by
    rw [hprog, clientState_bind_read, h6, clientState_bind_read, h7]
  have hresult : (Memory.spec 0).clientResult s prog =
      (Memory.spec 0).clientResult s (finish cLeft cRight) := by
    rw [hprog, clientResult_bind_read, h6, clientResult_bind_read, h7]
  have hcost : memoryCost prog s = 1 + (1 + memoryCost (finish cLeft cRight) s) := by
    rw [hprog]
    repeat rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
    rw [h6, h7]
  rw [hstate, hresult, hcost]
  dsimp only [finish]
  by_cases hleaf : cLeft = 0 ∧ cRight = 0
  · simp only [eq_true hleaf, ↓reduceIte]
    rw [clientState_bind_read, clientResult_bind_read, hnr]
    refine ⟨validHistory_read_bind (by lia) (validHistory_read_bind (by lia) ?_),
      rfl, ?_, rfl, ?_, ?_, fun a ha6 ha7 => ?_⟩
    · rw [h6, h7]
      simp only [finish, eq_true hleaf, ↓reduceIte]
      refine validHistory_read_bind (by lia) ?_
      rw [hnr]
      exact validHistory_write_bind (by lia) hnr_fit
        (validHistory_write_bind (by dsimp only; lia) h0_fit (validHistory_pure w _ _))
    · simp only [client_simps, hpure]
      decide
    · change Function.update (Function.update s.mem _ _) _ _ _ = _
      rw [Function.update_of_ne (by lia), Function.update_self]
    · change Function.update (Function.update s.mem _ _) _ _ _ = _
      rw [Function.update_self]
    · change Function.update (Function.update s.mem _ _) _ _ a = _
      rw [Function.update_of_ne ha7, Function.update_of_ne ha6]
  · simp only [eq_false hleaf, ↓reduceIte]
    refine ⟨validHistory_read_bind (by lia) (validHistory_read_bind (by lia) ?_),
      rfl, ?_, rfl, ?_, fun a ha8 => ?_⟩
    · rw [h6, h7]
      simp only [finish, eq_false hleaf, ↓reduceIte]
      exact validHistory_write_bind (by lia) hcur_fit (validHistory_pure w _ _)
    · simp only [client_simps, hpure]
      decide
    · change Function.update s.mem _ _ _ = _
      rw [Function.update_self]
    · change Function.update s.mem _ _ a = _
      rw [Function.update_of_ne ha8]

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
  refine ⟨hfid, ?_, ?_, ?_, ?_, hitems, ?_, ?_, ?_⟩
  · simpa using (hn 0 (by decide)).symm.trans h0
  · rw [← hn 1 (by decide)]; exact h1
  · rw [← hn 2 (by decide)]; exact h2
  · rw [← hn 3 (by decide)]; exact h3
  · rw [← hn 6 (by decide), ← hid]; exact h6
  · rw [← hn 7 (by decide)]; exact h7
  · intro c hc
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
    (∀ a, s'.mem a ≠ s.mem a →
      (∃ id ∈ t₀.nodeIds, ∃ j < 9, a = nodeBase + 12 * id + j) ∨
      (∃ it ∈ t₀.allItems, a = itemBase + 3 * it.id + 2)) ∧
    5 ≤ memoryCost (defillStep d) s ∧
    match cur?' with
    | none =>
        ZipInv rt w itemBase nodeBase t₀ none [] s' ∧
        (memoryCost (defillStep d) s : ℚ) + cur.phi rt ≤ zipPhi rt (some cur) ctx ∧
        ctx = [] ∧
        cur.rootId = t₀.rootId ∧ cur.rank = t₀.rank ∧ cur.Valid rt 0 ∧
        (cur.left.isSome ∨ cur.right.isSome → targetSize rt cur.rank ≤ cur.items.length) ∧
        (t₀.items ≠ [] → t₀.ckey ≤ cur.ckey) ∧
        cur.nodeIds.Nodup ∧ (∀ id ∈ cur.nodeIds, id ∈ t₀.nodeIds) ∧
        (∀ id ∈ t₀.nodeIds, id ∉ cur.nodeIds → s'.mem (nodeBase + 12 * id + 4) = 0) ∧
        (∀ k, cur.countRank k ≤ t₀.countRank k) ∧
        cur.allItems.Perm t₀.allItems ∧
        (∀ p ∈ cur.allEntries, ∃ c₀, (p.1, c₀) ∈ t₀.allEntries ∧ c₀ ≤ p.2) ∧
        TreeMemRep rt itemBase nodeBase s'.mem cur ∧
        s'.mem (nodeBase + 12 * cur.rootId + 8) = 0
    | some cur' =>
        ZipInv rt w itemBase nodeBase t₀ (some cur') ctx' s' ∧
        (memoryCost (defillStep d) s : ℚ) + zipPhi rt (some cur') ctx' ≤ zipPhi rt (some cur) ctx

private structure DefillCurInfo (rt itemBase nodeBase : ℕ) (t₀ cur : SHTree)
    (s : Memory.State) : Prop where
  sub : ∀ id ∈ cur.nodeIds, id ∈ t₀.nodeIds
  nd : cur.nodeIds.Nodup
  items_sub : ∀ it ∈ cur.allItems, it ∈ t₀.allItems
  item_nd : cur.itemIds.Nodup
  root_lt : nodeBase + 12 * cur.rootId + 11 < s.frontier
  sz : s.mem (nodeBase + 12 * cur.rootId + 3) = cur.items.length
  tgt : s.mem (nodeBase + 12 * cur.rootId + 2) = targetSize rt cur.rank
  l : s.mem (nodeBase + 12 * cur.rootId + 6) = cur.left.elim 0 SHTree.rootId
  r : s.mem (nodeBase + 12 * cur.rootId + 7) = cur.right.elim 0 SHTree.rootId
  l0_iff : s.mem (nodeBase + 12 * cur.rootId + 6) ≠ 0 ↔ cur.left.isSome
  r0_iff : s.mem (nodeBase + 12 * cur.rootId + 7) ≠ 0 ↔ cur.right.isSome

private theorem defillCurInfo_of_zipInv {rt w itemBase nodeBase : ℕ} {t₀ cur : SHTree}
    {ctx : List ZipFrame} {s : Memory.State}
    (hinv : ZipInv rt w itemBase nodeBase t₀ (some cur) ctx s) :
    DefillCurInfo rt itemBase nodeBase t₀ cur s := by
  rcases hinv with ⟨_, _, hn_lt, _, _, _, _, hnd, hsub, _, hid_nd,
    _, hperm, _, _, hcur_mem, _, _, _⟩
  have hcur_sub : ∀ id ∈ cur.nodeIds, id ∈ t₀.nodeIds := fun id hid =>
    hsub id (zipRebuild_nodeIds_sub cur ctx id hid)
  have hcur_nd : cur.nodeIds.Nodup := by
    have hp := (zipRebuild_nodeIds_perm cur ctx).nodup_iff.mp hnd
    exact (List.nodup_append.mp hp).1
  have hcur_items_sub : ∀ it ∈ cur.allItems, it ∈ t₀.allItems := fun it hit => by
    have hperm' := (zipRebuild_allEntries_perm cur ctx).map Prod.fst
    rw [List.map_append] at hperm'
    exact hperm.mem_iff.mp (hperm'.mem_iff.mpr (List.mem_append_left _ hit))
  have hcur_item_nd : cur.itemIds.Nodup := by
    have hp := ((zipRebuild_allEntries_perm cur ctx).map Prod.fst).map SHItem.id
    have hp2 := hp.nodup_iff.mp hid_nd
    rw [List.map_append, List.map_append] at hp2
    simpa [SHTree.itemIds, SHTree.allItems] using (List.nodup_append.mp hp2).1
  have hcur_root_lt : nodeBase + 12 * cur.rootId + 11 < s.frontier :=
    hn_lt cur.rootId (hcur_sub cur.rootId cur.rootId_mem_nodeIds)
  have hcur_sz : s.mem (nodeBase + 12 * cur.rootId + 3) = cur.items.length :=
    hcur_mem.size_eq
  have hcur_tgt : s.mem (nodeBase + 12 * cur.rootId + 2) = targetSize rt cur.rank :=
    hcur_mem.target_eq
  have hcur_l : s.mem (nodeBase + 12 * cur.rootId + 6) = cur.left.elim 0 SHTree.rootId :=
    hcur_mem.left_eq
  have hcur_r : s.mem (nodeBase + 12 * cur.rootId + 7) = cur.right.elim 0 SHTree.rootId :=
    hcur_mem.right_eq
  have hcur_l0_iff : s.mem (nodeBase + 12 * cur.rootId + 6) ≠ 0 ↔ cur.left.isSome := by
    rw [hcur_l]
    cases hl_opt : cur.left with
    | none => simp
    | some c => simp [(hcur_mem.left_mem c hl_opt).rootId_ne]
  have hcur_r0_iff : s.mem (nodeBase + 12 * cur.rootId + 7) ≠ 0 ↔ cur.right.isSome := by
    rw [hcur_r]
    cases hr_opt : cur.right with
    | none => simp
    | some c => simp [(hcur_mem.right_mem c hr_opt).rootId_ne]
  exact ⟨hcur_sub, hcur_nd, hcur_items_sub, hcur_item_nd, hcur_root_lt, hcur_sz, hcur_tgt,
    hcur_l, hcur_r, hcur_l0_iff, hcur_r0_iff⟩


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
private structure DefillStepPSRes (rt w itemBase nodeBase : ℕ) (t₀ cur c : SHTree)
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
  cost_ge5 : 5 ≤ memoryCost (defillStep ![itemBase, nodeBase, cur.rootId]) s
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

private theorem defillStep_pick_rep {rt itemBase nodeBase : ℕ} {t₀ cur c : SHTree}
    {sib : Option SHTree} {s s₁ : Memory.State}
    (hcur_sub : ∀ id ∈ cur.nodeIds, id ∈ t₀.nodeIds)
    (hcur_nd : cur.nodeIds.Nodup)
    (hcur_items_sub : ∀ it ∈ cur.allItems, it ∈ t₀.allItems)
    (hdisj : ∀ id ∈ t₀.nodeIds, ∀ it ∈ t₀.allItems, ∀ j < 12, ∀ k < 3,
      nodeBase + 12 * id + j ≠ itemBase + 3 * it.id + k)
    (hcur_mem : TreeMemRep rt itemBase nodeBase s.mem cur)
    (hc_mem : TreeMemRep rt itemBase nodeBase s.mem c)
    (hcsib : (cur.left = some c ∧ cur.right = sib) ∨ (cur.right = some c ∧ cur.left = sib))
    (hmem_pick : ∀ a, a ≠ nodeBase + 12 * cur.rootId + 6 →
      a ≠ nodeBase + 12 * cur.rootId + 7 → s₁.mem a = s.mem a)
    (hs1_6 : s₁.mem (nodeBase + 12 * cur.rootId + 6) = c.rootId)
    (hs1_7 : s₁.mem (nodeBase + 12 * cur.rootId + 7) = sib.elim 0 SHTree.rootId) :
    TreeMemRep rt itemBase nodeBase s₁.mem
      (.node cur.rootId cur.rank cur.ckey cur.items (some c) sib) := by
  cases cur with
  | node id r ck items l r' =>
    rcases hcur_mem with ⟨hid, h0, h1, h2, h3, h45, _, _, hl, hr⟩
    dsimp only [SHTree.rootId] at hmem_pick hs1_6 hs1_7
    have hnd' := SHTree.nodeIds_head_not_mem hcur_nd
    have congr_child : ∀ ch, (ch = c ∧ (l = some ch ∨ r' = some ch)) ∨
        (sib = some ch ∧ (l = some ch ∨ r' = some ch)) →
        TreeMemRep rt itemBase nodeBase s.mem ch →
        TreeMemRep rt itemBase nodeBase s₁.mem ch := by
      intro ch hch hch_mem
      refine TreeMemRep.congr (fun nid hnid _ _ => ?_) (fun it hit j hj => ?_) hch_mem
      · have hne : nid ≠ id := by
          intro heq; subst heq
          rcases hch with ⟨_, hlr⟩ | ⟨_, hlr⟩ <;> rcases hlr with rfl | rfl
          · exact hnd' (List.mem_append_left _ hnid)
          · exact hnd' (List.mem_append_right _ hnid)
          · exact hnd' (List.mem_append_left _ hnid)
          · exact hnd' (List.mem_append_right _ hnid)
        exact (hmem_pick _ (by omega) (by omega)).symm
      · have hit' : it ∈ t₀.allItems := hcur_items_sub it (by
          rcases hch with ⟨_, hlr⟩ | ⟨_, hlr⟩ <;> rcases hlr with rfl | rfl <;>
            simp [SHTree.allItems_node, hit])
        exact (hmem_pick _
          (hdisj id (hcur_sub id (by simp)) it hit' 6 (by decide) j hj).symm
          (hdisj id (hcur_sub id (by simp)) it hit' 7 (by decide) j hj).symm).symm
    have h45₁ : ItemListRep itemBase s₁.mem (s₁.mem (nodeBase + 12 * id + 4))
        (s₁.mem (nodeBase + 12 * id + 5)) items := by
      rw [hmem_pick _ (by omega) (by omega), hmem_pick _ (by omega) (by omega)]
      refine ItemListRep.congr (fun it hit j hj => ?_) h45
      have hit' := hcur_items_sub it (by simp [SHTree.allItems_node, hit])
      exact (hmem_pick _
        (hdisj id (hcur_sub id (by simp)) it hit' 6 (by decide) j hj).symm
        (hdisj id (hcur_sub id (by simp)) it hit' 7 (by decide) j hj).symm).symm
    refine .node hid (by rw [hmem_pick _ (by omega) (by omega)]; exact h0)
      (by rw [hmem_pick _ (by omega) (by omega)]; exact h1)
      (by rw [hmem_pick _ (by omega) (by omega)]; exact h2)
      (by rw [hmem_pick _ (by omega) (by omega)]; exact h3)
      h45₁ hs1_6 hs1_7
      (fun x hx => by
        cases hx
        rcases hcsib with ⟨hleft, _⟩ | ⟨hright, _⟩
        · exact congr_child c (Or.inl ⟨rfl, Or.inl hleft⟩) hc_mem
        · exact congr_child c (Or.inl ⟨rfl, Or.inr hright⟩) hc_mem)
      (fun x hx => by
        rcases hcsib with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact congr_child x (Or.inr ⟨hx, Or.inr hx⟩) (hr x hx)
        · exact congr_child x (Or.inr ⟨hx, Or.inl hx⟩) (hl x hx))

private theorem defillStep_prog_post {w itemBase nodeBase : ℕ} {cur c : SHTree}
    {sib : Option SHTree} {s s₁ s₂ s₃ : Memory.State}
    (hcur_root_lt : nodeBase + 12 * cur.rootId + 11 < s.frontier)
    (hcond_mem : s.mem (nodeBase + 12 * cur.rootId + 3) < s.mem (nodeBase + 12 * cur.rootId + 2) ∧
      (s.mem (nodeBase + 12 * cur.rootId + 6) ≠ 0 ∨
        s.mem (nodeBase + 12 * cur.rootId + 7) ≠ 0))
    (hcur_sz : s.mem (nodeBase + 12 * cur.rootId + 3) = cur.items.length)
    (hv_pick : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (defillPickChild ![nodeBase, cur.rootId,
        s.mem (nodeBase + 12 * cur.rootId + 6), s.mem (nodeBase + 12 * cur.rootId + 7)])))
    (hm_pick : memoryCost (defillPickChild ![nodeBase, cur.rootId,
        s.mem (nodeBase + 12 * cur.rootId + 6), s.mem (nodeBase + 12 * cur.rootId + 7)]) s ≤ 4)
    (hres_pick : (Memory.spec 0).clientResult s (defillPickChild ![nodeBase, cur.rootId,
        s.mem (nodeBase + 12 * cur.rootId + 6), s.mem (nodeBase + 12 * cur.rootId + 7)]) =
      c.rootId)
    (hs₁_eq : s₁ = (Memory.spec 0).clientState s (defillPickChild ![nodeBase, cur.rootId,
        s.mem (nodeBase + 12 * cur.rootId + 6), s.mem (nodeBase + 12 * cur.rootId + 7)]))
    (hv_sp : (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁
      (defillSplice ![itemBase, nodeBase, cur.rootId, c.rootId, cur.items.length])))
    (hm_sp : memoryCost
      (defillSplice ![itemBase, nodeBase, cur.rootId, c.rootId, cur.items.length]) s₁ ≤ 13)
    (hs₂_eq : s₂ = (Memory.spec 0).clientState s₁
      (defillSplice ![itemBase, nodeBase, cur.rootId, c.rootId, cur.items.length]))
    (hv_fin : (Memory.spec w).ValidHistory s₂ ((Memory.spec w).clientHistory s₂
      (defillFinish ![nodeBase, cur.rootId, c.rootId])))
    (hs₃_eq : s₃ = (Memory.spec 0).clientState s₂ (defillFinish ![nodeBase, cur.rootId, c.rootId]))
    (hfin_cases :
      if c.left.elim 0 SHTree.rootId = 0 ∧ c.right.elim 0 SHTree.rootId = 0 then
        memoryCost (defillFinish ![nodeBase, cur.rootId, c.rootId]) s₂ ≤ 5 ∧
        (Memory.spec 0).clientResult s₂ (defillFinish ![nodeBase, cur.rootId, c.rootId]) =
          cur.rootId ∧
        s₃.mem (nodeBase + 12 * cur.rootId + 6) = sib.elim 0 SHTree.rootId ∧
        s₃.mem (nodeBase + 12 * cur.rootId + 7) = 0 ∧
        ∀ a, a ≠ nodeBase + 12 * cur.rootId + 6 → a ≠ nodeBase + 12 * cur.rootId + 7 →
          s₃.mem a = s₂.mem a
      else
        memoryCost (defillFinish ![nodeBase, cur.rootId, c.rootId]) s₂ ≤ 3 ∧
        (Memory.spec 0).clientResult s₂ (defillFinish ![nodeBase, cur.rootId, c.rootId]) =
          c.rootId ∧
        s₃.mem (nodeBase + 12 * c.rootId + 8) = cur.rootId ∧
        ∀ a, a ≠ nodeBase + 12 * c.rootId + 8 → s₃.mem a = s₂.mem a) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (defillStep ![itemBase, nodeBase, cur.rootId])) ∧
    5 ≤ memoryCost (defillStep ![itemBase, nodeBase, cur.rootId]) s ∧
    (Memory.spec 0).clientState s (defillStep ![itemBase, nodeBase, cur.rootId]) = s₃ ∧
    (if c.left.elim 0 SHTree.rootId = 0 ∧ c.right.elim 0 SHTree.rootId = 0 then
      memoryCost (defillStep ![itemBase, nodeBase, cur.rootId]) s ≤ 26 ∧
      (Memory.spec 0).clientResult s (defillStep ![itemBase, nodeBase, cur.rootId]) = cur.rootId ∧
      s₃.mem (nodeBase + 12 * cur.rootId + 6) = sib.elim 0 SHTree.rootId ∧
      s₃.mem (nodeBase + 12 * cur.rootId + 7) = 0 ∧
      ∀ a, a ≠ nodeBase + 12 * cur.rootId + 6 → a ≠ nodeBase + 12 * cur.rootId + 7 →
        s₃.mem a = s₂.mem a
    else
      memoryCost (defillStep ![itemBase, nodeBase, cur.rootId]) s ≤ 24 ∧
      (Memory.spec 0).clientResult s (defillStep ![itemBase, nodeBase, cur.rootId]) = c.rootId ∧
      s₃.mem (nodeBase + 12 * c.rootId + 8) = cur.rootId ∧
      ∀ a, a ≠ nodeBase + 12 * c.rootId + 8 → s₃.mem a = s₂.mem a) := by
  have hcond_eq := eq_true hcond_mem
  obtain ⟨hv_step, -, -, hres_step, hs_step⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w s (defillStep ![itemBase, nodeBase, cur.rootId])
        (4 + 13 + memoryCost (defillFinish ![nodeBase, cur.rootId, c.rootId]) s₂ + 4) Set.univ
        fun r t => r = (Memory.spec 0).clientResult s₂
          (defillFinish ![nodeBase, cur.rootId, c.rootId]) ∧ t = s₃ by
    have := FramedTriple.univ_of_realization hv_pick hm_pick hres_pick hs₁_eq.symm
    have := FramedTriple.univ_of_realization hv_sp hm_sp rfl hs₂_eq.symm
    have := FramedTriple.univ_of_realization hv_fin le_rfl rfl hs₃_eq.symm
    unfold defillStep
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine .read_bind (by omega) (.read_bind (by omega) (.read_bind (by omega) (.read_bind
      (by omega) ?_)))
    simp only [hcond_eq, ↓reduceIte]
    rw [hcur_sz]
    framed_triple)
  have hm_top : memoryCost (defillStep ![itemBase, nodeBase, cur.rootId]) s =
      4 + memoryCost (defillPickChild ![nodeBase, cur.rootId,
        s.mem (nodeBase + 12 * cur.rootId + 6),
        s.mem (nodeBase + 12 * cur.rootId + 7)]) s +
      memoryCost (defillSplice ![itemBase, nodeBase, cur.rootId, c.rootId, cur.items.length]) s₁ +
      memoryCost (defillFinish ![nodeBase, cur.rootId, c.rootId]) s₂ := by
    dsimp only [defillStep]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    repeat (rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read])
    simp only [hcond_eq, ↓reduceIte]
    rw [memoryCost_bind', hres_pick, hcur_sz, ← hs₁_eq]
    change 1 + (1 + (1 + (1 + (memoryCost _ s +
      memoryCost (defillSplice _ >>= fun _ => defillFinish _) s₁)))) = _
    rw [memoryCost_bind', ← hs₂_eq]
    omega
  have hm_sp_pos : 1 ≤ memoryCost
      (defillSplice ![itemBase, nodeBase, cur.rootId, c.rootId, cur.items.length]) s₁ := by
    dsimp only [defillSplice]; rw [memoryCost_bind', memoryCost_read]; omega
  refine ⟨hv_step, by omega, hs_step, ?_⟩
  by_cases hleaf : c.left.elim 0 SHTree.rootId = 0 ∧ c.right.elim 0 SHTree.rootId = 0
  · have hlc := eq_true hleaf
    simp only [hlc, ↓reduceIte] at hfin_cases ⊢
    rcases hfin_cases with ⟨hm_fin, hres_fin, h6, h7, hmem_f⟩
    exact ⟨by omega, hres_step.trans hres_fin, h6, h7, hmem_f⟩
  · have hlc := eq_false hleaf
    simp only [hlc, ↓reduceIte] at hfin_cases ⊢
    rcases hfin_cases with ⟨hm_fin, hres_fin, h8, hmem_f⟩
    exact ⟨by omega, hres_step.trans hres_fin, h8, hmem_f⟩

private theorem defillStep_ps_spec {rt w itemBase nodeBase : ℕ} {t₀ cur : SHTree}
    {ctx : List ZipFrame} {s : Memory.State}
    (hinv : ZipInv rt w itemBase nodeBase t₀ (some cur) ctx s)
    (hinfo : DefillCurInfo rt itemBase nodeBase t₀ cur s)
    (hc_cond : cur.items.length < targetSize rt cur.rank ∧
      (cur.left.isSome ∨ cur.right.isSome)) :
    ∃ c sib s₃, DefillStepPSRes rt w itemBase nodeBase t₀ cur c sib s s₃ := by
  rcases hinv with ⟨h16, hmem, hn_lt, hi_lt, hdisj, _, _, _, _, _, _,
    _, _, _, _, hcur_mem, _, hval, _⟩
  rcases hinfo with ⟨hcur_sub, hcur_nd, hcur_items_sub, hcur_item_nd, hcur_root_lt,
    hcur_sz, hcur_tgt, hcur_l, hcur_r, hcur_l0_iff, hcur_r0_iff⟩
  have hcond_mem : s.mem (nodeBase + 12 * cur.rootId + 3) <
      s.mem (nodeBase + 12 * cur.rootId + 2) ∧
      (s.mem (nodeBase + 12 * cur.rootId + 6) ≠ 0 ∨
        s.mem (nodeBase + 12 * cur.rootId + 7) ≠ 0) := by
    rw [hcur_sz, hcur_tgt, hcur_l0_iff, hcur_r0_iff]; exact hc_cond
  rcases defillPickChild_spec h16 hmem hcur_mem hc_cond.2
      (fun id hid => hn_lt id (hcur_sub id hid)) hcur_l hcur_r with
    ⟨hv_pick, hm_pick, hfr_pick, hmem_pick, c, sib, hcsib, hres_pick, hs1_6, hs1_7, hc_le_sib⟩
  obtain ⟨s₁, hs₁_eq⟩ : ∃ s₁, s₁ = (Memory.spec 0).clientState s (defillPickChild ![nodeBase,
      cur.rootId, s.mem (nodeBase + 12 * cur.rootId + 6),
      s.mem (nodeBase + 12 * cur.rootId + 7)]) := ⟨_, rfl⟩
  rw [← hs₁_eq] at hfr_pick hmem_pick hs1_6 hs1_7
  have hwf₁ : Memory.WellFormed w s₁ := hs₁_eq ▸ wellFormed_clientState hmem hv_pick
  -- `cur` with `c` listed first: its node ids and items, split by subtree
  obtain ⟨hNent, hNnodes, hNrank, hNphi⟩ := SHTree.swap_child (rt := rt) hcsib
  set N := SHTree.node cur.rootId cur.rank cur.ckey cur.items (some c) sib
  have hNitems : N.allItems.Perm cur.allItems := hNent.map Prod.fst
  have hc_split : c.nodeIds =
      c.rootId :: (c.left.elim [] SHTree.nodeIds ++ c.right.elim [] SHTree.nodeIds) ∧
      c.allItems =
        c.items ++ (c.left.elim [] SHTree.allItems ++ c.right.elim [] SHTree.allItems) := by
    cases c
    simp [SHTree.allItems_node, SHTree.rootId, SHTree.items, SHTree.left, SHTree.right,
      List.append_assoc]
  have hN_nodes : N.nodeIds = cur.rootId :: c.rootId :: ((c.left.elim [] SHTree.nodeIds ++
      c.right.elim [] SHTree.nodeIds) ++ sib.elim [] SHTree.nodeIds) := by
    simp [N, hc_split.1]
  have hN_items : N.allItems = cur.items ++ (c.items ++ ((c.left.elim [] SHTree.allItems ++
      c.right.elim [] SHTree.allItems) ++ sib.elim [] SHTree.allItems)) := by
    simp [N, SHTree.allItems_node, hc_split.2]
  have hNnd := hNnodes.nodup_iff.mpr hcur_nd
  rw [hN_nodes, List.nodup_cons, List.mem_cons, not_or, List.nodup_cons] at hNnd
  obtain ⟨⟨hcur_ne_c, hcur_notin⟩, hc_notin, -⟩ := hNnd
  have hNid := (hNitems.map SHItem.id).nodup_iff.mpr hcur_item_nd
  rw [hN_items, List.map_append, List.map_append] at hNid
  obtain ⟨hcurI_nd, hcI, hcurI_disj⟩ := List.nodup_append.mp hNid
  obtain ⟨hcI_nd, -, -⟩ := List.nodup_append.mp hcI
  have hc_in_cur : c.rootId ∈ cur.nodeIds :=
    hNnodes.subset (by rw [hN_nodes]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hc_val : c.rank + 1 = cur.rank ∧ c.Valid rt cur.ckey := by
    rcases hcsib with ⟨hl, _⟩ | ⟨hr, _⟩
    · exact hval.2.2.2.2.2.1 c hl
    · exact hval.2.2.2.2.2.2 c hr
  have hsib_val : ∀ sc, sib = some sc → sc.rank + 1 = cur.rank ∧ sc.Valid rt c.ckey := by
    intro sc hsc
    have h : sc.rank + 1 = cur.rank ∧ sc.Valid rt cur.ckey := by
      rcases hcsib with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [hval.2.2.2.2.2.2 sc hsc, hval.2.2.2.2.2.1 sc hsc]
    exact ⟨h.1, h.2.replace_lb (hc_le_sib sc hsc)⟩
  have hc_mem : TreeMemRep rt itemBase nodeBase s.mem c := by
    rcases hcsib with ⟨hl, _⟩ | ⟨hr, _⟩
    · exact hcur_mem.left_mem c hl
    · exact hcur_mem.right_mem c hr
  have hcur₁_mem := defillStep_pick_rep hcur_sub hcur_nd hcur_items_sub hdisj hcur_mem hc_mem hcsib
    hmem_pick hs1_6 hs1_7
  have hc_item_mem_all : ∀ it ∈ c.items, it ∈ cur.allItems := fun it hit =>
    hNitems.subset (by rw [hN_items]; simp [hit])
  have hc_lt : nodeBase + 12 * c.rootId + 11 < s₁.frontier :=
    hfr_pick ▸ hn_lt c.rootId (hcur_sub c.rootId hc_in_cur)
  have hdisj₁ : ∀ id, id = cur.rootId ∨ id = c.rootId →
      ∀ it ∈ cur.items ++ c.items, ∀ j < 12, ∀ k < 3,
        nodeBase + 12 * id + j ≠ itemBase + 3 * it.id + k := by
    intro id hid it hit j hj k hk
    refine hdisj id ?_ it ?_ j hj k hk
    · rcases hid with rfl | rfl
      · exact hcur_sub cur.rootId cur.rootId_mem_nodeIds
      · exact hcur_sub c.rootId hc_in_cur
    · rcases List.mem_append.mp hit with h1 | h2
      · exact hcur_items_sub it (defill_cur_items_mem_allItems cur h1)
      · exact hcur_items_sub it (hc_item_mem_all it h2)
  have hsp := defillSplice_spec h16 hwf₁ hcur₁_mem (hcur₁_mem.left_mem c rfl) hc_val.2.items_ne
    hcur_ne_c hcurI_nd
    (fun x hx y hy => hcurI_disj _ (List.mem_map_of_mem hx) _
      (List.mem_append_left _ (List.mem_map_of_mem hy)))
    (hfr_pick.symm ▸ hcur_root_lt) hc_lt
    (fun it hit => hfr_pick ▸ hi_lt it (hcur_items_sub it (defill_cur_items_mem_allItems cur hit)))
    (fun it hit => hfr_pick ▸ hi_lt it (hcur_items_sub it (hc_item_mem_all it hit))) hcI_nd hdisj₁
  obtain ⟨s₂, hs₂_eq⟩ : ∃ s₂, s₂ = (Memory.spec 0).clientState s₁ (defillSplice ![itemBase,
      nodeBase, cur.rootId, c.rootId, cur.items.length]) := ⟨_, rfl⟩
  simp only [SHTree.rootId.eq_1, SHTree.items.eq_1] at hsp
  rcases hsp with ⟨hv_sp, hm_sp, hfr_sp, hmem_sp, hs2_0, hs2_3, hs2_45, hs2_c3, hs2_c4, hs2_c5⟩
  rw [← hs₂_eq] at hfr_sp hmem_sp hs2_0 hs2_3 hs2_45 hs2_c3 hs2_c4 hs2_c5
  have hwf₂ : Memory.WellFormed w s₂ := hs₂_eq ▸ wellFormed_clientState hwf₁ hv_sp
  -- the splice keeps the child links of `cur` and `c`
  have hs2_link : ∀ id, id = cur.rootId ∨ id = c.rootId → ∀ j, j = 6 ∨ j = 7 →
      s₂.mem (nodeBase + 12 * id + j) = s₁.mem (nodeBase + 12 * id + j) := fun id hid j hj =>
    hmem_sp _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun it hit => hdisj₁ id hid it (List.mem_append_left _ hit) j (by omega) 2 (by decide))
  rcases defillFinish_spec h16 hwf₂ hcur_ne_c
      ((hs2_link _ (.inr rfl) 6 (.inl rfl)).trans (hcur₁_mem.left_mem c rfl).left_eq)
      ((hs2_link _ (.inr rfl) 7 (.inr rfl)).trans (hcur₁_mem.left_mem c rfl).right_eq)
      ((hs2_link _ (.inl rfl) 7 (.inr rfl)).trans hs1_7)
      (by rw [hfr_sp, hfr_pick]; exact hcur_root_lt) (by rw [hfr_sp]; exact hc_lt)
      (hmem.fits_of_lt_frontier (Nat.lt_of_le_of_lt (by omega) hcur_root_lt)) with
    ⟨hv_fin, hfr_fin, hfin_cases⟩
  obtain ⟨s₃, hs₃_eq⟩ : ∃ s₃, s₃ = (Memory.spec 0).clientState s₂
      (defillFinish ![nodeBase, cur.rootId, c.rootId]) := ⟨_, rfl⟩
  rw [← hs₃_eq] at hfr_fin hfin_cases
  obtain ⟨hv_step, hcost_ge5, hs_step, hfin_cases'⟩ := defillStep_prog_post hcur_root_lt hcond_mem
    hcur_sz hv_pick hm_pick hres_pick hs₁_eq hv_sp hm_sp hs₂_eq hv_fin hs₃_eq hfin_cases
  -- the step writes `cur`'s fields 0 and 3–7, `c`'s fields 3–5 and 8, and the link field of
  -- `cur`'s items; every other cell keeps its value
  have hfin_keep : ∀ a, a ≠ nodeBase + 12 * cur.rootId + 6 → a ≠ nodeBase + 12 * cur.rootId + 7 →
      a ≠ nodeBase + 12 * c.rootId + 8 → s₃.mem a = s₂.mem a := by
    intro a h6 h7 h8
    split_ifs at hfin_cases
    · exact hfin_cases.2.2.2.2 a h6 h7
    · exact hfin_cases.2.2.2 a h8
  have hkeep : ∀ a, (a ≠ nodeBase + 12 * cur.rootId + 0 ∧ a ≠ nodeBase + 12 * cur.rootId + 3 ∧
      a ≠ nodeBase + 12 * cur.rootId + 4 ∧ a ≠ nodeBase + 12 * cur.rootId + 5 ∧
      a ≠ nodeBase + 12 * cur.rootId + 6 ∧ a ≠ nodeBase + 12 * cur.rootId + 7 ∧
      a ≠ nodeBase + 12 * c.rootId + 3 ∧ a ≠ nodeBase + 12 * c.rootId + 4 ∧
      a ≠ nodeBase + 12 * c.rootId + 5 ∧ a ≠ nodeBase + 12 * c.rootId + 8) →
      (∀ it ∈ cur.items, a ≠ itemBase + 3 * it.id + 2) → s₃.mem a = s.mem a := by
    rintro a ⟨h0, h3, h4, h5, h6, h7, hc3, hc4, hc5, hc8⟩ hit
    rw [hfin_keep a h6 h7 hc8, hmem_sp a h0 h3 h4 h5 hc3 hc4 hc5 hit, hmem_pick a h6 h7]
  have hcell : ∀ id, id = cur.rootId ∨ id = c.rootId → ∀ j < 12,
      (id = cur.rootId → j = 1 ∨ j = 2 ∨ 8 ≤ j) → (id = c.rootId → j ≤ 2 ∨ j = 6 ∨ j = 7) →
      s₃.mem (nodeBase + 12 * id + j) = s.mem (nodeBase + 12 * id + j) :=
    fun id hid j hj h₁ h₂ => hkeep _ (by omega)
      (fun it hit => hdisj₁ id hid it (List.mem_append_left _ hit) j hj 2 (by decide))
  have hkeep' : ∀ a, (∀ j < 9, a ≠ nodeBase + 12 * cur.rootId + j) →
      (∀ j < 9, a ≠ nodeBase + 12 * c.rootId + j) →
      (∀ it ∈ cur.items, a ≠ itemBase + 3 * it.id + 2) → s₃.mem a = s.mem a :=
    fun a h1 h2 => hkeep a ⟨h1 0 (by omega), h1 3 (by omega), h1 4 (by omega), h1 5 (by omega),
      h1 6 (by omega), h1 7 (by omega), h2 3 (by omega), h2 4 (by omega), h2 5 (by omega),
      h2 8 (by omega)⟩
  -- the other subtrees below `cur`: `sib` and `c`'s children
  have hrest : ∀ T, sib = some T ∨ c.left = some T ∨ c.right = some T →
      TreeMemRep rt itemBase nodeBase s₃.mem T := by
    intro T hT
    have hT_mem : TreeMemRep rt itemBase nodeBase s.mem T := by
      rcases hT with hT | hT | hT
      · rcases hcsib with ⟨-, rfl⟩ | ⟨-, rfl⟩
        exacts [hcur_mem.right_mem T hT, hcur_mem.left_mem T hT]
      · exact hc_mem.left_mem T hT
      · exact hc_mem.right_mem T hT
    have hT_nodes : ∀ nid ∈ T.nodeIds, nid ∈ (c.left.elim [] SHTree.nodeIds ++
        c.right.elim [] SHTree.nodeIds) ++ sib.elim [] SHTree.nodeIds := by
      intro nid hnid; rcases hT with hT | hT | hT <;> simp [hT, hnid]
    have hT_items : ∀ it ∈ T.allItems, it ∈ (c.left.elim [] SHTree.allItems ++
        c.right.elim [] SHTree.allItems) ++ sib.elim [] SHTree.allItems := by
      intro it hit; rcases hT with hT | hT | hT <;> simp [hT, hit]
    refine TreeMemRep.congr (fun nid hnid j hj => ?_) (fun it hit j hj => ?_) hT_mem
    · have hR := hT_nodes nid hnid
      have hne1 : nid ≠ cur.rootId := fun h => hcur_notin (h ▸ hR)
      have hne2 : nid ≠ c.rootId := fun h => hc_notin (h ▸ hR)
      have hin : nid ∈ cur.nodeIds := hNnodes.subset (by
        rw [hN_nodes]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR))
      refine (hkeep' _ (fun j' hj' => by omega) (fun j' hj' => by omega) fun it hit => ?_).symm
      exact hdisj nid (hcur_sub nid hin) it
        (hcur_items_sub it (defill_cur_items_mem_allItems cur hit)) j (by omega) 2 (by decide)
    · have hR := hT_items it hit
      have ht₀ : it ∈ t₀.allItems := hcur_items_sub it (hNitems.subset (by
        rw [hN_items]; exact List.mem_append_right _ (List.mem_append_right _ hR)))
      refine (hkeep' _ (fun j' hj' h => hdisj _ (hcur_sub _ cur.rootId_mem_nodeIds) it ht₀ j'
        (by omega) j hj h.symm) (fun j' hj' h => hdisj _ (hcur_sub _ hc_in_cur) it ht₀ j'
        (by omega) j hj h.symm) fun it' hit' h => ?_).symm
      have hid : it.id = it'.id := by omega
      exact hcurI_disj _ (List.mem_map_of_mem hit') _
        (List.mem_append_right _ (hid ▸ List.mem_map_of_mem hR)) rfl
  have hlist3 : ItemListRep itemBase s₃.mem (s₃.mem (nodeBase + 12 * cur.rootId + 4))
      (s₃.mem (nodeBase + 12 * cur.rootId + 5)) (cur.items ++ c.items) := by
    rw [hfin_keep _ (by omega) (by omega) (by omega), hfin_keep _ (by omega) (by omega) (by omega)]
    refine ItemListRep.congr (fun it hit k hk => (hfin_keep _ ?_ ?_ ?_).symm) hs2_45
    exacts [(hdisj₁ _ (.inl rfl) it hit 6 (by omega) k hk).symm,
      (hdisj₁ _ (.inl rfl) it hit 7 (by omega) k hk).symm,
      (hdisj₁ _ (.inr rfl) it hit 8 (by omega) k hk).symm]
  have hcur3 : ∀ l r : Option SHTree,
      s₃.mem (nodeBase + 12 * cur.rootId + 6) = l.elim 0 SHTree.rootId →
      s₃.mem (nodeBase + 12 * cur.rootId + 7) = r.elim 0 SHTree.rootId →
      (∀ T, l = some T → TreeMemRep rt itemBase nodeBase s₃.mem T) →
      (∀ T, r = some T → TreeMemRep rt itemBase nodeBase s₃.mem T) →
      TreeMemRep rt itemBase nodeBase s₃.mem
        (.node cur.rootId cur.rank c.ckey (cur.items ++ c.items) l r) :=
    fun l r h6 h7 hl hr => .node hcur_mem.rootId_ne
      ((hfin_keep _ (by omega) (by omega) (by omega)).trans hs2_0)
      ((hcell _ (.inl rfl) 1 (by omega) (by omega) (by omega)).trans hcur_mem.rank_eq)
      ((hcell _ (.inl rfl) 2 (by omega) (by omega) (by omega)).trans hcur_mem.target_eq)
      ((hfin_keep _ (by omega) (by omega) (by omega)).trans hs2_3) hlist3 h6 h7 hl hr
  have hc3 : TreeMemRep rt itemBase nodeBase s₃.mem
      (.node c.rootId c.rank c.ckey [] c.left c.right) :=
    .node hc_mem.rootId_ne
      ((hcell _ (.inr rfl) 0 (by omega) (by omega) (by omega)).trans hc_mem.ckey_eq)
      ((hcell _ (.inr rfl) 1 (by omega) (by omega) (by omega)).trans hc_mem.rank_eq)
      ((hcell _ (.inr rfl) 2 (by omega) (by omega) (by omega)).trans hc_mem.target_eq)
      ((hfin_keep _ (by omega) (by omega) (by omega)).trans hs2_c3)
      ⟨(hfin_keep _ (by omega) (by omega) (by omega)).trans hs2_c4,
        (hfin_keep _ (by omega) (by omega) (by omega)).trans hs2_c5⟩
      ((hcell _ (.inr rfl) 6 (by omega) (by omega) (by omega)).trans hc_mem.left_eq)
      ((hcell _ (.inr rfl) 7 (by omega) (by omega) (by omega)).trans hc_mem.right_eq)
      (fun T hT => hrest T (.inr (.inl hT))) (fun T hT => hrest T (.inr (.inr hT)))
  have hleaf_iff : (c.left.elim 0 SHTree.rootId = 0 ∧ c.right.elim 0 SHTree.rootId = 0) ↔
      ¬ (c.left.isSome ∨ c.right.isSome) := by
    have h0 : ∀ o : Option SHTree, (∀ T, o = some T → T.rootId ≠ 0) →
        (o.elim 0 SHTree.rootId = 0 ↔ o.isSome = false)
      | none, _ => by simp
      | some T, h => by simp [h T rfl]
    rw [h0 _ fun T hT => (hc_mem.left_mem T hT).rootId_ne,
      h0 _ fun T hT => (hc_mem.right_mem T hT).rootId_ne]
    simp
  have hcap_sum : (cur.items ++ c.items).length ≤ sizeCap rt cur.rank := by
    have h1 : 1 ≤ cur.rank := by rw [← hc_val.1]; omega
    have hrc : cur.rank = c.rank + 1 := hc_val.1.symm
    have hc_cap := hc_val.2.cap
    rw [hrc, sizeCap, List.length_append]
    have hlt : cur.items.length < targetSize rt (c.rank + 1) := by rw [← hrc]; exact hc_cond.1
    omega
  have hk8_cur' : cur.rank ≤ rt → ∀ it ∈ cur.items ++ c.items, it.origKey = c.ckey := by
    intro h8 it hit
    have hcur_nil : cur.items = [] := by
      have hts : targetSize rt cur.rank = 1 := targetSize_le_threshold h8
      have := hc_cond.1
      rw [hts] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [hcur_nil, List.nil_append] at hit
    exact hc_val.2.rank_le_threshold (by omega) it hit
  have hle_cur' : ∀ it ∈ cur.items ++ c.items, it.origKey ≤ c.ckey := by
    intro it hit
    rcases List.mem_append.mp hit with h1 | h2
    · exact Nat.le_trans (hval.2.2.1 it h1) hc_val.2.lb_le
    · exact hc_val.2.origKey_le it h2
  refine ⟨c, sib, s₃, hc_val, hsib_val, hNent, hNnodes, hNrank, hNitems, hNphi, hcap_sum, hk8_cur',
    hle_cur', hv_step, hcost_ge5, hs_step, hs₃_eq ▸ wellFormed_clientState hwf₂ hv_fin,
    hfr_fin.trans (hfr_sp.trans hfr_pick), fun a ha => ?_,
    hcell _ (.inl rfl) 8 (by omega) (by omega) (by omega), fun hlf => ?_, fun hnl => ?_⟩
  · by_contra hno
    simp only [not_or, not_exists, not_and] at hno
    exact ha (hkeep' a (fun j hj h => hno.1 _ cur.rootId_mem_nodeIds j hj h)
      (fun j hj h => hno.1 _ hc_in_cur j hj h) hno.2)
  · rw [ite_eq_left (hleaf_iff.mpr hlf)] at hfin_cases hfin_cases'
    obtain ⟨-, -, h6, h7, -⟩ := hfin_cases
    obtain ⟨hm, hres, -⟩ := hfin_cases'
    exact ⟨hm, hres, (hfin_keep _ (by omega) (by omega) (by omega)).trans hs2_c4,
      hcur3 sib none h6 h7 (fun T hT => hrest T (.inl hT)) fun _ h => by cases h⟩
  · rw [ite_eq_right (fun h => hleaf_iff.mp h hnl)] at hfin_cases hfin_cases'
    obtain ⟨-, -, h8, hfin⟩ := hfin_cases
    obtain ⟨hm, hres, -⟩ := hfin_cases'
    refine ⟨hm, hres, h8, hcur3 _ sib ?_ ?_ (fun T hT => by cases hT; exact hc3)
      fun T hT => hrest T (.inl hT)⟩
    · exact (hfin _ (by omega)).trans ((hs2_link _ (.inl rfl) 6 (.inl rfl)).trans hs1_6)
    · exact (hfin _ (by omega)).trans ((hs2_link _ (.inl rfl) 7 (.inr rfl)).trans hs1_7)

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
      have hit_in_cur : it'.id ∈ List.map (SHItem.id ∘ Prod.fst) cur.allEntries := by
        rw [List.mem_map]
        exact ⟨(it', cur.ckey), by
          cases cur; dsimp only [SHTree.items, SHTree.ckey] at hit' ⊢
          simp [SHTree.allEntries_node, hit'], rfl⟩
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
    (hinv : ZipInv rt w itemBase nodeBase t₀ (some cur) ctx s)
    (hinfo : DefillCurInfo rt itemBase nodeBase t₀ cur s)
    (hps : DefillStepPSRes rt w itemBase nodeBase t₀ cur c sib s s₃)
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
  rcases hinv with ⟨h16, -, hn_lt, hi_lt, hdisj, hrootId, hrank, hnd, hsub, hdead, hid_nd,
    hcrk₀, hperm, hck_mono, hroot_ck, -, lb, hval, hframes⟩
  have hNp := zipRebuild_nodeIds_perm X ctx
  have hNp₀ := zipRebuild_nodeIds_perm cur ctx
  have hEp := zipRebuild_allEntries_perm X ctx
  have hEp₀ := zipRebuild_allEntries_perm cur ctx
  have hsubp : (zipRebuild X ctx).nodeIds.Subperm (zipRebuild cur ctx).nodeIds :=
    hNp.subperm.trans (((List.subperm_append_right _).mpr hnodes).trans hNp₀.symm.subperm)
  have hitems' : (zipRebuild X ctx).allItems.Perm t₀.allItems := by
    refine ((hEp.map Prod.fst).trans ?_).trans ((hEp₀.map Prod.fst).symm.trans hperm)
    simp only [List.map_append]
    exact hitems.append_right _
  obtain ⟨lb', hval', hframes'⟩ := hzip lb hval.2.1
    (defill_zipFrames_step hinfo.sub hinfo.items_sub hnd hsub hid_nd hperm hdisj hps.frame
      (by rw [hid, hps.cur8]) hid.symm hrk.symm hframes)
  unfold DefillStepPost
  dsimp only
  rw [hps.s_step]
  refine ⟨hps.v_step, some cur'', ctx'', hres, hps.fr, fun a ha => ?_, hps.cost_ge5, ?_, ?_⟩
  · rcases hps.frame a ha with ⟨id, hid', j, hj, rfl⟩ | ⟨it, hit, rfl⟩
    · exact Or.inl ⟨id, hinfo.sub id hid', j, hj, rfl⟩
    · exact Or.inr ⟨it, hinfo.items_sub it (defill_cur_items_mem_allItems cur hit), rfl⟩
  · refine ⟨h16, hps.wf3, fun id hid' => hps.fr ▸ hn_lt id hid',
      fun it hit => hps.fr ▸ hi_lt it hit, hdisj, ?_⟩
    dsimp only
    rw [hwhole]
    obtain ⟨_, hsp₁, hsp₂⟩ := hsubp
    refine ⟨?_, ?_, hsp₁.nodup_iff.mp (hnd.sublist hsp₂),
      fun id h => hsub id (hsp₂.subset (hsp₁.mem_iff.mpr h)), ?_,
      ((hitems'.trans hperm.symm).map SHItem.id).nodup_iff.mpr hid_nd, fun k => ?_, hitems', ?_,
      fun hne => (hroot_ck hne).trans (zipRebuild_ckey_le ctx hck), hmem'', lb', hval', hframes'⟩
    · rw [zipRebuild_rootId, hid, ← zipRebuild_rootId]; exact hrootId
    · rw [zipRebuild_rank_congr ctx hrk]; exact hrank
    · intro id hid₀ hnot
      by_cases hold : id ∈ (zipRebuild cur ctx).nodeIds
      · have h := hNp₀.mem_iff.mp hold
        rw [hNp.mem_iff] at hnot
        simp only [List.mem_append, not_or] at h hnot
        exact hdrop id (h.resolve_right hnot.2) hnot.1
      · refine (?_ : s₃.mem _ = s.mem _).trans (hdead id hid₀ hold)
        by_contra hne
        rcases hps.frame _ hne with ⟨id', hid', j, hj, ha⟩ | ⟨it, hit, ha⟩
        · obtain rfl : id = id' := by omega
          exact hold (zipRebuild_nodeIds_sub cur ctx _ hid')
        · exact hdisj id hid₀ it (hinfo.items_sub it (defill_cur_items_mem_allItems cur hit))
            4 (by decide) 2 (by decide) ha
    · have h₀ := hcrk₀ k
      rw [zipRebuild_countRank] at h₀ ⊢
      have := hcrk k
      omega
    · intro p hp
      rcases List.mem_append.mp (hEp.mem_iff.mp hp) with hX | hF
      · rcases hent p hX with h | ⟨hit, hle⟩
        · exact hck_mono p (hEp₀.mem_iff.mpr (List.mem_append_left _ h))
        · obtain ⟨c₀, hc₀, hle₀⟩ := hck_mono (p.1, cur.ckey)
            (hEp₀.mem_iff.mpr (List.mem_append_left _ (defill_cur_items_mem_allEntries cur hit)))
          exact ⟨c₀, hc₀, hle₀.trans hle⟩
      · exact hck_mono p (hEp₀.mem_iff.mpr (List.mem_append_right _ hF))
  · dsimp only [zipPhi]
    rw [hwhole, zipRebuild_phi rt X ctx, zipRebuild_phi rt cur ctx]
    linarith

private theorem defillStep_leaf_spec {rt w itemBase nodeBase : ℕ} {t₀ cur c : SHTree}
    {sib : Option SHTree} {ctx : List ZipFrame} {s s₃ : Memory.State}
    (hinv : ZipInv rt w itemBase nodeBase t₀ (some cur) ctx s)
    (hinfo : DefillCurInfo rt itemBase nodeBase t₀ cur s)
    (hps : DefillStepPSRes rt w itemBase nodeBase t₀ cur c sib s s₃)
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
  refine defillStep_post_of_replace (X := X) hinv hinfo hps rfl hres rfl rfl hps.c_val.2.lb_le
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
    (hinv : ZipInv rt w itemBase nodeBase t₀ (some cur) ctx s)
    (hinfo : DefillCurInfo rt itemBase nodeBase t₀ cur s)
    (hps : DefillStepPSRes rt w itemBase nodeBase t₀ cur c sib s s₃)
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
    hinfo hps rfl hres rfl rfl hps.c_val.2.lb_le (hX_nodes ▸ hps.swap_nodeIds.subperm)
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
    (hinv : ZipInv rt w itemBase nodeBase t₀ (some cur) ctx s)
    (hinfo : DefillCurInfo rt itemBase nodeBase t₀ cur s)
    (hc_cond : ¬ (cur.items.length < targetSize rt cur.rank ∧
      (cur.left.isSome ∨ cur.right.isSome))) :
    DefillStepPost rt w itemBase nodeBase t₀ cur ctx s := by
  rcases hinv with ⟨h16, hmem, hn_lt, hi_lt, hdisj, hrootId, hrank, hnd, hsub, hdead, hid_nd,
    hcrk, hperm, hck_mono, hroot_ck, hcur_mem, _, hval, hframes⟩
  rcases hinfo with ⟨_, _, _, _, hcur_root_lt,
    hcur_sz, hcur_tgt, hcur_l, hcur_r, hcur_l0_iff, hcur_r0_iff⟩
  have hcond_mem : ¬ (s.mem (nodeBase + 12 * cur.rootId + 3) <
      s.mem (nodeBase + 12 * cur.rootId + 2) ∧
      (s.mem (nodeBase + 12 * cur.rootId + 6) ≠ 0 ∨
        s.mem (nodeBase + 12 * cur.rootId + 7) ≠ 0)) := by
    rw [hcur_sz, hcur_tgt, hcur_l0_iff, hcur_r0_iff]; exact hc_cond
  have hcond_f := eq_false hcond_mem
  have hcur_valid_full := ZipCurValid.toValid (rt := rt) hval
    (zipCurValid_items_ne_empty_of_not_cond hval hc_cond).1
    (zipCurValid_items_ne_empty_of_not_cond hval hc_cond).2
  obtain ⟨hv_step, -, -, hres_eq, hs_eq⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w s (defillStep ![itemBase, nodeBase, cur.rootId]) 5 Set.univ
        fun r t => r = s.mem (nodeBase + 12 * cur.rootId + 8) ∧ t = s by
    unfold defillStep
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine .read_bind (by omega) (.read_bind (by omega) (.read_bind (by omega) (.read_bind
      (by omega) ?_)))
    simp only [hcond_f, ↓reduceIte]
    framed_triple)
  have hcost_eq : memoryCost (defillStep ![itemBase, nodeBase, cur.rootId]) s = 5 := by
    dsimp only [defillStep]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    repeat (rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read])
    simp only [hcond_f, ↓reduceIte, memoryCost_read]
  cases ctx with
  | nil =>
    rcases hframes with ⟨h8, rfl⟩
    refine ⟨hv_step, none, [], ?_, ?_, fun a hne => ?_, by omega, ?_⟩
    · simp only [Option.elim_none]; rw [hres_eq, h8]
    · rw [hs_eq]
    · rw [hs_eq] at hne; exact absurd rfl hne
    · rw [hs_eq]
      -- the final tree is `cur` itself, described the same way in both conjuncts
      refine ⟨⟨h16, hmem, hn_lt, hi_lt, hdisj, rfl, cur, ?done⟩, ?_, rfl, ?done⟩
      case done =>
        exact ⟨hrootId, hrank, hcur_valid_full,
          (zipCurValid_items_ne_empty_of_not_cond hval hc_cond).2, hroot_ck, hnd, hsub, hdead,
          hcrk, hperm, hck_mono, hcur_mem, h8⟩
      unfold zipPhi
      simp only [hcost_eq, zipRebuild, List.length_nil, Nat.cast_zero, mul_zero, add_zero]
      push_cast
      linarith
  | cons f rest =>
    rcases hframes with ⟨h8, hf_ne, hf_cap, hf_le, hf_k8, hf_rk, hf_sib, hf_rep, rfl, lb',
      hlb', hrest⟩
    refine ⟨hv_step, some (zipPlug f cur), rest, ?_, ?_, fun a hne => ?_, by omega, ?_⟩
    · simp only [Option.elim_some, zipPlug]; rw [hres_eq, h8]; rfl
    · rw [hs_eq]
    · rw [hs_eq] at hne; exact absurd rfl hne
    · rw [hs_eq]
      refine ⟨⟨h16, hmem, hn_lt, hi_lt, hdisj, hrootId, hrank, hnd, hsub, hdead, hid_nd, hcrk,
        hperm, hck_mono, hroot_ck, ?_, ?_⟩, ?_⟩
      · exact .node hf_rep.1 hf_rep.2.1 hf_rep.2.2.1 hf_rep.2.2.2.1 hf_rep.2.2.2.2.1
          hf_rep.2.2.2.2.2.1 hf_rep.2.2.2.2.2.2.1 hf_rep.2.2.2.2.2.2.2.1
          (fun _ hc => by cases hc; exact hcur_mem) hf_rep.2.2.2.2.2.2.2.2
      · refine ⟨lb', ⟨hf_cap, hlb', hf_le, hf_k8, fun hn => absurd hn hf_ne,
          fun _ hc => by cases hc; exact ⟨hf_rk, hcur_valid_full⟩, hf_sib⟩, hrest⟩
      · unfold zipPhi
        simp only [hcost_eq, zipRebuild, List.length_cons]
        push_cast
        linarith

private theorem defillStep_spec {rt w itemBase nodeBase : ℕ} {t₀ cur : SHTree}
    {ctx : List ZipFrame} {s : Memory.State}
    (hinv : ZipInv rt w itemBase nodeBase t₀ (some cur) ctx s) :
    let d : Fin 3 → ℕ := ![itemBase, nodeBase, cur.rootId]
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (defillStep d)) ∧
    ∃ (cur?' : Option SHTree) (ctx' : List ZipFrame),
      let res := (Memory.spec 0).clientResult s (defillStep d)
      let s' := (Memory.spec 0).clientState s (defillStep d)
      res = cur?'.elim 0 SHTree.rootId ∧
      s'.frontier = s.frontier ∧
      (∀ a, s'.mem a ≠ s.mem a →
        (∃ id ∈ t₀.nodeIds, ∃ j < 9, a = nodeBase + 12 * id + j) ∨
        (∃ it ∈ t₀.allItems, a = itemBase + 3 * it.id + 2)) ∧
      5 ≤ memoryCost (defillStep d) s ∧
      match cur?' with
      | none =>
          ZipInv rt w itemBase nodeBase t₀ none [] s' ∧
          (memoryCost (defillStep d) s : ℚ) + cur.phi rt ≤ zipPhi rt (some cur) ctx ∧
          ctx = [] ∧
          cur.rootId = t₀.rootId ∧ cur.rank = t₀.rank ∧ cur.Valid rt 0 ∧
          (cur.left.isSome ∨ cur.right.isSome → targetSize rt cur.rank ≤ cur.items.length) ∧
          (t₀.items ≠ [] → t₀.ckey ≤ cur.ckey) ∧
          cur.nodeIds.Nodup ∧ (∀ id ∈ cur.nodeIds, id ∈ t₀.nodeIds) ∧
          (∀ id ∈ t₀.nodeIds, id ∉ cur.nodeIds → s'.mem (nodeBase + 12 * id + 4) = 0) ∧
          (∀ k, cur.countRank k ≤ t₀.countRank k) ∧
          cur.allItems.Perm t₀.allItems ∧
          (∀ p ∈ cur.allEntries, ∃ c₀, (p.1, c₀) ∈ t₀.allEntries ∧ c₀ ≤ p.2) ∧
          TreeMemRep rt itemBase nodeBase s'.mem cur ∧
          s'.mem (nodeBase + 12 * cur.rootId + 8) = 0
      | some cur' =>
          ZipInv rt w itemBase nodeBase t₀ (some cur') ctx' s' ∧
          (memoryCost (defillStep d) s : ℚ) + zipPhi rt (some cur') ctx' ≤
            zipPhi rt (some cur) ctx := by
  change DefillStepPost rt w itemBase nodeBase t₀ cur ctx s
  have hinfo := defillCurInfo_of_zipInv hinv
  by_cases hc_cond : cur.items.length < targetSize rt cur.rank ∧
      (cur.left.isSome ∨ cur.right.isSome)
  · rcases defillStep_ps_spec hinv hinfo hc_cond with ⟨c, sib, s₃, hps⟩
    by_cases hnl : c.left.isSome ∨ c.right.isSome
    · exact defillStep_descend_spec hinv hinfo hps hnl
    · exact defillStep_leaf_spec hinv hinfo hps hnl
  · exact defillStep_ascend_spec hinv hinfo hc_cond


private theorem defill_while_spec {rt w itemBase nodeBase : ℕ} {t₀ : SHTree}
    (fuel : ℕ) {cur : SHTree} {ctx : List ZipFrame} {s : Memory.State}
    (hinv : ZipInv rt w itemBase nodeBase t₀ (some cur) ctx s)
    (hfuel : ⌊zipPhi rt (some cur) ctx / 5⌋₊ ≤ fuel)
    (hf_fit : Fits w fuel) :
    let prog := boundedWhile (fun (_ : Unit) (x : ℕ) => x ≠ 0)
      (fun x => defillStep ![itemBase, nodeBase, x.2]) () fuel cur.rootId
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    whileSafe (fun (_ : Unit) (x : ℕ) => x ≠ 0)
      (fun x => defillStep ![itemBase, nodeBase, x.2]) (fun w _ _ => Fits w 16)
      w () fuel cur.rootId s ∧
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (∀ a, s'.mem a ≠ s.mem a →
      (∃ id ∈ t₀.nodeIds, ∃ j < 9, a = nodeBase + 12 * id + j) ∨
      (∃ it ∈ t₀.allItems, a = itemBase + 3 * it.id + 2)) ∧
    ∃ t',
      t'.rootId = t₀.rootId ∧
      t'.rank = t₀.rank ∧
      t'.Valid rt 0 ∧
      (t'.left.isSome ∨ t'.right.isSome → targetSize rt t'.rank ≤ t'.items.length) ∧
      (t₀.items ≠ [] → t₀.ckey ≤ t'.ckey) ∧
      t'.nodeIds.Nodup ∧
      (∀ id ∈ t'.nodeIds, id ∈ t₀.nodeIds) ∧
      (∀ id ∈ t₀.nodeIds, id ∉ t'.nodeIds → s'.mem (nodeBase + 12 * id + 4) = 0) ∧
      (∀ k, t'.countRank k ≤ t₀.countRank k) ∧
      t'.allItems.Perm t₀.allItems ∧
      (∀ p ∈ t'.allEntries, ∃ c₀, (p.1, c₀) ∈ t₀.allEntries ∧ c₀ ≤ p.2) ∧
      TreeMemRep rt itemBase nodeBase s'.mem t' ∧
      s'.mem (nodeBase + 12 * t'.rootId + 8) = 0 ∧
      (memoryCost prog s : ℚ) + t'.phi rt ≤ zipPhi rt (some cur) ctx := by
  induction fuel generalizing cur ctx s with
  | zero =>
    have hphi : 5 ≤ zipPhi rt (some cur) ctx := by
      unfold zipPhi
      have := (zipRebuild cur ctx).phi_nonneg rt
      have : (0 : ℚ) ≤ (ctx.length : ℚ) := Nat.cast_nonneg _
      linarith
    have h1 : (1 : ℚ) ≤ zipPhi rt (some cur) ctx / 5 := by linarith
    have hfl : 1 ≤ ⌊zipPhi rt (some cur) ctx / 5⌋₊ := Nat.le_floor h1
    omega
  | succ fuel' ih =>
    have h16 : Fits w 16 := hinv.1
    have hcur_ne : cur.rootId ≠ 0 := by
      rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcm, _, _, _⟩
      exact hcm.rootId_ne
    have hstep := defillStep_spec hinv
    rcases hstep with ⟨hv_step, cur?', ctx', hres, hfr₁, hframe₁, hm_ge5, hmatch⟩
    set s₁ := (Memory.spec 0).clientState s (defillStep ![itemBase, nodeBase, cur.rootId])
    cases cur?' with
    | none =>
      rcases hmatch with ⟨_, hphi_le, rfl, hrootId, hrank, hval, hpop, hck, hnd, hsub, hdead,
        hcrk, hperm, hck_mono, hmem_rep, h8⟩
      simp only [Option.elim_none] at hres
      have hbw : boundedWhile (fun (_ : Unit) (x : ℕ) => x ≠ 0)
          (fun x => defillStep ![itemBase, nodeBase, x.2]) () (fuel' + 1) cur.rootId =
          (do let a' ← defillStep ![itemBase, nodeBase, cur.rootId]
              boundedWhile (fun (_ : Unit) (x : ℕ) => x ≠ 0)
                (fun x => defillStep ![itemBase, nodeBase, x.2]) () fuel' a') := by
        simp [boundedWhile, hcur_ne]
      have hbw_nil : ∀ m, boundedWhile (fun (_ : Unit) (x : ℕ) => x ≠ 0)
          (fun x => defillStep ![itemBase, nodeBase, x.2]) () m 0 = pure 0 := fun m =>
        boundedWhile_of_not _ _ _ _ _ (by simp)
      have hs_prog : (Memory.spec 0).clientState s
          (boundedWhile (fun (_ : Unit) (x : ℕ) => x ≠ 0)
            (fun x => defillStep ![itemBase, nodeBase, x.2]) () (fuel' + 1) cur.rootId) = s₁ := by
        rw [hbw, StateTransitionSpec.clientState_bind, hres, hbw_nil]
        rfl
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, cur, hrootId, hrank, hval, hpop, hck, hnd, hsub, ?_,
        hcrk, hperm, hck_mono, ?_, ?_, ?_⟩
      · rw [hbw]
        refine validHistory_bind_step hv_step ?_
        rw [hres, hbw_nil]
        exact validHistory_pure w _ _
      · exact whileSafe_succ_pos hcur_ne h16 (by rw [hres]; exact whileSafe_of_not (by simp))
      · rw [hs_prog]; exact hfr₁
      · intro a ha; rw [hs_prog] at ha; exact hframe₁ a ha
      · intro id hid hnot; rw [hs_prog]; exact hdead id hid hnot
      · rw [hs_prog]; exact hmem_rep
      · rw [hs_prog]; exact h8
      · rw [hbw, memoryCost_bind', hres, hbw_nil, memoryCost_pure, add_zero]
        exact hphi_le
    | some cur' =>
      rcases hmatch with ⟨hinv', hphi_step⟩
      simp only [Option.elim_some] at hres
      have hdrop : zipPhi rt (some cur') ctx' / 5 + 1 ≤ zipPhi rt (some cur) ctx / 5 := by
        have hm_q : (5 : ℚ) ≤
            (memoryCost (defillStep ![itemBase, nodeBase, cur.rootId]) s : ℚ) := by
          exact_mod_cast hm_ge5
        linarith
      have hfl' : ⌊zipPhi rt (some cur') ctx' / 5⌋₊ ≤ fuel' := by
        have hfl_le : (⌊zipPhi rt (some cur') ctx' / 5⌋₊ : ℚ) ≤ zipPhi rt (some cur') ctx' / 5 :=
          Nat.floor_le (div_nonneg (zipPhi_nonneg rt (some cur') ctx') (by decide))
        have hle_fl : ⌊zipPhi rt (some cur') ctx' / 5⌋₊ + 1 ≤ ⌊zipPhi rt (some cur) ctx / 5⌋₊ := by
          apply Nat.le_floor
          push_cast
          linarith
        omega
      have hih := ih hinv' hfl' (hf_fit.of_le (by omega))
      rcases hih with ⟨hv_ih, hsafe_ih, hfr_ih, hframe_ih, t', hrootId, hrank, hval, hpop, hck,
        hnd, hsub, hdead, hcrk, hperm, hck_mono, hmem_rep, h8, hphi_ih⟩
      have hbw : boundedWhile (fun (_ : Unit) (x : ℕ) => x ≠ 0)
          (fun x => defillStep ![itemBase, nodeBase, x.2]) () (fuel' + 1) cur.rootId =
          (do let a' ← defillStep ![itemBase, nodeBase, cur.rootId]
              boundedWhile (fun (_ : Unit) (x : ℕ) => x ≠ 0)
                (fun x => defillStep ![itemBase, nodeBase, x.2]) () fuel' a') := by
        simp [boundedWhile, hcur_ne]
      have hs_prog : (Memory.spec 0).clientState s
          (boundedWhile (fun (_ : Unit) (x : ℕ) => x ≠ 0)
            (fun x => defillStep ![itemBase, nodeBase, x.2]) () (fuel' + 1) cur.rootId) =
          (Memory.spec 0).clientState s₁
            (boundedWhile (fun (_ : Unit) (x : ℕ) => x ≠ 0)
              (fun x => defillStep ![itemBase, nodeBase, x.2]) () fuel' cur'.rootId) := by
        rw [hbw, StateTransitionSpec.clientState_bind, hres]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, t', hrootId, hrank, hval, hpop, hck, hnd, hsub, ?_,
        hcrk, hperm, hck_mono, ?_, ?_, ?_⟩
      · rw [hbw]
        refine validHistory_bind_step hv_step ?_
        rw [hres]
        exact hv_ih
      · exact whileSafe_succ_pos hcur_ne h16 (by rw [hres]; exact hsafe_ih)
      · rw [hs_prog]; exact hfr_ih.trans hfr₁
      · intro a ha
        rw [hs_prog] at ha
        by_cases h1 : s₁.mem a = s.mem a
        · rw [← h1] at ha
          exact hframe_ih a ha
        · exact hframe₁ a h1
      · intro id hid hnot; rw [hs_prog]; exact hdead id hid hnot
      · rw [hs_prog]; exact hmem_rep
      · rw [hs_prog]; exact h8
      · rw [hbw, memoryCost_bind', hres]
        push_cast
        linarith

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
  have hroot_lt : nodeBase + 12 * t₀.rootId + 11 < s.frontier :=
    hn_lt t₀.rootId t₀.rootId_mem_nodeIds
  have h0_fit : Fits w 0 := h16.of_le (by omega)
  set s₁ : Memory.State := ⟨Function.update s.mem (nodeBase + 12 * t₀.rootId + 8) 0, s.frontier⟩
  have hwf₁ : Memory.WellFormed w s₁ :=
    hmem.step (o := .write (nodeBase + 12 * t₀.rootId + 8) 0) ⟨by omega, h0_fit⟩
  have hmem₁ : TreeMemRep rt itemBase nodeBase s₁.mem t₀ := by
    refine TreeMemRep.congr (fun id hid j hj => ?_) (fun it hit j hj => ?_) hmem₀
    · dsimp only [s₁]; exact (Function.update_of_ne (by omega) _ _).symm
    · dsimp only [s₁]
      exact (Function.update_of_ne
        ((hdisj t₀.rootId t₀.rootId_mem_nodeIds it hit 8 (by decide) j hj).symm) _ _).symm
  have hinv₁ : ZipInv rt w itemBase nodeBase t₀ (some t₀) [] s₁ := by
    refine ⟨h16, hwf₁, fun id hid => hn_lt id hid, fun it hit => hi_lt it hit, hdisj,
      rfl, rfl, hnd₀, fun _ h => h, fun _ _ h => absurd ‹_› h, hid₀, fun _ => le_rfl,
      .refl _, fun p hp => ⟨p.2, hp, le_rfl⟩, fun _ => le_rfl, hmem₁, 0, hval₀, ?_, rfl⟩
    simp [s₁]
  have hfl : ⌊zipPhi rt (some t₀) [] / 5⌋₊ ≤ fuel := by
    apply Nat.floor_le_of_le
    unfold zipPhi
    simp only [zipRebuild, List.length_nil, Nat.cast_zero, mul_zero, add_zero]
    linarith
  have hbw := defill_while_spec fuel hinv₁ hfl hf_fit
  rcases hbw with ⟨hv_bw, hsafe_bw, hfr_bw, hframe_bw, t', hrootId, hrank, hval, hpop, hck,
    hnd', hsub', hdead', hcrk', hperm', hck_mono, hmem_rep', _, hphi_bw⟩
  have hs_defill : (Memory.spec 0).clientState s (defill ![itemBase, nodeBase, t₀.rootId, fuel]) =
      (Memory.spec 0).clientState s₁ (boundedWhile (fun (_ : Unit) (x : ℕ) => x ≠ 0)
        (fun x => defillStep ![itemBase, nodeBase, x.2]) () fuel t₀.rootId) := by
    dsimp only [defill]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [clientState_bind_write, StateTransitionSpec.clientState_bind]
    rfl
  have hm_defill : memoryCost (defill ![itemBase, nodeBase, t₀.rootId, fuel]) s =
      1 + memoryCost (boundedWhile (fun (_ : Unit) (x : ℕ) => x ≠ 0)
        (fun x => defillStep ![itemBase, nodeBase, x.2]) () fuel t₀.rootId) s₁ := by
    dsimp only [defill]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
      memoryCost_pure, add_zero]
  dsimp only
  refine ⟨?_, ⟨h16, hsafe_bw⟩, ?_, ?_, t', hrootId, hrank, hval, ?_, hck, hnd', hsub', ?_,
    hcrk', hperm', hck_mono, ?_, ?_⟩
  · dsimp only [defill]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact validHistory_write_bind (by omega) h0_fit (validHistory_bind_step hv_bw
      (validHistory_pure w _ _))
  · rw [hs_defill]; exact hfr_bw
  · intro a ha
    rw [hs_defill] at ha
    by_cases heq : a = nodeBase + 12 * t₀.rootId + 8
    · exact Or.inl ⟨t₀.rootId, t₀.rootId_mem_nodeIds, 8, by decide, heq⟩
    · by_cases h1 : ((Memory.spec 0).clientState s₁
          (boundedWhile (fun (_ : Unit) (x : ℕ) => x ≠ 0)
            (fun x => defillStep ![itemBase, nodeBase, x.2]) () fuel t₀.rootId)).mem a = s₁.mem a
      · have hs1_eq : s₁.mem a = s.mem a := Function.update_of_ne heq _ _
        exact absurd (h1.trans hs1_eq) ha
      · exact hframe_bw a h1
  · unfold popDeficit
    split_ifs with hch
    · have := hpop hch
      simp [Nat.min_eq_right this]
    · rfl
  · intro id hid hnot; rw [hs_defill]; exact hdead' id hid hnot
  · rw [hs_defill]; exact hmem_rep'
  · rw [hm_defill]
    unfold zipPhi at hphi_bw
    simp only [zipRebuild, List.length_nil, Nat.cast_zero, mul_zero, add_zero] at hphi_bw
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
