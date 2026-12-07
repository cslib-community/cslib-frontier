/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Defill
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.While
public import CslibFrontier.Computability.WordRAM.Realization.Loop
-- `import all` reads `Program`'s `shInsertInit`/`combine*`/`shInsertRaw`/`shInsertLinkRoot`
-- (and `shInsert` body), plus `Model`'s `InPoolRaw` and `suffixMinTree_spec` lemmas,
-- and `Defill`'s private `defill_forest_spec`.
import all CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Program
import all CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Model
import all CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Defill
import CslibFrontier.Foundations.Data.Nat.HalvingRecurrence
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.DataStructure.Memory.Frame
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Insertion Specification for Word-RAM Soft Heaps

Proves `shInsert_spec`: inserting `(val, origKey)` into a valid soft heap preserves `SHInv`,
updates root links and suffix minima, frames writes within `InSHPool`, preserves surviving entry
keys up to non-decreasing `ckey`, and satisfies
`memoryCost + totalPhi h.rankThreshold roots' ≤
totalPhi h.rankThreshold roots + (240 * h.rankThreshold + 520)`.

## Main results

* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.shInsert_spec`: full correctness,
  permutation, key-monotonicity, framing, and `O(h.rankThreshold)` amortized memory-cost
  specification for `shInsert`.
-/

public section

namespace Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory

/-- `shInsertInit` writes the item record `[val, origKey, 0]` and a rank-0 node holding it. -/
private theorem shInsertInit_spec {rt w itemBase nodeBase itemIdx nodeIdx val origKey : ℕ}
    {s : Memory.State} (h16 : Fits w 16) (hi_pos : 0 < itemIdx) (hn_pos : 0 < nodeIdx)
    (hi_lt : itemBase + 3 * itemIdx + 2 < s.frontier)
    (hn_lt : nodeBase + 12 * nodeIdx + 11 < s.frontier)
    (hdisj : itemBase + 3 * itemIdx + 3 ≤ nodeBase + 12 * nodeIdx ∨
      nodeBase + 12 * nodeIdx + 12 ≤ itemBase + 3 * itemIdx)
    (hi_fit : Fits w itemIdx) (hn_fit : Fits w nodeIdx)
    (he_fit : Fits w val) (hk_fit : Fits w origKey) :
    Memory.FramedTriple w s (shInsertInit ![itemBase, nodeBase, itemIdx, nodeIdx, val, origKey]) 15
      (Set.Ico (itemBase + 3 * itemIdx) (itemBase + 3 * itemIdx + 3) ∪
        Set.Ico (nodeBase + 12 * nodeIdx) (nodeBase + 12 * nodeIdx + 12))
      fun _ s' => s'.frontier = s.frontier ∧ TreeMemRep rt itemBase nodeBase s'.mem
        (.node nodeIdx 0 origKey [⟨itemIdx, val, origKey⟩] none none) := by
  unfold shInsertInit
  simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  framed_triple
  clear h16 hi_lt hn_lt hi_fit hn_fit he_fit hk_fit
  refine ⟨rfl, .node hn_pos.ne' ?_ ?_ ?_ ?_ ⟨?_, ?_, hi_pos.ne', ?_, ?_, ?_⟩ ?_ ?_
    (fun _ h => by cases h) fun _ h => by cases h⟩
  all_goals simp (disch := omega) only [Function.update_self, Function.update_of_ne,
    targetSize, Nat.zero_le, ↓reduceIte, List.length_singleton, Option.elim_none]

private theorem combineWriteParent_spec {w nodeBase z y p rank target : ℕ} {s : Memory.State}
    (hp_lt : nodeBase + 12 * p + 11 < s.frontier)
    (hz_fit : Fits w z) (hy_fit : Fits w y) (hrk_fit : Fits w rank) (htg_fit : Fits w target) :
    Memory.FramedTriple w s (combineWriteParent ![nodeBase, z, y, p, rank, target]) 12
      {a | ∃ j < 12, a = nodeBase + 12 * p + j} fun _ s' => s'.frontier = s.frontier ∧
      ∀ j < 12, s'.mem (nodeBase + 12 * p + j) =
        match j with
        | 0 => 0 | 1 => rank | 2 => target | 3 => 0 | 4 => 0 | 5 => 0
        | 6 => z | 7 => y | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | _ => 0 := by
  unfold combineWriteParent
  simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  framed_triple
  all_goals try (simp; done)
  refine ⟨rfl, fun j hj => ?_⟩
  interval_cases j <;> simp

private theorem combineInitParent_spec {rt w nodeBase z y p zRank : ℕ} {s : Memory.State}
    (hp_lt : nodeBase + 12 * p + 11 < s.frontier)
    (hz_fit : Fits w z) (hy_fit : Fits w y)
    (hrk_fit : Fits w (zRank + 1)) (htg_fit : Fits w (targetSize rt (zRank + 1))) :
    Memory.FramedTriple w s
      (combineInitParent ![nodeBase, z, y, p, zRank, targetSize rt zRank, rt]) 12
      {a | ∃ j < 12, a = nodeBase + 12 * p + j} fun _ s' => s'.frontier = s.frontier ∧
      ∀ j < 12, s'.mem (nodeBase + 12 * p + j) =
        match j with
        | 0 => 0 | 1 => zRank + 1 | 2 => targetSize rt (zRank + 1) | 3 => 0 | 4 => 0 | 5 => 0
        | 6 => z | 7 => y | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | _ => 0 := by
  have hprog : combineInitParent ![nodeBase, z, y, p, zRank, targetSize rt zRank, rt] =
      combineWriteParent ![nodeBase, z, y, p, zRank + 1, targetSize rt (zRank + 1)] := by
    dsimp only [combineInitParent]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [targetSize_succ rt zRank]
    by_cases h1 : zRank + 1 ≤ rt
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : (zRank + 1 - rt) % 2 = 1
      · simp only [h1, h2, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
  rw [hprog]
  exact combineWriteParent_spec hp_lt hz_fit hy_fit hrk_fit htg_fit

private theorem combinePopFront_spec {w nodeBase : ℕ} {s : Memory.State}
    {y : SHTree} {rest : List SHTree}
    (hrep : RootListRep nodeBase s.mem 0 (y :: rest))
    (hpos : ∀ t ∈ y :: rest, 0 < t.rootId)
    (hlt : ∀ t ∈ y :: rest, nodeBase + 12 * t.rootId + 11 < s.frontier)
    (hnd : ((y :: rest).map SHTree.rootId).Nodup) :
    Memory.FramedTriple w s (combinePopFront ![nodeBase, y.rootId]) 2
      {a | ∃ r0, rest.head? = some r0 ∧ a = nodeBase + 12 * r0.rootId + 9}
      fun r s' => s'.frontier = s.frontier ∧ r = rest.head?.elim 0 SHTree.rootId ∧
        RootListRep nodeBase s'.mem 0 rest := by
  have hy_lt := hlt y (by simp)
  rcases hrep with ⟨_, _, hy_10, _, hrest_rep⟩
  unfold combinePopFront
  simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one]
  cases rest with
  | nil =>
    simp only [List.head?_nil, Option.elim_none] at hy_10 ⊢
    framed_triple [hy_10]
  | cons r0 rest' =>
    have hr0_lt := hlt r0 (by simp)
    have hr0_ne0 : r0.rootId ≠ 0 := (hpos r0 (by simp)).ne'
    simp only [List.head?_cons, Option.elim_some] at hy_10 ⊢
    framed_triple [hy_10, hr0_ne0]
    · exact ⟨r0, rfl, rfl⟩
    rcases hrest_rep with ⟨hr0_rk, _, hr0_10, hr0_11, htail⟩
    rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hnd
    dsimp only
    refine ⟨rfl, rfl, hr0_rk, Function.update_self _ _ _, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact hr0_10
    · rw [Function.update_of_ne (by omega)]; exact hr0_11
    · refine RootListRep.congr (fun t ht j hj => ?_) htail
      have hne : t.rootId ≠ r0.rootId := fun heq => hnd.2.1 (heq ▸ List.mem_map_of_mem ht)
      rcases hj with rfl | rfl | rfl <;> exact (Function.update_of_ne (by omega) _ _).symm

private structure CombineInv (rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase : ℕ)
    (itemCount : ℕ) (origItems : List SHItem) (origEntries : List (SHItem × ℕ))
    (newIt : SHItem) (z : SHTree) (remRoots : List SHTree) (nc cont : ℕ)
    (created : ℕ → ℕ) (s : Memory.State) : Prop where
  fits16 : Fits w 16
  wf : Memory.WellFormed w s
  ic_le : ic₀ ≤ itemCount
  ic_lt : itemCount < maxItems
  nc_le : nc₀ ≤ nc
  nc_max : nc ≤ maxNodes
  pool_cap : nc₀ + 2 * (maxItems - ic₀) ≤ maxNodes
  nc_roots_le : (nc - nc₀) + (1 + remRoots.length) ≤ 2 * (itemCount + 1 - ic₀)
  item_pool_lt : itemBase + 3 * (maxItems + 1) ≤ s.frontier
  node_pool_lt : nodeBase + 12 * (maxNodes + 1) ≤ s.frontier
  pools_disj : itemBase + 3 * (maxItems + 1) ≤ nodeBase ∨
    nodeBase + 12 * (maxNodes + 1) ≤ itemBase
  fits_fuel : Fits w (shFuelBound rt maxItems)
  z_valid : z.Valid rt 0
  z_pop : popDeficit rt z = 0
  z_mem : TreeMemRep rt itemBase nodeBase s.mem z
  rem_valid : ∀ t ∈ remRoots, t.Valid rt 0
  rem_mem : ∀ t ∈ remRoots, TreeMemRep rt itemBase nodeBase s.mem t
  rem_rootList : RootListRep nodeBase s.mem 0 remRoots
  rem_rk_ge : ∀ u ∈ remRoots, z.rank ≤ u.rank
  cont_zero_lt : cont = 0 → ∀ u ∈ remRoots, z.rank < u.rank
  nodeIds_nodup : (forestNodeIds (z :: remRoots)).Nodup
  nodeIds_range : ∀ id ∈ forestNodeIds (z :: remRoots), nc₀ < id ∧ id ≤ nc
  itemIds_nodup : (forestItemIds (z :: remRoots)).Nodup
  itemIds_range : ∀ id ∈ forestItemIds (z :: remRoots), ic₀ < id ∧ id ≤ itemCount + 1
  dead_nodes_empty : ∀ idx, nc₀ < idx → idx ≤ nc →
    idx ∉ forestNodeIds (z :: remRoots) → s.mem (nodeBase + 12 * idx + 4) = 0
  created_zero : created 0 = itemCount + 1 - ic₀
  created_step : ∀ k, 2 * created (k + 1) +
    (z :: remRoots).countP (fun t => decide (t.rank = k)) ≤ created k
  live_rank_le : ∀ k, ((z :: remRoots).map (SHTree.countRank k)).sum ≤ created k
  rank_le : ∀ t ∈ z :: remRoots, t.rank ≤ nc - nc₀
  items_perm : (forestItems (z :: remRoots)).Perm (newIt :: origItems)
  entries_mono : ∀ p ∈ forestEntries (z :: remRoots),
    (p.1 = newIt ∧ newIt.origKey ≤ p.2) ∨
    ∃ c₀, (p.1, c₀) ∈ origEntries ∧ c₀ ≤ p.2

/-- A root of the combining forest has an id in the node pool slice `(nc₀, maxNodes]`, whose node
slot lies below the frontier. -/
private theorem CombineInv.root_slot {rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase : ℕ}
    {itemCount : ℕ} {origItems : List SHItem} {origEntries : List (SHItem × ℕ)}
    {newIt : SHItem} {z : SHTree} {remRoots : List SHTree} {nc cont : ℕ}
    {created : ℕ → ℕ} {s : Memory.State}
    (hinv : CombineInv rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase itemCount origItems
      origEntries newIt z remRoots nc cont created s) {t : SHTree} (ht : t ∈ z :: remRoots) :
    nc₀ < t.rootId ∧ t.rootId ≤ maxNodes ∧ nodeBase + 12 * t.rootId + 11 < s.frontier := by
  have := hinv.nodeIds_range t.rootId (mem_forestNodeIds ht t.rootId_mem_nodeIds)
  have := hinv.nc_max; have := hinv.node_pool_lt; omega

/-- `combinePreInit` pops the root `y` off the front of the remaining roots and writes the fresh
parent `nc + 1` of `z` and `y`. It writes only the parent's record and the `+9` link of a live
node of the pool slice. -/
private theorem combinePreInit_spec {rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase : ℕ}
    {itemCount : ℕ} {origItems : List SHItem} {origEntries : List (SHItem × ℕ)}
    {newIt : SHItem} {z y : SHTree} {rest : List SHTree} {nc cont fuel : ℕ}
    {created : ℕ → ℕ} {s : Memory.State}
    (hinv : CombineInv rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase itemCount origItems
      origEntries newIt z (y :: rest) nc cont created s)
    (hrk_fit : Fits w (z.rank + 1)) (htg_fit : Fits w (targetSize rt (z.rank + 1))) :
    Memory.FramedTriple w s (combinePreInit ![itemBase, nodeBase, z.rootId, y.rootId, nc, fuel, rt])
      16 {a | ∃ id j, (id = nc + 1 ∨ (nc₀ < id ∧ id ≤ nc ∧ j = 9)) ∧ j < 12 ∧
        a = nodeBase + 12 * id + j}
      fun r s' => s'.frontier = s.frontier ∧ r = rest.head?.elim 0 SHTree.rootId ∧
        TreeMemRep rt itemBase nodeBase s'.mem
          (.node (nc + 1) (z.rank + 1) 0 [] (some z) (some y)) ∧
        RootListRep nodeBase s'.mem 0 rest := by
  have hroot := @hinv.root_slot
  have hlive (t) (ht : t ∈ z :: y :: rest) : nc₀ < t.rootId ∧ t.rootId ≤ nc :=
    hinv.nodeIds_range _ (mem_forestNodeIds ht t.rootId_mem_nodeIds)
  have hnd := (map_rootId_sublist_forestNodeIds (y :: rest)).nodup
    (list_nodup_append_disj hinv.nodeIds_nodup).2.1
  have := hinv.nc_roots_le
  have := hinv.ic_lt
  have := hinv.pool_cap
  have := hinv.nc_max
  have := hinv.node_pool_lt
  obtain ⟨hz_lo, -, hz_lt⟩ := hroot List.mem_cons_self
  obtain ⟨hy_lo, -, hy_lt⟩ := hroot (t := y) (by simp)
  have hz_fit : Fits w z.rootId := hinv.wf.fits_of_lt_frontier (by omega)
  have hy_fit : Fits w y.rootId := hinv.wf.fits_of_lt_frontier (by omega)
  obtain ⟨r, s₁, -, hs₁, hft₁, -, ⟨hfr₁, hr, hrest₁⟩⟩ :=
    (combinePopFront_spec hinv.rem_rootList
      (fun t ht => by have := hroot (.tail _ ht); omega) (fun t ht => (hroot (.tail _ ht)).2.2)
      hnd).exists_eq
  obtain ⟨_, s₂, -, hs₂, hft₂, -, ⟨hfr₂, hcell⟩⟩ :=
    (combineInitParent_spec (nodeBase := nodeBase) (p := nc + 1) (s := s₁)
      (by omega) hz_fit hy_fit hrk_fit htg_fit).exists_eq
  have hmod₁ := framedTriple_mod_of_frontier_eq hft₁ hs₁ hfr₁
  have hmod₂ := framedTriple_mod_of_frontier_eq hft₂ hs₂ hfr₂
  have hmod_all : ∀ a, s₂.mem a ≠ s.mem a →
      ∃ id' j', (id' = nc + 1 ∨ (nc₀ < id' ∧ id' ≤ nc ∧ j' = 9)) ∧ id' ≤ maxNodes ∧ j' < 12 ∧
        a = nodeBase + 12 * id' + j' := fun a ha => by
    by_cases h21 : s₂.mem a = s₁.mem a
    · obtain ⟨r0, hr0, rfl⟩ := hmod₁ a (h21 ▸ ha)
      have := hlive r0 (.tail _ (.tail _ (List.mem_of_head? hr0)))
      exact ⟨r0.rootId, 9, .inr ⟨this.1, this.2, rfl⟩, by omega, by decide, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := hmod₂ a h21
      exact ⟨nc + 1, j, .inl rfl, by omega, hj, rfl⟩
  have hchild (t : SHTree) (ht : t ∈ z :: y :: rest) : TreeMemRep rt itemBase nodeBase s₂.mem t :=
    TreeMemRep.of_mod_nodes hinv.pools_disj hmod_all
      (fun id hid j hj hP => by
        have := (hinv.nodeIds_range id (mem_forestNodeIds ht hid)).2; omega)
      (fun it hit => by
        have := (hinv.itemIds_range it.id (mem_forestItemIds ht hit)).2; omega)
      ((List.forall_mem_cons.mpr ⟨hinv.z_mem, hinv.rem_mem⟩) t ht)
  unfold combinePreInit
  simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine .read_bind (by omega) (.read_bind (by omega) ?_)
  rw [hinv.z_mem.rank_eq, hinv.z_mem.target_eq]
  refine hft₁.call_eq (c₂ := 12) (fun a ⟨r0, hr0, ha⟩ => ?_) ?_
  · have := hlive r0 (.tail _ (.tail _ (List.mem_of_head? hr0)))
    exact ⟨r0.rootId, 9, .inr ⟨this.1, this.2, rfl⟩, by decide, ha⟩
  · refine hft₂.call_eq (c₂ := 0) (fun a ⟨j, hj, ha⟩ => ⟨nc + 1, j, .inl rfl, hj, ha⟩)
      (.pure ⟨hfr₂.trans hfr₁, hr, ?_, ?_⟩)
    · exact .node (by omega) (by simpa using hcell 0 (by decide)) (hcell 1 (by decide))
        (hcell 2 (by decide)) (hcell 3 (by decide)) ⟨hcell 4 (by decide), hcell 5 (by decide)⟩
        (hcell 6 (by decide)) (hcell 7 (by decide))
        (fun c hc => by cases hc; exact hchild z (by simp))
        (fun c hc => by cases hc; exact hchild y (by simp))
    · exact RootListRep.of_mod_nodes (P := fun id' _ => id' = nc + 1)
        (fun a ha => let ⟨j, hj, he⟩ := hmod₂ a ha; ⟨nc + 1, j, rfl, hj, he⟩)
        (fun t ht _ _ _ heq => by have := (hlive t (.tail _ (.tail _ ht))).2; omega) hrest₁

private theorem combineOne_spec {rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase : ℕ}
    {itemCount : ℕ} {origItems : List SHItem} {origEntries : List (SHItem × ℕ)}
    {newIt : SHItem} {z y : SHTree} {rest : List SHTree} {nc cont fuel : ℕ}
    {created : ℕ → ℕ} {s : Memory.State}
    (hinv : CombineInv rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase itemCount origItems
      origEntries newIt z (y :: rest) nc cont created s)
    (hrk_eq : y.rank = z.rank)
    (hfuel_ge : shFuelBound rt maxItems ≤ fuel) (hf_fit : Fits w fuel) :
    let d : Fin 7 → ℕ := ![itemBase, nodeBase, z.rootId, y.rootId, nc, fuel, rt]
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (combineOne d)) ∧
    combineOneSafe w d s ∧
    (Memory.spec 0).clientResult s (combineOne d) =
      (nc + 1, rest.head?.elim 0 SHTree.rootId) ∧
    let s' := (Memory.spec 0).clientState s (combineOne d)
    s'.frontier = s.frontier ∧
    (∀ a, s'.mem a ≠ s.mem a → InPoolRaw ic₀ nc₀ maxItems maxNodes itemBase nodeBase a) ∧
    ∃ z' created',
      z'.rootId = nc + 1 ∧
      z'.rank = z.rank + 1 ∧
      CombineInv rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase itemCount origItems origEntries
        newIt z' rest (nc + 1) 1 created' s' ∧
      (memoryCost (combineOne d) s : ℚ) + z'.phi rt ≤ z.phi rt + y.phi rt + 52 := by
  have h16 := hinv.fits16
  have hwf := hinv.wf
  have hnc_le := hinv.nc_le
  have hnc_max := hinv.nc_max
  have hnc_succ_sub : (nc + 1 - nc₀) + (1 + rest.length) ≤ 2 * (itemCount + 1 - ic₀) := by
    have := hinv.nc_roots_le
    simp only [List.length_cons] at this
    omega
  have hnc_succ_cap : nc + 1 ≤ nc₀ + 2 * (maxItems - ic₀) := by have := hinv.ic_lt; omega
  have hnc_succ_max : nc + 1 ≤ maxNodes := by have := hinv.pool_cap; omega
  have hp_fit : Fits w (nc + 1) := hwf.fits_of_lt_frontier (by have := hinv.node_pool_lt; omega)
  let created' : ℕ → ℕ := fun k => created k + if k = z.rank + 1 then 1 else 0
  have hcr'_zero : created' 0 = itemCount + 1 - ic₀ := by simp [created', hinv.created_zero]
  have hcr_step' : ∀ k, 2 * created' (k + 1) +
      rest.countP (fun t => decide (t.rank = k)) +
      (if z.rank + 1 = k then 1 else 0) ≤ created' k := fun k => by
    have hbase := hinv.created_step k
    simp only [List.countP_cons, hrk_eq, decide_eq_true_eq] at hbase
    dsimp only [created']
    split_ifs at hbase ⊢ <;> omega
  have hpow_le : 2 ^ (z.rank + 1) ≤ maxItems := by
    have hm := Nat.pow_mul_le_of_step (C := created')
      (fun k => by have := hcr_step' k; omega) (z.rank + 1)
    have h1 : 2 ^ (z.rank + 1) ≤ 2 ^ (z.rank + 1) * created' (z.rank + 1) :=
      Nat.le_mul_of_pos_right _ (by simp [created'])
    rw [hcr'_zero] at hm
    have := hinv.ic_le
    have := hinv.ic_lt
    omega
  have hm_le_fuel : maxItems + 1 ≤ shFuelBound rt maxItems :=
    Nat.le_mul_of_pos_left (maxItems + 1) (by omega)
  have hrk_fit : Fits w (z.rank + 1) :=
    hinv.fits_fuel.of_le (by have := Nat.lt_two_pow_self (n := z.rank + 1); omega)
  have htg_fit : Fits w (targetSize rt (z.rank + 1)) :=
    hinv.fits_fuel.of_le (by have := targetSize_le_two_pow rt (z.rank + 1); omega)
  obtain ⟨hv_pre, hm_pre, hfr_pre, hmem_pre, hres_pre, hp_mem, hrest_pre⟩ :=
    (combinePreInit_spec (fuel := fuel) hinv hrk_fit htg_fit).realization_of_frontier_eq
  generalize hs₁ : (Memory.spec 0).clientState s
    (combinePreInit ![itemBase, nodeBase, z.rootId, y.rootId, nc, fuel, rt]) = s₁
    at hfr_pre hmem_pre hp_mem hrest_pre
  have hwf₁ : Memory.WellFormed w s₁ := hs₁ ▸ wellFormed_clientState hwf hv_pre
  have hmod₁_pool : ∀ a, s₁.mem a ≠ s.mem a →
      ∃ id' j', (id' = nc + 1 ∨ (nc₀ < id' ∧ id' ≤ nc ∧ j' = 9)) ∧ id' ≤ maxNodes ∧ j' < 12 ∧
        a = nodeBase + 12 * id' + j' := fun a ha => by
    obtain ⟨id', j', hP, hj', rfl⟩ := hmem_pre a ha
    exact ⟨id', j', hP, by omega, hj', rfl⟩
  have hrest₁ : ∀ t ∈ [] ++ rest, TreeMemRep rt itemBase nodeBase s₁.mem t := fun t ht =>
    TreeMemRep.of_mod_nodes hinv.pools_disj hmod₁_pool
      (fun id hid j hj hP => by
        have := (hinv.nodeIds_range id (mem_forestNodeIds (.tail _ (.tail _ ht)) hid)).2; omega)
      (fun it hit => by
        have := (hinv.itemIds_range it.id (mem_forestItemIds (.tail _ (.tail _ ht)) hit)).2
        have := hinv.ic_lt; omega)
      (hinv.rem_mem t (.tail _ ht))
  let p : SHTree := .node (nc + 1) (z.rank + 1) 0 [] (some z) (some y)
  have hF : forestNodeIds ([] ++ [p] ++ rest) = (nc + 1) :: forestNodeIds (z :: y :: rest) := by
    simp [p]
  have hFi : forestItemIds ([] ++ [p] ++ rest) = forestItemIds (z :: y :: rest) := by
    simp [p, SHTree.itemIds_node]
  have hFe : forestEntries (p :: rest) = forestEntries (z :: y :: rest) := by simp [p]
  have hp_val : ZipCurValid rt 0 p :=
    ⟨Nat.zero_le _, le_rfl, (fun _ h => by cases h), (fun _ _ h => by cases h), fun _ => .inl rfl,
      (fun c hc => by cases hc; exact ⟨rfl, hinv.z_valid⟩),
      fun c hc => by cases hc; exact ⟨by rw [hrk_eq]; rfl, hinv.rem_valid y (by simp)⟩⟩
  have hids₁ : ForestPoolIds nc₀ (nc + 1) ic₀ (itemCount + 1) nodeBase ([] ++ [p] ++ rest)
      s₁.mem := by
    refine ⟨hF ▸ List.nodup_cons.mpr ⟨fun h => by have := (hinv.nodeIds_range _ h).2; omega,
        hinv.nodeIds_nodup⟩,
      fun id hid => by
        rcases List.mem_cons.mp (hF ▸ hid) with rfl | hid
        · omega
        · have := hinv.nodeIds_range id hid; omega,
      hFi ▸ hinv.itemIds_nodup, fun id hid => hinv.itemIds_range id (hFi ▸ hid),
      fun idx h1 h2 hnot => ?_⟩
    rw [hF, List.mem_cons, not_or] at hnot
    rw [node_cell_eq_of_mod hmem_pre (by decide) (by omega)]
    exact hinv.dead_nodes_empty idx h1 (by omega) hnot.2
  obtain ⟨hv_def, hsafe_def, hfr_def, hframe_def, hlink_def, hrest_def, z', hz'_root, hz'_rk,
    hz'_val, hz'_pop, hz'_crk, hz'_mem, hids_def, hperm_def, hent_def, hz'_phi⟩ :=
    defill_forest_spec (t₀ := p) h16 hwf₁ hinv.pool_cap (hfr_pre ▸ hinv.item_pool_lt)
      (hfr_pre ▸ hinv.node_pool_lt) hinv.pools_disj hnc_succ_cap hinv.ic_lt hids₁ hp_val hp_mem
      hrest₁ hfuel_ge hf_fit
  have hp_rt : p.rootId = nc + 1 := rfl
  replace hz'_rk : z'.rank = z.rank + 1 := hz'_rk
  rw [hp_rt] at hv_def hsafe_def hfr_def hframe_def hlink_def hrest_def hz'_root hz'_mem
  rw [hp_rt] at hids_def hz'_phi
  simp only [List.nil_append, List.singleton_append] at hrest_def hids_def hperm_def hent_def
  generalize hs₂ : (Memory.spec 0).clientState s₁ (defill ![itemBase, nodeBase, nc + 1, fuel]) = s₂
    at hfr_def hframe_def hlink_def hrest_def hz'_mem hids_def
  obtain ⟨hv, hm, -, hres, hs_eq⟩ := framedTriple_iff_realization.mp (show Memory.FramedTriple w s
      (combineOne ![itemBase, nodeBase, z.rootId, y.rootId, nc, fuel, rt])
      (memoryCost (combinePreInit ![itemBase, nodeBase, z.rootId, y.rootId, nc, fuel, rt]) s +
        memoryCost (defill ![itemBase, nodeBase, nc + 1, fuel]) s₁) Set.univ
      fun r t => r = (nc + 1, rest.head?.elim 0 SHTree.rootId) ∧ t = s₂ by
    unfold combineOne
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact (FramedTriple.univ_of_realization hv_pre le_rfl hres_pre hs₁).call_eq subset_rfl
      ((FramedTriple.univ_of_realization hv_def le_rfl rfl hs₂).call_eq (c₂ := 0) subset_rfl
        (.pure ⟨rfl, rfl⟩)))
  have hsafe : combineOneSafe w ![itemBase, nodeBase, z.rootId, y.rootId, nc, fuel, rt] s := by
    have hrt_fit : Fits w rt := hinv.fits_fuel.of_le <|
      Nat.le_trans (by omega : rt ≤ 50 * rt + 100) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    dsimp only [combineOneSafe]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨h16, hp_fit, hrt_fit, hs₁ ▸ hsafe_def⟩
  have hrem_rl₂ : RootListRep nodeBase s₂.mem 0 rest :=
    RootListRep.of_nonLinks hlink_def
      (fun t ht => by
        have := (hinv.nodeIds_range t.rootId
          (mem_forestNodeIds (.tail _ (.tail _ ht)) t.rootId_mem_nodeIds)).2
        omega) hrest_pre
  have hinv' : CombineInv rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase itemCount origItems
      origEntries newIt z' rest (nc + 1) 1 created' s₂ := by
    refine ⟨h16, hs₂ ▸ wellFormed_clientState hwf₁ hv_def, hinv.ic_le, hinv.ic_lt, by omega,
      hnc_succ_max, hinv.pool_cap, hnc_succ_sub, hfr_def ▸ hfr_pre ▸ hinv.item_pool_lt,
      hfr_def ▸ hfr_pre ▸ hinv.node_pool_lt, hinv.pools_disj, hinv.fits_fuel,
      hz'_val, hz'_pop, hz'_mem, fun t ht => hinv.rem_valid t (by simp [ht]), hrest_def, hrem_rl₂,
      fun u hu => by have := hinv.rem_rootList.1 u hu; rw [hz'_rk]; omega,
      fun h => absurd h (by decide), hids_def.nodeIds_nodup, hids_def.nodeIds_range,
      hids_def.itemIds_nodup, hids_def.itemIds_range, hids_def.dead_nodes_empty, hcr'_zero,
      fun k => by
        have hc := hcr_step' k
        simp only [List.countP_cons, hz'_rk, decide_eq_true_eq] at hc ⊢; omega,
      fun k => by
        have hzk := hz'_crk k
        have hold := hinv.live_rank_le k
        simp only [p, SHTree.countRank_node, Option.elim_some, List.map_cons, List.sum_cons]
          at hzk hold ⊢
        dsimp only [created']
        split_ifs at hzk ⊢ <;> omega,
      fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht'
        · rw [hz'_rk]
          have := hinv.rank_le z (by simp)
          omega
        · have := hinv.rank_le t (by simp [ht'])
          omega,
      (hperm_def.trans (.of_eq (congrArg (List.map Prod.fst) hFe))).trans hinv.items_perm,
      fun pe hpe => by
        obtain ⟨c₁, hc₁, hle⟩ := hent_def pe hpe
        rw [hFe] at hc₁
        exact (hinv.entries_mono _ hc₁).imp (fun ⟨hne, hle'⟩ => ⟨hne, hle'.trans hle⟩)
          fun ⟨c₀, hc₀, hle'⟩ => ⟨c₀, hc₀, hle'.trans hle⟩⟩
  refine ⟨hv, hsafe, hres, ?_⟩
  dsimp only
  rw [hs_eq]
  refine ⟨hfr_def.trans hfr_pre, fun a ha => ?_, z', created', hz'_root, hz'_rk, hinv', ?_⟩
  · by_cases h21 : s₂.mem a = s₁.mem a
    · obtain ⟨id', j', hP, hj', rfl⟩ := hmem_pre a (h21 ▸ ha)
      exact .inr ⟨by omega, by omega⟩
    · exact hframe_def a h21
  · have hm1 : (memoryCost (combinePreInit
        ![itemBase, nodeBase, z.rootId, y.rootId, nc, fuel, rt]) s : ℚ) ≤ 16 := by
      exact_mod_cast hm_pre
    have hmq := (Nat.cast_le (α := ℚ)).mpr hm
    have hp_phi : p.phi rt = z.phi rt + y.phi rt + 30 := by
      simp [p, SHTree.phi, SHTree.itemPhiSum_node, SHTree.nodeCount_node]; ring
    push_cast at hmq
    linarith only [hm1, hmq, hp_phi, hz'_phi]

private theorem combineStep_spec {rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase : ℕ}
    {itemCount : ℕ} {origItems : List SHItem} {origEntries : List (SHItem × ℕ)}
    {newIt : SHItem} {z : SHTree} {remRoots : List SHTree} {nc cont fuel : ℕ}
    {created : ℕ → ℕ} {s : Memory.State}
    (hinv : CombineInv rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase itemCount origItems
      origEntries newIt z remRoots nc cont created s)
    (_hcont : cont ≠ 0)
    (hfuel_ge : shFuelBound rt maxItems ≤ fuel) (hf_fit : Fits w fuel) :
    let d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) :=
      ((itemBase, nodeBase, rt, fuel), (z.rootId, remRoots.head?.elim 0 SHTree.rootId, nc, cont))
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (combineStep d)) ∧
    combineStepSafe w d s ∧
    let res := (Memory.spec 0).clientResult s (combineStep d)
    let s' := (Memory.spec 0).clientState s (combineStep d)
    s'.frontier = s.frontier ∧
    (∀ a, s'.mem a ≠ s.mem a → InPoolRaw ic₀ nc₀ maxItems maxNodes itemBase nodeBase a) ∧
    ∃ z' remRoots' nc' cont' created',
      res = (z'.rootId, remRoots'.head?.elim 0 SHTree.rootId, nc', cont') ∧
      nc ≤ nc' ∧
      CombineInv rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase itemCount origItems origEntries
        newIt z' remRoots' nc' cont' created' s' ∧
      ((cont' = 1 ∧ remRoots'.length < remRoots.length ∧
        (memoryCost (combineStep d) s : ℚ) + totalPhi rt (z' :: remRoots') ≤
          totalPhi rt (z :: remRoots)) ∨
       (cont' = 0 ∧ z' = z ∧ remRoots' = remRoots ∧
         memoryCost (combineStep d) s ≤ 2 ∧ s' = s)) := by
  have h16 := hinv.fits16
  have hz_lt := (hinv.root_slot List.mem_cons_self).2.2
  have hz_rk := hinv.z_mem.rank_eq
  -- `combineStep` merges `z` with the first remaining root `y` when their ranks agree and stops
  -- otherwise, when `z` is the last root or ranks below every remaining root.
  by_cases hmerge : ∃ y rest, remRoots = y :: rest ∧ y.rank = z.rank
  · obtain ⟨y, rest, rfl, hrk_eq⟩ := hmerge
    obtain ⟨hy_pos, -, hy_lt⟩ := hinv.root_slot (t := y) (by simp)
    have hy_ne0 : y.rootId ≠ 0 := by omega
    have hy_rk := (hinv.rem_mem y (by simp)).rank_eq
    obtain ⟨hv_one, hsafe_one, hres_one, hfr_one, hmem_one, z', created', hz'_rt, hz'_rk, hinv',
      hcost_one⟩ := combineOne_spec hinv hrk_eq hfuel_ge hf_fit
    have hone_ft := FramedTriple.of_realization
      (S := {a | InPoolRaw ic₀ nc₀ maxItems maxNodes itemBase nodeBase a}) hv_one hfr_one hmem_one
    rw [hres_one] at hone_ft
    obtain ⟨hv, hm, -, hres, hs_eq⟩ := framedTriple_iff_realization.mp (show
        Memory.FramedTriple w s
          (combineStep ((itemBase, nodeBase, rt, fuel), (z.rootId, y.rootId, nc, cont)))
          (memoryCost (combineOne ![itemBase, nodeBase, z.rootId, y.rootId, nc, fuel, rt]) s + 2)
          {a | InPoolRaw ic₀ nc₀ maxItems maxNodes itemBase nodeBase a} fun r t =>
            r = (nc + 1, rest.head?.elim 0 SHTree.rootId, nc + 1, 1) ∧
            t = (Memory.spec 0).clientState s
              (combineOne ![itemBase, nodeBase, z.rootId, y.rootId, nc, fuel, rt]) by
      dsimp only [combineStep, combineItemBase, combineNodeBase, combineRankThreshold,
        combineFuel, combineZ, combineFirstRoot, combineNodeCount]
      framed_triple [hy_ne0, hz_rk, hy_rk, hrk_eq])
    refine ⟨hv, ⟨h16, fun _ _ => hsafe_one⟩, ?_⟩
    dsimp only [List.head?_cons, Option.elim_some]
    rw [hs_eq, hres]
    refine ⟨hfr_one, hmem_one, z', rest, nc + 1, 1, created', by rw [hz'_rt], by omega, hinv',
      Or.inl ⟨rfl, by simp, le_trans (add_le_add (Nat.cast_le.mpr hm) le_rfl) ?_⟩⟩
    -- Merging two roots of rank `r` into one of rank `r + 1` frees a root credit.
    have hrc (r : ℕ) : rootCredit r = 86 + 6 * (r : ℚ) := rfl
    simp only [totalPhi_cons rt, hz'_rk, hinv.z_pop, hinv'.z_pop, hrc, hrk_eq]
    have := popDeficit_nonneg rt y
    push_cast
    linarith
  · have hlt : ∀ u ∈ remRoots, z.rank < u.rank := by
      rintro u hu
      obtain ⟨y, rest, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu)
      have := hinv.rem_rk_ge y (by simp)
      have hne : y.rank ≠ z.rank := fun h => hmerge ⟨y, rest, rfl, h⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · omega
      · have := hinv.rem_rootList.1 u hu; omega
    have hft : Memory.FramedTriple w s (combineStep ((itemBase, nodeBase, rt, fuel),
        (z.rootId, remRoots.head?.elim 0 SHTree.rootId, nc, cont))) 2 ∅
        fun r t => r = (z.rootId, remRoots.head?.elim 0 SHTree.rootId, nc, 0) ∧ t = s := by
      dsimp only [combineStep, combineItemBase, combineNodeBase, combineRankThreshold,
        combineFuel, combineZ, combineFirstRoot, combineNodeCount]
      rcases remRoots with _ | ⟨y, rest⟩
      · simp only [List.head?_nil, Option.elim_none, ↓reduceIte]
        framed_triple
      · obtain ⟨hy_pos, -, hy_lt⟩ := hinv.root_slot (t := y) (by simp)
        have hy_ne0 : y.rootId ≠ 0 := by omega
        have hy_rk := (hinv.rem_mem y (by simp)).rank_eq
        simp only [List.head?_cons, Option.elim_some]
        framed_triple [hy_ne0, hz_rk, hy_rk, eq_true (hlt y (by simp)).ne']
    obtain ⟨hv, hm, -, hres, hs'⟩ := framedTriple_iff_realization.mp hft
    refine ⟨hv, ⟨h16, fun h0 heq => ?_⟩, ?_⟩
    · rcases remRoots with _ | ⟨y, rest⟩
      · exact absurd rfl h0
      · dsimp only [combineNodeBase, combineFirstRoot, combineZ, List.head?_cons,
          Option.elim_some] at heq
        rw [hz_rk, (hinv.rem_mem y (by simp)).rank_eq] at heq
        exact absurd heq (hlt y (by simp)).ne'
    dsimp only
    rw [hs', hres]
    exact ⟨rfl, fun a ha => absurd rfl ha, z, remRoots, nc, 0, created, rfl, le_rfl,
      { hinv with cont_zero_lt := fun _ => hlt }, Or.inr ⟨rfl, rfl, rfl, hm, rfl⟩⟩

private theorem combine_while_spec {rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase : ℕ}
    {itemCount : ℕ} {origItems : List SHItem} {origEntries : List (SHItem × ℕ)}
    {newIt : SHItem} {z : SHTree} {remRoots : List SHTree} {nc cont kFuel fuel : ℕ}
    {created : ℕ → ℕ} {s : Memory.State}
    (hinv : CombineInv rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase itemCount origItems
      origEntries newIt z remRoots nc cont created s)
    (hmeas : remRoots.length + (if cont = 0 then 0 else 1) ≤ kFuel)
    (hfuel_ge : shFuelBound rt maxItems ≤ fuel) (hf_fit : Fits w fuel) :
    let d := (itemBase, nodeBase, rt, fuel)
    let a0 := (z.rootId, remRoots.head?.elim 0 SHTree.rootId, nc, cont)
    let guard : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ → Prop := fun _ a => combineStateCont a ≠ 0
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (boundedWhile guard combineStep d kFuel a0)) ∧
    whileSafe guard combineStep combineStepSafe w d kFuel a0 s ∧
    let res := (Memory.spec 0).clientResult s (boundedWhile guard combineStep d kFuel a0)
    let s' := (Memory.spec 0).clientState s (boundedWhile guard combineStep d kFuel a0)
    s'.frontier = s.frontier ∧
    (∀ a, s'.mem a ≠ s.mem a → InPoolRaw ic₀ nc₀ maxItems maxNodes itemBase nodeBase a) ∧
    ∃ z' remRoots' nc' created',
      res = (z'.rootId, remRoots'.head?.elim 0 SHTree.rootId, nc', 0) ∧
      nc ≤ nc' ∧
      CombineInv rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase itemCount origItems origEntries
        newIt z' remRoots' nc' 0 created' s' ∧
      (memoryCost (boundedWhile guard combineStep d kFuel a0) s : ℚ) +
        totalPhi rt (z' :: remRoots') ≤ totalPhi rt (z :: remRoots) + 2 := by
  -- The witness `(z, remRoots, nc, cont, created)` of a loop state; each merge drops a root and
  -- the final stop drops the potential `2` reserved for it while `cont ≠ 0`.
  obtain ⟨hsafe, hv, hstop, hmod, ⟨z', rem', nc', cont', cr'⟩, ⟨hres, hnc, hfr, hinv'⟩, hphi⟩ :=
    boundedWhile_rat_witness_spec (fun (_ : ℕ × ℕ × ℕ × ℕ) a => combineStateCont a ≠ 0)
      combineStep combineStepSafe w (itemBase, nodeBase, rt, fuel) 0 le_rfl
      (fun (x : SHTree × List SHTree × ℕ × ℕ × (ℕ → ℕ)) a t =>
        a = (x.1.rootId, x.2.1.head?.elim 0 SHTree.rootId, x.2.2.1, x.2.2.2.1) ∧
          nc ≤ x.2.2.1 ∧ t.frontier = s.frontier ∧
          CombineInv rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase itemCount origItems
            origEntries newIt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 t)
      (fun x => x.2.1.length + if x.2.2.2.1 = 0 then 0 else 1)
      (fun x => totalPhi rt (x.1 :: x.2.1) + if x.2.2.2.1 = 0 then 0 else 2)
      {a | InPoolRaw ic₀ nc₀ maxItems maxNodes itemBase nodeBase a}
      (fun x _ _ ⟨ha, _⟩ h0 hg => by subst ha; split_ifs at h0 with h; exact hg h)
      (fun ⟨z₁, rem₁, nc₁, cont₁, cr₁⟩ a t ⟨ha, hnc₁, hfr₁, hinv₁⟩ hg => by
        subst ha
        obtain ⟨hv, hsafe, hfr, hmem, z₂, rem₂, nc₂, cont₂, cr₂, hres, hnc, hinv₂, hbr⟩ :=
          combineStep_spec hinv₁ hg hfuel_ge hf_fit
        refine ⟨hsafe, hv, (z₂, rem₂, nc₂, cont₂, cr₂),
          ⟨hres, hnc₁.trans hnc, hfr.trans hfr₁, hinv₂⟩,
          ?_, ⟨hfr.ge, fun a _ ha => by_contra fun h => ha (hmem a h)⟩, ?_⟩ <;>
        rcases hbr with ⟨rfl, hlt, hphi⟩ | ⟨rfl, rfl, rfl, hm, -⟩ <;>
        dsimp only [combineStateCont] at hg ⊢ <;> simp only [hg, one_ne_zero, ↓reduceIte]
        · linarith
        · have := (Nat.cast_le (α := ℚ)).mpr hm; push_cast at this; linarith
        · dsimp only at hlt; omega
        · omega)
      kFuel (z, remRoots, nc, cont, created) _ s ⟨rfl, le_rfl, rfl, hinv⟩ hmeas
  obtain rfl : cont' = 0 := by simpa [hres] using hstop
  obtain ⟨-, -, -, hmem, -⟩ := FramedTriple.realization_of_frontier_eq (Q := fun _ _ => True)
    (framedTriple_iff_realization.mpr ⟨hv, le_rfl, hmod, hfr, trivial⟩)
  refine ⟨hv, hsafe, hfr, hmem, z', rem', nc', cr', hres, hnc, hinv', ?_⟩
  simp only [↓reduceIte, add_zero, zero_mul] at hphi
  split_ifs at hphi <;> linarith

/-- `shInsertLinkRoot` links the final combined root `z` in front of the remaining roots and sets
its suffix minimum; it writes only the links `+9..+11` of nodes of the pool slice. -/
private theorem shInsertLinkRoot_spec {rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase : ℕ}
    {itemCount : ℕ} {origItems : List SHItem} {origEntries : List (SHItem × ℕ)}
    {newIt : SHItem} {z : SHTree} {remRoots : List SHTree} {nc : ℕ}
    {created : ℕ → ℕ} {s : Memory.State}
    (hinv : CombineInv rt w ic₀ nc₀ maxItems maxNodes itemBase nodeBase itemCount origItems
      origEntries newIt z remRoots nc 0 created s) :
    Memory.FramedTriple w s
      (shInsertLinkRoot ![nodeBase, z.rootId, remRoots.head?.elim 0 SHTree.rootId]) 7
      {a | nodeBase + 12 * (nc₀ + 1) ≤ a ∧ a < nodeBase + 12 * (maxNodes + 1) ∧
        9 ≤ (a - nodeBase) % 12}
      fun _ s' => s'.frontier = s.frontier ∧ RootListRep nodeBase s'.mem 0 (z :: remRoots) := by
  obtain ⟨hz_lo, hz_hi, hz_lt⟩ := hinv.root_slot List.mem_cons_self
  have hz_ck := hinv.z_mem.ckey_eq
  have hz_fit : Fits w z.rootId := hinv.wf.fits_of_lt_frontier (by omega)
  have hnd := (map_rootId_sublist_forestNodeIds _).nodup hinv.nodeIds_nodup
  unfold shInsertLinkRoot
  cases remRoots with
  | nil =>
    simp +decide only [List.head?_nil, Option.elim_none, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
    framed_triple
    exact ⟨rfl, hinv.cont_zero_lt rfl, by simp, by simp, by simp [suffixMinTree], trivial⟩
  | cons r0 rest =>
    obtain ⟨hr0_lo, hr0_hi, hr0_lt⟩ := hinv.root_slot (t := r0) (by simp)
    have hr0_ne0 : r0.rootId ≠ 0 := by omega
    have hr0_fit : Fits w r0.rootId := hinv.wf.fits_of_lt_frontier (by omega)
    have hsm_spec := suffixMinTree_spec (r0 :: rest)
    cases hsm_eq : suffixMinTree (r0 :: rest) with
    | none => rw [hsm_eq] at hsm_spec; simp at hsm_spec
    | some sm =>
      rw [hsm_eq] at hsm_spec
      obtain ⟨-, -, hsm_lt⟩ := hinv.root_slot (.tail _ hsm_spec.1)
      have hsm_ck := (hinv.rem_mem sm hsm_spec.1).ckey_eq
      rcases hinv.rem_rootList with ⟨hr0_rk, _, hr0_10, hr0_11, htail⟩
      have hr0_sm : s.mem (nodeBase + 12 * r0.rootId + 11) = sm.rootId := by
        simpa [hsm_eq] using hr0_11
      have hsm_fit : Fits w (s.mem (nodeBase + 12 * r0.rootId + 11)) :=
        hr0_sm ▸ hinv.wf.fits_of_lt_frontier (by omega)
      rw [List.map_cons, List.map_cons, List.nodup_cons, List.mem_cons, not_or,
        List.nodup_cons] at hnd
      have hpost : ∀ v, v = (suffixMinTree (z :: r0 :: rest)).elim 0 SHTree.rootId →
          RootListRep nodeBase (Function.update (Function.update (Function.update
            (Function.update s.mem (nodeBase + 12 * z.rootId + 9) 0)
            (nodeBase + 12 * z.rootId + 10) r0.rootId) (nodeBase + 12 * r0.rootId + 9) z.rootId)
            (nodeBase + 12 * z.rootId + 11) v) 0 (z :: r0 :: rest) := by
        rintro v rfl
        refine ⟨hinv.cont_zero_lt rfl, ?_, ?_, Function.update_self _ _ _, hr0_rk, ?_, ?_, ?_,
          RootListRep.congr (fun t ht j hj => ?_) htail⟩
        any_goals simp (disch := omega) only [Function.update_of_ne, Function.update_self, hr0_10,
          hr0_11, List.head?_cons, Option.elim_some]
        have hzt : t.rootId ≠ z.rootId := fun h => hnd.1.2 (h ▸ List.mem_map_of_mem ht)
        have hr0t : t.rootId ≠ r0.rootId := fun h => hnd.2.1 (h ▸ List.mem_map_of_mem ht)
        rcases hj with rfl | rfl | rfl <;> simp (disch := omega) only [Function.update_of_ne]
      simp +decide only [List.head?_cons, Option.elim_some, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hr0_ne0, ↓reduceIte]
      framed_triple
      all_goals rename_i hle; rw [hr0_sm, hz_ck, hsm_ck] at hle
      · exact ⟨rfl, hpost _ (by simp [suffixMinTree, hsm_eq, hle])⟩
      · exact ⟨rfl, hpost _ (by simp [suffixMinTree, hsm_eq, hle, hr0_sm])⟩

/-- Insert `(val, origKey)` into the soft heap, maintaining `SHInv`, reporting entry keys and
permutation of items, framing all writes inside `InSHPool`, and paying `O(h.rankThreshold + 1)`
amortized memory cost (`≤ +(240 * h.rankThreshold + 520)` potential slack). -/
theorem shInsert_spec {w ic₀ nc₀ maxItems maxNodes val origKey fuel : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s)
    (hcap : h.itemCount < maxItems)
    (he_fit : Fits w val) (hk_fit : Fits w origKey)
    (hfuel_ge : shFuelBound h.rankThreshold maxItems ≤ fuel) (hf_fit : Fits w fuel) :
    let d : SHHandle × ℕ × ℕ × ℕ := (h, val, origKey, fuel)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (shInsert d)) ∧
    shInsertSafe w d s ∧
    let h' := (Memory.spec 0).clientResult s (shInsert d)
    let s' := (Memory.spec 0).clientState s (shInsert d)
    h'.itemBase = h.itemBase ∧
    h'.nodeBase = h.nodeBase ∧
    h'.itemCount = h.itemCount + 1 ∧
    h.nodeCount < h'.nodeCount ∧
    h'.rankThreshold = h.rankThreshold ∧
    s'.frontier = s.frontier ∧
    (∀ a, s'.mem a ≠ s.mem a → InSHPool ic₀ nc₀ maxItems maxNodes h a) ∧
    ∃ roots' created',
      SHInv w ic₀ nc₀ maxItems maxNodes h' roots' created' s' ∧
      (forestItems roots').Perm
        (⟨h.itemCount + 1, val, origKey⟩ :: forestItems roots) ∧
      (∀ p ∈ forestEntries roots',
        (p.1 = ⟨h.itemCount + 1, val, origKey⟩ ∧ origKey ≤ p.2) ∨
        ∃ c₀, (p.1, c₀) ∈ forestEntries roots ∧ c₀ ≤ p.2) ∧
      (memoryCost (shInsert d) s : ℚ) + totalPhi h.rankThreshold roots' ≤
        totalPhi h.rankThreshold roots + (240 * (h.rankThreshold : ℚ) + 520) := by
  have h16 := hinv.fits16
  have hwf := hinv.wf
  have := hinv.ic_le; have := hinv.ic_max; have := hinv.nc_le; have := hinv.nc_max
  have := hinv.pool_cap; have := hinv.nc_roots_le; have := hinv.pools_disj
  have := hinv.item_pool_lt; have := hinv.node_pool_lt
  have hnc_succ_max : h.nodeCount + 1 ≤ maxNodes := by omega
  -- `shInsertInit` writes the item `h.itemCount + 1` and the rank-0 node `h.nodeCount + 1` that
  -- holds it, beyond the live ids of `roots`.
  let newIt : SHItem := ⟨h.itemCount + 1, val, origKey⟩
  let z₀ : SHTree := .node (h.nodeCount + 1) 0 origKey [newIt] none none
  have hi_fit : Fits w (h.itemCount + 1) := hwf.fits_of_lt_frontier (by omega)
  have hn_fit : Fits w (h.nodeCount + 1) := hwf.fits_of_lt_frontier (by omega)
  obtain ⟨hv_init, hm_init, hfr₁, hmem₁, hz₀_mem⟩ := (shInsertInit_spec (rt := h.rankThreshold)
    (itemBase := h.itemBase) (nodeBase := h.nodeBase) (itemIdx := h.itemCount + 1)
    (nodeIdx := h.nodeCount + 1) (s := s) h16 (by omega) (by omega) (by omega) (by omega)
    (by omega) hi_fit hn_fit he_fit hk_fit).realization_of_frontier_eq
  generalize hs₁ : (Memory.spec 0).clientState s (shInsertInit
    ![h.itemBase, h.nodeBase, h.itemCount + 1, h.nodeCount + 1, val, origKey]) = s₁
    at hfr₁ hmem₁ hz₀_mem
  have hinv_c : CombineInv h.rankThreshold w ic₀ nc₀ maxItems maxNodes h.itemBase h.nodeBase
      h.itemCount (forestItems roots) (forestEntries roots) newIt z₀ roots (h.nodeCount + 1) 1
      (fun k => created k + if k = 0 then 1 else 0) s₁ := by
    have hkeep₁ (a : ℕ)
        (h1 : a < h.itemBase + 3 * (h.itemCount + 1) ∨ h.itemBase + 3 * (h.itemCount + 1) + 3 ≤ a)
        (h2 : a < h.nodeBase + 12 * (h.nodeCount + 1) ∨
          h.nodeBase + 12 * (h.nodeCount + 1) + 12 ≤ a) : s₁.mem a = s.mem a :=
      by_contra fun hne => by
        have := hmem₁ a hne; simp only [Set.mem_union, Set.mem_Ico] at this; omega
    refine ⟨h16, hs₁ ▸ wellFormed_clientState hwf hv_init, hinv.ic_le, hcap, by omega,
      hnc_succ_max, hinv.pool_cap, by omega, hfr₁ ▸ hinv.item_pool_lt,
      hfr₁ ▸ hinv.node_pool_lt, hinv.pools_disj, hinv.fits_fuel,
      .node (by simp) (by simp [sizeCap]) (Nat.zero_le _) (by simp [newIt]) (by simp [newIt])
        (by simp) (by simp) (by simp) (by simp) (by simp),
      rfl, hz₀_mem, hinv.trees_valid,
      fun t ht => TreeMemRep.congr
        (fun id hid j hj => by
          have := hinv.nodeIds_range id (mem_forestNodeIds ht hid)
          exact (hkeep₁ _ (by omega) (by omega)).symm)
        (fun it hit k hk => by
          have := hinv.itemIds_range it.id (mem_forestItemIds ht hit)
          exact (hkeep₁ _ (by omega) (by omega)).symm)
        (hinv.trees_mem t ht),
      RootListRep.congr (fun t ht j hj => by
        have := hinv.nodeIds_range t.rootId (mem_forestNodeIds ht t.rootId_mem_nodeIds)
        exact (hkeep₁ _ (by omega) (by omega)).symm) hinv.rootList,
      fun _ _ => Nat.zero_le _, fun h => absurd h one_ne_zero,
      List.nodup_cons.mpr ⟨fun hm => by have := (hinv.nodeIds_range _ hm).2; omega,
        hinv.nodeIds_nodup⟩,
      fun id hid => (List.mem_cons.mp hid).elim (by omega) fun h =>
        by have := hinv.nodeIds_range id h; omega,
      List.nodup_cons.mpr ⟨fun hm => by have := (hinv.itemIds_range (h.itemCount + 1) hm).2; omega,
        hinv.itemIds_nodup⟩,
      fun id hid => (List.mem_cons.mp hid).elim
        (fun heq => heq ▸ ⟨Nat.lt_succ_of_le hinv.ic_le, le_rfl⟩)
        fun h => by have := hinv.itemIds_range id h; omega,
      fun idx h1 h2 hnot => by
        have hne : idx ≠ h.nodeCount + 1 := fun heq => hnot (by simp [z₀, heq])
        rw [hkeep₁ _ (by omega) (by omega)]
        exact hinv.dead_nodes_empty idx h1 (by omega) fun h => hnot (by simp [h]),
      by simp only [↓reduceIte, hinv.created_zero]; omega,
      fun k => by
        have hb := hinv.created_step k
        simp only [List.countP_cons, show z₀.rank = 0 from rfl, decide_eq_true_eq,
          Nat.add_one_ne_zero, ↓reduceIte]
        split_ifs <;> omega,
      fun k => by
        have hb := hinv.live_rank_le k
        simp only [List.map_cons, List.sum_cons, z₀, SHTree.countRank_node,
          Option.elim_none, add_zero]
        split_ifs <;> omega,
      fun t ht => (List.mem_cons.mp ht).elim (fun h => h ▸ Nat.zero_le _) fun ht' =>
        by have := hinv.rank_le t ht'; omega,
      by simp [z₀, SHTree.allItems_node],
      fun p hp => (List.mem_cons.mp (by simpa [z₀] using hp)).elim
        (fun h => .inl ⟨congrArg Prod.fst h, Nat.le_of_eq (congrArg Prod.snd h).symm⟩)
        fun h => .inr ⟨p.2, h, le_rfl⟩⟩
  have hmeas : roots.length + (if 1 = 0 then 0 else 1) ≤ fuel := by
    have : 100 * (maxItems + 1) ≤ shFuelBound h.rankThreshold maxItems :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [one_ne_zero, ↓reduceIte]; omega
  obtain ⟨hv_bw, hsafe_bw, hfr₂, hmem₂, z_end, rem_end, nc_end, created_end, hres_bw, hnc_end,
    hinv_end, hphi_bw⟩ := combine_while_spec hinv_c hmeas hfuel_ge hf_fit
  have hz₀_rt : z₀.rootId = h.nodeCount + 1 := rfl
  rw [hz₀_rt, ← hinv.firstRoot_eq] at hv_bw hsafe_bw hres_bw hphi_bw hfr₂ hmem₂ hinv_end
  generalize hs₂ : (Memory.spec 0).clientState s₁ (boundedWhile
    (fun (_ : ℕ × ℕ × ℕ × ℕ) (a : ℕ × ℕ × ℕ × ℕ) => combineStateCont a ≠ 0) combineStep
    (h.itemBase, h.nodeBase, h.rankThreshold, fuel) fuel
    (h.nodeCount + 1, h.firstRoot, h.nodeCount + 1, 1)) = s₂ at hfr₂ hmem₂ hinv_end
  obtain ⟨hv_lk, hm_lk, hfr₃, hmem₃, hrep₃⟩ :=
    (shInsertLinkRoot_spec hinv_end).realization_of_frontier_eq
  generalize hs₃ : (Memory.spec 0).clientState s₂ (shInsertLinkRoot
    ![h.nodeBase, z_end.rootId, rem_end.head?.elim 0 SHTree.rootId]) = s₃ at hfr₃ hmem₃ hrep₃
  have hkeep₃ (a : ℕ) (ha : a < h.nodeBase + 12 * (nc₀ + 1) ∨
      h.nodeBase + 12 * (maxNodes + 1) ≤ a ∨ (a - h.nodeBase) % 12 < 9) :
      s₃.mem a = s₂.mem a := by_contra fun hne => by obtain ⟨_, _, _⟩ := hmem₃ a hne; omega
  obtain ⟨hv_sh, hm_sh, -, hsh_res, hsh_state⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w s (shInsert (h, val, origKey, fuel)) (15 + (memoryCost _ s₁ + 7))
        Set.univ fun r t => r = ⟨h.itemBase, h.nodeBase, z_end.rootId, h.itemCount + 1, nc_end,
          h.rankThreshold⟩ ∧ t = s₃ by
    unfold shInsert shInsertRaw
    dsimp only [shInsertVal, shInsertOrigKey, shInsertFuel, shInsertResItemCount,
      shInsertResNodeCount, combineStateCont, combineStateFirstRoot, combineStateNodeCount]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, bind_assoc,
      pure_bind]
    exact .call_eq (.univ_of_realization hv_init hm_init rfl hs₁) subset_rfl
      (.call_eq (.univ_of_realization hv_bw le_rfl hres_bw hs₂) subset_rfl
        (.call_eq (c₂ := 0) (.univ_of_realization hv_lk hm_lk rfl hs₃) subset_rfl
          (.pure ⟨rfl, rfl⟩))))
  refine ⟨hv_sh, ?_, ?_⟩
  · dsimp only [shInsertSafe, shInsertRawSafe, combineStateCont]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨h16, hi_fit, hn_fit, hs₁ ▸ hsafe_bw⟩
  dsimp only; rw [hsh_res, hsh_state]
  refine ⟨rfl, rfl, rfl, by dsimp only; omega, rfl, hfr₃.trans (hfr₂.trans hfr₁), fun a ha => ?_,
    z_end :: rem_end, created_end, ⟨h16, hs₃ ▸ wellFormed_clientState hinv_end.wf hv_lk,
      by dsimp; omega, hcap, hinv_end.nc_le, hinv_end.nc_max, hinv.pool_cap,
      by have := hinv_end.nc_roots_le; dsimp; omega, hfr₃ ▸ hinv_end.item_pool_lt,
      hfr₃ ▸ hinv_end.node_pool_lt, hinv.pools_disj, hinv.fits_fuel, hinv_end.nodeIds_nodup,
      hinv_end.nodeIds_range, hinv_end.itemIds_nodup, hinv_end.itemIds_range,
      fun idx h1 h2 hnot => by
        dsimp only at h2 ⊢; rw [hkeep₃ _ (by omega)]
        exact hinv_end.dead_nodes_empty idx h1 h2 hnot,
      List.forall_mem_cons.mpr ⟨hinv_end.z_valid, hinv_end.rem_valid⟩,
      fun t ht => TreeMemRep.congr (fun _ _ _ _ => by dsimp only; exact (hkeep₃ _ (by omega)).symm)
        (fun it hit _ _ => by
          have := (hinv_end.itemIds_range it.id (mem_forestItemIds ht hit)).2
          dsimp only; exact (hkeep₃ _ (by omega)).symm)
        (List.forall_mem_cons.mpr ⟨hinv_end.z_mem, hinv_end.rem_mem⟩ t ht),
      hrep₃, rfl, hinv_end.created_zero, hinv_end.created_step, hinv_end.live_rank_le,
      hinv_end.rank_le⟩, hinv_end.items_perm, hinv_end.entries_mono, ?_⟩
  · by_cases h32 : s₃.mem a = s₂.mem a
    · by_cases h21 : s₂.mem a = s₁.mem a
      · have := hmem₁ a (by rwa [h32, h21] at ha)
        simp only [Set.mem_union, Set.mem_Ico] at this; unfold InSHPool; omega
      · exact hmem₂ a h21
    · have := hmem₃ a h32; exact .inr ⟨this.1, this.2.1⟩
  · have hmq := (Nat.cast_le (α := ℚ)).mpr hm_sh
    have hz₀_phi : totalPhi h.rankThreshold (z₀ :: roots) =
        totalPhi h.rankThreshold roots + (240 * (h.rankThreshold : ℚ) + 476) := by
      simp only [totalPhi_cons h.rankThreshold, z₀, SHTree.phi, SHTree.itemPhiSum_node,
        Option.elim_none, SHTree.nodeCount_node, List.length_singleton, Nat.cast_one, one_mul,
        itemPhi_zero h.rankThreshold, add_zero, rootCredit, SHTree.rank, SHTree.left,
        SHTree.right, popDeficit, Option.isSome_none, or_self, Bool.false_eq_true, ↓reduceIte]
      ring
    push_cast at hmq
    linarith only [hmq, hphi_bw, hz₀_phi]

end Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap
