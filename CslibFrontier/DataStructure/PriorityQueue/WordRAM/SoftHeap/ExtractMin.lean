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
-- `import all` reads `Program`'s `extractPopItem`/`unlinkLinks`/`extractFixup`/`shExtractMinRaw`
-- (`shExtractMin` body), plus `Model`'s `RootListLinksOnly`, `ItemListRep.pop`, `vec*` lemmas,
-- and `Defill`'s private `defill_forest_spec`.
import all CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Program
import all CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Model
import all CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Defill
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.DataStructure.Memory.Frame
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Minimum-Extraction Specification for Word-RAM Soft Heaps

Proves `shExtractMin_spec`: extracting the item at the minimum-`ckey` root returns an
`SHExtractResult` with `origKey ≤ popKey ≤ ckey'` for all surviving entries, preserves `SHInv`
and pool framing, removes the extracted item up to multiset permutation, and satisfies
`memoryCost + totalPhi h.rankThreshold roots' ≤ totalPhi h.rankThreshold roots + 250`
independently of `h.rankThreshold`.

## Main results

* `Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap.shExtractMin_spec`: full functional
  correctness, minimality, key-monotonicity, framing, and `O(1)` amortized memory-cost
  specification for `shExtractMin`.
-/

public section

namespace Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory

private theorem suffixMinTree_key_id_congr (xs ys : List SHTree)
    (h : xs.map (fun t => (t.rootId, t.ckey)) = ys.map (fun t => (t.rootId, t.ckey))) :
    (suffixMinTree xs).elim (0, 0) (fun t => (t.rootId, t.ckey)) =
      (suffixMinTree ys).elim (0, 0) (fun t => (t.rootId, t.ckey)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with | nil => rfl | cons _ _ => simp at h
  | cons a r1 ih =>
    cases ys with
    | nil => simp at h
    | cons b r2 =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨hid, hck⟩, htail⟩
      cases r1 with
      | nil =>
        cases r2 with
        | nil => simp [suffixMinTree, hid, hck]
        | cons _ _ => simp at htail
      | cons a2 r1' =>
        cases r2 with
        | nil => simp at htail
        | cons b2 r2' =>
          have hih := ih (b2 :: r2') htail
          simp only [suffixMinTree]
          cases hsm1 : suffixMinTree (a2 :: r1') with
          | none =>
            have hsp1 := suffixMinTree_spec (a2 :: r1')
            rw [hsm1] at hsp1
            simp at hsp1
          | some sm1 =>
            have hsp2 := suffixMinTree_spec (b2 :: r2')
            cases hsm2 : suffixMinTree (b2 :: r2') with
            | none => rw [hsm2] at hsp2; simp at hsp2
            | some sm2 =>
              rw [hsm1, hsm2] at hih
              simp only [Option.elim_some, Prod.mk.injEq] at hih
              rcases hih with ⟨hsm_id, hsm_ck⟩
              dsimp only
              rw [hck, hsm_ck]
              split_ifs <;> simp [hid, hck, hsm_id, hsm_ck]

/-- `suffixMinTree` picks a root of the same id from two root lists with the same ids and
keys. -/
private theorem suffixMinTree_rootId_congr {xs ys : List SHTree}
    (h : xs.map (fun t => (t.rootId, t.ckey)) = ys.map (fun t => (t.rootId, t.ckey))) :
    (suffixMinTree xs).elim 0 SHTree.rootId = (suffixMinTree ys).elim 0 SHTree.rootId := by
  have := congrArg Prod.fst (suffixMinTree_key_id_congr xs ys h)
  revert this
  cases suffixMinTree xs <;> cases suffixMinTree ys <;> exact id

private theorem RootListRep.replace_mid {nodeBase prev : ℕ} {mem : ℕ → ℕ}
    {pre suf : List SHTree} {x x' : SHTree}
    (hrt : x'.rootId = x.rootId) (hrk : x'.rank = x.rank) (hck : x'.ckey = x.ckey)
    (hrep : RootListRep nodeBase mem prev (pre ++ [x] ++ suf)) :
    RootListRep nodeBase mem prev (pre ++ [x'] ++ suf) := by
  induction pre generalizing prev with
  | nil =>
    rcases hrep with ⟨h1, h2, h3, h4, h5⟩
    simp only [List.nil_append, List.singleton_append] at h1 h4 h5 ⊢
    refine ⟨fun u hu => by rw [hrk]; exact h1 u hu, by rw [hrt]; exact h2,
      by rw [hrt]; exact h3, ?_, by rw [hrt]; exact h5⟩
    rw [hrt, suffixMinTree_rootId_congr (ys := x :: suf) (by simp [hrt, hck])]; exact h4
  | cons a rest ih =>
    rcases hrep with ⟨h1, h2, h3, h4, h5⟩
    change RootListRep nodeBase mem prev (a :: (rest ++ [x'] ++ suf))
    refine ⟨fun u hu => ?_, h2, ?_, ?_, ih h5⟩
    · simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with (hr | rfl) | hs
      · exact h1 u (by simp [hr])
      · rw [hrk]; exact h1 x (by simp)
      · exact h1 u (by simp [hs])
    · rw [h3]; cases rest <;> simp [hrt]
    · rw [suffixMinTree_rootId_congr (ys := a :: (rest ++ [x] ++ suf)) (by simp [hrt, hck])]
      exact h4

private theorem SHTree.Valid.ckey_le_allEntries {rt lb : ℕ} {t : SHTree} (ht : t.Valid rt lb) :
    ∀ p ∈ t.allEntries, t.ckey ≤ p.2 := by
  cases t with
  | node id r ck items l r' =>
    rcases ht with ⟨_, _, _, _, _, _, _, hl, _, hr⟩
    intro p hp
    simp only [SHTree.allEntries_node, List.mem_append, List.mem_map] at hp
    rcases hp with (⟨it, _, rfl⟩ | hL) | hR
    · exact le_rfl
    · cases l with
      | none => simp at hL
      | some c => exact (hl c rfl).lb_le_allEntries p hL
    · cases r' with
      | none => simp at hR
      | some c => exact (hr c rfl).lb_le_allEntries p hR

private theorem RootListRep.split_append {nodeBase prev : ℕ} {mem : ℕ → ℕ}
    {pre suf : List SHTree} (hrep : RootListRep nodeBase mem prev (pre ++ suf)) :
    RootListLinksOnly nodeBase mem prev suf pre ∧
      RootListRep nodeBase mem (pre.getLast?.elim prev SHTree.rootId) suf := by
  induction pre generalizing prev with
  | nil => exact ⟨trivial, hrep⟩
  | cons a rest ih =>
    rcases hrep with ⟨hrk, h9, h10, _, hrest⟩
    have hih := ih hrest
    refine ⟨⟨hrk, h9, h10, hih.1⟩, ?_⟩
    have hlast : (a :: rest).getLast?.elim prev SHTree.rootId =
        rest.getLast?.elim a.rootId SHTree.rootId := by cases rest <;> rfl
    rw [hlast]
    exact hih.2

private theorem RootListRep.suffixMin_eq {nodeBase prev : ℕ} {mem : ℕ → ℕ}
    {roots : List SHTree} (hne : roots ≠ []) (hrep : RootListRep nodeBase mem prev roots) :
    mem (nodeBase + 12 * (roots.head?.elim 0 SHTree.rootId) + 11) =
      (suffixMinTree roots).elim 0 SHTree.rootId := by
  cases roots with
  | nil => contradiction
  | cons t rest => exact hrep.2.2.2.1

private theorem RootListLinksOnly.skip_second {nodeBase prev : ℕ} {mem : ℕ → ℕ}
    {u x : SHTree} {suf pre : List SHTree}
    (h : RootListLinksOnly nodeBase mem prev (u :: x :: suf) pre) :
    RootListLinksOnly nodeBase mem prev (u :: suf) pre := by
  induction pre generalizing prev with
  | nil => trivial
  | cons a rest ih =>
    rcases h with ⟨hrk, h9, h10, hrest⟩
    refine ⟨fun v hv => hrk v ?_, h9, ?_, ih hrest⟩
    · simp only [List.mem_append, List.mem_cons] at hv ⊢
      rcases hv with h1 | rfl | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr h2))
    · cases rest with
      | nil => simpa using h10
      | cons b rest2 => simpa using h10

private theorem RootListLinksOnly.replace_head {nodeBase prev : ℕ} {mem : ℕ → ℕ}
    {x x' : SHTree} {suf pre : List SHTree}
    (hroot : x'.rootId = x.rootId) (hrk : x'.rank = x.rank)
    (h : RootListLinksOnly nodeBase mem prev (x :: suf) pre) :
    RootListLinksOnly nodeBase mem prev (x' :: suf) pre := by
  induction pre generalizing prev with
  | nil => trivial
  | cons a rest ih =>
    rcases h with ⟨ha_rk, h9, h10, hrest⟩
    refine ⟨fun v hv => ?_, h9, ?_, ih hrest⟩
    · simp only [List.mem_append, List.mem_cons] at hv
      rcases hv with h1 | rfl | h2
      · exact ha_rk v (List.mem_append_left _ h1)
      · rw [hrk]; exact ha_rk x (by simp)
      · exact ha_rk v (by simp [h2])
    · cases rest with
      | nil => simpa [hroot] using h10
      | cons b rest2 => simpa using h10

/-- A root of a soft heap has a positive id whose node slot lies below the frontier. -/
private theorem SHInv.root_slot {w ic₀ nc₀ maxItems maxNodes : ℕ} {h : SHHandle}
    {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) {t : SHTree} (ht : t ∈ roots) :
    0 < t.rootId ∧ h.nodeBase + 12 * t.rootId + 11 < s.frontier := by
  have := hinv.nodeIds_range t.rootId (mem_forestNodeIds ht t.rootId_mem_nodeIds)
  have := hinv.nc_max
  have := hinv.node_pool_lt
  omega

/-- Every item of a root of a soft heap has an id at most `maxItems`. -/
private theorem SHInv.item_le {w ic₀ nc₀ maxItems maxNodes : ℕ} {h : SHHandle}
    {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) {t : SHTree} (ht : t ∈ roots)
    {it : SHItem} (hit : it ∈ t.allItems) : it.id ≤ maxItems :=
  (hinv.itemIds_range it.id (mem_forestItemIds ht hit)).2.trans hinv.ic_max

/-- The cells of the node of a root of a soft heap lie in its node pool. -/
private theorem SHInv.root_cell_inPool {w ic₀ nc₀ maxItems maxNodes : ℕ} {h : SHHandle}
    {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s) {t : SHTree} (ht : t ∈ roots)
    {j : ℕ} (hj : j < 12) : InSHPool ic₀ nc₀ maxItems maxNodes h (h.nodeBase + 12 * t.rootId + j) :=
  have := hinv.nodeIds_range t.rootId (mem_forestNodeIds ht t.rootId_mem_nodeIds)
  have := hinv.nc_max
  .inr ⟨by omega, by omega⟩

private theorem extractPopItem_spec {rt w itemBase nodeBase id r ck : ℕ}
    {it₀ : SHItem} {rest : List SHItem} {l r' : Option SHTree} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hx_mem : TreeMemRep rt itemBase nodeBase s.mem (.node id r ck (it₀ :: rest) l r'))
    (hx_lt : nodeBase + 12 * id + 11 < s.frontier)
    (hit_lt : itemBase + 3 * it₀.id + 2 < s.frontier)
    (hnd : (SHTree.node id r ck (it₀ :: rest) l r').nodeIds.Nodup)
    (hdisj : ∀ it ∈ (SHTree.node id r ck (it₀ :: rest) l r').allItems, ∀ j < 12, ∀ k < 3,
      nodeBase + 12 * id + j ≠ itemBase + 3 * it.id + k) :
    let d : Fin 3 → ℕ := ![itemBase, nodeBase, id]
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (extractPopItem d)) ∧
    memoryCost (extractPopItem d) s ≤ 8 ∧
    (Memory.spec 0).clientResult s (extractPopItem d) = (it₀.val, ck) ∧
    let s' := (Memory.spec 0).clientState s (extractPopItem d)
    s'.frontier = s.frontier ∧
    (∀ a, s'.mem a ≠ s.mem a →
      ∃ id' j', (id' = id ∧ 3 ≤ j' ∧ j' ≤ 5) ∧ j' < 12 ∧ a = nodeBase + 12 * id' + j') ∧
    TreeMemRep rt itemBase nodeBase s'.mem (.node id r ck rest l r') ∧
    (rest = [] → s'.mem (nodeBase + 12 * id + 4) = 0) := by
  have hck := hx_mem.ckey_eq
  have hrk := hx_mem.rank_eq
  have htgt := hx_mem.target_eq
  have hsz := hx_mem.size_eq
  obtain ⟨hhead, hit0, -, hrest_il⟩ := ItemListRep.pop hx_mem.items_rep
  dsimp only [SHTree.rootId, SHTree.ckey, SHTree.rank, SHTree.items, List.length_cons] at *
  have hnxt_fit : Fits w (s.mem (itemBase + 3 * it₀.id + 2)) := hwf.mem_fits _
  have hsz_fit : Fits w (rest.length + 1 - 1) := (hsz ▸ hwf.mem_fits _).of_le (by omega)
  have hft : Memory.FramedTriple w s (extractPopItem ![itemBase, nodeBase, id]) 8
      {a | a = nodeBase + 12 * id + 3 ∨ a = nodeBase + 12 * id + 4 ∨ a = nodeBase + 12 * id + 5}
      fun res t => t.frontier = s.frontier ∧ res = (it₀.val, ck) ∧
        t.mem (nodeBase + 12 * id + 3) = rest.length ∧
        t.mem (nodeBase + 12 * id + 4) = s.mem (itemBase + 3 * it₀.id + 2) ∧
        t.mem (nodeBase + 12 * id + 5) = if s.mem (itemBase + 3 * it₀.id + 2) = 0 then 0
          else s.mem (nodeBase + 12 * id + 5) := by
    unfold extractPopItem
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    framed_triple [hck, hhead, hsz, hit0]
    all_goals refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> simp only [Function.update_apply] <;> split_ifs <;>
      omega
  obtain ⟨hv, hm, hfr, hframe, hres, h3, h4, h5⟩ := FramedTriple.realization_of_frontier_eq hft
  have hmod : ∀ a,
      ((Memory.spec 0).clientState s (extractPopItem ![itemBase, nodeBase, id])).mem a ≠ s.mem a →
      ∃ id' j', (id' = id ∧ 3 ≤ j' ∧ j' ≤ 5) ∧ j' < 12 ∧ a = nodeBase + 12 * id' + j' := by
    intro a h
    rcases hframe a h with rfl | rfl | rfl
    · exact ⟨id, 3, ⟨rfl, by decide, by decide⟩, by decide, rfl⟩
    · exact ⟨id, 4, ⟨rfl, by decide, by decide⟩, by decide, rfl⟩
    · exact ⟨id, 5, ⟨rfl, by decide, by decide⟩, by decide, rfl⟩
  have hchild (c : SHTree) (hc : l = some c ∨ r' = some c) :
      TreeMemRep rt itemBase nodeBase
        ((Memory.spec 0).clientState s (extractPopItem ![itemBase, nodeBase, id])).mem c := by
    have hnot := SHTree.nodeIds_head_not_mem hnd
    refine TreeMemRep.of_mod_disjoint hframe (fun nid hnid j hj h => ?_)
      (fun it hit k hk h => ?_) (hc.elim (hx_mem.left_mem c) (hx_mem.right_mem c))
    · have : nid = id := by rcases h with h | h | h <;> omega
      rcases hc with rfl | rfl <;> simp [this ▸ hnid] at hnot
    · have hit' : it ∈ (SHTree.node id r ck (it₀ :: rest) l r').allItems := by
        rcases hc with rfl | rfl <;> simp [SHTree.allItems_node, hit]
      rcases h with h | h | h <;> exact hdisj it hit' _ (by decide) k hk h.symm
  refine ⟨hv, hm, hres, hfr, hmod, .node hx_mem.rootId_ne
      ((Nat.add_zero _ ▸ node_cell_eq_of_mod hmod (id := id) (j := 0) (by decide)
        (by omega)).trans hck)
      ((node_cell_eq_of_mod hmod (id := id) (j := 1) (by decide) (by omega)).trans hrk)
      ((node_cell_eq_of_mod hmod (id := id) (j := 2) (by decide) (by omega)).trans htgt) h3 ?_
      ((node_cell_eq_of_mod hmod (by decide) (by omega)).trans hx_mem.left_eq)
      ((node_cell_eq_of_mod hmod (by decide) (by omega)).trans hx_mem.right_eq)
      (fun c hc => hchild c (.inl hc)) (fun c hc => hchild c (.inr hc)),
    fun hr => h4 ▸ (hr ▸ hrest_il).1⟩
  rw [h4, h5]
  refine ItemListRep.congr (fun it hit k hk => by_contra fun hne => ?_) hrest_il
  obtain ⟨_, j', ⟨rfl, _⟩, hj', heq⟩ := hmod _ (Ne.symm hne)
  exact hdisj it (by simp [SHTree.allItems_node, hit]) j' hj' k hk heq.symm

private theorem unlinkLinks_spec {w nodeBase : ℕ} {s : Memory.State}
    {pre suf : List SHTree} {x : SHTree} (hwf : Memory.WellFormed w s)
    (hrep : RootListRep nodeBase s.mem 0 (pre ++ [x] ++ suf))
    (hinfo : ∀ t ∈ pre ++ [x] ++ suf, 0 < t.rootId ∧ nodeBase + 12 * t.rootId + 11 < s.frontier)
    (hnd : ((pre ++ [x] ++ suf).map SHTree.rootId).Nodup) :
    Memory.FramedTriple w s
      (unlinkLinks ![nodeBase, (pre ++ [x] ++ suf).head?.elim 0 SHTree.rootId, x.rootId]) 4
      {a | ∃ t ∈ pre ++ suf, ∃ j, (j = 9 ∨ j = 10 ∨ j = 11) ∧ a = nodeBase + 12 * t.rootId + j}
      fun r t => t.frontier = s.frontier ∧
        r = ((pre ++ suf).head?.elim 0 SHTree.rootId, pre.getLast?.elim 0 SHTree.rootId) ∧
        RootListLinksOnly nodeBase t.mem 0 suf pre ∧
        RootListRep nodeBase t.mem (pre.getLast?.elim 0 SHTree.rootId) suf := by
  have hrep' := hrep
  rw [List.append_assoc] at hrep'
  obtain ⟨hpre_links, hx_rk, hx9, hx10, -, hsuf_rep⟩ := RootListRep.split_append hrep'
  have hx_lt := (hinfo x (by simp)).2
  set P := pre.getLast?.elim 0 SHTree.rootId with hP
  set N := suf.head?.elim 0 SHTree.rootId with hN
  have hP_lt : P ≠ 0 → nodeBase + 12 * P + 11 < s.frontier ∧
      (pre ++ [x] ++ suf).head?.elim 0 SHTree.rootId = (pre ++ suf).head?.elim 0 SHTree.rootId := by
    rcases List.eq_nil_or_concat' pre with rfl | ⟨pre', u, rfl⟩
    · simp [hP]
    · intro _; simp only [hP, List.getLast?_concat, Option.elim_some]
      exact ⟨(hinfo u (by simp)).2, by cases pre' <;> rfl⟩
  have hP0 : P = 0 → N = (pre ++ suf).head?.elim 0 SHTree.rootId := by
    rcases List.eq_nil_or_concat' pre with rfl | ⟨pre', u, rfl⟩
    · simp [hN]
    · simp only [hP, List.getLast?_concat, Option.elim_some]
      have := (hinfo u (by simp)).1; omega
  have hN_lt : N ≠ 0 → nodeBase + 12 * N + 11 < s.frontier := by
    cases suf with | nil => simp [hN] | cons r0 _ => exact fun _ => (hinfo r0 (by simp)).2
  have hPfit : Fits w P := hx9 ▸ hwf.mem_fits _
  replace hx10 : s.mem (nodeBase + 12 * x.rootId + 10) = N := by simpa using hx10
  have hNfit : Fits w N := hx10 ▸ hwf.mem_fits _
  have hft : Memory.FramedTriple w s
      (unlinkLinks ![nodeBase, (pre ++ [x] ++ suf).head?.elim 0 SHTree.rootId, x.rootId]) 4
      {a | (N ≠ 0 ∧ a = nodeBase + 12 * N + 9) ∨ (P ≠ 0 ∧ a = nodeBase + 12 * P + 10)}
      fun r t => t.frontier = s.frontier ∧ r = ((pre ++ suf).head?.elim 0 SHTree.rootId, P) ∧
        (N ≠ 0 → t.mem (nodeBase + 12 * N + 9) = P) ∧
        (P ≠ 0 → t.mem (nodeBase + 12 * P + 10) = N) := by
    unfold unlinkLinks
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    framed_triple [hx9, hx10]
    all_goals refine ⟨rfl, Prod.ext ?_ (by omega), fun _ => ?_, fun _ => ?_⟩
    all_goals first
      | exact (hP_lt ‹_›).2
      | exact hP0 (by omega)
      | ((try simp only [Function.update_apply]); (try split_ifs) <;> omega)
  have hN_some : N ≠ 0 → ∃ r0, suf.head? = some r0 ∧ N = r0.rootId := by cases suf <;> simp [hN]
  have hP_some : P ≠ 0 → ∃ u, pre.getLast? = some u ∧ P = u.rootId := by
    cases h : pre.getLast? <;> simp [hP, h]
  obtain ⟨hnd_pre, hnd_suf, hsep⟩ := List.nodup_append.mp
    (by simpa using hnd : (pre.map SHTree.rootId ++ x.rootId :: suf.map SHTree.rootId).Nodup)
  have hsepN : ∀ t ∈ pre, N ≠ 0 → t.rootId ≠ N := fun t ht hN0 => by
    obtain ⟨r0, hr0, hNr⟩ := hN_some hN0
    exact hNr ▸ hsep _ (List.mem_map_of_mem ht) _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_of_head? hr0)))
  have hsepP : ∀ t ∈ suf, P ≠ 0 → t.rootId ≠ P := fun t ht hP0 => by
    obtain ⟨u, hu, hPu⟩ := hP_some hP0
    exact hPu ▸ (hsep _ (List.mem_map_of_mem (List.mem_of_getLast? hu)) _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))).symm
  obtain ⟨r, t, hr_eq, ht_eq, hft_eq, -, hfr, hres, hB, hC⟩ := hft.exists_eq
  obtain ⟨-, -, -, hmem_t, -⟩ := hft.realization_of_frontier_eq
  rw [ht_eq] at hmem_t
  have hmod_n : ∀ a, t.mem a ≠ s.mem a →
      ∃ id' j', ((N ≠ 0 ∧ id' = N ∧ j' = 9) ∨ (P ≠ 0 ∧ id' = P ∧ j' = 10)) ∧ j' < 12 ∧
        a = nodeBase + 12 * id' + j' := fun a ha =>
    (hmem_t a ha).elim
      (fun ⟨hN0, he⟩ => ⟨N, 9, .inl ⟨hN0, rfl, rfl⟩, by decide, he⟩)
      (fun ⟨hP0, he⟩ => ⟨P, 10, .inr ⟨hP0, rfl, rfl⟩, by decide, he⟩)
  refine hft_eq.call_eq_tail (fun a ha => ?_) ⟨hfr, hres, ?_, ?_⟩
  · rcases ha with ⟨hN0, rfl⟩ | ⟨hP0, rfl⟩
    · obtain ⟨r0, hr0, hNr⟩ := hN_some hN0
      exact ⟨r0, List.mem_append_right _ (List.mem_of_head? hr0), 9, .inl rfl, by rw [hNr]⟩
    · obtain ⟨u, hu, hPu⟩ := hP_some hP0
      exact ⟨u, List.mem_append_left _ (List.mem_of_getLast? hu), 10, .inr (.inl rfl), by rw [hPu]⟩
  · rcases List.eq_nil_or_concat' pre with rfl | ⟨pre', u, rfl⟩
    · trivial
    · obtain ⟨hpre', hu_rk, hu9, -⟩ := rootListLinksOnly_snoc.mp hpre_links
      have hPu : P = u.rootId := by simp [hP]
      have hu0 := (hinfo u (by simp)).1
      have hsepu : ∀ v ∈ pre', v.rootId ≠ u.rootId := fun v hv =>
        (List.nodup_append.mp (by simpa using hnd_pre :
          (pre'.map SHTree.rootId ++ [u.rootId]).Nodup)).2.2 _ (List.mem_map_of_mem hv) _
          (List.mem_singleton_self _)
      refine rootListLinksOnly_snoc.mpr ⟨RootListLinksOnly.of_mod_nodes hmod_n
          (fun v hv j hj hP' => by
            rcases hP' with ⟨hN0, heq, _⟩ | ⟨_, heq, _⟩
            · exact hsepN v (by simp [hv]) hN0 heq
            · exact hsepu v hv (hPu ▸ heq)) hpre'.skip_second,
        fun v hv => (hu_rk x (by simp)).trans (hx_rk v hv),
        (node_cell_eq_of_mod hmod_n (by decide) fun h =>
          h.elim (fun ⟨hN0, heq, _⟩ => hsepN u (by simp) hN0 heq) (by omega)).trans hu9,
        hPu ▸ hC (by omega)⟩
  · cases suf with
    | nil => trivial
    | cons r0 suf' =>
      obtain ⟨hr0_rk, -, hr0_10, hr0_11, htail⟩ := hsuf_rep
      have hr0 := (hinfo r0 (by simp)).1
      have hsepr0 : ∀ v ∈ suf', v.rootId ≠ r0.rootId := fun v hv h =>
        (List.nodup_cons.mp (List.nodup_cons.mp hnd_suf).2).1 (h ▸ List.mem_map_of_mem hv)
      refine ⟨hr0_rk, hB hr0.ne',
        (node_cell_eq_of_mod hmod_n (by decide) fun h =>
          h.elim (by omega) fun ⟨hP0, heq, _⟩ => hsepP r0 (by simp) hP0 heq).trans hr0_10,
        (node_cell_eq_of_mod hmod_n (by decide) (by omega)).trans hr0_11,
        RootListRep.of_mod_nodes hmod_n (fun v hv j _ _ h =>
          h.elim (fun ⟨_, heq, _⟩ => hsepr0 v hv heq)
            fun ⟨hP0, heq, _⟩ => hsepP v (by simp [hv]) hP0 heq) htail⟩

private theorem extractUnlinkLeaf_spec {w nodeBase fuel : ℕ} {s : Memory.State}
    {pre suf : List SHTree} {x : SHTree}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hrep : RootListRep nodeBase s.mem 0 (pre ++ [x] ++ suf))
    (hinfo : ∀ t ∈ pre ++ [x] ++ suf, s.mem (nodeBase + 12 * t.rootId) = t.ckey ∧
      0 < t.rootId ∧ nodeBase + 12 * t.rootId + 11 < s.frontier)
    (hnd : ((pre ++ [x] ++ suf).map SHTree.rootId).Nodup)
    (hfuel : pre.length ≤ fuel) :
    let d : Fin 4 → ℕ :=
      ![nodeBase, (pre ++ [x] ++ suf).head?.elim 0 SHTree.rootId, x.rootId, fuel]
    extractUnlinkLeafSafe w d s ∧
    Memory.FramedTriple w s (extractUnlinkLeaf d) (4 + 6 * pre.length)
      {a | ∃ t ∈ pre ++ suf, ∃ j, (j = 9 ∨ j = 10 ∨ j = 11) ∧ a = nodeBase + 12 * t.rootId + j}
      fun r t => t.frontier = s.frontier ∧ r = (pre ++ suf).head?.elim 0 SHTree.rootId ∧
        RootListRep nodeBase t.mem 0 (pre ++ suf) := by
  obtain ⟨_, s₁, hres_u, hs₁, hft_u, hmod_u, ⟨hfr_u, rfl, hlinks_u, hsuf_u⟩, hwf₁⟩ :=
    ((unlinkLinks_spec hwf hrep (fun t ht => (hinfo t ht).2) hnd).wellFormed hwf).exists_eq
  have hinfo₁ : ∀ t ∈ pre ++ suf, s₁.mem (nodeBase + 12 * t.rootId) = t.ckey ∧ 0 < t.rootId ∧
      nodeBase + 12 * t.rootId + 11 < s₁.frontier := fun t ht => by
    have h0 := hinfo t (mem_append_mid_of_mem ht)
    refine ⟨(hmod_u.mem_eq_of_not_mem (by omega) fun ⟨_, _, j, hj, heq⟩ => by omega).trans h0.1,
      h0.2.1, hfr_u ▸ h0.2.2⟩
  have hnd₁ : ((pre ++ suf).map SHTree.rootId).Nodup :=
    (((List.sublist_cons_self x suf).append_left pre).map _).nodup (by simpa using hnd)
  obtain ⟨hsafe_s, hft_s⟩ := updateSuffixMinUp_spec h16 hwf₁ hlinks_u hsuf_u hinfo₁ hnd₁ hfuel
  refine ⟨?_, ?_⟩
  · dsimp only [extractUnlinkLeafSafe]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hres_u, hs₁]
    exact ⟨h16, hsafe_s⟩
  unfold extractUnlinkLeaf
  simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine hft_u.call_eq (c₂ := 6 * pre.length) subset_rfl ?_
  exact hft_s.call (c₂ := 0)
    (fun a ⟨t, ht, ha⟩ => ⟨t, List.mem_append_left _ ht, 11, .inr (.inr rfl), ha⟩)
    fun _ _ ⟨hfr_s, hrep_s⟩ _ => .pure ⟨hfr_s.trans hfr_u, rfl, hrep_s⟩

/-- After the head item of the middle root `x` is popped (changing only cells `+3..+5` of `x`),
the forest with `x` replaced by the popped tree keeps `ForestPoolIds`. -/
private theorem popItem_forestPoolIds {w ic₀ nc₀ maxItems maxNodes xId xRank xCk : ℕ}
    {it₀ : SHItem} {restIt : List SHItem} {xLeft xRight : Option SHTree}
    {h : SHHandle} {pre suf : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    {mem₁ : ℕ → ℕ}
    (hinv₀ : SHInv w ic₀ nc₀ maxItems maxNodes h
      (pre ++ [.node xId xRank xCk (it₀ :: restIt) xLeft xRight] ++ suf) created s)
    (hmod : ∀ a, mem₁ a ≠ s.mem a →
      ∃ id' j', (id' = xId ∧ 3 ≤ j' ∧ j' ≤ 5) ∧ j' < 12 ∧ a = h.nodeBase + 12 * id' + j') :
    ForestPoolIds nc₀ h.nodeCount ic₀ h.itemCount h.nodeBase
      (pre ++ [.node xId xRank xCk restIt xLeft xRight] ++ suf) mem₁ := by
  have hnd_ids : forestNodeIds (pre ++ [.node xId xRank xCk restIt xLeft xRight] ++ suf) =
      forestNodeIds (pre ++ [.node xId xRank xCk (it₀ :: restIt) xLeft xRight] ++ suf) := by simp
  have hsub : (SHTree.node xId xRank xCk restIt xLeft xRight).itemIds.Sublist
      (SHTree.node xId xRank xCk (it₀ :: restIt) xLeft xRight).itemIds := by
    simp only [SHTree.itemIds_node, List.map_cons]
    exact ((List.sublist_cons_self _ _).append_right _).append_right _
  have hsub_f : (forestItemIds (pre ++ [.node xId xRank xCk restIt xLeft xRight] ++ suf)).Sublist
      (forestItemIds (pre ++ [.node xId xRank xCk (it₀ :: restIt) xLeft xRight] ++ suf)) := by
    simp only [forestItemIds_append, forestItemIds_cons, forestItemIds_nil, List.append_nil]
    exact ((List.Sublist.refl _).append hsub).append (List.Sublist.refl _)
  refine ⟨hnd_ids ▸ hinv₀.nodeIds_nodup, fun id hid => hinv₀.nodeIds_range id (hnd_ids ▸ hid),
    hsub_f.nodup hinv₀.itemIds_nodup, fun id hid => hinv₀.itemIds_range id (hsub_f.mem hid),
    fun idx h1 h2 hnot => ?_⟩
  rw [hnd_ids] at hnot
  have hne_x : idx ≠ xId := fun he => hnot (by simp [he])
  rw [node_cell_eq_of_mod hmod (by decide) (by omega), hinv₀.dead_nodes_empty idx h1 h2 hnot]

private theorem forall_mem_replace_mid {P : SHTree → Prop} {pre suf : List SHTree} {x' : SHTree}
    (hother : ∀ t ∈ pre ++ suf, P t) (hx' : P x') :
    ∀ t ∈ pre ++ [x'] ++ suf, P t := by
  intro t ht
  rcases List.mem_append.mp ht with hpx | hs
  · rcases List.mem_append.mp hpx with hp | hx1
    · exact hother t (List.mem_append_left _ hp)
    · rw [List.mem_singleton.mp hx1]; exact hx'
  · exact hother t (List.mem_append_right _ hs)

private theorem shInv_replace_mid {w ic₀ nc₀ maxItems maxNodes : ℕ}
    {h : SHHandle} {pre suf : List SHTree} {x x' : SHTree} {created : ℕ → ℕ}
    {s s_out : Memory.State}
    (hinv₀ : SHInv w ic₀ nc₀ maxItems maxNodes h (pre ++ [x] ++ suf) created s)
    (hwf_out : Memory.WellFormed w s_out) (hfr_out : s_out.frontier = s.frontier)
    (hids : ForestPoolIds nc₀ h.nodeCount ic₀ h.itemCount h.nodeBase (pre ++ [x'] ++ suf)
      s_out.mem)
    (hx'_val : x'.Valid h.rankThreshold 0)
    (hother_mem : ∀ t ∈ pre ++ suf, TreeMemRep h.rankThreshold h.itemBase h.nodeBase s_out.mem t)
    (hx'_mem : TreeMemRep h.rankThreshold h.itemBase h.nodeBase s_out.mem x')
    (hrl : RootListRep h.nodeBase s_out.mem 0 (pre ++ [x'] ++ suf))
    (hfirst : h.firstRoot = (pre ++ [x'] ++ suf).head?.elim 0 SHTree.rootId)
    (hx'_rk : x'.rank = x.rank) (hcrk : ∀ k, x'.countRank k ≤ x.countRank k) :
    SHInv w ic₀ nc₀ maxItems maxNodes h (pre ++ [x'] ++ suf) created s_out := by
  have hx_in : x ∈ pre ++ [x] ++ suf := by simp
  refine ⟨hinv₀.fits16, hwf_out, hinv₀.ic_le, hinv₀.ic_max, hinv₀.nc_le, hinv₀.nc_max,
    hinv₀.pool_cap, ?_, hfr_out ▸ hinv₀.item_pool_lt, hfr_out ▸ hinv₀.node_pool_lt,
    hinv₀.pools_disj, hinv₀.fits_fuel, hids.nodeIds_nodup, hids.nodeIds_range, hids.itemIds_nodup,
    hids.itemIds_range, hids.dead_nodes_empty,
    ?_, forall_mem_replace_mid hother_mem hx'_mem, hrl, hfirst, hinv₀.created_zero, ?_, ?_, ?_⟩
  · have := hinv₀.nc_roots_le; simp only [List.length_append] at this ⊢; omega
  · exact forall_mem_replace_mid
      (fun t ht => hinv₀.trees_valid t (mem_append_mid_of_mem ht)) hx'_val
  · intro k
    have hc := hinv₀.created_step k
    have hmid : [x'].countP (fun t => decide (t.rank = k)) =
        [x].countP (fun t => decide (t.rank = k)) := by simp only [List.countP_singleton, hx'_rk]
    have hcnt : (pre ++ [x'] ++ suf).countP (fun t => decide (t.rank = k)) =
        (pre ++ [x] ++ suf).countP (fun t => decide (t.rank = k)) := by
      simp only [List.countP_append, hmid]
    omega
  · intro k
    have hl := hinv₀.live_rank_le k; have hck := hcrk k
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero] at hl ⊢
    omega
  · exact forall_mem_replace_mid (fun t ht => hinv₀.rank_le t (mem_append_mid_of_mem ht))
      (hx'_rk ▸ hinv₀.rank_le x hx_in)

/-- The prefix length plus one fits under any fuel at least `shFuelBound`. -/
private theorem SHInv.pre_length_add_one_le_fuel {w ic₀ nc₀ maxItems maxNodes fuel : ℕ}
    {h : SHHandle} {pre suf : List SHTree} {x : SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h (pre ++ [x] ++ suf) created s)
    (hfuel : shFuelBound h.rankThreshold maxItems ≤ fuel) :
    pre.length + 1 ≤ fuel := by
  have hp_le := rootList_pre_length_le_rank hinv.rootList.pairwise_rank
  have hxr := hinv.rank_le x (by simp)
  have hle_fuel : 100 * (maxItems + 1) ≤ shFuelBound h.rankThreshold maxItems :=
    Nat.mul_le_mul_right _ (by omega)
  have := hinv.nc_roots_le; have := hinv.ic_max; have := hinv.ic_le; omega

/-- Shared postcondition of `extractFixup` across the emptied-leaf, refilled-non-leaf, and
no-op branches. -/
private def ExtractFixupPost (w ic₀ nc₀ maxItems maxNodes fuel xId : ℕ)
    (h : SHHandle) (pre suf : List SHTree) (x xPop : SHTree) (created : ℕ → ℕ)
    (s₁ : Memory.State) : Prop :=
  let d : Fin 5 → ℕ := ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel]
  (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ (extractFixup d)) ∧
  extractFixupSafe w d s₁ ∧
  let nf := (Memory.spec 0).clientResult s₁ (extractFixup d)
  let s₂ := (Memory.spec 0).clientState s₁ (extractFixup d)
  s₂.frontier = s₁.frontier ∧
  (∀ a, s₂.mem a ≠ s₁.mem a → InSHPool ic₀ nc₀ maxItems maxNodes h a) ∧
  ∃ roots',
    SHInv w ic₀ nc₀ maxItems maxNodes
      ⟨h.itemBase, h.nodeBase, nf, h.itemCount, h.nodeCount, h.rankThreshold⟩
      roots' created s₂ ∧
    (forestItems roots').Perm (forestItems (pre ++ [xPop] ++ suf)) ∧
    (∀ p ∈ forestEntries roots',
      ∃ c₀, (p.1, c₀) ∈ forestEntries (pre ++ [xPop] ++ suf) ∧ c₀ ≤ p.2) ∧
    (memoryCost (extractFixup d) s₁ : ℚ) + totalPhi h.rankThreshold roots' ≤
      totalPhi h.rankThreshold (pre ++ [x] ++ suf) + 70

private theorem extractFixup_leaf_nil_spec {w ic₀ nc₀ maxItems maxNodes fuel xId xRank xCk : ℕ}
    {it₀ : SHItem} {h : SHHandle} {pre suf : List SHTree} {created : ℕ → ℕ}
    {s s₁ : Memory.State}
    (hinv₀ : SHInv w ic₀ nc₀ maxItems maxNodes h
      (pre ++ [.node xId xRank xCk [it₀] none none] ++ suf) created s)
    (hfr₁ : s₁.frontier = s.frontier) (hwf₁ : Memory.WellFormed w s₁)
    (hmod₁ : ∀ a, s₁.mem a ≠ s.mem a →
      ∃ id' j', (id' = xId ∧ 3 ≤ j' ∧ j' ≤ 5) ∧ j' < 12 ∧ a = h.nodeBase + 12 * id' + j')
    (hother_mem₁ : ∀ t ∈ pre ++ suf, TreeMemRep h.rankThreshold h.itemBase h.nodeBase s₁.mem t)
    (hrl₁ : RootListRep h.nodeBase s₁.mem 0
      (pre ++ [.node xId xRank xCk [it₀] none none] ++ suf))
    (hnd_roots :
      ((pre ++ [SHTree.node xId xRank xCk [it₀] none none] ++ suf).map SHTree.rootId).Nodup)
    (hinfo₁ : ∀ t ∈ pre ++ [.node xId xRank xCk [it₀] none none] ++ suf,
      s₁.mem (h.nodeBase + 12 * t.rootId) = t.ckey ∧ 0 < t.rootId ∧
      h.nodeBase + 12 * t.rootId + 11 < s₁.frontier)
    (hxPop_mem : TreeMemRep h.rankThreshold h.itemBase h.nodeBase s₁.mem
      (.node xId xRank xCk [] none none))
    (hxPop_head_nil : s₁.mem (h.nodeBase + 12 * xId + 4) = 0)
    (hfuel_ge : shFuelBound h.rankThreshold maxItems ≤ fuel) :
    ExtractFixupPost w ic₀ nc₀ maxItems maxNodes fuel xId h pre suf
      (.node xId xRank xCk [it₀] none none) (.node xId xRank xCk [] none none) created s₁ := by
  let x : SHTree := .node xId xRank xCk [it₀] none none
  let xPop : SHTree := .node xId xRank xCk [] none none
  have h16 := hinv₀.fits16
  have hx_lt : h.nodeBase + 12 * xId + 11 < s₁.frontier := (hinfo₁ x (by simp [x])).2.2
  have hxl_eq : s₁.mem (h.nodeBase + 12 * xId + 6) = 0 := hxPop_mem.left_eq
  have hxr_eq : s₁.mem (h.nodeBase + 12 * xId + 7) = 0 := hxPop_mem.right_eq
  have hsz_eq : s₁.mem (h.nodeBase + 12 * xId + 3) = 0 := hxPop_mem.size_eq
  obtain ⟨hsafe_u, hft_u⟩ := extractUnlinkLeaf_spec h16 hwf₁ hrl₁ hinfo₁ hnd_roots
    (Nat.le_of_succ_le (hinv₀.pre_length_add_one_le_fuel hfuel_ge))
  obtain ⟨hv_u, hm_u, hfr_u, hmem_u, hres_u, hrep_u⟩ := hft_u.realization_of_frontier_eq
  have hrt_x : x.rootId = xId := rfl
  rw [hrt_x, ← hinv₀.firstRoot_eq] at hv_u hsafe_u hm_u hres_u hfr_u hmem_u hrep_u
  generalize hs₂ : (Memory.spec 0).clientState s₁
    (extractUnlinkLeaf ![h.nodeBase, h.firstRoot, xId, fuel]) = s₂ at hfr_u hmem_u hrep_u
  have hmod_u : ∀ a, s₂.mem a ≠ s₁.mem a →
      ∃ id' j', (9 ≤ j') ∧ id' ≤ maxNodes ∧ j' < 12 ∧ a = h.nodeBase + 12 * id' + j' := by
    intro a ha
    obtain ⟨u, hu, j, hj, rfl⟩ := hmem_u a ha
    have hu_le := (hinv₀.nodeIds_range u.rootId
      (mem_forestNodeIds (mem_append_mid_of_mem hu) u.rootId_mem_nodeIds)).2
    have := hinv₀.nc_max
    exact ⟨u.rootId, j, by omega, by omega, by omega, rfl⟩
  have hsafe : extractFixupSafe w ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel] s₁ := by
    dsimp only [extractFixupSafe]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hxl_eq, hxr_eq, hsz_eq]
    exact ⟨h16, fun h => by simp at h, fun _ _ => hsafe_u, fun h => by simp at h⟩
  obtain ⟨hv, hm, -, hres, hs_eq⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w s₁ (extractFixup ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel])
        (4 + 6 * pre.length + 4) Set.univ
        fun r t => r = (pre ++ suf).head?.elim 0 SHTree.rootId ∧ t = s₂ by
    unfold extractFixup
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine FramedTriple.read_bind (by omega) <| FramedTriple.read_bind (by omega) <|
      FramedTriple.read_bind (by omega) <| FramedTriple.read_bind (by omega) ?_
    simp only [hxl_eq, hxr_eq, hsz_eq, and_self, ↓reduceIte]
    exact (FramedTriple.univ_of_realization hv_u hm_u hres_u hs₂).call_eq_tail subset_rfl
      ⟨rfl, rfl⟩)
  have hsubN : (forestNodeIds (pre ++ suf)).Sublist (forestNodeIds (pre ++ [x] ++ suf)) := by
    simp only [forestNodeIds_append]
    exact (List.sublist_append_left _ _).append (List.Sublist.refl _)
  have hsubI : (forestItemIds (pre ++ suf)).Sublist (forestItemIds (pre ++ [x] ++ suf)) := by
    simp only [forestItemIds_append]
    exact (List.sublist_append_left _ _).append (List.Sublist.refl _)
  have hinv₂ : SHInv w ic₀ nc₀ maxItems maxNodes
      ⟨h.itemBase, h.nodeBase, (pre ++ suf).head?.elim 0 SHTree.rootId,
        h.itemCount, h.nodeCount, h.rankThreshold⟩ (pre ++ suf) created s₂ := by
    refine ⟨h16, hs₂ ▸ wellFormed_clientState hwf₁ hv_u, hinv₀.ic_le, hinv₀.ic_max, hinv₀.nc_le,
      hinv₀.nc_max, hinv₀.pool_cap,
      by have := hinv₀.nc_roots_le; simp only [List.length_append] at this ⊢; omega,
      hfr_u ▸ hfr₁ ▸ hinv₀.item_pool_lt, hfr_u ▸ hfr₁ ▸ hinv₀.node_pool_lt, hinv₀.pools_disj,
      hinv₀.fits_fuel, hsubN.nodup hinv₀.nodeIds_nodup,
      fun id hid => hinv₀.nodeIds_range id (hsubN.mem hid),
      hsubI.nodup hinv₀.itemIds_nodup, fun id hid => hinv₀.itemIds_range id (hsubI.mem hid), ?_,
      fun t ht => hinv₀.trees_valid t (mem_append_mid_of_mem ht),
      fun t ht => TreeMemRep.of_mod_nodes hinv₀.pools_disj hmod_u (fun _ _ _ hj h9 => by omega)
        (fun it hit => hinv₀.item_le (mem_append_mid_of_mem ht) hit) (hother_mem₁ t ht),
      hrep_u, rfl, hinv₀.created_zero,
      fun k => by
        have := hinv₀.created_step k
        simp only [List.countP_append, List.countP_cons, List.countP_nil] at this ⊢; omega,
      fun k => by
        have := hinv₀.live_rank_le k
        simp only [List.map_append, List.sum_append] at this ⊢; omega,
      fun t ht => hinv₀.rank_le t (mem_append_mid_of_mem ht)⟩
    intro idx h1 h2 hnot
    rw [node_cell_eq_of_mod
      (fun a ha => let ⟨id', j', h9, _, hj', he⟩ := hmod_u a ha; ⟨id', j', h9, hj', he⟩)
      (by decide) (by omega)]
    by_cases hx_eq : idx = xId
    · exact hx_eq ▸ hxPop_head_nil
    · rw [node_cell_eq_of_mod hmod₁ (by decide) (by omega)]
      exact hinv₀.dead_nodes_empty idx h1 h2 (by simpa [x, hx_eq] using hnot)
  refine ⟨hv, hsafe, by rw [hs_eq]; exact hfr_u, fun a ha => by
      rw [hs_eq] at ha
      obtain ⟨u, hu, j, hj, rfl⟩ := hmem_u a ha
      exact hinv₀.root_cell_inPool (mem_append_mid_of_mem hu) (by omega),
    pre ++ suf, by rw [hres, hs_eq]; exact hinv₂, by simp [SHTree.allItems_node],
    fun p hp => ⟨p.2, by simpa [xPop] using hp, le_rfl⟩, ?_⟩
  have hm_le : memoryCost (extractFixup ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel]) s₁ ≤
      8 + 6 * pre.length := by omega
  have hpre_le : pre.length ≤ xRank := rootList_pre_length_le_rank hrl₁.pairwise_rank
  have hx_phi : 30 ≤ x.phi h.rankThreshold := by
    have h1 := x.itemPhiSum_nonneg h.rankThreshold
    simp only [SHTree.phi, x, SHTree.nodeCount_node, Option.elim_none, add_zero, Nat.cast_one]
    linarith only [h1]
  have hpop_nn := popDeficit_nonneg h.rankThreshold x
  have hrc_s : rootCredit x.rank = 86 + 6 * (xRank : ℚ) := rfl
  dsimp only [x] at hx_phi hpop_nn hrc_s
  simp only [totalPhi_append, totalPhi_cons, totalPhi_nil, add_zero]
  rw [hrc_s]
  cast_linarith only [hm_le, hpre_le, hx_phi, hpop_nn]

private theorem extractFixup_defill_spec {w ic₀ nc₀ maxItems maxNodes fuel xId xRank xCk : ℕ}
    {it₀ : SHItem} {restIt : List SHItem} {xLeft xRight : Option SHTree}
    {h : SHHandle} {pre suf : List SHTree} {created : ℕ → ℕ} {s s₁ : Memory.State}
    (hinv₀ : SHInv w ic₀ nc₀ maxItems maxNodes h
      (pre ++ [.node xId xRank xCk (it₀ :: restIt) xLeft xRight] ++ suf) created s)
    (hfr₁ : s₁.frontier = s.frontier) (hwf₁ : Memory.WellFormed w s₁)
    (hmod₁ : ∀ a, s₁.mem a ≠ s.mem a →
      ∃ id' j', (id' = xId ∧ 3 ≤ j' ∧ j' ≤ 5) ∧ j' < 12 ∧ a = h.nodeBase + 12 * id' + j')
    (hother_mem₁ : ∀ t ∈ pre ++ suf, TreeMemRep h.rankThreshold h.itemBase h.nodeBase s₁.mem t)
    (hrl₁ : RootListRep h.nodeBase s₁.mem 0
      (pre ++ [.node xId xRank xCk (it₀ :: restIt) xLeft xRight] ++ suf))
    (hnd_roots :
      ((pre ++ [SHTree.node xId xRank xCk (it₀ :: restIt) xLeft xRight] ++ suf).map
        SHTree.rootId).Nodup)
    (hinfo₁ : ∀ t ∈ pre ++ [.node xId xRank xCk (it₀ :: restIt) xLeft xRight] ++ suf,
      s₁.mem (h.nodeBase + 12 * t.rootId) = t.ckey ∧ 0 < t.rootId ∧
      h.nodeBase + 12 * t.rootId + 11 < s₁.frontier)
    (hrest_sz_fit : Fits w (restIt.length + restIt.length))
    (hxPop_mem : TreeMemRep h.rankThreshold h.itemBase h.nodeBase s₁.mem
      (.node xId xRank xCk restIt xLeft xRight))
    (hnonleaf : xLeft.isSome ∨ xRight.isSome)
    (hnl_rw : ¬ (xLeft.elim 0 SHTree.rootId = 0 ∧ xRight.elim 0 SHTree.rootId = 0))
    (hlt_tgt : restIt.length + restIt.length < targetSize h.rankThreshold xRank)
    (hfuel_ge : shFuelBound h.rankThreshold maxItems ≤ fuel) (hf_fit : Fits w fuel) :
    ExtractFixupPost w ic₀ nc₀ maxItems maxNodes fuel xId h pre suf
      (.node xId xRank xCk (it₀ :: restIt) xLeft xRight)
      (.node xId xRank xCk restIt xLeft xRight) created s₁ := by
  let x : SHTree := .node xId xRank xCk (it₀ :: restIt) xLeft xRight
  let xPop : SHTree := .node xId xRank xCk restIt xLeft xRight
  have h16 := hinv₀.fits16
  have hx_in : x ∈ pre ++ [x] ++ suf := by simp [x]
  have hx_lt : h.nodeBase + 12 * xId + 11 < s₁.frontier := (hinfo₁ x hx_in).2.2
  obtain ⟨-, -, -, htgt_eq, hsz_eq, -, hxl_eq, hxr_eq, -, -⟩ := id hxPop_mem
  have hnc_le : h.nodeCount ≤ nc₀ + 2 * (maxItems - ic₀) := by
    have := hinv₀.nc_roots_le; have := hinv₀.nc_le; have := hinv₀.ic_max; omega
  have hxp_val : ZipCurValid h.rankThreshold 0 xPop := by
    have hvx : SHTree.Valid h.rankThreshold 0 (.node xId xRank xCk (it₀ :: restIt) xLeft xRight) :=
      hinv₀.trees_valid x hx_in
    rcases hvx with ⟨_, hcap, hlb, hok, hk8, _, hlr, hlv, hrr, hrv⟩
    exact ⟨by dsimp only [xPop, SHTree.items, SHTree.rank]; rw [List.length_cons] at hcap; omega,
      hlb, fun it hit => hok it (List.mem_cons_of_mem _ hit),
      fun hr it hit => hk8 hr it (List.mem_cons_of_mem _ hit),
      fun _ => hnonleaf, fun c hc => ⟨hlr c hc, hlv c hc⟩, fun c hc => ⟨hrr c hc, hrv c hc⟩⟩
  obtain ⟨hv_def, hsafe_def, hfr_def, hframe_def, hlink_def, hother_def, x', hx'_rt, hx'_rk,
    hx'_val, hx'_pop, hx'_crk, hx'_mem, hids_def, hperm_def, hent_def, hx'_phi⟩ :=
    defill_forest_spec h16 hwf₁ hinv₀.pool_cap (hfr₁ ▸ hinv₀.item_pool_lt)
      (hfr₁ ▸ hinv₀.node_pool_lt) hinv₀.pools_disj hnc_le hinv₀.ic_max
      (popItem_forestPoolIds hinv₀ hmod₁) hxp_val hxPop_mem hother_mem₁ hfuel_ge hf_fit
  replace hx'_rk : x'.rank = xRank := hx'_rk
  have hxpop_rt : xPop.rootId = xId := rfl
  rw [hxpop_rt] at hv_def hsafe_def hfr_def hframe_def hlink_def hother_def hx'_rt
  rw [hxpop_rt] at hx'_mem hids_def hx'_phi
  generalize hs_def : (Memory.spec 0).clientState s₁ (defill ![h.itemBase, h.nodeBase, xId, fuel]) =
    s_def at hfr_def hframe_def hlink_def hother_def hx'_mem hids_def
  have hwf_def : Memory.WellFormed w s_def := hs_def ▸ wellFormed_clientState hwf₁ hv_def
  have hp_le : pre.length ≤ xRank := by
    simpa [SHTree.rank] using rootList_pre_length_le_rank hrl₁.pairwise_rank
  rw [List.append_assoc] at hrl₁
  obtain ⟨hpl, hx_lt_suf, hx9, hx10, -, hsuf₁⟩ := RootListRep.split_append hrl₁
  have hrt_le (t : SHTree) (ht : t ∈ pre ++ [x] ++ suf) : t.rootId ≤ maxNodes :=
    (hinv₀.nodeIds_range t.rootId (mem_forestNodeIds ht t.rootId_mem_nodeIds)).2.trans hinv₀.nc_max
  have hpre_links_def : RootListLinksOnly h.nodeBase s_def.mem 0 suf (pre ++ [x']) := by
    rw [rootListLinksOnly_snoc]
    refine ⟨rootListLinksOnly_congr
        (fun t ht j hj => (hlink_def t.rootId (hrt_le t (by simp [ht])) j (by omega)
          (by omega)).symm)
        (RootListLinksOnly.replace_head (x := x) hx'_rt hx'_rk (List.singleton_append ▸ hpl)),
      fun u hu => hx'_rk.symm ▸ hx_lt_suf u hu,
      hx'_rt ▸ (hlink_def _ (hrt_le x hx_in) 9 (by decide) (by decide)).trans hx9,
      hx'_rt ▸ (hlink_def _ (hrt_le x hx_in) 10 (by decide) (by decide)).trans hx10⟩
  have hlast_eq : (pre ++ [x']).getLast?.elim 0 SHTree.rootId = xId := by
    simp [List.getLast?_append, hx'_rt]
  have hsuf_rep_def : RootListRep h.nodeBase s_def.mem
      ((pre ++ [x']).getLast?.elim 0 SHTree.rootId) suf :=
    hlast_eq ▸ RootListRep.of_nonLinks hlink_def (fun t ht => hrt_le t (by simp [ht])) hsuf₁
  have hall_def : ∀ t ∈ pre ++ [x'] ++ suf,
      TreeMemRep h.rankThreshold h.itemBase h.nodeBase s_def.mem t :=
    forall_mem_replace_mid hother_def hx'_mem
  have hinfo_def : ∀ t ∈ (pre ++ [x']) ++ suf,
      s_def.mem (h.nodeBase + 12 * t.rootId) = t.ckey ∧ 0 < t.rootId ∧
      h.nodeBase + 12 * t.rootId + 11 < s_def.frontier := fun t ht => by
    have := hids_def.nodeIds_range t.rootId (mem_forestNodeIds ht t.rootId_mem_nodeIds)
    have := hinv₀.nc_max; have := hinv₀.node_pool_lt
    exact ⟨(hall_def t ht).ckey_eq, by omega, by omega⟩
  have hnd_def : (((pre ++ [x']) ++ suf).map SHTree.rootId).Nodup := by
    have hmap : ((pre ++ [x']) ++ suf).map SHTree.rootId =
        ((pre ++ [x]) ++ suf).map SHTree.rootId := by
      simp only [List.append_assoc, List.map_append, List.map_cons, hx'_rt]; rfl
    exact hmap ▸ hnd_roots
  obtain ⟨hsafe_u, hft_u⟩ := updateSuffixMinUp_spec h16 hwf_def hpre_links_def hsuf_rep_def
    hinfo_def hnd_def (by simpa using hinv₀.pre_length_add_one_le_fuel hfuel_ge)
  obtain ⟨hv_u, hm_u, hfr_u, hmem_u, hrep_u⟩ := hft_u.realization_of_frontier_eq
  rw [hlast_eq] at hv_u hsafe_u hm_u hfr_u hmem_u hrep_u
  generalize hs₂ : (Memory.spec 0).clientState s_def (updateSuffixMinUp ![h.nodeBase, xId, fuel]) =
    s₂ at hfr_u hmem_u hrep_u
  have hmod_u : ∀ a, s₂.mem a ≠ s_def.mem a →
      ∃ id' j', j' = 11 ∧ id' ≤ maxNodes ∧ j' < 12 ∧ a = h.nodeBase + 12 * id' + j' := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := hmem_u a ha
    have := (hids_def.nodeIds_range u.rootId
      (mem_forestNodeIds (List.mem_append_left _ hu) u.rootId_mem_nodeIds)).2
    have := hinv₀.nc_max
    exact ⟨u.rootId, 11, rfl, by omega, by decide, rfl⟩
  have hsafe : extractFixupSafe w ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel] s₁ := by
    dsimp only [extractFixupSafe]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hxl_eq, hxr_eq, hsz_eq, htgt_eq, hs_def]
    exact ⟨h16, fun _ => hrest_sz_fit, fun h => absurd h hnl_rw, fun _ _ => ⟨hsafe_def, hsafe_u⟩⟩
  obtain ⟨hv, hm, -, hres, hs_eq⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w s₁ (extractFixup ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel])
        (memoryCost (defill ![h.itemBase, h.nodeBase, xId, fuel]) s₁ +
          memoryCost (updateSuffixMinUp ![h.nodeBase, xId, fuel]) s_def + 4) Set.univ
        fun r t => r = h.firstRoot ∧ t = s₂ by
    unfold extractFixup
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine FramedTriple.read_bind (by omega) <| FramedTriple.read_bind (by omega) <|
      FramedTriple.read_bind (by omega) <| FramedTriple.read_bind (by omega) ?_
    simp only [hxl_eq, hxr_eq, hsz_eq, htgt_eq, hnl_rw, hlt_tgt, ↓reduceIte]
    exact (FramedTriple.univ_of_realization hv_def le_rfl rfl hs_def).call_eq subset_rfl
      ((FramedTriple.univ_of_realization hv_u le_rfl rfl hs₂).call_eq (c₂ := 0) subset_rfl
        (.pure ⟨rfl, rfl⟩)))
  have hall₂ : ∀ t ∈ pre ++ [x'] ++ suf,
      TreeMemRep h.rankThreshold h.itemBase h.nodeBase s₂.mem t := fun t ht =>
    TreeMemRep.of_mod_nodes hinv₀.pools_disj hmod_u (fun _ _ _ hj h11 => by omega)
      (fun it hit => (hids_def.itemIds_range it.id (mem_forestItemIds ht hit)).2.trans hinv₀.ic_max)
      (hall_def t ht)
  have hfirst₂ : h.firstRoot = ((pre ++ [x']) ++ suf).head?.elim 0 SHTree.rootId := by
    rw [hinv₀.firstRoot_eq]
    cases pre with
    | nil => exact hx'_rt.symm
    | cons _ _ => rfl
  have hinv₂ : SHInv w ic₀ nc₀ maxItems maxNodes h ((pre ++ [x']) ++ suf) created s₂ :=
    shInv_replace_mid hinv₀ (hs₂ ▸ wellFormed_clientState hwf_def hv_u)
      (hfr_u.trans (hfr_def.trans hfr₁))
      (hids_def.congr fun _ _ _ =>
        node_cell_eq_of_mod
          (fun a ha => let ⟨id', j', h11, _, hj', he⟩ := hmod_u a ha; ⟨id', j', h11, hj', he⟩)
          (by decide) (by omega))
      hx'_val (fun t ht => hall₂ t (mem_append_mid_of_mem ht)) (hall₂ x' (by simp))
      hrep_u hfirst₂ hx'_rk (fun k => by simpa [xPop, SHTree.countRank_node] using hx'_crk k)
  have hnd_h : (⟨h.itemBase, h.nodeBase, h.firstRoot, h.itemCount, h.nodeCount,
      h.rankThreshold⟩ : SHHandle) = h := by cases h; rfl
  refine ⟨hv, hsafe, by rw [hs_eq]; exact hfr_u.trans hfr_def, fun a ha => by
      rw [hs_eq] at ha
      by_cases h2d : s₂.mem a = s_def.mem a
      · exact hframe_def a (by rwa [h2d] at ha)
      · obtain ⟨u, hu, rfl⟩ := hmem_u a h2d
        have := hids_def.nodeIds_range u.rootId
          (mem_forestNodeIds (List.mem_append_left _ hu) u.rootId_mem_nodeIds)
        have := hinv₀.nc_max; exact .inr ⟨by omega, by omega⟩,
    (pre ++ [x']) ++ suf, by rw [hres, hs_eq, hnd_h]; exact hinv₂, hperm_def, hent_def, ?_⟩
  simp only [List.length_append, List.length_singleton] at hm_u
  have hxp_phi :
      xPop.phi h.rankThreshold + 120 * (h.rankThreshold : ℚ) ≤ x.phi h.rankThreshold := by
    simp only [SHTree.phi, SHTree.itemPhiSum_node, SHTree.nodeCount_node,
      xPop, x, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hge := itemPhi_ge_threshold h.rankThreshold xRank
    linarith only [hge]
  have hcost_upd : 6 * (xRank : ℚ) ≤ popDeficit h.rankThreshold x + 6 * (h.rankThreshold : ℚ) :=
    popDeficit_ge_rank (t := x) (m := restIt.length) hnonleaf (by simp [x, SHTree.items]) hlt_tgt
  have hrt_nn : (0 : ℚ) ≤ (h.rankThreshold : ℚ) := Nat.cast_nonneg _
  have hrc_eq : rootCredit xRank = rootCredit x.rank := rfl
  dsimp only [x, xPop] at hxp_phi hcost_upd hx'_phi hrc_eq
  simp only [totalPhi_append, totalPhi_cons, totalPhi_nil, add_zero, hx'_rk, hx'_pop]
  rw [hrc_eq]
  cast_linarith only [hm, hm_u, hp_le, hxp_phi, hcost_upd, hx'_phi, hrt_nn]

/-- `extractFixup` on a root that needs no fixing (a leaf with items left, or a non-leaf whose
item list is still long enough) only reads the root's record and returns `firstRoot`. -/
private theorem extractFixup_pure_spec {w itemBase nodeBase firstRoot xId fuel : ℕ}
    {s : Memory.State} (hlt : nodeBase + 12 * xId + 11 < s.frontier)
    (hleaf : s.mem (nodeBase + 12 * xId + 6) = 0 ∧ s.mem (nodeBase + 12 * xId + 7) = 0 →
      s.mem (nodeBase + 12 * xId + 3) ≠ 0)
    (hbig : ¬(s.mem (nodeBase + 12 * xId + 6) = 0 ∧ s.mem (nodeBase + 12 * xId + 7) = 0) →
      ¬s.mem (nodeBase + 12 * xId + 3) + s.mem (nodeBase + 12 * xId + 3) <
        s.mem (nodeBase + 12 * xId + 2)) :
    Memory.FramedTriple w s (extractFixup ![itemBase, nodeBase, firstRoot, xId, fuel]) 4 ∅
      fun r t => r = firstRoot ∧ t = s := by
  unfold extractFixup
  simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases hl : s.mem (nodeBase + 12 * xId + 6) = 0 ∧ s.mem (nodeBase + 12 * xId + 7) = 0
  · framed_triple [hl, hleaf hl, and_self]
  · framed_triple [hl, hbig hl]

private theorem extractFixup_spec {w ic₀ nc₀ maxItems maxNodes fuel xId xRank xCk : ℕ}
    {it₀ : SHItem} {restIt : List SHItem} {xLeft xRight : Option SHTree}
    {h : SHHandle} {pre suf : List SHTree} {created : ℕ → ℕ} {s s₁ : Memory.State}
    (hinv₀ : SHInv w ic₀ nc₀ maxItems maxNodes h
      (pre ++ [.node xId xRank xCk (it₀ :: restIt) xLeft xRight] ++ suf) created s)
    (hfr₁ : s₁.frontier = s.frontier)
    (hwf₁ : Memory.WellFormed w s₁)
    (hmod₁ : ∀ a, s₁.mem a ≠ s.mem a →
      ∃ id' j', (id' = xId ∧ 3 ≤ j' ∧ j' ≤ 5) ∧ j' < 12 ∧ a = h.nodeBase + 12 * id' + j')
    (hxPop_mem : TreeMemRep h.rankThreshold h.itemBase h.nodeBase s₁.mem
      (.node xId xRank xCk restIt xLeft xRight))
    (hxPop_head_nil : restIt = [] → s₁.mem (h.nodeBase + 12 * xId + 4) = 0)
    (hfuel_ge : shFuelBound h.rankThreshold maxItems ≤ fuel) (hf_fit : Fits w fuel) :
    ExtractFixupPost w ic₀ nc₀ maxItems maxNodes fuel xId h pre suf
      (.node xId xRank xCk (it₀ :: restIt) xLeft xRight)
      (.node xId xRank xCk restIt xLeft xRight) created s₁ := by
  let x : SHTree := .node xId xRank xCk (it₀ :: restIt) xLeft xRight
  let xPop : SHTree := .node xId xRank xCk restIt xLeft xRight
  have h16 := hinv₀.fits16
  have hx_in : x ∈ pre ++ [x] ++ suf := by simp [x]
  have hx_val : SHTree.Valid h.rankThreshold 0 (.node xId xRank xCk (it₀ :: restIt) xLeft xRight) :=
    hinv₀.trees_valid x hx_in
  have hx_id_le : xId ≤ maxNodes :=
    (hinv₀.nodeIds_range xId (mem_forestNodeIds hx_in (by simp [x]))).2.trans hinv₀.nc_max
  obtain ⟨-, -, -, htgt_eq, hsz_eq, -, hxl_eq, hxr_eq, -, -⟩ := id hxPop_mem
  have hmod₁_pool : ∀ a, s₁.mem a ≠ s.mem a →
      ∃ id' j', (id' = xId ∧ 3 ≤ j' ∧ j' ≤ 5) ∧ id' ≤ maxNodes ∧ j' < 12 ∧
        a = h.nodeBase + 12 * id' + j' := fun a ha => by
    obtain ⟨id', j', hP, hj', rfl⟩ := hmod₁ a ha
    exact ⟨id', j', hP, hP.1 ▸ hx_id_le, hj', rfl⟩
  have hother_mem₁ : ∀ t ∈ pre ++ suf,
      TreeMemRep h.rankThreshold h.itemBase h.nodeBase s₁.mem t := fun t ht =>
    TreeMemRep.of_mod_nodes hinv₀.pools_disj hmod₁_pool
      (fun id hid _ _ hP => flatMap_mid_disjoint hinv₀.nodeIds_nodup ht hid
        (by rw [hP.1]; exact x.rootId_mem_nodeIds))
      (fun it hitm => hinv₀.item_le (mem_append_mid_of_mem ht) hitm)
      (hinv₀.trees_mem t (mem_append_mid_of_mem ht))
  have hrl₁ : RootListRep h.nodeBase s₁.mem 0 (pre ++ [x] ++ suf) :=
    RootListRep.of_mod_nodes hmod₁ (fun _ _ _ _ _ hP => by omega) hinv₀.rootList
  have hnd_roots : ((pre ++ [x] ++ suf).map SHTree.rootId).Nodup :=
    (map_rootId_sublist_forestNodeIds _).nodup hinv₀.nodeIds_nodup
  have hinfo₁ : ∀ t ∈ pre ++ [x] ++ suf, s₁.mem (h.nodeBase + 12 * t.rootId) = t.ckey ∧
      0 < t.rootId ∧ h.nodeBase + 12 * t.rootId + 11 < s₁.frontier := fun t ht =>
    ⟨forall_mem_replace_mid (P := fun t => s₁.mem (h.nodeBase + 12 * t.rootId) = t.ckey)
      (fun t ht => (hother_mem₁ t ht).ckey_eq) (x' := x) hxPop_mem.ckey_eq t ht,
      hfr₁ ▸ hinv₀.root_slot ht⟩
  have hx_lt : h.nodeBase + 12 * xId + 11 < s₁.frontier := (hinfo₁ x hx_in).2.2
  have hrest_sz_fit : Fits w (restIt.length + restIt.length) := by
    have hids₁ := popItem_forestPoolIds hinv₀ hmod₁
    have hle := length_le_of_nodup_Ioc ((itemIds_sub_mid pre xPop suf).nodup hids₁.itemIds_nodup)
      fun id hid => hids₁.itemIds_range id ((itemIds_sub_mid pre xPop suf).mem hid)
    simp only [xPop, SHTree.itemIds_node, List.length_append, List.length_map] at hle
    have := hinv₀.ic_max
    have hsb : 2 * (maxItems + 1) ≤ shFuelBound h.rankThreshold maxItems :=
      Nat.mul_le_mul_right _ (by omega)
    exact hinv₀.fits_fuel.of_le (by omega)
  by_cases hleaf_nil : xLeft = none ∧ xRight = none ∧ restIt = []
  · obtain ⟨rfl, rfl, rfl⟩ := hleaf_nil
    exact extractFixup_leaf_nil_spec hinv₀ hfr₁ hwf₁ hmod₁ hother_mem₁ hrl₁ hnd_roots
      hinfo₁ hxPop_mem (hxPop_head_nil rfl) hfuel_ge
  have hleaf_iff : (xLeft.elim 0 SHTree.rootId = 0 ∧ xRight.elim 0 SHTree.rootId = 0) ↔
      ¬(xLeft.isSome ∨ xRight.isSome) := by
    have hch := hxPop_mem.hasChild_iff
    simp only [SHTree.left, SHTree.right] at hch
    rw [← hch, not_or, not_ne_iff, not_ne_iff]
  by_cases hdefill : (xLeft.isSome ∨ xRight.isSome) ∧
      restIt.length + restIt.length < targetSize h.rankThreshold xRank
  · exact extractFixup_defill_spec hinv₀ hfr₁ hwf₁ hmod₁ hother_mem₁ hrl₁ hnd_roots
      hinfo₁ hrest_sz_fit hxPop_mem hdefill.1 (fun hl => hleaf_iff.mp hl hdefill.1) hdefill.2
      hfuel_ge hf_fit
  have hge : xLeft.isSome ∨ xRight.isSome →
      targetSize h.rankThreshold xRank ≤ restIt.length + restIt.length :=
    fun hnl => Nat.le_of_not_lt fun hlt => hdefill ⟨hnl, hlt⟩
  have hnil : restIt ≠ [] := by
    rintro rfl
    have := targetSize_pos h.rankThreshold xRank
    rcases xLeft with _ | c <;> rcases xRight with _ | c'
    exacts [hleaf_nil ⟨rfl, rfl, rfl⟩, by simp at hge; omega, by simp at hge; omega,
      by simp at hge; omega]
  obtain ⟨hv, hm, -, hres, hs_eq⟩ := framedTriple_iff_realization.mp <|
    extractFixup_pure_spec (w := w) (itemBase := h.itemBase) (firstRoot := h.firstRoot)
      (fuel := fuel) hx_lt (fun _ => by simpa [hsz_eq] using hnil)
      (fun hl => by
        rw [hxl_eq, hxr_eq, hleaf_iff, not_not] at hl
        rw [hsz_eq, htgt_eq]; exact Nat.not_lt.mpr (hge hl))
  have hsafe : extractFixupSafe w ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel] s₁ := by
    dsimp only [extractFixupSafe]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hxl_eq, hxr_eq, hsz_eq, htgt_eq, hleaf_iff, not_not]
    exact ⟨h16, fun _ => hrest_sz_fit, fun _ h0 => absurd h0 (by simpa using hnil),
      fun hl hlt => absurd hlt (Nat.not_lt.mpr (hge hl))⟩
  have hxPop_val : xPop.Valid h.rankThreshold 0 := by
    rcases hx_val with ⟨_, hcap, hlb, hok, hk8, _, hlr, hlv, hrr, hrv⟩
    exact .node hnil (by rw [List.length_cons] at hcap; omega) hlb
      (fun it hit => hok it (List.mem_cons_of_mem _ hit))
      (fun hr it hit => hk8 hr it (List.mem_cons_of_mem _ hit))
      (fun hnl => by have := hge hnl; omega) hlr hlv hrr hrv
  have hinv₂ := shInv_replace_mid hinv₀ hwf₁ hfr₁ (popItem_forestPoolIds hinv₀ hmod₁)
    hxPop_val hother_mem₁ hxPop_mem
    (RootListRep.replace_mid (x := x) (x' := xPop) rfl rfl rfl hrl₁)
    (by rw [hinv₀.firstRoot_eq]; cases pre <;> rfl) rfl (fun k => by simp)
  refine ⟨hv, hsafe, by rw [hs_eq], fun a ha => by rw [hs_eq] at ha; exact absurd rfl ha,
    pre ++ [xPop] ++ suf, by rw [hres, hs_eq]; exact hinv₂, .refl _,
    fun p hp => ⟨p.2, hp, le_rfl⟩, ?_⟩
  have hx_phi : xPop.phi h.rankThreshold ≤ x.phi h.rankThreshold := by
    simp only [SHTree.phi, SHTree.itemPhiSum_node, SHTree.nodeCount_node,
      xPop, x, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [itemPhi_nonneg h.rankThreshold xRank]
  have hsub : targetSize h.rankThreshold xRank -
      min restIt.length (targetSize h.rankThreshold xRank) ≤
      (targetSize h.rankThreshold xRank -
        min (restIt.length + 1) (targetSize h.rankThreshold xRank)) + 1 := by omega
  have hpop_step : popDeficit h.rankThreshold xPop ≤ popDeficit h.rankThreshold x + 12 := by
    dsimp only [popDeficit, xPop, x, SHTree.left, SHTree.right, SHTree.rank, SHTree.items]
    by_cases hnl : xLeft.isSome ∨ xRight.isSome <;> simp only [hnl, ↓reduceIte, List.length_cons]
    · cast_linarith only [hsub]
    · norm_num
  have hrc_eq : rootCredit xPop.rank = rootCredit x.rank := rfl
  dsimp only [x] at hx_phi hpop_step hrc_eq
  simp only [totalPhi_append, totalPhi_cons, totalPhi_nil, add_zero]
  rw [hrc_eq]
  cast_linarith only [hm, hx_phi, hpop_step]

/-- Full specification of `shExtractMin`: extracts a minimum-key item (when non-empty),
maintains `SHInv` and pool framing, preserves item membership up to removal of the popped item,
never decreases any surviving entry's `ckey`, and spends `O(1)` amortized memory operations
(`+ 250`). -/
theorem shExtractMin_spec {w ic₀ nc₀ maxItems maxNodes fuel : ℕ}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s : Memory.State}
    (hinv : SHInv w ic₀ nc₀ maxItems maxNodes h roots created s)
    (hfuel_ge : shFuelBound h.rankThreshold maxItems ≤ fuel) (hf_fit : Fits w fuel) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (shExtractMin (h, fuel))) ∧
    shExtractMinSafe w (h, fuel) s ∧
    let res := (Memory.spec 0).clientResult s (shExtractMin (h, fuel))
    let h' := res.handle
    let found := res.found
    let val := res.val
    let popKey := res.key
    let s' := (Memory.spec 0).clientState s (shExtractMin (h, fuel))
    h'.itemBase = h.itemBase ∧
    h'.nodeBase = h.nodeBase ∧
    h'.itemCount = h.itemCount ∧
    h'.nodeCount = h.nodeCount ∧
    h'.rankThreshold = h.rankThreshold ∧
    s'.frontier = s.frontier ∧
    (∀ a, s'.mem a ≠ s.mem a → InSHPool ic₀ nc₀ maxItems maxNodes h a) ∧
    (roots = [] →
      found = 0 ∧ val = 0 ∧ popKey = 0 ∧ h' = h ∧ s' = s ∧
      memoryCost (shExtractMin (h, fuel)) s = 0) ∧
    (roots ≠ [] →
      found = 1 ∧
      ∃ it₀ roots',
        (it₀, popKey) ∈ forestEntries roots ∧
        it₀.val = val ∧
        it₀.origKey ≤ popKey ∧
        (∀ p ∈ forestEntries roots, popKey ≤ p.2) ∧
        SHInv w ic₀ nc₀ maxItems maxNodes h' roots' created s' ∧
        (it₀ :: forestItems roots').Perm (forestItems roots) ∧
        (∀ p ∈ forestEntries roots', ∃ c₀, (p.1, c₀) ∈ forestEntries roots ∧ c₀ ≤ p.2) ∧
        (memoryCost (shExtractMin (h, fuel)) s : ℚ) + totalPhi h.rankThreshold roots' ≤
          totalPhi h.rankThreshold roots + 250) := by
  have h16 := hinv.fits16
  have hwf := hinv.wf
  by_cases hne : roots = []
  · subst hne
    have hfr0 : h.firstRoot = 0 := hinv.firstRoot_eq
    obtain ⟨hv, hm, -, hres, hs⟩ := framedTriple_iff_realization.mp (show
        Memory.FramedTriple w s (shExtractMin (h, fuel)) 0 Set.univ fun r t =>
          r = ⟨h, 0, 0, 0⟩ ∧ t = s by
      unfold shExtractMin shExtractMinRaw
      simp +decide only [Matrix.cons_val, hfr0, ↓reduceIte, pure_bind,
        shExtractRawFound, shExtractRawVal, shExtractRawKey]
      refine .pure ⟨?_, rfl⟩
      cases h
      dsimp only at hfr0
      subst hfr0
      rfl)
    refine ⟨hv, ⟨h16, fun h0 => absurd hfr0 h0⟩, ?_⟩
    dsimp only
    rw [hres, hs]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun a ha => absurd rfl ha,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_zero.mp hm⟩, fun h0 => absurd rfl h0⟩
  have hsm_spec := suffixMinTree_spec roots
  rcases hsm : suffixMinTree roots with _ | x
  · rw [hsm] at hsm_spec
    exact absurd hsm_spec hne
  rw [hsm] at hsm_spec
  obtain ⟨hx_in, hx_min⟩ := hsm_spec
  obtain ⟨hfirst_pos, hfirst_lt⟩ :
      0 < h.firstRoot ∧ h.nodeBase + 12 * h.firstRoot + 11 < s.frontier := by
    obtain ⟨r0, rs, hr0⟩ := List.exists_cons_of_ne_nil hne
    rw [hinv.firstRoot_eq, hr0]
    exact hinv.root_slot (hr0 ▸ List.mem_cons_self)
  have hsm_mem : s.mem (h.nodeBase + 12 * h.firstRoot + 11) = x.rootId := by
    rw [hinv.firstRoot_eq, hinv.rootList.suffixMin_eq hne, hsm]
    rfl
  have hmin_entries : ∀ p ∈ forestEntries roots, x.ckey ≤ p.2 := fun p hp => by
    obtain ⟨t, ht, hp_t⟩ := List.mem_flatMap.mp hp
    exact (hx_min t ht).trans ((hinv.trees_valid t ht).ckey_le_allEntries p hp_t)
  obtain ⟨pre, suf, rfl⟩ : ∃ pre suf, roots = pre ++ [x] ++ suf := by
    obtain ⟨pre, suf, h⟩ := List.append_of_mem hx_in
    exact ⟨pre, suf, by simpa using h⟩
  rcases x with ⟨xId, xRank, xCk, _ | ⟨it₀, restIt⟩, xLeft, xRight⟩
  · exact absurd rfl (hinv.trees_valid _ hx_in).items_ne
  have hx_slot := hinv.root_slot hx_in
  have hxNode_mem := hinv.trees_mem _ hx_in
  have hsz : s.mem (h.nodeBase + 12 * xId + 3) = restIt.length + 1 := hxNode_mem.size_eq
  have hit0 := hinv.item_le hx_in (it := it₀) (by simp [SHTree.allItems_node])
  have := hinv.item_pool_lt
  obtain ⟨hv_pop, hm_pop, hres_pop, hfr_pop, hmod_pop, hxPop_mem, hnil_pop⟩ :=
    extractPopItem_spec hwf hxNode_mem hx_slot.2 (by omega)
      ((nodeIds_sub_mid pre _ suf).nodup hinv.nodeIds_nodup)
      fun it hit _ hj _ hk =>
        hinv.pools_disj_node_item
          ((hinv.nodeIds_range xId (mem_forestNodeIds hx_in (by simp))).2.trans hinv.nc_max)
          (hinv.item_le hx_in hit) hj hk
  generalize hs₁ : (Memory.spec 0).clientState s (extractPopItem ![h.itemBase, h.nodeBase, xId]) =
    s₁ at hfr_pop hmod_pop hxPop_mem hnil_pop
  obtain ⟨hv_fix, hsafe_fix, hfr_fix, hmem_fix, roots', hinv', hperm', hemono', hphi_fix⟩ :=
    extractFixup_spec hinv hfr_pop (hs₁ ▸ wellFormed_clientState hwf hv_pop) hmod_pop hxPop_mem
      hnil_pop hfuel_ge hf_fit
  generalize hs₂ : (Memory.spec 0).clientState s₁
    (extractFixup ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel]) = s₂ at hfr_fix hmem_fix hinv'
  have hsm_rt : xId = s.mem (h.nodeBase + 12 * h.firstRoot + 11) := hsm_mem.symm
  have hsafe : shExtractMinSafe w (h, fuel) s := by
    dsimp only [shExtractMinSafe, shExtractMinRawSafe]
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨h16, fun _ => by rw [← hsm_rt, hs₁, hsz]; exact ⟨by omega, hsafe_fix⟩⟩
  obtain ⟨hv, hm, -, hres, hs⟩ := framedTriple_iff_realization.mp (show
      Memory.FramedTriple w s (shExtractMin (h, fuel))
        (8 + memoryCost (extractFixup ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel]) s₁ + 1)
        Set.univ fun r t =>
          r = ⟨⟨h.itemBase, h.nodeBase, (Memory.spec 0).clientResult s₁
            (extractFixup ![h.itemBase, h.nodeBase, h.firstRoot, xId, fuel]),
            h.itemCount, h.nodeCount, h.rankThreshold⟩, 1, it₀.val, xCk⟩ ∧ t = s₂ by
    unfold shExtractMin shExtractMinRaw
    simp +decide only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hfirst_pos.ne', ↓reduceIte, bind_assoc]
    refine FramedTriple.read_bind (by omega) ?_
    rw [← hsm_rt]
    exact (FramedTriple.univ_of_realization hv_pop hm_pop hres_pop hs₁).call_eq subset_rfl
      ((FramedTriple.univ_of_realization hv_fix le_rfl rfl hs₂).call_eq (c₂ := 0) subset_rfl
        (.pure ⟨rfl, rfl⟩)))
  have hit₀_mem : (it₀, xCk) ∈
      forestEntries (pre ++ [.node xId xRank xCk (it₀ :: restIt) xLeft xRight] ++ suf) := by simp
  refine ⟨hv, hsafe, ?_⟩
  dsimp only
  rw [hres, hs]
  refine ⟨rfl, rfl, rfl, rfl, rfl, hfr_fix.trans hfr_pop, fun a ha => ?_, fun h0 => absurd h0 hne,
    fun _ => ⟨rfl, it₀, roots', hit₀_mem, rfl, hinv.origKey_le_ckey _ hit₀_mem, hmin_entries,
      hinv', ?_, fun pe hpe => ?_, ?_⟩⟩
  · by_cases h21 : s₂.mem a = s₁.mem a
    · obtain ⟨_, j', ⟨rfl, _⟩, hj', rfl⟩ := hmod_pop a (h21 ▸ ha)
      exact hinv.root_cell_inPool hx_in hj'
    · exact hmem_fix a h21
  · refine (List.Perm.cons it₀ hperm').trans ?_
    simp only [forestItems_append, forestItems_cons, forestItems_nil, SHTree.allItems_node,
      List.append_assoc, List.cons_append]
    exact List.perm_middle.symm
  · obtain ⟨c₀, hc₀, hle⟩ := hemono' pe hpe
    refine ⟨c₀, flatMap_replace_mid_mem (fun a ha => ?_) hc₀, hle⟩
    simp only [SHTree.allEntries_node, List.map_cons] at ha ⊢
    exact (((List.sublist_cons_self _ _).append_right _).append_right _).subset ha
  · cast_linarith only [hm, hphi_fix]

end Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap
